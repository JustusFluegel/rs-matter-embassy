//! Tests for `EnetStack` and `EnetNetif` over two interfaces, which are both on the same LAN (a
//! hub in RAM), as when a node has Ethernet and Wifi at home

#![cfg(feature = "embassy-net")]
#![allow(clippy::large_unopt_stack_frames)]

use core::convert::Infallible;
use core::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV6};
use core::task::Waker;

use std::collections::{BTreeMap, VecDeque};
use std::sync::Mutex;

use rs_matter_embassy::ble::BtpGattContext;
use rs_matter_embassy::enet::net::driver::{
    Capabilities, Driver, DriverBuf, HardwareAddress, LinkState, NotSupported, RxWanted,
};
use rs_matter_embassy::enet::net::iface::Iface;
use rs_matter_embassy::enet::net::wire::{IpAddr as EnetIpAddr, IpCidr};
use rs_matter_embassy::enet::net::StaticPool;
use rs_matter_embassy::enet::{
    create_enet_stack, create_link_local_ipv6, EnetNetif, EnetPool, EnetSocket, EnetStack,
    EnetStackStorage,
};
use rs_matter_embassy::eth::EmbassyNetContext;
use rs_matter_embassy::matter::crypto::TryRng;
use rs_matter_embassy::matter::dm::clusters::gen_diag::{InterfaceTypeEnum, NetifDiag};
use rs_matter_embassy::matter::dm::clusters::net_comm::{NetCtl, NetworkType};
use rs_matter_embassy::matter::dm::clusters::wifi_diag::WifiDiag;
use rs_matter_embassy::matter::dm::networks::wireless::NoopWirelessNetCtl;
use rs_matter_embassy::matter::dm::networks::NetChangeNotif;
use rs_matter_embassy::matter::error::Error;
use rs_matter_embassy::matter::transport::network::{
    Address, NetworkMulticast, NetworkReceive, NetworkSend,
};
use rs_matter_embassy::matter::utils::futures::{block_on, select3, Either3};
use rs_matter_embassy::matter::utils::timers::{with_timeout, Duration, Timer};
use rs_matter_embassy::stack::mdns::Mdns;
use rs_matter_embassy::stack::net::{NetSocket, NetStack};
use rs_matter_embassy::stack::wireless::{WifiDriver, WifiTask};
use rs_matter_embassy::wireless::{EmbassyWifi, PreexistingWifiRadio};

const ETH: usize = 0;
const WIFI: usize = 1;
const PEER: usize = 2;

const PORT: u16 = 5540;

/// The test: what the node and the peer do, with the hub to pull the cables of
struct Net<'a> {
    hub: &'a Hub,
    eth: Iface<'a>,
    wifi: Iface<'a>,
    node: EnetStack<'a>,
    netif: EnetNetif<'a>,
    peer: EnetStack<'a>,
}

/// Run `test` over a node with Ethernet and Wifi, and a peer with one interface
fn run(test: impl AsyncFnOnce(&Net<'_>)) {
    let hub = Hub::default();

    let (mut eth, mut wifi, mut peer) = (hub.port(ETH), hub.port(WIFI), hub.port(PEER));
    let (mut node_pool, mut peer_pool) = (pool(), pool());
    let (mut node_storage, mut peer_storage) = (EnetStackStorage::new(), EnetStackStorage::new());

    let (eth, mut node_runner) =
        create_enet_stack(&mut eth, &mut node_pool, &mut node_storage, 1).unwrap();
    let wifi = node_runner.add_fallback(&mut wifi).unwrap();
    let (peer, mut peer_runner) =
        create_enet_stack(&mut peer, &mut peer_pool, &mut peer_storage, 2).unwrap();

    for (iface, port) in [(eth, ETH), (wifi, WIFI), (peer, PEER)] {
        iface
            .add_ip_addr(IpCidr::new(EnetIpAddr::V4(ipv4(port)), 24))
            .unwrap();
    }

    let net = Net {
        hub: &hub,
        eth,
        wifi,
        node: EnetStack::new(eth).with_fallback(wifi),
        netif: EnetNetif::new(eth, InterfaceTypeEnum::Ethernet)
            .with_fallback(wifi, InterfaceTypeEnum::WiFi),
        peer: EnetStack::new(peer),
    };

    let result = block_on(select3(
        with_timeout(Duration::from_secs(20), async {
            // Let the stacks see that the links are up
            Timer::after(Duration::from_millis(50)).await;
            test(&net).await
        }),
        node_runner.run(),
        peer_runner.run(),
    ));

    assert!(matches!(result, Either3::First(Ok(()))));

    hub.check_addresses();
}

/// Ethernet is used, then Wifi while its link is down, then Ethernet again
#[test]
fn follows_the_link_of_the_preferred_interface() {
    run(async |net| {
        let mut node = bind(&net.node, 0).await;
        let mut peer = bind(&net.peer, 0).await;
        let (mut node_send, _, _) = node.split();
        let (_, mut peer_recv, _) = peer.split();

        for dst in [IpAddr::V6(ipv6(PEER)), IpAddr::V4(ipv4(PEER))] {
            for (eth_up, from) in [(true, ETH), (false, WIFI), (true, ETH)] {
                net.hub.set_link(ETH, eth_up);
                Timer::after(Duration::from_millis(50)).await;

                node_send.send_to(b"report", udp(dst)).await.unwrap();
                assert_eq!(recv(&mut peer_recv).await, port_of(from, dst));
            }
        }
    });
}

/// A peer gets its answer from the address it sent to, also if that is not the preferred one
#[test]
fn answers_over_the_interface_the_peer_used() {
    run(async |net| {
        let mut node = bind(&net.node, 0).await;
        let mut peer = bind(&net.peer, 0).await;
        let (mut node_send, mut node_recv, _) = node.split();
        let (mut peer_send, mut peer_recv, _) = peer.split();

        for port in [WIFI, ETH, WIFI] {
            for dst in [IpAddr::V6(ipv6(port)), IpAddr::V4(ipv4(port))] {
                peer_send.send_to(b"request", udp(dst)).await.unwrap();
                node_recv.wait_available().await.unwrap();
                let from = recv(&mut node_recv).await;

                node_send
                    .send_to(b"answer", Address::Udp(from))
                    .await
                    .unwrap();
                assert_eq!(recv(&mut peer_recv).await, port_of(port, dst));
            }
        }

        // Heard on Wifi last, but Ethernet comes back: the next message goes over Ethernet
        for eth_up in [false, true] {
            net.hub.set_link(ETH, eth_up);
            Timer::after(Duration::from_millis(50)).await;
            node_send
                .send_to(b"report", udp(IpAddr::V6(ipv6(PEER))))
                .await
                .unwrap();
            recv(&mut peer_recv).await;
        }

        node_send
            .send_to(b"report", udp(IpAddr::V6(ipv6(PEER))))
            .await
            .unwrap();
        assert_eq!(recv(&mut peer_recv).await.ip(), IpAddr::V6(ipv6(ETH)));
    });
}

/// Ethernet has a link, but no IPv4 address yet: Wifi stays in use until it has one
#[test]
fn waits_for_the_address_of_the_preferred_interface() {
    run(async |net| {
        let mut node = bind(&net.node, 0).await;
        let mut peer = bind(&net.peer, 0).await;
        let (mut node_send, _, _) = node.split();
        let (_, mut peer_recv, _) = peer.split();

        let to_peer = IpAddr::V6(ipv6(PEER));
        let eth_addr = IpCidr::new(EnetIpAddr::V4(ipv4(ETH)), 24);

        net.eth.remove_ip_addr(ipv4(ETH));
        node_send.send_to(b"report", udp(to_peer)).await.unwrap();
        assert_eq!(recv(&mut peer_recv).await.ip(), IpAddr::V6(ipv6(WIFI)));

        net.eth.add_ip_addr(eth_addr).unwrap();
        node_send.send_to(b"report", udp(to_peer)).await.unwrap();
        assert_eq!(recv(&mut peer_recv).await.ip(), IpAddr::V6(ipv6(ETH)));
    });
}

/// A driver which takes no packets does not hold up the Matter stack once its link is down
#[test]
fn does_not_wait_for_an_interface_without_a_link() {
    run(async |net| {
        let mut node = bind(&net.node, 0).await;
        let mut peer = bind(&net.peer, 0).await;
        let (mut node_send, _, _) = node.split();
        let (_, mut peer_recv, _) = peer.split();
        let to_peer = udp(IpAddr::V6(ipv6(PEER)));

        // The address of the peer is known already, so that the packet waits for the driver
        node_send.send_to(b"report", to_peer).await.unwrap();
        recv(&mut peer_recv).await;

        net.hub.0.lock().unwrap().ports[ETH].busy = true;
        let send = async { node_send.send_to(b"report", to_peer).await.unwrap() };
        let unplug = async {
            Timer::after(Duration::from_millis(50)).await;
            net.hub.set_link(ETH, false);
        };
        rs_matter_embassy::matter::utils::futures::join(send, unplug).await;
        assert_eq!(recv(&mut peer_recv).await.ip(), IpAddr::V6(ipv6(WIFI)));

        // Neither: an error rather than waiting
        net.hub.set_link(WIFI, false);
        Timer::after(Duration::from_millis(50)).await;
        assert!(node_send.send_to(b"report", to_peer).await.is_err());

        net.hub.set_link(WIFI, true);
        Timer::after(Duration::from_millis(50)).await;
        node_send.send_to(b"report", to_peer).await.unwrap();
        assert_eq!(recv(&mut peer_recv).await.ip(), IpAddr::V6(ipv6(WIFI)));
    });
}

/// Both interfaces are reported, with the preferred one first, and a change of a link at once
#[test]
fn reports_both_interfaces() {
    run(async |net| {
        let netifs = || {
            let mut netifs = Vec::new();
            net.netif
                .netifs(&mut |netif| {
                    netifs.push((
                        netif.netif_type,
                        netif.netif_index,
                        netif.hw_addr[..6].to_vec(),
                        netif.ipv6_addrs[0],
                        netif.operational,
                    ));
                    Ok(())
                })
                .unwrap();
            netifs
        };
        let expected = |eth_up| {
            vec![
                (
                    InterfaceTypeEnum::Ethernet,
                    1,
                    mac(ETH).to_vec(),
                    ipv6(ETH),
                    eth_up,
                ),
                (
                    InterfaceTypeEnum::WiFi,
                    2,
                    mac(WIFI).to_vec(),
                    ipv6(WIFI),
                    true,
                ),
            ]
        };

        assert_eq!(netifs(), expected(true));

        // The first call only finds out what is up
        net.netif.wait_changed().await;

        for eth_up in [false, true] {
            net.hub.set_link(ETH, eth_up);
            with_timeout(Duration::from_secs(1), net.netif.wait_changed())
                .await
                .unwrap();
            assert_eq!(netifs(), expected(eth_up));
        }
    });
}

/// The mDNS responder binds to the interface it announces, and hears and sends on that one only
#[test]
fn binds_to_one_interface() {
    run(async |net| {
        let group = Ipv6Addr::new(0xff02, 0, 0, 0, 0, 0, 0, 0xfb);

        let mut peer = bind(&net.peer, 0).await;
        let (mut peer_send, mut peer_recv, mut peer_multicast) = peer.split();
        peer_multicast.join(IpAddr::V6(group)).await.unwrap();

        for (index, port) in [(1, ETH), (2, WIFI)] {
            let mut node = bind(&net.node, index).await;
            let (mut node_send, mut node_recv, mut node_multicast) = node.split();
            node_multicast.join(IpAddr::V6(group)).await.unwrap();
            assert_eq!(net.eth.has_multicast_group(group), port == ETH);
            assert_eq!(net.wifi.has_multicast_group(group), port == WIFI);

            node_send
                .send_to(b"announce", udp(IpAddr::V6(group)))
                .await
                .unwrap();
            assert_eq!(recv(&mut peer_recv).await.ip(), IpAddr::V6(ipv6(port)));

            peer_send
                .send_to(b"query", udp(IpAddr::V6(group)))
                .await
                .unwrap();
            assert_eq!(recv(&mut node_recv).await.ip(), IpAddr::V6(ipv6(PEER)));
            let again = with_timeout(Duration::from_millis(100), node_recv.wait_available()).await;
            assert!(again.is_err(), "the query arrived twice");

            node_multicast.leave(IpAddr::V6(group)).await.unwrap();
        }

        assert!(net
            .node
            .bind(any(PORT), Ipv4Addr::UNSPECIFIED, 3)
            .await
            .is_err());
    });
}

/// The Wifi driver runs over both interfaces, once it has Ethernet, and also when run again
#[test]
fn wifi_driver_runs_over_ethernet_too() {
    struct Task;

    impl WifiTask for Task {
        async fn run<S, N, C, M>(
            &mut self,
            net_stack: S,
            netif: N,
            _net_ctl: C,
            _mdns: M,
        ) -> Result<(), Error>
        where
            S: NetStack,
            N: NetifDiag + NetChangeNotif,
            C: NetCtl + WifiDiag + NetChangeNotif,
            M: Mdns,
        {
            let mut types = Vec::new();
            netif.netifs(&mut |netif| {
                types.push((netif.netif_type, netif.hw_addr[..6].to_vec()));
                Ok(())
            })?;
            assert_eq!(
                types,
                [
                    (InterfaceTypeEnum::Ethernet, mac(ETH).to_vec()),
                    (InterfaceTypeEnum::WiFi, mac(WIFI).to_vec())
                ]
            );

            // One socket for each interface, and the one of the mDNS responder
            let _matter = net_stack.bind(any(PORT), Ipv4Addr::UNSPECIFIED, 0).await?;
            let _mdns = net_stack.bind(any(5353), Ipv4Addr::UNSPECIFIED, 1).await?;

            Ok(())
        }
    }

    let hub = Hub::default();
    let mut eth = hub.port(ETH);
    let context = Box::leak(Box::new(<EmbassyNetContext>::new()));
    let ble_context = Box::leak(Box::new(BtpGattContext::new()));

    let radio = PreexistingWifiRadio::new(
        hub.port(WIFI),
        NoopWirelessNetCtl::new(NetworkType::Wifi),
        (),
    );
    let mut wifi = EmbassyWifi::wrap(
        radio,
        Box::leak(Box::new(StaticPool::<1514, 24>::new())),
        Rand,
        false,
        context,
        ble_context,
    )
    .with_ethernet(&mut eth);

    for _ in 0..10 {
        block_on(WifiDriver::run(&mut wifi, Task)).unwrap();
    }
}

async fn bind<'a>(stack: &EnetStack<'a>, interface: u32) -> EnetSocket<'a> {
    stack
        .bind(any(PORT), Ipv4Addr::UNSPECIFIED, interface)
        .await
        .unwrap()
}

/// Receive one packet, and return where it came from
async fn recv(socket: &mut impl NetworkReceive) -> SocketAddr {
    let (_, addr) = socket.recv_from(&mut [0; 16]).await.unwrap();
    addr.udp().unwrap()
}

/// Not random at all
#[derive(Copy, Clone)]
struct Rand;

impl TryRng for Rand {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(4)
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        Ok(4)
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        dst.fill(4);
        Ok(())
    }
}

fn pool() -> EnetPool<StaticPool<1514, 24>> {
    EnetPool::new(Box::leak(Box::new(StaticPool::new())))
}

fn any(port: u16) -> SocketAddr {
    SocketAddr::V6(SocketAddrV6::new(Ipv6Addr::UNSPECIFIED, port, 0, 0))
}

fn udp(addr: IpAddr) -> Address {
    Address::Udp(SocketAddr::new(addr, PORT))
}

/// The address of `port` in the family of `like`
fn port_of(port: usize, like: IpAddr) -> SocketAddr {
    let ip = match like {
        IpAddr::V4(_) => IpAddr::V4(ipv4(port)),
        IpAddr::V6(_) => IpAddr::V6(ipv6(port)),
    };

    SocketAddr::new(ip, PORT)
}

fn mac(port: usize) -> [u8; 6] {
    [0x02, 0, 0, 0, 0, port as u8 + 1]
}

fn ipv4(port: usize) -> Ipv4Addr {
    Ipv4Addr::new(192, 168, 1, port as u8 + 1)
}

fn ipv6(port: usize) -> Ipv6Addr {
    create_link_local_ipv6(&mac(port))
}

/// The LAN: every frame goes to all the other ports
#[derive(Default)]
struct Hub(Mutex<HubState>);

#[derive(Default)]
struct HubState {
    ports: [PortState; 3],
    /// Every frame sent so far
    log: Vec<Vec<u8>>,
}

#[derive(Default)]
struct PortState {
    unplugged: bool,
    /// The driver takes no packets
    busy: bool,
    frames: VecDeque<Vec<u8>>,
    waker: Option<Waker>,
}

impl PortState {
    fn wake(&mut self) {
        if let Some(waker) = self.waker.take() {
            waker.wake();
        }
    }
}

impl Hub {
    fn port(&self, index: usize) -> Port<'_> {
        Port {
            hub: self,
            index,
            bufs: VecDeque::new(),
        }
    }

    fn set_link(&self, port: usize, up: bool) {
        let port = &mut self.0.lock().unwrap().ports[port];
        port.unplugged = !up;
        port.wake();
    }

    /// Every address was used with one MAC address only, and every MAC address by one port: the
    /// LAN sees two ordinary devices rather than one address that jumps between two places
    fn check_addresses(&self) {
        let mut owners = BTreeMap::new();

        for frame in &self.0.lock().unwrap().log {
            let addr = match [frame[12], frame[13]] {
                [0x08, 0x06] => &frame[28..32],
                [0x08, 0x00] => &frame[26..30],
                [0x86, 0xdd] => &frame[22..38],
                other => panic!("ethertype {other:?}"),
            };

            if addr.iter().any(|byte| *byte != 0) {
                let owner = owners.entry(addr.to_vec()).or_insert(frame[6..12].to_vec());
                assert_eq!(*owner, frame[6..12], "{addr:?} has two MAC addresses");
            }
        }

        assert!(!owners.is_empty());
    }
}

struct Port<'a> {
    hub: &'a Hub,
    index: usize,
    bufs: VecDeque<DriverBuf>,
}

impl Port<'_> {
    fn with<R>(&self, f: impl FnOnce(&mut PortState) -> R) -> R {
        f(&mut self.hub.0.lock().unwrap().ports[self.index])
    }
}

impl Driver for Port<'_> {
    fn capabilities(&self) -> Capabilities {
        let mut caps = Capabilities::default();
        caps.max_transmission_unit = 1514;

        caps
    }

    fn hardware_address(&self) -> HardwareAddress {
        HardwareAddress::Ethernet(mac(self.index))
    }

    fn link_state(&mut self) -> LinkState {
        if self.with(|port| port.unplugged) {
            LinkState::Down
        } else {
            LinkState::Up
        }
    }

    fn register_waker(&mut self, waker: &Waker) -> Result<(), NotSupported> {
        self.with(|port| port.waker = Some(waker.clone()));

        Ok(())
    }

    fn rx_wanted(&mut self) -> RxWanted {
        RxWanted {
            count: 4 - self.bufs.len(),
            starved: self.bufs.is_empty(),
        }
    }

    fn rx_give(&mut self, buf: DriverBuf) {
        self.bufs.push_back(buf);
    }

    fn receive(&mut self) -> Option<DriverBuf> {
        if self.bufs.is_empty() {
            return None;
        }

        let frame = self.with(|port| port.frames.pop_front())?;
        let mut buf = self.bufs.pop_front()?;
        buf.storage_mut()[..frame.len()].copy_from_slice(&frame);
        buf.set_len(frame.len());

        Some(buf)
    }

    fn can_transmit(&mut self) -> bool {
        !self.with(|port| port.busy)
    }

    fn transmit(&mut self, buf: DriverBuf) -> Result<(), DriverBuf> {
        if !self.can_transmit() {
            return Err(buf);
        }

        let mut hub = self.hub.0.lock().unwrap();
        let HubState { ports, log } = &mut *hub;

        assert_eq!(
            buf[6..12],
            mac(self.index),
            "sent with the MAC address of another port"
        );

        if !ports[self.index].unplugged {
            for (index, port) in ports.iter_mut().enumerate() {
                if index != self.index && !port.unplugged {
                    port.frames.push_back(buf.to_vec());
                    port.wake();
                }
            }

            log.push(buf.to_vec());
        }

        Ok(())
    }
}
