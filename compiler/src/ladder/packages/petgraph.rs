//! petgraph = "=0.8.3"
use petgraph::{algo::*, dot::Dot, graph::*, graphmap::*, matrix_graph::MatrixGraph, stable_graph::StableGraph, unionfind::UnionFind, visit::*, Direction};
fn main() {
    let mut g = DiGraph::<&str, u32>::new();
    let n: Vec<_> = ["a", "b", "c", "d", "e", "f"].into_iter().map(|x| g.add_node(x)).collect();
    for (a, b, w) in [(0, 1, 7), (0, 2, 9), (0, 5, 14), (1, 2, 10), (1, 3, 15), (2, 3, 11), (2, 5, 2), (3, 4, 6), (5, 4, 9)] { g.add_edge(n[a], n[b], w); }
    let mut d: Vec<_> = dijkstra(&g, n[0], None, |e| *e.weight()).into_iter().map(|(k, v)| (g[k], v)).collect(); d.sort();
    println!("{d:?} {:?}", astar(&g, n[0], |x| x == n[4], |e| *e.weight(), |_| 0));
    println!("{:?} {} {:?}", toposort(&g, None), is_cyclic_directed(&g), bellman_ford(&g.map(|_, n| *n, |_, w| *w as f64), n[0]).unwrap().distances);
    println!("{:?}", Dot::new(&g));
    g.add_edge(n[4], n[2], 1);
    println!("{:?} {:?} {:?}", tarjan_scc(&g), kosaraju_scc(&g), toposort(&g, None).is_err());
    let mut v = vec![]; let mut dfs = Dfs::new(&g, n[1]); while let Some(x) = dfs.next(&g) { v.push(g[x]); }
    let mut bfs = Bfs::new(&g, n[0]); while let Some(x) = bfs.next(&g) { v.push(g[x]); } println!("{v:?}");
    println!("{:?} {:?}", g.neighbors_directed(n[2], Direction::Incoming).collect::<Vec<_>>(), dominators::simple_fast(&g, n[0]).immediate_dominator(n[4]));
    println!("{:?} {} {}", g.remove_node(n[1]), g.node_count(), g.edge_count());
    let mst = UnGraph::<u8, f32>::from_edges([(0, 1, 0.5), (1, 2, 2.0), (0, 2, 1.5), (2, 3, 0.1)]);
    println!("{:?} {}", min_spanning_tree(&mst).filter_map(|e| if let petgraph::data::Element::Edge { source, target, weight } = e { Some((source, target, weight)) } else { None }).collect::<Vec<_>>(), connected_components(&mst));
    let m: DiGraphMap<char, i8> = [('x', 'y', 1), ('y', 'z', 2), ('x', 'z', 3)].into_iter().collect(); println!("{m:?} {:?} {:?}", m.edges('x').collect::<Vec<_>>(), m.contains_edge('z', 'x'));
    let mut s = StableGraph::<u8, ()>::new(); let a = s.add_node(1); let b = s.add_node(2); s.add_edge(a, b, ()); s.remove_node(a); println!("{:?} {:?}", s.node_indices().collect::<Vec<_>>(), s.add_node(9));
    let mut x = MatrixGraph::<(), u8>::new(); let p = x.add_node(()); let q = x.add_node(()); x.add_edge(p, q, 4); println!("{} {}", x.has_edge(p, q), x.has_edge(q, p));
    let mut u = UnionFind::<usize>::new(6); u.union(0, 3); u.union(3, 5); println!("{:?} {}", u.clone().into_labeling(), u.equiv(0, 5));
    println!("{} {:?}", is_isomorphic(&mst, &mst.clone()), all_simple_paths::<Vec<_>, _, std::hash::RandomState>(&g, NodeIndex::new(0), NodeIndex::new(4), 0, None).count());
}
