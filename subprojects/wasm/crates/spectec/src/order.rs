//! The order of definitions: what uses something comes after it.

use crate::il::*;

/// Puts definitions after what they use, and those that use each other into one group.
pub fn recursify(ds: Vec<Def>) -> Result<Vec<Def>, Error> {
    ordered(ds, free_def)
}

/// The same definitions in an order where a grammar is also after what its equations use. The official tool leaves equations out,
/// so `recursify` does not look at them.
pub fn with_equations(ds: &[Def], leads_to: LeadsTo) -> Result<Vec<Def>, Error> {
    let all = ds.iter().flat_map(|d| if let RecD(ds) = &d.it { ds.clone() } else { vec![d.clone()] });
    ordered(all.collect(), |d| used(d, leads_to))
}

/// The grammar that derives what the equations of the one with this name stand for, if it is another one.
pub type LeadsTo = fn(&str) -> Option<&'static str>;

/// What a definition uses, in the equations of grammars too.
pub fn used(d: &Def, leads_to: LeadsTo) -> Sets {
    match &d.it {
        RecD(ds) => all(ds, |d| used(d, leads_to)),
        GramD(x, params, _, _, abbrevs) => {
            let equations = all(abbrevs, |a| {
                let body = free_sym(&a.left).plus(free_sym(&a.right)).plus(free_prems(&a.prems));
                free_params(&a.quants).plus(body.minus(&bound_params(&a.quants)))
            });
            let mut out = free_def(d).plus(equations.minus(&bound_params(params)));
            out.gram.extend(leads_to(&x.it).filter(|_| !abbrevs.is_empty()).map(Name::from));
            out
        }
        _ => free_def(d),
    }
}

fn ordered(ds: Vec<Def>, free: impl Fn(&Def) -> Sets) -> Result<Vec<Def>, Error> {
    let bounds: Vec<Sets> = ds.iter().map(bound_def).collect();
    let frees: Vec<Sets> = ds.iter().map(free).collect();
    let mut origins: [Map<usize>; 4] = Default::default();
    let sorts = |s: &Sets| [s.typ.clone(), s.rel.clone(), s.def.clone(), s.gram.clone()];
    for (i, bound) in bounds.iter().enumerate() {
        for (map, names) in origins.iter_mut().zip(sorts(bound)) {
            names.into_iter().for_each(|x| {
                map.insert(x, i);
            });
        }
    }
    let mut graph = Vec::new();
    for (free, d) in frees.iter().zip(&ds) {
        let mut deps = Vec::new();
        for (map, names) in origins.iter().zip(sorts(free)) {
            for x in names {
                match map.get(&x) {
                    Some(i) => deps.push(*i),
                    None => return error(d.at, format!("type error: `{x}` is not defined")),
                }
            }
        }
        graph.push(deps);
    }
    let mut out = Vec::new();
    for group in components(&graph) {
        let sort = |i: usize| match &ds[i].it {
            TypD(..) => 0,
            RelD(..) => 1,
            DecD(..) => 2,
            GramD(..) => 3,
            _ => 4,
        };
        let first = group[0];
        if group.iter().any(|&i| sort(i) != sort(first) && sort(i) != 4 && sort(first) != 4) {
            let msg = "type error: invalid recursion between definitions of different sort";
            return error(ds[first].at, msg);
        }
        if group.len() == 1 && bounds[first].is_disjoint(&frees[first]) {
            out.push(ds[first].clone());
        } else {
            let members: Vec<Def> = group.iter().map(|&i| ds[i].clone()).collect();
            let at = over(members.iter().map(|d| d.at));
            out.push(ph(RecD(members), at));
        }
    }
    Ok(out)
}

/// The strongly connected components of a graph, each in order, after those they lead to
/// (Tarjan, Depth-first search and linear graph algorithms, 1972).
fn components(graph: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct Search<'a> {
        graph: &'a [Vec<usize>],
        /// The order of the visit and the lowest order reached, for each vertex visited.
        info: Vec<Option<(usize, usize)>>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        visited: usize,
        out: Vec<Vec<usize>>,
    }
    impl Search<'_> {
        fn connect(&mut self, x: usize) {
            let index = self.visited;
            self.visited += 1;
            self.info[x] = Some((index, index));
            self.stack.push(x);
            self.on_stack[x] = true;
            let mut low = index;
            for &y in &self.graph[x] {
                match self.info[y] {
                    None => {
                        self.connect(y);
                        low = low.min(self.info[y].unwrap().1);
                    }
                    Some((index, _)) if self.on_stack[y] => low = low.min(index),
                    Some(_) => {}
                }
            }
            self.info[x] = Some((index, low));
            if low == index {
                let start = self.stack.iter().position(|&y| y == x).unwrap();
                let mut group = self.stack.split_off(start);
                group.iter().for_each(|&y| self.on_stack[y] = false);
                group.sort_unstable();
                self.out.push(group);
            }
        }
    }
    let n = graph.len();
    let mut s = Search {
        graph,
        info: vec![None; n],
        on_stack: vec![false; n],
        stack: vec![],
        visited: 0,
        out: vec![],
    };
    (0..n).for_each(|x| {
        if s.info[x].is_none() {
            s.connect(x);
        }
    });
    s.out
}
