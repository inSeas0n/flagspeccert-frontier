"""Pillar 2 (FS2a / FS2b + BUG2a / BUG2b): Local Flag Algebras & Clebsch Tightness.

Exact finite combinatorial verifier for arXiv:2607.12461:
- FS2a: 16-vertex 5-regular triangle-free Clebsch graph Cl = Cay(F_2^4, {1,2,4,8,15})
  with exact P(Cl) = 192 pentagons and exact k-blowup invariance
  ``P(Cl[k]) / (|Cl[k]| * Delta(Cl[k])^4) = 12/625 <= 2073/100000 < 1/40``.
- FS2b: Triangle-free guard, rooted local-to-global pentagon double counting
  ``sum_v P_loc(v) = 5 P(G)``, and local degree-normalized bounds.
- BUG2a / BUG2b: Rejects forged universal ceilings ``< 12/625`` (e.g., ``1/60``)
  using Clebsch as a counterexample, and rejects non-triangle-free graphs with an
  explicit triangle witness ``(u, v, w)``.
"""

from __future__ import annotations

from fractions import Fraction

from .ir import GraphSpec, VerificationVerdict

CLEBSCH_GENERATORS: tuple[int, ...] = (1, 2, 4, 8, 15)
CLEBSCH_RATIO_EXACT: Fraction = Fraction(12, 625)
LOCAL_FLAG_SIMPLE_BOUND: Fraction = Fraction(1, 40)
LOCAL_FLAG_TIGHT_BOUND: Fraction = Fraction(2073, 100000)


def build_clebsch_graph() -> GraphSpec:
    """Construct the exact 16-vertex 5-regular triangle-free Clebsch graph."""
    edges: list[tuple[int, int]] = []
    for u in range(16):
        for g in CLEBSCH_GENERATORS:
            v = u ^ g
            if u < v:
                edges.append((u, v))
    return GraphSpec(name="clebsch_16", n=16, edges=tuple(edges))


def build_clebsch_blowup(k: int) -> GraphSpec:
    """Construct the exact balanced k-blowup ``Cl[k]`` on ``16k`` vertices."""
    if k < 1:
        raise ValueError(f"Blowup factor k must be >= 1, got {k}")
    base = build_clebsch_graph()
    edges: list[tuple[int, int]] = []
    for u, v in base.edges:
        for a in range(k):
            for b in range(k):
                edges.append((u * k + a, v * k + b))
    return GraphSpec(name=f"clebsch_blowup_k{k}", n=16 * k, edges=tuple(edges))


def find_triangle_witness(graph: GraphSpec) -> tuple[int, int, int] | None:
    """Return the lexicographically smallest triangle ``(u, v, w)`` if any, else ``None``."""
    adj = graph.adj_sets()
    for u in range(graph.n):
        for v in sorted(adj[u]):
            if v <= u:
                continue
            common = adj[u].intersection(adj[v])
            for w in sorted(common):
                if w > v:
                    return (u, v, w)
    return None


def count_rooted_c5(graph: GraphSpec, root: int) -> int:
    """Count undirected 5-cycles containing ``root`` (matches Lean ``countRootedC5``)."""
    adj = graph.adj_sets()
    nbrs = sorted(adj[root])
    ordered_paths = 0
    for b in nbrs:
        for c in adj[b]:
            if c == root:
                continue
            for d in adj[c]:
                if d == root or d == b:
                    continue
                for e in adj[d]:
                    if e == root or e == b or e == c:
                        continue
                    if e in adj[root]:
                        ordered_paths += 1
    assert ordered_paths % 2 == 0
    return ordered_paths // 2


def count_unlabeled_c5(graph: GraphSpec) -> int:
    """Count total undirected 5-cycles ``P(G)`` via exact rooted double counting."""
    total_rooted = sum(count_rooted_c5(graph, u) for u in range(graph.n))
    assert total_rooted % 5 == 0
    return total_rooted // 5


def verify_clebsch_combinatorics() -> VerificationVerdict:
    """Certify Clebsch ``|V|=16, Delta=5, K_3=0, P(Cl)=192`` and ``12/625 <= 1/40``."""
    cl = build_clebsch_graph()
    tri = find_triangle_witness(cl)
    if tri is not None:
        return VerificationVerdict(
            ok=False,
            pillar="BUG2b",
            reason="triangle_witness_detected",
            details={"triangle": list(tri)},
        )
    reg = cl.regular_degree()
    if cl.n != 16 or reg != 5:
        return VerificationVerdict(
            ok=False,
            pillar="FS2a",
            reason="clebsch_degree_mismatch",
            details={"n": cl.n, "regular_degree": reg},
        )
    rooted = [count_rooted_c5(cl, u) for u in range(cl.n)]
    total_rooted = sum(rooted)
    p_cl = total_rooted // 5
    ratio = Fraction(p_cl, cl.n * (reg**4))
    ok = (
        p_cl == 192
        and all(r == 60 for r in rooted)
        and total_rooted == 5 * p_cl
        and ratio == CLEBSCH_RATIO_EXACT
        and ratio <= LOCAL_FLAG_TIGHT_BOUND < LOCAL_FLAG_SIMPLE_BOUND
    )
    return VerificationVerdict(
        ok=ok,
        pillar="FS2a",
        reason="ok" if ok else "clebsch_count_mismatch",
        exact_value=ratio,
        int_witness=p_cl,
        details={
            "n": cl.n,
            "delta": reg,
            "edges": cl.num_edges,
            "rooted_c5_per_vertex": rooted[0],
            "unlabeled_c5": p_cl,
            "ratio": str(ratio),
        },
    )


def verify_clebsch_blowup(k: int, *, enumerate_graph: bool = False) -> VerificationVerdict:
    """Certify exact k-blowup ratio invariance ``P(Cl[k]) / (|Cl[k]| Delta^4) = 12/625``."""
    if k < 1:
        return VerificationVerdict(ok=False, pillar="FS2a", reason="invalid_blowup_factor")
    n_k = 16 * k
    delta_k = 5 * k
    p_k = 192 * (k**5)
    ratio = Fraction(p_k, n_k * (delta_k**4))
    details: dict[str, object] = {
        "k": k,
        "n": n_k,
        "delta": delta_k,
        "pentagons": p_k,
        "ratio": str(ratio),
    }
    if enumerate_graph:
        g = build_clebsch_blowup(k)
        tri = find_triangle_witness(g)
        if tri is not None:
            return VerificationVerdict(
                ok=False,
                pillar="BUG2b",
                reason="blowup_triangle_detected",
                details={"triangle": list(tri)},
            )
        p_enum = count_unlabeled_c5(g)
        details["enumerated_pentagons"] = p_enum
        if p_enum != p_k:
            return VerificationVerdict(
                ok=False,
                pillar="FS2a",
                reason="blowup_enumeration_mismatch",
                details=details,
            )
    ok = ratio == CLEBSCH_RATIO_EXACT and ratio <= LOCAL_FLAG_TIGHT_BOUND < LOCAL_FLAG_SIMPLE_BOUND
    return VerificationVerdict(
        ok=ok,
        pillar="FS2a",
        reason="ok" if ok else "blowup_invariance_failed",
        exact_value=ratio,
        int_witness=p_k,
        details=details,
    )


def verify_local_flag_pentagon_bound(
    graph: GraphSpec,
    *,
    claimed_ceiling: Fraction = LOCAL_FLAG_SIMPLE_BOUND,
    count_pentagons: bool = True,
) -> VerificationVerdict:
    """Verify triangle-free local flag pentagon bound ``P(G) <= claimed_ceiling * |G| * Delta^4``.

    Fail-closed guards:
    - BUG2a: Rejects any claimed universal ceiling ``claimed_ceiling < 12/625`` using
      the Clebsch witness ``Cl[1]`` (``192 / (16 * 5^4) = 12/625``).
    - BUG2b: Rejects any non-triangle-free graph with an explicit ``(u, v, w)`` witness.
    """
    if claimed_ceiling < CLEBSCH_RATIO_EXACT:
        return VerificationVerdict(
            ok=False,
            pillar="BUG2a",
            reason="clebsch_counterexample_refuted",
            exact_value=claimed_ceiling,
            int_witness=192,
            details={
                "claimed_ceiling": str(claimed_ceiling),
                "clebsch_ratio": str(CLEBSCH_RATIO_EXACT),
                "clebsch_pentagons": 192,
            },
        )
    tri = find_triangle_witness(graph)
    if tri is not None:
        details: dict[str, object] = {
            "graph": graph.name,
            "triangle": list(tri),
        }
        p_g = count_unlabeled_c5(graph) if (count_pentagons and graph.n <= 12) else 0
        delta = graph.max_degree()
        ratio = Fraction(p_g, graph.n * (delta**4)) if (graph.n > 0 and delta > 0) else Fraction(0)
        details["pentagons"] = p_g
        details["ratio"] = str(ratio)
        return VerificationVerdict(
            ok=False,
            pillar="BUG2b",
            reason="triangle_witness_detected",
            exact_value=ratio,
            int_witness=p_g,
            details=details,
        )
    delta = graph.max_degree()
    if graph.n == 0 or delta == 0:
        return VerificationVerdict(
            ok=True,
            pillar="FS2b",
            reason="ok",
            exact_value=Fraction(0),
            int_witness=0,
            details={"graph": graph.name, "n": graph.n, "delta": delta, "pentagons": 0},
        )
    p_g = count_unlabeled_c5(graph) if count_pentagons else 0
    ratio = Fraction(p_g, graph.n * (delta**4))
    ok = ratio <= claimed_ceiling
    return VerificationVerdict(
        ok=ok,
        pillar="FS2b",
        reason="ok" if ok else "local_flag_bound_exceeded",
        exact_value=ratio,
        int_witness=p_g,
        details={
            "graph": graph.name,
            "n": graph.n,
            "delta": delta,
            "pentagons": p_g,
            "ratio": str(ratio),
            "claimed_ceiling": str(claimed_ceiling),
        },
    )
