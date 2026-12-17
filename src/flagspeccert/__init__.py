"""FlagSpecCert v1.0.0 — Proof-Carrying Flag Algebras, Local Flag Densities,
Lovasz-Theta Dual SDPs, Ramanujan 2-Lift Towers & Second-Gap Cheeger Certifier.
"""

from __future__ import annotations

from .cheeger_tau import (
    exact_cut_rayleigh_rhs,
    find_certified_cheeger_cut,
    is_bipartite_exact,
    tau_max_exact,
    verify_cheeger_cut_bound,
    verify_tau_report,
)
from .flag_algebra import (
    verify_c5_blowup_tightness,
    verify_erdos_pentagon,
    verify_k4_free_turan,
    verify_mantel_certificate,
    verify_multi_block_flag_cert,
)
from .ir import GoldenVector, GraphSpec, VerificationVerdict
from .local_flag import (
    CLEBSCH_RATIO_EXACT,
    LOCAL_FLAG_SIMPLE_BOUND,
    LOCAL_FLAG_TIGHT_BOUND,
    build_clebsch_blowup,
    build_clebsch_graph,
    verify_clebsch_blowup,
    verify_clebsch_combinatorics,
    verify_local_flag_pentagon_bound,
)
from .lovasz_theta import (
    build_c5_canonical_dual,
    synthesize_lovasz_dual_clarabel,
    verify_lovasz_dual_exact,
    verify_lovasz_weak_duality_exact,
)
from .oracle import evaluate_all_golden_vectors_live
from .ramanujan_lift import (
    build_ramanujan_lift_tower,
    canonicalize_switching_gauge,
    search_ramanujan_2lift,
    verify_garland_link_complex,
    verify_ramanujan_lift_exact,
)
from .rat_ldlt import exact_ldlt_factor, verify_ldlt_exact
from .shim import audit_graph, ingest_egraph_dump, ingest_graph, ingest_tanner_matrix
from .verify import verify_golden_vectors_artifact, verify_three_way_parity

__version__ = "1.0.0"

__all__ = [
    "CLEBSCH_RATIO_EXACT",
    "LOCAL_FLAG_SIMPLE_BOUND",
    "LOCAL_FLAG_TIGHT_BOUND",
    "GoldenVector",
    "GraphSpec",
    "VerificationVerdict",
    "__version__",
    "audit_graph",
    "build_c5_canonical_dual",
    "build_clebsch_blowup",
    "build_clebsch_graph",
    "build_ramanujan_lift_tower",
    "canonicalize_switching_gauge",
    "evaluate_all_golden_vectors_live",
    "exact_cut_rayleigh_rhs",
    "exact_ldlt_factor",
    "find_certified_cheeger_cut",
    "ingest_egraph_dump",
    "ingest_graph",
    "ingest_tanner_matrix",
    "is_bipartite_exact",
    "search_ramanujan_2lift",
    "synthesize_lovasz_dual_clarabel",
    "tau_max_exact",
    "verify_c5_blowup_tightness",
    "verify_cheeger_cut_bound",
    "verify_clebsch_blowup",
    "verify_clebsch_combinatorics",
    "verify_erdos_pentagon",
    "verify_garland_link_complex",
    "verify_golden_vectors_artifact",
    "verify_k4_free_turan",
    "verify_ldlt_exact",
    "verify_local_flag_pentagon_bound",
    "verify_lovasz_dual_exact",
    "verify_lovasz_weak_duality_exact",
    "verify_mantel_certificate",
    "verify_multi_block_flag_cert",
    "verify_ramanujan_lift_exact",
    "verify_tau_report",
    "verify_three_way_parity",
]
