"""Command-line interface for FlagSpecCert v1.0.0 (`flagspeccert`)."""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

from .cheeger_tau import find_certified_cheeger_cut
from .ir import GraphSpec
from .lean_emitter import emit_cheeger_cut_lean, emit_lovasz_dual_lean, emit_ramanujan_lift_lean
from .local_anchor_audit import run_all_channel1_audits
from .local_flag import build_clebsch_graph
from .lovasz_theta import (
    complete_graph,
    cycle_graph,
    paley_graph,
    petersen_graph,
    serialize_lovasz_receipt,
    synthesize_lovasz_dual_clarabel,
)
from .ramanujan_lift import build_ramanujan_lift_tower, serialize_lift_receipt
from .shim import ingest_graph
from .verify import verify_three_way_parity


def _resolve_graph_arg(spec: str) -> GraphSpec:
    low = spec.lower()
    if low == "c4":
        return cycle_graph(4)
    if low == "c5":
        return cycle_graph(5)
    if low == "k4":
        return complete_graph(4)
    if low == "k6":
        return complete_graph(6)
    if low == "petersen":
        return petersen_graph()
    if low == "clebsch":
        return build_clebsch_graph()
    if low.startswith("paley:"):
        return paley_graph(int(low.split(":", 1)[1]))
    p = Path(spec)
    if p.is_file():
        return ingest_graph(p, name=p.stem)
    return ingest_graph(spec)


def _cmd_verify_golden(args: argparse.Namespace) -> int:
    json_path = Path(args.golden)
    sha_path = Path(args.sha256) if args.sha256 else None
    res = verify_three_way_parity(json_path, sha_path)
    print(json.dumps(res, indent=2))
    return 0 if res["ok"] else 1


def _cmd_certify_lovasz(args: argparse.Namespace) -> int:
    g = _resolve_graph_arg(args.graph)
    receipt = synthesize_lovasz_dual_clarabel(g, max_den=args.max_den)
    out: dict[str, Any] = serialize_lovasz_receipt(receipt)
    if args.emit_lean and receipt.verdict.ok and receipt.lam_rat is not None:
        assert receipt.dual_matrix is not None
        assert receipt.lower is not None
        assert receipt.diag is not None
        lean_src = emit_lovasz_dual_lean(
            "EmittedLovaszCert",
            g,
            receipt.lam_rat,
            receipt.dual_matrix,
            receipt.lower,
            receipt.diag,
        )
        Path(args.emit_lean).write_text(lean_src, encoding="utf-8", newline="\n")
        out["emitted_lean"] = str(args.emit_lean)
    print(json.dumps(out, indent=2))
    return 0 if receipt.verdict.ok else 1


def _cmd_certify_lift(args: argparse.Namespace) -> int:
    g = _resolve_graph_arg(args.graph)
    receipts = build_ramanujan_lift_tower(g, levels=args.levels, seed=args.seed)
    ok = all(r.verdict.ok for r in receipts) and len(receipts) == args.levels
    out: dict[str, Any] = {
        "ok": ok,
        "graph": g.name,
        "levels": [serialize_lift_receipt(r) for r in receipts],
    }
    if args.emit_lean and receipts and receipts[0].verdict.ok:
        from .ramanujan_lift import ramanujan_defect_matrix
        from .rat_ldlt import exact_ldlt_factor

        r0 = receipts[0]
        defect = ramanujan_defect_matrix(g, set(r0.negative_edges), degree=r0.degree)
        ldlt = exact_ldlt_factor(defect)
        assert ldlt.ok and ldlt.lower is not None and ldlt.diag is not None
        lean_src = emit_ramanujan_lift_lean(
            "EmittedRamanujanCert",
            g,
            r0.degree,
            set(r0.negative_edges),
            ldlt.lower,
            ldlt.diag,
        )
        Path(args.emit_lean).write_text(lean_src, encoding="utf-8", newline="\n")
        out["emitted_lean"] = str(args.emit_lean)
    print(json.dumps(out, indent=2))
    return 0 if ok else 1


def _cmd_certify_cheeger(args: argparse.Namespace) -> int:
    g = _resolve_graph_arg(args.graph)
    res = find_certified_cheeger_cut(g)
    if args.emit_lean and res.get("ok"):
        # Use simple first-half or bipartite cut for standalone emission
        cut = {i for i in range(g.n // 2)}
        tau = Fraction(res["tau_exact_upper"])
        lean_src = emit_cheeger_cut_lean("EmittedCheegerCert", g, cut, tau)
        Path(args.emit_lean).write_text(lean_src, encoding="utf-8", newline="\n")
        res["emitted_lean"] = str(args.emit_lean)
    print(json.dumps(res, indent=2))
    return 0 if res.get("ok") else 1


def _cmd_audit_anchors(args: argparse.Namespace) -> int:
    res = run_all_channel1_audits(
        qldpc_root=args.qldpc_root,
        egglog_root=args.egglog_root,
        spherical_root=args.spherical_root,
    )
    print(json.dumps(res, indent=2))
    return 0 if res["ok"] else 1


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="flagspeccert",
        description="FlagSpecCert v1.0.0 — Zero-Float Proof-Carrying Graph & Spectral Certifier",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_gv = sub.add_parser(
        "verify-golden", help="Verify golden_vectors.json SHA-256 and 3-way parity"
    )
    p_gv.add_argument("--golden", default="artifacts/golden_vectors.json")
    p_gv.add_argument("--sha256", default=None)
    p_gv.set_defaults(func=_cmd_verify_golden)

    p_lov = sub.add_parser(
        "certify-lovasz", help="Synthesize and exact-Q LDL^T certify Lovasz-Theta"
    )
    p_lov.add_argument("graph", help="Built-in name (c5, petersen, clebsch, paley:13) or JSON path")
    p_lov.add_argument("--max-den", type=int, default=10_000)
    p_lov.add_argument("--emit-lean", default=None)
    p_lov.set_defaults(func=_cmd_certify_lovasz)

    p_lift = sub.add_parser("certify-lift", help="Certify Bilu-Linial Ramanujan 2-lift tower")
    p_lift.add_argument("graph", help="Built-in regular graph (k4, petersen, k6) or JSON path")
    p_lift.add_argument("--levels", type=int, default=2)
    p_lift.add_argument("--seed", type=int, default=42)
    p_lift.add_argument("--emit-lean", default=None)
    p_lift.set_defaults(func=_cmd_certify_lift)

    p_ch = sub.add_parser("certify-cheeger", help="Certify exact second-gap tau-Cheeger cut bound")
    p_ch.add_argument("graph", help="Built-in graph (c4, c5, petersen, clebsch) or JSON path")
    p_ch.add_argument("--emit-lean", default=None)
    p_ch.set_defaults(func=_cmd_certify_cheeger)

    p_anc = sub.add_parser("audit-anchors", help="Run strictly read-only Channel-1 local audits")
    p_anc.add_argument("--qldpc-root", default=None)
    p_anc.add_argument("--egglog-root", default=None)
    p_anc.add_argument("--spherical-root", default=None)
    p_anc.set_defaults(func=_cmd_audit_anchors)

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    sys.exit(main())
