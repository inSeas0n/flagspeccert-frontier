<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg" />
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg" />
    <img alt="FlagSpecCert v1.0.0 — Proof-Carrying Flag Algebras & Spectral Graph Certifier" src="assets/hero-light.svg" width="900" />
  </picture>
</p>

<p align="center">
  <a href="lean/lean-toolchain"><img alt="Lean 4.37.0 Pure Init" src="https://img.shields.io/badge/Lean-4.37.0%20Pure%20Init-1A73E8?style=flat-square" /></a>
  <a href="formalization.yaml"><img alt="Palomar 5/5 Kernels" src="https://img.shields.io/badge/Palomar-5%2F5%20Kernels-00A859?style=flat-square" /></a>
  <a href="proofs/symbolic/verify_flagspec_z3.py"><img alt="Z3 40/40 Checks" src="https://img.shields.io/badge/Z3-40%2F40%20Exact-7C3AED?style=flat-square" /></a>
  <a href="LICENSE"><img alt="License MIT + CC0-1.0 + CC-BY-4.0" src="https://img.shields.io/badge/License-MIT%20%2B%20CC0--1.0%20%2B%20CC--BY--4.0-34A853?style=flat-square" /></a>
  <a href="https://doi.org/10.5281/zenodo.25338354"><img alt="Zenodo DOI 10.5281/zenodo.25338354" src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25338354-1A73E8?style=flat-square" /></a>
  <a href="https://orcid.org/0009-0007-1081-324X"><img alt="ORCID 0009-0007-1081-324X" src="https://img.shields.io/badge/ORCID-0009--0007--1081--324X-5F6368?style=flat-square" /></a>
</p>

# FlagSpecCert (`v1.0.0`)

**FlagSpecCert** is a zero-float, proof-carrying verifier unifying five extremal and spectral graph pillars over one shared exact-rational `LDL^T` positive-semidefinite kernel in **Pure-`Init` Lean `4.37.0`** (`0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`, axioms `⊆ {propext, Quot.sound}`), backed by **40/40 Z3** symbolic checks, **Clarabel-to-Exact-Q** SDP rationalization, **46/46 (`100%`)** 3-way semantic-fidelity parity, and **0 B GPU** execution.

## Five Verified Pillars (`FS1`–`FS5`)

| Pillar | Mathematical Domain | Machine-Checked Headline Results | Refuted Failure Modes (`BUG1`–`BUG5`) |
| :---: | :--- | :--- | :--- |
| **`FS1`** | **Flag Algebras** (`arXiv:2607.23500`) | Mantel chain rule & CS-PSD (`p(K2) <= 1/2`), `K4`-free Turan (`<= 2/3`), Erdos pentagon (`<= 24/625` 3-block `LDL^T` + `C5` blowup tightness) | `BUG1a` dropped CS-PSD / broken norm (`7/12`); `BUG1b` negative pivot `d_i < 0` |
| **`FS2`** | **Local Flag Densities** (`arXiv:2607.12461`) | Exact 16-vertex 5-regular triangle-free Clebsch (`P(Cl) = 192`), parametric `k`-blowup invariance `12/625 <= 2073/100000 < 1/40`, local double-counting | `BUG2a` forged ceiling `1/60 < 12/625`; `BUG2b` non-triangle-free `K5`/`K7` witnesses |
| **`FS3`** | **Lovasz-Theta Dual SDPs** (`arXiv:2609.30064`) | General `lam I - M = LDL^T >= 0 => alpha(G) <= lam`, primal-dual weak duality, `C5` (`a=-3/8, lam=9/4 => alpha <= 2`), Clarabel-to-exact-Q up to `G(32, 1/2)` | `BUG3a` dropped non-edge `M[0,2]=0` (`9/5`); `BUG3b` `-1e-9` float mirage / asymmetry |
| **`FS4`** | **Ramanujan 2-Lifts & Garland Links** (`arXiv:2610.39485`, `2603.06156`) | Bilu-Linial `H2` conjugation `A(G_s) ~ A_G (+) A_s`, exact `4(d-1)I - A_s^2 = LDL^T`, switching-gauge canonicalizer, `K4`/Petersen/`K6` towers, Garland `gamma < 1/2` | `BUG4a` `K4` 2-edge gauge trap (`-A_{K4}`, `-37/9`) & all-`+1` lift; `BUG4b` `gamma >= 1/2` |
| **`FS5`** | **Second-Gap `tau`-Cheeger** (`arXiv:2606.08061`) | `lam_n > 1`, `tau = max(1 - lam_2, lam_n - 1)`, bipartite `tau = 1`, cleared-denom Thm. 1 cut-Rayleigh (`C4` sharp `= 1`), compositional `verifyFlagSpecPipeline` | `BUG5a` bipartite naive `1 - lam_2` collapse; `BUG5b` dropped `-vol(S)/vol(Sbar)` (`RHS=2`) |

## Quickstart & Verification (`0 B` GPU)

```bash
uv sync --extra dev

# 1. Sequential Pure-Init Lean 4.37.0 build, axiom check, Palomar challenge & golden vectors
cd lean
lake build FlagSpecCert Challenge VerifyAxioms -- -D warningAsError=true -D warn.sorry=true -D linter.unusedSimpArgs=true -D linter.unusedVariables=true
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake env lean -D warningAsError=true -D warn.sorry=true Challenge.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
cd ..

# 2. Z3 symbolic suite (40/40), Suites A-D + 12/12 red-team, pytest, ruff, ty
uv run python proofs/symbolic/verify_flagspec_z3.py
uv run python bench/run_all_suites.py
uv run pytest -v
uv run ruff check . && uv run ty check
```

## Law `5A1` Drop-In Shim & CLI

```python
from flagspeccert import audit_graph, build_clebsch_graph

receipt = audit_graph(build_clebsch_graph(), run_lovasz=True, run_local_flag=True, run_cheeger=True)
assert receipt["ok"] and receipt["lovasz_theta"]["alpha_upper_floor"] == 6
```

```bash
uv run flagspeccert verify-golden
uv run flagspeccert certify-lovasz petersen --emit-lean /tmp/petersen_cert.lean
uv run flagspeccert certify-lift k4 --levels 2
uv run flagspeccert certify-cheeger c4
```

## Verification Summary (`artifacts/phase1_report.json`)

- **Pure-`Init` Lean `4.37.0` + Palomar:** `188` positive theorems across `11` modules (`91` theorems audited in `VerifyAxioms.lean`, axioms `⊆ {propext, Quot.sound}`, `0` `Classical.choice`), `10/10` kernel-refuted negative controls (`lean/neg/neg_01..10.lean`, `rc = 1`), and **`5/5` Palomar kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`).
- **3-Way Semantic-Fidelity Parity:** `46/46` (`100.0%`) bit-exact match across `EmitGoldenVectors.lean`, live Python exact-`Q` oracle, and `40/40` Z3 (`QF_LIA`/`QF_NIA`/`QF_NRA`) proofs (`0` `z3.unknown`).
- **Technical Report (6-page 2-Column Edition):** [`paper/main.pdf`](paper/main.pdf) (source [`paper/main.tex`](paper/main.tex) + hybrid Figure 1 [`paper/assets/fig1_flagspeccert_hybrid.pdf`](paper/assets/fig1_flagspeccert_hybrid.pdf), licensed under [CC-BY-4.0](LICENSE-DOCS-CC-BY-4.0)).
- **Suites B, C & D + Red-Team:** Clarabel-to-exact-`Q` `LDL^T` certified `8/8` graphs (`C5` `22361/10000`, Petersen `4`, Clebsch `6`, Paley `13`/`17`, `G(16..32, 1/2)`); `K4`/Petersen/`K6` 2-lift towers + Hilbert-modular mod-`2^n` + Garland octahedron certified; strictly read-only Channel-1 audits (`BB72`/`BB144` Tanner graphs, e-graph connectivity, spherical-code contact subgraphs) passed with `0` external writes; **`12/12` red-team attacks** (`ATK-01..ATK-12`) blocked fail-closed (`0` FN / `0` FP).

## Attribution, Licensing & Disclaimers

- **Author & Archival DOI:** Jordan D. Endres (Independent Researcher · [jordanendres.com](https://jordanendres.com) · [ORCID 0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X) · Zenodo [`10.5281/zenodo.25338354`](https://doi.org/10.5281/zenodo.25338354), Concept [`10.5281/zenodo.25338353`](https://doi.org/10.5281/zenodo.25338353) · `jdendres93@gmail.com`).
- **Licensing:** Code is released under the [MIT License](LICENSE); Lean proofs, golden vectors, and certificates are dedicated to the public domain under [CC0-1.0](LICENSE-DATA-CC0); the technical report and figures (`paper/`) are licensed under [CC-BY-4.0](LICENSE-DOCS-CC-BY-4.0).
- **AI Assistance & Non-Affiliation:** Developed by Jordan D. Endres with AI assistance from Gemini 4 Neon xHigh; all proofs, symbolic checks, and runtime certificates are independently machine-verified. Independent research by Jordan D. Endres; not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.

<!-- fleet:constellation:start -->
---
*Part of the [inSeas0n Research Constellation](https://github.com/inSeas0n/inSeas0n) (`geometry / packing-codes`) · [jordanendres.com](https://jordanendres.com) · [ORCID 0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X)*
<!-- fleet:constellation:end -->
