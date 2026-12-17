import FlagSpecCert.RatQ
import FlagSpecCert.FlagAlgebra
import FlagSpecCert.LocalFlag
import FlagSpecCert.LovaszTheta
import FlagSpecCert.RamanujanLift
import FlagSpecCert.CheegerTau
import FlagSpecCert.GoldenVectors

/-!
# FlagSpecCert — Root Umbrella Module

Re-exports all 7 Pure-`Init` Lean `4.37.0` verification modules of `FlagSpecCert v1.0.0`:
* `FlagSpecCert.RatQ` — Exact rational arithmetic and `LDL^T` PSD soundness
* `FlagSpecCert.FlagAlgebra` — Pillar 1 (`FS1a` Mantel, `FS1b` `K4`-free Turán & Erdős `C5` `24/625`)
* `FlagSpecCert.LocalFlag` — Pillar 2 (`FS2a` `Fin 16` Clebsch graph `12/625`, `FS2b` local flag bounds)
* `FlagSpecCert.LovaszTheta` — Pillar 3 (`FS3a` Lovász-Theta dual SDP & `C5` `9/4`, `FS3b` weak duality)
* `FlagSpecCert.RamanujanLift` — Pillar 4 (`FS4a` Bilu–Linial `H_2` 2-lifts & gauge trap, `FS4b` Garland)
* `FlagSpecCert.CheegerTau` — Pillar 5 (`FS5a` Prop. 1 `τ`, `FS5b` Thm. 1 cut-Rayleigh & compositional gate)
* `FlagSpecCert.GoldenVectors` — Pure-`Init` SHA-256, canonical JSON & 46 executable golden vectors
-/
