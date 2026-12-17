import FlagSpecCert

open FlagSpecCert.RatQ
open FlagSpecCert.FlagAlgebra
open FlagSpecCert.RamanujanLift

/-- NEG-07 (`BUG4a`): The `K_4` 2-disjoint-edge gauge trap is switching-equivalent to `-A_{K_4}`
and violates `8 I_4 - A_s^2 ⪰ 0` at `y = (-3, -1, 8/3, 3)` (`-37/9 < 0`). -/
theorem neg_07_k4_two_edge_gauge_trap_psd :
    le zero (quadForm 4 (ramanujanDefect 4 3 (signedAdjMat 4 k4Adj k4TwoEdgeSign)) k4TrapSpecVec) := by
  unfold le zero quadForm ramanujanDefect scalIdent matSq matMul signedAdjMat
  unfold k4Adj k4TwoEdgeSign k4TrapSpecVec sumFin sub add neg mul ofNat ofInt mkQ
  decide
