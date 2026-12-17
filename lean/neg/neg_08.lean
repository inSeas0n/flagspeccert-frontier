import FlagSpecCert

open FlagSpecCert.RatQ
open FlagSpecCert.FlagAlgebra
open FlagSpecCert.RamanujanLift

/-- NEG-08 (`BUG4a`/`BUG4b`): All-`+1` trivial lift violates `8 I_4 - A_G^2 ⪰ 0` on `1` (`-4 < 0`)
and Garland trickle-down fails at `γ = 3/5 ≥ 1/2`. -/
theorem neg_08_garland_above_half_accepted :
    verifyGarlandThreshold (mkQ 3 5) = true := by
  decide
