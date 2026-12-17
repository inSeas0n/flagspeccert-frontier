import FlagSpecCert

open FlagSpecCert.RatQ
open FlagSpecCert.FlagAlgebra
open FlagSpecCert.LocalFlag

/-- NEG-03 (`BUG2a`): Forged pentagon ceiling `1/60` is strictly below the Clebsch witness `12/625`. -/
theorem neg_03_clebsch_below_1_60 :
    le (clebschBlowupRatio 1 (by decide)) (mkQ 1 60) := by
  unfold le clebschBlowupRatio mkQ
  decide
