import FlagSpecCert

open FlagSpecCert.RatQ
open FlagSpecCert.FlagAlgebra

/-- NEG-01 (`BUG1a`): Mantel bound `p(K_2) ≤ 1/2` is FALSE when Cauchy-Schwarz PSD is dropped.
Witness `p0 = 1/8, p1 = 0, p2 = 7/8` satisfies `p0 + p1 + p2 = 1` yet gives `p(K_2) = 7/12 > 1/2`. -/
theorem neg_01_mantel_without_cs_psd :
    le (mantelEdgeDensity (mkQ 1 8) zero (mkQ 7 8)) (mkQ 1 2) := by
  unfold le mantelEdgeDensity mkQ zero add mul
  decide
