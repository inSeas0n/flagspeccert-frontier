import FlagSpecCert

open FlagSpecCert.RatQ
open FlagSpecCert.FlagAlgebra
open FlagSpecCert.CheegerTau

/-- NEG-10 (`BUG5b`): Omitting `-vol(S)/vol(S̄)` inflates the `C_4` cut-Rayleigh RHS to `2 > 1 = τ^2`. -/
theorem neg_10_broken_cut_rayleigh_le_one :
    le (brokenCheegerCutRhs 4 c4Adj (graphDeg 4 c4Adj) c4_deg_pos c4Cut c4_cutVol_pos c4_cutCompVol_pos) one := by
  unfold brokenCheegerCutRhs cutQuadSum cutEdgeDeg totalVol cutVol cutCompVol graphDeg c4Adj c4Cut
  unfold sumFin sumNat le mul divNat invNat one ofNat
  decide
