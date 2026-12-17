import FlagSpecCert

open FlagSpecCert.RatQ
open FlagSpecCert.FlagAlgebra
open FlagSpecCert.CheegerTau

/-- NEG-09 (`BUG5a`): On a bipartite graph (`λ_2 = 1/4, λ_n = 2`), naive `1 - λ_2 = 3/4`
does NOT equal `τ = max(1 - λ_2, λ_n - 1) = 1`. -/
theorem neg_09_bipartite_naive_gap_eq_tau :
    equiv (sub one (mkQ 1 4)) (tauMax (mkQ 1 4) (ofInt 2)) := by
  unfold equiv tauMax decLe sub add neg mkQ one ofInt
  decide
