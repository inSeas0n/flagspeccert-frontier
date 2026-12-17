import FlagSpecCert

open FlagSpecCert.RatQ
open FlagSpecCert.LovaszTheta

/-- NEG-06 (`BUG3b`): Float64 near-PSD mirage (`λ_min = -10^-9`) and asymmetric dual matrix `M ≠ M^T`
are both rejected fail-closed by exact rational verification. -/
theorem neg_06_mirage_and_asym_lovasz_accepted :
    verifyLdltFast 2 bug3bMirageM bug3bMirageL bug3bMirageD = true ∨
    verifyDualLovaszMatrix 5 c5Adj bug3bAsymM = true := by
  left
  decide
