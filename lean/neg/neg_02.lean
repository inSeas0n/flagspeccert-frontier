import FlagSpecCert

open FlagSpecCert.RatQ
open FlagSpecCert.FlagAlgebra

/-- NEG-02 (`BUG1b`): An indefinite Cauchy-Schwarz matrix with negative pivot `d_1 = -1/1000`
MUST be rejected by `verifyLdltFast`; asserting acceptance fails genuine kernel elaboration. -/
theorem neg_02_negative_pivot_ldlt_accepted :
    verifyLdltFast 2 bug1bMatrix bug1bL bug1bD = true := by
  decide
