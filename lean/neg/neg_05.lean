import FlagSpecCert

open FlagSpecCert.RatQ
open FlagSpecCert.FlagAlgebra
open FlagSpecCert.LovaszTheta

/-- NEG-05 (`BUG3a`): Dropping non-edge constraint `M[0,2] = 1` on `C_5` is rejected by
`verifyDualLovaszMatrix`, and `α(C_5) = 2` refutes the fake ceiling `9/5`. -/
theorem neg_05_c5_dropped_nonedge_accepted :
    verifyDualLovaszMatrix 5 c5Adj bug3aDropOneM = true ∧
    le (ofNat (indepCard 5 c5IndepWitness)) (mkQ 9 5) := by
  refine ⟨?_, ?_⟩
  · decide
  · unfold le ofNat indepCard c5IndepWitness sumNat mkQ
    decide
