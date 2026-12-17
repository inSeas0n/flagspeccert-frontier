import FlagSpecCert.RatQ

/-!
# FlagSpecCert.FlagAlgebra — Pillar 1 (`FS1a` / `FS1b` + `BUG1a` / `BUG1b`)

Pure-`Init` constructive formalization of Razborov flag algebras (`arXiv:2607.23500`):
* **`FS1a`:** Mantel chain rule (`p(K2) = (1/3) p(F1) + (2/3) p(F2)`), exact Cauchy-Schwarz
  identity `1/2 - p(K2) = (1/2)[[(e1 - e0)^2]] + (1/3) p(F1)`, balanced bipartite Turán
  sharpness, and finite triangle-free graph Mantel bound `4 |E| ≤ n^2`.
* **`FS1b`:** General multi-block rational `LDL^T` flag-algebra PSD verifier with constructive
  soundness (`flag_psd_two_block_sound`, `flag_psd_three_block_sound`), concrete exact-`Q`
  certificates for `K4`-free Turán (`π(K2; K4) ≤ 2/3`) and Erdős's pentagon conjecture
  (`π(C5; K3) ≤ 24/625`) with balanced `C5`-blowup sharpness.
* **`BUG1a` / `BUG1b`:** Explicit counterexample witnesses for broken density normalization
  (`sum p_i ≠ 1`) and negative PSD Gram pivot (`D_0 = -1/1000 < 0`).
-/

namespace FlagSpecCert.FlagAlgebra

open FlagSpecCert.RatQ

/-- Shorthand rational constructor `p / q` (requires `0 < d`, discharged automatically by `decide` on literals). -/
def mkQ (n : Int) (d : Nat) (h : 0 < d := by decide) : RatQ := ⟨n, d, h⟩

/-! ## `FS1a`: Mantel Chain Rule, Cauchy-Schwarz PSD Identity & Finite Mantel Bound -/

/-- Edge density `p(K2) = (1/3) p(F1) + (2/3) p(F2)` in 3-vertex triangle-free graphs. -/
def mantelEdgeDensity (p0 p1 p2 : RatQ) : RatQ :=
  add (mul (mkQ 0 1) p0) (add (mul (mkQ 1 3) p1) (mul (mkQ 2 3) p2))

/-- Rooted unlabeling `[[e0^2]] = p(F0) + (1/3) p(F1)`. -/
def mantelRootedE0Sq (p0 p1 : RatQ) : RatQ :=
  add p0 (mul (mkQ 1 3) p1)

/-- Rooted unlabeling `[[e0 * e1]] = (1/3) p(F1) + (1/3) p(F2)`. -/
def mantelRootedE0E1 (p1 p2 : RatQ) : RatQ :=
  add (mul (mkQ 1 3) p1) (mul (mkQ 1 3) p2)

/-- Rooted unlabeling `[[e1^2]] = (1/3) p(F2)`. -/
def mantelRootedE1Sq (p2 : RatQ) : RatQ :=
  mul (mkQ 1 3) p2

/-- Rooted Cauchy-Schwarz unlabeling `[[(e1 - e0)^2]] = [[e1^2]] - 2[[e0*e1]] + [[e0^2]]`. -/
def mantelCSUnlabel (p0 p1 p2 : RatQ) : RatQ :=
  sub (add (mantelRootedE1Sq p2) (mantelRootedE0Sq p0 p1))
      (mul (ofInt 2) (mantelRootedE0E1 p1 p2))

/-- Executable normalization check `p0 + p1 + p2 = 1 ∧ p0 ≥ 0 ∧ p1 ≥ 0 ∧ p2 ≥ 0`. -/
def verifyMantelNormalized (p0 p1 p2 : RatQ) : Bool :=
  decLe zero p0 && decLe zero p1 && decLe zero p2 &&
  decEquiv (add (add p0 p1) p2) one

private theorem int_cancel_243_486 (a b c : Int) :
    243 * c + (729 * a + 243 * b) + (-(486 * b) + -(486 * c)) =
    729 * a + -(243 * b) + -(243 * c) := by
  have h486 : ∀ z : Int, -(486 * z) = -(243 * z) + -(243 * z) := fun z => by
    have h2 : (486 : Int) = 243 + 243 := rfl
    rw [h2, Int.add_mul, Int.neg_add]
  rw [h486 b, h486 c]
  have rearr : 243 * c + (729 * a + 243 * b) + (-(243 * b) + -(243 * b) + (-(243 * c) + -(243 * c))) =
      729 * a + (243 * b + -(243 * b)) + -(243 * b) + (243 * c + -(243 * c)) + -(243 * c) := by
    simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]
  rw [rearr, Int.add_right_neg, Int.add_zero, Int.add_right_neg, Int.add_zero]

private theorem int_cancel_3_6 (a b c : Int) :
    9 * a + (-(3 * b) + -(3 * c)) + 6 * b = 9 * a + 3 * b + -(3 * c) := by
  have h6 : 6 * b = 3 * b + 3 * b := by
    have h : (6 : Int) = 3 + 3 := rfl
    rw [h, Int.add_mul]
  rw [h6]
  have rearr : 9 * a + (-(3 * b) + -(3 * c)) + (3 * b + 3 * b) =
      9 * a + (3 * b + -(3 * b)) + 3 * b + -(3 * c) := by
    simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]
  rw [rearr, Int.add_right_neg, Int.add_zero]

private theorem int_cancel_mantel_mid (a b c : Int) :
    9 * (a + b + c) - 6 * b - 12 * c = 9 * a + 3 * b - 3 * c := by
  simp only [Int.mul_add, Int.sub_eq_add_neg]
  have h9b : 9 * b = 6 * b + 3 * b := by
    have h : (9 : Int) = 6 + 3 := rfl
    rw [h, Int.add_mul]
  have h12c : -(12 * c) = -(9 * c) + -(3 * c) := by
    have h : (12 : Int) = 9 + 3 := rfl
    rw [h, Int.add_mul, Int.neg_add]
  rw [h9b, h12c]
  have rearr : 9 * a + (6 * b + 3 * b) + 9 * c + -(6 * b) + (-(9 * c) + -(3 * c)) =
      9 * a + (6 * b + -(6 * b)) + 3 * b + (9 * c + -(9 * c)) + -(3 * c) := by
    simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]
  rw [rearr, Int.add_right_neg, Int.add_zero, Int.add_right_neg, Int.add_zero]

/--
**Theorem (`FS1a` — Mantel CS Unlabeling Formula):**
`[[(e1 - e0)^2]] = p(F0) - (1/3) p(F1) - (1/3) p(F2)` identically over `RatQ`.
-/
theorem mantel_cs_unlabel_formula (p0 p1 p2 : RatQ) :
    equiv (mantelCSUnlabel p0 p1 p2)
          (sub p0 (add (mul (mkQ 1 3) p1) (mul (mkQ 1 3) p2))) := by
  unfold mantelCSUnlabel mantelRootedE1Sq mantelRootedE0Sq mantelRootedE0E1
  unfold equiv sub add neg mul mkQ ofInt
  dsimp only
  simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul]
  let A : Int := p0.num * (p1.den : Int) * (p2.den : Int)
  let B : Int := p1.num * (p0.den : Int) * (p2.den : Int)
  let C : Int := p2.num * (p0.den : Int) * (p1.den : Int)
  let K : Int := (p0.den : Int) * (p1.den : Int) * (p1.den : Int) * (p2.den : Int) * (p2.den : Int)
  have hLHS :
      ((p2.num * ((p0.den : Int) * (3 * (p1.den : Int))) +
          (p0.num * (3 * (p1.den : Int)) + p1.num * (p0.den : Int)) * (3 * (p2.den : Int))) *
        (3 * (p1.den : Int) * (3 * (p2.den : Int))) +
      -(2 * (p1.num * (3 * (p2.den : Int)) + p2.num * (3 * (p1.den : Int)))) *
        (3 * (p2.den : Int) * ((p0.den : Int) * (3 * (p1.den : Int))))) *
      ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int)))) =
      729 * (A * K) - 243 * (B * K) - 243 * (C * K) := by
    simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.sub_eq_add_neg, Int.neg_add]
    have t1 : p2.num * ((p0.den : Int) * (3 * (p1.den : Int))) * (3 * (p1.den : Int) * (3 * (p2.den : Int))) * ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int)))) =
        243 * (C * K) := by
      dsimp only [C, K]
      have : (3 : Int) * (3 * 3) * (3 * 3) = 243 := rfl
      calc _ = (3 * (3 * 3) * (3 * 3)) * ((p2.num * (p0.den : Int) * (p1.den : Int)) * ((p0.den : Int) * (p1.den : Int) * (p1.den : Int) * (p2.den : Int) * (p2.den : Int))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = _ := by rw [this]
    have t2 : p0.num * (3 * (p1.den : Int)) * (3 * (p2.den : Int)) * (3 * (p1.den : Int) * (3 * (p2.den : Int))) * ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int)))) =
        729 * (A * K) := by
      dsimp only [A, K]
      have : (3 : Int) * 3 * (3 * 3) * (3 * 3) = 729 := rfl
      calc _ = (3 * 3 * (3 * 3) * (3 * 3)) * ((p0.num * (p1.den : Int) * (p2.den : Int)) * ((p0.den : Int) * (p1.den : Int) * (p1.den : Int) * (p2.den : Int) * (p2.den : Int))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = _ := by rw [this]
    have t3 : p1.num * (p0.den : Int) * (3 * (p2.den : Int)) * (3 * (p1.den : Int) * (3 * (p2.den : Int))) * ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int)))) =
        243 * (B * K) := by
      dsimp only [B, K]
      have : (3 : Int) * (3 * 3) * (3 * 3) = 243 := rfl
      calc _ = (3 * (3 * 3) * (3 * 3)) * ((p1.num * (p0.den : Int) * (p2.den : Int)) * ((p0.den : Int) * (p1.den : Int) * (p1.den : Int) * (p2.den : Int) * (p2.den : Int))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = _ := by rw [this]
    have t4 : 2 * (p1.num * (3 * (p2.den : Int))) * (3 * (p2.den : Int) * ((p0.den : Int) * (3 * (p1.den : Int)))) * ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int)))) =
        486 * (B * K) := by
      dsimp only [B, K]
      have : (2 : Int) * 3 * (3 * 3) * (3 * 3) = 486 := rfl
      calc _ = (2 * 3 * (3 * 3) * (3 * 3)) * ((p1.num * (p0.den : Int) * (p2.den : Int)) * ((p0.den : Int) * (p1.den : Int) * (p1.den : Int) * (p2.den : Int) * (p2.den : Int))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = _ := by rw [this]
    have t5 : 2 * (p2.num * (3 * (p1.den : Int))) * (3 * (p2.den : Int) * ((p0.den : Int) * (3 * (p1.den : Int)))) * ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int)))) =
        486 * (C * K) := by
      dsimp only [C, K]
      have : (2 : Int) * 3 * (3 * 3) * (3 * 3) = 486 := rfl
      calc _ = (2 * 3 * (3 * 3) * (3 * 3)) * ((p2.num * (p0.den : Int) * (p1.den : Int)) * ((p0.den : Int) * (p1.den : Int) * (p1.den : Int) * (p2.den : Int) * (p2.den : Int))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = _ := by rw [this]
    rw [t1, t2, t3, t4, t5]
    exact int_cancel_243_486 (A * K) (B * K) (C * K)
  have hRHS :
      (p0.num * (3 * (p1.den : Int) * (3 * (p2.den : Int))) +
        -(p1.num * (3 * (p2.den : Int)) + p2.num * (3 * (p1.den : Int))) * (p0.den : Int)) *
      (3 * (p2.den : Int) * ((p0.den : Int) * (3 * (p1.den : Int))) * (3 * (p1.den : Int) * (3 * (p2.den : Int)))) =
      729 * (A * K) - 243 * (B * K) - 243 * (C * K) := by
    simp only [Int.add_mul, Int.neg_mul, Int.sub_eq_add_neg, Int.neg_add]
    have r1 : p0.num * (3 * (p1.den : Int) * (3 * (p2.den : Int))) * (3 * (p2.den : Int) * ((p0.den : Int) * (3 * (p1.den : Int))) * (3 * (p1.den : Int) * (3 * (p2.den : Int)))) =
        729 * (A * K) := by
      dsimp only [A, K]
      have : (3 : Int) * 3 * (3 * 3 * (3 * 3)) = 729 := rfl
      calc _ = (3 * 3 * (3 * 3 * (3 * 3))) * ((p0.num * (p1.den : Int) * (p2.den : Int)) * ((p0.den : Int) * (p1.den : Int) * (p1.den : Int) * (p2.den : Int) * (p2.den : Int))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = _ := by rw [this]
    have r2 : p1.num * (3 * (p2.den : Int)) * (p0.den : Int) * (3 * (p2.den : Int) * ((p0.den : Int) * (3 * (p1.den : Int))) * (3 * (p1.den : Int) * (3 * (p2.den : Int)))) =
        243 * (B * K) := by
      dsimp only [B, K]
      have : (3 : Int) * (3 * 3 * (3 * 3)) = 243 := rfl
      calc _ = (3 * (3 * 3 * (3 * 3))) * ((p1.num * (p0.den : Int) * (p2.den : Int)) * ((p0.den : Int) * (p1.den : Int) * (p1.den : Int) * (p2.den : Int) * (p2.den : Int))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = _ := by rw [this]
    have r3 : p2.num * (3 * (p1.den : Int)) * (p0.den : Int) * (3 * (p2.den : Int) * ((p0.den : Int) * (3 * (p1.den : Int))) * (3 * (p1.den : Int) * (3 * (p2.den : Int)))) =
        243 * (C * K) := by
      dsimp only [C, K]
      have : (3 : Int) * (3 * 3 * (3 * 3)) = 243 := rfl
      calc _ = (3 * (3 * 3 * (3 * 3))) * ((p2.num * (p0.den : Int) * (p1.den : Int)) * ((p0.den : Int) * (p1.den : Int) * (p1.den : Int) * (p2.den : Int) * (p2.den : Int))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = _ := by rw [this]
    rw [r1, r2, r3]
    exact (Int.add_assoc _ _ _).symm
  exact hLHS.trans hRHS.symm

/--
**Theorem (`FS1a` — Mantel Exact Flag-Algebra Identity):**
For any normalized triangle-free 3-vertex density vector `p0 + p1 + p2 = 1`,
`1/2 - p(K2) = (1/2) [[(e1 - e0)^2]] + (1/3) p(F1)`.
-/
theorem mantel_chain_rule_identity (p0 p1 p2 : RatQ)
    (hnorm : equiv (add (add p0 p1) p2) one) :
    equiv (sub (mkQ 1 2) (mantelEdgeDensity p0 p1 p2))
          (add (mul (mkQ 1 2) (mantelCSUnlabel p0 p1 p2)) (mul (mkQ 1 3) p1)) := by
  have hcs := mantel_cs_unlabel_formula p0 p1 p2
  have hrhs_eq : equiv
      (add (mul (mkQ 1 2) (mantelCSUnlabel p0 p1 p2)) (mul (mkQ 1 3) p1))
      (add (mul (mkQ 1 2) (sub p0 (add (mul (mkQ 1 3) p1) (mul (mkQ 1 3) p2)))) (mul (mkQ 1 3) p1)) :=
    add_congr (mul_congr (equiv_refl _) hcs) (equiv_refl _)
  refine equiv_trans ?_ (equiv_symm hrhs_eq)
  unfold equiv add one ofInt at hnorm
  dsimp only at hnorm
  simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul, Int.add_mul] at hnorm
  let A : Int := p0.num * (p1.den : Int) * (p2.den : Int)
  let B : Int := p1.num * (p0.den : Int) * (p2.den : Int)
  let C : Int := p2.num * (p0.den : Int) * (p1.den : Int)
  let D : Int := (p0.den : Int) * (p1.den : Int) * (p2.den : Int)
  have hABC : A + B + C = D := by
    have h1 : p0.num * (p1.den : Int) * (p2.den : Int) = A := rfl
    have h2 : p1.num * (p0.den : Int) * (p2.den : Int) = B := rfl
    have h3 : p2.num * ((p0.den : Int) * (p1.den : Int)) = C := (Int.mul_assoc _ _ _).symm
    have h4 : (p0.den : Int) * (p1.den : Int) * (p2.den : Int) = D := rfl
    rw [h1, h2, h3, h4] at hnorm
    exact hnorm
  unfold mantelEdgeDensity equiv sub add neg mul mkQ
  dsimp only
  simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.zero_mul, Int.zero_add]
  let W : Int := 54 * D * (p1.den : Int)
  have hLHS :
      ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int))) +
        -(p1.num * (3 * (p2.den : Int)) + 2 * p2.num * (3 * (p1.den : Int))) * (p0.den : Int) * 2) *
      (2 * ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int)))) * (3 * (p1.den : Int))) =
      9 * (D * W) - 6 * (B * W) - 12 * (C * W) := by
    simp only [Int.add_mul, Int.neg_mul, Int.sub_eq_add_neg, Int.neg_add]
    have s1 : (p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int))) *
        (2 * ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int)))) * (3 * (p1.den : Int))) =
        9 * (D * W) := by
      dsimp only [D, W]
      have : (3 : Int) * 3 * (2 * (3 * 3) * 3) = 9 * 54 := rfl
      calc _ = (3 * 3 * (2 * (3 * 3) * 3)) * (((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) * (((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) * (p1.den : Int))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (9 * 54) * (((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) * (((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) * (p1.den : Int))) := by rw [this]
        _ = _ := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have s2 : p1.num * (3 * (p2.den : Int)) * (p0.den : Int) * 2 *
        (2 * ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int)))) * (3 * (p1.den : Int))) =
        6 * (B * W) := by
      dsimp only [B, D, W]
      have : (3 : Int) * 2 * (2 * (3 * 3) * 3) = 6 * 54 := rfl
      calc _ = (3 * 2 * (2 * (3 * 3) * 3)) * ((p1.num * (p0.den : Int) * (p2.den : Int)) * (((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) * (p1.den : Int))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (6 * 54) * ((p1.num * (p0.den : Int) * (p2.den : Int)) * (((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) * (p1.den : Int))) := by rw [this]
        _ = _ := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have s3 : 2 * p2.num * (3 * (p1.den : Int)) * (p0.den : Int) * 2 *
        (2 * ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int)))) * (3 * (p1.den : Int))) =
        12 * (C * W) := by
      dsimp only [C, D, W]
      have : (2 : Int) * 3 * 2 * (2 * (3 * 3) * 3) = 12 * 54 := rfl
      calc _ = (2 * 3 * 2 * (2 * (3 * 3) * 3)) * ((p2.num * (p0.den : Int) * (p1.den : Int)) * (((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) * (p1.den : Int))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (12 * 54) * ((p2.num * (p0.den : Int) * (p1.den : Int)) * (((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) * (p1.den : Int))) := by rw [this]
        _ = _ := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [s1, s2, s3]
    exact (Int.add_assoc _ _ _).symm
  have hRHS :
      ((p0.num * (3 * (p1.den : Int) * (3 * (p2.den : Int))) +
          -(p1.num * (3 * (p2.den : Int)) + p2.num * (3 * (p1.den : Int))) * (p0.den : Int)) *
        (3 * (p1.den : Int)) +
        p1.num * (2 * ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int)))))) *
      (2 * ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int))))) =
      9 * (A * W) + 3 * (B * W) - 3 * (C * W) := by
    simp only [Int.add_mul, Int.neg_mul, Int.sub_eq_add_neg, Int.neg_add]
    have r1 : p0.num * (3 * (p1.den : Int) * (3 * (p2.den : Int))) * (3 * (p1.den : Int)) *
        (2 * ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int))))) =
        9 * (A * W) := by
      dsimp only [A, D, W]
      have : (3 : Int) * 3 * 3 * (2 * (3 * 3)) = 9 * 54 := rfl
      calc _ = (3 * 3 * 3 * (2 * (3 * 3))) * ((p0.num * (p1.den : Int) * (p2.den : Int)) * (((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) * (p1.den : Int))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (9 * 54) * ((p0.num * (p1.den : Int) * (p2.den : Int)) * (((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) * (p1.den : Int))) := by rw [this]
        _ = _ := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have r2 : p1.num * (3 * (p2.den : Int)) * (p0.den : Int) * (3 * (p1.den : Int)) *
        (2 * ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int))))) =
        3 * (B * W) := by
      dsimp only [B, D, W]
      have : (3 : Int) * 3 * (2 * (3 * 3)) = 3 * 54 := rfl
      calc _ = (3 * 3 * (2 * (3 * 3))) * ((p1.num * (p0.den : Int) * (p2.den : Int)) * (((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) * (p1.den : Int))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (3 * 54) * ((p1.num * (p0.den : Int) * (p2.den : Int)) * (((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) * (p1.den : Int))) := by rw [this]
        _ = _ := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have r3 : p2.num * (3 * (p1.den : Int)) * (p0.den : Int) * (3 * (p1.den : Int)) *
        (2 * ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int))))) =
        3 * (C * W) := by
      dsimp only [C, D, W]
      have : (3 : Int) * 3 * (2 * (3 * 3)) = 3 * 54 := rfl
      calc _ = (3 * 3 * (2 * (3 * 3))) * ((p2.num * (p0.den : Int) * (p1.den : Int)) * (((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) * (p1.den : Int))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (3 * 54) * ((p2.num * (p0.den : Int) * (p1.den : Int)) * (((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) * (p1.den : Int))) := by rw [this]
        _ = _ := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have r4 : p1.num * (2 * ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int))))) *
        (2 * ((p0.den : Int) * (3 * (p1.den : Int) * (3 * (p2.den : Int))))) =
        6 * (B * W) := by
      dsimp only [B, D, W]
      have : (2 : Int) * (3 * 3) * (2 * (3 * 3)) = 6 * 54 := rfl
      calc _ = (2 * (3 * 3) * (2 * (3 * 3))) * ((p1.num * (p0.den : Int) * (p2.den : Int)) * (((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) * (p1.den : Int))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (6 * 54) * ((p1.num * (p0.den : Int) * (p2.den : Int)) * (((p0.den : Int) * (p1.den : Int) * (p2.den : Int)) * (p1.den : Int))) := by rw [this]
        _ = _ := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [r1, r2, r3, r4]
    exact int_cancel_3_6 (A * W) (B * W) (C * W)
  have hDW : D * W = A * W + B * W + C * W := by
    rw [← hABC, Int.add_mul, Int.add_mul]
  have hmid : 9 * (D * W) - 6 * (B * W) - 12 * (C * W) = 9 * (A * W) + 3 * (B * W) - 3 * (C * W) := by
    rw [hDW]
    exact int_cancel_mantel_mid (A * W) (B * W) (C * W)
  rw [← Int.neg_mul]
  exact hLHS.trans (hmid.trans hRHS.symm)

/--
**Theorem (`FS1a` — Mantel Flag-Algebra Bound):**
If `p0 + p1 + p2 = 1`, `p1 ≥ 0`, and Cauchy-Schwarz `[[(e1 - e0)^2]] ≥ 0`,
then `p(K2) ≤ 1/2`.
-/
theorem mantel_cs_psd_bound (p0 p1 p2 : RatQ)
    (hnorm : equiv (add (add p0 p1) p2) one)
    (hp1 : le zero p1)
    (hcs : le zero (mantelCSUnlabel p0 p1 p2)) :
    le (mantelEdgeDensity p0 p1 p2) (mkQ 1 2) := by
  rw [le_iff_zero_le_sub]
  have hid := mantel_chain_rule_identity p0 p1 p2 hnorm
  have h1 : le zero (mul (mkQ 1 2) (mantelCSUnlabel p0 p1 p2)) :=
    mul_nonneg (by unfold le zero ofInt mkQ; decide) hcs
  have h2 : le zero (mul (mkQ 1 3) p1) :=
    mul_nonneg (by unfold le zero ofInt mkQ; decide) hp1
  exact le_of_equiv_right (add_nonneg h1 h2) (equiv_symm hid)

/--
**Theorem (`FS1a` — Balanced Bipartite Turán Sharpness):**
At the balanced complete bipartite limit `(p0, p1, p2) = (1/4, 0, 3/4)`, normalization holds,
both Cauchy-Schwarz and slack `p1` vanish identically, and `p(K2) = 1/2`.
-/
theorem mantel_turan_sharpness :
    verifyMantelNormalized (mkQ 1 4) zero (mkQ 3 4) = true ∧
    equiv (mantelCSUnlabel (mkQ 1 4) zero (mkQ 3 4)) zero ∧
    equiv (mantelEdgeDensity (mkQ 1 4) zero (mkQ 3 4)) (mkQ 1 2) := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold mantelCSUnlabel mantelRootedE1Sq mantelRootedE0Sq mantelRootedE0E1 equiv sub add neg mul mkQ zero ofInt
    decide
  · unfold mantelEdgeDensity equiv add mul mkQ zero ofInt
    decide

/-! ## Finite-Graph Mantel Theorem (`4 |E| ≤ n^2`, Zero Assumptions) -/

/-- Natural-number finite sum over `Fin n`. -/
def sumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumNat_zero : ∀ (n : Nat), sumNat n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp [sumNat, sumNat_zero n]

theorem sumNat_le_sumNat : ∀ (n : Nat) (f g : Fin n → Nat),
    (∀ i, f i ≤ g i) → sumNat n f ≤ sumNat n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, _, _, h =>
    Nat.add_le_add (sumNat_le_sumNat n _ _ fun i => h i.castSucc) (h (Fin.last n))

theorem sumNat_add : ∀ (n : Nat) (f g : Fin n → Nat),
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumNat, sumNat_add n, Nat.add_assoc, Nat.add_left_comm]

theorem sumNat_mul_left : ∀ (n c : Nat) (f : Fin n → Nat),
    sumNat n (fun i => c * f i) = c * sumNat n f
  | 0, _, _ => by simp [sumNat]
  | n + 1, c, f => by
    simp only [sumNat, sumNat_mul_left n c, Nat.mul_add]

theorem sumNat_comm : ∀ (m n : Nat) (f : Fin m → Fin n → Nat),
    sumNat m (fun i => sumNat n (fun j => f i j)) =
    sumNat n (fun j => sumNat m (fun i => f i j))
  | 0, n, _ => (sumNat_zero n).symm
  | m + 1, n, f => by
    simp only [sumNat, sumNat_comm m n, sumNat_add n]

private theorem two_mul_le_sq_add_sq (a x : Nat) : 2 * a * x ≤ x * x + a * a := by
  have h1 : (0 : Int) ≤ ((x : Int) - (a : Int)) * ((x : Int) - (a : Int)) := by
    by_cases h : 0 ≤ (x : Int) - (a : Int)
    · exact Int.mul_nonneg h h
    · have hp : 0 ≤ -((x : Int) - (a : Int)) := by
        have hlt := Int.le_of_lt (Int.lt_of_not_ge h)
        have hadd := Int.add_le_add_right hlt (-((x : Int) - (a : Int)))
        rw [Int.zero_add, Int.add_right_neg] at hadd
        exact hadd
      have hsq : ((x : Int) - (a : Int)) * ((x : Int) - (a : Int)) =
          (-((x : Int) - (a : Int))) * (-((x : Int) - (a : Int))) := by rw [Int.neg_mul_neg]
      rw [hsq]
      exact Int.mul_nonneg hp hp
  have hexp : ((x : Int) - (a : Int)) * ((x : Int) - (a : Int)) =
      (x : Int) * (x : Int) + (a : Int) * (a : Int) - 2 * (a : Int) * (x : Int) := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
    have hc : (x : Int) * (a : Int) = (a : Int) * (x : Int) := Int.mul_comm _ _
    have h2 : (2 : Int) * (a : Int) * (x : Int) = (a : Int) * (x : Int) + (a : Int) * (x : Int) := by
      have : (2 : Int) = 1 + 1 := rfl
      rw [this, Int.add_mul, Int.one_mul, Int.add_mul]
    rw [hc, h2]
    simp only [Int.neg_neg, Int.neg_add, Int.add_assoc, Int.add_left_comm, Int.add_comm]
  rw [hexp] at h1
  have h2 : (2 * a * x : Nat) ≤ (x * x + a * a : Nat) := by
    have hcast : ((2 * a * x : Nat) : Int) ≤ ((x * x + a * a : Nat) : Int) := by
      simp only [Int.natCast_add, Int.natCast_mul]
      change (2 : Int) * (a : Int) * (x : Int) ≤ (x : Int) * (x : Int) + (a : Int) * (a : Int)
      have hadd := Int.add_le_add_right h1 ((2 : Int) * (a : Int) * (x : Int))
      rw [Int.zero_add, Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero] at hadd
      exact hadd
    exact Int.ofNat_le.mp hcast
  exact h2

/-- Exact finite Nat Cauchy-Schwarz inequality: `(∑ f_i)^2 ≤ n · ∑ f_i^2`. -/
theorem sumNat_cauchy_schwarz : ∀ (n : Nat) (f : Fin n → Nat),
    sumNat n f * sumNat n f ≤ n * sumNat n (fun i => f i * f i)
  | 0, _ => Nat.le_refl 0
  | n + 1, f => by
    simp only [sumNat]
    let S := sumNat n (fun i => f i.castSucc)
    let Q := sumNat n (fun i => f i.castSucc * f i.castSucc)
    let a := f (Fin.last n)
    have ih : S * S ≤ n * Q := sumNat_cauchy_schwarz n (fun i => f i.castSucc)
    have hcross : ∀ (k : Nat) (g : Fin k → Nat),
        2 * a * sumNat k g ≤ sumNat k (fun i => g i * g i) + k * (a * a) := by
      intro k g
      induction k with
      | zero =>
        simp only [sumNat, Nat.mul_zero, Nat.zero_mul]
        exact Nat.le_refl 0
      | succ m ihm =>
        simp only [sumNat]
        have hstep := ihm (fun i => g i.castSucc)
        have hsq := two_mul_le_sq_add_sq a (g (Fin.last m))
        have hadd : (m + 1) * (a * a) = m * (a * a) + a * a := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [Nat.mul_add, hadd]
        have hcomb := Nat.add_le_add hstep hsq
        have hrearr : sumNat m (fun i => g i.castSucc * g i.castSucc) + m * (a * a) +
            (g (Fin.last m) * g (Fin.last m) + a * a) =
            sumNat m (fun i => g i.castSucc * g i.castSucc) + g (Fin.last m) * g (Fin.last m) +
            (m * (a * a) + a * a) := by
          simp only [Nat.add_assoc, Nat.add_left_comm]
        rw [hrearr] at hcomb
        exact hcomb
    have hc : 2 * a * S ≤ Q + n * (a * a) := hcross n (fun i => f i.castSucc)
    change (S + a) * (S + a) ≤ (n + 1) * (Q + a * a)
    have hL : (S + a) * (S + a) = S * S + 2 * a * S + a * a := by
      have hcomm : S * a = a * S := Nat.mul_comm S a
      have h2 : 2 * a * S = a * S + a * S := by
        have : (2 : Nat) = 1 + 1 := rfl
        rw [this, Nat.add_mul, Nat.one_mul, Nat.add_mul]
      simp only [Nat.add_mul, Nat.mul_add, hcomm, h2, Nat.add_assoc]
    have hR : (n + 1) * (Q + a * a) = n * Q + (Q + n * (a * a)) + a * a := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.add_assoc, Nat.add_left_comm]
    rw [hL, hR]
    exact Nat.add_le_add_right (Nat.add_le_add ih hc) (a * a)

/-- Vertex degree in a finite graph `adj : Fin n → Fin n → Bool`. -/
def graphDeg (n : Nat) (adj : Fin n → Fin n → Bool) (u : Fin n) : Nat :=
  sumNat n (fun v => if adj u v then 1 else 0)

/-- Twice the number of edges (`∑_u deg(u)`) in a finite graph. -/
def twiceEdges (n : Nat) (adj : Fin n → Fin n → Bool) : Nat :=
  sumNat n (fun u => graphDeg n adj u)

/--
**Theorem (`FS1a` — Finite Mantel Bound):**
For ANY finite symmetric triangle-free graph on `n` vertices, `2 * (twiceEdges n adj) ≤ n * n`
(equivalently `4 |E| ≤ n^2`). Zero axioms beyond core `Init`.
-/
theorem mantel_finite_graph_bound (n : Nat) (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u)
    (htf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false) :
    2 * twiceEdges n adj ≤ n * n := by
  let deg := graphDeg n adj
  let D2 := twiceEdges n adj
  have hedge : ∀ u v : Fin n, adj u v = true → deg u + deg v ≤ n := by
    intro u v huv
    have hsum : deg u + deg v = sumNat n (fun w => (if adj u w then 1 else 0) + (if adj v w then 1 else 0)) :=
      (sumNat_add n _ _).symm
    have hpt : ∀ w : Fin n, (if adj u w then 1 else 0) + (if adj v w then 1 else 0) ≤ 1 := by
      intro w
      cases huw : adj u w with
      | false =>
        cases hvw : adj v w with
        | false => exact Nat.zero_le 1
        | true => exact Nat.le_refl 1
      | true =>
        have hvw : adj v w = false := by
          cases h : adj v w with
          | false => rfl
          | true =>
            have hfalse := htf u v w huv h
            rw [huw] at hfalse
            exact absurd hfalse (by decide)
        rw [hvw]
        exact Nat.le_refl 1
    have hle := sumNat_le_sumNat n _ (fun _ => 1) hpt
    have hconst : ∀ k : Nat, sumNat k (fun _ : Fin k => 1) = k := by
      intro k
      induction k with
      | zero => rfl
      | succ m ih => simp only [sumNat, ih]
    rw [hsum]
    exact Nat.le_trans hle (Nat.le_of_eq (hconst n))
  have hsq_bound : 2 * sumNat n (fun u => deg u * deg u) ≤ n * D2 := by
    have hlhs1 : sumNat n (fun u => deg u * deg u) =
        sumNat n (fun u => sumNat n (fun v => if adj u v then deg u else 0)) := by
      refine congrArg (sumNat n) (funext fun u => ?_)
      have h1 : deg u * deg u = sumNat n (fun v => deg u * (if adj u v then 1 else 0)) :=
        (sumNat_mul_left n (deg u) _).symm
      rw [h1]
      refine congrArg (sumNat n) (funext fun v => ?_)
      cases adj u v with
      | false => exact Nat.mul_zero (deg u)
      | true => exact Nat.mul_one (deg u)
    have hlhs2 : sumNat n (fun u => deg u * deg u) =
        sumNat n (fun u => sumNat n (fun v => if adj u v then deg v else 0)) := by
      rw [hlhs1, sumNat_comm n n]
      refine congrArg (sumNat n) (funext fun u => congrArg (sumNat n) (funext fun v => ?_))
      rw [hsym u v]
    have h2sq : 2 * sumNat n (fun u => deg u * deg u) =
        sumNat n (fun u => sumNat n (fun v => if adj u v then deg u + deg v else 0)) := by
      calc 2 * sumNat n (fun u => deg u * deg u)
          = sumNat n (fun u => deg u * deg u) + sumNat n (fun u => deg u * deg u) := by
              have h2 : (2 : Nat) = 1 + 1 := rfl
              rw [h2, Nat.add_mul, Nat.one_mul]
        _ = sumNat n (fun u => sumNat n (fun v => if adj u v then deg u else 0)) +
            sumNat n (fun u => sumNat n (fun v => if adj u v then deg v else 0)) :=
              congr (congrArg (· + ·) hlhs1) hlhs2
        _ = sumNat n (fun u => sumNat n (fun v => if adj u v then deg u else 0) +
                               sumNat n (fun v => if adj u v then deg v else 0)) :=
              (sumNat_add n _ _).symm
        _ = sumNat n (fun u => sumNat n (fun v => (if adj u v then deg u else 0) +
                                                  (if adj u v then deg v else 0))) := by
              refine congrArg (sumNat n) (funext fun u => (sumNat_add n _ _).symm)
        _ = sumNat n (fun u => sumNat n (fun v => if adj u v then deg u + deg v else 0)) := by
              refine congrArg (sumNat n) (funext fun u => congrArg (sumNat n) (funext fun v => ?_))
              cases adj u v with
              | false => rfl
              | true => rfl
    have hle_inner : sumNat n (fun u => sumNat n (fun v => if adj u v then deg u + deg v else 0)) ≤
        sumNat n (fun u => sumNat n (fun v => if adj u v then n else 0)) := by
      refine sumNat_le_sumNat n _ _ fun u => sumNat_le_sumNat n _ _ fun v => ?_
      cases huv : adj u v with
      | false => exact Nat.le_refl 0
      | true => exact hedge u v huv
    have hrhs : sumNat n (fun u => sumNat n (fun v => if adj u v then n else 0)) = n * D2 := by
      have hinner : ∀ u, sumNat n (fun v => if adj u v then n else 0) = n * deg u := fun u => by
        dsimp only [deg, graphDeg]
        rw [← sumNat_mul_left n n]
        refine congrArg (sumNat n) (funext fun v => ?_)
        cases adj u v with
        | false => exact (Nat.mul_zero n).symm
        | true => exact (Nat.mul_one n).symm
      have hfun : (fun u => sumNat n (fun v => if adj u v then n else 0)) = (fun u => n * deg u) :=
        funext hinner
      rw [hfun, sumNat_mul_left n n]
      rfl
    rw [h2sq]
    exact Nat.le_trans hle_inner (Nat.le_of_eq hrhs)
  have hcs : D2 * D2 ≤ n * sumNat n (fun u => deg u * deg u) := sumNat_cauchy_schwarz n deg
  change 2 * D2 ≤ n * n
  cases hD2 : D2 with
  | zero => exact Nat.zero_le _
  | succ d =>
    have h1 : 2 * (D2 * D2) ≤ n * (2 * sumNat n (fun u => deg u * deg u)) := by
      have : n * (2 * sumNat n (fun u => deg u * deg u)) = 2 * (n * sumNat n (fun u => deg u * deg u)) :=
        Nat.mul_left_comm n 2 _
      rw [this]
      exact Nat.mul_le_mul_left 2 hcs
    have h2 : n * (2 * sumNat n (fun u => deg u * deg u)) ≤ n * (n * D2) :=
      Nat.mul_le_mul_left n hsq_bound
    have h3 : (2 * D2) * D2 ≤ (n * n) * D2 := by
      have hl : (2 * D2) * D2 = 2 * (D2 * D2) := Nat.mul_assoc 2 D2 D2
      have hr : (n * n) * D2 = n * (n * D2) := Nat.mul_assoc n n D2
      rw [hl, hr]
      exact Nat.le_trans h1 h2
    have hpos : 0 < D2 := by rw [hD2]; exact Nat.succ_pos d
    rw [← hD2]
    exact Nat.le_of_mul_le_mul_right h3 hpos

/-! ## `FS1b`: General Multi-Block Rational Flag-Algebra PSD Certificate Engine -/

/-- A single exact rational Cauchy-Schwarz flag-algebra block (`m` graphs, `k × k` Gram matrix). -/
structure FlagBlock (m k : Nat) where
  tensor : Fin m → Fin k → Fin k → RatQ
  Q : Fin k → Fin k → RatQ
  L : Fin k → Fin k → RatQ
  D : Fin k → RatQ

/-- Valid normalized nonnegative flag-algebra homomorphism `φ : Fin m → RatQ`. -/
def FlagHomValid (m : Nat) (phi : Fin m → RatQ) : Prop :=
  (∀ g : Fin m, le zero (phi g)) ∧ equiv (sumFin m phi) one

/-- Razborov Cauchy-Schwarz positivity axiom for a block on homomorphism `φ`. -/
def FlagBlockCS (m k : Nat) (b : FlagBlock m k) (phi : Fin m → RatQ) : Prop :=
  ∀ v : Fin k → RatQ, le zero (sumFin m (fun g => mul (phi g) (quadForm k (b.tensor g) v)))

/-- Executable PSD check for a single flag block (`Q = L D L^T`, `D ≥ 0`). -/
def verifyFlagBlock (m k : Nat) (b : FlagBlock m k) : Bool :=
  verifyLdltFast k b.Q b.L b.D

/-- Executable reduced Cauchy-Schwarz contribution `⟨Q, T[g]⟩` on graph `g`. -/
def flagBlockContrib (m k : Nat) (b : FlagBlock m k) (g : Fin m) : RatQ :=
  frobInnerRed k b.Q (b.tensor g)

/--
**Core Block Soundness (`flag_block_cs_nonneg`):**
If `Q = L D L^T` passes `verifyFlagBlock` (`D ≥ 0`) and `φ` satisfies Cauchy-Schwarz positivity
for the unlabeling tensor `T`, then `0 ≤ ∑_g φ(g) · ⟨Q, T[g]⟩`.
-/
theorem flag_block_cs_nonneg (m k : Nat) (b : FlagBlock m k) (phi : Fin m → RatQ)
    (hblk : verifyFlagBlock m k b = true)
    (hcs : FlagBlockCS m k b phi) :
    le zero (sumFin m (fun g => mul (phi g) (flagBlockContrib m k b g))) := by
  unfold verifyFlagBlock verifyLdltFast at hblk
  rw [Bool.and_eq_true, verifyAllFin_iff, verifyAllFin_iff] at hblk
  have hD : ∀ p : Fin k, le zero (b.D p) := fun p => (decLe_iff zero (b.D p)).mp (hblk.1 p)
  have hQ : ∀ i j : Fin k, equiv (b.Q i j) (ldltMat k b.L b.D i j) := fun i j => by
    have hij := (decEquiv_iff _ _).mp ((verifyAllFin_iff k _).mp (hblk.2 i) j)
    exact equiv_trans hij (ldltMatRed_equiv k b.L b.D i j)
  have hstep1 : equiv
      (sumFin m (fun g => mul (phi g) (flagBlockContrib m k b g)))
      (sumFin m (fun g => mul (phi g) (sumFin k (fun p => mul (b.D p) (quadForm k (b.tensor g) (fun i => b.L i p)))))) := by
    refine sumFin_equiv m _ _ fun g => mul_congr (equiv_refl (phi g)) ?_
    have hf1 := frobInnerRed_equiv k b.Q (b.tensor g)
    have hf2 := frobInner_congr k b.Q (ldltMat k b.L b.D) (b.tensor g) (b.tensor g) hQ (fun _ _ => equiv_refl _)
    have hf3 := frobInner_ldlt_eq_weighted_quad k b.L b.D (b.tensor g)
    exact equiv_trans hf1 (equiv_trans hf2 hf3)
  have hstep2 : equiv
      (sumFin m (fun g => mul (phi g) (sumFin k (fun p => mul (b.D p) (quadForm k (b.tensor g) (fun i => b.L i p))))))
      (sumFin k (fun p => mul (b.D p) (sumFin m (fun g => mul (phi g) (quadForm k (b.tensor g) (fun i => b.L i p)))))) := by
    have ha : equiv
        (sumFin m (fun g => mul (phi g) (sumFin k (fun p => mul (b.D p) (quadForm k (b.tensor g) (fun i => b.L i p))))))
        (sumFin m (fun g => sumFin k (fun p => mul (b.D p) (mul (phi g) (quadForm k (b.tensor g) (fun i => b.L i p)))))) := by
      refine sumFin_equiv m _ _ fun g => ?_
      have s1 := equiv_symm (sumFin_mul_left k (phi g) (fun p => mul (b.D p) (quadForm k (b.tensor g) (fun i => b.L i p))))
      refine equiv_trans s1 (sumFin_equiv k _ _ fun p => ?_)
      have m1 := equiv_symm (mul_assoc_equiv (phi g) (b.D p) (quadForm k (b.tensor g) (fun i => b.L i p)))
      have m2 := mul_congr (mul_comm_equiv (phi g) (b.D p)) (equiv_refl (quadForm k (b.tensor g) (fun i => b.L i p)))
      have m3 := mul_assoc_equiv (b.D p) (phi g) (quadForm k (b.tensor g) (fun i => b.L i p))
      exact equiv_trans m1 (equiv_trans m2 m3)
    have hb := sumFin_comm m k (fun g p => mul (b.D p) (mul (phi g) (quadForm k (b.tensor g) (fun i => b.L i p))))
    have hc := sumFin_equiv k _ _ fun p => sumFin_mul_left m (b.D p) (fun g => mul (phi g) (quadForm k (b.tensor g) (fun i => b.L i p)))
    exact equiv_trans ha (equiv_trans hb hc)
  have hnn : le zero (sumFin k (fun p => mul (b.D p) (sumFin m (fun g => mul (phi g) (quadForm k (b.tensor g) (fun i => b.L i p)))))) :=
    sumFin_nonneg k _ fun p => mul_nonneg (hD p) (hcs (fun i => b.L i p))
  exact le_of_equiv_right hnn (equiv_symm (equiv_trans hstep1 hstep2))

/-- Executable 2-block flag-algebra PSD certificate verifier. -/
def verifyTwoBlockCert (m k0 k1 : Nat) (bound : RatQ) (obj : Fin m → RatQ)
    (b0 : FlagBlock m k0) (b1 : FlagBlock m k1) : Bool :=
  verifyFlagBlock m k0 b0 &&
  verifyFlagBlock m k1 b1 &&
  verifyAllFin m (fun g =>
    decLe (addRed (obj g) (addRed (flagBlockContrib m k0 b0 g) (flagBlockContrib m k1 b1 g))) bound)

/--
**Theorem (`FS1b` — General 2-Block Flag-Algebra PSD Soundness):**
Any passing 2-block certificate proves `∑_g φ(g) · obj(g) ≤ bound` for every valid
flag-algebra homomorphism `φ`.
-/
theorem flag_psd_two_block_sound (m k0 k1 : Nat) (bound : RatQ) (obj : Fin m → RatQ)
    (b0 : FlagBlock m k0) (b1 : FlagBlock m k1) (phi : Fin m → RatQ)
    (hcert : verifyTwoBlockCert m k0 k1 bound obj b0 b1 = true)
    (hhom : FlagHomValid m phi)
    (hcs0 : FlagBlockCS m k0 b0 phi) (hcs1 : FlagBlockCS m k1 b1 phi) :
    le (sumFin m (fun g => mul (phi g) (obj g))) bound := by
  unfold verifyTwoBlockCert at hcert
  rw [Bool.and_eq_true, Bool.and_eq_true, verifyAllFin_iff] at hcert
  have hnn0 := flag_block_cs_nonneg m k0 b0 phi hcert.1.1 hcs0
  have hnn1 := flag_block_cs_nonneg m k1 b1 phi hcert.1.2 hcs1
  let c0 := flagBlockContrib m k0 b0
  let c1 := flagBlockContrib m k1 b1
  have hpt : ∀ g : Fin m,
      le (mul (phi g) (add (obj g) (add (c0 g) (c1 g)))) (mul (phi g) bound) := fun g => by
    have hle := (decLe_iff _ _).mp (hcert.2 g)
    have heq : equiv (addRed (obj g) (addRed (c0 g) (c1 g))) (add (obj g) (add (c0 g) (c1 g))) :=
      equiv_trans (addRed_equiv _ _) (add_congr (equiv_refl (obj g)) (addRed_equiv (c0 g) (c1 g)))
    exact mul_le_mul_of_nonneg_left (hhom.1 g) (le_of_equiv_left (equiv_symm heq) hle)
  have hsum_le := sumFin_le_sumFin m _ _ hpt
  have hlhs_eq : equiv
      (sumFin m (fun g => mul (phi g) (add (obj g) (add (c0 g) (c1 g)))))
      (add (sumFin m (fun g => mul (phi g) (obj g)))
           (add (sumFin m (fun g => mul (phi g) (c0 g)))
                (sumFin m (fun g => mul (phi g) (c1 g))))) := by
    have e1 := sumFin_equiv m
      (fun g => mul (phi g) (add (obj g) (add (c0 g) (c1 g))))
      (fun g => add (mul (phi g) (obj g)) (add (mul (phi g) (c0 g)) (mul (phi g) (c1 g))))
      fun g => equiv_trans (left_distrib_equiv (phi g) (obj g) (add (c0 g) (c1 g)))
        (add_congr (equiv_refl (mul (phi g) (obj g))) (left_distrib_equiv (phi g) (c0 g) (c1 g)))
    have e2 := sumFin_add m (fun g => mul (phi g) (obj g))
      (fun g => add (mul (phi g) (c0 g)) (mul (phi g) (c1 g)))
    have e3 := add_congr (equiv_refl (sumFin m (fun g => mul (phi g) (obj g))))
      (sumFin_add m (fun g => mul (phi g) (c0 g)) (fun g => mul (phi g) (c1 g)))
    exact equiv_trans e1 (equiv_trans e2 e3)
  have hrhs_eq : equiv (sumFin m (fun g => mul (phi g) bound)) bound :=
    equiv_trans (sumFin_mul_right m phi bound)
      (equiv_trans (mul_congr hhom.2 (equiv_refl bound)) (one_mul_equiv bound))
  have hcomb := le_of_equiv_right (le_of_equiv_left (equiv_symm hlhs_eq) hsum_le) hrhs_eq
  have hzero_le : le (sumFin m (fun g => mul (phi g) (obj g)))
      (add (sumFin m (fun g => mul (phi g) (obj g)))
           (add (sumFin m (fun g => mul (phi g) (c0 g)))
                (sumFin m (fun g => mul (phi g) (c1 g))))) := by
    have h0 := add_le_add (le_refl (sumFin m (fun g => mul (phi g) (obj g)))) (add_nonneg hnn0 hnn1)
    exact le_of_equiv_left (equiv_symm (add_zero_equiv _)) h0
  exact le_trans hzero_le hcomb

/-- Executable 3-block flag-algebra PSD certificate verifier (powers Erdős pentagon `24/625`). -/
def verifyThreeBlockCert (m k0 k1 k2 : Nat) (bound : RatQ) (obj : Fin m → RatQ)
    (b0 : FlagBlock m k0) (b1 : FlagBlock m k1) (b2 : FlagBlock m k2) : Bool :=
  verifyFlagBlock m k0 b0 &&
  verifyFlagBlock m k1 b1 &&
  verifyFlagBlock m k2 b2 &&
  verifyAllFin m (fun g =>
    decLe (addRed (obj g)
      (addRed (flagBlockContrib m k0 b0 g)
        (addRed (flagBlockContrib m k1 b1 g) (flagBlockContrib m k2 b2 g)))) bound)

/--
**Theorem (`FS1b` — General 3-Block Flag-Algebra PSD Soundness):**
Any passing 3-block certificate proves `∑_g φ(g) · obj(g) ≤ bound` for every valid
flag-algebra homomorphism `φ`.
-/
theorem flag_psd_three_block_sound (m k0 k1 k2 : Nat) (bound : RatQ) (obj : Fin m → RatQ)
    (b0 : FlagBlock m k0) (b1 : FlagBlock m k1) (b2 : FlagBlock m k2) (phi : Fin m → RatQ)
    (hcert : verifyThreeBlockCert m k0 k1 k2 bound obj b0 b1 b2 = true)
    (hhom : FlagHomValid m phi)
    (hcs0 : FlagBlockCS m k0 b0 phi) (hcs1 : FlagBlockCS m k1 b1 phi) (hcs2 : FlagBlockCS m k2 b2 phi) :
    le (sumFin m (fun g => mul (phi g) (obj g))) bound := by
  unfold verifyThreeBlockCert at hcert
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, verifyAllFin_iff] at hcert
  have hnn0 := flag_block_cs_nonneg m k0 b0 phi hcert.1.1.1 hcs0
  have hnn1 := flag_block_cs_nonneg m k1 b1 phi hcert.1.1.2 hcs1
  have hnn2 := flag_block_cs_nonneg m k2 b2 phi hcert.1.2 hcs2
  let c0 := flagBlockContrib m k0 b0
  let c1 := flagBlockContrib m k1 b1
  let c2 := flagBlockContrib m k2 b2
  have hpt : ∀ g : Fin m,
      le (mul (phi g) (add (obj g) (add (c0 g) (add (c1 g) (c2 g))))) (mul (phi g) bound) := fun g => by
    have hle := (decLe_iff _ _).mp (hcert.2 g)
    have heq : equiv (addRed (obj g) (addRed (c0 g) (addRed (c1 g) (c2 g))))
                     (add (obj g) (add (c0 g) (add (c1 g) (c2 g)))) :=
      equiv_trans (addRed_equiv _ _)
        (add_congr (equiv_refl (obj g))
          (equiv_trans (addRed_equiv _ _) (add_congr (equiv_refl (c0 g)) (addRed_equiv (c1 g) (c2 g)))))
    exact mul_le_mul_of_nonneg_left (hhom.1 g) (le_of_equiv_left (equiv_symm heq) hle)
  have hsum_le := sumFin_le_sumFin m _ _ hpt
  have hlhs_eq : equiv
      (sumFin m (fun g => mul (phi g) (add (obj g) (add (c0 g) (add (c1 g) (c2 g))))))
      (add (sumFin m (fun g => mul (phi g) (obj g)))
        (add (sumFin m (fun g => mul (phi g) (c0 g)))
          (add (sumFin m (fun g => mul (phi g) (c1 g)))
               (sumFin m (fun g => mul (phi g) (c2 g)))))) := by
    have e1 := sumFin_equiv m
      (fun g => mul (phi g) (add (obj g) (add (c0 g) (add (c1 g) (c2 g)))))
      (fun g => add (mul (phi g) (obj g)) (add (mul (phi g) (c0 g)) (add (mul (phi g) (c1 g)) (mul (phi g) (c2 g)))))
      fun g => equiv_trans (left_distrib_equiv (phi g) (obj g) (add (c0 g) (add (c1 g) (c2 g))))
        (add_congr (equiv_refl (mul (phi g) (obj g)))
          (equiv_trans (left_distrib_equiv (phi g) (c0 g) (add (c1 g) (c2 g)))
            (add_congr (equiv_refl (mul (phi g) (c0 g))) (left_distrib_equiv (phi g) (c1 g) (c2 g)))))
    have e2 := sumFin_add m (fun g => mul (phi g) (obj g))
      (fun g => add (mul (phi g) (c0 g)) (add (mul (phi g) (c1 g)) (mul (phi g) (c2 g))))
    have e3 := add_congr (equiv_refl (sumFin m (fun g => mul (phi g) (obj g))))
      (sumFin_add m (fun g => mul (phi g) (c0 g)) (fun g => add (mul (phi g) (c1 g)) (mul (phi g) (c2 g))))
    have e4 := add_congr (equiv_refl (sumFin m (fun g => mul (phi g) (obj g))))
      (add_congr (equiv_refl (sumFin m (fun g => mul (phi g) (c0 g))))
        (sumFin_add m (fun g => mul (phi g) (c1 g)) (fun g => mul (phi g) (c2 g))))
    exact equiv_trans e1 (equiv_trans e2 (equiv_trans e3 e4))
  have hrhs_eq : equiv (sumFin m (fun g => mul (phi g) bound)) bound :=
    equiv_trans (sumFin_mul_right m phi bound)
      (equiv_trans (mul_congr hhom.2 (equiv_refl bound)) (one_mul_equiv bound))
  have hcomb := le_of_equiv_right (le_of_equiv_left (equiv_symm hlhs_eq) hsum_le) hrhs_eq
  have hzero_le : le (sumFin m (fun g => mul (phi g) (obj g)))
      (add (sumFin m (fun g => mul (phi g) (obj g)))
        (add (sumFin m (fun g => mul (phi g) (c0 g)))
          (add (sumFin m (fun g => mul (phi g) (c1 g)))
               (sumFin m (fun g => mul (phi g) (c2 g)))))) := by
    have h0 := add_le_add (le_refl (sumFin m (fun g => mul (phi g) (obj g))))
      (add_nonneg hnn0 (add_nonneg hnn1 hnn2))
    exact le_of_equiv_left (equiv_symm (add_zero_equiv _)) h0
  exact le_trans hzero_le hcomb

/-! ## Concrete Flagship Certificate 1: `K4`-Free Turán (`π(K2; K4) ≤ 2/3`) -/

def k4Obj (i : Fin 10) : RatQ :=
  match i.val with
  | 1 => mkQ 1 6
  | 2 => mkQ 1 3
  | 3 => mkQ 1 2
  | 4 => mkQ 2 3
  | 5 => mkQ 5 6
  | 6 => mkQ 1 2
  | 7 => mkQ 1 2
  | 8 => mkQ 2 3
  | 9 => mkQ 1 3
  | _ => zero

def k4T0 (g : Fin 10) (i j : Fin 4) : RatQ :=
  match g.val, i.val, j.val with
  | 0, 0, 0 => ofInt 1
  | 1, 0, 0 => mkQ 1 6
  | 1, 0, 1 => mkQ 1 6
  | 1, 0, 3 => mkQ 1 6
  | 1, 1, 0 => mkQ 1 6
  | 1, 3, 0 => mkQ 1 6
  | 2, 0, 1 => mkQ 1 12
  | 2, 0, 2 => mkQ 1 12
  | 2, 0, 3 => mkQ 1 12
  | 2, 1, 0 => mkQ 1 12
  | 2, 1, 1 => mkQ 1 12
  | 2, 2, 0 => mkQ 1 12
  | 2, 3, 0 => mkQ 1 12
  | 2, 3, 3 => mkQ 1 12
  | 3, 0, 2 => mkQ 1 4
  | 3, 2, 0 => mkQ 1 4
  | 4, 1, 2 => mkQ 1 12
  | 4, 2, 1 => mkQ 1 12
  | 4, 2, 3 => mkQ 1 12
  | 4, 3, 2 => mkQ 1 12
  | 5, 2, 2 => mkQ 1 6
  | 6, 1, 1 => mkQ 1 4
  | 6, 3, 3 => mkQ 1 4
  | 7, 1, 2 => mkQ 1 12
  | 7, 1, 3 => mkQ 1 12
  | 7, 2, 1 => mkQ 1 12
  | 7, 2, 3 => mkQ 1 12
  | 7, 3, 1 => mkQ 1 12
  | 7, 3, 2 => mkQ 1 12
  | 8, 2, 2 => mkQ 1 3
  | 9, 1, 3 => mkQ 1 3
  | 9, 3, 1 => mkQ 1 3
  | _, _, _ => zero

def k4Q0 (i j : Fin 4) : RatQ :=
  match i.val, j.val with
  | 0, 0 => mkQ 2 3
  | 0, 2 => mkQ (-1) 3
  | 2, 0 => mkQ (-1) 3
  | 2, 2 => mkQ 1 6
  | _, _ => zero

def k4L0 (i j : Fin 4) : RatQ :=
  match i.val, j.val with
  | 0, 0 => ofInt 1
  | 1, 1 => ofInt 1
  | 2, 0 => mkQ (-1) 2
  | 2, 2 => ofInt 1
  | 3, 3 => ofInt 1
  | _, _ => zero

def k4D0 (i : Fin 4) : RatQ :=
  match i.val with
  | 0 => mkQ 2 3
  | _ => zero

def k4T1 (g : Fin 10) (i j : Fin 4) : RatQ :=
  match g.val, i.val, j.val with
  | 1, 0, 0 => mkQ 1 6
  | 2, 0, 1 => mkQ 1 12
  | 2, 0, 3 => mkQ 1 12
  | 2, 1, 0 => mkQ 1 12
  | 2, 3, 0 => mkQ 1 12
  | 3, 1, 1 => mkQ 1 4
  | 3, 3, 3 => mkQ 1 4
  | 4, 0, 2 => mkQ 1 12
  | 4, 1, 1 => mkQ 1 12
  | 4, 1, 2 => mkQ 1 12
  | 4, 2, 0 => mkQ 1 12
  | 4, 2, 1 => mkQ 1 12
  | 4, 2, 3 => mkQ 1 12
  | 4, 3, 2 => mkQ 1 12
  | 4, 3, 3 => mkQ 1 12
  | 5, 1, 2 => mkQ 1 6
  | 5, 2, 1 => mkQ 1 6
  | 5, 2, 2 => mkQ 1 6
  | 5, 2, 3 => mkQ 1 6
  | 5, 3, 2 => mkQ 1 6
  | 6, 0, 2 => mkQ 1 4
  | 6, 2, 0 => mkQ 1 4
  | 7, 0, 1 => mkQ 1 12
  | 7, 0, 3 => mkQ 1 12
  | 7, 1, 0 => mkQ 1 12
  | 7, 1, 3 => mkQ 1 12
  | 7, 3, 0 => mkQ 1 12
  | 7, 3, 1 => mkQ 1 12
  | 8, 1, 3 => mkQ 1 3
  | 8, 3, 1 => mkQ 1 3
  | 9, 0, 0 => mkQ 1 3
  | _, _, _ => zero

def k4Q1 (i j : Fin 4) : RatQ :=
  match i.val, j.val with
  | 1, 1 => mkQ 2 3
  | 1, 2 => mkQ (-7) 12
  | 1, 3 => mkQ (-1) 12
  | 2, 1 => mkQ (-7) 12
  | 2, 2 => mkQ 7 6
  | 2, 3 => mkQ (-7) 12
  | 3, 1 => mkQ (-1) 12
  | 3, 2 => mkQ (-7) 12
  | 3, 3 => mkQ 2 3
  | _, _ => zero

def k4L1 (i j : Fin 4) : RatQ :=
  match i.val, j.val with
  | 0, 0 => ofInt 1
  | 1, 1 => ofInt 1
  | 2, 1 => mkQ (-7) 8
  | 2, 2 => ofInt 1
  | 3, 1 => mkQ (-1) 8
  | 3, 2 => ofInt (-1)
  | 3, 3 => ofInt 1
  | _, _ => zero

def k4D1 (i : Fin 4) : RatQ :=
  match i.val with
  | 1 => mkQ 2 3
  | 2 => mkQ 21 32
  | _ => zero

def k4Block0 : FlagBlock 10 4 := ⟨k4T0, k4Q0, k4L0, k4D0⟩
def k4Block1 : FlagBlock 10 4 := ⟨k4T1, k4Q1, k4L1, k4D1⟩

/-- Exact kernel check of the `K4`-free Turán `2/3` rational `LDL^T` flag certificate. -/
theorem k4_free_turan_cert_valid :
    verifyTwoBlockCert 10 4 4 (mkQ 2 3) k4Obj k4Block0 k4Block1 = true := rfl

/--
**Theorem (`FS1b` — `K4`-Free Turán Flag-Algebra Bound `π(K2; K4) ≤ 2/3`):**
For every valid `K4`-free 4-vertex flag homomorphism `φ`, the edge density is at most `2/3`.
-/
theorem k4_free_turan_bound (phi : Fin 10 → RatQ)
    (hhom : FlagHomValid 10 phi)
    (hcs0 : FlagBlockCS 10 4 k4Block0 phi) (hcs1 : FlagBlockCS 10 4 k4Block1 phi) :
    le (sumFin 10 (fun g => mul (phi g) (k4Obj g))) (mkQ 2 3) :=
  flag_psd_two_block_sound 10 4 4 (mkQ 2 3) k4Obj k4Block0 k4Block1 phi
    k4_free_turan_cert_valid hhom hcs0 hcs1

/-! ## Concrete Flagship Certificate 2: Erdős Pentagon (`π(C5; K3) ≤ 24/625`) -/

def c5Obj (i : Fin 14) : RatQ :=
  match i.val with
  | 11 => ofInt 1
  | _ => zero

def c5BlowupDens (i : Fin 14) : RatQ :=
  match i.val with
  | 0 => mkQ 31 625
  | 1 => mkQ 4 125
  | 2 => mkQ 12 125
  | 3 => mkQ 8 125
  | 4 => mkQ 16 125
  | 5 => mkQ 24 125
  | 6 => mkQ 24 125
  | 7 => mkQ 4 25
  | 9 => mkQ 6 125
  | 11 => mkQ 24 625
  | _ => zero

def c5T0 (g : Fin 14) (i j : Fin 4) : RatQ :=
  match g.val, i.val, j.val with
  | 0, 0, 0 => ofInt 4
  | 0, 0, 1 => ofInt 4
  | 0, 1, 0 => ofInt 4
  | 0, 1, 1 => ofInt 4
  | 1, 0, 1 => mkQ (-1) 5
  | 1, 0, 2 => mkQ 1 5
  | 1, 0, 3 => mkQ (-1) 5
  | 1, 1, 0 => mkQ (-1) 5
  | 1, 1, 1 => mkQ (-2) 5
  | 1, 1, 2 => mkQ 1 5
  | 1, 1, 3 => mkQ (-1) 5
  | 1, 2, 0 => mkQ 1 5
  | 1, 2, 1 => mkQ 1 5
  | 1, 3, 0 => mkQ (-1) 5
  | 1, 3, 1 => mkQ (-1) 5
  | 2, 0, 0 => mkQ (-11) 30
  | 2, 0, 1 => mkQ (-11) 30
  | 2, 0, 2 => mkQ (-1) 30
  | 2, 1, 0 => mkQ (-11) 30
  | 2, 1, 1 => mkQ (-1) 3
  | 2, 1, 2 => mkQ (-1) 30
  | 2, 2, 0 => mkQ (-1) 30
  | 2, 2, 1 => mkQ (-1) 30
  | 2, 2, 2 => mkQ 1 30
  | 2, 3, 3 => mkQ 1 30
  | 3, 0, 0 => ofInt (-1)
  | 3, 0, 1 => mkQ (-9) 10
  | 3, 0, 2 => mkQ (-1) 10
  | 3, 0, 3 => mkQ 1 10
  | 3, 1, 0 => mkQ (-9) 10
  | 3, 1, 1 => mkQ (-4) 5
  | 3, 1, 2 => mkQ (-1) 10
  | 3, 1, 3 => mkQ 1 10
  | 3, 2, 0 => mkQ (-1) 10
  | 3, 2, 1 => mkQ (-1) 10
  | 3, 3, 0 => mkQ 1 10
  | 3, 3, 1 => mkQ 1 10
  | 4, 0, 0 => mkQ (-12) 5
  | 4, 0, 1 => mkQ (-12) 5
  | 4, 1, 0 => mkQ (-12) 5
  | 4, 1, 1 => mkQ (-12) 5
  | 5, 0, 0 => mkQ 1 10
  | 5, 0, 1 => mkQ 1 6
  | 5, 0, 2 => mkQ (-1) 30
  | 5, 0, 3 => mkQ 1 15
  | 5, 1, 0 => mkQ 1 6
  | 5, 1, 1 => mkQ 1 5
  | 5, 1, 2 => mkQ (-1) 30
  | 5, 1, 3 => mkQ 1 15
  | 5, 2, 0 => mkQ (-1) 30
  | 5, 2, 1 => mkQ (-1) 30
  | 5, 2, 2 => mkQ (-1) 30
  | 5, 3, 0 => mkQ 1 15
  | 5, 3, 1 => mkQ 1 15
  | 5, 3, 3 => mkQ (-1) 30
  | 6, 0, 0 => mkQ 1 5
  | 6, 0, 1 => mkQ 3 20
  | 6, 0, 2 => mkQ 1 20
  | 6, 0, 3 => mkQ (-1) 20
  | 6, 1, 0 => mkQ 3 20
  | 6, 1, 1 => mkQ 1 10
  | 6, 1, 2 => mkQ 1 20
  | 6, 1, 3 => mkQ (-1) 20
  | 6, 2, 0 => mkQ 1 20
  | 6, 2, 1 => mkQ 1 20
  | 6, 3, 0 => mkQ (-1) 20
  | 6, 3, 1 => mkQ (-1) 20
  | 7, 0, 0 => mkQ 9 10
  | 7, 0, 1 => mkQ 9 10
  | 7, 1, 0 => mkQ 9 10
  | 7, 1, 1 => mkQ 9 10
  | 8, 0, 0 => mkQ 1 15
  | 8, 0, 1 => mkQ 1 12
  | 8, 0, 2 => mkQ (-1) 30
  | 8, 0, 3 => mkQ 1 60
  | 8, 1, 0 => mkQ 1 12
  | 8, 1, 1 => mkQ 1 10
  | 8, 1, 2 => mkQ (-1) 60
  | 8, 2, 0 => mkQ (-1) 30
  | 8, 2, 1 => mkQ (-1) 60
  | 8, 2, 3 => mkQ 1 60
  | 8, 3, 0 => mkQ 1 60
  | 8, 3, 2 => mkQ 1 60
  | 9, 0, 0 => mkQ 2 15
  | 9, 0, 1 => mkQ 1 15
  | 9, 0, 3 => mkQ (-1) 15
  | 9, 1, 0 => mkQ 1 15
  | 9, 1, 1 => mkQ 1 15
  | 9, 1, 3 => mkQ (-1) 15
  | 9, 2, 2 => mkQ 1 15
  | 9, 3, 0 => mkQ (-1) 15
  | 9, 3, 1 => mkQ (-1) 15
  | 9, 3, 3 => mkQ 1 15
  | 10, 0, 0 => mkQ 1 30
  | 10, 0, 1 => mkQ 1 60
  | 10, 0, 2 => mkQ 1 30
  | 10, 0, 3 => mkQ (-1) 60
  | 10, 1, 0 => mkQ 1 60
  | 10, 1, 2 => mkQ 1 60
  | 10, 2, 0 => mkQ 1 30
  | 10, 2, 1 => mkQ 1 60
  | 10, 2, 3 => mkQ (-1) 60
  | 10, 3, 0 => mkQ (-1) 60
  | 10, 3, 2 => mkQ (-1) 60
  | 12, 0, 1 => mkQ 1 30
  | 12, 0, 2 => mkQ 1 30
  | 12, 0, 3 => mkQ 1 30
  | 12, 1, 0 => mkQ 1 30
  | 12, 1, 2 => mkQ 1 30
  | 12, 1, 3 => mkQ 1 30
  | 12, 2, 0 => mkQ 1 30
  | 12, 2, 1 => mkQ 1 30
  | 12, 2, 2 => mkQ (-1) 15
  | 12, 3, 0 => mkQ 1 30
  | 12, 3, 1 => mkQ 1 30
  | 12, 3, 3 => mkQ (-1) 15
  | 13, 0, 1 => mkQ 1 15
  | 13, 0, 3 => mkQ 1 15
  | 13, 1, 0 => mkQ 1 15
  | 13, 1, 1 => mkQ 2 15
  | 13, 1, 2 => mkQ (-1) 15
  | 13, 1, 3 => mkQ 2 15
  | 13, 2, 1 => mkQ (-1) 15
  | 13, 2, 3 => mkQ (-1) 15
  | 13, 3, 0 => mkQ 1 15
  | 13, 3, 1 => mkQ 2 15
  | 13, 3, 2 => mkQ (-1) 15
  | _, _, _ => zero

def c5Q0 (i j : Fin 4) : RatQ :=
  match i.val, j.val with
  | 0, 0 => mkQ 239 750
  | 0, 1 => mkQ (-1247) 3750
  | 0, 2 => mkQ 461 3750
  | 0, 3 => mkQ (-703) 5000
  | 1, 0 => mkQ (-1247) 3750
  | 1, 1 => mkQ 89 250
  | 1, 2 => mkQ (-179) 1250
  | 1, 3 => mkQ 163 1000
  | 2, 0 => mkQ 461 3750
  | 2, 1 => mkQ (-179) 1250
  | 2, 2 => mkQ 1923 5000
  | 2, 3 => mkQ (-771) 5000
  | 3, 0 => mkQ (-703) 5000
  | 3, 1 => mkQ 163 1000
  | 3, 2 => mkQ (-771) 5000
  | 3, 3 => mkQ 2179 5000
  | _, _ => zero

def c5L0 (i j : Fin 4) : RatQ :=
  match i.val, j.val with
  | 0, 0 => ofInt 1
  | 1, 0 => mkQ (-1247) 1195
  | 1, 1 => ofInt 1
  | 2, 0 => mkQ 461 1195
  | 2, 1 => mkQ (-16712) 10079
  | 2, 2 => ofInt 1
  | 3, 0 => mkQ (-2109) 4780
  | 3, 1 => mkQ 72963 40316
  | 3, 2 => mkQ (-3676982) 15745473
  | 3, 3 => ofInt 1
  | _, _ => zero

def c5D0 (i : Fin 4) : RatQ :=
  match i.val with
  | 0 => mkQ 239 750
  | 1 => mkQ 20158 2240625
  | 2 => mkQ 15745473 50395000
  | 3 => mkQ 103057285879 314909460000
  | _ => zero

def c5T1 (g : Fin 14) (i j : Fin 5) : RatQ :=
  match g.val, i.val, j.val with
  | 1, 0, 0 => mkQ 1 10
  | 1, 0, 1 => mkQ 1 10
  | 1, 0, 2 => mkQ 1 10
  | 1, 0, 3 => mkQ 1 10
  | 1, 1, 0 => mkQ 1 10
  | 1, 1, 1 => mkQ 1 10
  | 1, 1, 2 => mkQ 1 10
  | 1, 1, 3 => mkQ 1 10
  | 1, 2, 0 => mkQ 1 10
  | 1, 2, 1 => mkQ 1 10
  | 1, 2, 2 => mkQ 1 10
  | 1, 2, 3 => mkQ 1 10
  | 1, 3, 0 => mkQ 1 10
  | 1, 3, 1 => mkQ 1 10
  | 1, 3, 2 => mkQ 1 10
  | 1, 3, 3 => mkQ 1 10
  | 2, 0, 0 => mkQ (-1) 15
  | 2, 0, 1 => mkQ (-1) 30
  | 2, 0, 2 => mkQ (-1) 15
  | 2, 0, 3 => mkQ (-1) 30
  | 2, 1, 0 => mkQ (-1) 30
  | 2, 1, 2 => mkQ (-1) 30
  | 2, 2, 0 => mkQ (-1) 15
  | 2, 2, 1 => mkQ (-1) 30
  | 2, 2, 2 => mkQ (-1) 15
  | 2, 2, 3 => mkQ (-1) 30
  | 2, 3, 0 => mkQ (-1) 30
  | 2, 3, 2 => mkQ (-1) 30
  | 3, 0, 0 => mkQ 1 20
  | 3, 2, 2 => mkQ 1 20
  | 5, 0, 3 => mkQ (-1) 60
  | 5, 1, 1 => mkQ (-1) 30
  | 5, 1, 2 => mkQ (-1) 60
  | 5, 1, 3 => mkQ (-1) 30
  | 5, 2, 1 => mkQ (-1) 60
  | 5, 3, 0 => mkQ (-1) 60
  | 5, 3, 1 => mkQ (-1) 30
  | 5, 3, 3 => mkQ (-1) 30
  | 6, 0, 3 => mkQ 1 60
  | 6, 1, 1 => mkQ 1 60
  | 6, 1, 2 => mkQ 1 60
  | 6, 2, 1 => mkQ 1 60
  | 6, 3, 0 => mkQ 1 60
  | 6, 3, 3 => mkQ 1 60
  | 8, 0, 0 => mkQ (-1) 30
  | 8, 0, 1 => mkQ (-1) 30
  | 8, 0, 2 => mkQ (-1) 60
  | 8, 0, 3 => mkQ (-1) 30
  | 8, 1, 0 => mkQ (-1) 30
  | 8, 1, 1 => mkQ (-1) 30
  | 8, 1, 2 => mkQ (-1) 30
  | 8, 1, 3 => mkQ (-1) 30
  | 8, 2, 0 => mkQ (-1) 60
  | 8, 2, 1 => mkQ (-1) 30
  | 8, 2, 2 => mkQ (-1) 30
  | 8, 2, 3 => mkQ (-1) 30
  | 8, 3, 0 => mkQ (-1) 30
  | 8, 3, 1 => mkQ (-1) 30
  | 8, 3, 2 => mkQ (-1) 30
  | 8, 3, 3 => mkQ (-1) 30
  | 9, 0, 2 => mkQ 1 15
  | 9, 2, 0 => mkQ 1 15
  | 10, 0, 3 => mkQ 1 60
  | 10, 0, 4 => mkQ 1 60
  | 10, 1, 2 => mkQ 1 60
  | 10, 1, 4 => mkQ 1 60
  | 10, 2, 1 => mkQ 1 60
  | 10, 2, 4 => mkQ 1 60
  | 10, 3, 0 => mkQ 1 60
  | 10, 3, 4 => mkQ 1 60
  | 10, 4, 0 => mkQ 1 60
  | 10, 4, 1 => mkQ 1 60
  | 10, 4, 2 => mkQ 1 60
  | 10, 4, 3 => mkQ 1 60
  | 11, 1, 3 => mkQ 1 12
  | 11, 3, 1 => mkQ 1 12
  | 12, 1, 4 => mkQ (-1) 30
  | 12, 3, 4 => mkQ (-1) 30
  | 12, 4, 1 => mkQ (-1) 30
  | 12, 4, 3 => mkQ (-1) 30
  | 12, 4, 4 => mkQ 1 30
  | 13, 0, 0 => mkQ 1 15
  | 13, 0, 1 => mkQ 1 15
  | 13, 0, 2 => mkQ 1 15
  | 13, 0, 3 => mkQ 1 15
  | 13, 0, 4 => mkQ (-1) 15
  | 13, 1, 0 => mkQ 1 15
  | 13, 1, 1 => mkQ 1 15
  | 13, 1, 2 => mkQ 1 15
  | 13, 1, 3 => mkQ 1 15
  | 13, 1, 4 => mkQ (-1) 15
  | 13, 2, 0 => mkQ 1 15
  | 13, 2, 1 => mkQ 1 15
  | 13, 2, 2 => mkQ 1 15
  | 13, 2, 3 => mkQ 1 15
  | 13, 2, 4 => mkQ (-1) 15
  | 13, 3, 0 => mkQ 1 15
  | 13, 3, 1 => mkQ 1 15
  | 13, 3, 2 => mkQ 1 15
  | 13, 3, 3 => mkQ 1 15
  | 13, 3, 4 => mkQ (-1) 15
  | 13, 4, 0 => mkQ (-1) 15
  | 13, 4, 1 => mkQ (-1) 15
  | 13, 4, 2 => mkQ (-1) 15
  | 13, 4, 3 => mkQ (-1) 15
  | _, _, _ => zero

def c5Q1 (i j : Fin 5) : RatQ :=
  match i.val, j.val with
  | 0, 0 => mkQ 3451 3750
  | 0, 1 => mkQ (-10019) 15000
  | 0, 2 => mkQ 5617 15000
  | 0, 3 => mkQ (-79) 2500
  | 0, 4 => mkQ 399 1250
  | 1, 0 => mkQ (-10019) 15000
  | 1, 1 => mkQ 7267 2500
  | 1, 2 => mkQ (-79) 2500
  | 1, 3 => mkQ (-1239) 500
  | 1, 4 => mkQ (-239) 5000
  | 2, 0 => mkQ 5617 15000
  | 2, 1 => mkQ (-79) 2500
  | 2, 2 => mkQ 1147 1250
  | 2, 3 => mkQ (-833) 1250
  | 2, 4 => mkQ 319 1000
  | 3, 0 => mkQ (-79) 2500
  | 3, 1 => mkQ (-1239) 500
  | 3, 2 => mkQ (-833) 1250
  | 3, 3 => mkQ 1453 500
  | 3, 4 => mkQ (-239) 5000
  | 4, 0 => mkQ 399 1250
  | 4, 1 => mkQ (-239) 5000
  | 4, 2 => mkQ 319 1000
  | 4, 3 => mkQ (-239) 5000
  | 4, 4 => mkQ 843 1000
  | _, _ => zero

def c5L1 (i j : Fin 5) : RatQ :=
  match i.val, j.val with
  | 0, 0 => ofInt 1
  | 1, 0 => mkQ (-10019) 13804
  | 1, 1 => ofInt 1
  | 2, 0 => mkQ 5617 13804
  | 2, 1 => mkQ 49733627 501501647
  | 2, 2 => ofInt 1
  | 3, 0 => mkQ (-237) 6902
  | 3, 1 => mkQ (-517843686) 501501647
  | 3, 2 => mkQ (-101685802765) 185908147781
  | 3, 3 => ofInt 1
  | 4, 0 => mkQ 171 493
  | 4, 1 => mkQ 38073504 501501647
  | 4, 2 => mkQ 42848063273 185908147781
  | 4, 3 => mkQ 76375571064591 31193574791836
  | 4, 4 => ofInt 1
  | _, _ => zero

def c5D1 (i : Fin 5) : RatQ :=
  match i.val with
  | 0 => mkQ 3451 3750
  | 1 => mkQ 501501647 207060000
  | 2 => mkQ 185908147781 250750823500
  | 3 => mkQ 23395181093877 232385184726250
  | 4 => mkQ 11761972927965701 155967873959180000
  | _ => zero

def c5T2 (g : Fin 14) (i j : Fin 3) : RatQ :=
  match g.val, i.val, j.val with
  | 2, 0, 0 => mkQ 2 15
  | 3, 0, 1 => mkQ 1 10
  | 3, 1, 0 => mkQ 1 10
  | 4, 1, 1 => mkQ 1 5
  | 5, 0, 0 => mkQ 1 60
  | 5, 0, 1 => mkQ 1 30
  | 5, 0, 2 => mkQ (-1) 60
  | 5, 1, 0 => mkQ 1 30
  | 5, 1, 1 => mkQ (-1) 60
  | 5, 1, 2 => mkQ 1 60
  | 5, 2, 0 => mkQ (-1) 60
  | 5, 2, 1 => mkQ 1 60
  | 5, 2, 2 => mkQ 1 30
  | 6, 0, 0 => mkQ (-1) 10
  | 6, 0, 1 => mkQ (-1) 30
  | 6, 1, 0 => mkQ (-1) 30
  | 6, 1, 1 => mkQ (-1) 30
  | 7, 0, 0 => mkQ 1 10
  | 7, 1, 1 => mkQ (-1) 10
  | 8, 0, 0 => mkQ 1 15
  | 8, 0, 1 => mkQ (-1) 30
  | 8, 1, 0 => mkQ (-1) 30
  | 9, 0, 0 => mkQ (-4) 15
  | 9, 0, 1 => mkQ (-2) 15
  | 9, 1, 0 => mkQ (-2) 15
  | 10, 0, 0 => mkQ 1 15
  | 10, 0, 1 => mkQ (-1) 30
  | 10, 0, 2 => mkQ 1 60
  | 10, 1, 0 => mkQ (-1) 30
  | 10, 1, 2 => mkQ (-1) 60
  | 10, 2, 0 => mkQ 1 60
  | 10, 2, 1 => mkQ (-1) 60
  | 10, 2, 2 => mkQ (-1) 30
  | 11, 0, 2 => mkQ 1 12
  | 11, 1, 2 => mkQ (-1) 12
  | 11, 2, 0 => mkQ 1 12
  | 11, 2, 1 => mkQ (-1) 12
  | 11, 2, 2 => mkQ (-1) 6
  | 12, 0, 0 => mkQ 2 15
  | _, _, _ => zero

def c5Q2 (i j : Fin 3) : RatQ :=
  match i.val, j.val with
  | 0, 0 => mkQ 378 625
  | 0, 1 => mkQ (-357) 1250
  | 0, 2 => mkQ (-249) 500
  | 1, 0 => mkQ (-357) 1250
  | 1, 1 => mkQ 192 625
  | 1, 2 => mkQ 1657 5000
  | 2, 0 => mkQ (-249) 500
  | 2, 1 => mkQ 1657 5000
  | 2, 2 => mkQ 12311 5000
  | _, _ => zero

def c5L2 (i j : Fin 3) : RatQ :=
  match i.val, j.val with
  | 0, 0 => ofInt 1
  | 1, 0 => mkQ (-17) 36
  | 1, 1 => ofInt 1
  | 2, 0 => mkQ (-415) 504
  | 2, 1 => mkQ 2887 5170
  | 2, 2 => ofInt 1
  | _, _ => zero

def c5D2 (i : Fin 3) : RatQ :=
  match i.val with
  | 0 => mkQ 378 625
  | 1 => mkQ 517 3000
  | 2 => mkQ 180805461 90475000
  | _ => zero

def c5Block0 : FlagBlock 14 4 := ⟨c5T0, c5Q0, c5L0, c5D0⟩
def c5Block1 : FlagBlock 14 5 := ⟨c5T1, c5Q1, c5L1, c5D1⟩
def c5Block2 : FlagBlock 14 3 := ⟨c5T2, c5Q2, c5L2, c5D2⟩

/-- Exact kernel check of the 3-block (`4×4`, `5×5`, `3×3`) Erdős pentagon `24/625` certificate. -/
theorem erdos_pentagon_cert_valid :
    verifyThreeBlockCert 14 4 5 3 (mkQ 24 625) c5Obj c5Block0 c5Block1 c5Block2 = true := rfl

/--
**Theorem (`FS1b` — Erdős Pentagon Flag-Algebra Bound `π(C5; K3) ≤ 24/625`):**
For every valid `K3`-free 5-vertex flag homomorphism `φ`, the induced `C5` density is at most `24/625`.
-/
theorem erdos_pentagon_bound (phi : Fin 14 → RatQ)
    (hhom : FlagHomValid 14 phi)
    (hcs0 : FlagBlockCS 14 4 c5Block0 phi)
    (hcs1 : FlagBlockCS 14 5 c5Block1 phi)
    (hcs2 : FlagBlockCS 14 3 c5Block2 phi) :
    le (sumFin 14 (fun g => mul (phi g) (c5Obj g))) (mkQ 24 625) :=
  flag_psd_three_block_sound 14 4 5 3 (mkQ 24 625) c5Obj c5Block0 c5Block1 c5Block2 phi
    erdos_pentagon_cert_valid hhom hcs0 hcs1 hcs2

/--
**Theorem (`FS1b` — Balanced `C5`-Blowup Tightness `= 24/625`):**
The balanced 5-part `C5`-blowup 5-vertex distribution is nonnegative, sums to `1`, and achieves
`p(C5) = 24/625` exactly.
-/
theorem erdos_pentagon_c5_blowup_tight :
    verifyAllFin 14 (fun g => decLe zero (c5BlowupDens g)) = true ∧
    decEquiv (sumFinRed 14 c5BlowupDens) one = true ∧
    decEquiv (sumFinRed 14 (fun g => mulRed (c5BlowupDens g) (c5Obj g))) (mkQ 24 625) = true :=
  ⟨rfl, rfl, rfl⟩

/-! ## `BUG1a` & `BUG1b`: Adversarial Counterexample Witnesses -/

/--
**Theorem (`BUG1a` — Broken Normalization Refutation):**
With unnormalized densities `(0, 0, 6/5)` (`sum = 6/5 ≠ 1`), `p(K2) = 4/5 > 1/2`, violating
Mantel's bound, and `verifyMantelNormalized` rejects the witness fail-closed.
-/
theorem bug1a_broken_norm_refuted :
    verifyMantelNormalized zero zero (mkQ 6 5) = false ∧
    lt (mkQ 1 2) (mantelEdgeDensity zero zero (mkQ 6 5)) := by
  refine ⟨rfl, ?_⟩
  unfold mantelEdgeDensity lt add mul mkQ zero ofInt
  decide

/-- `2×2` Gram matrix with negative pivot `D_0 = -1/1000` (`BUG1b`). -/
def bug1bMatrix (i j : Fin 2) : RatQ :=
  if i.val = 0 && j.val = 0 then mkQ (-1) 1000
  else if i.val = 1 && j.val = 1 then one
  else zero

def bug1bL (i j : Fin 2) : RatQ :=
  if i = j then one else zero

def bug1bD (i : Fin 2) : RatQ :=
  if i.val = 0 then mkQ (-1) 1000 else one

def bug1bVec (i : Fin 2) : RatQ :=
  if i.val = 0 then one else zero

/--
**Theorem (`BUG1b` — Negative PSD Pivot Refutation):**
A flag Gram matrix with pivot `D_0 = -1/1000 < 0` fails `verifyLdltFast` (`= false`) AND has
an explicit unit test vector `e_0` with strictly negative quadratic form `e_0^T Q e_0 < 0`.
-/
theorem bug1b_neg_pivot_refuted :
    verifyLdltFast 2 bug1bMatrix bug1bL bug1bD = false ∧
    lt (quadForm 2 bug1bMatrix bug1bVec) zero := by
  refine ⟨rfl, ?_⟩
  unfold quadForm sumFin bug1bMatrix bug1bVec lt add mul mkQ zero one ofInt
  decide

end FlagSpecCert.FlagAlgebra
