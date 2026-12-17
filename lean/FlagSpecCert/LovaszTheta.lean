import FlagSpecCert.RatQ
import FlagSpecCert.FlagAlgebra

/-!
# FlagSpecCert.LovaszTheta — Pillar 3 (`FS3a` / `FS3b` + `BUG3a` / `BUG3b`)

Pure-`Init` constructive formalization of exact rational Lovász-Theta (`ϑ(G)`) Dual SDPs
(`arXiv:2609.30064`):
* **`FS3a`:** Symmetric dual Lovász matrix constraints (`M_{ij} = 1` on diagonal and non-edges),
  exact `LDL^T` PSD certificate `λ I_n - M = L D L^T` (`D ≥ 0`) implying `|S| ≤ λ` for every
  independent set `S`, integer ceiling corollary (`λ < k + 1 ⇒ |S| ≤ k`), and concrete exact-`Q`
  `C5` certificate (`a = -3/8`, `λ = 9/4 ⇒ α(C5) ≤ 2`) with tightness witness `{0, 2}`.
* **`FS3b`:** General Lovász-Theta primal-dual weak duality (`⟨J, X⟩ ≤ λ`) via exact rational
  Frobenius pairing `0 ≤ ⟨λ I_n - M, X⟩` for every primal `LDL^T` PSD matrix `X` with `tr(X) = 1`
  and `X_{ij} = 0` on edges.
* **`BUG3a` / `BUG3b`:** Dropped non-edge constraint refutations (single `(0, 2)` violation
  breaking `ϑ(C5) = √5` and dropped non-edges falsely yielding `λ = 9/5 < α(C5) = 2`), plus
  `-10^-9` pivot mirage and asymmetric matrix rejections.
-/

namespace FlagSpecCert.LovaszTheta

open FlagSpecCert.RatQ
open FlagSpecCert.FlagAlgebra

/-! ## `FS3a`: Independent Sets, Dual Lovász Constraints & Exact `LDL^T` Certification -/

/-- Independent set predicate on finite graph `adj : Fin n → Fin n → Bool`. -/
def IsIndepSet (n : Nat) (adj : Fin n → Fin n → Bool) (S : Fin n → Bool) : Prop :=
  ∀ i j : Fin n, S i = true → S j = true → adj i j = false

/-- Indicator vector `1_S ∈ {0, 1}^n` over `RatQ`. -/
def indepIndicator (n : Nat) (S : Fin n → Bool) (i : Fin n) : RatQ :=
  if S i then one else zero

/-- Cardinality `|S| = ∑_i [i ∈ S]` as a `Nat`. -/
def indepCard (n : Nat) (S : Fin n → Bool) : Nat :=
  sumNat n (fun i => if S i then 1 else 0)

/-- Dual Lovász matrix admissibility: symmetric, and `M_{ij} = 1` on diagonal & all non-edges. -/
def IsDualLovaszMatrix (n : Nat) (adj : Fin n → Fin n → Bool) (M : Fin n → Fin n → RatQ) : Prop :=
  (∀ i j : Fin n, equiv (M i j) (M j i)) ∧
  (∀ i j : Fin n, adj i j = false → equiv (M i j) one)

/-- Executable dual Lovász matrix checker (symmetry + `M_{ii} = 1` + non-edge `M_{ij} = 1`). -/
def verifyDualLovaszMatrix (n : Nat) (adj : Fin n → Fin n → Bool) (M : Fin n → Fin n → RatQ) : Bool :=
  verifyAllFin n fun i =>
    decEquiv (M i i) one &&
    verifyAllFin n fun j =>
      decEquiv (M i j) (M j i) &&
      (if adj i j then true else decEquiv (M i j) one)

/-- Executable complete Lovász-Theta dual SDP verifier (`λ ≥ 0`, valid `M`, `λ I - M = L D L^T`). -/
def verifyLovaszDual (n : Nat) (adj : Fin n → Fin n → Bool) (lam : RatQ)
    (M L : Fin n → Fin n → RatQ) (D : Fin n → RatQ) : Bool :=
  decLe zero lam &&
  verifyDualLovaszMatrix n adj M &&
  verifyLdltFast n (fun i j => sub (scalIdent n lam i j) (M i j)) L D

theorem verifyDualLovaszMatrix_sound (n : Nat) (adj : Fin n → Fin n → Bool) (M : Fin n → Fin n → RatQ)
    (h : verifyDualLovaszMatrix n adj M = true) :
    IsDualLovaszMatrix n adj M := by
  unfold verifyDualLovaszMatrix at h
  rw [verifyAllFin_iff] at h
  constructor
  · intro i j
    have hi := h i
    rw [Bool.and_eq_true, verifyAllFin_iff] at hi
    have hij := hi.2 j
    rw [Bool.and_eq_true] at hij
    exact (decEquiv_iff _ _).mp hij.1
  · intro i j hne
    have hi := h i
    rw [Bool.and_eq_true, verifyAllFin_iff] at hi
    have hij := hi.2 j
    rw [Bool.and_eq_true, hne] at hij
    exact (decEquiv_iff _ _).mp hij.2

theorem sumFin_ofNat_indep : ∀ (n : Nat) (S : Fin n → Bool),
    equiv (sumFin n (indepIndicator n S)) (ofNat (indepCard n S))
  | 0, _ => equiv_refl zero
  | n + 1, S => by
    simp only [sumFin, indepCard, sumNat, indepIndicator]
    have ih := sumFin_ofNat_indep n (fun i => S i.castSucc)
    have hstep : ∀ (a : Nat) (b : Bool),
        equiv (add (ofNat a) (if b then one else zero)) (ofNat (a + if b then 1 else 0)) := by
      intro a b
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact add_zero_equiv (ofNat a)
      | true =>
        simp only [↓reduceIte]
        unfold equiv add ofNat one ofInt
        dsimp only
        simp [Int.natCast_add]
    exact equiv_trans (add_congr ih (equiv_refl _)) (hstep _ (S (Fin.last n)))

theorem quadForm_sub (n : Nat) (A B : Fin n → Fin n → RatQ) (x : Fin n → RatQ) :
    equiv (quadForm n (fun i j => sub (A i j) (B i j)) x)
          (sub (quadForm n A x) (quadForm n B x)) := by
  unfold quadForm
  have h1 : equiv
      (sumFin n (fun i => sumFin n (fun j => mul (x i) (mul (sub (A i j) (B i j)) (x j)))))
      (sumFin n (fun i => sumFin n (fun j => sub (mul (x i) (mul (A i j) (x j))) (mul (x i) (mul (B i j) (x j)))))) := by
    refine sumFin_equiv n _ _ fun i => sumFin_equiv n _ _ fun j => ?_
    have hneg : ∀ p q : RatQ, equiv (mul (neg p) q) (neg (mul p q)) := by
      intro p q; unfold equiv mul neg; dsimp only; rw [Int.neg_mul, Int.neg_mul]
    have hnegR : ∀ p q : RatQ, equiv (mul p (neg q)) (neg (mul p q)) := by
      intro p q; unfold equiv mul neg; dsimp only; rw [Int.mul_neg, Int.neg_mul]
    have s1 : equiv (mul (sub (A i j) (B i j)) (x j))
                    (sub (mul (A i j) (x j)) (mul (B i j) (x j))) :=
      equiv_trans (right_distrib_equiv (A i j) (neg (B i j)) (x j))
        (add_congr (equiv_refl _) (hneg (B i j) (x j)))
    have s2 := mul_congr (equiv_refl (x i)) s1
    have s3 := left_distrib_equiv (x i) (mul (A i j) (x j)) (neg (mul (B i j) (x j)))
    have s4 := add_congr (equiv_refl (mul (x i) (mul (A i j) (x j)))) (hnegR (x i) (mul (B i j) (x j)))
    exact equiv_trans s2 (equiv_trans s3 s4)
  have h2 := sumFin_equiv n _ _ fun i => sumFin_sub n
    (fun j => mul (x i) (mul (A i j) (x j)))
    (fun j => mul (x i) (mul (B i j) (x j)))
  have h3 := sumFin_sub n
    (fun i => sumFin n (fun j => mul (x i) (mul (A i j) (x j))))
    (fun i => sumFin n (fun j => mul (x i) (mul (B i j) (x j))))
  exact equiv_trans h1 (equiv_trans h2 h3)

private theorem sumFin_ite_eq : ∀ (n : Nat) (i : Fin n) (v : RatQ),
    equiv (sumFin n (fun j => if i = j then v else zero)) v
  | 0, i, _ => absurd i.isLt (Nat.not_lt_zero _)
  | n + 1, i, v => by
    simp only [sumFin]
    by_cases hlast : i = Fin.last n
    · subst hlast
      have hinit : equiv (sumFin n (fun j : Fin n => if Fin.last n = j.castSucc then v else zero)) zero := by
        have hpt : ∀ j : Fin n, equiv (if Fin.last n = j.castSucc then v else zero) zero := fun j => by
          have hne : Fin.last n ≠ j.castSucc := fun heq => by
            have hval := congrArg Fin.val heq
            simp [Fin.last, Fin.castSucc] at hval
            have hlt := j.isLt
            rw [← hval] at hlt
            exact Nat.lt_irrefl n hlt
          simp [hne, equiv_refl]
        exact equiv_trans (sumFin_equiv n _ _ hpt) (sumFin_zero n)
      have hself : (if Fin.last n = Fin.last n then v else zero) = v := by simp
      rw [hself]
      have hz := equiv_trans (add_comm_equiv zero v) (add_zero_equiv v)
      exact equiv_trans (add_congr hinit (equiv_refl v)) hz
    · have hlt : i.val < n := by
        have hi := i.isLt
        by_cases h : i.val = n
        · exfalso; exact hlast (Fin.ext (by simp [Fin.last, h]))
        · exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) h
      let i' : Fin n := ⟨i.val, hlt⟩
      have hi_eq : i = i'.castSucc := Fin.ext rfl
      have hinit : equiv (sumFin n (fun j : Fin n => if i = j.castSucc then v else zero)) v := by
        have hpt : ∀ j : Fin n, (if i = j.castSucc then v else zero) = (if i' = j then v else zero) := fun j => by
          rw [hi_eq]
          by_cases heq : i' = j
          · subst heq; simp
          · have hne : i'.castSucc ≠ j.castSucc := fun h => heq (Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h))
            simp [heq, hne]
        have hfun : (fun j : Fin n => if i = j.castSucc then v else zero) = (fun j : Fin n => if i' = j then v else zero) :=
          funext hpt
        rw [hfun]
        exact sumFin_ite_eq n i' v
      have hlast0 : (if i = Fin.last n then v else zero) = zero := by simp [hlast]
      rw [hlast0]
      exact equiv_trans (add_congr hinit (equiv_refl zero)) (add_zero_equiv v)

theorem quadForm_scalIdent_indep (n : Nat) (lam : RatQ) (S : Fin n → Bool) :
    equiv (quadForm n (scalIdent n lam) (indepIndicator n S))
          (mul lam (ofNat (indepCard n S))) := by
  unfold quadForm scalIdent
  have hinner : ∀ i : Fin n,
      equiv (sumFin n (fun j => mul (indepIndicator n S i) (mul (if i = j then lam else zero) (indepIndicator n S j))))
            (mul lam (indepIndicator n S i)) := fun i => by
    have hpt : ∀ j : Fin n,
        equiv (mul (indepIndicator n S i) (mul (if i = j then lam else zero) (indepIndicator n S j)))
              (if i = j then mul lam (indepIndicator n S i) else zero) := fun j => by
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, indepIndicator]
        cases S i with
        | false =>
          have s1 := mul_zero_equiv lam
          have s2 := mul_congr (equiv_refl zero) s1
          have s3 := mul_zero_equiv zero
          exact equiv_trans s2 (equiv_trans s3 (equiv_symm (mul_zero_equiv lam)))
        | true =>
          have s1 := mul_one_equiv lam
          have s2 := mul_congr (equiv_refl one) s1
          have s3 := one_mul_equiv lam
          exact equiv_trans s2 (equiv_trans s3 (equiv_symm (mul_one_equiv lam)))
      · simp only [hij, ↓reduceIte]
        exact equiv_trans (mul_congr (equiv_refl _) (zero_mul_equiv _)) (mul_zero_equiv _)
    exact equiv_trans (sumFin_equiv n _ _ hpt) (sumFin_ite_eq n i (mul lam (indepIndicator n S i)))
  have h1 := sumFin_equiv n _ _ hinner
  have h2 := sumFin_mul_left n lam (indepIndicator n S)
  have h3 := mul_congr (equiv_refl lam) (sumFin_ofNat_indep n S)
  exact equiv_trans h1 (equiv_trans h2 h3)

theorem quadForm_dualLovasz_indep (n : Nat) (adj : Fin n → Fin n → Bool)
    (M : Fin n → Fin n → RatQ) (S : Fin n → Bool)
    (hM : IsDualLovaszMatrix n adj M)
    (hS : IsIndepSet n adj S) :
    equiv (quadForm n M (indepIndicator n S))
          (mul (ofNat (indepCard n S)) (ofNat (indepCard n S))) := by
  unfold quadForm
  have h1 : equiv
      (sumFin n (fun i => sumFin n (fun j => mul (indepIndicator n S i) (mul (M i j) (indepIndicator n S j)))))
      (sumFin n (fun i => sumFin n (fun j => mul (indepIndicator n S i) (indepIndicator n S j)))) := by
    refine sumFin_equiv n _ _ fun i => sumFin_equiv n _ _ fun j => ?_
    unfold indepIndicator
    cases hi : S i with
    | false =>
      exact equiv_trans (zero_mul_equiv _) (equiv_symm (zero_mul_equiv _))
    | true =>
      cases hj : S j with
      | false =>
        have s1 := mul_congr (equiv_refl one) (mul_zero_equiv (M i j))
        exact equiv_trans s1 (equiv_trans (mul_zero_equiv one) (equiv_symm (mul_zero_equiv one)))
      | true =>
        have hne : adj i j = false := hS i j hi hj
        have hM1 : equiv (M i j) one := hM.2 i j hne
        exact mul_congr (equiv_refl one) (equiv_trans (mul_congr hM1 (equiv_refl one)) (mul_one_equiv one))
  have h2 := sumFin_equiv n _ _ fun i => sumFin_mul_left n (indepIndicator n S i) (indepIndicator n S)
  have h3 := sumFin_mul_right n (indepIndicator n S) (sumFin n (indepIndicator n S))
  have h4 := mul_congr (sumFin_ofNat_indep n S) (sumFin_ofNat_indep n S)
  exact equiv_trans h1 (equiv_trans h2 (equiv_trans h3 h4))

/--
**Theorem (`FS3a` — Exact Rational Lovász-Theta Independent-Set Soundness):**
If `(λ, M, L, D)` passes `verifyLovaszDual n adj lam M L D = true`, then EVERY independent
set `S` of `G` satisfies `|S| ≤ λ` over `RatQ`.
-/
theorem dual_lovasz_certifies_indep_set (n : Nat) (adj : Fin n → Fin n → Bool) (lam : RatQ)
    (M L : Fin n → Fin n → RatQ) (D : Fin n → RatQ)
    (hcert : verifyLovaszDual n adj lam M L D = true)
    (S : Fin n → Bool) (hS : IsIndepSet n adj S) :
    le (ofNat (indepCard n S)) lam := by
  unfold verifyLovaszDual at hcert
  rw [Bool.and_eq_true, Bool.and_eq_true] at hcert
  have hlam : le zero lam := (decLe_iff zero lam).mp hcert.1.1
  have hM : IsDualLovaszMatrix n adj M := verifyDualLovaszMatrix_sound n adj M hcert.1.2
  have hpsd := verifyLdltFast_sound n _ L D hcert.2 (indepIndicator n S)
  cases hcard : indepCard n S with
  | zero => exact hlam
  | succ k =>
    have hsub : equiv (quadForm n (fun i j => sub (scalIdent n lam i j) (M i j)) (indepIndicator n S))
                      (sub (mul lam (ofNat (indepCard n S))) (mul (ofNat (indepCard n S)) (ofNat (indepCard n S)))) :=
      equiv_trans (quadForm_sub n (scalIdent n lam) M (indepIndicator n S))
        (sub_congr (quadForm_scalIdent_indep n lam S) (quadForm_dualLovasz_indep n adj M S hM hS))
    have hnn : le zero (sub (mul lam (ofNat (indepCard n S))) (mul (ofNat (indepCard n S)) (ofNat (indepCard n S)))) :=
      le_of_equiv_right hpsd hsub
    have hle_mul : le (mul (ofNat (indepCard n S)) (ofNat (indepCard n S))) (mul lam (ofNat (indepCard n S))) :=
      (le_iff_zero_le_sub _ _).mpr hnn
    rw [hcard] at hle_mul
    unfold le mul ofNat at hle_mul
    unfold le ofNat
    dsimp only at hle_mul ⊢
    simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one] at hle_mul ⊢
    have hpos : (0 : Int) < ((k + 1 : Nat) : Int) := Int.ofNat_lt.mpr (Nat.succ_pos k)
    have hre : ((k + 1 : Nat) : Int) * (lam.den : Int) * ((k + 1 : Nat) : Int) ≤
        lam.num * ((k + 1 : Nat) : Int) := by
      have hl : ((k + 1 : Nat) : Int) * (lam.den : Int) * ((k + 1 : Nat) : Int) =
          ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) * (lam.den : Int) :=
        Int.mul_right_comm _ _ _
      rw [hl]
      exact hle_mul
    exact Int.le_of_mul_le_mul_right hre hpos

/--
**Theorem (`FS3a` — Integer Floor Corollary):**
If `verifyLovaszDual` certifies `|S| ≤ λ` and `λ < k + 1`, then `|S| ≤ k` in `Nat`.
-/
theorem dual_lovasz_certifies_nat_floor (n k : Nat) (adj : Fin n → Fin n → Bool) (lam : RatQ)
    (M L : Fin n → Fin n → RatQ) (D : Fin n → RatQ)
    (hcert : verifyLovaszDual n adj lam M L D = true)
    (hlt : lt lam (ofNat (k + 1)))
    (S : Fin n → Bool) (hS : IsIndepSet n adj S) :
    indepCard n S ≤ k := by
  have hle := dual_lovasz_certifies_indep_set n adj lam M L D hcert S hS
  have hstrict : lt (ofNat (indepCard n S)) (ofNat (k + 1)) := by
    rw [lt_iff_not_le] at hlt ⊢
    intro hge
    exact hlt (le_trans hge hle)
  unfold lt ofNat at hstrict
  dsimp only at hstrict
  simp only [Int.natCast_one, Int.mul_one] at hstrict
  have hnat : indepCard n S < k + 1 := Int.ofNat_lt.mp hstrict
  exact Nat.le_of_lt_succ hnat

/-! ## `FS3b`: Primal-Dual Lovász-Theta Weak Duality (`⟨J, X⟩ ≤ λ`) -/

/-- Matrix trace `tr(X) = ∑_i X_{ii}`. -/
def matTrace (n : Nat) (X : Fin n → Fin n → RatQ) : RatQ :=
  sumFin n (fun i => X i i)

/-- Primal Lovász-Theta matrix admissibility (`X = L_X D_X L_X^T`, `D_X ≥ 0`, `tr(X) = 1`, `X_{ij} = 0` on edges). -/
def IsPrimalLovaszMatrix (n : Nat) (adj : Fin n → Fin n → Bool)
    (X LX : Fin n → Fin n → RatQ) (DX : Fin n → RatQ) : Prop :=
  (∀ i j : Fin n, equiv (X i j) (ldltMat n LX DX i j)) ∧
  (∀ p : Fin n, le zero (DX p)) ∧
  equiv (matTrace n X) one ∧
  (∀ i j : Fin n, adj i j = true → equiv (X i j) zero)

/--
**Theorem (`FS3b` — Lovász-Theta Primal-Dual Weak Duality):**
For ANY primal feasible matrix `X` (`X ≽ 0`, `tr(X) = 1`, `X_{ij} = 0` on edges) and ANY
passing dual `LDL^T` certificate `(λ, M, L, D)`, `⟨J, X⟩ ≤ λ`.
-/
theorem lovasz_weak_duality (n : Nat) (adj : Fin n → Fin n → Bool) (lam : RatQ)
    (M L X LX : Fin n → Fin n → RatQ) (D DX : Fin n → RatQ)
    (hcert : verifyLovaszDual n adj lam M L D = true)
    (hprimal : IsPrimalLovaszMatrix n adj X LX DX) :
    le (frobInner n (fun _ _ => one) X) lam := by
  unfold verifyLovaszDual at hcert
  rw [Bool.and_eq_true, Bool.and_eq_true] at hcert
  have hM : IsDualLovaszMatrix n adj M := verifyDualLovaszMatrix_sound n adj M hcert.1.2
  have hldlt := hcert.2
  unfold verifyLdltFast at hldlt
  rw [Bool.and_eq_true, verifyAllFin_iff, verifyAllFin_iff] at hldlt
  have hD : ∀ p : Fin n, le zero (D p) := fun p => (decLe_iff zero (D p)).mp (hldlt.1 p)
  have hS_eq : ∀ i j : Fin n, equiv (sub (scalIdent n lam i j) (M i j)) (ldltMat n L D i j) := fun i j => by
    have hij := (decEquiv_iff _ _).mp ((verifyAllFin_iff n _).mp (hldlt.2 i) j)
    exact equiv_trans hij (ldltMatRed_equiv n L D i j)
  have hfrob_nn : le zero (frobInner n (fun i j => sub (scalIdent n lam i j) (M i j)) X) :=
    frobInner_psd_nonneg n _ X L LX D DX hS_eq hprimal.1 hD hprimal.2.1
  -- Split ⟨λ I - M, X⟩ = ⟨λ I, X⟩ - ⟨M, X⟩
  have hsplit : equiv
      (frobInner n (fun i j => sub (scalIdent n lam i j) (M i j)) X)
      (sub (frobInner n (scalIdent n lam) X) (frobInner n M X)) := by
    unfold frobInner
    have hneg : ∀ p q : RatQ, equiv (mul (neg p) q) (neg (mul p q)) := by
      intro p q; unfold equiv mul neg; dsimp only; rw [Int.neg_mul, Int.neg_mul]
    have s1 := sumFin_equiv n _ _ fun i => sumFin_equiv n _ _ fun j =>
      equiv_trans (right_distrib_equiv (scalIdent n lam i j) (neg (M i j)) (X i j))
        (add_congr (equiv_refl _) (hneg (M i j) (X i j)))
    have s2 := sumFin_equiv n _ _ fun i => sumFin_sub n
      (fun j => mul (scalIdent n lam i j) (X i j))
      (fun j => mul (M i j) (X i j))
    have s3 := sumFin_sub n
      (fun i => sumFin n (fun j => mul (scalIdent n lam i j) (X i j)))
      (fun i => sumFin n (fun j => mul (M i j) (X i j)))
    exact equiv_trans s1 (equiv_trans s2 s3)
  -- ⟨λ I, X⟩ = λ * tr(X) = λ
  have htr : equiv (frobInner n (scalIdent n lam) X) lam := by
    unfold frobInner scalIdent
    have hrow : ∀ i : Fin n,
        equiv (sumFin n (fun j => mul (if i = j then lam else zero) (X i j))) (mul lam (X i i)) := fun i => by
      have hpt : ∀ j : Fin n,
          equiv (mul (if i = j then lam else zero) (X i j)) (if i = j then mul lam (X i i) else zero) := fun j => by
        by_cases hij : i = j
        · subst hij; simp [equiv_refl]
        · simp only [hij, ↓reduceIte]; exact zero_mul_equiv _
      exact equiv_trans (sumFin_equiv n _ _ hpt) (sumFin_ite_eq n i (mul lam (X i i)))
    have h1 := sumFin_equiv n _ _ hrow
    have h2 := sumFin_mul_left n lam (fun i => X i i)
    have h3 := mul_congr (equiv_refl lam) hprimal.2.2.1
    exact equiv_trans h1 (equiv_trans h2 (equiv_trans h3 (mul_one_equiv lam)))
  -- ⟨M, X⟩ = ⟨J, X⟩ because M_{ij} = 1 on non-edges and X_{ij} = 0 on edges
  have hMX : equiv (frobInner n M X) (frobInner n (fun _ _ => one) X) := by
    unfold frobInner
    refine sumFin_equiv n _ _ fun i => sumFin_equiv n _ _ fun j => ?_
    cases hadj : adj i j with
    | false => exact mul_congr (hM.2 i j hadj) (equiv_refl (X i j))
    | true =>
      have hx0 : equiv (X i j) zero := hprimal.2.2.2 i j hadj
      exact equiv_trans (equiv_trans (mul_congr (equiv_refl (M i j)) hx0) (mul_zero_equiv _))
        (equiv_symm (equiv_trans (mul_congr (equiv_refl one) hx0) (mul_zero_equiv _)))
  have hdiff : equiv (frobInner n (fun i j => sub (scalIdent n lam i j) (M i j)) X)
                     (sub lam (frobInner n (fun _ _ => one) X)) :=
    equiv_trans hsplit (sub_congr htr hMX)
  exact (le_iff_zero_le_sub _ _).mpr (le_of_equiv_right hfrob_nn hdiff)

/-! ## Concrete `C5` Exact Rational Certificate (`a = -3/8`, `λ = 9/4 ⇒ α(C5) ≤ 2`) -/

/-- Exact 5-cycle graph `C5` adjacency. -/
def c5Adj (i j : Fin 5) : Bool :=
  (i.val + 1) % 5 == j.val || (j.val + 1) % 5 == i.val

/-- Exact rational dual Lovász matrix `M_{C5}(-3/8)`. -/
def c5DualM (i j : Fin 5) : RatQ :=
  if c5Adj i j then mkQ (-3) 8 else one

/-- Exact lower-triangular factor `L` of `(9/4) I_5 - M_{C5}(-3/8)`. -/
def c5DualL (i j : Fin 5) : RatQ :=
  match i.val, j.val with
  | 0, 0 => one
  | 1, 0 => mkQ 3 10
  | 1, 1 => one
  | 2, 0 => mkQ (-4) 5
  | 2, 1 => mkQ 54 91
  | 2, 2 => one
  | 3, 0 => mkQ (-4) 5
  | 3, 1 => mkQ (-8) 13
  | 3, 2 => mkQ (-7) 36
  | 3, 3 => one
  | 4, 0 => mkQ 3 10
  | 4, 1 => mkQ (-89) 91
  | 4, 2 => mkQ (-29) 36
  | 4, 3 => ofInt (-1)
  | 4, 4 => one
  | _, _ => zero

/-- Exact nonnegative diagonal pivots `D = [5/4, 91/80, 9/182, 5/288, 0]`. -/
def c5DualD (i : Fin 5) : RatQ :=
  match i.val with
  | 0 => mkQ 5 4
  | 1 => mkQ 91 80
  | 2 => mkQ 9 182
  | 3 => mkQ 5 288
  | _ => zero

/-- Exact kernel verification of the `C5` Lovász-Theta dual SDP certificate at `λ = 9/4`. -/
theorem c5_lovasz_dual_cert_valid :
    verifyLovaszDual 5 c5Adj (mkQ 9 4) c5DualM c5DualL c5DualD = true := rfl

/--
**Theorem (`FS3a` — Exact Rational `α(C5) ≤ 2` via `λ = 9/4 < 3`):**
Every independent set `S` of `C5` has cardinality at most `2`.
-/
theorem alpha_c5_le_two (S : Fin 5 → Bool) (hS : IsIndepSet 5 c5Adj S) :
    indepCard 5 S ≤ 2 :=
  dual_lovasz_certifies_nat_floor 5 2 c5Adj (mkQ 9 4) c5DualM c5DualL c5DualD
    c5_lovasz_dual_cert_valid (by unfold lt mkQ ofNat; decide) S hS

/-- Independent set witness `{0, 2}` proving `α(C5) ≥ 2` (tightness). -/
def c5IndepWitness (i : Fin 5) : Bool := i.val == 0 || i.val == 2

theorem c5_indep_witness_tight :
    IsIndepSet 5 c5Adj c5IndepWitness ∧ indepCard 5 c5IndepWitness = 2 := by
  refine ⟨?_, rfl⟩
  intro i j hi hj
  revert i j hi hj
  decide

/-! ## `BUG3a` & `BUG3b`: Adversarial Counterexample Witnesses -/

/-- `BUG3a` witness 1: `C5` matrix dropping only the `(0, 2)` non-edge constraint (`M[0,2] = 0`). -/
def bug3aDropOneM (i j : Fin 5) : RatQ :=
  if (i.val == 0 && j.val == 2) || (i.val == 2 && j.val == 0) then zero
  else c5DualM i j

/-- `BUG3a` witness 2: `C5` matrix dropping all non-edge constraints (`M = I_5`). -/
def bug3aDropAllM (i j : Fin 5) : RatQ :=
  if i = j then one else zero

def bug3aIdentL (i j : Fin 5) : RatQ :=
  if i = j then one else zero

def bug3aDropAllD (_ : Fin 5) : RatQ := mkQ 4 5

/--
**Theorem (`BUG3a` — Dropped Non-Edge Constraint Refutation):**
1. Dropping even the single non-edge constraint `(0, 2)` on `C5` fails `verifyDualLovaszMatrix`
   (`= false`).
2. Dropping all non-edge constraints (`M = I_5`) fails `verifyDualLovaszMatrix` (`= false`),
   yet `(9/5) I_5 - M = (4/5) I_5` passes `verifyLdltFast` at `λ = 9/5 < 2 = α(C5)`, demonstrating
   why omitting non-edge constraints causes an unsound bound below `α(C5)`.
-/
theorem bug3a_dropped_nonedge_refuted :
    verifyDualLovaszMatrix 5 c5Adj bug3aDropOneM = false ∧
    verifyDualLovaszMatrix 5 c5Adj bug3aDropAllM = false ∧
    verifyLdltFast 5 (fun i j => sub (scalIdent 5 (mkQ 9 5) i j) (bug3aDropAllM i j)) bug3aIdentL bug3aDropAllD = true ∧
    lt (mkQ 9 5) (ofNat (indepCard 5 c5IndepWitness)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold lt mkQ ofNat indepCard c5IndepWitness sumNat
  decide

/-- `BUG3b` witness 1: `-10^-9` negative pivot mirage matrix. -/
def bug3bMirageM (i j : Fin 2) : RatQ :=
  if i.val == 0 && j.val == 0 then mkQ (-1) 1000000000
  else if i.val == 1 && j.val == 1 then one
  else zero

def bug3bMirageL (i j : Fin 2) : RatQ := if i = j then one else zero
def bug3bMirageD (i : Fin 2) : RatQ := if i.val == 0 then mkQ (-1) 1000000000 else one
def bug3bUnitVec (i : Fin 2) : RatQ := if i.val == 0 then one else zero

/-- `BUG3b` witness 2: asymmetric dual matrix (`M[0,1] = -3/8 ≠ 0 = M[1,0]`). -/
def bug3bAsymM (i j : Fin 5) : RatQ :=
  if i.val == 1 && j.val == 0 then zero else c5DualM i j

/--
**Theorem (`BUG3b` — Negative `-10^-9` Pivot Mirage & Asymmetry Refutation):**
Both a `-10^-9` negative pivot matrix (rejected by `verifyLdltFast = false` with explicit
negative-energy vector `e_0`) and an asymmetric dual matrix (rejected by `verifyDualLovaszMatrix = false`)
are blocked fail-closed.
-/
theorem bug3b_neg_pivot_and_asym_refuted :
    verifyLdltFast 2 bug3bMirageM bug3bMirageL bug3bMirageD = false ∧
    lt (quadForm 2 bug3bMirageM bug3bUnitVec) zero ∧
    verifyDualLovaszMatrix 5 c5Adj bug3bAsymM = false := by
  refine ⟨rfl, ?_, rfl⟩
  unfold quadForm sumFin bug3bMirageM bug3bUnitVec lt add mul mkQ zero one ofInt
  decide

end FlagSpecCert.LovaszTheta
