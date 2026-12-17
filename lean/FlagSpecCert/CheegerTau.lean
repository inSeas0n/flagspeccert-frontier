import FlagSpecCert.RatQ
import FlagSpecCert.FlagAlgebra
import FlagSpecCert.LocalFlag
import FlagSpecCert.LovaszTheta
import FlagSpecCert.RamanujanLift

/-!
# FlagSpecCert.CheegerTau — Pillar 5 (`FS5a` / `FS5b`, Compositional Gate & `BUG5a` / `BUG5b`)

Pure-`Init` constructive formalization of the Second-Largest Spectral Gap from `1` (`τ`) and
Sharp Cut-Rayleigh Lower Bound (`arXiv:2606.08061`):
* **`FS5a` (Prop. 1):** Normalized Laplacian trace `∑ λ_i = n` with `λ_1 = 0` forces `λ_n > 1`;
  the second-largest spectral gap from `1` obeys `τ = max_{i ≥ 2} |1 - λ_i| = max(1 - λ_2, λ_n - 1)`;
  on any bipartite graph (`λ_n = 2`), `τ = 1` unconditionally; `τ < 1 ↔ 0 < λ_2 ∧ λ_n < 2`.
* **`FS5b` (Thm. 1):** Constructive degree-weighted cut test vector `f_S` (`f_S ⊥_D 1`,
  `‖f_S‖_D^2 = vol(S) vol(S̄) vol(V)`, `‖P f_S‖_D^2 = vol(V)^2 ∑_w e(w,S)^2/d_w - vol(V) vol(S)^2`),
  yielding the zero-square-root cleared-denominator & rational cut-Rayleigh lower bound
  `τ^2 ≥ (vol(V)/vol(S̄))((1/vol(S)) ∑_w e(w,S)^2/d_w) - vol(S)/vol(S̄)` and exact sharpness `= 1`
  on `C4` with `S = {0, 2}`.
* **Compositional End-to-End Pipeline Gate:** `verifyFlagSpecPipeline` & `verifyFlagSpecPipeline_sound`
  composing Pillars 1–5 (`FS1`–`FS5`) fail-closed.
* **`BUG5a` / `BUG5b`:** Bipartite `1 - λ_2 = 3/4 < τ = 1` underestimate and dropped
  `-vol(S)/vol(S̄)` orthogonalization term (`C4` RHS `= 2 > 1`) + trivial empty/full cut guard.
-/

namespace FlagSpecCert.CheegerTau

open FlagSpecCert.RatQ
open FlagSpecCert.FlagAlgebra
open FlagSpecCert.LocalFlag
open FlagSpecCert.LovaszTheta
open FlagSpecCert.RamanujanLift

/-! ## `FS5a`: Normalized Laplacian Trace, `τ = max(1 - λ_2, λ_n - 1)` & Bipartite Guard -/

/-- Exact rational absolute distance from `1`: `|1 - x|`. -/
def absDiffFromOne (x : RatQ) : RatQ :=
  if decLe x one then sub one x else sub x one

/-- Endpoint formula for the second-largest spectral gap from `1`: `max(1 - λ_2, λ_n - 1)`. -/
def tauMax (lam2 lamN : RatQ) : RatQ :=
  if decLe (sub one lam2) (sub lamN one) then sub lamN one else sub one lam2

private theorem zero_lt_of_two_le {n : Nat} (hn : 2 ≤ n) : 0 < n :=
  Nat.lt_of_lt_of_le (by decide) hn

private theorem one_lt_of_two_le {n : Nat} (hn : 2 ≤ n) : 1 < n :=
  Nat.lt_of_lt_of_le (by decide) hn

private theorem pred_lt_of_two_le {n : Nat} (hn : 2 ≤ n) : n - 1 < n := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m => exact Nat.lt_succ_self m

private theorem le_total_ct (a b : RatQ) : le a b ∨ le b a :=
  Int.le_total _ _

/-- `absDiffFromOne x` dominates both `1 - x` and `x - 1`. -/
theorem absDiffFromOne_ge_both (x : RatQ) :
    le (sub one x) (absDiffFromOne x) ∧ le (sub x one) (absDiffFromOne x) := by
  unfold absDiffFromOne
  by_cases h : decLe x one = true
  · simp only [h, ↓reduceIte]
    have hx1 : le x one := (decLe_iff x one).mp h
    refine ⟨le_refl _, ?_⟩
    -- x ≤ 1 ⇒ x - 1 ≤ 0 ≤ 1 - x
    have h01 : le zero (sub one x) := (le_iff_zero_le_sub x one).mp hx1
    have hneg : le (sub x one) zero := by
      unfold le one ofInt at hx1
      unfold le sub add neg zero one ofInt
      dsimp only at hx1 ⊢
      simp only [Int.natCast_one, Int.mul_one, Int.one_mul, Int.zero_mul, Int.neg_mul] at hx1 ⊢
      have hsub := Int.add_le_add_right hx1 (-(x.den : Int))
      rw [Int.add_right_neg] at hsub
      exact hsub
    exact le_trans hneg h01
  · have hf : decLe x one = false := by cases hdec : decLe x one <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have h1x : le one x := by
      rcases le_total_ct x one with hle | hge
      · exact absurd ((decLe_iff x one).mpr hle) h
      · exact hge
    refine ⟨?_, le_refl _⟩
    have h01 : le zero (sub x one) := (le_iff_zero_le_sub one x).mp h1x
    have hneg : le (sub one x) zero := by
      unfold le one ofInt at h1x
      unfold le sub add neg zero one ofInt
      dsimp only at h1x ⊢
      simp only [Int.natCast_one, Int.mul_one, Int.zero_mul] at h1x ⊢
      rw [Int.one_mul] at h1x ⊢
      have hsub := Int.add_le_add_right h1x (-x.num)
      rw [Int.add_right_neg] at hsub
      exact hsub
    exact le_trans hneg h01

/-- Universal characterization: `|1 - x| ≤ y ↔ (1 - x ≤ y ∧ x - 1 ≤ y)`. -/
theorem absDiffFromOne_le_iff (x y : RatQ) :
    le (absDiffFromOne x) y ↔ le (sub one x) y ∧ le (sub x one) y := by
  constructor
  · intro h
    have hb := absDiffFromOne_ge_both x
    exact ⟨le_trans hb.1 h, le_trans hb.2 h⟩
  · intro ⟨h1, h2⟩
    unfold absDiffFromOne
    by_cases h : decLe x one = true
    · simp only [h, ↓reduceIte]; exact h1
    · have hf : decLe x one = false := by cases hdec : decLe x one <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h2

private theorem sub_le_sub_left_ct (a b c : RatQ) (h : le b c) : le (sub a c) (sub a b) := by
  unfold le at h
  unfold le sub add neg
  dsimp only at h ⊢
  simp only [Int.natCast_mul, Int.add_mul, Int.neg_mul]
  have ha2 : (0 : Int) ≤ (a.den : Int) * (a.den : Int) :=
    Int.mul_nonneg (Int.le_of_lt (den_int_pos a)) (Int.le_of_lt (den_int_pos a))
  have hscaled := Int.mul_le_mul_of_nonneg_right h ha2
  have k1 : a.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) =
      a.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have k2 : c.num * (a.den : Int) * ((a.den : Int) * (b.den : Int)) =
      c.num * (b.den : Int) * ((a.den : Int) * (a.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have k3 : b.num * (a.den : Int) * ((a.den : Int) * (c.den : Int)) =
      b.num * (c.den : Int) * ((a.den : Int) * (a.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [k1, k2, k3]
  exact Int.add_le_add_left (Int.neg_le_neg hscaled) _

private theorem sub_le_sub_right_ct (a b c : RatQ) (h : le a b) : le (sub a c) (sub b c) := by
  unfold le at h
  unfold le sub add neg
  dsimp only at h ⊢
  simp only [Int.natCast_mul, Int.add_mul, Int.neg_mul]
  have hc2 : (0 : Int) ≤ (c.den : Int) * (c.den : Int) :=
    Int.mul_nonneg (Int.le_of_lt (den_int_pos c)) (Int.le_of_lt (den_int_pos c))
  have hscaled := Int.mul_le_mul_of_nonneg_right h hc2
  have k1 : a.num * (c.den : Int) * ((b.den : Int) * (c.den : Int)) =
      a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have k2 : b.num * (c.den : Int) * ((a.den : Int) * (c.den : Int)) =
      b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have k3 : c.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) =
      c.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [k1, k2, k3]
  exact Int.add_le_add_right hscaled _

/-- Auxiliary: `sumFin (m + 1) f ≤ m · M` whenever `f 0 = 0` and `∀ i, f i ≤ M`. -/
private theorem sumFin_le_pred_mul_max : ∀ (m : Nat) (f : Fin (m + 1) → RatQ) (M : RatQ),
    equiv (f ⟨0, Nat.zero_lt_succ m⟩) zero →
    (∀ i : Fin (m + 1), le (f i) M) →
    le (sumFin (m + 1) f) (mul (ofNat m) M)
  | 0, f, M, h0, _ => by
    simp only [sumFin]
    have hsum : equiv (add zero (f (Fin.last 0))) zero :=
      equiv_trans (add_congr (equiv_refl zero) h0) (add_zero_equiv zero)
    have hrhs : equiv (mul (ofNat 0) M) zero := zero_mul_equiv M
    exact le_of_equiv_left hsum (le_of_equiv_right (le_refl zero) (equiv_symm hrhs))
  | m + 1, f, M, h0, hle => by
    simp only [sumFin]
    have hih := sumFin_le_pred_mul_max m (fun i => f i.castSucc) M h0 (fun i => hle i.castSucc)
    have hlast := hle (Fin.last (m + 1))
    have hadd := add_le_add hih hlast
    have hcomb : equiv (add (mul (ofNat m) M) M) (mul (ofNat (m + 1)) M) := by
      have s1 := add_congr (equiv_refl (mul (ofNat m) M)) (equiv_symm (one_mul_equiv M))
      have s2 := equiv_symm (right_distrib_equiv (ofNat m) one M)
      have s3 : equiv (add (ofNat m) one) (ofNat (m + 1)) := by
        unfold equiv add ofNat one ofInt; dsimp only
        simp only [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.natCast_add]
      exact equiv_trans s1 (equiv_trans s2 (mul_congr s3 (equiv_refl M)))
    exact le_of_equiv_right hadd hcomb

/--
**Theorem (`FS5a` — `arXiv:2606.08061` Prop. 1 Part 1: Trace Forces `λ_n > 1`):**
For any `n ≥ 2` and normalized Laplacian eigenvalues `λ : Fin n → RatQ` with `λ_1 = 0`,
`λ_i ≤ λ_n` for all `i`, and trace `∑_{i=1}^n λ_i = n`, we necessarily have `λ_n > 1`.
-/
theorem laplacian_trace_forces_ln_gt_one (n : Nat) (hn : 2 ≤ n) (lam : Fin n → RatQ)
    (hlam0 : equiv (lam ⟨0, zero_lt_of_two_le hn⟩) zero)
    (hmax : ∀ i : Fin n, le (lam i) (lam ⟨n - 1, pred_lt_of_two_le hn⟩))
    (htrace : equiv (sumFin n lam) (ofNat n)) :
    lt one (lam ⟨n - 1, pred_lt_of_two_le hn⟩) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    have hsum_le := sumFin_le_pred_mul_max m lam (lam ⟨m, Nat.lt_succ_self m⟩) hlam0 hmax
    have hn_le : le (ofNat (m + 1)) (mul (ofNat m) (lam ⟨m, Nat.lt_succ_self m⟩)) :=
      le_of_equiv_left (equiv_symm htrace) hsum_le
    unfold le mul ofNat at hn_le
    unfold lt one ofInt
    dsimp only at hn_le ⊢
    simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul] at hn_le ⊢
    -- hn_le : (m + 1) * den ≤ m * num; deduce den < num since 0 < den
    have hden_pos : (0 : Int) < ((lam ⟨m, Nat.lt_succ_self m⟩).den : Int) :=
      den_int_pos (lam ⟨m, Nat.lt_succ_self m⟩)
    have hstep : ((m : Int) * ((lam ⟨m, Nat.lt_succ_self m⟩).den : Int)) +
        ((lam ⟨m, Nat.lt_succ_self m⟩).den : Int) ≤
        (m : Int) * (lam ⟨m, Nat.lt_succ_self m⟩).num := by
      have heq : (((m + 1 : Nat) : Int)) * ((lam ⟨m, Nat.lt_succ_self m⟩).den : Int) =
          (m : Int) * ((lam ⟨m, Nat.lt_succ_self m⟩).den : Int) + ((lam ⟨m, Nat.lt_succ_self m⟩).den : Int) := by
        rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      rw [← heq]
      exact hn_le
    have hstrict : (m : Int) * ((lam ⟨m, Nat.lt_succ_self m⟩).den : Int) <
        (m : Int) * (lam ⟨m, Nat.lt_succ_self m⟩).num := by
      have hlt := Int.add_lt_add_left hden_pos ((m : Int) * ((lam ⟨m, Nat.lt_succ_self m⟩).den : Int))
      rw [Int.add_zero] at hlt
      exact Int.lt_of_lt_of_le hlt hstep
    by_cases hgt : ((lam ⟨m, Nat.lt_succ_self m⟩).den : Int) < (lam ⟨m, Nat.lt_succ_self m⟩).num
    · exact hgt
    · exfalso
      have hle_num : (lam ⟨m, Nat.lt_succ_self m⟩).num ≤ ((lam ⟨m, Nat.lt_succ_self m⟩).den : Int) :=
        Int.not_lt.mp hgt
      have hmul_le := Int.mul_le_mul_of_nonneg_left hle_num (Int.natCast_nonneg m)
      exact Int.not_le.mpr hstrict hmul_le

/--
**Theorem (`FS5a` — `arXiv:2606.08061` Prop. 1 Part 2: `τ = max(1 - λ_2, λ_n - 1)`):**
Whenever `λ_2 ≤ λ_i ≤ λ_n` for all `i ≥ 1` and `1 < λ_n`:
1. Every `i ≥ 1` satisfies `|1 - λ_i| ≤ tauMax λ_2 λ_n`.
2. `tauMax λ_2 λ_n` is attained exactly by either `|1 - λ_2|` or `|1 - λ_n|`.
-/
theorem tau_eq_max_endpoints (n : Nat) (hn : 2 ≤ n) (lam : Fin n → RatQ)
    (hord : ∀ i : Fin n, 1 ≤ i.val →
      le (lam ⟨1, one_lt_of_two_le hn⟩) (lam i) ∧ le (lam i) (lam ⟨n - 1, pred_lt_of_two_le hn⟩))
    (hln : lt one (lam ⟨n - 1, pred_lt_of_two_le hn⟩)) :
    (∀ i : Fin n, 1 ≤ i.val →
      le (absDiffFromOne (lam i)) (tauMax (lam ⟨1, one_lt_of_two_le hn⟩) (lam ⟨n - 1, pred_lt_of_two_le hn⟩))) ∧
    (equiv (tauMax (lam ⟨1, one_lt_of_two_le hn⟩) (lam ⟨n - 1, pred_lt_of_two_le hn⟩))
           (absDiffFromOne (lam ⟨1, one_lt_of_two_le hn⟩)) ∨
     equiv (tauMax (lam ⟨1, one_lt_of_two_le hn⟩) (lam ⟨n - 1, pred_lt_of_two_le hn⟩))
           (absDiffFromOne (lam ⟨n - 1, pred_lt_of_two_le hn⟩))) := by
  let l2 := lam ⟨1, one_lt_of_two_le hn⟩
  let lN := lam ⟨n - 1, pred_lt_of_two_le hn⟩
  have htau_ge_l2 : le (sub one l2) (tauMax l2 lN) := by
    unfold tauMax
    by_cases h : decLe (sub one l2) (sub lN one) = true
    · simp only [h, ↓reduceIte]; exact (decLe_iff _ _).mp h
    · have hf : decLe (sub one l2) (sub lN one) = false := by cases hdec : decLe (sub one l2) (sub lN one) <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact le_refl _
  have htau_ge_lN : le (sub lN one) (tauMax l2 lN) := by
    unfold tauMax
    by_cases h : decLe (sub one l2) (sub lN one) = true
    · simp only [h, ↓reduceIte]; exact le_refl _
    · have hf : decLe (sub one l2) (sub lN one) = false := by cases hdec : decLe (sub one l2) (sub lN one) <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rcases le_total_ct (sub one l2) (sub lN one) with hle | hge
      · exact absurd ((decLe_iff _ _).mpr hle) h
      · exact hge
  constructor
  · intro i hi
    have ho := hord i hi
    rw [absDiffFromOne_le_iff]
    exact ⟨le_trans (sub_le_sub_left_ct one l2 (lam i) ho.1) htau_ge_l2,
           le_trans (sub_le_sub_right_ct (lam i) lN one ho.2) htau_ge_lN⟩
  · unfold tauMax
    by_cases h : decLe (sub one l2) (sub lN one) = true
    · right
      dsimp only [l2, lN] at h ⊢
      simp only [h, ↓reduceIte]
      unfold absDiffFromOne
      have hnotle : decLe (lam ⟨n - 1, pred_lt_of_two_le hn⟩) one = false := by
        cases hdec : decLe (lam ⟨n - 1, pred_lt_of_two_le hn⟩) one
        · rfl
        · exfalso
          exact (lt_iff_not_le one (lam ⟨n - 1, pred_lt_of_two_le hn⟩)).mp hln ((decLe_iff _ one).mp hdec)
      rw [hnotle]
      exact equiv_refl _
    · left
      have hf : decLe (sub one l2) (sub lN one) = false := by cases hdec : decLe (sub one l2) (sub lN one) <;> simp_all
      dsimp only [l2, lN] at hf ⊢
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      -- Since 0 < lN - 1 < 1 - l2, we have l2 < 1, so absDiffFromOne l2 = 1 - l2
      have hlt_gap : lt (sub (lam ⟨n - 1, pred_lt_of_two_le hn⟩) one) (sub one (lam ⟨1, one_lt_of_two_le hn⟩)) := by
        rw [lt_iff_not_le]
        intro hle
        exact h ((decLe_iff _ _).mpr hle)
      have hlN_pos : lt zero (sub (lam ⟨n - 1, pred_lt_of_two_le hn⟩) one) := by
        unfold lt one ofInt at hln
        unfold lt sub add neg zero one ofInt
        dsimp only at hln ⊢
        simp only [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.one_mul, Int.neg_mul] at hln ⊢
        have hsub := Int.add_lt_add_right hln (-((lam ⟨n - 1, pred_lt_of_two_le hn⟩).den : Int))
        rw [Int.add_right_neg] at hsub
        exact hsub
      have hl2_pos : lt zero (sub one (lam ⟨1, one_lt_of_two_le hn⟩)) := by
        rw [lt_iff_not_le] at hlt_gap ⊢
        intro hle
        have hlN_le : le zero (sub (lam ⟨n - 1, pred_lt_of_two_le hn⟩) one) :=
          Int.le_of_lt hlN_pos
        exact hlt_gap (le_trans hle hlN_le)
      have hl2_le1 : decLe (lam ⟨1, one_lt_of_two_le hn⟩) one = true := by
        apply (decLe_iff _ one).mpr
        unfold lt sub add neg zero one ofInt at hl2_pos
        unfold le one ofInt
        dsimp only at hl2_pos ⊢
        simp only [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.one_mul] at hl2_pos ⊢
        have hadd := Int.add_lt_add_right hl2_pos (lam ⟨1, one_lt_of_two_le hn⟩).num
        rw [Int.zero_add, Int.add_assoc, Int.add_left_neg, Int.add_zero] at hadd
        exact Int.le_of_lt hadd
      unfold absDiffFromOne
      rw [hl2_le1]
      exact equiv_refl _

/--
**Theorem (`FS5a` — Bipartite Guard: `λ_n = 2 ⇒ τ = 1`):**
On any bipartite graph (`0 ≤ λ_2` and `λ_n = 2`), the second-largest spectral gap from `1` is
identically `τ = 1`, regardless of how small `1 - λ_2` is.
-/
theorem bipartite_tau_eq_one (lam2 lamN : RatQ)
    (h0 : le zero lam2) (h2 : equiv lamN (ofInt 2)) :
    equiv (tauMax lam2 lamN) one := by
  have hsubN : equiv (sub lamN one) one := by
    have h1 := sub_congr h2 (equiv_refl one)
    have h21 : equiv (sub (ofInt 2) one) one := by
      unfold equiv sub add neg one ofInt; decide
    exact equiv_trans h1 h21
  have hle1 : le (sub one lam2) one := by
    have h1 := sub_le_sub_left_ct one zero lam2 h0
    have h10 : equiv (sub one zero) one := by
      unfold equiv sub add neg one zero ofInt; decide
    exact le_of_equiv_right h1 h10
  have hcmp : decLe (sub one lam2) (sub lamN one) = true :=
    (decLe_iff _ _).mpr (le_of_equiv_right hle1 (equiv_symm hsubN))
  unfold tauMax
  simp only [hcmp, ↓reduceIte]
  exact hsubN

/--
**Theorem (`FS5a` — Strict Spectral Gap Characterization):**
`tauMax λ_2 λ_n < 1 ↔ (0 < λ_2 ∧ λ_n < 2)`.
-/
theorem spectral_gap_strict_iff_tau_lt_one (lam2 lamN : RatQ) :
    lt (tauMax lam2 lamN) one ↔ lt zero lam2 ∧ lt lamN (ofInt 2) := by
  have h1 : lt (sub one lam2) one ↔ lt zero lam2 := by
    unfold lt sub add neg zero one ofInt
    dsimp only
    simp only [Nat.one_mul, Int.natCast_one, Int.mul_one, Int.zero_mul, Int.one_mul]
    constructor
    · intro h
      have hsub := Int.add_lt_add_left h (-(lam2.den : Int))
      rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add] at hsub
      have hneg := Int.add_lt_add_right hsub lam2.num
      rw [Int.add_left_neg, Int.zero_add] at hneg
      exact hneg
    · intro h
      have hsub := Int.add_lt_add_right h (-lam2.num)
      rw [Int.zero_add, Int.add_right_neg] at hsub
      have hadd := Int.add_lt_add_left hsub (lam2.den : Int)
      rw [Int.add_zero] at hadd
      exact hadd
  have h2 : lt (sub lamN one) one ↔ lt lamN (ofInt 2) := by
    unfold lt sub add neg one ofInt
    dsimp only
    simp only [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.one_mul, Int.neg_mul]
    have h2eq : (2 : Int) * (lamN.den : Int) = (lamN.den : Int) + (lamN.den : Int) := by
      have h : (2 : Int) = 1 + 1 := rfl
      rw [h, Int.add_mul, Int.one_mul]
    rw [h2eq]
    constructor
    · intro h
      have hadd := Int.add_lt_add_right h (lamN.den : Int)
      rw [Int.add_assoc, Int.add_left_neg, Int.add_zero] at hadd
      exact hadd
    · intro h
      have hsub := Int.add_lt_add_right h (-(lamN.den : Int))
      rw [Int.add_assoc, Int.add_right_neg, Int.add_zero] at hsub
      exact hsub
  unfold tauMax
  by_cases h : decLe (sub one lam2) (sub lamN one) = true
  · simp only [h, ↓reduceIte]
    have hle := (decLe_iff _ _).mp h
    constructor
    · intro hlt
      refine ⟨h1.mp ?_, h2.mp hlt⟩
      rw [lt_iff_not_le] at hlt ⊢
      intro hge
      exact hlt (le_trans hge hle)
    · intro ⟨_, hr⟩
      exact h2.mpr hr
  · have hf : decLe (sub one lam2) (sub lamN one) = false := by cases hdec : decLe (sub one lam2) (sub lamN one) <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hge : le (sub lamN one) (sub one lam2) := by
      rcases le_total_ct (sub one lam2) (sub lamN one) with hle | hge
      · exact absurd ((decLe_iff _ _).mpr hle) h
      · exact hge
    constructor
    · intro hlt
      refine ⟨h1.mp hlt, h2.mp ?_⟩
      rw [lt_iff_not_le] at hlt ⊢
      intro hge1
      exact hlt (le_trans hge1 hge)
    · intro ⟨hl, _⟩
      exact h1.mpr hl

/-! ## `FS5b`: Constructive Degree-Weighted Cut-Rayleigh Lower Bound (`arXiv:2606.08061` Thm. 1) -/

/-- Exact rational reciprocal `1 / k` for `0 < k`. -/
def invNat (k : Nat) (hk : 0 < k) : RatQ := ⟨1, k, hk⟩

/-- Exact rational quotient `a / b` for `0 < b`. -/
def divNat (a b : Nat) (hb : 0 < b) : RatQ := ⟨(a : Int), b, hb⟩

/-- Volume of cut `S`: `vol(S) = ∑_{u ∈ S} d_u`. -/
def cutVol (n : Nat) (deg : Fin n → Nat) (S : Fin n → Bool) : Nat :=
  sumNat n (fun u => if S u then deg u else 0)

/-- Volume of complement `S̄`: `vol(S̄) = ∑_{u ∉ S} d_u`. -/
def cutCompVol (n : Nat) (deg : Fin n → Nat) (S : Fin n → Bool) : Nat :=
  sumNat n (fun u => if S u then 0 else deg u)

/-- Total graph volume `vol(V) = ∑_u d_u`. -/
def totalVol (n : Nat) (deg : Fin n → Nat) : Nat :=
  sumNat n deg

/-- Number of edges from vertex `w` into cut `S`: `e(w, S)`. -/
def cutEdgeDeg (n : Nat) (adj : Fin n → Fin n → Bool) (S : Fin n → Bool) (w : Fin n) : Nat :=
  sumNat n (fun u => if adj w u && S u then 1 else 0)

/-- Number of edges from vertex `w` into `S̄`: `e(w, S̄)`. -/
def cutCompEdgeDeg (n : Nat) (adj : Fin n → Fin n → Bool) (S : Fin n → Bool) (w : Fin n) : Nat :=
  sumNat n (fun u => if adj w u && !(S u) then 1 else 0)

/-- Degree-orthogonal cut test vector `f_S(u) = vol(S̄)` (`u ∈ S`), `-vol(S)` (`u ∉ S`). -/
def cutTestVec (n : Nat) (deg : Fin n → Nat) (S : Fin n → Bool) (u : Fin n) : RatQ :=
  if S u then ofNat (cutCompVol n deg S) else neg (ofNat (cutVol n deg S))

/-- Degree-weighted squared norm `‖f‖_D^2 = ∑_u d_u · f(u)^2`. -/
def degNormSq (n : Nat) (deg : Fin n → Nat) (f : Fin n → RatQ) : RatQ :=
  sumFin n (fun u => mul (ofNat (deg u)) (mul (f u) (f u)))

/-- Random-walk operator `(P f)(w) = (1 / d_w) ∑_{u ~ w} f(u)`. -/
def walkOp (n : Nat) (adj : Fin n → Fin n → Bool) (deg : Fin n → Nat)
    (hdeg : ∀ w : Fin n, 0 < deg w) (f : Fin n → RatQ) (w : Fin n) : RatQ :=
  mul (invNat (deg w) (hdeg w)) (sumFin n (fun u => if adj w u then f u else zero))

/-- Cut quadratic sum `∑_w e(w, S)^2 / d_w`. -/
def cutQuadSum (n : Nat) (adj : Fin n → Fin n → Bool) (deg : Fin n → Nat)
    (hdeg : ∀ w : Fin n, 0 < deg w) (S : Fin n → Bool) : RatQ :=
  sumFin n (fun w =>
    mul (ofNat (cutEdgeDeg n adj S w * cutEdgeDeg n adj S w)) (invNat (deg w) (hdeg w)))

/-- Exact rational RHS of `arXiv:2606.08061` Theorem 1:
`(vol(V) / vol(S̄)) · ((1 / vol(S)) ∑_w e(w, S)^2 / d_w) - (vol(S) / vol(S̄))`. -/
def cheegerCutRhs (n : Nat) (adj : Fin n → Fin n → Bool) (deg : Fin n → Nat)
    (hdeg : ∀ w : Fin n, 0 < deg w) (S : Fin n → Bool)
    (hS : 0 < cutVol n deg S) (hSbar : 0 < cutCompVol n deg S) : RatQ :=
  sub (mul (divNat (totalVol n deg) (cutCompVol n deg S) hSbar)
           (mul (invNat (cutVol n deg S) hS) (cutQuadSum n adj deg hdeg S)))
      (divNat (cutVol n deg S) (cutCompVol n deg S) hSbar)

private theorem sumNat_congr_ct (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i = g i) :
    sumNat n f = sumNat n g := by
  rw [funext h]

private theorem sumNat_zero_ct : ∀ m : Nat, sumNat m (fun _ => 0) = 0
  | 0 => rfl
  | m + 1 => by simp only [sumNat]; exact sumNat_zero_ct m

private theorem sumFin_ofNat_eq : ∀ (n : Nat) (f : Fin n → Nat),
    equiv (sumFin n (fun i => ofNat (f i))) (ofNat (sumNat n f))
  | 0, _ => equiv_refl zero
  | n + 1, f => by
    simp only [sumFin, sumNat]
    have hih := sumFin_ofNat_eq n (fun i => f i.castSucc)
    have h1 := add_congr hih (equiv_refl (ofNat (f (Fin.last n))))
    have h2 : equiv (add (ofNat (sumNat n (fun i => f i.castSucc))) (ofNat (f (Fin.last n))))
                    (ofNat (sumNat n (fun i => f i.castSucc) + f (Fin.last n))) := by
      unfold equiv add ofNat; dsimp only
      simp only [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.natCast_add]
    exact equiv_trans h1 h2

private theorem cutVol_add_compVol (n : Nat) (deg : Fin n → Nat) (S : Fin n → Bool) :
    cutVol n deg S + cutCompVol n deg S = totalVol n deg := by
  unfold cutVol cutCompVol totalVol
  rw [← sumNat_add]
  refine sumNat_congr_ct n _ _ fun u => ?_
  cases S u <;> simp

private theorem cutEdgeDeg_add_comp (n : Nat) (adj : Fin n → Fin n → Bool) (S : Fin n → Bool) (w : Fin n) :
    cutEdgeDeg n adj S w + cutCompEdgeDeg n adj S w = graphDeg n adj w := by
  unfold cutEdgeDeg cutCompEdgeDeg graphDeg
  rw [← sumNat_add]
  refine sumNat_congr_ct n _ _ fun u => ?_
  cases adj w u <;> cases S u <;> simp

private theorem sumNat_comm_ct : ∀ (n m : Nat) (f : Fin n → Fin m → Nat),
    sumNat n (fun i => sumNat m (fun j => f i j)) = sumNat m (fun j => sumNat n (fun i => f i j))
  | 0, m, _ => by
    simp only [sumNat]
    exact (sumNat_zero_ct m).symm
  | n + 1, m, f => by
    simp only [sumNat]
    rw [sumNat_comm_ct n m (fun i j => f i.castSucc j)]
    rw [← sumNat_add]

private theorem sumNat_cutEdgeDeg_eq_cutVol (n : Nat) (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v : Fin n, adj u v = adj v u) (S : Fin n → Bool) :
    sumNat n (fun w => cutEdgeDeg n adj S w) = cutVol n (graphDeg n adj) S := by
  unfold cutEdgeDeg cutVol graphDeg
  rw [sumNat_comm_ct]
  refine sumNat_congr_ct n _ _ fun u => ?_
  cases hSu : S u
  · simp only [Bool.and_false]
    exact sumNat_zero_ct n
  · simp only [Bool.and_true, ↓reduceIte]
    refine sumNat_congr_ct n _ _ fun w => ?_
    rw [hsym w u]

/--
**Theorem (`FS5b` — Degree-Orthogonality of Cut Test Vector `f_S ⊥_D 1`):**
`∑_u d_u · f_S(u) = 0`.
-/
theorem cut_test_vec_orthogonal (n : Nat) (deg : Fin n → Nat) (S : Fin n → Bool) :
    equiv (sumFin n (fun u => mul (ofNat (deg u)) (cutTestVec n deg S u))) zero := by
  let vS := cutVol n deg S
  let vSb := cutCompVol n deg S
  have hpt : ∀ u : Fin n,
      equiv (mul (ofNat (deg u)) (cutTestVec n deg S u))
            (sub (mul (ofNat (if S u then deg u else 0)) (ofNat vSb))
                 (mul (ofNat (if S u then 0 else deg u)) (ofNat vS))) := fun u => by
    unfold cutTestVec
    cases hSu : S u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [vS]
      unfold sub; unfold equiv add neg mul ofNat; dsimp only
      simp only [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.natCast_zero, Int.zero_mul, Int.mul_neg, Int.zero_add]
    · simp only [↓reduceIte]
      dsimp only [vSb]
      unfold sub; unfold equiv add neg mul ofNat; dsimp only
      simp only [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.natCast_zero, Int.zero_mul, Int.neg_zero, Int.add_zero]
  have h1 := sumFin_equiv n _ _ hpt
  have h2 := sumFin_sub n
    (fun u => mul (ofNat (if S u then deg u else 0)) (ofNat vSb))
    (fun u => mul (ofNat (if S u then 0 else deg u)) (ofNat vS))
  have h3 := sub_congr
    (equiv_trans (sumFin_mul_right n (fun u => ofNat (if S u then deg u else 0)) (ofNat vSb))
      (mul_congr (sumFin_ofNat_eq n (fun u => if S u then deg u else 0)) (equiv_refl (ofNat vSb))))
    (equiv_trans (sumFin_mul_right n (fun u => ofNat (if S u then 0 else deg u)) (ofNat vS))
      (mul_congr (sumFin_ofNat_eq n (fun u => if S u then 0 else deg u)) (equiv_refl (ofNat vS))))
  have h4 : equiv (sub (mul (ofNat vS) (ofNat vSb)) (mul (ofNat vSb) (ofNat vS))) zero := by
    unfold equiv sub add neg mul ofNat zero ofInt; dsimp only
    simp only [Nat.mul_one, Int.natCast_one, Int.mul_one]
    rw [Int.mul_comm (vSb : Int) (vS : Int), Int.add_right_neg]
  exact equiv_trans h1 (equiv_trans h2 (equiv_trans h3 h4))

/--
**Theorem (`FS5b` — Degree-Weighted Squared Norm of `f_S`):**
`‖f_S‖_D^2 = vol(S) · vol(S̄) · vol(V)`.
-/
theorem cut_test_vec_norm_sq (n : Nat) (deg : Fin n → Nat) (S : Fin n → Bool) :
    equiv (degNormSq n deg (cutTestVec n deg S))
          (ofNat (cutVol n deg S * cutCompVol n deg S * totalVol n deg)) := by
  let vS := cutVol n deg S
  let vSb := cutCompVol n deg S
  unfold degNormSq
  have hpt : ∀ u : Fin n,
      equiv (mul (ofNat (deg u)) (mul (cutTestVec n deg S u) (cutTestVec n deg S u)))
            (add (mul (ofNat (if S u then deg u else 0)) (ofNat (vSb * vSb)))
                 (mul (ofNat (if S u then 0 else deg u)) (ofNat (vS * vS)))) := fun u => by
    unfold cutTestVec
    cases hSu : S u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [vS]
      unfold equiv add neg mul ofNat; dsimp only
      simp only [Int.natCast_one, Int.mul_one, Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg,
                 Int.natCast_zero, Int.zero_mul, Int.zero_add]
    · simp only [↓reduceIte]
      dsimp only [vSb]
      unfold equiv add mul ofNat; dsimp only
      simp only [Int.natCast_one, Int.mul_one, Int.natCast_mul, Int.natCast_zero, Int.zero_mul, Int.add_zero]
  have h1 := sumFin_equiv n _ _ hpt
  have h2 := sumFin_add n
    (fun u => mul (ofNat (if S u then deg u else 0)) (ofNat (vSb * vSb)))
    (fun u => mul (ofNat (if S u then 0 else deg u)) (ofNat (vS * vS)))
  have h3 := add_congr
    (equiv_trans (sumFin_mul_right n (fun u => ofNat (if S u then deg u else 0)) (ofNat (vSb * vSb)))
      (mul_congr (sumFin_ofNat_eq n (fun u => if S u then deg u else 0)) (equiv_refl (ofNat (vSb * vSb)))))
    (equiv_trans (sumFin_mul_right n (fun u => ofNat (if S u then 0 else deg u)) (ofNat (vS * vS)))
      (mul_congr (sumFin_ofNat_eq n (fun u => if S u then 0 else deg u)) (equiv_refl (ofNat (vS * vS)))))
  have h4 : equiv (add (mul (ofNat vS) (ofNat (vSb * vSb))) (mul (ofNat vSb) (ofNat (vS * vS))))
                  (ofNat (vS * vSb * totalVol n deg)) := by
    rw [← cutVol_add_compVol n deg S]
    dsimp only [vS, vSb]
    unfold equiv add mul ofNat; dsimp only
    simp only [Int.natCast_one, Int.mul_one, Int.natCast_mul, Int.natCast_add, Int.mul_add]
    have a1 : (cutVol n deg S : Int) * ((cutCompVol n deg S : Int) * (cutCompVol n deg S : Int)) =
        (cutVol n deg S : Int) * (cutCompVol n deg S : Int) * (cutCompVol n deg S : Int) :=
      (Int.mul_assoc _ _ _).symm
    have a2 : (cutCompVol n deg S : Int) * ((cutVol n deg S : Int) * (cutVol n deg S : Int)) =
        (cutVol n deg S : Int) * (cutCompVol n deg S : Int) * (cutVol n deg S : Int) := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    rw [a1, a2, Int.add_comm]
  exact equiv_trans h1 (equiv_trans h2 (equiv_trans h3 h4))

/-- Pointwise walk-operator identity `(P f_S)(w) = (e(w,S) vol(V) - d_w vol(S)) / d_w`. -/
private theorem walkOp_cutTestVec_entry (n : Nat) (adj : Fin n → Fin n → Bool)
    (hdeg : ∀ w : Fin n, 0 < graphDeg n adj w) (S : Fin n → Bool) (w : Fin n) :
    equiv (sumFin n (fun u => if adj w u then cutTestVec n (graphDeg n adj) S u else zero))
          (sub (ofNat (cutEdgeDeg n adj S w * totalVol n (graphDeg n adj)))
               (ofNat (graphDeg n adj w * cutVol n (graphDeg n adj) S))) := by
  let deg := graphDeg n adj
  let vS := cutVol n deg S
  let vSb := cutCompVol n deg S
  have hpt : ∀ u : Fin n,
      equiv (if adj w u then cutTestVec n deg S u else zero)
            (sub (mul (ofNat (if adj w u && S u then 1 else 0)) (ofNat vSb))
                 (mul (ofNat (if adj w u && !(S u) then 1 else 0)) (ofNat vS))) := fun u => by
    unfold cutTestVec
    cases hA : adj w u <;> cases hSu : S u
    · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]
      unfold equiv sub add neg mul ofNat zero ofInt; dsimp only
      simp only [Int.natCast_zero, Int.zero_mul, Int.neg_zero, Int.add_zero]
    · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]
      unfold equiv sub add neg mul ofNat zero ofInt; dsimp only
      simp only [Int.natCast_zero, Int.zero_mul, Int.neg_zero, Int.add_zero]
    · simp only [Bool.true_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      dsimp only [vS]
      unfold equiv sub add neg mul ofNat; dsimp only
      simp only [Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_zero, Int.zero_mul, Int.zero_add]
    · simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      dsimp only [vSb]
      unfold equiv sub add neg mul ofNat; dsimp only
      simp only [Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_zero, Int.zero_mul, Int.neg_zero, Int.add_zero]
  have h1 := sumFin_equiv n _ _ hpt
  have h2 := sumFin_sub n
    (fun u => mul (ofNat (if adj w u && S u then 1 else 0)) (ofNat vSb))
    (fun u => mul (ofNat (if adj w u && !(S u) then 1 else 0)) (ofNat vS))
  have h3 := sub_congr
    (equiv_trans (sumFin_mul_right n (fun u => ofNat (if adj w u && S u then 1 else 0)) (ofNat vSb))
      (mul_congr (sumFin_ofNat_eq n (fun u => if adj w u && S u then 1 else 0)) (equiv_refl (ofNat vSb))))
    (equiv_trans (sumFin_mul_right n (fun u => ofNat (if adj w u && !(S u) then 1 else 0)) (ofNat vS))
      (mul_congr (sumFin_ofNat_eq n (fun u => if adj w u && !(S u) then 1 else 0)) (equiv_refl (ofNat vS))))
  have h4 : equiv (sub (mul (ofNat (cutEdgeDeg n adj S w)) (ofNat vSb))
                       (mul (ofNat (cutCompEdgeDeg n adj S w)) (ofNat vS)))
                  (sub (ofNat (cutEdgeDeg n adj S w * totalVol n deg))
                       (ofNat (deg w * vS))) := by
    have hvol := cutVol_add_compVol n deg S
    have hdw := cutEdgeDeg_add_comp n adj S w
    have _ := hdeg w
    unfold equiv sub add neg mul ofNat; dsimp only
    dsimp only [deg, vS, vSb] at hvol ⊢
    simp only [Nat.mul_one, Int.natCast_one, Int.mul_one]
    rw [← hvol, ← hdw]
    simp only [Int.natCast_mul, Int.natCast_add, Int.mul_add, Int.add_mul, Int.neg_add]
    have hrearr : (cutEdgeDeg n adj S w : Int) * (cutVol n deg S : Int) +
        (cutEdgeDeg n adj S w : Int) * (cutCompVol n deg S : Int) +
        (-((cutEdgeDeg n adj S w : Int) * (cutVol n deg S : Int)) +
         -((cutCompEdgeDeg n adj S w : Int) * (cutVol n deg S : Int))) =
        ((cutEdgeDeg n adj S w : Int) * (cutVol n deg S : Int) +
         -((cutEdgeDeg n adj S w : Int) * (cutVol n deg S : Int))) +
        ((cutEdgeDeg n adj S w : Int) * (cutCompVol n deg S : Int) +
         -((cutCompEdgeDeg n adj S w : Int) * (cutVol n deg S : Int))) := by
      simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]
    dsimp only [deg] at hrearr
    rw [hrearr, Int.add_right_neg, Int.zero_add]
  exact equiv_trans h1 (equiv_trans h2 (equiv_trans h3 h4))

/--
**Theorem (`FS5b` — Exact Walk-Norm Identity):**
For any symmetric graph with positive degrees `d_w > 0` and any cut `S`,
`‖P f_S‖_D^2 = vol(V)^2 · (∑_w e(w,S)^2 / d_w) - vol(V) · vol(S)^2`.
-/
theorem cut_walk_norm_sq_identity (n : Nat) (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v : Fin n, adj u v = adj v u)
    (hdeg : ∀ w : Fin n, 0 < graphDeg n adj w) (S : Fin n → Bool) :
    equiv (degNormSq n (graphDeg n adj) (walkOp n adj (graphDeg n adj) hdeg (cutTestVec n (graphDeg n adj) S)))
          (sub (mul (ofNat (totalVol n (graphDeg n adj) * totalVol n (graphDeg n adj)))
                    (cutQuadSum n adj (graphDeg n adj) hdeg S))
               (ofNat (totalVol n (graphDeg n adj) * cutVol n (graphDeg n adj) S * cutVol n (graphDeg n adj) S))) := by
  let deg := graphDeg n adj
  let vS := cutVol n deg S
  let vV := totalVol n deg
  unfold degNormSq walkOp cutQuadSum
  have hpt : ∀ w : Fin n,
      equiv (mul (ofNat (deg w))
              (mul (mul (invNat (deg w) (hdeg w)) (sumFin n (fun u => if adj w u then cutTestVec n deg S u else zero)))
                   (mul (invNat (deg w) (hdeg w)) (sumFin n (fun u => if adj w u then cutTestVec n deg S u else zero)))))
            (add (mul (ofNat (vV * vV))
                      (mul (ofNat (cutEdgeDeg n adj S w * cutEdgeDeg n adj S w)) (invNat (deg w) (hdeg w))))
                 (sub (mul (ofNat (deg w)) (ofNat (vS * vS)))
                      (mul (ofNat (cutEdgeDeg n adj S w)) (ofNat (2 * vV * vS))))) := fun w => by
    have hrow := walkOp_cutTestVec_entry n adj hdeg S w
    have hsq := mul_congr (equiv_refl (ofNat (deg w)))
      (mul_congr (mul_congr (equiv_refl (invNat (deg w) (hdeg w))) hrow)
                 (mul_congr (equiv_refl (invNat (deg w) (hdeg w))) hrow))
    have halg : equiv
        (mul (ofNat (deg w))
          (mul (mul (invNat (deg w) (hdeg w)) (sub (ofNat (cutEdgeDeg n adj S w * vV)) (ofNat (deg w * vS))))
               (mul (invNat (deg w) (hdeg w)) (sub (ofNat (cutEdgeDeg n adj S w * vV)) (ofNat (deg w * vS))))))
        (add (mul (ofNat (vV * vV))
                  (mul (ofNat (cutEdgeDeg n adj S w * cutEdgeDeg n adj S w)) (invNat (deg w) (hdeg w))))
             (sub (mul (ofNat (deg w)) (ofNat (vS * vS)))
                  (mul (ofNat (cutEdgeDeg n adj S w)) (ofNat (2 * vV * vS))))) := by
      unfold sub
      unfold equiv add neg mul invNat ofNat; dsimp only
      simp only [Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_mul,
                 Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
      have h2nat : ((2 : Nat) : Int) = 2 := rfl
      rw [h2nat]
      let d : Int := deg w
      let e : Int := cutEdgeDeg n adj S w
      let V : Int := vV
      let s : Int := vS
      have t1 : d * (e * V * (e * V)) * d = e * e * V * V * d * d := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have t2 : d * (e * V * (d * s)) * d = e * V * s * d * d * d := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have t3 : d * (d * s * (e * V)) * d = e * V * s * d * d * d := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have t4 : d * (d * s * (d * s)) * d = s * s * d * d * d * d := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have r1 : V * V * (e * e) * (d * d) = e * e * V * V * d * d := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have r2 : d * (s * s) * d * (d * d) = s * s * d * d * d * d := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have r3 : e * (2 * V * s) * d * (d * d) = 2 * (e * V * s * d * d * d) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      dsimp only [d, e, V, s] at t1 t2 t3 t4 r1 r2 r3
      rw [t1, t2, t3, t4, r1, r2, r3]
      have hsqdiff : ∀ A B C : Int, A + -B + (-B + C) = A + (C + -(2 * B)) := fun A B C => by
        have h2 : -(2 * B) = -B + -B := by
          have h : (2 : Int) = 1 + 1 := rfl
          rw [h, Int.add_mul, Int.one_mul, Int.neg_add]
        rw [h2]
        simp only [Int.add_left_comm, Int.add_comm]
      exact hsqdiff _ _ _
    exact equiv_trans hsq halg
  have h1 := sumFin_equiv n _ _ hpt
  have h2 := sumFin_add n
    (fun w => mul (ofNat (vV * vV))
      (mul (ofNat (cutEdgeDeg n adj S w * cutEdgeDeg n adj S w)) (invNat (deg w) (hdeg w))))
    (fun w => sub (mul (ofNat (deg w)) (ofNat (vS * vS)))
      (mul (ofNat (cutEdgeDeg n adj S w)) (ofNat (2 * vV * vS))))
  have hleft := sumFin_mul_left n (ofNat (vV * vV))
    (fun w => mul (ofNat (cutEdgeDeg n adj S w * cutEdgeDeg n adj S w)) (invNat (deg w) (hdeg w)))
  have hright_split := sumFin_sub n
    (fun w => mul (ofNat (deg w)) (ofNat (vS * vS)))
    (fun w => mul (ofNat (cutEdgeDeg n adj S w)) (ofNat (2 * vV * vS)))
  have hright1 := equiv_trans (sumFin_mul_right n (fun w => ofNat (deg w)) (ofNat (vS * vS)))
    (mul_congr (sumFin_ofNat_eq n deg) (equiv_refl (ofNat (vS * vS))))
  have hright2 := equiv_trans (sumFin_mul_right n (fun w => ofNat (cutEdgeDeg n adj S w)) (ofNat (2 * vV * vS)))
    (mul_congr (equiv_trans (sumFin_ofNat_eq n (fun w => cutEdgeDeg n adj S w))
      (by rw [sumNat_cutEdgeDeg_eq_cutVol n adj hsym S]; exact equiv_refl _))
      (equiv_refl (ofNat (2 * vV * vS))))
  have hright_collapse : equiv (sub (mul (ofNat vV) (ofNat (vS * vS)))
                                    (mul (ofNat vS) (ofNat (2 * vV * vS))))
                               (neg (ofNat (vV * vS * vS))) := by
    unfold equiv sub add neg mul ofNat; dsimp only
    simp only [Int.natCast_one, Int.mul_one, Int.natCast_mul]
    have h2nat : ((2 : Nat) : Int) = 2 := rfl
    rw [h2nat]
    have a1 : (vV : Int) * ((vS : Int) * (vS : Int)) = (vV : Int) * (vS : Int) * (vS : Int) :=
      (Int.mul_assoc _ _ _).symm
    have a2 : (vS : Int) * (2 * (vV : Int) * (vS : Int)) = 2 * ((vV : Int) * (vS : Int) * (vS : Int)) := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    rw [a1, a2]
    have h2m : ∀ z : Int, -(2 * z) = -z + -z := fun z => by
      have h : (2 : Int) = 1 + 1 := rfl
      rw [h, Int.add_mul, Int.one_mul, Int.neg_add]
    rw [h2m, ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
  have hright := equiv_trans hright_split (equiv_trans (sub_congr hright1 hright2) hright_collapse)
  exact equiv_trans h1 (equiv_trans h2 (add_congr hleft hright))

/--
**Theorem (`FS5b` — `arXiv:2606.08061` Theorem 1: Sharp Cut-Rayleigh Lower Bound):**
For any symmetric graph with positive degrees `d_w > 0`, nontrivial cut `S` (`vol(S) > 0`,
`vol(S̄) > 0`), and spectral gap parameter `τ` obeying the orthogonal contraction
`‖P f_S‖_D^2 ≤ τ^2 ‖f_S‖_D^2`, BOTH the cleared-denominator inequality AND the exact rational
Theorem 1 inequality hold:
1. `vol(V) · (∑_w e(w,S)^2 / d_w) - vol(S)^2 ≤ τ^2 · vol(S) · vol(S̄)`
2. `(vol(V)/vol(S̄)) ((1/vol(S)) ∑_w e(w,S)^2 / d_w) - vol(S)/vol(S̄) ≤ τ^2`.
-/
theorem cut_rayleigh_lower_bound (n : Nat) (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v : Fin n, adj u v = adj v u)
    (hdeg : ∀ w : Fin n, 0 < graphDeg n adj w) (S : Fin n → Bool)
    (hS : 0 < cutVol n (graphDeg n adj) S)
    (hSbar : 0 < cutCompVol n (graphDeg n adj) S)
    (tau : RatQ)
    (hspec : le (degNormSq n (graphDeg n adj)
                  (walkOp n adj (graphDeg n adj) hdeg (cutTestVec n (graphDeg n adj) S)))
                (mul (mul tau tau) (degNormSq n (graphDeg n adj) (cutTestVec n (graphDeg n adj) S)))) :
    le (sub (mul (ofNat (totalVol n (graphDeg n adj))) (cutQuadSum n adj (graphDeg n adj) hdeg S))
            (ofNat (cutVol n (graphDeg n adj) S * cutVol n (graphDeg n adj) S)))
       (mul (mul tau tau) (ofNat (cutVol n (graphDeg n adj) S * cutCompVol n (graphDeg n adj) S))) ∧
    le (cheegerCutRhs n adj (graphDeg n adj) hdeg S hS hSbar) (mul tau tau) := by
  let deg := graphDeg n adj
  let vS := cutVol n deg S
  let vSb := cutCompVol n deg S
  let vV := totalVol n deg
  let Q := cutQuadSum n adj deg hdeg S
  have hV_pos : 0 < vV := by
    dsimp only [vV, deg]
    rw [← cutVol_add_compVol n (graphDeg n adj) S]
    exact Nat.add_pos_left hS _
  have hlhs_eq := cut_walk_norm_sq_identity n adj hsym hdeg S
  have hrhs_eq := mul_congr (equiv_refl (mul tau tau)) (cut_test_vec_norm_sq n deg S)
  have hraw : le (sub (mul (ofNat (vV * vV)) Q) (ofNat (vV * vS * vS)))
                 (mul (mul tau tau) (ofNat (vS * vSb * vV))) :=
    le_of_equiv_left (equiv_symm hlhs_eq) (le_of_equiv_right hspec hrhs_eq)
  -- Clear strictly positive vV from hraw to obtain Part 1
  have hpart1 : le (sub (mul (ofNat vV) Q) (ofNat (vS * vS)))
                   (mul (mul tau tau) (ofNat (vS * vSb))) := by
    unfold le sub add neg mul ofNat at hraw ⊢
    dsimp only at hraw ⊢
    simp only [Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_mul] at hraw ⊢
    have hV_int : (0 : Int) < (vV : Int) := Int.natCast_pos.mpr hV_pos
    have hl : ((vV : Int) * Q.num + -((vS : Int) * (vS : Int)) * (Q.den : Int)) * ((tau.den : Int) * (tau.den : Int)) * (vV : Int) =
        ((vV : Int) * (vV : Int) * Q.num + -((vV : Int) * (vS : Int) * (vS : Int)) * (Q.den : Int)) * ((tau.den : Int) * (tau.den : Int)) := by
      simp only [Int.add_mul, Int.neg_mul]
      have a1 : (vV : Int) * Q.num * ((tau.den : Int) * (tau.den : Int)) * (vV : Int) =
          (vV : Int) * (vV : Int) * Q.num * ((tau.den : Int) * (tau.den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have a2 : (vS : Int) * (vS : Int) * (Q.den : Int) * ((tau.den : Int) * (tau.den : Int)) * (vV : Int) =
          (vV : Int) * (vS : Int) * (vS : Int) * (Q.den : Int) * ((tau.den : Int) * (tau.den : Int)) := by
        simp only [Int.mul_assoc, Int.mul_comm]
      rw [a1, a2]
    have hr : tau.num * tau.num * ((vS : Int) * (vSb : Int)) * (Q.den : Int) * (vV : Int) =
        tau.num * tau.num * ((vS : Int) * (vSb : Int) * (vV : Int)) * (Q.den : Int) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hmul : ((vV : Int) * Q.num + -((vS : Int) * (vS : Int)) * (Q.den : Int)) * ((tau.den : Int) * (tau.den : Int)) * (vV : Int) ≤
        tau.num * tau.num * ((vS : Int) * (vSb : Int)) * (Q.den : Int) * (vV : Int) := by
      rw [hl, hr]; exact hraw
    exact Int.le_of_mul_le_mul_right hmul hV_int
  refine ⟨hpart1, ?_⟩
  -- Part 2 follows directly from Part 1 by clearing positive denominators vS, vSb
  unfold le sub add neg mul ofNat at hpart1
  unfold cheegerCutRhs le sub add neg mul divNat invNat
  dsimp only at hpart1 ⊢
  simp only [Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_mul] at hpart1 ⊢
  have hSb_pos : (0 : Int) < (vSb : Int) := Int.natCast_pos.mpr hSbar
  have hscaled := Int.mul_le_mul_of_nonneg_right hpart1 (Int.le_of_lt hSb_pos)
  have hl2 : ((vV : Int) * Q.num * (vSb : Int) + -(vS : Int) * ((vSb : Int) * ((vS : Int) * (Q.den : Int)))) *
      ((tau.den : Int) * (tau.den : Int)) =
      ((vV : Int) * Q.num + -((vS : Int) * (vS : Int)) * (Q.den : Int)) * ((tau.den : Int) * (tau.den : Int)) * (vSb : Int) := by
    simp only [Int.add_mul, Int.neg_mul]
    have a1 : (vV : Int) * Q.num * (vSb : Int) * ((tau.den : Int) * (tau.den : Int)) =
        (vV : Int) * Q.num * ((tau.den : Int) * (tau.den : Int)) * (vSb : Int) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have a2 : (vS : Int) * ((vSb : Int) * ((vS : Int) * (Q.den : Int))) * ((tau.den : Int) * (tau.den : Int)) =
        (vS : Int) * (vS : Int) * (Q.den : Int) * ((tau.den : Int) * (tau.den : Int)) * (vSb : Int) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [a1, a2]
  have hr2 : tau.num * tau.num * ((vSb : Int) * ((vS : Int) * (Q.den : Int)) * (vSb : Int)) =
      tau.num * tau.num * ((vS : Int) * (vSb : Int)) * (Q.den : Int) * (vSb : Int) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  dsimp only [vV, vS, vSb, Q, deg] at hl2 hr2 hscaled
  rw [hl2, hr2]
  exact hscaled

/-! ## Concrete `C4` Sharpness Witness (`FS5b`: Exact Equality `= 1`) -/

/-- 4-cycle `C4` adjacency on `Fin 4`. -/
def c4Adj (u v : Fin 4) : Bool :=
  (u.val + 1) % 4 == v.val || (v.val + 1) % 4 == u.val

/-- Independent bipartition cut `S = {0, 2}` on `C4`. -/
def c4Cut (u : Fin 4) : Bool := u.val == 0 || u.val == 2

theorem c4_deg_pos (w : Fin 4) : 0 < graphDeg 4 c4Adj w := by
  revert w; decide

theorem c4_cutVol_pos : 0 < cutVol 4 (graphDeg 4 c4Adj) c4Cut := by decide

theorem c4_cutCompVol_pos : 0 < cutCompVol 4 (graphDeg 4 c4Adj) c4Cut := by decide

/--
**Theorem (`FS5b` — `C4` Cut-Rayleigh Exact Sharpness `= 1`):**
On `C4` with bipartition cut `S = {0, 2}` (`vol(S) = 4`, `vol(S̄) = 4`, `vol(V) = 8`),
the Theorem 1 cut-Rayleigh RHS equals `1 = τ(C4)^2` identically.
-/
theorem c4_cut_rayleigh_sharp :
    cutVol 4 (graphDeg 4 c4Adj) c4Cut = 4 ∧
    cutCompVol 4 (graphDeg 4 c4Adj) c4Cut = 4 ∧
    equiv (cheegerCutRhs 4 c4Adj (graphDeg 4 c4Adj) c4_deg_pos c4Cut c4_cutVol_pos c4_cutCompVol_pos) one := by
  refine ⟨rfl, rfl, ?_⟩
  unfold cheegerCutRhs cutQuadSum cutEdgeDeg totalVol cutVol cutCompVol graphDeg c4Adj c4Cut
  unfold sumFin sumNat equiv sub add neg mul divNat invNat one ofNat ofInt
  decide

/-! ## Executable `FS5` Checker & Compositional 5-Pillar Pipeline Gate -/

/-- Executable fail-closed `FS5` cut-Rayleigh verifier (rejects empty/full cuts, zero degrees,
and any `τ` violating `cheegerCutRhs ≤ τ^2`). -/
def verifyCheegerCutBound (n : Nat) (adj : Fin n → Fin n → Bool) (S : Fin n → Bool)
    (tau : RatQ) : Bool :=
  let deg := graphDeg n adj
  let vS := cutVol n deg S
  let vSb := cutCompVol n deg S
  if hdeg : ∀ w : Fin n, 0 < deg w then
    if hS : 0 < vS then
      if hSb : 0 < vSb then
        verifyAllFin n (fun u => verifyAllFin n (fun v => adj u v == adj v u)) &&
        decLe zero tau &&
        decLe (cheegerCutRhs n adj deg hdeg S hS hSb) (mul tau tau)
      else false
    else false
  else false

/-- `verifyCheegerCutBound` is sound: passing certifies nontrivial cut volumes and `cheegerCutRhs ≤ τ^2`. -/
theorem verifyCheegerCutBound_sound (n : Nat) (adj : Fin n → Fin n → Bool) (S : Fin n → Bool)
    (tau : RatQ) (h : verifyCheegerCutBound n adj S tau = true) :
    ∃ (hdeg : ∀ w : Fin n, 0 < graphDeg n adj w)
      (hS : 0 < cutVol n (graphDeg n adj) S)
      (hSb : 0 < cutCompVol n (graphDeg n adj) S),
      le zero tau ∧ le (cheegerCutRhs n adj (graphDeg n adj) hdeg S hS hSb) (mul tau tau) := by
  unfold verifyCheegerCutBound at h
  dsimp only at h
  split at h
  · rename_i hdeg
    split at h
    · rename_i hS
      split at h
      · rename_i hSb
        rw [Bool.and_eq_true, Bool.and_eq_true] at h
        exact ⟨hdeg, hS, hSb, (decLe_iff zero tau).mp h.1.2, (decLe_iff _ _).mp h.2⟩
      · exact absurd h (by decide)
    · exact absurd h (by decide)
  · exact absurd h (by decide)

/--
**Compositional End-to-End 5-Pillar Pipeline Gate (`verifyFlagSpecPipeline`):**
Combines all 5 `FlagSpecCert` pillars into a single executable fail-closed gate:
1. Pillar 1 (`FS1`): Erdős pentagon `24/625` 3-block rational `LDL^T` flag certificate.
2. Pillar 2 (`FS2`): Clebsch `Fin 16` triangle-free `5`-regular graph (`P = 192`, `12/625 ≤ 1/40`).
3. Pillar 3 (`FS3`): Rational Lovász-Theta dual SDP certificate `(lamTheta, M, L_theta, D_theta)`.
4. Pillar 4 (`FS4`): Ramanujan 2-lift certificate `(L_ram, D_ram)` + Garland link threshold `γ < 1/2`.
5. Pillar 5 (`FS5`): `τ`-Cheeger cut-Rayleigh certificate `(S_cut, tau)`.
-/
def verifyFlagSpecPipeline
    (nTheta : Nat) (adjTheta : Fin nTheta → Fin nTheta → Bool)
    (lamTheta : RatQ) (M LTheta : Fin nTheta → Fin nTheta → RatQ) (DTheta : Fin nTheta → RatQ)
    (nRam dRam : Nat) (adjRam signRam : Fin nRam → Fin nRam → Bool)
    (LRam : Fin nRam → Fin nRam → RatQ) (DRam : Fin nRam → RatQ)
    (gammaGarland : RatQ)
    (nCh : Nat) (adjCh : Fin nCh → Fin nCh → Bool) (SCut : Fin nCh → Bool) (tauCh : RatQ) : Bool :=
  verifyThreeBlockCert 14 4 5 3 (mkQ 24 625) c5Obj c5Block0 c5Block1 c5Block2 &&
  (isTriangleFreeBool 16 clebschAdj && decLe (mkQ 12 625) (mkQ 1 40)) &&
  verifyLovaszDual nTheta adjTheta lamTheta M LTheta DTheta &&
  (verifyRamanujanLift nRam dRam adjRam signRam LRam DRam && verifyGarlandThreshold gammaGarland) &&
  verifyCheegerCutBound nCh adjCh SCut tauCh

/--
**Theorem (Compositional End-to-End Pipeline Soundness):**
If `verifyFlagSpecPipeline` returns `true`, then ALL FIVE pillars hold simultaneously:
1. Erdős pentagon `24/625` flag certificate is valid.
2. Clebsch local flag bound `12/625 ≤ 1/40` and triangle-free condition hold.
3. Every independent set `S` of `adjTheta` obeys `|S| ≤ lamTheta`.
4. Every vector `x ∈ ℚ^{nRam}` obeys `‖A_s x‖_2^2 ≤ 4(dRam - 1) ‖x‖_2^2` and `0 ≤ γ < 1/2`.
5. `verifyCheegerCutBound` holds (nontrivial cut and `cheegerCutRhs ≤ tauCh^2`).
-/
theorem verifyFlagSpecPipeline_sound
    (nTheta : Nat) (adjTheta : Fin nTheta → Fin nTheta → Bool)
    (lamTheta : RatQ) (M LTheta : Fin nTheta → Fin nTheta → RatQ) (DTheta : Fin nTheta → RatQ)
    (nRam dRam : Nat) (adjRam signRam : Fin nRam → Fin nRam → Bool)
    (LRam : Fin nRam → Fin nRam → RatQ) (DRam : Fin nRam → RatQ)
    (gammaGarland : RatQ)
    (nCh : Nat) (adjCh : Fin nCh → Fin nCh → Bool) (SCut : Fin nCh → Bool) (tauCh : RatQ)
    (h : verifyFlagSpecPipeline nTheta adjTheta lamTheta M LTheta DTheta
           nRam dRam adjRam signRam LRam DRam gammaGarland nCh adjCh SCut tauCh = true) :
    verifyThreeBlockCert 14 4 5 3 (mkQ 24 625) c5Obj c5Block0 c5Block1 c5Block2 = true ∧
    (isTriangleFreeBool 16 clebschAdj = true ∧ le (mkQ 12 625) (mkQ 1 40)) ∧
    (∀ S : Fin nTheta → Bool, IsIndepSet nTheta adjTheta S → le (ofNat (indepCard nTheta S)) lamTheta) ∧
    ((∀ x : Fin nRam → RatQ,
        le (normSq nRam (matVec nRam (signedAdjMat nRam adjRam signRam) x))
           (mul (ofNat (4 * (dRam - 1))) (normSq nRam x))) ∧
     verifyGarlandThreshold gammaGarland = true) ∧
    verifyCheegerCutBound nCh adjCh SCut tauCh = true := by
  unfold verifyFlagSpecPipeline at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true] at h
  refine ⟨h.1.1.1.1,
    ⟨h.1.1.1.2.1, (decLe_iff (mkQ 12 625) (mkQ 1 40)).mp h.1.1.1.2.2⟩,
    fun S hS => dual_lovasz_certifies_indep_set nTheta adjTheta lamTheta M LTheta DTheta h.1.1.2 S hS,
    ⟨fun x => ramanujan_psd_cert_bound nRam dRam adjRam signRam LRam DRam h.1.2.1 x, h.1.2.2⟩,
    h.2⟩

/-- Concrete inhabited witness certifying `verifyFlagSpecPipeline = true` across all 5 pillars! -/
theorem flagspec_pipeline_inhabited :
    verifyFlagSpecPipeline
      5 c5Adj (mkQ 9 4) c5DualM c5DualL c5DualD
      4 3 k4Adj k4OneEdgeSign k4OneEdgeL k4OneEdgeD
      zero
      4 c4Adj c4Cut one = true := by
  unfold verifyFlagSpecPipeline
  rw [erdos_pentagon_cert_valid]
  rfl

/-! ## `BUG5a` & `BUG5b`: Adversarial Counterexample Witnesses -/

/--
**Theorem (`BUG5a` — Bipartite Naive `1 - λ_2` Underestimate Refuted):**
For bipartite spectrum `(0, 1/4, 7/4, 2)` (trace `= 4`), naive `1 - λ_2 = 3/4 < 1 = τ`,
proving that omitting `λ_n - 1` strictly underestimates `τ`.
-/
theorem bug5a_bipartite_naive_gap_refuted :
    equiv (tauMax (mkQ 1 4) (ofInt 2)) one ∧
    equiv (sub one (mkQ 1 4)) (mkQ 3 4) ∧
    lt (sub one (mkQ 1 4)) (tauMax (mkQ 1 4) (ofInt 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact bipartite_tau_eq_one (mkQ 1 4) (ofInt 2) (by unfold le zero mkQ ofInt; decide) (equiv_refl (ofInt 2))
  · unfold equiv sub add neg mkQ one ofInt; decide
  · unfold tauMax decLe lt sub add neg mkQ one ofInt; decide

/-- Broken cut-Rayleigh formula omitting `-vol(S)/vol(S̄)` (`BUG5b`). -/
def brokenCheegerCutRhs (n : Nat) (adj : Fin n → Fin n → Bool) (deg : Fin n → Nat)
    (hdeg : ∀ w : Fin n, 0 < deg w) (S : Fin n → Bool)
    (hS : 0 < cutVol n deg S) (hSbar : 0 < cutCompVol n deg S) : RatQ :=
  mul (divNat (totalVol n deg) (cutCompVol n deg S) hSbar)
      (mul (invNat (cutVol n deg S) hS) (cutQuadSum n adj deg hdeg S))

/-- Empty cut `S = ∅` (trivial cut guard test). -/
def emptyCut4 (_ : Fin 4) : Bool := false

/--
**Theorem (`BUG5b` — Dropped Orthogonalization Term & Empty-Cut Guard Refuted):**
1. Omitting `-vol(S)/vol(S̄)` on `C4` with `S = {0, 2}` inflates the RHS to `2 > 1 = τ(C4)^2`.
2. Submitting the trivial empty cut `S = ∅` to `verifyCheegerCutBound` is rejected fail-closed (`= false`).
-/
theorem bug5b_dropped_orthog_term_refuted :
    equiv (brokenCheegerCutRhs 4 c4Adj (graphDeg 4 c4Adj) c4_deg_pos c4Cut c4_cutVol_pos c4_cutCompVol_pos) (ofInt 2) ∧
    lt one (brokenCheegerCutRhs 4 c4Adj (graphDeg 4 c4Adj) c4_deg_pos c4Cut c4_cutVol_pos c4_cutCompVol_pos) ∧
    verifyCheegerCutBound 4 c4Adj emptyCut4 one = false := by
  refine ⟨?_, ?_, rfl⟩
  · unfold brokenCheegerCutRhs cutQuadSum cutEdgeDeg totalVol cutVol cutCompVol graphDeg c4Adj c4Cut
    unfold sumFin sumNat equiv mul divNat invNat ofNat ofInt
    decide
  · unfold brokenCheegerCutRhs cutQuadSum cutEdgeDeg totalVol cutVol cutCompVol graphDeg c4Adj c4Cut
    unfold sumFin sumNat lt mul divNat invNat one ofNat ofInt
    decide

end FlagSpecCert.CheegerTau
