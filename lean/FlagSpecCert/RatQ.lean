/-!
# FlagSpecCert.RatQ — Exact Rational Arithmetic & General `LDL^T` PSD Soundness

Pure `Init`-only Lean 4.37.0 foundation (`0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`,
`0` `native_decide`). Provides exact rational arithmetic `RatQ`, canonical `Nat.gcd` reduction,
finite sums over `Fin n`, quadratic forms, Frobenius inner products, and the universal
constructive `LDL^T` positive-semidefinite soundness theorems reused across all five pillars
(`FlagAlgebra`, `LocalFlag`, `LovaszTheta`, `RamanujanLift`, `CheegerTau`).
-/

namespace FlagSpecCert

/-- Exact rational number `num / den` with strictly positive denominator `den > 0`. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

namespace RatQ

/-- Construct a `RatQ` from an integer. -/
def ofInt (z : Int) : RatQ :=
  ⟨z, 1, Nat.zero_lt_one⟩

/-- Construct a `RatQ` from a natural number. -/
def ofNat (n : Nat) : RatQ :=
  ⟨(n : Int), 1, Nat.zero_lt_one⟩

/-- Rational zero `0 / 1`. -/
def zero : RatQ := ofInt 0

/-- Rational one `1 / 1`. -/
def one : RatQ := ofInt 1

/-- Construct `n / (d + 1)` without requiring an explicit proof obligation. -/
def mkSucc (n : Int) (d : Nat) : RatQ :=
  ⟨n, d + 1, Nat.succ_pos d⟩

/-- Canonical reducedness predicate: `gcd(|num|, den) = 1`. -/
def isReduced (q : RatQ) : Prop :=
  Nat.gcd q.num.natAbs q.den = 1

/-- Reduce a `RatQ` to lowest terms by dividing numerator and denominator by `gcd(|num|, den)`.
Uses an explicit decidable divisibility guard so `reduce_equiv` is 100% constructive (`0 Classical.choice`). -/
def reduce (q : RatQ) : RatQ :=
  let g := Nat.gcd q.num.natAbs q.den
  let qn := q.num / (g : Int)
  let qd := q.den / g
  if h : q.num = qn * (g : Int) ∧ q.den = qd * g ∧ 0 < qd then
    ⟨qn, qd, h.2.2⟩
  else q

/-- Exact rational equality (cross-multiplied, zero quotient overhead). -/
def equiv (a b : RatQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Exact rational order `a ≤ b` (cross-multiplied). -/
def le (a b : RatQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Exact strict rational order `a < b` (cross-multiplied). -/
def lt (a b : RatQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

/-- Decidable Boolean equality test for `RatQ.equiv`. -/
def decEquiv (a b : RatQ) : Bool :=
  decide (a.num * (b.den : Int) = b.num * (a.den : Int))

/-- Decidable Boolean order test for `RatQ.le`. -/
def decLe (a b : RatQ) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

/-- Decidable Boolean strict order test for `RatQ.lt`. -/
def decLt (a b : RatQ) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

/-- Rational addition. -/
def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int),
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

/-- Rational negation. -/
def neg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos⟩

/-- Rational subtraction. -/
def sub (a b : RatQ) : RatQ :=
  add a (neg b)

/-- Rational multiplication. -/
def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Rational square `a * a`. -/
def sq (a : RatQ) : RatQ :=
  mul a a

/-- Maximum of two `RatQ` values. -/
def maxQ (a b : RatQ) : RatQ :=
  if decLe a b then b else a

/-- Exact `|1 - x|` for spectral gap calculations (`CheegerTau`). -/
def absDiffOne (x : RatQ) : RatQ :=
  if decLe one x then sub x one else sub one x

/-- Helper: integer denominator positivity. -/
theorem den_int_pos (a : RatQ) : (0 : Int) < (a.den : Int) :=
  Int.natCast_pos.mpr a.den_pos

theorem den_int_ne_zero (a : RatQ) : (a.den : Int) ≠ 0 :=
  Int.ne_of_gt (den_int_pos a)

theorem decEquiv_iff (a b : RatQ) : decEquiv a b = true ↔ equiv a b := by
  simp [decEquiv, equiv]

theorem decLe_iff (a b : RatQ) : decLe a b = true ↔ le a b := by
  simp [decLe, le]

theorem decLt_iff (a b : RatQ) : decLt a b = true ↔ lt a b := by
  simp [decLt, lt]

/-! ## Equivalence Relation & Reduction Theorems -/

theorem equiv_refl (a : RatQ) : equiv a a := rfl

theorem equiv_symm {a b : RatQ} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : RatQ} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  unfold equiv at *
  have hb : (b.den : Int) ≠ 0 := den_int_ne_zero b
  have h1 : a.num * (c.den : Int) * (b.den : Int) =
      c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb h1

theorem reduce_equiv (q : RatQ) : equiv (reduce q) q := by
  unfold reduce
  dsimp only
  split
  · rename_i h
    unfold equiv; dsimp only
    rcases h with ⟨hnum, hden, _⟩
    have hlhs : (q.num / (Nat.gcd q.num.natAbs q.den : Int)) * (q.den : Int) =
        (q.num / (Nat.gcd q.num.natAbs q.den : Int)) *
          ((Nat.gcd q.num.natAbs q.den : Int) * ((q.den / Nat.gcd q.num.natAbs q.den : Nat) : Int)) := by
      have hc : (q.den : Int) =
          (Nat.gcd q.num.natAbs q.den : Int) * ((q.den / Nat.gcd q.num.natAbs q.den : Nat) : Int) := by
        calc (q.den : Int)
            = ((q.den / Nat.gcd q.num.natAbs q.den * Nat.gcd q.num.natAbs q.den : Nat) : Int) :=
                congrArg Int.ofNat hden
          _ = ((q.den / Nat.gcd q.num.natAbs q.den : Nat) : Int) * (Nat.gcd q.num.natAbs q.den : Int) :=
                Int.natCast_mul _ _
          _ = (Nat.gcd q.num.natAbs q.den : Int) * ((q.den / Nat.gcd q.num.natAbs q.den : Nat) : Int) :=
                Int.mul_comm _ _
      exact congrArg (fun x => (q.num / (Nat.gcd q.num.natAbs q.den : Int)) * x) hc
    have hrhs : q.num * ((q.den / Nat.gcd q.num.natAbs q.den : Nat) : Int) =
        ((q.num / (Nat.gcd q.num.natAbs q.den : Int)) * (Nat.gcd q.num.natAbs q.den : Int)) *
          ((q.den / Nat.gcd q.num.natAbs q.den : Nat) : Int) :=
      congrArg (fun x => x * ((q.den / Nat.gcd q.num.natAbs q.den : Nat) : Int)) hnum
    rw [hlhs, hrhs, Int.mul_assoc]
  · exact equiv_refl q

theorem reduce_den_le (q : RatQ) : (reduce q).den ≤ q.den := by
  unfold reduce
  dsimp only
  split
  · rename_i h
    dsimp only
    rcases h with ⟨_, hden, _⟩
    cases hg : Nat.gcd q.num.natAbs q.den with
    | zero =>
      have h0 : q.den = 0 := by
        calc q.den = q.den / Nat.gcd q.num.natAbs q.den * Nat.gcd q.num.natAbs q.den := hden
          _ = q.den / Nat.gcd q.num.natAbs q.den * 0 :=
                congrArg (fun x => q.den / Nat.gcd q.num.natAbs q.den * x) hg
          _ = 0 := Nat.mul_zero _
      have hlt := q.den_pos
      rw [h0] at hlt
      exact absurd hlt (Nat.lt_irrefl 0)
    | succ k =>
      rw [hg] at hden
      have h1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hmul := Nat.mul_le_mul_left (q.den / (k + 1)) h1
      rw [Nat.mul_one] at hmul
      calc q.den / (k + 1)
          ≤ q.den / (k + 1) * (k + 1) := hmul
        _ = q.den := hden.symm
  · exact Nat.le_refl q.den

/-! ## Ring-Like Equivalence & Congruence Laws -/

theorem add_comm_equiv (a b : RatQ) : equiv (add a b) (add b a) := by
  unfold equiv add
  dsimp only
  rw [Int.add_comm, Nat.mul_comm b.den a.den]

theorem add_assoc_equiv (a b c : RatQ) : equiv (add (add a b) c) (add a (add b c)) := by
  unfold equiv add
  dsimp only
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  have h1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
      a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    rw [Int.mul_assoc a.num (b.den : Int) (c.den : Int), Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
  have h2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
      b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    rw [Int.mul_right_comm b.num (a.den : Int) (c.den : Int), Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
  have h3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
      c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [h1, h2, h3, Int.add_assoc]

theorem add_zero_equiv (a : RatQ) : equiv (add a zero) a := by
  unfold equiv add zero ofInt
  simp

theorem zero_add_equiv (a : RatQ) : equiv (add zero a) a :=
  equiv_trans (add_comm_equiv zero a) (add_zero_equiv a)

theorem add_neg_equiv (a : RatQ) : equiv (add a (neg a)) zero := by
  unfold equiv add neg zero ofInt
  dsimp only
  rw [Int.neg_mul, Int.add_right_neg]
  simp

theorem mul_comm_equiv (a b : RatQ) : equiv (mul a b) (mul b a) := by
  unfold equiv mul
  dsimp only
  rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]

theorem mul_assoc_equiv (a b c : RatQ) : equiv (mul (mul a b) c) (mul a (mul b c)) := by
  unfold equiv mul
  dsimp only
  rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]

theorem mul_one_equiv (a : RatQ) : equiv (mul a one) a := by
  unfold equiv mul one ofInt
  simp

theorem one_mul_equiv (a : RatQ) : equiv (mul one a) a :=
  equiv_trans (mul_comm_equiv one a) (mul_one_equiv a)

theorem mul_zero_equiv (a : RatQ) : equiv (mul a zero) zero := by
  unfold equiv mul zero ofInt
  simp

theorem zero_mul_equiv (a : RatQ) : equiv (mul zero a) zero :=
  equiv_trans (mul_comm_equiv zero a) (mul_zero_equiv a)

theorem left_distrib_equiv (a b c : RatQ) : equiv (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold equiv mul add
  dsimp only
  simp only [Int.natCast_mul]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  have h1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
      a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
      a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [h1, h2]

theorem right_distrib_equiv (a b c : RatQ) : equiv (mul (add a b) c) (add (mul a c) (mul b c)) := by
  have h1 := mul_comm_equiv (add a b) c
  have h2 := left_distrib_equiv c a b
  have h3 : equiv (add (mul c a) (mul c b)) (add (mul a c) (mul b c)) := by
    unfold equiv add mul
    dsimp only
    simp only [Int.natCast_mul]
    rw [Int.mul_comm c.num a.num, Int.mul_comm c.num b.num,
        Int.mul_comm (c.den : Int) (a.den : Int),
        Int.mul_comm (c.den : Int) (b.den : Int)]
  exact equiv_trans (equiv_trans h1 h2) h3

theorem add_congr {a b c d : RatQ} (h1 : equiv a c) (h2 : equiv b d) : equiv (add a b) (add c d) := by
  unfold equiv add at *
  dsimp only
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have p1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) =
      c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int))
        = (a.num * (c.den : Int)) * ((b.den : Int) * (d.den : Int)) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = (c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) := by rw [h1]
      _ = c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have p2 : b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) =
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int))
        = (b.num * (d.den : Int)) * ((a.den : Int) * (c.den : Int)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) := by rw [h2]
      _ = d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [p1, p2]

theorem neg_congr {a b : RatQ} (h : equiv a b) : equiv (neg a) (neg b) := by
  unfold equiv neg at *
  dsimp only
  rw [Int.neg_mul, Int.neg_mul, h]

theorem sub_congr {a b c d : RatQ} (h1 : equiv a c) (h2 : equiv b d) : equiv (sub a b) (sub c d) :=
  add_congr h1 (neg_congr h2)

theorem mul_congr {a b c d : RatQ} (h1 : equiv a c) (h2 : equiv b d) : equiv (mul a b) (mul c d) := by
  unfold equiv mul at *
  dsimp only
  simp only [Int.natCast_mul]
  calc a.num * b.num * ((c.den : Int) * (d.den : Int))
      = (a.num * (c.den : Int)) * (b.num * (d.den : Int)) := by simp only [Int.mul_assoc, Int.mul_left_comm]
    _ = (c.num * (a.den : Int)) * (d.num * (b.den : Int)) := by rw [h1, h2]
    _ = c.num * d.num * ((a.den : Int) * (b.den : Int)) := by simp only [Int.mul_assoc, Int.mul_left_comm]

/-! ## Order & Nonnegativity Theorems -/

theorem le_refl (a : RatQ) : le a a := Int.le_refl _

theorem le_trans {a b c : RatQ} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  have ha : (0 : Int) ≤ (a.den : Int) := Int.le_of_lt (den_int_pos a)
  have hc : (0 : Int) ≤ (c.den : Int) := Int.le_of_lt (den_int_pos c)
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab hc
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc ha
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
    Int.mul_right_comm _ _ _
  rw [hmid] at h1
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) :=
      Int.mul_right_comm _ _ _
    have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) :=
      Int.mul_right_comm _ _ _
    rw [hl, hr]
    exact Int.le_trans h1 h2
  exact Int.le_of_mul_le_mul_right h3 hb

theorem le_of_equiv {a b : RatQ} (h : equiv a b) : le a b := Int.le_of_eq h

theorem le_of_equiv_left {a b c : RatQ} (hab : equiv a b) (hbc : le b c) : le a c :=
  le_trans (le_of_equiv hab) hbc

theorem le_of_equiv_right {a b c : RatQ} (hab : le a b) (hbc : equiv b c) : le a c :=
  le_trans hab (le_of_equiv hbc)

theorem zero_le_iff (a : RatQ) : le zero a ↔ 0 ≤ a.num := by
  unfold le zero ofInt
  simp

theorem lt_iff_not_le (a b : RatQ) : lt a b ↔ ¬ le b a := by
  unfold lt le
  exact Int.not_le.symm

theorem le_iff_zero_le_sub (a b : RatQ) : le a b ↔ le zero (sub b a) := by
  unfold le zero ofInt sub add neg
  dsimp only
  simp only [Int.zero_mul, Int.neg_mul]
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) ↔
    0 ≤ (b.num * (a.den : Int) + -(a.num * (b.den : Int))) * 1
  rw [Int.mul_one]
  constructor
  · intro h
    have h1 := Int.add_le_add_right h (-(a.num * (b.den : Int)))
    rw [Int.add_right_neg] at h1
    exact h1
  · intro h
    have h1 := Int.add_le_add_right h (a.num * (b.den : Int))
    rw [Int.zero_add, Int.add_assoc, Int.add_left_neg, Int.add_zero] at h1
    exact h1

theorem add_le_add {a b c d : RatQ} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) := by
  unfold le add at *
  dsimp only
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have p1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
      b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have hcd : (0 : Int) ≤ (c.den : Int) * (d.den : Int) :=
      Int.mul_nonneg (Int.le_of_lt (den_int_pos c)) (Int.le_of_lt (den_int_pos d))
    have hm := Int.mul_le_mul_of_nonneg_right h1 hcd
    have hl : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
        a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := by simp only [Int.mul_assoc, Int.mul_left_comm]
    have hr : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
        b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hl, hr]; exact hm
  have p2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
      d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have hab : (0 : Int) ≤ (a.den : Int) * (b.den : Int) :=
      Int.mul_nonneg (Int.le_of_lt (den_int_pos a)) (Int.le_of_lt (den_int_pos b))
    have hm := Int.mul_le_mul_of_nonneg_right h2 hab
    have hl : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
        c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hr : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
        d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hl, hr]; exact hm
  exact Int.add_le_add p1 p2

theorem add_nonneg {a b : RatQ} (ha : le zero a) (hb : le zero b) : le zero (add a b) := by
  have h := add_le_add ha hb
  exact le_of_equiv_left (equiv_symm (add_zero_equiv zero)) h

theorem mul_nonneg {a b : RatQ} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  rw [zero_le_iff] at *
  exact Int.mul_nonneg ha hb

theorem mul_le_mul_of_nonneg_left {c a b : RatQ} (hc : le zero c) (hab : le a b) :
    le (mul c a) (mul c b) := by
  rw [zero_le_iff] at hc
  unfold le mul at *
  dsimp only
  simp only [Int.natCast_mul]
  have hcd : (0 : Int) ≤ c.num * (c.den : Int) :=
    Int.mul_nonneg hc (Int.le_of_lt (den_int_pos c))
  have hm := Int.mul_le_mul_of_nonneg_left hab hcd
  have hl : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
      c.num * (c.den : Int) * (a.num * (b.den : Int)) := by simp only [Int.mul_assoc, Int.mul_left_comm]
  have hr : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
      c.num * (c.den : Int) * (b.num * (a.den : Int)) := by simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [hl, hr]; exact hm

theorem sq_nonneg (a : RatQ) : le zero (mul a a) := by
  rw [zero_le_iff]
  unfold mul
  dsimp only
  by_cases h : 0 ≤ a.num
  · exact Int.mul_nonneg h h
  · have hpos : 0 ≤ -a.num := by
      have hle := Int.le_of_lt (Int.lt_of_not_ge h)
      have hadd := Int.add_le_add_right hle (-a.num)
      rw [Int.zero_add, Int.add_right_neg] at hadd
      exact hadd
    have hsq : a.num * a.num = (-a.num) * (-a.num) := by rw [Int.neg_mul_neg]
    rw [hsq]
    exact Int.mul_nonneg hpos hpos

theorem le_maxQ_left (a b : RatQ) : le a (maxQ a b) := by
  unfold maxQ
  by_cases h : decLe a b = true
  · simp [h]; exact (decLe_iff a b).mp h
  · simp [h]; exact le_refl a

theorem le_maxQ_right (a b : RatQ) : le b (maxQ a b) := by
  unfold maxQ
  by_cases h : decLe a b = true
  · simp [h]; exact le_refl b
  · simp [h]
    have hnot : ¬ le a b := fun hle => h ((decLe_iff a b).mpr hle)
    unfold le at *
    exact Int.le_of_lt (Int.lt_of_not_ge hnot)

theorem maxQ_le_iff (a b c : RatQ) : le (maxQ a b) c ↔ le a c ∧ le b c := by
  constructor
  · intro h
    exact ⟨le_trans (le_maxQ_left a b) h, le_trans (le_maxQ_right a b) h⟩
  · intro ⟨ha, hb⟩
    unfold maxQ
    by_cases h : decLe a b = true
    · simp [h]; exact hb
    · simp [h]; exact ha

/-! ## Finite Sums & Decidable Quantifiers over `Fin n` -/

/-- Decidable universal quantifier over `Fin n`. -/
def verifyAllFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => verifyAllFin n (fun i => f i.castSucc) && f (Fin.last n)

theorem verifyAllFin_iff : ∀ (n : Nat) (f : Fin n → Bool),
    verifyAllFin n f = true ↔ ∀ i : Fin n, f i = true
  | 0, _ => by
    constructor
    · intro _ i; exact absurd i.isLt (Nat.not_lt_zero _)
    · intro _; rfl
  | n + 1, f => by
    simp only [verifyAllFin, Bool.and_eq_true, verifyAllFin_iff n]
    constructor
    · intro ⟨hinit, hlast⟩ i
      cases Nat.lt_or_ge i.val n with
      | inl hlt => exact hinit ⟨i.val, hlt⟩
      | inr hge =>
        have hle : i.val ≤ n := Nat.le_of_lt_succ i.isLt
        have heq : i = Fin.last n := Fin.ext (Nat.le_antisymm hle hge)
        rw [heq]; exact hlast
    · intro hall
      exact ⟨fun i => hall i.castSucc, hall (Fin.last n)⟩

/-- Finite rational sum over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → RatQ) → RatQ
  | 0, _ => zero
  | n + 1, f => add (sumFin n (fun i => f i.castSucc)) (f (Fin.last n))

theorem sumFin_zero : ∀ (n : Nat), equiv (sumFin n (fun _ => zero)) zero
  | 0 => equiv_refl zero
  | n + 1 =>
    equiv_trans (add_congr (sumFin_zero n) (equiv_refl zero)) (add_zero_equiv zero)

theorem sumFin_equiv : ∀ (n : Nat) (f g : Fin n → RatQ),
    (∀ i, equiv (f i) (g i)) → equiv (sumFin n f) (sumFin n g)
  | 0, _, _, _ => equiv_refl zero
  | n + 1, f, g, h =>
    add_congr (sumFin_equiv n (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFin_nonneg : ∀ (n : Nat) (f : Fin n → RatQ),
    (∀ i, le zero (f i)) → le zero (sumFin n f)
  | 0, _, _ => le_refl zero
  | n + 1, f, h =>
    add_nonneg (sumFin_nonneg n (fun i => f i.castSucc) (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumFin_le_sumFin : ∀ (n : Nat) (f g : Fin n → RatQ),
    (∀ i, le (f i) (g i)) → le (sumFin n f) (sumFin n g)
  | 0, _, _, _ => le_refl zero
  | n + 1, f, g, h =>
    add_le_add (sumFin_le_sumFin n (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)) (h (Fin.last n))

private theorem add_four_swap (a b c d : RatQ) :
    equiv (add (add a b) (add c d)) (add (add a c) (add b d)) := by
  have h1 := add_assoc_equiv a b (add c d)
  have h2 := add_congr (equiv_refl a) (equiv_symm (add_assoc_equiv b c d))
  have h3 := add_congr (equiv_refl a) (add_congr (add_comm_equiv b c) (equiv_refl d))
  have h4 := add_congr (equiv_refl a) (add_assoc_equiv c b d)
  have h5 := equiv_symm (add_assoc_equiv a c (add b d))
  exact equiv_trans h1 (equiv_trans h2 (equiv_trans h3 (equiv_trans h4 h5)))

theorem sumFin_add : ∀ (n : Nat) (f g : Fin n → RatQ),
    equiv (sumFin n (fun i => add (f i) (g i))) (add (sumFin n f) (sumFin n g))
  | 0, _, _ => equiv_symm (add_zero_equiv zero)
  | n + 1, f, g => by
    simp only [sumFin]
    have ih := sumFin_add n (fun i => f i.castSucc) (fun i => g i.castSucc)
    exact equiv_trans (add_congr ih (equiv_refl _)) (add_four_swap _ _ _ _)

theorem sumFin_neg : ∀ (n : Nat) (f : Fin n → RatQ),
    equiv (sumFin n (fun i => neg (f i))) (neg (sumFin n f))
  | 0, _ => by unfold sumFin neg zero ofInt equiv; simp
  | n + 1, f => by
    simp only [sumFin]
    have ih := sumFin_neg n (fun i => f i.castSucc)
    have hneg_add : ∀ a b : RatQ, equiv (add (neg a) (neg b)) (neg (add a b)) := by
      intro a b
      unfold equiv add neg
      dsimp only
      rw [Int.neg_mul, Int.neg_mul, Int.neg_add]
    exact equiv_trans (add_congr ih (equiv_refl _)) (hneg_add _ _)

theorem sumFin_sub (n : Nat) (f g : Fin n → RatQ) :
    equiv (sumFin n (fun i => sub (f i) (g i))) (sub (sumFin n f) (sumFin n g)) := by
  unfold sub
  exact equiv_trans (sumFin_add n f (fun i => neg (g i)))
    (add_congr (equiv_refl _) (sumFin_neg n g))

theorem sumFin_mul_left : ∀ (n : Nat) (c : RatQ) (f : Fin n → RatQ),
    equiv (sumFin n (fun i => mul c (f i))) (mul c (sumFin n f))
  | 0, c, _ => equiv_symm (mul_zero_equiv c)
  | n + 1, c, f => by
    simp only [sumFin]
    have ih := sumFin_mul_left n c (fun i => f i.castSucc)
    exact equiv_trans (add_congr ih (equiv_refl _)) (equiv_symm (left_distrib_equiv c _ _))

theorem sumFin_mul_right (n : Nat) (f : Fin n → RatQ) (c : RatQ) :
    equiv (sumFin n (fun i => mul (f i) c)) (mul (sumFin n f) c) := by
  have h1 := sumFin_equiv n (fun i => mul (f i) c) (fun i => mul c (f i)) (fun i => mul_comm_equiv _ _)
  have h2 := sumFin_mul_left n c f
  have h3 := mul_comm_equiv c (sumFin n f)
  exact equiv_trans h1 (equiv_trans h2 h3)

theorem sumFin_comm : ∀ (m n : Nat) (f : Fin m → Fin n → RatQ),
    equiv (sumFin m (fun i => sumFin n (fun j => f i j)))
          (sumFin n (fun j => sumFin m (fun i => f i j)))
  | 0, n, _ => equiv_symm (sumFin_zero n)
  | m + 1, n, f => by
    simp only [sumFin]
    have ih := sumFin_comm m n (fun i j => f i.castSucc j)
    have h1 := add_congr ih (equiv_refl (sumFin n (fun j => f (Fin.last m) j)))
    have h2 := equiv_symm (sumFin_add n (fun j => sumFin m (fun i => f i.castSucc j))
                                        (fun j => f (Fin.last m) j))
    exact equiv_trans h1 h2

theorem sumFin_const : ∀ (n : Nat) (c : RatQ),
    equiv (sumFin n (fun _ => c)) (mul (ofNat n) c)
  | 0, c => equiv_symm (zero_mul_equiv c)
  | n + 1, c => by
    simp only [sumFin]
    have ih := sumFin_const n c
    have h1 : equiv (add (mul (ofNat n) c) c) (mul (ofNat (n + 1)) c) := by
      unfold equiv add mul ofNat
      dsimp only
      simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.natCast_add]
      rw [Int.add_mul, Int.add_mul, Int.one_mul]
      have ha : (n : Int) * c.num * (c.den : Int) * (c.den : Int) =
          (n : Int) * c.num * ((c.den : Int) * (c.den : Int)) := Int.mul_assoc _ _ _
      have hb : c.num * (c.den : Int) * (c.den : Int) =
          c.num * ((c.den : Int) * (c.den : Int)) := Int.mul_assoc _ _ _
      rw [ha, hb]
      exact (Int.add_mul _ _ _).symm
    exact equiv_trans (add_congr ih (equiv_refl c)) h1

/-! ## Quadratic Forms, Frobenius Inner Product & General Exact `LDL^T` PSD Soundness -/

/-- Exact rational quadratic form `x^T M x`. -/
def quadForm (n : Nat) (M : Fin n → Fin n → RatQ) (x : Fin n → RatQ) : RatQ :=
  sumFin n (fun i => sumFin n (fun j => mul (x i) (mul (M i j) (x j))))

/-- Exact rational `L D L^T` matrix product. -/
def ldltMat (n : Nat) (L : Fin n → Fin n → RatQ) (D : Fin n → RatQ) (i j : Fin n) : RatQ :=
  sumFin n (fun k => mul (L i k) (mul (D k) (L j k)))

/-- Matrix-vector product `(A v)_i = ∑_j A_{ij} v_j`. -/
def matVec (n : Nat) (A : Fin n → Fin n → RatQ) (v : Fin n → RatQ) (i : Fin n) : RatQ :=
  sumFin n (fun j => mul (A i j) (v j))

/-- Matrix multiplication `(A B)_{ij} = ∑_k A_{ik} B_{kj}`. -/
def matMul (n : Nat) (A B : Fin n → Fin n → RatQ) (i j : Fin n) : RatQ :=
  sumFin n (fun k => mul (A i k) (B k j))

/-- Euclidean norm squared `‖v‖_2^2 = ∑_i v_i^2`. -/
def normSq (n : Nat) (v : Fin n → RatQ) : RatQ :=
  sumFin n (fun i => mul (v i) (v i))

/-- Scaled identity matrix `λ I_n`. -/
def scalIdent (n : Nat) (lam : RatQ) (i j : Fin n) : RatQ :=
  if i = j then lam else zero

/-- Frobenius inner product `⟨A, B⟩ = ∑_{i,j} A_{ij} B_{ij}`. -/
def frobInner (n : Nat) (A B : Fin n → Fin n → RatQ) : RatQ :=
  sumFin n (fun i => sumFin n (fun j => mul (A i j) (B i j)))

theorem quadForm_congr (n : Nat) (M N : Fin n → Fin n → RatQ) (x : Fin n → RatQ)
    (hMN : ∀ i j, equiv (M i j) (N i j)) :
    equiv (quadForm n M x) (quadForm n N x) :=
  sumFin_equiv n _ _ fun i =>
    sumFin_equiv n _ _ fun j =>
      mul_congr (equiv_refl _) (mul_congr (hMN i j) (equiv_refl _))

/--
**Algebraic Identity (`ldlt_quad_eq_weighted_sq`):**
For ANY `n`, ANY `L`, ANY diagonal `D`, and ANY vector `x`:
`x^T (L D L^T) x = ∑_k D_k (∑_i L_{ik} x_i)^2`.
-/
theorem ldlt_quad_eq_weighted_sq (n : Nat) (L : Fin n → Fin n → RatQ) (D x : Fin n → RatQ) :
    equiv (quadForm n (ldltMat n L D) x)
          (sumFin n (fun k => mul (D k) (mul (sumFin n (fun i => mul (L i k) (x i)))
                                             (sumFin n (fun j => mul (L j k) (x j)))))) := by
  unfold quadForm ldltMat
  have h1 : equiv
      (sumFin n (fun i => sumFin n (fun j => mul (x i) (mul (sumFin n (fun k => mul (L i k) (mul (D k) (L j k)))) (x j)))))
      (sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => mul (D k) (mul (mul (L i k) (x i)) (mul (L j k) (x j))))))) := by
    refine sumFin_equiv n _ _ fun i => sumFin_equiv n _ _ fun j => ?_
    have ha := equiv_symm (sumFin_mul_right n (fun k => mul (L i k) (mul (D k) (L j k))) (x j))
    have hb := mul_congr (equiv_refl (x i)) ha
    have hc := equiv_symm (sumFin_mul_left n (x i) (fun k => mul (mul (L i k) (mul (D k) (L j k))) (x j)))
    have hd : equiv
        (sumFin n (fun k => mul (x i) (mul (mul (L i k) (mul (D k) (L j k))) (x j))))
        (sumFin n (fun k => mul (D k) (mul (mul (L i k) (x i)) (mul (L j k) (x j))))) := by
      refine sumFin_equiv n _ _ fun k => ?_
      have s1 := mul_congr (equiv_refl (x i)) (mul_assoc_equiv (L i k) (mul (D k) (L j k)) (x j))
      have s2 := equiv_symm (mul_assoc_equiv (x i) (L i k) (mul (mul (D k) (L j k)) (x j)))
      have s3 := mul_congr (mul_comm_equiv (x i) (L i k)) (mul_assoc_equiv (D k) (L j k) (x j))
      have s4 := mul_comm_equiv (mul (L i k) (x i)) (mul (D k) (mul (L j k) (x j)))
      have s5 := mul_assoc_equiv (D k) (mul (L j k) (x j)) (mul (L i k) (x i))
      have s6 := mul_congr (equiv_refl (D k)) (mul_comm_equiv (mul (L j k) (x j)) (mul (L i k) (x i)))
      exact equiv_trans s1 (equiv_trans s2 (equiv_trans s3 (equiv_trans s4 (equiv_trans s5 s6))))
    exact equiv_trans hb (equiv_trans hc hd)
  have h2 : equiv
      (sumFin n (fun i => sumFin n (fun j => sumFin n (fun k => mul (D k) (mul (mul (L i k) (x i)) (mul (L j k) (x j)))))))
      (sumFin n (fun i => sumFin n (fun k => sumFin n (fun j => mul (D k) (mul (mul (L i k) (x i)) (mul (L j k) (x j))))))) :=
    sumFin_equiv n _ _ fun i => sumFin_comm n n _
  have h3 := sumFin_comm n n (fun i k => sumFin n (fun j => mul (D k) (mul (mul (L i k) (x i)) (mul (L j k) (x j)))))
  have h4 : equiv
      (sumFin n (fun k => sumFin n (fun i => sumFin n (fun j => mul (D k) (mul (mul (L i k) (x i)) (mul (L j k) (x j)))))))
      (sumFin n (fun k => mul (D k) (mul (sumFin n (fun i => mul (L i k) (x i)))
                                         (sumFin n (fun j => mul (L j k) (x j)))))) := by
    refine sumFin_equiv n _ _ fun k => ?_
    have inner : ∀ i, equiv
        (sumFin n (fun j => mul (D k) (mul (mul (L i k) (x i)) (mul (L j k) (x j)))))
        (mul (D k) (mul (mul (L i k) (x i)) (sumFin n (fun j => mul (L j k) (x j))))) := fun i =>
      equiv_trans (sumFin_mul_left n (D k) _)
        (mul_congr (equiv_refl _) (sumFin_mul_left n (mul (L i k) (x i)) _))
    have mid1 := sumFin_equiv n _ _ inner
    have mid2 := sumFin_mul_left n (D k) (fun i => mul (mul (L i k) (x i)) (sumFin n (fun j => mul (L j k) (x j))))
    have mid3 := mul_congr (equiv_refl (D k))
      (sumFin_mul_right n (fun i => mul (L i k) (x i)) (sumFin n (fun j => mul (L j k) (x j))))
    exact equiv_trans mid1 (equiv_trans mid2 mid3)
  exact equiv_trans h1 (equiv_trans h2 (equiv_trans h3 h4))

/--
**Core Theorem (`ldlt_quad_nonneg`):**
If every diagonal pivot `D k ≥ 0`, then `L D L^T` is positive semidefinite over `RatQ^n`.
-/
theorem ldlt_quad_nonneg (n : Nat) (L : Fin n → Fin n → RatQ) (D : Fin n → RatQ)
    (hD : ∀ k : Fin n, le zero (D k)) (x : Fin n → RatQ) :
    le zero (quadForm n (ldltMat n L D) x) := by
  have heq := ldlt_quad_eq_weighted_sq n L D x
  have hnn : le zero (sumFin n (fun k =>
      mul (D k) (mul (sumFin n (fun i => mul (L i k) (x i)))
                     (sumFin n (fun j => mul (L j k) (x j)))))) :=
    sumFin_nonneg n _ fun k => mul_nonneg (hD k) (sq_nonneg _)
  exact le_of_equiv_right hnn (equiv_symm heq)

/--
**General Exact `LDL^T` PSD Soundness (`psd_of_ldlt_equiv`):**
Any rational matrix `M` entrywise equivalent to `L D L^T` with `D ≥ 0` satisfies `0 ≤ x^T M x`
for every vector `x : Fin n → RatQ`.
-/
theorem psd_of_ldlt_equiv (n : Nat) (M L : Fin n → Fin n → RatQ) (D : Fin n → RatQ)
    (heq : ∀ i j : Fin n, equiv (M i j) (ldltMat n L D i j))
    (hD : ∀ k : Fin n, le zero (D k)) (x : Fin n → RatQ) :
    le zero (quadForm n M x) :=
  le_of_equiv_right (ldlt_quad_nonneg n L D hD x) (equiv_symm (quadForm_congr n M _ x heq))

/-- Executable zero-float `LDL^T` PSD checker. -/
def verifyLdlt (n : Nat) (M L : Fin n → Fin n → RatQ) (D : Fin n → RatQ) : Bool :=
  verifyAllFin n (fun k => decLe zero (D k)) &&
  verifyAllFin n (fun i => verifyAllFin n (fun j => decEquiv (M i j) (ldltMat n L D i j)))

/-- Soundness of the executable `verifyLdlt` checker. -/
theorem verifyLdlt_sound (n : Nat) (M L : Fin n → Fin n → RatQ) (D : Fin n → RatQ)
    (h : verifyLdlt n M L D = true) :
    ∀ x : Fin n → RatQ, le zero (quadForm n M x) := by
  unfold verifyLdlt at h
  rw [Bool.and_eq_true, verifyAllFin_iff, verifyAllFin_iff] at h
  have hD : ∀ k : Fin n, le zero (D k) := fun k => (decLe_iff zero (D k)).mp (h.1 k)
  have heq : ∀ i j : Fin n, equiv (M i j) (ldltMat n L D i j) := fun i j => by
    have hij := (verifyAllFin_iff n _).mp (h.2 i) j
    exact (decEquiv_iff _ _).mp hij
  exact psd_of_ldlt_equiv n M L D heq hD

private theorem mul_reassoc_frob (a b c d : RatQ) :
    equiv (mul (mul a (mul b c)) d) (mul b (mul a (mul d c))) := by
  have s1 := mul_assoc_equiv a (mul b c) d
  have s2 := mul_congr (equiv_refl a) (mul_assoc_equiv b c d)
  have s3 := mul_congr (equiv_refl a) (mul_congr (equiv_refl b) (mul_comm_equiv c d))
  have s4 := equiv_symm (mul_assoc_equiv a b (mul d c))
  have s5 := mul_congr (mul_comm_equiv a b) (equiv_refl (mul d c))
  have s6 := mul_assoc_equiv b a (mul d c)
  exact equiv_trans s1 (equiv_trans s2 (equiv_trans s3 (equiv_trans s4 (equiv_trans s5 s6))))

/--
**Frobenius–`LDL^T` Contraction Identity (`frobInner_ldlt_eq_weighted_quad`):**
For ANY `L`, `D`, and ANY matrix `B`,
`⟨L D L^T, B⟩ = ∑_p D_p · (col_p L)^T B (col_p L)`.
This directly powers Razborov flag-algebra Cauchy-Schwarz soundness and SDP weak duality.
-/
theorem frobInner_ldlt_eq_weighted_quad (n : Nat)
    (LA : Fin n → Fin n → RatQ) (DA : Fin n → RatQ) (B : Fin n → Fin n → RatQ) :
    equiv (frobInner n (ldltMat n LA DA) B)
          (sumFin n (fun p => mul (DA p) (quadForm n B (fun i => LA i p)))) := by
  unfold frobInner quadForm
  have step1 : equiv
      (sumFin n (fun i => sumFin n (fun j => mul (ldltMat n LA DA i j) (B i j))))
      (sumFin n (fun i => sumFin n (fun j => sumFin n (fun p =>
        mul (DA p) (mul (LA i p) (mul (B i j) (LA j p))))))) := by
    refine sumFin_equiv n _ _ fun i => sumFin_equiv n _ _ fun j => ?_
    have ha := equiv_symm (sumFin_mul_right n (fun p => mul (LA i p) (mul (DA p) (LA j p))) (B i j))
    exact equiv_trans ha (sumFin_equiv n _ _ fun p =>
      mul_reassoc_frob (LA i p) (DA p) (LA j p) (B i j))
  have step2 : equiv
      (sumFin n (fun i => sumFin n (fun j => sumFin n (fun p =>
        mul (DA p) (mul (LA i p) (mul (B i j) (LA j p)))))))
      (sumFin n (fun p => sumFin n (fun i => sumFin n (fun j =>
        mul (DA p) (mul (LA i p) (mul (B i j) (LA j p))))))) :=
    equiv_trans (sumFin_equiv n _ _ fun i => sumFin_comm n n _) (sumFin_comm n n _)
  have step3 : equiv
      (sumFin n (fun p => sumFin n (fun i => sumFin n (fun j =>
        mul (DA p) (mul (LA i p) (mul (B i j) (LA j p)))))))
      (sumFin n (fun p => mul (DA p)
        (sumFin n (fun i => sumFin n (fun j => mul (LA i p) (mul (B i j) (LA j p))))))) := by
    refine sumFin_equiv n _ _ fun p => ?_
    have inner := sumFin_equiv n _ _ fun i => sumFin_mul_left n (DA p)
      (fun j => mul (LA i p) (mul (B i j) (LA j p)))
    exact equiv_trans inner (sumFin_mul_left n (DA p) _)
  exact equiv_trans step1 (equiv_trans step2 step3)

/--
**Frobenius PSD Trace Pairing (`frobInner_ldlt_nonneg`):**
For any two `LDL^T`-factored PSD matrices `A = L_A D_A L_A^T` and `B = L_B D_B L_B^T` with
`D_A ≥ 0` and `D_B ≥ 0`, their Frobenius inner product satisfies `0 ≤ ⟨A, B⟩`.
-/
theorem frobInner_ldlt_nonneg (n : Nat)
    (LA LB : Fin n → Fin n → RatQ) (DA DB : Fin n → RatQ)
    (hDA : ∀ p : Fin n, le zero (DA p)) (hDB : ∀ q : Fin n, le zero (DB q)) :
    le zero (frobInner n (ldltMat n LA DA) (ldltMat n LB DB)) := by
  have hbridge := frobInner_ldlt_eq_weighted_quad n LA DA (ldltMat n LB DB)
  have hnn : le zero (sumFin n (fun p => mul (DA p) (quadForm n (ldltMat n LB DB) (fun i => LA i p)))) :=
    sumFin_nonneg n _ fun p => mul_nonneg (hDA p) (ldlt_quad_nonneg n LB DB hDB _)
  exact le_of_equiv_right hnn (equiv_symm hbridge)

theorem frobInner_congr (n : Nat) (A A' B B' : Fin n → Fin n → RatQ)
    (hA : ∀ i j, equiv (A i j) (A' i j)) (hB : ∀ i j, equiv (B i j) (B' i j)) :
    equiv (frobInner n A B) (frobInner n A' B') :=
  sumFin_equiv n _ _ fun i => sumFin_equiv n _ _ fun j => mul_congr (hA i j) (hB i j)

theorem frobInner_psd_nonneg (n : Nat)
    (A B LA LB : Fin n → Fin n → RatQ) (DA DB : Fin n → RatQ)
    (hA : ∀ i j, equiv (A i j) (ldltMat n LA DA i j))
    (hB : ∀ i j, equiv (B i j) (ldltMat n LB DB i j))
    (hDA : ∀ p : Fin n, le zero (DA p)) (hDB : ∀ q : Fin n, le zero (DB q)) :
    le zero (frobInner n A B) :=
  le_of_equiv_right (frobInner_ldlt_nonneg n LA LB DA DB hDA hDB)
    (equiv_symm (frobInner_congr n A _ B _ hA hB))

/-! ## Reduced-Arithmetic Fast Checkers (Keep Kernel Denominators Bounded) -/

/-- Reduced addition keeping numerator/denominator in lowest terms. -/
def addRed (a b : RatQ) : RatQ := reduce (add a b)

/-- Reduced multiplication keeping numerator/denominator in lowest terms. -/
def mulRed (a b : RatQ) : RatQ := reduce (mul a b)

theorem addRed_equiv (a b : RatQ) : equiv (addRed a b) (add a b) := reduce_equiv (add a b)

theorem mulRed_equiv (a b : RatQ) : equiv (mulRed a b) (mul a b) := reduce_equiv (mul a b)

/-- Reduced finite sum over `Fin n`. -/
def sumFinRed : (n : Nat) → (Fin n → RatQ) → RatQ
  | 0, _ => zero
  | n + 1, f => addRed (sumFinRed n (fun i => f i.castSucc)) (f (Fin.last n))

theorem sumFinRed_equiv : ∀ (n : Nat) (f : Fin n → RatQ), equiv (sumFinRed n f) (sumFin n f)
  | 0, _ => equiv_refl zero
  | n + 1, f =>
    equiv_trans (addRed_equiv _ _)
      (add_congr (sumFinRed_equiv n (fun i => f i.castSucc)) (equiv_refl (f (Fin.last n))))

/-- Reduced `(L D L^T)_{ij}` product. -/
def ldltMatRed (n : Nat) (L : Fin n → Fin n → RatQ) (D : Fin n → RatQ) (i j : Fin n) : RatQ :=
  sumFinRed n (fun k => mulRed (L i k) (mulRed (D k) (L j k)))

theorem ldltMatRed_equiv (n : Nat) (L : Fin n → Fin n → RatQ) (D : Fin n → RatQ) (i j : Fin n) :
    equiv (ldltMatRed n L D i j) (ldltMat n L D i j) := by
  unfold ldltMatRed ldltMat
  refine equiv_trans (sumFinRed_equiv n _) (sumFin_equiv n _ _ fun k => ?_)
  exact equiv_trans (mulRed_equiv _ _) (mul_congr (equiv_refl _) (mulRed_equiv _ _))

/-- Reduced Frobenius inner product `⟨A, B⟩`. -/
def frobInnerRed (n : Nat) (A B : Fin n → Fin n → RatQ) : RatQ :=
  sumFinRed n (fun i => sumFinRed n (fun j => mulRed (A i j) (B i j)))

theorem frobInnerRed_equiv (n : Nat) (A B : Fin n → Fin n → RatQ) :
    equiv (frobInnerRed n A B) (frobInner n A B) := by
  unfold frobInnerRed frobInner
  refine equiv_trans (sumFinRed_equiv n _) (sumFin_equiv n _ _ fun i => ?_)
  exact equiv_trans (sumFinRed_equiv n _) (sumFin_equiv n _ _ fun j => mulRed_equiv _ _)

/-- Fast reduced executable `LDL^T` PSD checker (keeps intermediate denominators minimal). -/
def verifyLdltFast (n : Nat) (M L : Fin n → Fin n → RatQ) (D : Fin n → RatQ) : Bool :=
  verifyAllFin n (fun k => decLe zero (D k)) &&
  verifyAllFin n (fun i => verifyAllFin n (fun j => decEquiv (M i j) (ldltMatRed n L D i j)))

theorem verifyLdltFast_sound (n : Nat) (M L : Fin n → Fin n → RatQ) (D : Fin n → RatQ)
    (h : verifyLdltFast n M L D = true) :
    ∀ x : Fin n → RatQ, le zero (quadForm n M x) := by
  unfold verifyLdltFast at h
  rw [Bool.and_eq_true, verifyAllFin_iff, verifyAllFin_iff] at h
  have hD : ∀ k : Fin n, le zero (D k) := fun k => (decLe_iff zero (D k)).mp (h.1 k)
  have heq : ∀ i j : Fin n, equiv (M i j) (ldltMat n L D i j) := fun i j => by
    have hij := (decEquiv_iff _ _).mp ((verifyAllFin_iff n _).mp (h.2 i) j)
    exact equiv_trans hij (ldltMatRed_equiv n L D i j)
  exact psd_of_ldlt_equiv n M L D heq hD

end RatQ

end FlagSpecCert
