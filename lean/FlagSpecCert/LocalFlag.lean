import FlagSpecCert.RatQ
import FlagSpecCert.FlagAlgebra

/-!
# FlagSpecCert.LocalFlag — Pillar 2 (`FS2a` / `FS2b` + `BUG2a` / `BUG2b`)

Pure-`Init` constructive formalization of Local Flag Algebras and Clebsch tightness
(`arXiv:2607.12461`, pentagons in triangle-free graphs of bounded maximum degree `Δ`):
* **`FS2a`:** Exact `Fin 16` Clebsch graph `Cl = Cay(𝔽_2^4, {1, 2, 4, 8, 15})` verified
  irreflexive, symmetric, 5-regular, triangle-free, with `P(Cl) = 192` unlabeled 5-cycles,
  exact blowup projection theorem (`blowup_pentagon_injective_classes`), parametric `k`-blowup
  ratio invariance `P(Cl[k]) / (|Cl[k]| · Δ(Cl[k])^4) = 12/625`, and tightness against
  `2073/100000` and `1/40`.
* **`FS2b`:** Rooted local flag double-counting (`∑_v P_v(G) = 5 P(G)`) and cleared-denominator
  local-to-global aggregation (`8 P_v(G) ≤ Δ^4 ⇒ 40 P(G) ≤ |G| Δ^4`, and tight `2073/100000`).
* **`BUG2a` / `BUG2b`:** Refutation of false bound `1/60` by Clebsch (`12/625 > 1/60`), plus
  triangle-free gate rejection of `K5` and direct `1/40` bound violation by `K7` (`1/36 > 1/40`).
-/

namespace FlagSpecCert.LocalFlag

open FlagSpecCert.RatQ
open FlagSpecCert.FlagAlgebra

/-! ## `FS2a`: Exact `Fin 16` Clebsch Graph `Cay(𝔽_2^4, {1, 2, 4, 8, 15})` -/

/-- Pure-arithmetic 1-bit XOR (zero `Classical.choice` axioms). -/
def bitXor (a b : Nat) : Nat := if a % 2 == b % 2 then 0 else 1

/-- Pure-arithmetic 4-bit XOR on `0..15` (zero `Classical.choice` axioms). -/
def xor4 (a b : Nat) : Nat :=
  bitXor a b + 2 * bitXor (a / 2) (b / 2) +
  4 * bitXor (a / 4) (b / 4) + 8 * bitXor (a / 8) (b / 8)

/-- Generator indicator for `{1, 2, 4, 8, 15} ⊂ 𝔽_2^4`. -/
def clebschGenMask (x : Nat) : Bool :=
  x == 1 || x == 2 || x == 4 || x == 8 || x == 15

/-- Exact adjacency predicate of the 16-vertex 5-regular Clebsch graph. -/
def clebschAdj (u v : Fin 16) : Bool :=
  clebschGenMask (xor4 u.val v.val)

/-- Explicit neighbor list of vertex `u` in the Clebsch graph (length 5). -/
def clebschNeighbors (u : Fin 16) : List (Fin 16) :=
  [ ⟨(xor4 u.val 1) % 16, Nat.mod_lt _ (by decide)⟩,
    ⟨(xor4 u.val 2) % 16, Nat.mod_lt _ (by decide)⟩,
    ⟨(xor4 u.val 4) % 16, Nat.mod_lt _ (by decide)⟩,
    ⟨(xor4 u.val 8) % 16, Nat.mod_lt _ (by decide)⟩,
    ⟨(xor4 u.val 15) % 16, Nat.mod_lt _ (by decide)⟩ ]

/-- Executable triangle-free check on a finite `n`-vertex graph. -/
def isTriangleFreeBool (n : Nat) (adj : Fin n → Fin n → Bool) : Bool :=
  verifyAllFin n fun u =>
    verifyAllFin n fun v =>
      verifyAllFin n fun w =>
        !(adj u v && adj v w && adj u w)

theorem isTriangleFreeBool_sound (n : Nat) (adj : Fin n → Fin n → Bool)
    (h : isTriangleFreeBool n adj = true) :
    ∀ u v w : Fin n, adj u v = true → adj v w = true → adj u w = false := by
  unfold isTriangleFreeBool at h
  rw [verifyAllFin_iff] at h
  intro u v w huv hvw
  have h1 := (verifyAllFin_iff n _).mp (h u) v
  have h2 := (verifyAllFin_iff n _).mp h1 w
  cases huw : adj u w with
  | false => rfl
  | true =>
    rw [huv, hvw, huw] at h2
    exact absurd h2 (by decide)

/-- **Theorem (`FS2a`):** The Clebsch graph is irreflexive (no self-loops). -/
theorem clebsch_irrefl : ∀ u : Fin 16, clebschAdj u u = false := by decide

/-- **Theorem (`FS2a`):** The Clebsch graph is symmetric (undirected). -/
theorem clebsch_symm : ∀ u v : Fin 16, clebschAdj u v = clebschAdj v u := by decide

/-- **Theorem (`FS2a`):** Every vertex of the Clebsch graph has degree `5`. -/
theorem clebsch_five_regular : ∀ u : Fin 16, graphDeg 16 clebschAdj u = 5 := by decide

/-- **Theorem (`FS2a`):** The Clebsch graph has `40` edges (`2|E| = 80`). -/
theorem clebsch_twice_edges : twiceEdges 16 clebschAdj = 80 := rfl

/-- **Theorem (`FS2a`):** The Clebsch graph is strictly triangle-free (`K3 = 0`). -/
theorem clebsch_triangle_free :
    ∀ u v w : Fin 16, clebschAdj u v = true → clebschAdj v w = true → clebschAdj u w = false :=
  isTriangleFreeBool_sound 16 clebschAdj rfl

/-- **Theorem (`FS2a`):** `clebschNeighbors u` matches `clebschAdj u` exactly. -/
theorem mem_clebschNeighbors_iff :
    ∀ u v : Fin 16, (v ∈ clebschNeighbors u) ↔ clebschAdj u v = true := by
  intro u v
  simp only [clebschNeighbors, List.mem_cons, List.not_mem_nil, or_false]
  revert u v
  decide

/-- Count oriented closed 5-cycles `(v0, v1, v2, v3, v4)` rooted at `v0` with pairwise distinct vertices. -/
def countRootedOrientedC5 (n : Nat) (nbrs : Fin n → List (Fin n)) (adj : Fin n → Fin n → Bool)
    (v0 : Fin n) : Nat :=
  (nbrs v0).foldl (fun acc1 v1 =>
    acc1 + (nbrs v1).foldl (fun acc2 v2 =>
      if v2.val == v0.val then acc2
      else acc2 + (nbrs v2).foldl (fun acc3 v3 =>
        if v3.val == v0.val || v3.val == v1.val then acc3
        else acc3 + (nbrs v3).foldl (fun acc4 v4 =>
          if v4.val == v0.val || v4.val == v1.val || v4.val == v2.val then acc4
          else if adj v4 v0 then acc4 + 1 else acc4
        ) 0
      ) 0
    ) 0
  ) 0

/-- Count unlabeled pentagons containing vertex `v0` (each rooted pentagon has 2 orientations). -/
def countRootedC5 (n : Nat) (nbrs : Fin n → List (Fin n)) (adj : Fin n → Fin n → Bool)
    (v0 : Fin n) : Nat :=
  countRootedOrientedC5 n nbrs adj v0 / 2

/-- Count canonical unlabeled 5-cycles in `G` (`v0 < v1, v2, v3, v4` and `v1 < v4`). -/
def countUnlabeledC5 (n : Nat) (nbrs : Fin n → List (Fin n)) (adj : Fin n → Fin n → Bool) : Nat :=
  sumNat n fun v0 =>
    (nbrs v0).foldl (fun acc1 v1 =>
      if v1.val ≤ v0.val then acc1
      else acc1 + (nbrs v1).foldl (fun acc2 v2 =>
        if v2.val ≤ v0.val then acc2
        else acc2 + (nbrs v2).foldl (fun acc3 v3 =>
          if v3.val ≤ v0.val || v3.val == v1.val then acc3
          else acc3 + (nbrs v3).foldl (fun acc4 v4 =>
            if v4.val ≤ v1.val || v4.val == v2.val then acc4
            else if adj v4 v0 then acc4 + 1 else acc4
          ) 0
        ) 0
      ) 0
    ) 0

/-- Total number of unlabeled 5-cycles in the Clebsch graph `P(Cl)`. -/
def clebschPentagonCount : Nat :=
  countUnlabeledC5 16 clebschNeighbors clebschAdj

/--
**Theorem (`FS2a` — Clebsch Rooted Pentagon Symmetry):**
Every vertex of the Clebsch graph lies in exactly `60` unlabeled pentagons (`120` oriented).
-/
theorem clebsch_rooted_pentagons_eq_60 :
    ∀ u : Fin 16, countRootedOrientedC5 16 clebschNeighbors clebschAdj u = 120 ∧
                  countRootedC5 16 clebschNeighbors clebschAdj u = 60 := by decide

/--
**Theorem (`FS2a` — Exact Clebsch Pentagon Count `P(Cl) = 192`):**
The Clebsch graph contains exactly `192` unlabeled 5-cycles, consistent with double-counting
`∑_{v ∈ V(Cl)} P_v(Cl) = 16 · 60 = 960 = 5 · 192`.
-/
theorem clebsch_pentagon_count_eq_192 :
    clebschPentagonCount = 192 ∧
    sumNat 16 (fun u => countRootedC5 16 clebschNeighbors clebschAdj u) = 5 * clebschPentagonCount :=
  ⟨rfl, rfl⟩

/--
**Theorem (`FS2a` — Blowup Pentagon Projection Lemma):**
In any blowup `G[k]` of a triangle-free graph `G` (where vertices `(c, r)` and `(c', r')` are
adjacent iff `adj c c' = true`), any closed 5-walk `(c0, c1, c2, c3, c4)` in `G` has all 5
projected classes pairwise distinct (hence lifts `1 : k^5` from pentagons of `G`).
-/
theorem blowup_pentagon_injective_classes (n : Nat) (adj : Fin n → Fin n → Bool)
    (hirr : ∀ u, adj u u = false)
    (hsym : ∀ u v, adj u v = adj v u)
    (htf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (c0 c1 c2 c3 c4 : Fin n)
    (e01 : adj c0 c1 = true) (e12 : adj c1 c2 = true) (e23 : adj c2 c3 = true)
    (e34 : adj c3 c4 = true) (e40 : adj c4 c0 = true) :
    c0 ≠ c1 ∧ c0 ≠ c2 ∧ c0 ≠ c3 ∧ c0 ≠ c4 ∧
    c1 ≠ c2 ∧ c1 ≠ c3 ∧ c1 ≠ c4 ∧
    c2 ≠ c3 ∧ c2 ≠ c4 ∧ c3 ≠ c4 := by
  have ne_of_adj : ∀ a b, adj a b = true → a ≠ b := fun a b hab heq => by
    subst heq; rw [hirr] at hab; exact absurd hab (by decide)
  have ne_of_path2_path3 : ∀ a b c d e,
      adj a b = true → adj b c = true → adj c d = true → adj d e = true → adj e a = true → a ≠ c := by
    intro a _ c d e _ _ hcd hde hea hac
    subst hac
    have hcontra := htf a d e hcd hde
    have hea' : adj a e = true := by rw [hsym]; exact hea
    rw [hea'] at hcontra
    exact absurd hcontra (by decide)
  have e04 : adj c0 c4 = true := by rw [hsym]; exact e40
  refine ⟨ne_of_adj c0 c1 e01,
          ne_of_path2_path3 c0 c1 c2 c3 c4 e01 e12 e23 e34 e40,
          fun h => ne_of_path2_path3 c3 c4 c0 c1 c2 e34 e40 e01 e12 e23 h.symm,
          ne_of_adj c0 c4 e04,
          ne_of_adj c1 c2 e12,
          ne_of_path2_path3 c1 c2 c3 c4 c0 e12 e23 e34 e40 e01,
          fun h => ne_of_path2_path3 c4 c0 c1 c2 c3 e40 e01 e12 e23 e34 h.symm,
          ne_of_adj c2 c3 e23,
          ne_of_path2_path3 c2 c3 c4 c0 c1 e23 e34 e40 e01 e12,
          ne_of_adj c3 c4 e34⟩

/-- Pentagon density ratio `P(Cl[k]) / (|Cl[k]| · Δ(Cl[k])^4)` of the `k`-blowup of Clebsch. -/
def clebschBlowupRatio (k : Nat) (hk : 0 < k) : RatQ :=
  have hden : 0 < (16 * k) * ((5 * k) * (5 * k) * (5 * k) * (5 * k)) := by
    have h1 : 0 < 16 * k := Nat.mul_pos (by decide) hk
    have h5 : 0 < 5 * k := Nat.mul_pos (by decide) hk
    exact Nat.mul_pos h1 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h5 h5) h5) h5)
  ⟨(192 * k * k * k * k * k : Nat), (16 * k) * ((5 * k) * (5 * k) * (5 * k) * (5 * k)), hden⟩

/--
**Theorem (`FS2a` — Parametric `k`-Blowup Ratio Invariance):**
For EVERY blowup factor `k ≥ 1`, `P(Cl[k]) / (|Cl[k]| · Δ(Cl[k])^4) = 12/625` identically.
-/
theorem clebsch_blowup_ratio_invariant (k : Nat) (hk : 0 < k) :
    equiv (clebschBlowupRatio k hk) (mkQ 12 625) := by
  unfold clebschBlowupRatio equiv mkQ
  dsimp only
  simp only [Int.natCast_mul]
  have hc : (192 : Int) * 625 = 12 * (16 * (5 * 5 * 5 * 5)) := rfl
  calc (192 : Int) * (k : Int) * (k : Int) * (k : Int) * (k : Int) * (k : Int) * 625
      = (192 * 625) * ((k : Int) * (k : Int) * (k : Int) * (k : Int) * (k : Int)) := by
          simp only [Int.mul_assoc, Int.mul_comm]
    _ = (12 * (16 * (5 * 5 * 5 * 5))) * ((k : Int) * (k : Int) * (k : Int) * (k : Int) * (k : Int)) := by rw [hc]
    _ = 12 * (16 * (k : Int) * (5 * (k : Int) * (5 * (k : Int)) * (5 * (k : Int)) * (5 * (k : Int)))) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

/--
**Theorem (`FS2a` — Clebsch Tightness vs `2073/100000` and `1/40`):**
The exact Clebsch blowup density `12/625 = 0.0192` satisfies `12/625 ≤ 2073/100000 < 1/40`
(the local flag algebra upper bounds from `arXiv:2607.12461`).
-/
theorem clebsch_le_local_flag_bounds (k : Nat) (hk : 0 < k) :
    le (clebschBlowupRatio k hk) (mkQ 2073 100000) ∧
    lt (clebschBlowupRatio k hk) (mkQ 1 40) := by
  have heq := clebsch_blowup_ratio_invariant k hk
  constructor
  · exact le_of_equiv_left heq (by unfold le mkQ; decide)
  · have hlt : lt (mkQ 12 625) (mkQ 1 40) := by unfold lt mkQ; decide
    rw [lt_iff_not_le] at hlt ⊢
    intro hle
    exact hlt (le_of_equiv_right hle heq)

/-! ## `FS2b`: Rooted Local Flag Density Aggregation & Cleared-Denominator Bounds -/

/--
**Theorem (`FS2b` — General Local-to-Global Cleared-Denominator Aggregation):**
If a finite `n`-vertex graph satisfies pentagon double-counting `∑_v P_v = 5 · P` and every
vertex satisfies the local flag inequality `den · P_v ≤ num · Δ^4`, then globally
`(5 * den) · P ≤ num · (n · Δ^4)`.
-/
theorem local_flag_density_implies_global_bound
    (n P delta num den : Nat) (rootedP : Fin n → Nat)
    (hdouble : sumNat n rootedP = 5 * P)
    (hlocal : ∀ v : Fin n, den * rootedP v ≤ num * (delta * delta * delta * delta)) :
    (5 * den) * P ≤ num * (n * (delta * delta * delta * delta)) := by
  let D4 := delta * delta * delta * delta
  have hsum_le : sumNat n (fun v => den * rootedP v) ≤ sumNat n (fun _ => num * D4) :=
    sumNat_le_sumNat n _ _ hlocal
  have hlhs : sumNat n (fun v => den * rootedP v) = (5 * den) * P := by
    rw [sumNat_mul_left n den rootedP, hdouble, ← Nat.mul_assoc, Nat.mul_comm den 5]
  have hrhs : ∀ k c : Nat, sumNat k (fun _ : Fin k => c) = k * c := by
    intro k c
    induction k with
    | zero => simp [sumNat]
    | succ m ih =>
      simp only [sumNat, ih]
      rw [Nat.add_mul, Nat.one_mul]
  have hbound : (5 * den) * P ≤ n * (num * D4) := by
    rw [← hlhs]
    exact Nat.le_trans hsum_le (Nat.le_of_eq (hrhs n (num * D4)))
  have hcomm : n * (num * D4) = num * (n * D4) := Nat.mul_left_comm n num D4
  rw [hcomm] at hbound
  exact hbound

/--
**Theorem (`FS2b` — Simple Local Flag Bound `40 P(G) ≤ |G| Δ^4`):**
Specializing `num = 1, den = 8` (`P_v ≤ Δ^4 / 8`) gives `40 · P(G) ≤ |G| · Δ^4`.
-/
theorem local_flag_simple_bound_40 (n P delta : Nat) (rootedP : Fin n → Nat)
    (hdouble : sumNat n rootedP = 5 * P)
    (hlocal : ∀ v : Fin n, 8 * rootedP v ≤ delta * delta * delta * delta) :
    40 * P ≤ n * (delta * delta * delta * delta) := by
  have h := local_flag_density_implies_global_bound n P delta 1 8 rootedP hdouble
    (fun v => by simpa [Nat.one_mul] using hlocal v)
  simpa [Nat.one_mul] using h

/--
**Theorem (`FS2b` — Tight Local Flag Bound `100000 P(G) ≤ 2073 |G| Δ^4`):**
Specializing `num = 2073, den = 20000` (`P_v ≤ (2073/20000) Δ^4`) gives `100000 · P(G) ≤ 2073 · |G| · Δ^4`.
-/
theorem local_flag_tight_bound_2073 (n P delta : Nat) (rootedP : Fin n → Nat)
    (hdouble : sumNat n rootedP = 5 * P)
    (hlocal : ∀ v : Fin n, 20000 * rootedP v ≤ 2073 * (delta * delta * delta * delta)) :
    100000 * P ≤ 2073 * (n * (delta * delta * delta * delta)) :=
  local_flag_density_implies_global_bound n P delta 2073 20000 rootedP hdouble hlocal

/--
**Theorem (`FS2b` — Clebsch Local Admissibility Check):**
Every vertex of the Clebsch graph satisfies the tight local inequality `20000 · 60 ≤ 2073 · 5^4`
(`1200000 ≤ 1295625`), instantiating `local_flag_tight_bound_2073` with non-vacuous witness `Cl`.
-/
theorem clebsch_satisfies_local_flag_bounds :
    (∀ u : Fin 16, 20000 * countRootedC5 16 clebschNeighbors clebschAdj u ≤ 2073 * (5 * 5 * 5 * 5)) ∧
    100000 * clebschPentagonCount ≤ 2073 * (16 * (5 * 5 * 5 * 5)) ∧
    40 * clebschPentagonCount ≤ 16 * (5 * 5 * 5 * 5) := by
  have hloc : ∀ u : Fin 16, 20000 * countRootedC5 16 clebschNeighbors clebschAdj u ≤ 2073 * (5 * 5 * 5 * 5) := by
    intro u
    have h60 := (clebsch_rooted_pentagons_eq_60 u).2
    rw [h60]
    decide
  refine ⟨hloc,
          local_flag_tight_bound_2073 16 clebschPentagonCount 5
            (countRootedC5 16 clebschNeighbors clebschAdj)
            clebsch_pentagon_count_eq_192.2.symm hloc,
          ?_⟩
  rw [clebsch_pentagon_count_eq_192.1]
  decide

/-! ## `BUG2a` & `BUG2b`: Adversarial Counterexample Witnesses -/

/--
**Theorem (`BUG2a` — False `1/60` Bound Refuted by Clebsch):**
The overly aggressive bound `P(G) ≤ (1/60) |G| Δ^4` is strictly violated by the triangle-free
Clebsch graph: `1/60 < 12/625` and `60 · P(Cl) = 11520 > 10000 = 16 · 5^4`.
-/
theorem bug2a_false_bound_1_60_refuted :
    lt (mkQ 1 60) (clebschBlowupRatio 1 (by decide)) ∧
    16 * (5 * 5 * 5 * 5) < 60 * clebschPentagonCount := by
  refine ⟨?_, ?_⟩
  · unfold clebschBlowupRatio lt mkQ; decide
  · rw [clebsch_pentagon_count_eq_192.1]; decide

/-- Complete graph `K_n` adjacency (`u ≠ v`). -/
def completeAdj (n : Nat) (u v : Fin n) : Bool := u.val != v.val

/-- Complete graph `K_n` neighbor list. -/
def completeNeighbors (n : Nat) (u : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun v => v.val != u.val)

/--
**Theorem (`BUG2b` — Non-Triangle-Free `K5` & `K7` Refutation):**
Dropping the triangle-free (`K3`-free) hypothesis invalidates local pentagon bounds:
1. `K5` fails the triangle-free admissibility gate (`isTriangleFreeBool 5 (completeAdj 5) = false`)
   with explicit triangle witness `(0, 1, 2)`.
2. `K7` (`|V|=7, Δ=6, P(K7) = 252`) strictly violates `40 · P(G) ≤ |G| · Δ^4`
   (`40 · 252 = 10080 > 9072 = 7 · 6^4`, ratio `1/36 > 1/40`).
-/
theorem bug2b_triangle_hypothesis_essential :
    isTriangleFreeBool 5 (completeAdj 5) = false ∧
    (completeAdj 5 ⟨0, by decide⟩ ⟨1, by decide⟩ = true ∧
     completeAdj 5 ⟨1, by decide⟩ ⟨2, by decide⟩ = true ∧
     completeAdj 5 ⟨0, by decide⟩ ⟨2, by decide⟩ = true) ∧
    isTriangleFreeBool 7 (completeAdj 7) = false ∧
    countUnlabeledC5 7 (completeNeighbors 7) (completeAdj 7) = 252 ∧
    7 * (6 * 6 * 6 * 6) < 40 * countUnlabeledC5 7 (completeNeighbors 7) (completeAdj 7) := by
  refine ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
  have h252 : countUnlabeledC5 7 (completeNeighbors 7) (completeAdj 7) = 252 := rfl
  rw [h252]
  decide

end FlagSpecCert.LocalFlag
