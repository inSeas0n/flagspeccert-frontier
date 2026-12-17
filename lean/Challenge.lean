import FlagSpecCert

/-!
# FlagSpecCert v1.0.0 — Day-0 Palomar Challenge & Axiom Contract

Transparent `rfl` unfoldings of core semantic definitions plus `26` headline theorem
restatements spanning exact rational `LDL^T` PSD soundness (`RatQ`) and all five pillars
(`FS1`–`FS5`, `BUG1`–`BUG5`, compositional `verifyFlagSpecPipeline_sound`, and non-vacuity
`all_five_pillars_inhabited`).

Every guarded `#print axioms` block restricts dependencies strictly to a subset of
`{propext, Quot.sound}` — ZERO `Classical.choice`, `sorryAx`, `native_decide`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, `bv_decide`, or `grind`.
-/

open FlagSpecCert
open FlagSpecCert.RatQ
open FlagSpecCert.FlagAlgebra
open FlagSpecCert.LocalFlag
open FlagSpecCert.LovaszTheta
open FlagSpecCert.RamanujanLift
open FlagSpecCert.CheegerTau
open FlagSpecCert.GoldenVectors

/-! ## Section 1: Transparent `rfl` Semantic Unfoldings -/

example (a b : RatQ) :
    RatQ.equiv a b = (a.num * (b.den : Int) = b.num * (a.den : Int)) := rfl

example (a b : RatQ) :
    RatQ.le a b = (a.num * (b.den : Int) ≤ b.num * (a.den : Int)) := rfl

example (n : Nat) (M : Fin n → Fin n → RatQ) (x : Fin n → RatQ) :
    RatQ.quadForm n M x =
      sumFin n (fun i => sumFin n (fun j => mul (x i) (mul (M i j) (x j)))) := rfl

example (n : Nat) (L : Fin n → Fin n → RatQ) (D : Fin n → RatQ) (i j : Fin n) :
    RatQ.ldltMat n L D i j =
      sumFin n (fun k => mul (L i k) (mul (D k) (L j k))) := rfl

example (p0 p1 p2 : RatQ) :
    FlagAlgebra.mantelEdgeDensity p0 p1 p2 =
      add (mul (FlagAlgebra.mkQ 0 1) p0)
          (add (mul (FlagAlgebra.mkQ 1 3) p1) (mul (FlagAlgebra.mkQ 2 3) p2)) := rfl

example (u v : Fin 16) :
    LocalFlag.clebschAdj u v = LocalFlag.clebschGenMask (LocalFlag.xor4 u.val v.val) := rfl

example (n : Nat) (adj : Fin n → Fin n → Bool) (M : Fin n → Fin n → RatQ) :
    LovaszTheta.IsDualLovaszMatrix n adj M =
      ((∀ i j : Fin n, equiv (M i j) (M j i)) ∧
       (∀ i j : Fin n, adj i j = false → equiv (M i j) one)) := rfl

example (n d : Nat) (A : Fin n → Fin n → RatQ) (i j : Fin n) :
    RamanujanLift.ramanujanDefect n d A i j =
      sub (scalIdent n (ofNat (4 * (d - 1))) i j) (RamanujanLift.matSq n A i j) := rfl

example (lam2 lamN : RatQ) :
    CheegerTau.tauMax lam2 lamN =
      (if decLe (sub one lam2) (sub lamN one) then sub lamN one else sub one lam2) := rfl

/-! ## Section 2: Core `RatQ` Exact `LDL^T` Soundness -/

example (n : Nat) (L : Fin n → Fin n → RatQ) (D : Fin n → RatQ)
    (hD : ∀ k : Fin n, le zero (D k)) (x : Fin n → RatQ) :
    le zero (quadForm n (ldltMat n L D) x) :=
  FlagSpecCert.RatQ.ldlt_quad_nonneg n L D hD x

/--
info: 'FlagSpecCert.RatQ.ldlt_quad_nonneg' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.RatQ.ldlt_quad_nonneg

example (n : Nat) (M L : Fin n → Fin n → RatQ) (D : Fin n → RatQ)
    (h : verifyLdltFast n M L D = true) :
    ∀ x : Fin n → RatQ, le zero (quadForm n M x) :=
  FlagSpecCert.RatQ.verifyLdltFast_sound n M L D h

/--
info: 'FlagSpecCert.RatQ.verifyLdltFast_sound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.RatQ.verifyLdltFast_sound

/-! ## Section 3: Pillar 1 — Flag Algebras (`FS1a`, `FS1b`, `BUG1a`, `BUG1b`) -/

example (p0 p1 p2 : RatQ) (hnorm : equiv (add (add p0 p1) p2) one) :
    equiv (sub (FlagAlgebra.mkQ 1 2) (mantelEdgeDensity p0 p1 p2))
          (add (mul (FlagAlgebra.mkQ 1 2) (mantelCSUnlabel p0 p1 p2))
               (mul (FlagAlgebra.mkQ 1 3) p1)) :=
  FlagSpecCert.FlagAlgebra.mantel_chain_rule_identity p0 p1 p2 hnorm

/--
info: 'FlagSpecCert.FlagAlgebra.mantel_chain_rule_identity' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.FlagAlgebra.mantel_chain_rule_identity

example (p0 p1 p2 : RatQ)
    (hnorm : equiv (add (add p0 p1) p2) one)
    (hp1 : le zero p1)
    (hcs : le zero (mantelCSUnlabel p0 p1 p2)) :
    le (mantelEdgeDensity p0 p1 p2) (FlagAlgebra.mkQ 1 2) :=
  FlagSpecCert.FlagAlgebra.mantel_cs_psd_bound p0 p1 p2 hnorm hp1 hcs

/--
info: 'FlagSpecCert.FlagAlgebra.mantel_cs_psd_bound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.FlagAlgebra.mantel_cs_psd_bound

example (n : Nat) (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u)
    (htf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false) :
    2 * twiceEdges n adj ≤ n * n :=
  FlagSpecCert.FlagAlgebra.mantel_finite_graph_bound n adj hsym htf

/--
info: 'FlagSpecCert.FlagAlgebra.mantel_finite_graph_bound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.FlagAlgebra.mantel_finite_graph_bound

example (phi : Fin 10 → RatQ)
    (hhom : FlagHomValid 10 phi)
    (hcs0 : FlagBlockCS 10 4 k4Block0 phi) (hcs1 : FlagBlockCS 10 4 k4Block1 phi) :
    le (sumFin 10 (fun g => mul (phi g) (k4Obj g))) (FlagAlgebra.mkQ 2 3) :=
  FlagSpecCert.FlagAlgebra.k4_free_turan_bound phi hhom hcs0 hcs1

/--
info: 'FlagSpecCert.FlagAlgebra.k4_free_turan_bound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.FlagAlgebra.k4_free_turan_bound

example (phi : Fin 14 → RatQ)
    (hhom : FlagHomValid 14 phi)
    (hcs0 : FlagBlockCS 14 4 c5Block0 phi)
    (hcs1 : FlagBlockCS 14 5 c5Block1 phi)
    (hcs2 : FlagBlockCS 14 3 c5Block2 phi) :
    le (sumFin 14 (fun g => mul (phi g) (c5Obj g))) (FlagAlgebra.mkQ 24 625) :=
  FlagSpecCert.FlagAlgebra.erdos_pentagon_bound phi hhom hcs0 hcs1 hcs2

/--
info: 'FlagSpecCert.FlagAlgebra.erdos_pentagon_bound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.FlagAlgebra.erdos_pentagon_bound

example :
    verifyMantelNormalized zero zero (FlagAlgebra.mkQ 6 5) = false ∧
    lt (FlagAlgebra.mkQ 1 2) (mantelEdgeDensity zero zero (FlagAlgebra.mkQ 6 5)) :=
  FlagSpecCert.FlagAlgebra.bug1a_broken_norm_refuted

/--
info: 'FlagSpecCert.FlagAlgebra.bug1a_broken_norm_refuted' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.FlagAlgebra.bug1a_broken_norm_refuted

example :
    verifyLdltFast 2 bug1bMatrix bug1bL bug1bD = false ∧
    lt (quadForm 2 bug1bMatrix bug1bVec) zero :=
  FlagSpecCert.FlagAlgebra.bug1b_neg_pivot_refuted

/--
info: 'FlagSpecCert.FlagAlgebra.bug1b_neg_pivot_refuted' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.FlagAlgebra.bug1b_neg_pivot_refuted

/-! ## Section 4: Pillar 2 — Local Flag Algebras & Clebsch Tightness (`FS2a`, `FS2b`, `BUG2a`, `BUG2b`) -/

example :
    ∀ u v w : Fin 16, clebschAdj u v = true → clebschAdj v w = true → clebschAdj u w = false :=
  FlagSpecCert.LocalFlag.clebsch_triangle_free

/--
info: 'FlagSpecCert.LocalFlag.clebsch_triangle_free' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.LocalFlag.clebsch_triangle_free

example :
    clebschPentagonCount = 192 ∧
    sumNat 16 (fun u => countRootedC5 16 clebschNeighbors clebschAdj u) = 5 * clebschPentagonCount :=
  FlagSpecCert.LocalFlag.clebsch_pentagon_count_eq_192

/--
info: 'FlagSpecCert.LocalFlag.clebsch_pentagon_count_eq_192' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.LocalFlag.clebsch_pentagon_count_eq_192

example (k : Nat) (hk : 0 < k) :
    equiv (clebschBlowupRatio k hk) (FlagAlgebra.mkQ 12 625) :=
  FlagSpecCert.LocalFlag.clebsch_blowup_ratio_invariant k hk

/--
info: 'FlagSpecCert.LocalFlag.clebsch_blowup_ratio_invariant' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.LocalFlag.clebsch_blowup_ratio_invariant

example (n P delta num den : Nat) (rootedP : Fin n → Nat)
    (hdouble : sumNat n rootedP = 5 * P)
    (hlocal : ∀ v : Fin n, den * rootedP v ≤ num * (delta * delta * delta * delta)) :
    (5 * den) * P ≤ num * (n * (delta * delta * delta * delta)) :=
  FlagSpecCert.LocalFlag.local_flag_density_implies_global_bound n P delta num den rootedP hdouble hlocal

/--
info: 'FlagSpecCert.LocalFlag.local_flag_density_implies_global_bound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.LocalFlag.local_flag_density_implies_global_bound

example :
    lt (FlagAlgebra.mkQ 1 60) (clebschBlowupRatio 1 (by decide)) ∧
    16 * (5 * 5 * 5 * 5) < 60 * clebschPentagonCount :=
  FlagSpecCert.LocalFlag.bug2a_false_bound_1_60_refuted

/--
info: 'FlagSpecCert.LocalFlag.bug2a_false_bound_1_60_refuted' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.LocalFlag.bug2a_false_bound_1_60_refuted

/-! ## Section 5: Pillar 3 — Exact Rational Lovász-Theta Dual SDPs (`FS3a`, `FS3b`, `BUG3a`, `BUG3b`) -/

example (n : Nat) (adj : Fin n → Fin n → Bool) (lam : RatQ)
    (M L : Fin n → Fin n → RatQ) (D : Fin n → RatQ)
    (hcert : verifyLovaszDual n adj lam M L D = true)
    (S : Fin n → Bool) (hS : IsIndepSet n adj S) :
    le (ofNat (indepCard n S)) lam :=
  FlagSpecCert.LovaszTheta.dual_lovasz_certifies_indep_set n adj lam M L D hcert S hS

/--
info: 'FlagSpecCert.LovaszTheta.dual_lovasz_certifies_indep_set' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.LovaszTheta.dual_lovasz_certifies_indep_set

example (n : Nat) (adj : Fin n → Fin n → Bool) (lam : RatQ)
    (M L X LX : Fin n → Fin n → RatQ) (D DX : Fin n → RatQ)
    (hcert : verifyLovaszDual n adj lam M L D = true)
    (hprimal : IsPrimalLovaszMatrix n adj X LX DX) :
    le (frobInner n (fun _ _ => one) X) lam :=
  FlagSpecCert.LovaszTheta.lovasz_weak_duality n adj lam M L X LX D DX hcert hprimal

/--
info: 'FlagSpecCert.LovaszTheta.lovasz_weak_duality' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.LovaszTheta.lovasz_weak_duality

example (S : Fin 5 → Bool) (hS : IsIndepSet 5 c5Adj S) :
    indepCard 5 S ≤ 2 :=
  FlagSpecCert.LovaszTheta.alpha_c5_le_two S hS

/--
info: 'FlagSpecCert.LovaszTheta.alpha_c5_le_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.LovaszTheta.alpha_c5_le_two

example :
    verifyDualLovaszMatrix 5 c5Adj bug3aDropOneM = false ∧
    verifyDualLovaszMatrix 5 c5Adj bug3aDropAllM = false ∧
    verifyLdltFast 5 (fun i j => sub (scalIdent 5 (FlagAlgebra.mkQ 9 5) i j) (bug3aDropAllM i j))
      bug3aIdentL bug3aDropAllD = true ∧
    lt (FlagAlgebra.mkQ 9 5) (ofNat (indepCard 5 c5IndepWitness)) :=
  FlagSpecCert.LovaszTheta.bug3a_dropped_nonedge_refuted

/--
info: 'FlagSpecCert.LovaszTheta.bug3a_dropped_nonedge_refuted' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.LovaszTheta.bug3a_dropped_nonedge_refuted

/-! ## Section 6: Pillar 4 — Bilu-Linial Ramanujan 2-Lifts & Garland Links (`FS4a`, `FS4b`, `BUG4a`, `BUG4b`) -/

example (n : Nat) (adj sign : Fin n → Fin n → Bool) (x y : Fin n → RatQ) :
    (∀ i : Fin n,
      equiv ((liftMatVec n adj sign x x).1 i) (matVec n (baseAdjMat n adj) x i) ∧
      equiv ((liftMatVec n adj sign x x).2 i) (matVec n (baseAdjMat n adj) x i)) ∧
    (∀ i : Fin n,
      equiv ((liftMatVec n adj sign y (fun j => neg (y j))).1 i) (matVec n (signedAdjMat n adj sign) y i) ∧
      equiv ((liftMatVec n adj sign y (fun j => neg (y j))).2 i) (neg (matVec n (signedAdjMat n adj sign) y i))) :=
  FlagSpecCert.RamanujanLift.h2_block_diag_2lift n adj sign x y

/--
info: 'FlagSpecCert.RamanujanLift.h2_block_diag_2lift' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.RamanujanLift.h2_block_diag_2lift

example (n d : Nat) (adj sign : Fin n → Fin n → Bool)
    (L : Fin n → Fin n → RatQ) (D : Fin n → RatQ)
    (hcert : verifyRamanujanLift n d adj sign L D = true) (x : Fin n → RatQ) :
    le (normSq n (matVec n (signedAdjMat n adj sign) x))
       (mul (ofNat (4 * (d - 1))) (normSq n x)) :=
  FlagSpecCert.RamanujanLift.ramanujan_psd_cert_bound n d adj sign L D hcert x

/--
info: 'FlagSpecCert.RamanujanLift.ramanujan_psd_cert_bound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.RamanujanLift.ramanujan_psd_cert_bound

example :
    verifyRamanujanLift 4 3 k4Adj k4OneEdgeSign k4OneEdgeL k4OneEdgeD = true ∧
    ∀ x : Fin 4 → RatQ,
      le (normSq 4 (matVec 4 (signedAdjMat 4 k4Adj k4OneEdgeSign) x))
         (mul (ofNat 8) (normSq 4 x)) :=
  FlagSpecCert.RamanujanLift.k4_one_edge_lift_ramanujan

/--
info: 'FlagSpecCert.RamanujanLift.k4_one_edge_lift_ramanujan' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.RamanujanLift.k4_one_edge_lift_ramanujan

example :
    (∀ i j : Fin 4, equiv (switchMat 4 k4TrapGauge (signedAdjMat 4 k4Adj k4TwoEdgeSign) i j)
                          (neg (baseAdjMat 4 k4Adj i j))) ∧
    equiv (quadForm 4 (ramanujanDefect 4 3 (signedAdjMat 4 k4Adj k4TwoEdgeSign)) k4TrapEigVec) (ofInt (-4)) ∧
    equiv (quadForm 4 (ramanujanDefect 4 3 (signedAdjMat 4 k4Adj k4TwoEdgeSign)) k4TrapSpecVec) (FlagAlgebra.mkQ (-37) 9) ∧
    lt (quadForm 4 (ramanujanDefect 4 3 (signedAdjMat 4 k4Adj k4TwoEdgeSign)) k4TrapSpecVec) zero :=
  FlagSpecCert.RamanujanLift.k4_two_edge_gauge_trap_refuted

/--
info: 'FlagSpecCert.RamanujanLift.k4_two_edge_gauge_trap_refuted' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.RamanujanLift.k4_two_edge_gauge_trap_refuted

example (gamma lam2 : RatQ)
    (hgam : verifyGarlandThreshold gamma = true)
    (htrickle : le (mul (sub one gamma) lam2) gamma) :
    lt lam2 one ∧
    lt zero (sub one (mul (ofInt 2) gamma)) ∧
    le (sub one (mul (ofInt 2) gamma)) (mul (sub one gamma) (sub one lam2)) :=
  FlagSpecCert.RamanujanLift.garland_trickle_down_bound gamma lam2 hgam htrickle

/--
info: 'FlagSpecCert.RamanujanLift.garland_trickle_down_bound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.RamanujanLift.garland_trickle_down_bound

/-! ## Section 7: Pillar 5 — Second-Gap `τ`-Cheeger & Compositional Gate (`FS5a`, `FS5b`, `BUG5a`, `BUG5b`) -/

example (n : Nat) (hn : 2 ≤ n) (lam : Fin n → RatQ)
    (hlam0 : equiv (lam ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩) zero)
    (hmax : ∀ i : Fin n, le (lam i) (lam ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hn) (by decide)⟩))
    (htrace : equiv (sumFin n lam) (ofNat n)) :
    lt one (lam ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hn) (by decide)⟩) :=
  FlagSpecCert.CheegerTau.laplacian_trace_forces_ln_gt_one n hn lam hlam0 hmax htrace

/--
info: 'FlagSpecCert.CheegerTau.laplacian_trace_forces_ln_gt_one' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.CheegerTau.laplacian_trace_forces_ln_gt_one

example (lam2 lamN : RatQ) (h0 : le zero lam2) (h2 : equiv lamN (ofInt 2)) :
    equiv (tauMax lam2 lamN) one :=
  FlagSpecCert.CheegerTau.bipartite_tau_eq_one lam2 lamN h0 h2

/--
info: 'FlagSpecCert.CheegerTau.bipartite_tau_eq_one' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.CheegerTau.bipartite_tau_eq_one

example (n : Nat) (adj : Fin n → Fin n → Bool)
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
    le (cheegerCutRhs n adj (graphDeg n adj) hdeg S hS hSbar) (mul tau tau) :=
  FlagSpecCert.CheegerTau.cut_rayleigh_lower_bound n adj hsym hdeg S hS hSbar tau hspec

/--
info: 'FlagSpecCert.CheegerTau.cut_rayleigh_lower_bound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.CheegerTau.cut_rayleigh_lower_bound

example :
    cutVol 4 (graphDeg 4 c4Adj) c4Cut = 4 ∧
    cutCompVol 4 (graphDeg 4 c4Adj) c4Cut = 4 ∧
    equiv (cheegerCutRhs 4 c4Adj (graphDeg 4 c4Adj) c4_deg_pos c4Cut c4_cutVol_pos c4_cutCompVol_pos) one :=
  FlagSpecCert.CheegerTau.c4_cut_rayleigh_sharp

/--
info: 'FlagSpecCert.CheegerTau.c4_cut_rayleigh_sharp' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.CheegerTau.c4_cut_rayleigh_sharp

example
    (nTheta : Nat) (adjTheta : Fin nTheta → Fin nTheta → Bool)
    (lamTheta : RatQ) (M LTheta : Fin nTheta → Fin nTheta → RatQ) (DTheta : Fin nTheta → RatQ)
    (nRam dRam : Nat) (adjRam signRam : Fin nRam → Fin nRam → Bool)
    (LRam : Fin nRam → Fin nRam → RatQ) (DRam : Fin nRam → RatQ)
    (gammaGarland : RatQ)
    (nCh : Nat) (adjCh : Fin nCh → Fin nCh → Bool) (SCut : Fin nCh → Bool) (tauCh : RatQ)
    (h : verifyFlagSpecPipeline nTheta adjTheta lamTheta M LTheta DTheta
           nRam dRam adjRam signRam LRam DRam gammaGarland nCh adjCh SCut tauCh = true) :
    verifyThreeBlockCert 14 4 5 3 (FlagAlgebra.mkQ 24 625) c5Obj c5Block0 c5Block1 c5Block2 = true ∧
    (isTriangleFreeBool 16 clebschAdj = true ∧ le (FlagAlgebra.mkQ 12 625) (FlagAlgebra.mkQ 1 40)) ∧
    (∀ S : Fin nTheta → Bool, IsIndepSet nTheta adjTheta S → le (ofNat (indepCard nTheta S)) lamTheta) ∧
    ((∀ x : Fin nRam → RatQ,
        le (normSq nRam (matVec nRam (signedAdjMat nRam adjRam signRam) x))
           (mul (ofNat (4 * (dRam - 1))) (normSq nRam x))) ∧
     verifyGarlandThreshold gammaGarland = true) ∧
    verifyCheegerCutBound nCh adjCh SCut tauCh = true :=
  FlagSpecCert.CheegerTau.verifyFlagSpecPipeline_sound
    nTheta adjTheta lamTheta M LTheta DTheta
    nRam dRam adjRam signRam LRam DRam gammaGarland
    nCh adjCh SCut tauCh h

/--
info: 'FlagSpecCert.CheegerTau.verifyFlagSpecPipeline_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.CheegerTau.verifyFlagSpecPipeline_sound

example :
    verifyThreeBlockCert 14 4 5 3 (FlagAlgebra.mkQ 24 625) c5Obj c5Block0 c5Block1 c5Block2 = true ∧
    (isTriangleFreeBool 16 clebschAdj = true ∧ clebschPentagonCount = 192) ∧
    verifyLovaszDual 5 c5Adj (FlagAlgebra.mkQ 9 4) c5DualM c5DualL c5DualD = true ∧
    (verifyRamanujanLift 4 3 k4Adj k4OneEdgeSign k4OneEdgeL k4OneEdgeD = true ∧
     verifyColorable2D 6 octaAdj octaTri octaColor = true) ∧
    verifyCheegerCutBound 4 c4Adj c4Cut one = true :=
  FlagSpecCert.GoldenVectors.all_five_pillars_inhabited

/--
info: 'FlagSpecCert.GoldenVectors.all_five_pillars_inhabited' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FlagSpecCert.GoldenVectors.all_five_pillars_inhabited
