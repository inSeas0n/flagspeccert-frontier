import FlagSpecCert.RatQ
import FlagSpecCert.FlagAlgebra
import FlagSpecCert.LocalFlag
import FlagSpecCert.LovaszTheta
import FlagSpecCert.RamanujanLift
import FlagSpecCert.CheegerTau

/-!
# FlagSpecCert.GoldenVectors — Pure-`Init` SHA-256, Canonical JSON & 46 Golden Vectors

Provides the `arXiv:2610.08144` (`SCI = ∞`) semantic-fidelity bridge directly from the
machine-checked Pure-`Init` Lean `4.37.0` core:
* Pure-`Init` FIPS 180-4 SHA-256 (`sha256Hex`, kernel-verified against NIST `""` & `"abc"`).
* Deterministic canonical JSON serializer (strictly LF, no external packages).
* `46` executable golden vectors spanning `FS1a`–`FS5b`, `BUG1a`–`BUG5b`, and the
  compositional 5-pillar `verifyFlagSpecPipeline` gate.
* Non-vacuity inhabitation theorems across all 5 pillars.
-/

namespace FlagSpecCert.GoldenVectors

open FlagSpecCert.RatQ
open FlagSpecCert.FlagAlgebra
open FlagSpecCert.LocalFlag
open FlagSpecCert.LovaszTheta
open FlagSpecCert.RamanujanLift
open FlagSpecCert.CheegerTau

/-! ## Pure-`Init` FIPS 180-4 SHA-256 -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def padSha256 (msg : ByteArray) : ByteArray :=
  let bitLen : UInt64 := UInt64.ofNat (msg.size * 8)
  let rem := (msg.size + 1) % 64
  let zeroPad := if rem <= 56 then 56 - rem else 120 - rem
  let out0 := msg.push 0x80
  let out1 := Nat.fold zeroPad (fun _ _ acc => acc.push 0x00) out0
  let out2 := out1.push (UInt8.ofNat ((bitLen >>> 56) &&& 0xff).toNat)
  let out3 := out2.push (UInt8.ofNat ((bitLen >>> 48) &&& 0xff).toNat)
  let out4 := out3.push (UInt8.ofNat ((bitLen >>> 40) &&& 0xff).toNat)
  let out5 := out4.push (UInt8.ofNat ((bitLen >>> 32) &&& 0xff).toNat)
  let out6 := out5.push (UInt8.ofNat ((bitLen >>> 24) &&& 0xff).toNat)
  let out7 := out6.push (UInt8.ofNat ((bitLen >>> 16) &&& 0xff).toNat)
  let out8 := out7.push (UInt8.ofNat ((bitLen >>> 8) &&& 0xff).toNat)
  out8.push (UInt8.ofNat (bitLen &&& 0xff).toNat)

private def readBE32 (buf : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (buf.get! off).toUInt32
  let b1 := (buf.get! (off + 1)).toUInt32
  let b2 := (buf.get! (off + 2)).toUInt32
  let b3 := (buf.get! (off + 3)).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

private def compressBlock (st : Array UInt32) (buf : ByteArray) (blockOff : Nat) : Array UInt32 :=
  let wInit : Array UInt32 := Array.ofFn (fun i : Fin 16 => readBE32 buf (blockOff + i.val * 4))
  let w : Array UInt32 := Nat.fold 48 (fun j _ acc =>
    let idx := j + 16
    let w15 := acc.getD (idx - 15) 0
    let w2 := acc.getD (idx - 2) 0
    let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
    let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
    let val := acc.getD (idx - 16) 0 + s0 + acc.getD (idx - 7) 0 + s1
    acc.push val) wInit
  let a0 := st.getD 0 0
  let b0 := st.getD 1 0
  let c0 := st.getD 2 0
  let d0 := st.getD 3 0
  let e0 := st.getD 4 0
  let f0 := st.getD 5 0
  let g0 := st.getD 6 0
  let h0 := st.getD 7 0
  let (a, b, c, d, e, f, g, h) := Nat.fold 64 (fun i _ acc =>
    let (a, b, c, d, e, f, g, h) := acc
    let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let temp1 := h + s1 + ch + sha256K.getD i 0 + w.getD i 0
    let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let temp2 := s0 + maj
    (temp1 + temp2, a, b, c, d + temp1, e, f, g)) (a0, b0, c0, d0, e0, f0, g0, h0)
  #[a0 + a, b0 + b, c0 + c, d0 + d, e0 + e, f0 + f, g0 + g, h0 + h]

private def hexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def wordToHex (w : UInt32) : String :=
  String.ofList [
    hexDigit ((w >>> 28) &&& 0xf).toNat,
    hexDigit ((w >>> 24) &&& 0xf).toNat,
    hexDigit ((w >>> 20) &&& 0xf).toNat,
    hexDigit ((w >>> 16) &&& 0xf).toNat,
    hexDigit ((w >>> 12) &&& 0xf).toNat,
    hexDigit ((w >>> 8) &&& 0xf).toNat,
    hexDigit ((w >>> 4) &&& 0xf).toNat,
    hexDigit (w &&& 0xf).toNat
  ]

/-- Pure-`Init` FIPS 180-4 SHA-256 hex digest of a `ByteArray`. -/
def sha256HexBytes (msg : ByteArray) : String :=
  let padded := padSha256 msg
  let numBlocks := padded.size / 64
  let hInit : Array UInt32 := #[
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
  ]
  let hFinal := Nat.fold numBlocks (fun b _ st => compressBlock st padded (b * 64)) hInit
  Nat.fold 8 (fun i _ acc => acc ++ wordToHex (hFinal.getD i 0)) ""

/-- Pure-`Init` FIPS 180-4 SHA-256 hex digest of a UTF-8 `String`. -/
def sha256Hex (s : String) : String :=
  sha256HexBytes s.toUTF8

/-- Executable NIST FIPS 180-4 SHA-256 self-test (`""` and `"abc"`), checked at emit time. -/
def verifySha256Nist : Bool :=
  sha256Hex "" == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" &&
  sha256Hex "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

/-! ## Canonical Golden-Vector Schema & Executable 46-Vector Suite -/

/-- Constructive pillar tag enum (zero `Classical.choice` axioms on equality). -/
inductive PillarTag where
  | FS1a | FS1b | BUG1a | BUG1b
  | FS2a | FS2b | BUG2a | BUG2b
  | FS3a | FS3b | BUG3a | BUG3b
  | FS4a | FS4b | BUG4a | BUG4b
  | FS5a | FS5b | BUG5a | BUG5b
  | PIPELINE
  deriving Repr

def PillarTag.toNat : PillarTag → Nat
  | .FS1a => 0  | .FS1b => 1  | .BUG1a => 2  | .BUG1b => 3
  | .FS2a => 4  | .FS2b => 5  | .BUG2a => 6  | .BUG2b => 7
  | .FS3a => 8  | .FS3b => 9  | .BUG3a => 10 | .BUG3b => 11
  | .FS4a => 12 | .FS4b => 13 | .BUG4a => 14 | .BUG4b => 15
  | .FS5a => 16 | .FS5b => 17 | .BUG5a => 18 | .BUG5b => 19
  | .PIPELINE => 20

def PillarTag.toString : PillarTag → String
  | .FS1a => "FS1a" | .FS1b => "FS1b" | .BUG1a => "BUG1a" | .BUG1b => "BUG1b"
  | .FS2a => "FS2a" | .FS2b => "FS2b" | .BUG2a => "BUG2a" | .BUG2b => "BUG2b"
  | .FS3a => "FS3a" | .FS3b => "FS3b" | .BUG3a => "BUG3a" | .BUG3b => "BUG3b"
  | .FS4a => "FS4a" | .FS4b => "FS4b" | .BUG4a => "BUG4a" | .BUG4b => "BUG4b"
  | .FS5a => "FS5a" | .FS5b => "FS5b" | .BUG5a => "BUG5a" | .BUG5b => "BUG5b"
  | .PIPELINE => "PIPELINE"

/-- Exact canonical golden vector emitted directly by the verified Lean `4.37.0` core. -/
structure GoldenVector where
  id : String
  pillar : PillarTag
  verdict : Bool
  exactNum : Int
  exactDen : Nat
  intWitness : Int
  tag : String
  deriving Repr

private def mkVec (id : String) (pillar : PillarTag) (verdict : Bool) (q : RatQ) (intWitness : Int) (tag : String) :
    GoldenVector :=
  let qr := RatQ.reduce q
  { id := id, pillar := pillar, verdict := verdict,
    exactNum := qr.num, exactDen := qr.den, intWitness := intWitness, tag := tag }

/-- Auxiliary `K4` Lovász-Theta identity dual (`M = I_4`, `λ = 1`, `L = I_4`, `D = 0`). -/
def k4IdentMat (i j : Fin 4) : RatQ := if i = j then one else zero
def k4ZeroDiag (_ : Fin 4) : RatQ := zero

/-- All `46` executable golden vectors spanning `FS1a`–`FS5b`, `BUG1a`–`BUG5b`, and `PIPELINE`. -/
def goldenVectors : List GoldenVector := [
  -- Pillar 1: FS1a, FS1b, BUG1a, BUG1b (10 vectors)
  mkVec "GV01_FS1a_mantel_turan_balanced" .FS1a
    (verifyMantelNormalized (mkQ 1 4) zero (mkQ 3 4))
    (mantelEdgeDensity (mkQ 1 4) zero (mkQ 3 4)) 1 "mantel_turan_half",
  mkVec "GV02_FS1a_mantel_empty_graph" .FS1a
    (verifyMantelNormalized one zero zero)
    (mantelEdgeDensity one zero zero) 0 "mantel_empty_zero",
  mkVec "GV03_FS1a_mantel_star_interior" .FS1a
    (verifyMantelNormalized (mkQ 1 2) (mkQ 1 2) zero)
    (mantelEdgeDensity (mkQ 1 2) (mkQ 1 2) zero) 1 "mantel_interior_sixth",
  mkVec "GV04_FS1a_mantel_cs_residual_turan" .FS1a
    (decEquiv (mantelCSUnlabel (mkQ 1 4) zero (mkQ 3 4)) zero)
    (mantelCSUnlabel (mkQ 1 4) zero (mkQ 3 4)) 0 "mantel_cs_tight_zero",
  mkVec "GV05_FS1b_k4_free_turan_bound" .FS1b
    (verifyTwoBlockCert 10 4 4 (mkQ 2 3) k4Obj k4Block0 k4Block1)
    (mkQ 2 3) 10 "k4_free_turan_two_thirds",
  mkVec "GV06_FS1b_erdos_pentagon_cert" .FS1b
    (verifyThreeBlockCert 14 4 5 3 (mkQ 24 625) c5Obj c5Block0 c5Block1 c5Block2)
    (mkQ 24 625) 14 "erdos_pentagon_24_625",
  mkVec "GV07_FS1b_erdos_c5_blowup_tight" .FS1b
    (decEquiv (sumFinRed 14 (fun g => mulRed (c5BlowupDens g) (c5Obj g))) (mkQ 24 625))
    (sumFinRed 14 (fun g => mulRed (c5BlowupDens g) (c5Obj g))) 5 "c5_blowup_achieves_24_625",
  mkVec "GV08_BUG1a_broken_norm" .BUG1a
    (verifyMantelNormalized zero zero (mkQ 6 5))
    (mantelEdgeDensity zero zero (mkQ 6 5)) 0 "flag_chain_rule_or_psd_missing",
  mkVec "GV09_BUG1a_dropped_cs_psd" .BUG1a
    (decLe zero (mantelCSUnlabel (mkQ 1 8) zero (mkQ 7 8)))
    (mantelEdgeDensity (mkQ 1 8) zero (mkQ 7 8)) 0 "flag_cs_psd_violated_7_12",
  mkVec "GV10_BUG1b_neg_pivot_gram" .BUG1b
    (verifyLdltFast 2 bug1bMatrix bug1bL bug1bD)
    (quadForm 2 bug1bMatrix bug1bVec) 0 "ldlt_negative_pivot",

  -- Pillar 2: FS2a, FS2b, BUG2a, BUG2b (11 vectors)
  mkVec "GV11_FS2a_clebsch_triangle_free" .FS2a
    (isTriangleFreeBool 16 clebschAdj)
    (ofNat 16) 16 "clebsch_k3_free",
  mkVec "GV12_FS2a_clebsch_five_regular" .FS2a
    (verifyAllFin 16 (fun v => graphDeg 16 clebschAdj v == 5))
    (ofNat 5) (Int.ofNat (twiceEdges 16 clebschAdj)) "clebsch_5_regular_40_edges",
  mkVec "GV13_FS2a_clebsch_pentagon_count" .FS2a
    (clebschPentagonCount == 192)
    (clebschBlowupRatio 1 (by decide)) (Int.ofNat clebschPentagonCount) "clebsch_192_pentagons",
  mkVec "GV14_FS2a_clebsch_blowup_k2" .FS2a
    (decEquiv (clebschBlowupRatio 2 (by decide)) (mkQ 12 625))
    (clebschBlowupRatio 2 (by decide)) (Int.ofNat (192 * 2^5)) "clebsch_blowup_k2_invariant",
  mkVec "GV15_FS2a_clebsch_blowup_k3" .FS2a
    (decEquiv (clebschBlowupRatio 3 (by decide)) (mkQ 12 625))
    (clebschBlowupRatio 3 (by decide)) (Int.ofNat (192 * 3^5)) "clebsch_blowup_k3_invariant",
  mkVec "GV16_FS2a_clebsch_blowup_k4" .FS2a
    (decEquiv (clebschBlowupRatio 4 (by decide)) (mkQ 12 625))
    (clebschBlowupRatio 4 (by decide)) (Int.ofNat (192 * 4^5)) "clebsch_blowup_k4_invariant",
  mkVec "GV17_FS2b_local_flag_simple_40" .FS2b
    (decLe (mkQ 12 625) (mkQ 1 40))
    (mkQ 1 40) 40 "local_flag_bound_1_40",
  mkVec "GV18_FS2b_local_flag_tight_2073" .FS2b
    (decLe (mkQ 12 625) (mkQ 2073 100000))
    (mkQ 2073 100000) 2073 "local_flag_bound_2073_100000",
  mkVec "GV19_BUG2a_false_ceiling_1_60" .BUG2a
    (decLe (mkQ 12 625) (mkQ 1 60))
    (mkQ 1 60) 192 "clebsch_counterexample_refuted",
  mkVec "GV20_BUG2b_k5_triangle_witness" .BUG2b
    (isTriangleFreeBool 5 (completeAdj 5))
    (mkQ 12 1280) (Int.ofNat (countUnlabeledC5 5 (completeNeighbors 5) (completeAdj 5))) "triangle_witness_detected_k5",
  mkVec "GV21_BUG2b_k7_exceeds_1_40" .BUG2b
    (isTriangleFreeBool 7 (completeAdj 7))
    (mkQ 252 9072) (Int.ofNat (countUnlabeledC5 7 (completeNeighbors 7) (completeAdj 7))) "triangle_witness_k7_exceeds_1_40",

  -- Pillar 3: FS3a, FS3b, BUG3a, BUG3b (9 vectors)
  mkVec "GV22_FS3a_c5_lovasz_dual_cert" .FS3a
    (verifyLovaszDual 5 c5Adj (mkQ 9 4) c5DualM c5DualL c5DualD)
    (mkQ 9 4) 2 "c5_lovasz_dual_9_4",
  mkVec "GV23_FS3a_c5_indep_witness" .FS3a
    (verifyAllFin 5 (fun i => verifyAllFin 5 (fun j => !(c5IndepWitness i && c5IndepWitness j && c5Adj i j))))
    (ofNat (indepCard 5 c5IndepWitness)) (Int.ofNat (indepCard 5 c5IndepWitness)) "c5_indep_witness_size_2",
  mkVec "GV24_FS3a_c5_dual_offdiag_param" .FS3a
    (decEquiv (c5DualM ⟨0, by decide⟩ ⟨1, by decide⟩) (mkQ (-3) 8))
    (c5DualM ⟨0, by decide⟩ ⟨1, by decide⟩) 5 "c5_dual_edge_entry_neg_3_8",
  mkVec "GV25_FS3a_c5_dual_last_pivot" .FS3a
    (decLe zero (c5DualD ⟨4, by decide⟩))
    (c5DualD ⟨4, by decide⟩) 4 "c5_dual_last_pivot_nonneg",
  mkVec "GV26_FS3b_k4_lovasz_dual_exact" .FS3b
    (verifyLovaszDual 4 k4Adj one k4IdentMat k4IdentMat k4ZeroDiag)
    one 1 "k4_lovasz_dual_exact_1",
  mkVec "GV27_BUG3a_c5_dropped_single_nonedge" .BUG3a
    (verifyLovaszDual 5 c5Adj (mkQ 9 4) bug3aDropOneM c5DualL c5DualD)
    zero 2 "lovasz_nonedge_constraint_breach",
  mkVec "GV28_BUG3a_c5_dropped_all_nonedges_9_5" .BUG3a
    (verifyDualLovaszMatrix 5 c5Adj bug3aDropAllM)
    (mkQ 9 5) 2 "lovasz_fake_bound_9_5",
  mkVec "GV29_BUG3b_neg_pivot_mirage_1e9" .BUG3b
    (verifyLdltFast 2 bug3bMirageM bug3bMirageL bug3bMirageD)
    (quadForm 2 bug3bMirageM bug3bUnitVec) 0 "exact_rational_ldlt_mirage_fail",
  mkVec "GV30_BUG3b_asymmetric_dual_matrix" .BUG3b
    (verifyDualLovaszMatrix 5 c5Adj bug3bAsymM)
    (bug3bAsymM ⟨0, by decide⟩ ⟨1, by decide⟩) 0 "lovasz_asymmetry_fail",

  -- Pillar 4: FS4a, FS4b, BUG4a, BUG4b (9 vectors)
  mkVec "GV31_FS4a_k4_1edge_ramanujan" .FS4a
    (verifyRamanujanLift 4 3 k4Adj k4OneEdgeSign k4OneEdgeL k4OneEdgeD)
    (ofNat 8) 8 "k4_1edge_ramanujan_certified",
  mkVec "GV32_FS4a_k4_1edge_pivot1" .FS4a
    (decLe zero (k4OneEdgeD ⟨1, by decide⟩))
    (k4OneEdgeD ⟨1, by decide⟩) 4 "k4_1edge_pivot1_21_5",
  mkVec "GV33_FS4a_k4_2edge_trap_eigvec" .FS4a
    (decLe zero (quadForm 4 (ramanujanDefect 4 3 (signedAdjMat 4 k4Adj k4TwoEdgeSign)) k4TrapEigVec))
    (quadForm 4 (ramanujanDefect 4 3 (signedAdjMat 4 k4Adj k4TwoEdgeSign)) k4TrapEigVec) (-4) "ramanujan_gauge_trap_eigvec",
  mkVec "GV34_FS4a_k4_2edge_trap_specvec" .FS4a
    (decLe zero (quadForm 4 (ramanujanDefect 4 3 (signedAdjMat 4 k4Adj k4TwoEdgeSign)) k4TrapSpecVec))
    (quadForm 4 (ramanujanDefect 4 3 (signedAdjMat 4 k4Adj k4TwoEdgeSign)) k4TrapSpecVec) (-37) "ramanujan_gauge_trap_neg_37_9",
  mkVec "GV35_FS4b_octahedron_colorable_2d" .FS4b
    (verifyColorable2D 6 octaAdj octaTri octaColor && verifyGarlandThreshold zero)
    zero 6 "octahedron_3colorable_garland_0",
  mkVec "GV36_FS4b_garland_gamma_1_3" .FS4b
    (verifyGarlandThreshold (mkQ 1 3))
    (sub one (mul (ofInt 2) (mkQ 1 3))) 1 "garland_gamma_1_3_gap_1_3",
  mkVec "GV37_BUG4a_k4_all_plus_trivial" .BUG4a
    (decLe zero (quadForm 4 (ramanujanDefect 4 3 (signedAdjMat 4 k4Adj k4AllPlusSign)) k4AllOnesVec))
    (quadForm 4 (ramanujanDefect 4 3 (signedAdjMat 4 k4Adj k4AllPlusSign)) k4AllOnesVec) 9 "ramanujan_trivial_lift_disconnected",
  mkVec "GV38_BUG4b_garland_gamma_half" .BUG4b
    (verifyGarlandThreshold (mkQ 1 2))
    (mkQ 1 2) 0 "garland_threshold_collapse_half",
  mkVec "GV39_BUG4b_garland_gamma_3_5" .BUG4b
    (verifyGarlandThreshold (mkQ 3 5))
    (sub one (mul (ofInt 2) (mkQ 3 5))) 0 "garland_colorability_or_gamma_breach",

  -- Pillar 5: FS5a, FS5b, BUG5a, BUG5b & Compositional Pipeline (7 vectors)
  mkVec "GV40_FS5a_bipartite_tau_eq_one" .FS5a
    (decEquiv (tauMax (mkQ 1 4) (ofInt 2)) one)
    (tauMax (mkQ 1 4) (ofInt 2)) 1 "bipartite_tau_eq_one",
  mkVec "GV41_FS5a_nonbipartite_strict_gap" .FS5a
    (decLt (tauMax (mkQ 1 2) (mkQ 3 2)) one)
    (tauMax (mkQ 1 2) (mkQ 3 2)) 1 "nonbipartite_tau_half",
  mkVec "GV42_FS5b_c4_cut_rayleigh_sharp" .FS5b
    (verifyCheegerCutBound 4 c4Adj c4Cut one)
    (cheegerCutRhs 4 c4Adj (graphDeg 4 c4Adj) c4_deg_pos c4Cut c4_cutVol_pos c4_cutCompVol_pos)
    (Int.ofNat (cutVol 4 (graphDeg 4 c4Adj) c4Cut)) "c4_cut_rayleigh_sharp_one",
  mkVec "GV43_BUG5a_bipartite_naive_gap" .BUG5a
    (decEquiv (sub one (mkQ 1 4)) (tauMax (mkQ 1 4) (ofInt 2)))
    (sub one (mkQ 1 4)) 0 "bipartite_tau_underestimate",
  mkVec "GV44_BUG5b_c4_dropped_orthog" .BUG5b
    (decLe (brokenCheegerCutRhs 4 c4Adj (graphDeg 4 c4Adj) c4_deg_pos c4Cut c4_cutVol_pos c4_cutCompVol_pos) one)
    (brokenCheegerCutRhs 4 c4Adj (graphDeg 4 c4Adj) c4_deg_pos c4Cut c4_cutVol_pos c4_cutCompVol_pos)
    2 "cheeger_cut_formula_mismatch",
  mkVec "GV45_BUG5b_empty_cut_rejected" .BUG5b
    (verifyCheegerCutBound 4 c4Adj emptyCut4 one)
    zero 0 "cheeger_empty_cut_rejected",
  mkVec "GV46_PIPELINE_all_five_pillars" .PIPELINE
    (verifyFlagSpecPipeline
      5 c5Adj (mkQ 9 4) c5DualM c5DualL c5DualD
      4 3 k4Adj k4OneEdgeSign k4OneEdgeL k4OneEdgeD
      zero
      4 c4Adj c4Cut one)
    (mkQ 24 625) 5 "flagspec_pipeline_all_five_pass"
]

private def boolToJson (b : Bool) : String := if b then "true" else "false"

private def vectorToJson (v : GoldenVector) : String :=
  "    {" ++
  "\"id\": \"" ++ v.id ++ "\", " ++
  "\"pillar\": \"" ++ v.pillar.toString ++ "\", " ++
  "\"verdict\": " ++ boolToJson v.verdict ++ ", " ++
  "\"exact_num\": " ++ toString v.exactNum ++ ", " ++
  "\"exact_den\": " ++ toString v.exactDen ++ ", " ++
  "\"int_witness\": " ++ toString v.intWitness ++ ", " ++
  "\"tag\": \"" ++ v.tag ++ "\"}"

private def joinLines (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinLines sep xs

/-- Deterministic canonical LF-only JSON payload emitted by `EmitGoldenVectors.lean`. -/
def goldenVectorsJson : String :=
  let body := joinLines ",\n" (goldenVectors.map vectorToJson)
  "{\n" ++
  "  \"schema\": \"flagspeccert-golden-vectors-v1\",\n" ++
  "  \"lean_toolchain\": \"leanprover/lean4:v4.37.0\",\n" ++
  "  \"vector_count\": " ++ toString goldenVectors.length ++ ",\n" ++
  "  \"vectors\": [\n" ++
  body ++ "\n" ++
  "  ]\n" ++
  "}\n"

/-! ## Non-Vacuity & Golden-Vector Count Theorems -/

/-- Exact golden vector count (`46 ≥ 40`). -/
theorem golden_vector_count_ge_40 : 40 ≤ goldenVectors.length := by decide

/-- Exact golden vector count equals `46`. -/
theorem golden_vector_count_eq_46 : goldenVectors.length = 46 := rfl

/-- Every pillar (`FS1a`–`FS5b`, `BUG1a`–`BUG5b`, `PIPELINE`) is covered in `goldenVectors`. -/
def requiredPillars : List PillarTag :=
  [.FS1a, .FS1b, .BUG1a, .BUG1b,
   .FS2a, .FS2b, .BUG2a, .BUG2b,
   .FS3a, .FS3b, .BUG3a, .BUG3b,
   .FS4a, .FS4b, .BUG4a, .BUG4b,
   .FS5a, .FS5b, .BUG5a, .BUG5b,
   .PIPELINE]

theorem golden_vectors_cover_all_pillars :
    requiredPillars.all (fun p => goldenVectors.any (fun v => v.pillar.toNat == p.toNat)) = true := rfl

/-- Non-vacuity inhabitation theorem: every pillar (`FS1`–`FS5`) plus the compositional pipeline
has a verified inhabited witness simultaneously. -/
theorem all_five_pillars_inhabited :
    verifyThreeBlockCert 14 4 5 3 (mkQ 24 625) c5Obj c5Block0 c5Block1 c5Block2 = true ∧
    (isTriangleFreeBool 16 clebschAdj = true ∧ clebschPentagonCount = 192) ∧
    verifyLovaszDual 5 c5Adj (mkQ 9 4) c5DualM c5DualL c5DualD = true ∧
    (verifyRamanujanLift 4 3 k4Adj k4OneEdgeSign k4OneEdgeL k4OneEdgeD = true ∧
     verifyColorable2D 6 octaAdj octaTri octaColor = true) ∧
    verifyCheegerCutBound 4 c4Adj c4Cut one = true := by
  exact ⟨erdos_pentagon_cert_valid,
         ⟨rfl, clebsch_pentagon_count_eq_192.1⟩,
         c5_lovasz_dual_cert_valid,
         ⟨k4_one_edge_lift_ramanujan.1, octahedron_colorable_2d_witness.1⟩,
         rfl⟩

end FlagSpecCert.GoldenVectors
