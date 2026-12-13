/- Unified independent native and admitted orbit-quotient statement surface. -/
module
public import AlbertGeometry.ActualU2NativeGeometry
public import Glennie.Compact.DefectAndDisplacement
public import Glennie.Compact.LocalOrbitQuotientR01
public import Glennie.Compact.LocalReconstruction
public import Glennie.Compact.NativeQ20AdapterR01
public import Glennie.Compact.NativeWordTableBasisR01
public import Glennie.Compact.NearbyOrbitsClosed
public import Glennie.Compact.OperationalPhi
public import Glennie.NativeGenerationEndpointR01
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Maps.Basic

@[expose] public section

namespace Glennie.SubmissionR03
noncomputable section
open Glennie Glennie.Compact.Affine20

def f0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
def f1 : Fin 3 := ⟨1, Nat.lt_succ_of_le (Nat.le_succ 1)⟩
def f2 : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
def b0 : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
def b1 : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩

def fullLedger (T : Triple) : Ledger54 :=
  (ledger (T f0) (T f1) (T f2),
   fun i j => inner (T f0 i) (T f1 j),
   fun j k => inner (T f1 j) (T f2 k),
   fun k i => inner (T f2 k) (T f0 i))

def framePower (p : Fin 3 → Albert) (s : Fin 2) : Albert :=
  if s = b0 then encoder p else jordan (encoder p) (encoder p)
def qSingle (T : Triple) (v : Fin 3) (s : Fin 2) : ℝ :=
  inner (framePower (T v) b0) (framePower (T v) s)
def qPair (T : Triple) (v w : Fin 3) (s t : Fin 2) : ℝ :=
  inner (framePower (T v) s) (framePower (T w) t)
def qTriple (T : Triple) (s t u : Fin 2) : ℝ :=
  trace (jordan (jordan (framePower (T f0) s) (framePower (T f1) t))
    (framePower (T f2) u))
def q26 (T : Triple) : Fin 26 → ℝ := ![
  qSingle T f0 b0, qSingle T f0 b1, qSingle T f1 b0, qSingle T f1 b1,
  qSingle T f2 b0, qSingle T f2 b1,
  qPair T f0 f1 b0 b0, qPair T f0 f1 b0 b1,
  qPair T f0 f1 b1 b0, qPair T f0 f1 b1 b1,
  qPair T f1 f2 b0 b0, qPair T f1 f2 b0 b1,
  qPair T f1 f2 b1 b0, qPair T f1 f2 b1 b1,
  qPair T f2 f0 b0 b0, qPair T f2 f0 b0 b1,
  qPair T f2 f0 b1 b0, qPair T f2 f0 b1 b1,
  qTriple T b0 b0 b0, qTriple T b0 b0 b1,
  qTriple T b0 b1 b0, qTriple T b0 b1 b1,
  qTriple T b1 b0 b0, qTriple T b1 b0 b1,
  qTriple T b1 b1 b0, qTriple T b1 b1 b1]

def phiOf (T : Triple) : ℝ :=
  phi (encoder (T f0)) (encoder (T f1)) (encoder (T f2))

def quatI : Quaternion ℝ := ⟨0,1,0,0⟩
def quatJ : Quaternion ℝ := ⟨0,0,1,0⟩
def quatK : Quaternion ℝ := ⟨0,0,0,1⟩
def octI : Octonion := (quatI,0)
def octK : Octonion := (quatK,0)
def octL : Octonion := (0,1)
def octJL : Octonion := (0,quatJ)
def witnessZ : Albert := ⟨0,0,0,octJL,-octL,-octK⟩
def flatScale : ℝ := 1 / Real.sqrt 3
def flatXN : Albert := ⟨1, 0, -1, 0, 0, 0⟩
def flatY1 : Albert := ⟨0, 0, 0, octScalar 1, -octI, octScalar 1⟩
def projectorFrame (x : Albert) : Fin 3 → Albert :=
  ![(1 / (Nat.cast 2 : ℝ)) • (jordan x x - x), 1 - jordan x x,
    (1 / (Nat.cast 2 : ℝ)) • (jordan x x + x)]
def flatBase : Triple := ![projectorFrame flatXN,
  projectorFrame (flatScale • flatY1), projectorFrame (flatScale • witnessZ)]
def mapAtoms (g : CompactAutomorphism) (T : Triple) : Triple :=
  fun a i => g.equiv (T a i)

def contrast (x y z v : Albert) : ℝ :=
  inner z (U y (U x (U z v)) - U x (U y (U z v)))
def halfAmplitude (x : Albert) : Albert :=
  (1 / (Nat.cast 2 : ℝ)) • ((1 : Albert) + x)
def delta (x y z a rho : Albert) : ℝ := contrast x y z (U a rho)
def score (T : Triple) : ℝ :=
  let x := encoder (T f0)
  let y := encoder (T f1)
  let z := encoder (T f2)
  4 * delta x y z (halfAmplitude x) y - delta x y z x y - delta x y z 1 y

theorem phi_nonzero_generation_stabilizer
    (x y z : Albert) (hphi : phi x y z ≠ 0) :
    (∀ K : Submodule ℝ Albert, (1 : Albert) ∈ K →
      (∀ p ∈ K, ∀ q ∈ K, jordan p q ∈ K) →
      x ∈ K → y ∈ K → z ∈ K → K = ⊤) ∧
    (∀ g : CompactAutomorphism,
      g.equiv x = x → g.equiv y = y → g.equiv z = z →
      g.equiv = LinearEquiv.refl ℝ Albert) ∧
    (∀ D : Albert →ₗ[ℝ] Albert,
      (∀ p q, D (jordan p q) = jordan (D p) q + jordan p (D q)) →
      D x = 0 → D y = 0 → D z = 0 → D = 0) :=
  ⟨fun K h1 hJ hx hy hz =>
      Glennie.NativeGenerationEndpointR01.eq_top_of_phi_ne_zero K h1 hJ x y z hx hy hz hphi,
   fun g hx hy hz =>
      congrArg CompactAutomorphism.equiv
        (Glennie.NativeGenerationEndpointR01.automorphism_eq_refl_of_phi_ne_zero
          g x y z hphi hx hy hz),
   fun D hD hx hy hz =>
      Glennie.NativeGenerationEndpointR01.derivation_eq_zero_of_phi_ne_zero
        D hD x y z hphi hx hy hz⟩

theorem q26_eq_iff_fullLedger_eq (T S : Triple)
    (hT : ∀ a, Frame (T a)) (hS : ∀ a, Frame (S a)) :
    q26 T = q26 S ↔ fullLedger T = fullLedger S :=
  Glennie.Compact.NativeQFamilyLedger.q26_eq_iff_ledger54_eq T S hT hS

def q20 (T : Triple) : Fin 20 → ℝ :=
  fun i => q26 T ⟨i.val + 6, Nat.add_lt_add_right i.2 6⟩

theorem q20_eq_iff_fullLedger_eq (T S : Triple)
    (hT : ∀ a, Frame (T a)) (hS : ∀ a, Frame (S a)) :
    q20 T = q20 S ↔ fullLedger T = fullLedger S :=
  Glennie.Compact.NativeQ20AdapterR01.q20_eq_iff_ledger54_eq T S hT hS

private lemma halfAmplitude_eq (x : Albert) :
    halfAmplitude x = Glennie.Compact.OperationalPhi.halfAmplitude x := by
  unfold halfAmplitude Glennie.Compact.OperationalPhi.halfAmplitude; norm_num

private lemma score_eq (T : Triple) : score T = Glennie.Compact.LocalContrast.score T := by
  have h0 : f0 = 0 := rfl; have h1 : f1 = 1 := rfl; have h2 : f2 = 2 := rfl
  simp only [score, delta, contrast, Glennie.Compact.LocalContrast.score,
    Glennie.Compact.OperationalPhi.delta, Glennie.Compact.OperationalPhi.contrast,
    halfAmplitude_eq, h0, h1, h2]

private lemma flatBase_eq : flatBase = Glennie.Compact.Sections.flatBase := by
  have hp (x : Albert) : projectorFrame x = Glennie.projectorFrame x := by
    funext i; fin_cases i <;> simp [projectorFrame, Glennie.projectorFrame]
  funext a; fin_cases a <;> exact hp _

theorem division_free (x y z : Albert) :
    4 * delta x y z (halfAmplitude x) y - delta x y z x y -
      delta x y z 1 y = 2 * phi x y z := by
  rw [halfAmplitude_eq]; exact Glennie.Compact.OperationalPhi.phi_division_free x y z

theorem score_eq_two_phi (T : Triple) : score T = 2 * phiOf T := by
  rw [score_eq]; exact Glennie.Compact.LocalContrast.score_eq_two_phi T

theorem atoms_generate_of_score
    (T : Triple) (hT : ∀ a, Frame (T a)) (hs : score T ≠ 0)
    (K : Submodule ℝ Albert)
    (hJ : ∀ p ∈ K, ∀ q ∈ K, jordan p q ∈ K)
    (hAtoms : ∀ a i, T a i ∈ K) : K = ⊤ := by
  rw [score_eq] at hs
  exact Glennie.NativeGenerationEndpointR01.ordered_frame_atoms_generate_of_score
    T hT hs K hJ hAtoms

theorem nearby_sign_rigidity :
    ∃ V : Set Ledger54, IsOpen V ∧ fullLedger flatBase ∈ V ∧
      ∀ T S : Triple, (∀ a : Fin 3, Frame (T a)) →
        (∀ a : Fin 3, Frame (S a)) → fullLedger T ∈ V →
        fullLedger T = fullLedger S →
        ((phiOf T < 0 ∧ phiOf S < 0) ∨ (0 < phiOf T ∧ 0 < phiOf S)) →
        ∃ k : CompactAutomorphism, mapAtoms k S = T := by
  rw [flatBase_eq]
  exact Glennie.Compact.NearbyOrbitsClosed.nearby_sign_rigidity_unconditional

theorem near_flat_scalar_margin :
    ∃ V : Set Ledger54, IsOpen V ∧ fullLedger flatBase ∈ V ∧
      ∀ T : Triple, (∀ a : Fin 3, Frame (T a)) → fullLedger T ∈ V →
        1 / 27 < |phiOf T| := by
  rw [flatBase_eq]
  exact Glennie.Compact.NearbyOrbits.phi_bounded_away_near_flat

def centred (L : Ledger54) (i j k : Fin 3) : ℝ :=
  L.1 i j k - (L.2.1 i j + L.2.2.1 j k + L.2.2.2 k i) / (Nat.cast 3 : ℝ) + (Nat.cast 2 : ℝ) / (Nat.cast 9 : ℝ)
def encode20 (L : Ledger54) : Fin 20 → ℝ :=
  ![L.2.1 f0 f0 - 1 / (Nat.cast 3 : ℝ), L.2.1 f0 f1 - 1 / (Nat.cast 3 : ℝ), L.2.1 f1 f0 - 1 / (Nat.cast 3 : ℝ), L.2.1 f1 f1 - 1 / (Nat.cast 3 : ℝ),
    L.2.2.1 f0 f0 - 1 / (Nat.cast 3 : ℝ), L.2.2.1 f0 f1 - 1 / (Nat.cast 3 : ℝ), L.2.2.1 f1 f0 - 1 / (Nat.cast 3 : ℝ), L.2.2.1 f1 f1 - 1 / (Nat.cast 3 : ℝ),
    L.2.2.2 f0 f0 - 1 / (Nat.cast 3 : ℝ), L.2.2.2 f0 f1 - 1 / (Nat.cast 3 : ℝ), L.2.2.2 f1 f0 - 1 / (Nat.cast 3 : ℝ), L.2.2.2 f1 f1 - 1 / (Nat.cast 3 : ℝ),
    centred L f0 f0 f0, centred L f0 f0 f1, centred L f0 f1 f0, centred L f0 f1 f1,
    centred L f1 f0 f0, centred L f1 f0 f1, centred L f1 f1 f0, centred L f1 f1 f1]
def ext3 (x y : ℝ) : Fin 3 → ℝ := ![x, y, -(x + y)]
def lift4 (a b c d : ℝ) (i j : Fin 3) : ℝ := ext3 (ext3 a b j) (ext3 c d j) i
def lift8 (h000 h001 h010 h011 h100 h101 h110 h111 : ℝ) (i j k : Fin 3) : ℝ :=
  ext3 (ext3 (ext3 h000 h001 k) (ext3 h010 h011 k) j)
    (ext3 (ext3 h100 h101 k) (ext3 h110 h111 k) j) i
def decP (v : Fin 20 → ℝ) (i j : Fin 3) : ℝ := 1 / (Nat.cast 3 : ℝ) + lift4 (v 0) (v 1) (v 2) (v 3) i j
def decQ (v : Fin 20 → ℝ) (j k : Fin 3) : ℝ := 1 / (Nat.cast 3 : ℝ) + lift4 (v 4) (v 5) (v 6) (v 7) j k
def decR (v : Fin 20 → ℝ) (k i : Fin 3) : ℝ := 1 / (Nat.cast 3 : ℝ) + lift4 (v 8) (v 9) (v 10) (v 11) k i
def decC (v : Fin 20 → ℝ) (i j k : Fin 3) : ℝ :=
  lift8 (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) i j k +
    (decP v i j + decQ v j k + decR v k i) / (Nat.cast 3 : ℝ) - (Nat.cast 2 : ℝ) / (Nat.cast 9 : ℝ)
def decode20 (v : Fin 20 → ℝ) : Ledger54 := (decC v, decP v, decQ v, decR v)

private lemma encode20_eq (L : Ledger54) :
    encode20 L = Glennie.Compact.Affine20.encode20 L := by
  funext i; fin_cases i <;>
    simp [encode20, centred, Glennie.Compact.Affine20.encode20,
      Glennie.Compact.Affine20.centred, f0, f1]

private lemma decode20_eq (v : Fin 20 → ℝ) :
    decode20 v = Glennie.Compact.Affine20.decode20 v := by
  have hP (i j : Fin 3) : decP v i j = Glennie.Compact.Affine20.decP v i j := by
    simp [decP, Glennie.Compact.Affine20.decP, lift4, Glennie.Compact.Affine20.lift4,
      ext3, Glennie.Compact.Affine20.ext3]
  have hQ (j k : Fin 3) : decQ v j k = Glennie.Compact.Affine20.decQ v j k := by
    simp [decQ, Glennie.Compact.Affine20.decQ, lift4, Glennie.Compact.Affine20.lift4,
      ext3, Glennie.Compact.Affine20.ext3]
  have hR (k i : Fin 3) : decR v k i = Glennie.Compact.Affine20.decR v k i := by
    simp [decR, Glennie.Compact.Affine20.decR, lift4, Glennie.Compact.Affine20.lift4,
      ext3, Glennie.Compact.Affine20.ext3]
  refine Prod.ext (funext fun i => funext fun j => funext fun k => ?_)
    (Prod.ext (funext fun i => funext fun j => hP i j)
      (Prod.ext (funext fun j => funext fun k => hQ j k)
        (funext fun k => funext fun i => hR k i)))
  change decC v i j k = Glennie.Compact.Affine20.decC v i j k
  unfold decC Glennie.Compact.Affine20.decC
  rw [hP, hQ, hR]
  norm_num [lift8, Glennie.Compact.Affine20.lift8, ext3, Glennie.Compact.Affine20.ext3]

def fibre54 (b : Fin 20 → ℝ) : Set Triple :=
  {T | (∀ a : Fin 3, Frame (T a)) ∧ fullLedger T = decode20 b}
def fibre20 (b : Fin 20 → ℝ) : Set Triple :=
  {T | (∀ a : Fin 3, Frame (T a)) ∧ encode20 (fullLedger T) = b}
def autOrbit (S : Triple) : Set Triple :=
  {T | ∃ g : CompactAutomorphism, mapAtoms g S = T}

private theorem cont_tripleCoord :
    Continuous (fun T : Triple => fun a i => Albert.coordinateEquiv (T a i)) :=
  continuous_pi fun a => continuous_pi fun i =>
    (Albert.coordinateLinearEquiv.toLinearMap.continuous_of_finiteDimensional).comp
      ((continuous_apply i).comp (continuous_apply a))

theorem nearby_fibres_two_orbits :
    ∃ V : Set (Fin 20 → ℝ), IsOpen V ∧ encode20 (fullLedger flatBase) ∈ V ∧
      ∃ secPos secNeg : (Fin 20 → ℝ) → Triple,
        ContinuousOn (fun b => fun a i => Albert.coordinateEquiv (secPos b a i)) V ∧
        ContinuousOn (fun b => fun a i => Albert.coordinateEquiv (secNeg b a i)) V ∧
        (∀ b ∈ V, ∀ a : Fin 3, Frame (secPos b a)) ∧
        (∀ b ∈ V, ∀ a : Fin 3, Frame (secNeg b a)) ∧
        (∀ b ∈ V, encode20 (fullLedger (secPos b)) = b) ∧
        (∀ b ∈ V, encode20 (fullLedger (secNeg b)) = b) ∧
        (∀ b ∈ V, fullLedger (secPos b) = decode20 b) ∧
        (∀ b ∈ V, fullLedger (secNeg b) = decode20 b) ∧
        (∀ b ∈ V, 0 < phiOf (secPos b)) ∧
        (∀ b ∈ V, phiOf (secNeg b) < 0) ∧
        (∀ b ∈ V, fibre54 b = autOrbit (secNeg b) ∪ autOrbit (secPos b)) ∧
        (∀ b ∈ V, Disjoint (autOrbit (secNeg b)) (autOrbit (secPos b))) ∧
        (∀ b ∈ V, fibre20 b = fibre54 b) := by
  obtain ⟨V, ho, hb, p, n, hcp, hcn, hfp, hfn, hep, hen,
    hlp, hln, hpp, hnn, hcover, hdisj, heq⟩ :=
    Glennie.Compact.NearbyOrbitsClosed.nearby_fibres_two_orbits_unconditional
  simp only [encode20_eq, decode20_eq, flatBase_eq, fibre54, fibre20]
  exact ⟨V, ho, hb, p, n, cont_tripleCoord.comp_continuousOn hcp,
    cont_tripleCoord.comp_continuousOn hcn, hfp, hfn, hep, hen, hlp, hln,
    hpp, hnn, hcover, hdisj, heq⟩

theorem local_q26_score_orbit_test :
    ∃ V : Set (Fin 20 → ℝ), IsOpen V ∧ encode20 (fullLedger flatBase) ∈ V ∧
      ∀ T S : Triple, (∀ a, Frame (T a)) → (∀ a, Frame (S a)) →
        encode20 (fullLedger T) ∈ V →
        score T ≠ 0 ∧
        ((∃ k : CompactAutomorphism, mapAtoms k S = T) ↔
          q26 T = q26 S ∧
          ((score T < 0 ∧ score S < 0) ∨ (0 < score T ∧ 0 < score S))) := by
  simp only [encode20_eq, flatBase_eq, score_eq]
  exact Glennie.Compact.LocalReconstruction.nearby_q26_score_complete

theorem compact_local_phi_margin :
    ∃ V : Set (Fin 20 → ℝ), IsOpen V ∧ encode20 (fullLedger flatBase) ∈ V ∧
      ∀ K : Set V, IsCompact K →
        ∃ m > 0, ∀ T : Triple, (∀ a : Fin 3, Frame (T a)) →
          ∀ hb : encode20 (fullLedger T) ∈ V,
            (⟨encode20 (fullLedger T), hb⟩ : V) ∈ K →
              m ≤ |phiOf T| := by
  simp only [encode20_eq, flatBase_eq]
  let d := Glennie.Compact.LocalOrbitQuotientR01.localData
  refine ⟨d.V, d.openV, d.base, fun K hK => ?_⟩
  obtain ⟨m, hm, hbound⟩ := Glennie.Compact.NativeQ20AdapterR01.compact_response_margin d K hK
  exact ⟨m, hm, fun T hT hb hmem => hbound ⟨T, hT, hb⟩ hmem⟩

structure Readouts where
  hPlus : ℝ
  hMinus : ℝ
  xPlus : ℝ
  xMinus : ℝ
  onePlus : ℝ
  oneMinus : ℝ
def weightedScore (r : Readouts) : ℝ :=
  4 * r.hPlus - 4 * r.hMinus - r.xPlus + r.xMinus - r.onePlus + r.oneMinus
def rawPlus (x y z a : Albert) : ℝ :=
  inner z (U y (U x (U z (U a y))))
def rawMinus (x y z a : Albert) : ℝ :=
  inner z (U x (U y (U z (U a y))))
def exactReadouts (T : Triple) : Readouts :=
  let x := encoder (T f0)
  let y := encoder (T f1)
  let z := encoder (T f2)
  ⟨rawPlus x y z (halfAmplitude x), rawMinus x y z (halfAmplitude x),
   rawPlus x y z x, rawMinus x y z x, rawPlus x y z 1, rawMinus x y z 1⟩
def ErrorsAtMost (noisy exact : Readouts) (ε : ℝ) : Prop :=
  |noisy.hPlus - exact.hPlus| ≤ ε ∧
  |noisy.hMinus - exact.hMinus| ≤ ε ∧
  |noisy.xPlus - exact.xPlus| ≤ ε ∧
  |noisy.xMinus - exact.xMinus| ≤ ε ∧
  |noisy.onePlus - exact.onePlus| ≤ ε ∧
  |noisy.oneMinus - exact.oneMinus| ≤ ε

private theorem weightedScore_sub_two_phi (T : Triple) (noisy : Readouts) (ε : ℝ)
    (h : ErrorsAtMost noisy (exactReadouts T) ε) :
    |weightedScore noisy - 2 * phiOf T| ≤ 12 * ε := by
  have hex : weightedScore (exactReadouts T) = 2 * phiOf T := by
    rw [← score_eq_two_phi T]
    simp only [weightedScore, exactReadouts, rawPlus, rawMinus, score, delta, contrast,
      inner_sub_right]
    ring
  rw [← hex]
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  rcases abs_le.mp h0 with ⟨l0, u0⟩; rcases abs_le.mp h1 with ⟨l1, u1⟩
  rcases abs_le.mp h2 with ⟨l2, u2⟩; rcases abs_le.mp h3 with ⟨l3, u3⟩
  rcases abs_le.mp h4 with ⟨l4, u4⟩; rcases abs_le.mp h5 with ⟨l5, u5⟩
  dsimp [weightedScore]; exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem signed_readout_margin (T : Triple) (noisy : Readouts) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ErrorsAtMost noisy (exactReadouts T) ε)
    (hm : 12 * ε < |weightedScore noisy|) :
    (weightedScore noisy < 0 ∧ phiOf T < 0) ∨
    (0 < weightedScore noisy ∧ 0 < phiOf T) := by
  rcases abs_le.mp (weightedScore_sub_two_phi T noisy ε h) with ⟨hl, hu⟩
  rcases le_total 0 (weightedScore noisy) with hp | hn
  · rw [abs_of_nonneg hp] at hm; exact Or.inr ⟨by linarith, by linarith⟩
  · rw [abs_of_nonpos hn] at hm; exact Or.inl ⟨by linarith, by linarith⟩

def nA (x : Albert) : ℝ := Real.sqrt (inner x x)

private theorem nA_eq_norm (x : Albert) : nA x = ‖x‖ := by
  rw [nA, ← Glennie.native_norm_sq, Real.sqrt_sq (norm_nonneg x)]

theorem compact_feasible_element_recovery :
    ∃ V : Set (Fin 20 → ℝ), IsOpen V ∧ encode20 (fullLedger flatBase) ∈ V ∧
      ∃ secPos secNeg : (Fin 20 → ℝ) → Triple,
        ContinuousOn (fun b => fun a i => Albert.coordinateEquiv (secPos b a i)) V ∧
        ContinuousOn (fun b => fun a i => Albert.coordinateEquiv (secNeg b a i)) V ∧
        (∀ b ∈ V, ∀ a : Fin 3, Frame (secPos b a)) ∧
        (∀ b ∈ V, ∀ a : Fin 3, Frame (secNeg b a)) ∧
        (∀ b ∈ V, encode20 (fullLedger (secPos b)) = b) ∧
        (∀ b ∈ V, encode20 (fullLedger (secNeg b)) = b) ∧
        (∀ b ∈ V, 0 < phiOf (secPos b)) ∧
        (∀ b ∈ V, phiOf (secNeg b) < 0) ∧
        (∀ K : Set V, IsCompact K → ∀ ζ : ℝ, 0 < ζ →
          ∃ η > 0, ∀ T : Triple, (∀ a : Fin 3, Frame (T a)) →
            ∀ hb : encode20 (fullLedger T) ∈ V,
              (⟨encode20 (fullLedger T), hb⟩ : V) ∈ K →
              ∀ b : V, b ∈ K →
                dist (⟨encode20 (fullLedger T), hb⟩ : V) b < η →
                  ∃ g : CompactAutomorphism, ∀ a i : Fin 3,
                    nA (T a i - g.equiv
                      ((if 0 < phiOf T then secPos b.1 else secNeg b.1) a i)) < ζ) := by
  simp only [encode20_eq, flatBase_eq]
  let d := Glennie.Compact.LocalOrbitQuotientR01.localData
  refine ⟨d.V, d.openV, d.base, d.pos, d.neg,
    cont_tripleCoord.comp_continuousOn d.contPos,
    cont_tripleCoord.comp_continuousOn d.contNeg,
    d.framePos, d.frameNeg, d.chartPos, d.chartNeg, d.phiPos, d.phiNeg,
    fun K hK ζ hζ => ?_⟩
  obtain ⟨η, hη, hrec⟩ :=
    Glennie.Compact.NativeQ20AdapterR01.compact_feasible_recovery d K hK ζ hζ
  refine ⟨η, hη, fun T hT hb hTK b hbK hdist => ?_⟩
  obtain ⟨g, hg⟩ := hrec ⟨T, hT, hb⟩ hTK b hbK hdist
  refine ⟨g, fun a i => ?_⟩
  let D : Triple := T - Glennie.Compact.Affine20.mapAtoms g
    (Glennie.Compact.NativeQ20AdapterR01.branchSection d b
      (Glennie.Compact.LocalOrbitQuotientR01.sheet d ⟨T, hT, hb⟩))
  have hlt : ‖D a i‖ < ζ := lt_of_le_of_lt ((norm_le_pi_norm (D a) i).trans (norm_le_pi_norm D a)) hg
  have hphi : Glennie.Compact.Sections.phiOf T = phiOf T := rfl
  rw [nA_eq_norm]
  by_cases hp : 0 < phiOf T <;>
    simpa [D, Glennie.Compact.NativeQ20AdapterR01.branchSection,
      Glennie.Compact.LocalOrbitQuotientR01.sheet, hphi, hp,
      Glennie.Compact.Affine20.mapAtoms] using hlt

theorem compact_noisy_feasible_element_recovery :
    ∃ V : Set (Fin 20 → ℝ), IsOpen V ∧ encode20 (fullLedger flatBase) ∈ V ∧
      ∃ secPos secNeg : (Fin 20 → ℝ) → Triple,
        ContinuousOn (fun b => fun a i => Albert.coordinateEquiv (secPos b a i)) V ∧
        ContinuousOn (fun b => fun a i => Albert.coordinateEquiv (secNeg b a i)) V ∧
        (∀ b ∈ V, ∀ a : Fin 3, Frame (secPos b a)) ∧
        (∀ b ∈ V, ∀ a : Fin 3, Frame (secNeg b a)) ∧
        (∀ b ∈ V, encode20 (fullLedger (secPos b)) = b) ∧
        (∀ b ∈ V, encode20 (fullLedger (secNeg b)) = b) ∧
        (∀ b ∈ V, 0 < phiOf (secPos b)) ∧
        (∀ b ∈ V, phiOf (secNeg b) < 0) ∧
        (∀ K : Set V, IsCompact K → ∀ ζ : ℝ, 0 < ζ →
          ∃ η > 0, ∀ T : Triple, (∀ a : Fin 3, Frame (T a)) →
            ∀ hb : encode20 (fullLedger T) ∈ V,
              (⟨encode20 (fullLedger T), hb⟩ : V) ∈ K →
              ∀ b : V, b ∈ K →
                dist (⟨encode20 (fullLedger T), hb⟩ : V) b < η →
                  ∀ noisy : Readouts, ∀ ε : ℝ, 0 ≤ ε →
                    ErrorsAtMost noisy (exactReadouts T) ε →
                    12 * ε < |weightedScore noisy| →
                    ∃ g : CompactAutomorphism, ∀ a i : Fin 3,
                      nA (T a i - g.equiv
                        ((if 0 < weightedScore noisy then secPos b.1
                          else secNeg b.1) a i)) < ζ) := by
  obtain ⟨V, ho, hb, p, n, hcp, hcn, hfp, hfn, hep, hen, hpp, hpn, hrec⟩ :=
    compact_feasible_element_recovery
  refine ⟨V, ho, hb, p, n, hcp, hcn, hfp, hfn, hep, hen, hpp, hpn, fun K hK ζ hζ => ?_⟩
  obtain ⟨η, hη, hr⟩ := hrec K hK ζ hζ
  refine ⟨η, hη, fun T hT hbT hTK b hbK hd noisy ε hε herr hm => ?_⟩
  obtain ⟨g, hg⟩ := hr T hT hbT hTK b hbK hd
  refine ⟨g, ?_⟩
  rcases signed_readout_margin T noisy ε hε herr hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simpa [not_lt_of_ge h1.le, not_lt_of_ge h2.le] using hg
  · simpa [h1, h2] using hg

def noisyPhi (r : Readouts) : ℝ := weightedScore r / (Nat.cast 2 : ℝ)

theorem six_readout_displaced_generation
    (T : Triple) (noisy : Readouts) (x' y' z' : Albert)
    (ε ξ R δ : ℝ) (hξ : 0 ≤ ξ) (hR : 0 ≤ R)
    (hreadout : ErrorsAtMost noisy (exactReadouts T) ε)
    (hallowance : 6 * ε ≤ ξ)
    (hx : nA (encoder (T f0)) ≤ R) (hy : nA (encoder (T f1)) ≤ R)
    (hz : nA (encoder (T f2)) ≤ R)
    (hx' : nA x' ≤ R) (hy' : nA y' ≤ R) (hz' : nA z' ≤ R)
    (hdx : nA (encoder (T f0) - x') ≤ δ)
    (hdy : nA (encoder (T f1) - y') ≤ δ)
    (hdz : nA (encoder (T f2) - z') ≤ δ)
    (hmargin : 18 * R^8 * δ < |noisyPhi noisy| - ξ) :
    ((noisyPhi noisy < 0 ∧ phi x' y' z' < 0) ∨
      (0 < noisyPhi noisy ∧ 0 < phi x' y' z')) ∧
    (∀ K : Submodule ℝ Albert, (1 : Albert) ∈ K →
      (∀ p ∈ K, ∀ q ∈ K, jordan p q ∈ K) →
      x' ∈ K → y' ∈ K → z' ∈ K → K = ⊤) ∧
    (∀ g : CompactAutomorphism,
      g.equiv x' = x' → g.equiv y' = y' → g.equiv z' = z' →
      g.equiv = LinearEquiv.refl ℝ Albert) := by
  simp only [nA_eq_norm] at hx hy hz hx' hy' hz' hdx hdy hdz
  have hws := weightedScore_sub_two_phi T noisy ε hreadout
  have hnp : |noisyPhi noisy - phi (encoder (T f0)) (encoder (T f1)) (encoder (T f2))| ≤ ξ := by
    rcases abs_le.mp hws with ⟨hl, hu⟩
    dsimp [phiOf] at hl hu
    have hn : noisyPhi noisy = weightedScore noisy / 2 := by unfold noisyPhi; norm_num
    rw [hn]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdisp := Glennie.Compact.DefectAndDisplacement.phi_displacement_18
    (encoder (T f0)) (encoder (T f1)) (encoder (T f2)) x' y' z' R δ hR
    hx hy hz hx' hy' hz' hdx hdy hdz
  have herr : |noisyPhi noisy - phi x' y' z'| ≤ ξ + 18 * R^8 * δ := by
    have : noisyPhi noisy - phi x' y' z' =
        (noisyPhi noisy - phi (encoder (T f0)) (encoder (T f1)) (encoder (T f2))) +
        (phi (encoder (T f0)) (encoder (T f1)) (encoder (T f2)) - phi x' y' z') := by ring
    rw [this]; exact (abs_add_le _ _).trans (add_le_add hnp hdisp)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hdx
  have hE : 0 ≤ ξ + 18 * R^8 * δ := by positivity
  rcases abs_le.mp herr with ⟨hl, hu⟩
  have hsign : (noisyPhi noisy < 0 ∧ phi x' y' z' < 0) ∨
      (0 < noisyPhi noisy ∧ 0 < phi x' y' z') := by
    rcases le_total 0 (noisyPhi noisy) with hp | hn
    · rw [abs_of_nonneg hp] at hmargin; exact Or.inr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos hn] at hmargin; exact Or.inl ⟨by linarith, by linarith⟩
  have hne : phi x' y' z' ≠ 0 := by rcases hsign with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  exact ⟨hsign,
    fun K h1 hJ hxK hyK hzK =>
      Glennie.NativeGenerationEndpointR01.eq_top_of_phi_ne_zero K h1 hJ x' y' z' hxK hyK hzK hne,
    fun g h1 h2 h3 => congrArg CompactAutomorphism.equiv
      (Glennie.NativeGenerationEndpointR01.automorphism_eq_refl_of_phi_ne_zero g x' y' z' hne h1 h2 h3)⟩

def diagonalNProduct {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp (Nat.cast 2 : ENNReal) (fun i => a i * b i)

theorem diagonalN_defect_response_radius {n : ℕ}
    (f : Albert →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hf : ∀ x : Albert, ‖f x‖ = nA x)
    (μ R : ℝ) (hμ : 0 ≤ μ) (hR : 0 ≤ R)
    (hdef : ∀ a b : Albert,
      ‖f (jordan a b) - diagonalNProduct (f a) (f b)‖ ≤
        μ * nA a * nA b)
    (x y z : Albert) (hx : nA x ≤ R) (hy : nA y ≤ R)
    (hz : nA z ≤ R) :
    |phi x y z| ≤ 38 * μ * R^9 := by
  simp only [nA_eq_norm] at hf hdef hx hy hz
  exact Glennie.Compact.DefectAndDisplacement.diagonalN_defect_response
    ⟨f, hf⟩ μ R hμ hR hdef x y z hx hy hz

theorem frame_noisy_diagonalN_defect_lower {n : ℕ}
    (f : Albert →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hf : ∀ x : Albert, ‖f x‖ = nA x)
    (T : Triple) (hT : ∀ a : Fin 3, Frame (T a))
    (noisy : Readouts) (ε μ : ℝ) (hμ : 0 ≤ μ)
    (hreadout : ErrorsAtMost noisy (exactReadouts T) ε)
    (hdef : ∀ a b : Albert,
      ‖f (jordan a b) - diagonalNProduct (f a) (f b)‖ ≤
        μ * nA a * nA b) :
    (|weightedScore noisy| - 12 * ε) / (1216 * Real.sqrt 2) ≤ μ := by
  simp only [nA_eq_norm] at hf hdef
  exact Glennie.Compact.DefectAndDisplacement.defect_lower_of_frame_bound
    (weightedScore_sub_two_phi T noisy ε hreadout)
    (Glennie.Compact.DefectAndDisplacement.diagonalN_defect_response ⟨f, hf⟩ μ (Real.sqrt 2) hμ
      (Real.sqrt_nonneg 2) hdef (encoder (T 0)) (encoder (T 1)) (encoder (T 2))
      (Glennie.Compact.DefectAndDisplacement.frame_encoder_norm_le _ (hT 0))
      (Glennie.Compact.DefectAndDisplacement.frame_encoder_norm_le _ (hT 1))
      (Glennie.Compact.DefectAndDisplacement.frame_encoder_norm_le _ (hT 2)))

theorem frame_noisy_represented_defect_lower
    {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedRing N] [NormedAlgebra ℝ N]
    (jE : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (f : Albert →ₗ[ℝ] E) (hf : ∀ x : Albert, ‖f x‖ = nA x)
    (ρ : E →ₗᵢ[ℝ] N) (τ : N →ₗ[ℝ] ℝ)
    (hj : ∀ a b : E, ρ (jE a b) =
      (1 / 2 : ℝ) • (ρ a * ρ b + ρ b * ρ a))
    (hB : ∀ a b : E, Inner.inner ℝ a b = τ (ρ a * ρ b))
    (hcyclic : ∀ a b : N, τ (a * b) = τ (b * a))
    (T : Triple) (hT : ∀ a : Fin 3, Frame (T a))
    (noisy : Readouts) (ε μ : ℝ) (hμ : 0 ≤ μ)
    (hreadout : ErrorsAtMost noisy (exactReadouts T) ε)
    (hdef : ∀ a b : Albert,
      ‖f (jordan a b) - jE (f a) (f b)‖ ≤ μ * nA a * nA b) :
    (|weightedScore noisy| - 12 * ε) / (1216 * Real.sqrt 2) ≤ μ := by
  simp only [nA_eq_norm] at hf hdef
  exact Glennie.Compact.DefectAndDisplacement.defect_lower_of_frame_bound
    (weightedScore_sub_two_phi T noisy ε hreadout)
    (Glennie.Compact.DefectAndDisplacement.represented_defect_response jE ⟨f, hf⟩ ρ τ hj hB hcyclic
      μ (Real.sqrt 2) hμ (Real.sqrt_nonneg 2) hdef (encoder (T 0)) (encoder (T 1)) (encoder (T 2))
      (Glennie.Compact.DefectAndDisplacement.frame_encoder_norm_le _ (hT 0))
      (Glennie.Compact.DefectAndDisplacement.frame_encoder_norm_le _ (hT 1))
      (Glennie.Compact.DefectAndDisplacement.frame_encoder_norm_le _ (hT 2)))

def witnessX : Albert := ⟨-1,0,1,0,0,0⟩
def witnessY : Albert := ⟨0,0,0,octScalar 1,octI,octScalar 1⟩
def nativeMarks : Fin 3 → Albert := ![witnessX,witnessY,witnessZ]
def wordValues {E : Type*} (e : E) (a : Fin 3 → E)
    (j : E → E → E) : Fin 27 → E :=
  let x := a f0
  let y := a f1
  let z := a f2
  let xx := j x x
  let xy := j x y
  let xz := j x z
  let yy := j y y
  let yz := j y z
  let zz := j z z
  ![e, x, y, z, xx, xy, xz, yy, yz, zz,
    j x xy, j x xz, j x yy, j x yz, j x zz,
    j y xz, j y yz, j y zz,
    j xx yy, j xx yz, j xx zz, j xy yz, j xy zz, j yy zz,
    j x (j y xz), j x (j y yz), j x (j y zz)]
def nativeWordValues : Fin 27 → Albert := wordValues 1 nativeMarks jordan
def candidateWordValues {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E) (a : Fin 3 → E) (j : E →ₗ[ℝ] E →ₗ[ℝ] E) : Fin 27 → E :=
  wordValues e a (fun x y => j x y)
def generated {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E) (a : Fin 3 → E) (j : E →ₗ[ℝ] E →ₗ[ℝ] E) : Submodule ℝ E :=
  sInf {K : Submodule ℝ E | e ∈ K ∧ (∀ i, a i ∈ K) ∧
    (∀ x ∈ K, ∀ y ∈ K, j x y ∈ K)}
structure Match27 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E) (a : Fin 3 → E) (j : E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop where
  gram : ∀ i k,
    Inner.inner ℝ (candidateWordValues e a j i) (candidateWordValues e a j k) =
      inner (nativeWordValues i) (nativeWordValues k)
  mixed : ∀ i k l,
    Inner.inner ℝ (j (candidateWordValues e a j i) (candidateWordValues e a j k))
      (candidateWordValues e a j l) =
      inner (jordan (nativeWordValues i) (nativeWordValues k)) (nativeWordValues l)
  product_sq : ∀ i k,
    Inner.inner ℝ (j (candidateWordValues e a j i) (candidateWordValues e a j k))
      (j (candidateWordValues e a j i) (candidateWordValues e a j k)) =
      inner (jordan (nativeWordValues i) (nativeWordValues k))
        (jordan (nativeWordValues i) (nativeWordValues k))

theorem finite_word_marked_recognition
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E) (a : Fin 3 → E) (j : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (h : Match27 e a j) :
    ∃! L : Albert →ₗ[ℝ] E,
      L 1 = e ∧
      (∀ i : Fin 3, L (nativeMarks i) = a i) ∧
      (∀ x y : Albert, L (jordan x y) = j (L x) (L y)) ∧
      (∀ x y : Albert, Inner.inner ℝ (L x) (L y) = inner x y) ∧
      Function.Injective L ∧ LinearMap.range L = generated e a j := by
  open Glennie.Compact.NativeWordTableR01 in
  have hwA (i : Fin 27) : nativeWordValues i = nativeWords i := by
    have hm0 : nativeMarks f0 = marks 0 := rfl
    have hm1 : nativeMarks f1 = marks 1 := rfl
    have hm2 : nativeMarks f2 = marks 2 := rfl
    fin_cases i <;> simp [nativeWordValues, wordValues, nativeWords, nativeEval, words, eval,
      hm0, hm1, hm2]
  have hwE (i : Fin 27) : candidateWordValues e a j i = eval e a (fun x y => j x y) (words i) := by
    have hf0 : a f0 = a 0 := rfl
    have hf1 : a f1 = a 1 := rfl
    have hf2 : a f2 = a 2 := rfl
    fin_cases i <;> simp [candidateWordValues, wordValues, words, eval, hf0, hf1, hf2]
  let c := candidateWordValues e a j
  let L : Albert →ₗ[ℝ] E := wordBasis.constr ℝ c
  have hLb (i : Fin 27) : L (nativeWords i) = c i := by
    rw [← wordBasis_eq_nativeWords]; exact wordBasis.constr_basis ℝ c i
  have hunit : L 1 = e := by
    rw [← nativeWords_unit]; exact hLb 0
  have hmarks (i : Fin 3) : L (nativeMarks i) = a i := by
    fin_cases i
    · change L Glennie.witnessX = a 0; rw [← nativeWords_markX]; exact hLb 1
    · change L Glennie.witnessY = a 1; rw [← nativeWords_markY]; exact hLb 2
    · change L Glennie.witnessZ = a 2; rw [← nativeWords_markZ]; exact hLb 3
  have hrepr (x : Albert) : x = ∑ i, wordBasis.repr x i • nativeWords i := by
    simpa only [wordBasis_eq_nativeWords] using (wordBasis.sum_repr x).symm
  let inL (z : Albert) : Albert →ₗ[ℝ] ℝ :=
    { toFun := fun x => inner x z, map_add' := fun u v => inner_add_left u v z,
      map_smul' := fun r u => inner_smul_left r u z }
  let inR (z : Albert) : Albert →ₗ[ℝ] ℝ :=
    { toFun := fun x => inner z x, map_add' := fun u v => inner_add_right z u v,
      map_smul' := fun r u => inner_smul_right r z u }
  let jL (z : Albert) : Albert →ₗ[ℝ] Albert :=
    { toFun := fun x => jordan x z, map_add' := fun u v => jordan_add_left u v z,
      map_smul' := fun r u => jordan_smul_left r u z }
  let jR (z : Albert) : Albert →ₗ[ℝ] Albert :=
    { toFun := fun x => jordan z x, map_add' := fun u v => jordan_add_right z u v,
      map_smul' := fun r u => jordan_smul_right r z u }
  have hIL (f : Fin 27 → Albert) (z : Albert) : inner (∑ i, f i) z = ∑ i, inner (f i) z :=
    map_sum (inL z) f Finset.univ
  have hIR (z : Albert) (f : Fin 27 → Albert) : inner z (∑ i, f i) = ∑ i, inner z (f i) :=
    map_sum (inR z) f Finset.univ
  have hJL (f : Fin 27 → Albert) (z : Albert) : jordan (∑ i, f i) z = ∑ i, jordan (f i) z :=
    map_sum (jL z) f Finset.univ
  have hJR (z : Albert) (f : Fin 27 → Albert) : jordan z (∑ i, f i) = ∑ i, jordan z (f i) :=
    map_sum (jR z) f Finset.univ
  have hmet (x y : Albert) : Inner.inner ℝ (L x) (L y) = inner x y := by
    conv_lhs => rw [hrepr x, hrepr y]
    conv_rhs => rw [hrepr x, hrepr y]
    simp only [map_sum, map_smul, hLb, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, hIL, hIR, inner_smul_left, inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [show Inner.inner ℝ (c i) (c k) = inner (nativeWords i) (nativeWords k) by
      simpa only [hwA] using h.gram i k]
  have hprodBasis (i k : Fin 27) :
      L (jordan (nativeWords i) (nativeWords k)) = j (c i) (c k) := by
    let p := jordan (nativeWords i) (nativeWords k)
    have hsq : ‖L p - j (c i) (c k)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        hmet p p, real_inner_comm (j (c i) (c k)) (L p)]
      have hmix : Inner.inner ℝ (j (c i) (c k)) (L p) = inner p p := by
        conv_lhs => rw [hrepr p]
        conv_rhs => arg 2; rw [hrepr p]
        simp only [map_sum, map_smul, hLb, inner_sum, real_inner_smul_right, hIR, inner_smul_right]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1; simpa only [hwA, p] using h.mixed i k l
      have hpsq : Inner.inner ℝ (j (c i) (c k)) (j (c i) (c k)) = inner p p := by
        simpa only [hwA, p] using h.product_sq i k
      rw [hmix, hpsq]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hprod (x y : Albert) : L (jordan x y) = j (L x) (L y) := by
    conv_lhs => rw [hrepr x, hrepr y]
    conv_rhs => rw [hrepr x, hrepr y]
    simp only [hJL, hJR, jordan_smul_left, jordan_smul_right, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, hLb, hprodBasis, Finset.smul_sum]
    rw [Finset.sum_comm]
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact (Glennie.inner_self_eq_zero x).mp (by rw [← hmet x x, hx]; simp)
  have hrange : LinearMap.range L = generated e a j := by
    apply le_antisymm
    · rw [LinearMap.range_le_iff_comap, ← top_le_iff, ← wordBasis.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change L (wordBasis i) ∈ generated e a j
      rw [wordBasis_eq_nativeWords, hLb]
      refine Submodule.mem_sInf.mpr fun K ⟨hKe, hKa, hKj⟩ => ?_
      change candidateWordValues e a j i ∈ K
      rw [hwE]
      have hev (w : Word) : eval e a (fun x y => j x y) w ∈ K := by
        induction w with
        | unit => exact hKe
        | mark m => exact hKa m
        | mul u v ihu ihv => exact hKj _ ihu _ ihv
      exact hev _
    · exact sInf_le ⟨⟨1, hunit⟩, fun i => ⟨nativeMarks i, hmarks i⟩,
        by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨jordan x y, hprod x y⟩⟩
  refine ⟨L, ⟨hunit, hmarks, hprod, hmet, hinj, hrange⟩, fun J ⟨hJu, hJm, hJp, _, _, _⟩ => ?_⟩
  have hev (M : Albert →ₗ[ℝ] E) (hu : M 1 = e) (hm : ∀ i, M (nativeMarks i) = a i)
      (hp : ∀ x y, M (jordan x y) = j (M x) (M y)) (w : Word) :
      M (nativeEval w) = eval e a (fun x y => j x y) w := by
    induction w with
    | unit => exact hu
    | mark m =>
      have hmk : marks m = nativeMarks m := by fin_cases m <;> rfl
      simpa only [nativeEval, eval, hmk] using hm m
    | mul u v ihu ihv =>
      change M (jordan (nativeEval u) (nativeEval v)) = _
      rw [hp, ihu, ihv]; rfl
  refine wordBasis.ext fun i => ?_
  rw [wordBasis_eq_nativeWords]
  exact (hev J hJu hJm hJp _).trans (hev L hunit hmarks hprod _).symm

end
end Glennie.SubmissionR03

@[expose] public section
namespace Glennie.SubmissionR04Quotient
noncomputable section
open Glennie Glennie.Compact.Affine20 Glennie.SubmissionR03
set_option autoImplicit false

abbrev ChartPoint := Fin 20 → ℝ
abbrev TripleCoordinates := Fin 3 → Fin 3 → Albert.Coordinates
def tripleCoordinates (T : Triple) : TripleCoordinates :=
  fun a i => Albert.coordinateEquiv (T a i)

def tripleCoordinateTopology : TopologicalSpace Triple :=
  TopologicalSpace.induced tripleCoordinates inferInstance
def tripleTopologicalSpace : TopologicalSpace Triple := tripleCoordinateTopology

private lemma tripleTopologicalSpace_eq :
    tripleTopologicalSpace = Pi.topologicalSpace :=
  (Homeomorph.piCongrRight fun _ : Fin 3 =>
    Homeomorph.piCongrRight fun _ : Fin 3 =>
      Albert.coordinateLinearEquiv.toContinuousLinearEquiv.toHomeomorph).isInducing.eq_induced.symm

attribute [local instance] tripleTopologicalSpace

abbrev Admitted (V : Set ChartPoint) :=
  {T : Triple // (∀ a : Fin 3, Frame (T a)) ∧
    Glennie.SubmissionR03.encode20 (fullLedger T) ∈ V}
def invariant (V : Set ChartPoint) (T : Admitted V) : V × Bool :=
  (⟨Glennie.SubmissionR03.encode20 (fullLedger T.1), T.2.2⟩,
    decide (0 < phiOf T.1))

namespace NativeAction
def refl : CompactAutomorphism where
  equiv := LinearEquiv.refl ℝ Albert
  map_jordan x y := by simp only [LinearEquiv.refl_apply]
  map_trace x := by simp only [LinearEquiv.refl_apply]
def comp (g h : CompactAutomorphism) : CompactAutomorphism where
  equiv := h.equiv.trans g.equiv
  map_jordan x y := by simp only [LinearEquiv.trans_apply, h.map_jordan, g.map_jordan]
  map_trace x := by simp only [LinearEquiv.trans_apply, g.map_trace, h.map_trace]
def symm (g : CompactAutomorphism) : CompactAutomorphism where
  equiv := g.equiv.symm
  map_jordan x y := by
    apply g.equiv.injective
    simp only [LinearEquiv.apply_symm_apply, g.map_jordan]
  map_trace x := by
    simpa only [LinearEquiv.apply_symm_apply] using (g.map_trace (g.equiv.symm x)).symm
end NativeAction

def orbitSetoid (V : Set ChartPoint) : Setoid (Admitted V) where
  r T S := ∃ g : CompactAutomorphism, Glennie.SubmissionR03.mapAtoms g T.1 = S.1
  iseqv := by
    constructor
    · intro T
      exact ⟨NativeAction.refl, by funext a i; rfl⟩
    · intro T S h
      obtain ⟨g, hg⟩ := h
      refine ⟨NativeAction.symm g, ?_⟩
      rw [← hg]
      funext a i
      exact g.equiv.symm_apply_apply (T.1 a i)
    · intro T S R hTS hSR
      obtain ⟨g, hg⟩ := hTS
      obtain ⟨h, hh⟩ := hSR
      refine ⟨NativeAction.comp h g, ?_⟩
      rw [← hh, ← hg]
      rfl

abbrev OrbitQuotient (V : Set ChartPoint) := Quotient (orbitSetoid V)
local instance (V : Set ChartPoint) : Setoid (Admitted V) := orbitSetoid V

theorem admitted_orbit_quotient_homeomorph :
    ∃ V : Set ChartPoint, IsOpen V ∧
      Glennie.SubmissionR03.encode20 (fullLedger flatBase) ∈ V ∧
      ∃ H : OrbitQuotient V ≃ₜ V × Bool,
        (∀ T : Admitted V, H (Quotient.mk' T) = invariant V T) ∧
        (∀ T S : Admitted V,
          (orbitSetoid V).r T S ↔ invariant V T = invariant V S) := by
  let d := Glennie.Compact.LocalOrbitQuotientR01.localData
  have hQ : @instTopologicalSpaceQuotient (Glennie.Compact.LocalOrbitQuotientR01.Admitted d)
        (Glennie.Compact.LocalOrbitQuotientR01.orbitSetoid d)
        (@instTopologicalSpaceSubtype Triple _ tripleTopologicalSpace) =
      @instTopologicalSpaceQuotient (Glennie.Compact.LocalOrbitQuotientR01.Admitted d)
        (Glennie.Compact.LocalOrbitQuotientR01.orbitSetoid d)
        (@instTopologicalSpaceSubtype Triple _ Pi.topologicalSpace) := by
    rw [tripleTopologicalSpace_eq]
  let eAdm : Admitted d.V ≃ₜ Glennie.Compact.LocalOrbitQuotientR01.Admitted d :=
    { toFun := fun T => ⟨T.1, T.2.1, Glennie.SubmissionR03.encode20_eq (fullLedger T.1) ▸ T.2.2⟩
      invFun := fun T => ⟨T.1, T.2.1, (Glennie.SubmissionR03.encode20_eq (fullLedger T.1)).symm ▸ T.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
      continuous_invFun := Continuous.subtype_mk continuous_subtype_val _ }
  let eQ : OrbitQuotient d.V ≃ₜ Glennie.Compact.LocalOrbitQuotientR01.OrbitQuotient d :=
    { toFun := Quotient.lift (fun T => Quotient.mk' (eAdm T)) fun _ _ h => Quotient.sound h
      invFun := Quotient.lift (fun T => Quotient.mk' (eAdm.symm T)) fun _ _ h => Quotient.sound h
      left_inv := Quotient.ind fun _ => rfl
      right_inv := Quotient.ind fun _ => rfl
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp eAdm.continuous)
      continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp eAdm.symm.continuous) }
  let H0 : Glennie.Compact.LocalOrbitQuotientR01.OrbitQuotient d ≃ₜ d.V × Bool :=
    { toFun := Glennie.Compact.LocalOrbitQuotientR01.forward d
      invFun := Glennie.Compact.LocalOrbitQuotientR01.inverse d
      left_inv := Glennie.Compact.LocalOrbitQuotientR01.inverse_forward d
      right_inv := Glennie.Compact.LocalOrbitQuotientR01.forward_inverse d
      continuous_toFun := hQ ▸ Glennie.Compact.LocalOrbitQuotientR01.continuous_forward d
      continuous_invFun := hQ ▸ Glennie.Compact.LocalOrbitQuotientR01.continuous_inverse d }
  have hcomp (T : Admitted d.V) : (eQ.trans H0) (Quotient.mk' T) = invariant d.V T :=
    Prod.ext (Subtype.ext (Glennie.SubmissionR03.encode20_eq _).symm) rfl
  refine ⟨d.V, d.openV, by rw [Glennie.SubmissionR03.encode20_eq, Glennie.SubmissionR03.flatBase_eq]; exact d.base, eQ.trans H0,
    hcomp, fun T S => by rw [← hcomp T, ← hcomp S, (eQ.trans H0).injective.eq_iff, Quotient.eq']⟩

end
end Glennie.SubmissionR04Quotient

@[expose] public section
namespace Glennie.SubmissionR04Intrinsic
noncomputable section
set_option autoImplicit false
structure BasedCubic (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  form : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ
  swap12 : ∀ x y z : E, form ![x, y, z] = form ![y, x, z]
  swap23 : ∀ x y z : E, form ![x, y, z] = form ![x, z, y]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def cubic (P : BasedCubic E) (x : E) : ℝ := P.form (fun _ : Fin 3 => x)
def metric (P : BasedCubic E) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (-1 / 3 : ℝ) • fderiv ℝ
    (fun y : E => fderiv ℝ (fun z : E => Real.log (cubic P z)) y) x
def tangent (P : BasedCubic E) (e : E) : Submodule ℝ E :=
  (fderiv ℝ (cubic P) e).ker
def traceAt (P : BasedCubic E) (e : E) : E →L[ℝ] ℝ := fderiv ℝ (cubic P) e
def rawPair (P : BasedCubic E) (e : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (traceAt P e).smulRight (traceAt P e) -
    fderiv ℝ (fun z : E => fderiv ℝ (cubic P) z) e
def adjoint (P : BasedCubic E) (e x : E) : E :=
  (rawPair P e).inverse (fderiv ℝ (cubic P) x)
def product (P : BasedCubic E) (e x y : E) : E :=
  (1 / 2 : ℝ) • ((adjoint P e (x + y) - adjoint P e x - adjoint P e y) +
    traceAt P e x • y + traceAt P e y • x -
    (traceAt P e x * traceAt P e y - rawPair P e x y) • e)

section TangentOperators
variable (P : BasedCubic E) (e : E)
local notation "W" => tangent P e
local instance tangentDualNormedAddCommGroup : NormedAddCommGroup (W →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := W) (F := ℝ) (σ₁₂ := RingHom.id ℝ)
local instance tangentDualNormedSpace : NormedSpace ℝ (W →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ) (E := W) (F := ℝ) (σ₁₂ := RingHom.id ℝ)
local instance tangentBilinearNormedAddCommGroup : NormedAddCommGroup (W →L[ℝ] W →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := W) (F := W →L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)
local instance tangentBilinearNormedSpace : NormedSpace ℝ (W →L[ℝ] W →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ) (E := W) (F := W →L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)
local instance tangentTrilinearNormedAddCommGroup : NormedAddCommGroup (W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := W) (F := W →L[ℝ] W →L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)
local instance tangentTrilinearNormedSpace : NormedSpace ℝ (W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ) (E := W) (F := W →L[ℝ] W →L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)
local instance tangentEndNormedAddCommGroup : NormedAddCommGroup (W →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := W) (F := W) (σ₁₂ := RingHom.id ℝ)
local instance tangentEndNormedSpace : NormedSpace ℝ (W →L[ℝ] W) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ) (E := W) (F := W) (σ₁₂ := RingHom.id ℝ)
local instance tangentVectorBilinearNormedAddCommGroup : NormedAddCommGroup (W →L[ℝ] W →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := W) (F := W →L[ℝ] W) (σ₁₂ := RingHom.id ℝ)
local instance tangentVectorBilinearNormedSpace : NormedSpace ℝ (W →L[ℝ] W →L[ℝ] W) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ) (E := W) (F := W →L[ℝ] W) (σ₁₂ := RingHom.id ℝ)
local instance tangentInverseNormedAddCommGroup : NormedAddCommGroup ((W →L[ℝ] ℝ) →L[ℝ] W) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := W →L[ℝ] ℝ) (F := W) (σ₁₂ := RingHom.id ℝ)
local instance tangentInverseNormedSpace : NormedSpace ℝ ((W →L[ℝ] ℝ) →L[ℝ] W) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ) (E := W →L[ℝ] ℝ) (F := W) (σ₁₂ := RingHom.id ℝ)
def tangentMetricDual : W →L[ℝ] W →L[ℝ] ℝ :=
  (metric P e).bilinearComp (tangent P e).subtypeL (tangent P e).subtypeL
def tangentMetricRaise : (W →L[ℝ] ℝ) →L[ℝ] W :=
  (tangentMetricDual P e).inverse
def tangentCubicForm : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => W) ℝ :=
  P.form.compContinuousLinearMap (fun _ : Fin 3 => (tangent P e).subtypeL)
def tangentCubicCurried : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ :=
  (((continuousMultilinearCurryFin1 ℝ W (W →L[ℝ] ℝ)).toContinuousLinearEquiv).toContinuousLinearMap).comp
    ((tangentCubicForm P e).curryRight.curryLeft)
def independentRaisedCubic : W →L[ℝ] W →L[ℝ] W :=
  ((ContinuousLinearMap.compL ℝ W (W →L[ℝ] ℝ) W)
    (tangentMetricRaise P e)).comp (tangentCubicCurried P e)
def independentCurvature (u v w : W) : W :=
  -(tangentMetricDual P e v w) • u + (tangentMetricDual P e u w) • v -
    independentRaisedCubic P e u (independentRaisedCubic P e v w) +
    independentRaisedCubic P e v (independentRaisedCubic P e u w)
end TangentOperators

local instance taskAmbientDualNorm : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := ℝ) (σ₁₂ := RingHom.id ℝ)
local instance taskAmbientDualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ) (E := E) (F := ℝ) (σ₁₂ := RingHom.id ℝ)
local instance taskAmbientBilinearNorm : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := E →L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)
local instance taskAmbientBilinearSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ) (E := E) (F := E →L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)
local instance taskAmbientTrilinearNorm : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)
local instance taskAmbientTrilinearSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)
local instance taskAmbientEndNorm : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := E) (σ₁₂ := RingHom.id ℝ)
local instance taskAmbientEndSpace : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ) (E := E) (F := E) (σ₁₂ := RingHom.id ℝ)
local instance taskAmbientVectorBilinearNorm : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E) (F := E →L[ℝ] E) (σ₁₂ := RingHom.id ℝ)
local instance taskAmbientVectorBilinearSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ) (E := E) (F := E →L[ℝ] E) (σ₁₂ := RingHom.id ℝ)
local instance taskAmbientInverseNorm : NormedAddCommGroup ((E →L[ℝ] ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (E := E →L[ℝ] ℝ) (F := E) (σ₁₂ := RingHom.id ℝ)
local instance taskAmbientInverseSpace : NormedSpace ℝ ((E →L[ℝ] ℝ) →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ) (E := E →L[ℝ] ℝ) (F := E) (σ₁₂ := RingHom.id ℝ)

def ambientMetricD1 (P : BasedCubic E) (x : E) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (metric P) x
def ambientKoszulTensor (P : BasedCubic E) (x : E) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (ambientMetricD1 P x + (ambientMetricD1 P x).flip -
    ((((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv).toContinuousLinearMap :
      (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ).comp
      (ambientMetricD1 P x).flip))
def ambientConnection (P : BasedCubic E) (x : E) : E →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E)
    (metric P x).inverse).comp (ambientKoszulTensor P x)
def ambientCovariantDerivative (P : BasedCubic E) (u : E)
    (Y : E → E) (x : E) : E :=
  fderiv ℝ Y x u + ambientConnection P x u (Y x)
def ambientCurvature (P : BasedCubic E) (x u v w : E) : E :=
  ambientCovariantDerivative P u (ambientCovariantDerivative P v (fun _ : E => w)) x -
    ambientCovariantDerivative P v (ambientCovariantDerivative P u (fun _ : E => w)) x
end
end Glennie.SubmissionR04Intrinsic

namespace Glennie.SubmissionR04Intrinsic.Local
noncomputable section
set_option autoImplicit false
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Triple (E : Type*) := Fin 3 → Fin 3 → E
abbrev Ledger54 := Glennie.Compact.Affine20.Ledger54
abbrev Chart := Fin 20 → ℝ
structure Frame (e : E) (t : E → ℝ) (j : E → E → E)
    (p : Fin 3 → E) : Prop where
  trace_one : ∀ i, t (p i) = 1
  idempotent : ∀ i, j (p i) (p i) = p i
  orthogonal : ∀ i k, i ≠ k → j (p i) (p k) = 0
  sum_unit : p 0 + p 1 + p 2 = e
def encoder (p : Fin 3 → E) : E := p 2 - p 0
def pairing (t : E → ℝ) (j : E → E → E) (x y : E) : ℝ := t (j x y)
def quad (j : E → E → E) (x z : E) : E :=
  (2 : ℝ) • j x (j x z) - j (j x x) z
def phi (t : E → ℝ) (j : E → E → E) (x y z : E) : ℝ :=
  pairing t j (quad j x (quad j y z) - quad j y (quad j x z))
    (quad j z (j x y))
def ledger (t : E → ℝ) (j : E → E → E) (T : Triple E) : Ledger54 :=
  (fun i k l => t (j (j (T 0 i) (T 1 k)) (T 2 l)),
   fun i k => pairing t j (T 0 i) (T 1 k),
   fun k l => pairing t j (T 1 k) (T 2 l),
   fun l i => pairing t j (T 2 l) (T 0 i))
def power (j : E → E → E) (p : Fin 3 → E) (s : Fin 2) : E :=
  if s = 0 then encoder p else j (encoder p) (encoder p)
def qSingle (t : E → ℝ) (j : E → E → E)
    (T : Triple E) (v : Fin 3) (s : Fin 2) : ℝ :=
  pairing t j (power j (T v) 0) (power j (T v) s)
def qPair (t : E → ℝ) (j : E → E → E)
    (T : Triple E) (v w : Fin 3) (s r : Fin 2) : ℝ :=
  pairing t j (power j (T v) s) (power j (T w) r)
def qTriple (t : E → ℝ) (j : E → E → E)
    (T : Triple E) (s r u : Fin 2) : ℝ :=
  t (j (j (power j (T 0) s) (power j (T 1) r)) (power j (T 2) u))
def q26 (t : E → ℝ) (j : E → E → E) (T : Triple E) : Fin 26 → ℝ := ![
  qSingle t j T 0 0, qSingle t j T 0 1,
  qSingle t j T 1 0, qSingle t j T 1 1,
  qSingle t j T 2 0, qSingle t j T 2 1,
  qPair t j T 0 1 0 0, qPair t j T 0 1 0 1,
  qPair t j T 0 1 1 0, qPair t j T 0 1 1 1,
  qPair t j T 1 2 0 0, qPair t j T 1 2 0 1,
  qPair t j T 1 2 1 0, qPair t j T 1 2 1 1,
  qPair t j T 2 0 0 0, qPair t j T 2 0 0 1,
  qPair t j T 2 0 1 0, qPair t j T 2 0 1 1,
  qTriple t j T 0 0 0, qTriple t j T 0 0 1,
  qTriple t j T 0 1 0, qTriple t j T 0 1 1,
  qTriple t j T 1 0 0, qTriple t j T 1 0 1,
  qTriple t j T 1 1 0, qTriple t j T 1 1 1]
def half (e x : E) : E := (1 / 2 : ℝ) • (e + x)
def contrast (t : E → ℝ) (j : E → E → E) (x y z v : E) : ℝ :=
  pairing t j z
    (quad j y (quad j x (quad j z v)) - quad j x (quad j y (quad j z v)))
def delta (t : E → ℝ) (j : E → E → E) (x y z a rho : E) : ℝ :=
  contrast t j x y z (quad j a rho)
def score (e : E) (t : E → ℝ) (j : E → E → E) (T : Triple E) : ℝ :=
  let x := encoder (T 0)
  let y := encoder (T 1)
  let z := encoder (T 2)
  4 * delta t j x y z (half e x) y - delta t j x y z x y - delta t j x y z e y
structure Automorphism (t : E → ℝ) (j : E → E → E) where
  equiv : E ≃ₗ[ℝ] E
  map_product : ∀ x y, equiv (j x y) = j (equiv x) (equiv y)
  map_trace : ∀ x, t (equiv x) = t x
def mapAtoms {t : E → ℝ} {j : E → E → E}
    (g : Automorphism t j) (T : Triple E) : Triple E := fun a i => g.equiv (T a i)
def orbit (t : E → ℝ) (j : E → E → E) (S : Triple E) : Set (Triple E) :=
  {T | ∃ g : Automorphism t j, mapAtoms g S = T}
def fibre54 (e : E) (t : E → ℝ) (j : E → E → E) (b : Chart) : Set (Triple E) :=
  {T | (∀ a, Frame e t j (T a)) ∧ ledger t j T = Glennie.SubmissionR03.decode20 b}
def fibre20 (e : E) (t : E → ℝ) (j : E → E → E) (b : Chart) : Set (Triple E) :=
  {T | (∀ a, Frame e t j (T a)) ∧ Glennie.SubmissionR03.encode20 (ledger t j T) = b}
def SameSign (e : E) (t : E → ℝ) (j : E → E → E) (T S : Triple E) : Prop :=
  (score e t j T < 0 ∧ score e t j S < 0) ∨
    (0 < score e t j T ∧ 0 < score e t j S)
def Admitted (e : E) (t : E → ℝ) (j : E → E → E)
    (V : Set Chart) (T : Triple E) : Prop :=
  (∀ a, Frame e t j (T a)) ∧ Glennie.SubmissionR03.encode20 (ledger t j T) ∈ V
def TwoOrbitSections (e : E) (t : E → ℝ) (j : E → E → E) (V : Set Chart) : Prop :=
  ∃ secPos secNeg : Chart → Triple E,
    ContinuousOn secPos V ∧ ContinuousOn secNeg V ∧
    (∀ b ∈ V, ∀ a, Frame e t j (secPos b a)) ∧
    (∀ b ∈ V, ∀ a, Frame e t j (secNeg b a)) ∧
    (∀ b ∈ V, ledger t j (secPos b) = Glennie.SubmissionR03.decode20 b) ∧
    (∀ b ∈ V, ledger t j (secNeg b) = Glennie.SubmissionR03.decode20 b) ∧
    (∀ b ∈ V, 0 < score e t j (secPos b)) ∧
    (∀ b ∈ V, score e t j (secNeg b) < 0) ∧
    (∀ b ∈ V, fibre54 e t j b = orbit t j (secNeg b) ∪ orbit t j (secPos b)) ∧
    (∀ b ∈ V, Disjoint (orbit t j (secNeg b)) (orbit t j (secPos b))) ∧
    (∀ b ∈ V, fibre20 e t j b = fibre54 e t j b)
def ScoreComplete (e : E) (t : E → ℝ) (j : E → E → E) (V : Set Chart) : Prop :=
  ∀ T S : Triple E, (∀ a, Frame e t j (T a)) → (∀ a, Frame e t j (S a)) →
    Glennie.SubmissionR03.encode20 (ledger t j T) ∈ V →
    score e t j T ≠ 0 ∧
      ((T ∈ orbit t j S) ↔ q26 t j T = q26 t j S ∧ SameSign e t j T S)
structure Result (e : E) (N : E → ℝ) (t : E → ℝ)
    (a B : E → E → ℝ) (j Gamma : E → E → E) (R : E → E → E → E)
    (nativeN : Glennie.Albert → ℝ) where
  A : E ≃ₗ[ℝ] Glennie.Albert
  map_unit : A e = 1
  map_norm : ∀ x, nativeN (A x) = N x
  map_metric : ∀ x y, a x y = Glennie.inner (A x) (A y) / 3
  map_raw_pairing : ∀ x y, B x y = Glennie.inner (A x) (A y)
  map_trace : ∀ x, t x = Glennie.trace (A x)
  map_product : ∀ x y, A (j x y) = Glennie.jordan (A x) (A y)
  map_connection : ∀ x y, A (Gamma x y) = -Glennie.jordan (A x) (A y)
  map_curvature : ∀ u v w, A (R u v w) =
    -(Glennie.jordan (A u) (Glennie.jordan (A v) (A w)) -
      Glennie.jordan (A v) (Glennie.jordan (A u) (A w)))
  V : Set Chart
  V_open : IsOpen V
  flat_mem : Glennie.SubmissionR03.encode20
    (ledger t j (fun f i => A.symm (Glennie.SubmissionR03.flatBase f i))) ∈ V
  two_orbits : TwoOrbitSections e t j V
  score_complete : ScoreComplete e t j V
  q26_iff_ledger : ∀ T S : Triple E,
    (∀ f, Frame e t j (T f)) → (∀ f, Frame e t j (S f)) →
    (q26 t j T = q26 t j S ↔ ledger t j T = ledger t j S)
  score_eq_two_phi : ∀ T : Triple E,
    score e t j T = 2 * phi t j (encoder (T 0)) (encoder (T 1)) (encoder (T 2))
  atoms_generate : ∀ T : Triple E, Admitted e t j V T →
    ∀ K : Submodule ℝ E, (∀ p ∈ K, ∀ q ∈ K, j p q ∈ K) →
      (∀ f i, T f i ∈ K) → K = ⊤
  atom_stabilizer : ∀ T : Triple E, Admitted e t j V T →
    ∀ g : Automorphism t j, mapAtoms g T = T → g.equiv = LinearEquiv.refl ℝ E
  atom_derivation : ∀ T : Triple E, Admitted e t j V T →
    ∀ D : E →ₗ[ℝ] E, (∀ p q, D (j p q) = j (D p) q + j p (D q)) →
      (∀ f i, D (T f i) = 0) → D = 0
end
end Glennie.SubmissionR04Intrinsic.Local

@[expose] public section
namespace Glennie.SubmissionR04Intrinsic
noncomputable section
set_option autoImplicit false
open Glennie AlbertGeometry.Cubic

def nativeCubic (x : Albert) : ℝ :=
  (Glennie.trace x ^ 3 - 3 * Glennie.trace x * Glennie.inner x x +
    2 * Glennie.inner x (jordan x x)) / 6
theorem nativeTrace_add (x y : Albert) :
    Glennie.trace (x + y) = Glennie.trace x + Glennie.trace y := by
  have h0 : (x+y).d0 = x.d0+y.d0 := rfl
  have h1 : (x+y).d1 = x.d1+y.d1 := rfl
  have h2 : (x+y).d2 = x.d2+y.d2 := rfl
  simp only [Glennie.trace, h0, h1, h2]
  ring
theorem nativeTrace_smul (r : ℝ) (x : Albert) :
    Glennie.trace (r • x) = r • Glennie.trace x := by
  have h0 : (r • x).d0 = r*x.d0 := rfl
  have h1 : (r • x).d1 = r*x.d1 := rfl
  have h2 : (r • x).d2 = r*x.d2 := rfl
  simp only [Glennie.trace, h0, h1, h2, smul_eq_mul]
  ring
def nativeTraceLinear : Albert →ₗ[ℝ] ℝ where
  toFun := Glennie.trace
  map_add' := nativeTrace_add
  map_smul' := nativeTrace_smul
abbrev NativeTangent := nativeTraceLinear.ker
def nativeProject (x : Albert) : NativeTangent := by
  refine ⟨x - (Glennie.trace x / 3) • (1 : Albert), ?_⟩
  change nativeTraceLinear (x - (Glennie.trace x / 3) • (1 : Albert)) = 0
  rw [map_sub, map_smul]
  have hu : nativeTraceLinear (1 : Albert) = 3 := by
    change (1 : ℝ) + 1 + 1 = 3
    norm_num
  rw [hu]
  change Glennie.trace x - (Glennie.trace x / 3) * 3 = 0
  ring
def nativeMetric (u v : NativeTangent) : ℝ :=
  Glennie.inner (u : Albert) (v : Albert) / 3
def nativeK (u v : NativeTangent) : NativeTangent :=
  nativeProject (Glennie.jordan (u : Albert) (v : Albert))
def nativeCurvature (u v w : NativeTangent) : NativeTangent :=
  -(nativeMetric v w) • u + (nativeMetric u w) • v -
    nativeK u (nativeK v w) + nativeK v (nativeK u w)
abbrev ReconstructionResult {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : BasedCubic E) (e : E) :=
  Local.Result e (cubic P) (fun x => traceAt P e x)
    (fun x y => metric P e x y) (fun x y => rawPair P e x y) (product P e)
    (fun x y => ambientConnection P e x y) (ambientCurvature P e) nativeCubic

set_option maxHeartbeats 1200000 in
theorem intrinsic_local_reconstruction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    (P : BasedCubic E) (e : E) (he : cubic P e = 1)
    (hp : ∀ x : E, x ≠ 0 → 0 < metric P e x x)
    (hMatch : ∃ F : NativeTangent ≃ₗ[ℝ] tangent P e,
      (∀ x y : NativeTangent,
        metric P e (F x : E) (F y : E) = nativeMetric x y) ∧
      (∀ x y z : NativeTangent,
        independentCurvature P e (F x) (F y) (F z) =
          F (nativeCurvature x y z))) :
    Nonempty (ReconstructionResult P e) := by
  let Ps : SymmetricTrilinearForm E := ⟨P.form, P.swap12, P.swap23⟩
  have he' : diagonalCubic Ps.form e = 1 := he
  have hp' : ∀ x : E, x ≠ 0 → 0 < logHessianForm Ps e x x := hp
  obtain ⟨F, hFm, hFc⟩ := hMatch
  have hNT : NativeTangent = AlbertRecognition.V :=
    congrArg LinearMap.ker (LinearMap.ext fun _ => rfl)
  let nToV : NativeTangent ≃ₗ[ℝ] AlbertRecognition.V := LinearEquiv.ofEq _ _ hNT
  let F' : AlbertRecognition.V ≃ₗ[ℝ] AlbertGeometry.ActualU2NativeGeometry.tangentSpace Ps e :=
    nToV.symm.trans F
  obtain ⟨A, hunit, hnorm, hmet, hraw, htr, hprod_int, hconn, hcurv⟩ :=
    AlbertGeometry.ActualU2NativeGeometry.exists_native_recognition Ps e he' hp' F'
      (fun x y => hFm (nToV.symm x) (nToV.symm y))
      (fun x y z => by
        have h := hFc (nToV.symm x) (nToV.symm y) (nToV.symm z)
        have hK (a b : NativeTangent) : nToV (nativeK a b) = AlbertRecognition.KA (nToV a) (nToV b) :=
          Subtype.ext rfl
        have hnc : nToV (nativeCurvature (nToV.symm x) (nToV.symm y) (nToV.symm z)) =
            -(AlbertRecognition.gA y z) • x + (AlbertRecognition.gA x z) • y -
              AlbertRecognition.KA x (AlbertRecognition.KA y z) +
              AlbertRecognition.KA y (AlbertRecognition.KA x z) := by
          simp only [nativeCurvature, map_add, map_sub, map_smul, hK,
            LinearEquiv.apply_symm_apply]; rfl
        refine h.trans (congrArg F (nToV.injective ?_))
        rw [hnc]; exact (nToV.apply_symm_apply _).symm)
  have htr (x : E) : traceAt P e x = Glennie.trace (A x) := htr x
  have hprod (x y : E) : A (product P e x y) = jordan (A x) (A y) := by
    let hB := rawBilinearForm_nondegenerate Ps e he' hp'
    have hInv : (rawPair P e).IsInvertible :=
      ⟨((rawBilinearForm Ps e).toDual hB |>.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv,
       by ext u v; rfl⟩
    have hadj (u : E) : adjoint P e u = intrinsicAdjoint Ps e hB u :=
      intrinsicAdjoint_unique Ps e hB u _ fun v =>
        congrArg (fun L : E →L[ℝ] ℝ => L v) (hInv.self_apply_inverse (fderiv ℝ (cubic P) u))
    have hpeq : product P e x y = intrinsicProduct Ps e hB x y := by
      simp only [product, intrinsicProduct, intrinsicCross, intrinsicS, hadj]; rfl
    rw [hpeq]; exact hprod_int x y
  -- 3. Transport local frame/orbit/generation results directly through `A`.
  let mapT (T : Local.Triple E) : Glennie.Compact.Affine20.Triple := fun a i => A (T a i)
  let pullT (T : Glennie.Compact.Affine20.Triple) : Local.Triple E := fun a i => A.symm (T a i)
  have hmap_pull (T : Glennie.Compact.Affine20.Triple) : mapT (pullT T) = T :=
    funext fun a => funext fun i => A.apply_symm_apply _
  have hFrame (p : Fin 3 → E) :
      Local.Frame e (fun x => traceAt P e x) (product P e) p ↔ Frame (fun i => A (p i)) :=
    ⟨fun h => ⟨fun i => (htr _).symm.trans (h.trace_one i),
        fun i => (hprod _ _).symm.trans (congrArg A (h.idempotent i)),
        fun i k hik => (hprod _ _).symm.trans (by rw [h.orthogonal i k hik, map_zero]),
        by simpa only [← map_add, h.sum_unit] using hunit⟩,
     fun h => ⟨fun i => (htr _).trans (h.trace_one i),
        fun i => A.injective ((hprod _ _).trans (h.idempotent i)),
        fun i k hik => A.injective ((hprod _ _).trans (by rw [map_zero]; exact h.orthogonal i k hik)),
        A.injective (by simpa only [map_add, hunit] using h.sum_unit)⟩⟩
  have hEnc (p : Fin 3 → E) : A (Local.encoder p) = encoder (fun i => A (p i)) := map_sub A _ _
  have hPair (x y : E) : Local.pairing (fun x => traceAt P e x) (product P e) x y = inner (A x) (A y) := by
    simp only [Local.pairing, htr, hprod]; rfl
  have hQuad (x z : E) : A (Local.quad (product P e) x z) = U (A x) (A z) := by
    simp only [Local.quad, U, map_sub, map_smul, hprod]
  have hPhi (x y z : E) : Local.phi (fun x => traceAt P e x) (product P e) x y z = phi (A x) (A y) (A z) := by
    simp only [Local.phi, phi, hPair, map_sub, hQuad, hprod]
  have hLedger (T : Local.Triple E) :
      Local.ledger (fun x => traceAt P e x) (product P e) T = Glennie.Compact.Affine20.ledger54 (mapT T) := by
    refine Prod.ext (funext fun i => funext fun k => funext fun l => ?_)
      (Prod.ext (funext fun i => funext fun k => hPair _ _)
        (Prod.ext (funext fun k => funext fun l => hPair _ _)
          (funext fun l => funext fun i => hPair _ _)))
    change traceAt P e (product P e (product P e (T 0 i) (T 1 k)) (T 2 l)) = _
    simp only [Glennie.Compact.Affine20.ledger54, ledger, htr, hprod, mapT]
  have hPow (p : Fin 3 → E) (s : Fin 2) :
      A (Local.power (product P e) p s) = Glennie.Compact.NativeQFamilyLedger.framePower (fun i => A (p i)) s := by
    simp only [Local.power, Glennie.Compact.NativeQFamilyLedger.framePower]; split_ifs
    · exact hEnc p
    · rw [hprod, hEnc]
  have hQ26 (T : Local.Triple E) :
      Local.q26 (fun x => traceAt P e x) (product P e) T = Glennie.Compact.NativeQFamilyLedger.q26 (mapT T) := by
    funext i; fin_cases i <;>
      simp [Local.q26, Glennie.Compact.NativeQFamilyLedger.q26, Local.qSingle, Local.qPair,
        Local.qTriple, Local.pairing, inner, Glennie.Compact.NativeQFamilyLedger.qSingle,
        Glennie.Compact.NativeQFamilyLedger.qPair, Glennie.Compact.NativeQFamilyLedger.qTriple,
        hPow, htr, hprod, mapT]
  have hScore (T : Local.Triple E) :
      Local.score e (fun x => traceAt P e x) (product P e) T = Glennie.Compact.LocalContrast.score (mapT T) := by
    simp only [Local.score, Glennie.Compact.LocalContrast.score, Local.delta, Local.contrast,
      Local.half, Glennie.Compact.OperationalPhi.delta, Glennie.Compact.OperationalPhi.contrast,
      Glennie.Compact.OperationalPhi.halfAmplitude, hPair, map_sub, map_add, map_smul, hQuad,
      hEnc, hunit, mapT]
  have hprodSymm (x y : Albert) : A.symm (jordan x y) = product P e (A.symm x) (A.symm y) :=
    A.injective (by rw [A.apply_symm_apply, hprod, A.apply_symm_apply, A.apply_symm_apply])
  let hAut (g : Local.Automorphism (fun x => traceAt P e x) (product P e)) : CompactAutomorphism :=
    { equiv := (A.symm.trans g.equiv).trans A
      map_jordan := fun x y => by
        change A (g.equiv (A.symm (jordan x y))) = jordan (A (g.equiv (A.symm x))) (A (g.equiv (A.symm y)))
        rw [hprodSymm, g.map_product, hprod]
      map_trace := fun x => by
        change trace (A (g.equiv (A.symm x))) = trace x
        rw [← htr, g.map_trace, htr, A.apply_symm_apply] }
  let hAutInv (g : CompactAutomorphism) : Local.Automorphism (fun x => traceAt P e x) (product P e) :=
    { equiv := (A.trans g.equiv).trans A.symm
      map_product := fun x y => A.injective (by
        change A (A.symm (g.equiv (A (product P e x y)))) = A (product P e (A.symm (g.equiv (A x))) (A.symm (g.equiv (A y))))
        rw [A.apply_symm_apply, hprod, g.map_jordan, hprod, A.apply_symm_apply, A.apply_symm_apply])
      map_trace := fun x => by
        change traceAt P e (A.symm (g.equiv (A x))) = traceAt P e x
        rw [htr, A.apply_symm_apply, g.map_trace, ← htr] }
  have hOrb (T S : Local.Triple E) :
      T ∈ Local.orbit (fun x => traceAt P e x) (product P e) S ↔
        mapT T ∈ Glennie.Compact.FlatOrbit.autOrbit (mapT S) :=
    ⟨fun ⟨g, hg⟩ => ⟨hAut g, funext fun a => funext fun i => by
        have := congrArg A (congrFun (congrFun hg a) i)
        simpa [hAut, mapT, Glennie.Compact.Affine20.mapAtoms, Local.mapAtoms] using this⟩,
     fun ⟨g, hg⟩ => ⟨hAutInv g, funext fun a => funext fun i => A.injective (by
        have := congrFun (congrFun hg a) i
        simpa [hAutInv, mapT, Glennie.Compact.Affine20.mapAtoms, Local.mapAtoms] using this)⟩⟩
  have hContPull : Continuous pullT :=
    continuous_pi fun a => continuous_pi fun i =>
      A.symm.toContinuousLinearEquiv.continuous.comp ((continuous_apply i).comp (continuous_apply a))
  obtain ⟨V, hVopen, hbase, ⟨secPos, secNeg, hcP, hcN, hfP, hfN, _, _, hlP, hlN,
      hpP, hpN, hcover, hdisj, h20⟩, htest⟩ :=
    Glennie.Compact.LocalReconstruction.nearby_two_orbits_and_score_complete
  refine ⟨{
    A := A
    map_unit := hunit
    map_norm := hnorm
    map_metric := hmet
    map_raw_pairing := hraw
    map_trace := htr
    map_product := hprod
    map_connection := hconn
    map_curvature := hcurv
    V := V
    V_open := hVopen
    flat_mem := by
      rw [Glennie.SubmissionR03.encode20_eq, hLedger]
      simpa only [Glennie.SubmissionR03.flatBase_eq, mapT, A.apply_symm_apply] using hbase
    two_orbits := ⟨fun b => pullT (secPos b), fun b => pullT (secNeg b),
      hContPull.comp_continuousOn hcP, hContPull.comp_continuousOn hcN,
      fun b hb a => (hFrame _).mpr (by simpa [pullT, A.apply_symm_apply] using hfP b hb a),
      fun b hb a => (hFrame _).mpr (by simpa [pullT, A.apply_symm_apply] using hfN b hb a),
      fun b hb => by rw [Glennie.SubmissionR03.decode20_eq, hLedger, hmap_pull]; exact hlP b hb,
      fun b hb => by rw [Glennie.SubmissionR03.decode20_eq, hLedger, hmap_pull]; exact hlN b hb,
      fun b hb => by
        rw [hScore, hmap_pull, Glennie.Compact.LocalContrast.score_eq_two_phi]; linarith [hpP b hb],
      fun b hb => by
        rw [hScore, hmap_pull, Glennie.Compact.LocalContrast.score_eq_two_phi]; linarith [hpN b hb],
      fun b hb => Set.ext fun T => by
        simp only [Local.fibre54, Glennie.SubmissionR03.decode20_eq, Set.mem_ofPred_eq,
          Set.mem_union, hFrame, hLedger, hOrb, hmap_pull]
        exact Set.ext_iff.mp (hcover b hb) (mapT T),
      fun b hb => Set.disjoint_left.mpr fun T h1 h2 =>
        Set.disjoint_left.mp (hdisj b hb)
          (by simpa only [hmap_pull] using (hOrb T _).mp h1)
          (by simpa only [hmap_pull] using (hOrb T _).mp h2),
      fun b hb => Set.ext fun T => by
        simp only [Local.fibre20, Local.fibre54, Glennie.SubmissionR03.encode20_eq,
          Glennie.SubmissionR03.decode20_eq, Set.mem_ofPred_eq, hFrame, hLedger]
        exact Set.ext_iff.mp (h20 b hb) (mapT T)⟩
    score_complete := fun T S hT hS hb => by
      have ht := htest (mapT T) (mapT S) (fun a => (hFrame _).mp (hT a))
        (fun a => (hFrame _).mp (hS a)) (by simpa only [Glennie.SubmissionR03.encode20_eq, hLedger] using hb)
      simpa only [hScore, hOrb, Glennie.Compact.FlatOrbit.autOrbit, Set.mem_ofPred_eq,
        hQ26, Local.SameSign, Glennie.Compact.LocalReconstruction.SameScoreSign] using ht
    q26_iff_ledger := fun T S hT hS => by
      simpa only [hQ26, hLedger] using
        Glennie.Compact.NativeQFamilyLedger.q26_eq_iff_ledger54_eq (mapT T) (mapT S)
          (fun a => (hFrame _).mp (hT a)) (fun a => (hFrame _).mp (hS a))
    score_eq_two_phi := fun T => by
      simpa only [hScore, hPhi, hEnc, mapT, Glennie.Compact.Sections.phiOf] using
        Glennie.Compact.LocalContrast.score_eq_two_phi (mapT T)
    atoms_generate := fun T ⟨hT, hb⟩ K hK hAtoms => by
      have hs := (htest (mapT T) (mapT T) (fun a => (hFrame _).mp (hT a))
        (fun a => (hFrame _).mp (hT a)) (by simpa only [Glennie.SubmissionR03.encode20_eq, hLedger] using hb)).1
      have hKtop : K.map A.toLinearMap = ⊤ :=
        Glennie.NativeGenerationEndpointR01.ordered_frame_atoms_generate_of_score
          (mapT T) (fun a => (hFrame _).mp (hT a)) hs (K.map A.toLinearMap)
          (by rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; exact ⟨product P e p q, hK p hp q hq, hprod p q⟩)
          (fun a i => ⟨T a i, hAtoms a i, rfl⟩)
      rw [eq_top_iff]; intro x _
      have ⟨y, hy, hyx⟩ : A x ∈ K.map A.toLinearMap := by rw [hKtop]; trivial
      exact A.injective hyx ▸ hy
    atom_stabilizer := fun T ⟨hT, hb⟩ g hfix => by
      have hs := (htest (mapT T) (mapT T) (fun a => (hFrame _).mp (hT a))
        (fun a => (hFrame _).mp (hT a)) (by simpa only [Glennie.SubmissionR03.encode20_eq, hLedger] using hb)).1
      rw [Glennie.Compact.LocalContrast.score_eq_two_phi] at hs
      have hphi : phi (encoder (mapT T 0)) (encoder (mapT T 1)) (encoder (mapT T 2)) ≠ 0 := by
        intro h0; exact hs (by simp [Glennie.Compact.Sections.phiOf, h0])
      have hfg (a : Fin 3) : (hAut g).equiv (encoder (mapT T a)) = encoder (mapT T a) := by
        have hfix' (i : Fin 3) : g.equiv (T a i) = T a i := congrFun (congrFun hfix a) i
        simp [hAut, encoder, mapT, hfix']
      have heq := Glennie.NativeGenerationEndpointR01.automorphism_eq_refl_of_phi_ne_zero
        (hAut g) _ _ _ hphi (hfg 0) (hfg 1) (hfg 2)
      ext x; exact A.injective (by
        have := congrArg (fun k : CompactAutomorphism => k.equiv (A x)) heq
        simpa [hAut, CompactAutomorphism.refl] using this)
    atom_derivation := fun T ⟨hT, hb⟩ D hD hkill => by
      have hs := (htest (mapT T) (mapT T) (fun a => (hFrame _).mp (hT a))
        (fun a => (hFrame _).mp (hT a)) (by simpa only [Glennie.SubmissionR03.encode20_eq, hLedger] using hb)).1
      rw [Glennie.Compact.LocalContrast.score_eq_two_phi] at hs
      have hphi : phi (encoder (mapT T 0)) (encoder (mapT T 1)) (encoder (mapT T 2)) ≠ 0 := by
        intro h0; exact hs (by simp [Glennie.Compact.Sections.phiOf, h0])
      let DA : Albert →ₗ[ℝ] Albert := (A.toLinearMap.comp D).comp A.symm.toLinearMap
      have hDA (p q : Albert) : DA (jordan p q) = jordan (DA p) q + jordan p (DA q) := by
        change A (D (A.symm (jordan p q))) = jordan (A (D (A.symm p))) q + jordan p (A (D (A.symm q)))
        rw [hprodSymm, hD, map_add, hprod, hprod, A.apply_symm_apply, A.apply_symm_apply]
      have hkillA (a : Fin 3) : DA (encoder (mapT T a)) = 0 := by
        simp [DA, encoder, mapT, hkill]
      have hDA0 := Glennie.NativeGenerationEndpointR01.derivation_eq_zero_of_phi_ne_zero
        DA hDA _ _ _ hphi (hkillA 0) (hkillA 1) (hkillA 2)
      ext x; exact A.injective (by
        have := LinearMap.congr_fun hDA0 (A x)
        simpa [DA] using this) }⟩

end
end Glennie.SubmissionR04Intrinsic
