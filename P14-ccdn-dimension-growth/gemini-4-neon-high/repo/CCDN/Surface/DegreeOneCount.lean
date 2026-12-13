/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.IdealZeroLocus
public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Height.ProjectiveBox
public import CCDN.Hilbert.AffineCurveDegree
public import Mathlib.RingTheory.Ideal.Height
import CCDN.Algebra.AffineLineLeading
import CCDN.Algebra.CoordinatePowerGeneration
import CCDN.Algebra.HomogeneousChartIrreducible
import CCDN.Algebra.HomogeneousTranslation
import CCDN.Algebra.PrimitiveNormalization
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount
import CCDN.AuxiliaryPolynomial.PlaneBadPrimes
import CCDN.Determinant.PlaneMultiplicity
import CCDN.Determinant.PlaneSingularities
import CCDN.ForMathlib.KrullHeight
import CCDN.ForMathlib.MvPolynomial
import CCDN.ForMathlib.MvPolynomialDerivative
import CCDN.Height.ProjectiveZeroLocus
import CCDN.Hilbert.PrimeComponentTranscendence
import CCDN.Noether.ShearNormalization
import CCDN.Noether.UniversalPlaneSpecialization
import CCDN.Plane.Bezout
import CCDN.Plane.FiniteFieldBadPlanes
import CCDN.Plane.ProjectivePlaneLinearCount
import CCDN.Surface.NonlinearCount
import CCDN.Surface.TopFormBadPrimes
import CCDN.Surface.TopFormIrreducibility
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

private def rationalAffineLine {n : ℕ} (a v : RatPoint n) : Set (RatPoint n) :=
  {x | ∃ t : ℚ, x = a + t • v}

private lemma rationalAffineLine_smul {n : ℕ} (a v : RatPoint n) {c : ℚ} (hc : c ≠ 0) :
    rationalAffineLine a (c • v) = rationalAffineLine a v := by
  ext x; exact ⟨fun ⟨t, ht⟩ => ⟨t * c, by simpa only [smul_smul] using ht⟩,
    fun ⟨t, ht⟩ => ⟨t / c, by simpa only [smul_smul, div_mul_cancel₀ t hc] using ht⟩⟩

private lemma rationalAffineLine_shift {n : ℕ} (a v : RatPoint n) (s : ℚ) :
    rationalAffineLine (a + s • v) v = rationalAffineLine a v := by
  ext x; exact ⟨fun ⟨t, ht⟩ => ⟨s + t, by simpa only [add_smul, add_assoc] using ht⟩,
    fun ⟨t, ht⟩ => ⟨t - s, ht.trans (funext fun j => by dsimp; ring)⟩⟩

private lemma eval_affineLinePolynomial {K σ : Type*} [Field K]
    (a v : σ → K) (f : MvPolynomial σ K) (t : K) :
    (affineLinePolynomial a v f).eval t = eval (a + t • v) f := by
  have he : (Polynomial.evalRingHom t).comp (affineLinePolynomial a v) = eval (a + t • v) :=
    MvPolynomial.ringHom_ext (fun _ => by simp [affineLinePolynomial])
      (fun _ => by simp [affineLinePolynomial]; ring)
  exact RingHom.congr_fun he f

private lemma affine_of_critical_growth_of_point {K A : Type*} [Field K]
    [CommRing A] [IsDomain A] [Algebra K A] (φ : A →ₐ[K] K)
    (U V : Submodule K A) [Module.Finite K U] [Module.Finite K V]
    (hUV : U ≤ V) (hUone : (1 : A) ∈ U)
    (hd : Module.finrank K V = Module.finrank K U + 1)
    {x y : A} (hx : Transcendental K x)
    (hxU : ∀ u ∈ U, x * u ∈ V) (hyU : ∀ u ∈ U, y * u ∈ V) :
    ∃ c d : K, y = c • x + algebraMap K A d := by
  classical
  have halg (W : Submodule K A) [Module.Finite K W] (h1 : (1 : A) ∈ W) {z : A}
      (hz : ∀ w ∈ W, z * w ∈ W) : IsAlgebraic K z :=
    (isIntegral_of_smul_mem_submodule W (fun h => one_ne_zero (h ▸ h1))
      (Module.Finite.iff_fg.mp inferInstance) z hz).isAlgebraic
  obtain ⟨w, hwV, hwU⟩ := IsConcreteLE.not_le_iff_exists.mp fun h => by
    rw [le_antisymm hUV h] at hd; omega
  have hle : U ⊔ Submodule.span K {w} ≤ V :=
    sup_le hUV (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwV))
  let : Module.Finite K ↥(U ⊔ Submodule.span K {w}) := Submodule.finiteDimensional_of_le hle
  have hV : V = U ⊔ Submodule.span K {w} := (Submodule.eq_of_le_of_finrank_eq hle (by
    have hlow : Module.finrank K U < Module.finrank K ↥(U ⊔ Submodule.span K {w}) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun he => hwU <| by
        rw [he]; exact Submodule.mem_sup.mpr ⟨0, U.zero_mem, w, Submodule.subset_span rfl, zero_add w⟩)
    have := Submodule.finrank_mono hle; omega)).symm
  have hdecomp (v : A) (hv : v ∈ V) : ∃ u ∈ U, ∃ c : K, v = u + c • w := by
    rw [hV, Submodule.mem_sup] at hv
    obtain ⟨u, hu, t, ht, he⟩ := hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ht
    exact ⟨u, hu, c, he.symm⟩
  have hxw : x * w ∉ V := fun h => hx <| halg V (hUV hUone) fun v hv => by
    obtain ⟨u, hu, c, rfl⟩ := hdecomp v hv
    simpa only [mul_add, mul_smul_comm] using V.add_mem (hxU u hu) (V.smul_mem c h)
  obtain ⟨ℓ, hℓx, hℓV⟩ := Submodule.exists_le_ker_of_notMem hxw
  let c : K := ℓ (y * w) / ℓ (x * w)
  have hc : IsAlgebraic K (y - c • x) := halg U hUone fun u hu => by
    obtain ⟨u₁, hu₁, α, hxu⟩ := hdecomp (x * u) (hxU u hu)
    obtain ⟨u₂, hu₂, β, hyu⟩ := hdecomp (y * u) (hyU u hu)
    have h₁ : ℓ (y * u₁) = 0 := hℓV (hyU u₁ hu₁)
    have h₂ : ℓ (x * u₂) = 0 := hℓV (hxU u₂ hu₂)
    have he : α * ℓ (y * w) = β * ℓ (x * w) := by
      have heq : y * (x * u) = x * (y * u) := by ring
      rw [hxu, hyu] at heq
      simpa only [mul_add, mul_smul_comm, map_add, map_smul, h₁, h₂, zero_add, smul_eq_mul] using congrArg ℓ heq
    have hβα : β = c * α := by
      rw [show c * α = (ℓ (y * w) * α) / ℓ (x * w) by ring]
      exact (eq_div_iff hℓx).mpr (by simpa [mul_comm] using he.symm)
    rw [show (y - c • x) * u = u₂ - c • u₁ by
      rw [sub_mul, smul_mul_assoc, hxu, hyu, smul_add, smul_smul, hβα]; abel]
    exact U.sub_mem hu₂ (U.smul_mem c hu₁)
  refine ⟨c, φ (y - c • x), ?_⟩
  rw [algebraic_eq_scalar_of_point φ hc]; abel

private lemma degree_one_zeroLocus_eq_rationalAffineLine
    (p : Ideal (CoordinatePolynomial 3)) [p.IsPrime] (hp : p.height = 2)
    (hdegree : HasAffineCurveDegree p 1) (z : RatPoint 3) (hz : z ∈ idealZeroLocus p) :
    ∃ v : RatPoint 3, idealZeroLocus p = rationalAffineLine z v := by
  obtain ⟨N, b, hN⟩ := hdegree
  obtain ⟨j, hj⟩ := height_two_transcendental_coordinate_of_point p hp z hz
  have hdim : Module.finrank ℚ (filteredCoordinateSpace p (N + 1)) =
      Module.finrank ℚ (filteredCoordinateSpace p N) + 1 := by
    have h0 : (Module.finrank ℚ (filteredCoordinateSpace p N) : ℤ) = 1 * N + b := hN N le_rfl
    have h1 : (Module.finrank ℚ (filteredCoordinateSpace p (N + 1)) : ℤ) = 1 * (N + 1 : ℕ) + b := hN (N + 1) (by omega)
    push_cast at h0 h1; omega
  have hUone : (1 : CoordinatePolynomial 3 ⧸ p) ∈ filteredCoordinateSpace p N :=
    Submodule.mem_map.mpr ⟨1, (mem_restrictTotalDegree _ _ _).mpr (by rw [totalDegree_one]; omega), by simp⟩
  have hmul (k : Fin 3) {u : CoordinatePolynomial 3 ⧸ p} (hu : u ∈ filteredCoordinateSpace p N) :
      (Ideal.Quotient.mk p) (X k) * u ∈ filteredCoordinateSpace p (N + 1) := by
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hu
    exact Submodule.mem_map.mpr ⟨X k * f, (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_mul _ _).trans (by rw [mem_restrictTotalDegree] at hf; rw [totalDegree_X]; omega)), by simp⟩
  choose c d hcd using fun k : Fin 3 =>
    affine_of_critical_growth_of_point (coordinatePoint p z hz)
      (filteredCoordinateSpace p N) (filteredCoordinateSpace p (N + 1))
      (filteredCoordinateSpace_mono p (by omega)) hUone hdim hj (fun _ => hmul j) (fun _ => hmul k)
  have hpoint (x : RatPoint 3) (hx : x ∈ idealZeroLocus p) (k : Fin 3) : x k = c k * x j + d k := by
    simpa only [coordinatePoint_mk, eval_X, map_add, map_smul, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] using congrArg (coordinatePoint p x hx) (hcd k)
  have hpoly (f : CoordinatePolynomial 3) (hf : f ∈ p) :
      MvPolynomial.aeval (fun k => Polynomial.C (z k) + Polynomial.C (c k) * Polynomial.X) f = 0 := by
    let φ : CoordinatePolynomial 3 →ₐ[ℚ] Polynomial ℚ :=
      MvPolynomial.aeval fun k => Polynomial.C (d k) + Polynomial.C (c k) * Polynomial.X
    have hcomp : (Polynomial.aeval ((Ideal.Quotient.mk p) (X j))).comp φ = Ideal.Quotient.mkₐ ℚ p :=
      MvPolynomial.algHom_ext fun k => by
        simp only [AlgHom.comp_apply, φ, aeval_X, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        rw [Ideal.Quotient.mkₐ_eq_mk, hcd k, Algebra.smul_def, add_comm]
    have hφ : φ f = 0 := (transcendental_iff_injective.mp hj) <| by
      change ((Polynomial.aeval _).comp φ) f = _; rw [hcomp]
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hf
    have htr : (Polynomial.aeval (Polynomial.C (z j) + Polynomial.X)).comp φ =
        MvPolynomial.aeval fun k => Polynomial.C (z k) + Polynomial.C (c k) * Polynomial.X :=
      MvPolynomial.algHom_ext fun k => by
        simp only [AlgHom.comp_apply, φ, aeval_X, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        rw [hpoint z hz k]; simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.algebraMap_eq]; ring
    rw [← htr, AlgHom.comp_apply, hφ, map_zero]
  refine ⟨c, Set.ext fun x => ⟨fun hx => ⟨x j - z j, funext fun k => by
      change x k = z k + (x j - z j) * c k; rw [hpoint x hx k, hpoint z hz k]; ring⟩,
    fun ⟨t, htx⟩ f hf => ?_⟩⟩
  subst x
  have he : (Polynomial.aeval t).comp (MvPolynomial.aeval fun k => Polynomial.C (z k) + Polynomial.C (c k) * Polynomial.X) =
      MvPolynomial.aeval (z + t • c) := MvPolynomial.algHom_ext fun k => by
    simp only [AlgHom.comp_apply, aeval_X, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]; ring
  have hz' := congrArg (Polynomial.aeval t) (hpoly f hf)
  rwa [← AlgHom.comp_apply, he, map_zero, MvPolynomial.aeval_eq_eval] at hz'

private lemma surface_line_projective_direction {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℤ) (L : Set (RatPoint (n + 1)))
    (hL : ∃ a v, L = rationalAffineLine a v)
    (hLf : L ⊆ zeroLocus (map (Int.castRingHom ℚ) f))
    {B : ℝ} (hB : 0 ≤ B) (hcount : 1 < count L B) :
    ∃ p : ProjectivePoint n,
      p ∈ projectiveZeroLocus (map (Int.castRingHom ℚ) (homogeneousComponent f.totalDegree f)) ∧
      (∃ a, L = rationalAffineLine a p.rep) ∧
      (count L B : ℝ) ≤ 4 * B / p.mulHeight := by
  classical
  obtain ⟨a, v, rfl⟩ := hL
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcount
  obtain ⟨hxB, s, hs⟩ := mem_integralPoints.mp hx
  obtain ⟨hyB, t, ht⟩ := mem_integralPoints.mp hy
  have hdif0 : y - x ≠ 0 := fun h => hxy (sub_eq_zero.mp h).symm
  obtain ⟨j₀, _⟩ := Function.ne_iff.mp hdif0
  obtain ⟨w, hw_div, hprim⟩ := Finset.extract_gcd (y - x) ⟨j₀, Finset.mem_univ j₀⟩
  let c := Finset.univ.gcd (y - x)
  have hwc (i) : (y - x) i = c * w i := hw_div i (Finset.mem_univ i)
  have hc0 : c ≠ 0 := fun h => hdif0 (funext fun i => by simpa [h] using hwc i)
  have hw0 : w ≠ 0 := fun h => hdif0 (funext fun i => by simpa [h] using hwc i)
  have hts : t - s ≠ 0 := fun h => hxy (funext fun i => Int.cast_injective (by
    change rationalPoint x i = rationalPoint y i; rw [hs, ht, sub_eq_zero.mp h]))
  have hline : rationalAffineLine a v = rationalAffineLine (rationalPoint x) (rationalPoint w) := by
    have h1 : rationalPoint y - rationalPoint x = (t - s) • v := funext fun j => by
      change rationalPoint y j - rationalPoint x j = _; rw [ht, hs]; dsimp; ring
    have h2 : rationalPoint y - rationalPoint x = (c : ℚ) • rationalPoint w := funext fun i => by
      change (y i : ℚ) - x i = (c : ℚ) * w i; exact_mod_cast hwc i
    rw [← rationalAffineLine_shift a v s, ← hs, ← rationalAffineLine_smul _ _ hts,
      ← h1, h2, rationalAffineLine_smul _ _ (by exact_mod_cast hc0)]
  let H : ℕ := Finset.univ.sup fun j => (w j).natAbs
  obtain ⟨jw, hjw0⟩ := Function.ne_iff.mp hw0
  have hHpos : 0 < H :=
    (Int.natAbs_pos.mpr hjw0).trans_le (Finset.le_sup (f := fun j => (w j).natAbs) (Finset.mem_univ jw))
  obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (n + 1))) ⟨jw, Finset.mem_univ jw⟩
    fun j => (w j).natAbs
  have hj : |(w j : ℝ)| = H := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using (show ((w j).natAbs : ℝ) = H by exact_mod_cast hj_eq.symm)
  have hheight : (H : ℝ) ≤ 2 * B := by
    rw [← hj]
    have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
    have hmul : |(w j : ℝ)| ≤ |(c : ℝ) * (w j : ℝ)| := by rw [abs_mul]; nlinarith [abs_nonneg (w j : ℝ)]
    have heq : ((y j : ℝ) - x j) = (c : ℝ) * w j := by exact_mod_cast hwc j
    exact hmul.trans (by rw [← heq]; exact (abs_sub _ _).trans (by linarith [hyB j, hxB j]))
  let p := Projectivization.mk ℚ (rationalPoint w) (rationalPoint_ne_zero hw0)
  have hph : p.mulHeight = (H : ℝ) := by
    rw [projective_height_primitive w hw0 hprim]
    have hsup : (⨆ k, |w k| : ℤ) = (H : ℤ) := le_antisymm
      (ciSup_le fun k => by
        simpa only [H, Int.natCast_natAbs] using
          (Nat.cast_le (α := ℤ).mpr (Finset.le_sup (f := fun k => (w k).natAbs) (Finset.mem_univ k))))
      ((show |w j| = (H : ℤ) by exact_mod_cast hj) ▸ le_ciSup (Finite.bddAbove_range fun k => |w k|) j)
    rw [hsup, Int.cast_natCast]
  have hp0 : 0 < p.mulHeight := hph ▸ by exact_mod_cast hHpos
  have hpoly : affineLinePolynomial (rationalPoint x) (rationalPoint w) (map (Int.castRingHom ℚ) f) = 0 :=
    Polynomial.zero_of_eval_zero _ fun u => by rw [eval_affineLinePolynomial]; exact hLf (hline ▸ ⟨u, rfl⟩)
  have hzero : eval (rationalPoint w) (map (Int.castRingHom ℚ) (homogeneousComponent f.totalDegree f)) = 0 := by
    have hc := affineLinePolynomial_top_coefficient (rationalPoint x) (rationalPoint w)
      (map (Int.castRingHom ℚ) f) f.totalDegree (totalDegree_map_le _ _)
    rw [hpoly, Polynomial.coeff_zero, ← map_homogeneousComponent] at hc; exact hc.symm
  obtain ⟨u₀, hu₀⟩ := (Projectivization.mk_eq_mk_iff ℚ (rationalPoint w) p.rep
    (rationalPoint_ne_zero hw0) p.rep_nonzero).mp p.mk_rep.symm
  refine ⟨p, (mem_projectiveZeroLocus_mk ((homogeneousComponent_isHomogeneous _ _).map _) _ _).mpr hzero,
    ⟨rationalPoint x, hline.trans (by rw [← hu₀]; exact rationalAffineLine_smul _ _ u₀.ne_zero)⟩, ?_⟩
  rw [hline]
  let S := integralPoints (rationalAffineLine (rationalPoint x) (rationalPoint w)) B
  obtain ⟨coeffs, hbez⟩ := Finset.gcd_eq_sum_mul Finset.univ w
  have hbezQ : (∑ i, (w i : ℚ) * coeffs i) = 1 := by exact_mod_cast (hbez.symm.trans hprim)
  have hrep (q : S) : ∃ k : ℤ, ∀ i, q.1 i = x i + k * w i := by
    obtain ⟨u, hu⟩ := (mem_integralPoints.mp q.2).2
    have hpu (i) : (q.1 i : ℚ) - x i = u * w i := by
      have hh := congrFun hu i; change (q.1 i : ℚ) = (x i : ℚ) + u * w i at hh; linarith
    refine ⟨∑ i, (q.1 i - x i) * coeffs i, fun i => Int.cast_injective (α := ℚ) ?_⟩
    have hu_eq : ((∑ i, (q.1 i - x i) * coeffs i : ℤ) : ℚ) = u := by
      push_cast; simp_rw [hpu]
      rw [show (∑ i, u * (w i : ℚ) * coeffs i) = u * ∑ i, (w i : ℚ) * coeffs i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hbezQ, mul_one]
    rw [Int.cast_add, Int.cast_mul, hu_eq]; exact congrFun hu i
  choose k hk using hrep
  have hkinj : Function.Injective k := fun q₁ q₂ h => Subtype.ext (funext fun i => by rw [hk q₁ i, hk q₂ i, h])
  let T : Finset ℤ := Finset.univ.image k
  have hcard : T.card = S.card := by rw [Finset.card_image_of_injective _ hkinj]; simp
  have hcnt : (count (rationalAffineLine (rationalPoint x) (rationalPoint w)) B : ℝ) ≤ 1 + 2 * B / p.mulHeight := by
    by_cases hT : T.Nonempty
    · obtain ⟨p1, _, hp1⟩ := Finset.mem_image.mp (T.min'_mem hT)
      obtain ⟨p2, _, hp2⟩ := Finset.mem_image.mp (T.max'_mem hT)
      have hmm := T.min'_le (T.max' hT) (T.max'_mem hT)
      have hspan : ((T.max' hT : ℝ) - (T.min' hT : ℝ)) * H ≤ 2 * B := by
        have he : (p2.1 j : ℝ) - p1.1 j = ((T.max' hT : ℝ) - T.min' hT) * w j := by
          rw [hk p2 j, hk p1 j, hp2, hp1]; push_cast; ring
        have habs := (abs_sub (p2.1 j : ℝ) (p1.1 j : ℝ)).trans
          (add_le_add ((mem_integralPoints.mp p2.2).1 j) ((mem_integralPoints.mp p1.2).1 j))
        rw [he, abs_mul, hj, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hmm))] at habs; linarith
      have hle := Finset.card_le_card (show T ⊆ Finset.Icc (T.min' hT) (T.max' hT) from
        fun z hz => Finset.mem_Icc.mpr ⟨T.min'_le z hz, T.le_max' z hz⟩)
      rw [Int.card_Icc] at hle
      have hcnt' : (S.card : ℝ) ≤ (T.max' hT : ℝ) - T.min' hT + 1 := by
        rw [← hcard]
        have hh : (T.card : ℤ) ≤ ((T.max' hT + 1 - T.min' hT).toNat : ℤ) := by exact_mod_cast hle
        rw [Int.toNat_of_nonneg (by omega)] at hh
        exact_mod_cast (show (T.card : ℤ) ≤ T.max' hT - T.min' hT + 1 by omega)
      have hdif : (T.max' hT : ℝ) - T.min' hT ≤ 2 * B / p.mulHeight := (le_div_iff₀ hp0).mpr (by rw [hph]; exact hspan)
      change (S.card : ℝ) ≤ _; linarith
    · have hS : S.card = 0 := by simpa only [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty] using hcard.symm
      change (S.card : ℝ) ≤ _; rw [hS, Nat.cast_zero]; positivity
  have htwo : 1 ≤ 2 * B / p.mulHeight := (le_div_iff₀ hp0).mpr (by simpa [hph] using hheight)
  rw [show 4 * B / p.mulHeight = 2 * B / p.mulHeight + 2 * B / p.mulHeight by ring]; linarith

private def directionalDerivative {R σ : Type*} [CommRing R] [Fintype σ]
    (v : σ → R) (f : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ i, C (v i) * pderiv i f

private lemma surface_directionalDerivative_ne_zero
    (f : MvPolynomial (Fin 3) ℤ) (hir : HasAbsIrreducibleTopForm f) (hd : 2 ≤ f.totalDegree)
    (v : Fin 3 → ℚ) (hv : v ≠ 0) :
    directionalDerivative v (map (Int.castRingHom ℚ) f) ≠ 0 := by
  classical
  let L := AlgebraicClosure ℚ
  let φ : ℚ →+* L := algebraMap ℚ L
  set d := f.totalDegree
  let fQ := map (Int.castRingHom ℚ) f
  let F := map φ (homogeneousComponent d fQ)
  have hF_ir : Irreducible F := by
    dsimp only [F, fQ]; rw [← map_homogeneousComponent, map_map]; convert hir using 1; congr 1
  have hF_hom : F.IsHomogeneous d := by
    dsimp only [F]; rw [map_homogeneousComponent]; exact homogeneousComponent_isHomogeneous _ _
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  let e : Fin 3 ≃ Fin 3 := Equiv.swap j 0
  let w : Fin 3 → L := fun i => φ (v (e.symm i))
  have hw0 : w 0 ≠ 0 := by simpa [w, e] using (map_ne_zero φ).mpr hj
  let F₁ := rename e F
  let t := homogeneousTranslation L (fun i => w i.succ / w 0)
  let G := t F₁
  intro hz
  have hpderiv_hom (i : Fin 3) :
      pderiv i (homogeneousComponent d fQ) = homogeneousComponent (d - 1) (pderiv i fQ) := by
    ext m
    rw [coeff_pderiv, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_pderiv]
    have he : (m + Finsupp.single i 1).degree = m.degree + 1 := by
      change (m + Finsupp.single i 1).sum (fun _ k => k) = m.sum (fun _ k => k) + 1
      rw [Finsupp.sum_add_index (by simp) (by intros; rfl)]; simp
    rw [he]
    by_cases hm : m.degree = d - 1 <;>
      [simp [hm, show d - 1 + 1 = d by omega]; simp [hm, show m.degree + 1 ≠ d by omega]]
  have hdz : directionalDerivative (fun i => φ (v i)) F = 0 := by
    have : directionalDerivative (fun i => φ (v i)) F =
        map φ (homogeneousComponent (d - 1) (directionalDerivative v fQ)) := by
      simp [directionalDerivative, F, pderiv_map, hpderiv_hom, homogeneousComponent_C_mul]
    rw [this, hz, map_zero, map_zero]
  have hdw : directionalDerivative w F₁ = 0 := by
    have : directionalDerivative w F₁ = rename e (directionalDerivative (fun i => φ (v i)) F) := by
      unfold directionalDerivative; rw [← e.sum_comp]
      simp [w, F₁, pderiv_rename e.injective]
    rw [this, hdz, map_zero]
  have hG0 : pderiv 0 G = 0 := by
    have hX (i : Fin 3) : C (w 0) * pderiv 0 (t (X i)) = C (w i) := by
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [t, homogeneousTranslation, homogeneousTranslationHom]
      · simp only [t, homogeneousTranslation, homogeneousTranslationHom, AlgEquiv.ofAlgHom_apply,
          aeval_X, Fin.cons_succ, map_add, pderiv_mul, pderiv_X_of_ne (Fin.succ_ne_zero k),
          pderiv_C, zero_mul, pderiv_X_self, mul_one, zero_add, ← C_mul, mul_div_cancel₀ _ hw0]
    have hch : C (w 0) * pderiv 0 G = t (directionalDerivative w F₁) := by
      rw [show pderiv 0 G = ∑ i, t (pderiv i F₁) * pderiv 0 (t (X i)) from
        MvPolynomial.pderiv_algHom t.toAlgHom F₁ 0, Finset.mul_sum]
      simp only [directionalDerivative, map_sum, map_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hC : t (C (w i)) = C (w i) := t.commutes _
      rw [hC, ← hX i]; ring
    rw [hdw, map_zero] at hch
    exact (mul_eq_zero.mp hch).resolve_left (by simpa using hw0)
  have hvars : ↑G.vars ⊆ Set.range (Fin.succ : Fin 2 → Fin 3) := by
    have hv0 := notMem_vars_of_pderiv_eq_zero hG0 fun n hn _ => Nat.cast_ne_zero.mpr hn.ne'
    intro i hi; refine Fin.cases (fun hi => (hv0 hi).elim) (fun k _ => ⟨k, rfl⟩) i hi
  obtain ⟨g, hg⟩ := exists_rename_eq_of_vars_subset_range G Fin.succ (Fin.succ_injective 2) hvars
  have hG_hom : G.IsHomogeneous d := homogeneousTranslation_homogeneous _ hF_hom.rename_isHomogeneous
  have hG_ir : Irreducible G :=
    (MulEquiv.irreducible_iff (f := t.toMulEquiv)).mpr
      ((MulEquiv.irreducible_iff (f := (renameEquiv L e).toMulEquiv)).mpr hF_ir)
  have hlinv (q : MvPolynomial (Fin 2) L) : eval₂Hom C (Fin.cons 0 X) (rename Fin.succ q) = q := by
    rw [eval₂Hom_rename, show Fin.cons (0 : MvPolynomial (Fin 2) L) X ∘ Fin.succ = X from funext fun _ => rfl]
    simp
  have hg_ir : Irreducible g := ⟨fun h => (hg ▸ hG_ir).not_isUnit (h.map (rename Fin.succ)),
    fun a b hab => ((hg ▸ hG_ir).isUnit_or_isUnit (by rw [hab, map_mul])).imp
      (fun ha => by simpa only [hlinv] using ha.map (eval₂Hom C (Fin.cons 0 X)))
      (fun hb => by simpa only [hlinv] using hb.map (eval₂Hom C (Fin.cons 0 X)))⟩
  have hghom : g.IsHomogeneous d := (IsHomogeneous.rename_isHomogeneous_iff (Fin.succ_injective 2)).mp (hg ▸ hG_hom)
  have hX := variable_not_dvd_irreducible_homogeneous g hghom hg_ir (by omega) 0
  have hu : Irreducible ((uniqueAlgEquiv L (Fin 1)) (affineChart 1 g)) :=
    (MulEquiv.irreducible_iff (f := (uniqueAlgEquiv L (Fin 1)).toMulEquiv)).mpr
      (affineChart_irreducible_of_not_variable_dvd g hghom hg_ir hX)
  have hh : ((uniqueAlgEquiv L (Fin 1)) (affineChart 1 g)).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible L hu)
  have hnat : ((uniqueAlgEquiv L (Fin 1)) (affineChart 1 g)).natDegree = (affineChart 1 g).totalDegree := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_)
      (Finset.sup_le fun m hm => ?_)
    · rw [coeff_uniqueAlgEquiv]
      exact coeff_eq_zero_of_totalDegree_lt (by change _ < (Finsupp.single _ k).degree; rwa [Finsupp.degree_single])
    · have hle := Polynomial.le_natDegree_of_ne_zero (p := uniqueAlgEquiv L (Fin 1) (affineChart 1 g)) (n := m default) <| by
        rw [coeff_uniqueAlgEquiv, ← Finsupp.unique_single m]; exact mem_support_iff.mp hm
      change m.degree ≤ _
      rwa [← Finsupp.degree_single (default : Fin 1) (m default), ← Finsupp.unique_single m] at hle
  rw [hnat, affineChart_degree_of_not_variable_dvd g hghom hX] at hh; omega

private def affinePlaneMap {K σ : Type*} [CommRing K] (a b c : σ → K) :
    MvPolynomial σ K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval (fun i => C (a i) + C (b i) * X 0 + C (c i) * X 1)

private def planeDirectionMatrix {K : Type*} [CommRing K] (b c v : Fin 3 → K) :
    Matrix (Fin 3) (Fin 3) K :=
  fun i j => ![b i, c i, v i] j

private lemma exists_surface_transverse_plane
    (f : MvPolynomial (Fin 3) ℤ) (hir : AbsolutelyIrreducible f)
    (hd : 0 < f.totalDegree) (v : Fin 3 → ℚ) (hv : v ≠ 0)
    (g : MvPolynomial (Fin 3) ℚ) (hg : g ≠ 0) :
    ∃ a b c : Fin 3 → ℚ,
      (planeDirectionMatrix b c v).det ≠ 0 ∧
      Irreducible (affinePlaneMap a b c (map (Int.castRingHom ℚ) f)) ∧
      (affinePlaneMap a b c (map (Int.castRingHom ℚ) f)).totalDegree = f.totalDegree ∧
      affinePlaneMap a b c g ≠ 0 := by
  classical
  let D : MvPolynomial (PlaneParameters (Fin 3)) ℚ :=
    (planeDirectionMatrix (fun i => X (i, 1)) (fun i => X (i, 2)) (fun i => C (v i))).det
  have hDeval (u : PlaneParameters (Fin 3) → ℚ) :
      eval u D = (planeDirectionMatrix (fun i => u (i, 1)) (fun i => u (i, 2)) v).det := by
    rw [RingHom.map_det]; congr 1; ext i j; fin_cases j <;> simp [planeDirectionMatrix]
  have hD : D ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    intro he
    have hz (b c : Fin 3 → ℚ) : (planeDirectionMatrix b c v).det = 0 := by
      have := congrArg (eval (fun i : PlaneParameters (Fin 3) => ![0, b i.1, c i.1] i.2)) he
      rwa [hDeval, map_zero] at this
    fin_cases j
    · exact hj (by simpa [planeDirectionMatrix, Matrix.det_fin_three] using hz ![0, 1, 0] ![0, 0, 1])
    · exact hj (by simpa [planeDirectionMatrix, Matrix.det_fin_three] using hz ![1, 0, 0] ![0, 0, 1])
    · exact hj (by simpa [planeDirectionMatrix, Matrix.det_fin_three] using hz ![1, 0, 0] ![0, 1, 0])
  let P := D * rename (fun i : Fin 3 => (i, (0 : Fin 3))) g
  have hP : P ≠ 0 := mul_ne_zero hD
    ((map_ne_zero_iff _ (rename_injective _ fun _ _ h => congrArg Prod.fst h)).mpr hg)
  let e : Fin 3 ≃ Option (Fin 2) := finSuccEquiv' 0
  let ep : PlaneParameters (Fin 3) ≃ PlaneParameters (Option (Fin 2)) := Equiv.prodCongr e (.refl _)
  let F := rename e f
  have hF : AbsolutelyIrreducible F := by
    rw [AbsolutelyIrreducible, show F = rename e f from rfl, map_rename]
    exact (MulEquiv.irreducible_iff (f := renameEquiv _ e)).mpr hir
  have hFd : F.totalDegree = f.totalDegree := totalDegree_renameEquiv e f
  obtain ⟨PZ, t, _, ht, hmodel⟩ := exists_primitive_integer_model P hP
  have hPZ : PZ ≠ 0 := fun h => by
    rw [h, map_zero] at hmodel; exact mul_ne_zero (C_eq_zero.not.mpr ht) hP hmodel.symm
  obtain ⟨u, _, hu, _, hdeg, hgood⟩ := exists_integer_geometrically_good_plane_avoiding F hF
    (hFd ▸ hd) (rename ep PZ) ((map_ne_zero_iff _ (rename_injective ep ep.injective)).mpr hPZ)
  let a : Fin 3 → ℤ := fun i => u (e i, 0)
  let b : Fin 3 → ℤ := fun i => u (e i, 1)
  let c : Fin 3 → ℤ := fun i => u (e i, 2)
  let q := affinePlaneMap a b c f
  have hsec : universalPlaneSection F u = bivariatePolynomialEquiv ℤ q := by
    have he : eval u = planeParameterEval (RingHom.id ℤ)
        (fun i => u (i, 0)) (fun i => u (i, 1)) (fun i => u (i, 2)) :=
      MvPolynomial.ringHom_ext (fun _ => by simp [planeParameterEval])
        (fun ⟨_, j⟩ => by fin_cases j <;> simp [planeParameterEval])
    rw [universalPlaneSection, he, universalPlanePolynomial_specialize]
    congr 1; change eval₂Hom _ _ (rename e f) = eval₂Hom _ _ f
    simp only [eval₂Hom_rename, Function.comp_def]; rfl
  rw [hsec, bivariatePolynomialEquiv_map] at hgood hdeg
  have hqir : AbsolutelyIrreducible q := (MulEquiv.irreducible_iff (f := bivariatePolynomialEquiv _)).mp hgood
  have hqd : q.totalDegree = f.totalDegree := by
    rw [bivariateTotalDegree_equiv, totalDegree_map_of_injective Int.cast_injective, hFd] at hdeg; exact hdeg
  have hmap_ap : map (Int.castRingHom ℚ) q =
      affinePlaneMap (Int.castRingHom ℚ ∘ a) (Int.castRingHom ℚ ∘ b) (Int.castRingHom ℚ ∘ c)
        (map (Int.castRingHom ℚ) f) := by
    have he : (map (Int.castRingHom ℚ)).comp (affinePlaneMap a b c).toRingHom =
        (affinePlaneMap (Int.castRingHom ℚ ∘ a) (Int.castRingHom ℚ ∘ b)
          (Int.castRingHom ℚ ∘ c)).toRingHom.comp (map (Int.castRingHom ℚ)) :=
      MvPolynomial.ringHom_ext (fun _ => by simp [affinePlaneMap]) (fun _ => by simp [affinePlaneMap])
    exact RingHom.congr_fun he f
  have havoid : eval (fun i : PlaneParameters (Fin 3) =>
      ![(Int.castRingHom ℚ ∘ a) i.1, (Int.castRingHom ℚ ∘ b) i.1, (Int.castRingHom ℚ ∘ c) i.1] i.2) P ≠ 0 := by
    have h1 : (Int.castRingHom ℚ) (eval (fun i : PlaneParameters (Fin 3) => ![a i.1, b i.1, c i.1] i.2) PZ) ≠ 0 :=
      (map_ne_zero_iff _ Int.cast_injective).mpr (by
        rw [show (fun i : PlaneParameters (Fin 3) => ![a i.1, b i.1, c i.1] i.2) = u ∘ ep from
          funext fun ⟨_, j⟩ => by fin_cases j <;> rfl]
        simpa [eval_rename] using hu)
    rw [map_eval] at h1
    have h2 : eval (fun i : PlaneParameters (Fin 3) =>
        ![(Int.castRingHom ℚ ∘ a) i.1, (Int.castRingHom ℚ ∘ b) i.1, (Int.castRingHom ℚ ∘ c) i.1] i.2)
        (map (Int.castRingHom ℚ) PZ) ≠ 0 := by
      convert h1 using 1; congr 2; funext ⟨_, j⟩; fin_cases j <;> rfl
    rw [hmodel, map_mul, eval_C] at h2; exact (mul_ne_zero_iff.mp h2).2
  rw [show P = D * _ from rfl, map_mul, hDeval, eval_rename] at havoid
  obtain ⟨htrans, hbase⟩ := mul_ne_zero_iff.mp havoid
  refine ⟨Int.castRingHom ℚ ∘ a, Int.castRingHom ℚ ∘ b, Int.castRingHom ℚ ∘ c, htrans,
    hmap_ap ▸ rational_irreducible_of_charZero_map q hqir,
    hmap_ap ▸ (rational_map_totalDegree q).trans hqd, fun hz => ?_⟩
  have hh : eval (0 : Fin 2 → ℚ) (affinePlaneMap (Int.castRingHom ℚ ∘ a) (Int.castRingHom ℚ ∘ b)
      (Int.castRingHom ℚ ∘ c) g) = eval (Int.castRingHom ℚ ∘ a) g := by
    have he : (eval (0 : Fin 2 → ℚ)).comp (affinePlaneMap (Int.castRingHom ℚ ∘ a) (Int.castRingHom ℚ ∘ b)
        (Int.castRingHom ℚ ∘ c)).toRingHom = eval (Int.castRingHom ℚ ∘ a) :=
      MvPolynomial.ringHom_ext (fun _ => by simp [affinePlaneMap]) (fun _ => by simp [affinePlaneMap])
    exact RingHom.congr_fun he g
  rw [hz, map_zero] at hh; exact hbase hh.symm

private lemma surface_parallel_lines_card_le
    (f : MvPolynomial (Fin 3) ℤ) (hir : HasAbsIrreducibleTopForm f) (hd : 2 ≤ f.totalDegree)
    (v : RatPoint 3) (hv : v ≠ 0) (S : Finset (Set (RatPoint 3)))
    (hlines : ∀ L ∈ S, ∃ a, L = rationalAffineLine a v)
    (hSf : ∀ L ∈ S, L ⊆ zeroLocus (map (Int.castRingHom ℚ) f)) :
    S.card ≤ f.totalDegree * (f.totalDegree - 1) := by
  classical
  let g := directionalDerivative v (map (Int.castRingHom ℚ) f)
  have hg : g ≠ 0 := surface_directionalDerivative_ne_zero f hir hd v hv
  have hgdeg : g.totalDegree ≤ f.totalDegree - 1 := by
    have : g.totalDegree ≤ (map (Int.castRingHom ℚ) f).totalDegree - 1 :=
      totalDegree_finsetSum_le fun i _ =>
        (totalDegree_mul _ _).trans (by simpa using pderiv_totalDegree_le _ i)
    rwa [rational_map_totalDegree] at this
  choose x hx using fun L : S => hlines L.val L.property
  obtain ⟨a, b, c, hdet, hF, hFd, hG⟩ := exists_surface_transverse_plane f
    (absolute_irreducible_of_top_homogeneousComponent_irreducible f hir) (by omega) v hv g hg
  have hdeg_ap (q : MvPolynomial (Fin 3) ℚ) : (affinePlaneMap a b c q).totalDegree ≤ q.totalDegree := by
    apply linear_eval₂_totalDegree_le (RingHom.id ℚ) _ _ q
    intro i
    exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (by simp)
      ((totalDegree_mul _ _).trans (by simp)))) ((totalDegree_mul _ _).trans (by simp)))
  have heval_ap (q : MvPolynomial (Fin 3) ℚ) (z : Fin 2 → ℚ) :
      eval z (affinePlaneMap a b c q) = eval (fun i => a i + b i * z 0 + c i * z 1) q := by
    have he : (eval z).comp (affinePlaneMap a b c).toRingHom = eval (fun i => a i + b i * z 0 + c i * z 1) :=
      MvPolynomial.ringHom_ext (fun _ => by simp [affinePlaneMap]) (fun _ => by simp [affinePlaneMap])
    exact RingHom.congr_fun he q
  have hinter (L : S) : ∃ (z : Fin 2 → ℚ) (t : ℚ), (fun i => a i + b i * z 0 + c i * z 1) = x L + t • v := by
    obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)) (x L - a)
    refine ⟨![w 0, w 1], -w 2, funext fun i => ?_⟩
    have hi := congrFun hw i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, planeDirectionMatrix] at hi
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  choose z t hzt using hinter
  have hz : Function.Injective z := fun L M he => Subtype.ext <| by
    rw [hx L, hx M, ← rationalAffineLine_shift (x L) v (t L), ← hzt L, he, hzt M, rationalAffineLine_shift]
  have hFG : ¬affinePlaneMap a b c (map (Int.castRingHom ℚ) f) ∣ affinePlaneMap a b c g := by
    rintro ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun h => hG (by rw [hq, h, mul_zero])
    have := hdeg_ap g
    rw [hq, totalDegree_mul_of_isDomain hF.ne_zero hq0, hFd] at this; omega
  have hder (u : RatPoint 3) (q : CoordinatePolynomial 3) :
      Polynomial.derivative (affineLinePolynomial u v q) =
        affineLinePolynomial u v (directionalDerivative v q) := by
    induction q using MvPolynomial.induction_on with
    | C r => simp [affineLinePolynomial, directionalDerivative]
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂, directionalDerivative, mul_add, Finset.sum_add_distrib]
    | mul_X p₁ j h₁ =>
      have hmul : directionalDerivative v (p₁ * X j) = directionalDerivative v p₁ * X j + p₁ * C (v j) := by
        simp only [directionalDerivative, pderiv_mul, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        · simp [mul_comm]
      rw [map_mul, Polynomial.derivative_mul, h₁, hmul, map_add, map_mul, map_mul]
      simp [affineLinePolynomial]
  have hcnt := plane_common_zeros_card_le _ _ hF hFG z hz
    (fun L => by rw [heval_ap, hzt L]; exact hSf L.val L.property (hx L ▸ ⟨t L, rfl⟩))
    (fun L => by
      rw [heval_ap, hzt L]
      have hpoly : affineLinePolynomial (x L) v (map (Int.castRingHom ℚ) f) = 0 :=
        Polynomial.zero_of_eval_zero _ fun u => by
          rw [eval_affineLinePolynomial]; exact (hx L ▸ hSf L.val L.property) ⟨u, rfl⟩
      have hdL := hder (x L) (map (Int.castRingHom ℚ) f)
      rw [hpoly, Polynomial.derivative_zero] at hdL
      change eval (x L + t L • v) g = 0
      rw [← eval_affineLinePolynomial, ← hdL]; simp)
  rw [Fintype.card_coe, hFd] at hcnt
  exact hcnt.trans (Nat.mul_le_mul_left _ ((hdeg_ap g).trans hgdeg))

private lemma integer_projective_plane_reciprocal_height_sum
    {d : ℕ} (hd : 3 ≤ d) (F : MvPolynomial (Fin 3) ℤ) (hF : F.IsHomogeneous d)
    (hir : AbsolutelyIrreducible F) (s : Finset (ProjectivePoint 2))
    (hs : ∀ x ∈ s, x ∈ projectiveZeroLocus (map (Int.castRingHom ℚ) F)) :
    ∑ x ∈ s, 1 / x.mulHeight ≤ 9 * projectivePlaneAbsoluteConstant * (d : ℝ) ^ 4 := by
  classical
  have hC := projectivePlaneAbsoluteConstant_pos
  set M := projectivePlaneAbsoluteConstant * (d : ℝ) ^ 4
  have hM : 0 ≤ M := by positivity
  have hcnt (k : ℕ) : ((s.filter fun x => x.mulHeight ≤ (8 : ℝ) ^ k).card : ℝ) ≤ M * 4 ^ k := by
    have hB : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
    have hc : ((s.filter fun x => x.mulHeight ≤ (8 : ℝ) ^ k).card : ℝ) ≤
        projectiveCount (projectiveZeroLocus (map (Int.castRingHom ℚ) F)) ((8 : ℝ) ^ k) := by
      exact_mod_cast Finset.card_le_card fun x hx =>
        mem_projectivePoints.mpr ⟨(Finset.mem_filter.mp hx).2, hs x (Finset.mem_filter.mp hx).1⟩
    have h8 : ((8 : ℝ) ^ k) ^ (2 / (d : ℝ)) ≤ (4 : ℝ) ^ k := by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
      have h1 : ((8 : ℝ) ^ k) ^ (2 / (d : ℝ)) ≤ ((8 : ℝ) ^ k) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hB ((div_le_div_iff₀ hd0 (by norm_num)).mpr (by linarith))
      have h2 : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      exact h1.trans_eq (by
        rw [← Real.rpow_natCast_mul (by norm_num), mul_comm (k : ℝ),
          Real.rpow_mul_natCast (by norm_num), h2])
    exact (hc.trans (projective_plane_equation_bound _ (hF.map _) (by omega)
      (rational_irreducible_of_charZero_map F hir) hB)).trans (by gcongr)
  have hgeom : ∀ (N : ℕ) (s : Finset (ProjectivePoint 2)),
      (∀ x ∈ s, x.mulHeight ≤ (8 : ℝ) ^ N) →
      (∀ k : ℕ, ((s.filter fun x => x.mulHeight ≤ (8 : ℝ) ^ k).card : ℝ) ≤ M * 4 ^ k) →
      ∑ x ∈ s, 1 / x.mulHeight ≤ 9 * M - 8 * M * (1 / 2 : ℝ) ^ N := by
    intro N
    induction N with
    | zero =>
      intro s hmax hc
      have hsum : ∑ x ∈ s, 1 / x.mulHeight = s.card := by
        calc _ = ∑ _x ∈ s, (1 : ℝ) := Finset.sum_congr rfl fun x hx => by
              have : x.mulHeight = 1 := le_antisymm (by simpa using hmax x hx) x.one_le_mulHeight
              simp [this]
          _ = _ := by simp
      have := hc 0
      rw [Finset.filter_eq_self.mpr hmax, pow_zero, mul_one] at this; linarith
    | succ N ih =>
      intro s hmax hc
      set t := s.filter fun x => x.mulHeight ≤ (8 : ℝ) ^ N
      set u := s.filter fun x => ¬x.mulHeight ≤ (8 : ℝ) ^ N
      have ht := ih t (fun _ hx => (Finset.mem_filter.mp hx).2) fun k =>
        (show ((t.filter fun x => x.mulHeight ≤ (8 : ℝ) ^ k).card : ℝ) ≤
            ((s.filter fun x => x.mulHeight ≤ (8 : ℝ) ^ k).card : ℝ) by
          exact_mod_cast Finset.card_le_card fun x hx => by
            simp only [t, Finset.mem_filter] at hx ⊢; exact ⟨hx.1.1, hx.2⟩).trans (hc k)
      have hscard : (s.card : ℝ) ≤ M * 4 ^ (N + 1) := by
        simpa [Finset.filter_eq_self.mpr hmax] using hc (N + 1)
      have hu : ∑ x ∈ u, 1 / x.mulHeight ≤ 4 * M * (1 / 2 : ℝ) ^ N := calc
        _ ≤ ∑ _x ∈ u, 1 / (8 : ℝ) ^ N := Finset.sum_le_sum fun x hx =>
            one_div_le_one_div_of_le (by positivity) (le_of_not_ge (Finset.mem_filter.mp hx).2)
        _ = u.card / (8 : ℝ) ^ N := by simp [div_eq_mul_inv]
        _ ≤ s.card / (8 : ℝ) ^ N := by
            have : (u.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ s)
            gcongr
        _ ≤ M * 4 ^ (N + 1) / (8 : ℝ) ^ N := by gcongr
        _ = 4 * M * ((4 : ℝ) / 8) ^ N := by rw [pow_succ, div_pow]; ring
        _ = 4 * M * (1 / 2 : ℝ) ^ N := by norm_num
      have := Finset.sum_filter_add_sum_filter_not s (fun x => x.mulHeight ≤ (8 : ℝ) ^ N)
        (fun x => 1 / x.mulHeight)
      rw [pow_succ]; linarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ x ∈ s, x.mulHeight) (by norm_num : (1 : ℝ) < 8)
  have := hgeom N s (fun x hx => (Finset.single_le_sum (fun y _ => zero_le_one.trans y.one_le_mulHeight) hx).trans hN.le) hcnt
  have : 0 ≤ 8 * M * (1 / 2 : ℝ) ^ N := by positivity
  linarith

theorem surface_degree_one_component_contribution :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : MvPolynomial (Fin 3) ℤ,
      HasAbsIrreducibleTopForm f →
      3 ≤ f.totalDegree → ∀ B : ℝ, 0 ≤ B →
      ∀ S : Finset (Ideal (CoordinatePolynomial 3)),
      (∀ P ∈ S, P.IsPrime ∧ P.height = 2 ∧ HasAffineCurveDegree P 1) →
      (∀ P ∈ S, map (Int.castRingHom ℚ) f ∈ P) →
      (count (⋃ P ∈ S, idealZeroLocus P) B : ℝ) ≤
        C * (f.totalDegree : ℝ) ^ 6 * B + S.card := by
  classical
  have hC := projectivePlaneAbsoluteConstant_pos
  refine ⟨36 * projectivePlaneAbsoluteConstant, by positivity, fun f hir hd B hB S hcurve hSf => ?_⟩
  let T := S.filter fun P => (idealZeroLocus P).Nonempty
  let lines := T.image idealZeroLocus
  have hcover : (⋃ P ∈ S, idealZeroLocus P) = ⋃ L ∈ lines, L := by
    ext x; constructor
    · intro hx; obtain ⟨P, hx⟩ := Set.mem_iUnion.mp hx; obtain ⟨hPS, hxP⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨idealZeroLocus P,
        Set.mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨P, Finset.mem_filter.mpr ⟨hPS, x, hxP⟩, rfl⟩, hxP⟩⟩
    · intro hx; obtain ⟨L, hx⟩ := Set.mem_iUnion.mp hx; obtain ⟨hLs, hxL⟩ := Set.mem_iUnion.mp hx
      obtain ⟨P, hPT, rfl⟩ := Finset.mem_image.mp hLs
      exact Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨(Finset.mem_filter.mp hPT).1, hxL⟩⟩
  have hlines (L : Set (RatPoint 3)) (hL : L ∈ lines) : ∃ a v, L = rationalAffineLine a v := by
    obtain ⟨P, hPT, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨hPS, z, hz⟩ := Finset.mem_filter.mp hPT
    obtain ⟨hp, hht, hdeg⟩ := hcurve P hPS
    obtain ⟨v, he⟩ := degree_one_zeroLocus_eq_rationalAffineLine P hht hdeg z hz
    exact ⟨z, v, he⟩
  have hsurface (L : Set (RatPoint 3)) (hL : L ∈ lines) : L ⊆ zeroLocus (map (Int.castRingHom ℚ) f) := by
    obtain ⟨P, hPT, rfl⟩ := Finset.mem_image.mp hL
    exact fun x hx => hx _ (hSf P (Finset.mem_filter.mp hPT).1)
  set t := lines.filter fun L => 1 < count L B
  have hdir (L : Set (RatPoint 3)) (hL : L ∈ t) :=
    surface_line_projective_direction f L (hlines L (Finset.mem_filter.mp hL).1)
      (hsurface L (Finset.mem_filter.mp hL).1) hB (Finset.mem_filter.mp hL).2
  let p (L : Set (RatPoint 3)) : ProjectivePoint 2 :=
    if hL : L ∈ t then (hdir L hL).choose else Classical.choice inferInstance
  have hp (L : Set (RatPoint 3)) (hL : L ∈ t) :
      p L ∈ projectiveZeroLocus (map (Int.castRingHom ℚ) (homogeneousComponent f.totalDegree f)) ∧
      (∃ a, L = rationalAffineLine a (p L).rep) ∧
      (count L B : ℝ) ≤ 4 * B / (p L).mulHeight := by
    simpa only [p, dite_eq_left hL] using (hdir L hL).choose_spec
  have hfib (q : ProjectivePoint 2) (_ : q ∈ t.image p) :
      ((t.filter fun L => p L = q).card : ℝ) ≤ (f.totalDegree : ℝ) ^ 2 := by
    have hc := surface_parallel_lines_card_le f hir (by omega) q.rep q.rep_nonzero
      (t.filter fun L => p L = q)
      (fun L hL => by obtain ⟨hLt, rfl⟩ := Finset.mem_filter.mp hL; exact (hp L hLt).2.1)
      (fun L hL => hsurface L (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1)
    exact_mod_cast hc.trans (by nlinarith [Nat.sub_le f.totalDegree 1] : f.totalDegree * (f.totalDegree - 1) ≤ f.totalDegree ^ 2)
  have himage : ∑ q ∈ t.image p, 1 / q.mulHeight ≤ 9 * projectivePlaneAbsoluteConstant * (f.totalDegree : ℝ) ^ 4 :=
    integer_projective_plane_reciprocal_height_sum hd _ (homogeneousComponent_isHomogeneous _ _) hir _ fun q hq => by
      obtain ⟨L, hLt, rfl⟩ := Finset.mem_image.mp hq; exact (hp L hLt).1
  have hsum : ∑ L ∈ t, 1 / (p L).mulHeight ≤ 9 * projectivePlaneAbsoluteConstant * (f.totalDegree : ℝ) ^ 6 := calc
    _ = ∑ q ∈ t.image p, ∑ L ∈ t.filter (fun L => p L = q), 1 / (p L).mulHeight :=
        (Finset.sum_fiberwise_of_maps_to (fun _ hx => Finset.mem_image_of_mem p hx) _).symm
    _ ≤ ∑ q ∈ t.image p, (f.totalDegree : ℝ) ^ 2 * (1 / q.mulHeight) := Finset.sum_le_sum fun q hq => by
        rw [Finset.sum_congr rfl fun L hL => by rw [(Finset.mem_filter.mp hL).2], Finset.sum_const, nsmul_eq_mul]
        gcongr; exact hfib q hq
    _ = (f.totalDegree : ℝ) ^ 2 * ∑ q ∈ t.image p, 1 / q.mulHeight := (Finset.mul_sum _ _ _).symm
    _ ≤ (f.totalDegree : ℝ) ^ 2 * (9 * projectivePlaneAbsoluteConstant * (f.totalDegree : ℝ) ^ 4) := by gcongr
    _ = _ := by ring
  have hgood : ∑ L ∈ t, (count L B : ℝ) ≤ 36 * projectivePlaneAbsoluteConstant * (f.totalDegree : ℝ) ^ 6 * B := calc
    _ ≤ ∑ L ∈ t, 4 * B / (p L).mulHeight := Finset.sum_le_sum fun L hL => (hp L hL).2.2
    _ = 4 * B * ∑ L ∈ t, 1 / (p L).mulHeight := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 4 * B * (9 * projectivePlaneAbsoluteConstant * (f.totalDegree : ℝ) ^ 6) := by gcongr
    _ = _ := by ring
  have hbad : ∑ L ∈ lines.filter (fun L => ¬1 < count L B), (count L B : ℝ) ≤ lines.card := calc
    _ ≤ ∑ _L ∈ lines.filter (fun L => ¬1 < count L B), (1 : ℝ) := Finset.sum_le_sum fun L hL => by
        exact_mod_cast Nat.le_of_not_gt (Finset.mem_filter.mp hL).2
    _ = (lines.filter fun L => ¬1 < count L B).card := by simp
    _ ≤ lines.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hcard : (lines.card : ℝ) ≤ S.card := by
    exact_mod_cast Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hall : ∑ L ∈ lines, (count L B : ℝ) ≤ 36 * projectivePlaneAbsoluteConstant * (f.totalDegree : ℝ) ^ 6 * B + S.card := by
    have := Finset.sum_filter_add_sum_filter_not lines (fun L => 1 < count L B) (fun L => (count L B : ℝ))
    linarith
  rw [hcover]
  exact (by exact_mod_cast count_biUnion_finset_le lines id B : (count (⋃ L ∈ lines, L) B : ℝ) ≤ _).trans hall

end
end CCDN
