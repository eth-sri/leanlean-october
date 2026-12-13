/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Hilbert.FilteredComponentDegreeBudget
import CCDN.Algebra.PolynomialSection
import CCDN.Algebra.PointSeparation
import CCDN.ForMathlib.MvPolynomial
import CCDN.Height.ProjectiveIntegerHeight
import CCDN.Surface.DirectionSum
import CCDN.Surface.DirectionalDerivative
import CCDN.Surface.TopFormIrreducibility
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount

/-! # Degree-one components

Two distinct points determine a degree-one prime curve: any linear relation
on the pair cuts it in more points than the degree bound, so holds identically.
We count directions on the leading form and bound the number of components
parallel to any direction by the degree budget for the directional derivative. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- The number of integral points of height at most `B` on a finite union of sets is at most
the sum of the numbers of such points on the individual sets. -/
theorem count_biUnion_finset_le {n : ℕ} {ι : Type*}
    (s : Finset ι) (X : ι → Set (RatPoint n)) (B : ℝ) :
    count (⋃ i ∈ s, X i) B ≤ ∑ i ∈ s, count (X i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [count, integralPoints]
  | @insert i s hi ih =>
    simpa only [Finset.set_biUnion_insert, Finset.sum_insert hi] using
      (count_union_le (X i) (⋃ j ∈ s, X j) B).trans (Nat.add_le_add_left ih _)

private lemma linear_relations {I : Ideal (CoordinatePolynomial 3)} [I.IsPrime]
    (hd : HasAffineCurveDegree I 1) (x y : RatPoint 3)
    (hx : x ∈ idealZeroLocus I) (hy : y ∈ idealZeroLocus I) (hne : x ≠ y)
    (g : CoordinatePolynomial 3) (hg : g.totalDegree ≤ 1)
    (hxg : eval x g = 0) (hyg : eval y g = 0) : g ∈ I := by
  by_contra h
  have := polynomial_section_card_le_degree I 1 hd g h 1 hg (fun b : Bool => if b then x else y)
    (by intro a b; cases a <;> cases b <;> simp [hne, hne.symm])
    (by intro b; cases b <;> assumption) (by intro b; cases b <;> assumption)
  simp at this

/-- A nontrivial chord gives a parameterization of the entire prime curve. -/
private lemma chord {I : Ideal (CoordinatePolynomial 3)} [I.IsPrime]
    (hd : HasAffineCurveDegree I 1) (x y : RatPoint 3)
    (hx : x ∈ idealZeroLocus I) (hy : y ∈ idealZeroLocus I) (hne : x ≠ y)
    (v : RatPoint 3) (c : ℚˣ) (hc : (c : ℚ) • v = y - x) :
    (∀ g, g ∈ I ↔ affineLinePolynomial x v g = 0) ∧
      ∀ z ∈ idealZeroLocus I, ∃ t : ℚ, z = x + t • v := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  let T := C ((c : ℚ) / (y j - x j)) * (X j - C (x j))
  have hT : T.totalDegree ≤ 1 := (totalDegree_mul _ _).trans (by
    simp only [totalDegree_C, zero_add]
    exact (totalDegree_sub _ _).trans (by simp))
  have hxT : eval x T = 0 := by simp [T]
  have hyT : eval y T = c := by simp [T, div_mul_cancel₀ _ (sub_ne_zero.mpr hj.symm)]
  have hl (k) : X k - (C (x k) + C (v k) * T) ∈ I := by
    apply linear_relations hd x y hx hy hne
    · apply (totalDegree_sub _ _).trans
      have hadd := totalDegree_add (C (x k)) (C (v k) * T)
      have := totalDegree_mul (C (v k)) T
      simp only [totalDegree_C, totalDegree_X] at *
      omega
    · simp [hxT]
    have h : (c : ℚ) * v k = y k - x k := congrFun hc k
    simp [hyT]; linarith
  let t := Ideal.Quotient.mk I T
  have ht : Transcendental ℚ t := by
    intro h
    have hne' : t ≠ 0 := fun h0 => c.ne_zero (hyT.symm.trans (hy _ (Ideal.Quotient.eq_zero_iff_mem.mp h0)))
    have hu := (h.isIntegral.isUnit hne').map (coordinatePoint I x hx)
    simp [t, hxT] at hu
  have he : ((Polynomial.aeval t).toRingHom.comp (affineLinePolynomial x v)) = Ideal.Quotient.mk I := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [affineLinePolynomial]; rfl
    intro k
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hl k)
    rw [map_sub, sub_eq_zero, map_add, map_mul] at h
    simp [affineLinePolynomial, h]; rfl
  constructor
  · intro g
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← he]
    exact map_eq_zero_iff (Polynomial.aeval t) (transcendental_iff_injective.mp ht)
  intro z hz
  refine ⟨eval z T, ?_⟩
  funext k
  simpa [sub_eq_zero, mul_comm] using hz _ (hl k)

/-- The differences of lattice points are integral representatives of
the same direction, so its height is a lower bound for their spacing. -/
private lemma spacing (p : ProjectivePoint 2) {B : ℝ} (s : Finset (IntPoint 3))
    (hs : ∀ z ∈ s, InBox z B) (x : RatPoint 3)
    (h : ∀ z ∈ s, ∃ t : ℚ, rationalPoint z = x + t • p.rep) (hB : 0 ≤ B) :
    (s.card : ℝ) ≤ 1 + 2 * B / p.mulHeight := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |p.rep i|) Finset.univ_nonempty
  have hu := p.mulHeight_pos
  let k (z : IntPoint 3) := ⌊((z j : ℝ) + B) / p.mulHeight⌋
  have hc : s.card ≤ (Finset.Icc (0:ℤ) ⌊2 * B / p.mulHeight⌋).card := by
    apply Finset.card_le_card_of_injOn k
    · intro z hz
      have := abs_le.mp (hs z hz j)
      exact Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr (div_nonneg (by linarith) hu.le),
        Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hu.le)⟩
    intro z hz w hw he
    by_contra hn
    have hn' := sub_ne_zero.mpr hn
    obtain ⟨a, ha⟩ := h z hz
    obtain ⟨b, hb⟩ := h w hw
    have hd : (a - b) • p.rep = rationalPoint (z - w) := by
      rw [sub_smul, ← add_sub_add_left_eq_sub _ _ x, ← ha, ← hb]
      funext i; exact (Int.cast_sub _ _).symm
    have hp : Projectivization.mk ℚ (rationalPoint (z - w)) (rationalPoint_ne_zero hn') = p := by
      apply Eq.trans _ p.mk_rep
      exact (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mpr ⟨_, hd⟩
    have hbox : InBox (z - w) |((z - w) j : ℝ)| := by
      intro i
      have h := mul_le_mul_of_nonneg_left (hj i (Finset.mem_univ _)) (abs_nonneg (a-b))
      rw [← abs_mul, ← abs_mul] at h
      change |((a-b) • p.rep) i| ≤ |((a-b) • p.rep) j| at h
      rw [hd] at h
      unfold rationalPoint at h
      exact_mod_cast h
    have hl := projective_integer_height_le _ hn' hbox
    rw [hp, Pi.sub_apply, Int.cast_sub] at hl
    have hi := Int.abs_sub_lt_one_of_floor_eq_floor he
    rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hu, div_lt_one hu] at hi
    exact hi.not_ge hl
  apply (Nat.cast_le (α := ℝ) |>.mpr hc).trans
  have h0 : 0 ≤ 2 * B / p.mulHeight := by positivity
  rw [Int.card_Icc, sub_zero, ← Int.natCast_floor_eq_floor h0, ← Int.natCast_succ,
    Int.toNat_natCast, Nat.cast_succ, add_comm]
  exact add_le_add le_rfl (Nat.floor_le h0)
private lemma directionalDerivative_add {R σ : Type*} [CommRing R] [Fintype σ]
    (v : σ → R) (f g : MvPolynomial σ R) :
    directionalDerivative v (f + g) = directionalDerivative v f + directionalDerivative v g := by
  simp [directionalDerivative, mul_add, Finset.sum_add_distrib]

private lemma directionalDerivative_mul {R σ : Type*} [CommRing R] [Fintype σ]
    (v : σ → R) (f g : MvPolynomial σ R) :
    directionalDerivative v (f * g) =
      directionalDerivative v f * g + f * directionalDerivative v g := by
  simp only [directionalDerivative, pderiv_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

private lemma derivative_affineLinePolynomial {R σ : Type*} [CommRing R] [Fintype σ]
    (a v : σ → R) (f : MvPolynomial σ R) :
    Polynomial.derivative (affineLinePolynomial a v f) =
      affineLinePolynomial a v (directionalDerivative v f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [affineLinePolynomial]
  | add f g hf hg => simp [map_add, directionalDerivative_add, hf, hg]
  | mul_X f j hf =>
    rw [map_mul, Polynomial.derivative_mul, hf, directionalDerivative_mul,
      map_add, map_mul, map_mul, directionalDerivative_X]
    simp [affineLinePolynomial]

private lemma line_direction (f : MvPolynomial (Fin 3) ℤ) {I : Ideal (CoordinatePolynomial 3)}
    [I.IsPrime] (hd : HasAffineCurveDegree I 1) (hf : map (Int.castRingHom ℚ) f ∈ I)
    {B : ℝ} (hB : 0 ≤ B) (hc : 1 < count (idealZeroLocus I) B) :
    ∃ p : ProjectivePoint 2,
      p ∈ projectiveZeroLocus (map (Int.castRingHom ℚ) (homogeneousComponent f.totalDegree f)) ∧
      directionalDerivative p.rep (map (Int.castRingHom ℚ) f) ∈ I ∧
      (count (idealZeroLocus I) B : ℝ) ≤ 1 + 2 * B / p.mulHeight := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hc
  have hne : rationalPoint x ≠ rationalPoint y := fun e => hxy
    (funext fun i => Int.cast_injective (α := ℚ) (congrFun e i))
  let p := Projectivization.mk ℚ _ (sub_ne_zero.mpr hne.symm)
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ _ _ _ _).mp p.mk_rep.symm
  obtain ⟨he, ht⟩ := chord hd _ _ (mem_integralPoints.mp hx).2 (mem_integralPoints.mp hy).2
    hne p.rep c hc
  have hh := (he _).mp hf
  refine ⟨p, ?_, (he _).mpr ?_, spacing p _ (fun _ h => (mem_integralPoints.mp h).1) _
    (fun _ h => ht _ (mem_integralPoints.mp h).2) hB⟩
  · have ht := affineLinePolynomial_top_coefficient (rationalPoint x) p.rep
      (map (Int.castRingHom ℚ) f) f.totalDegree (totalDegree_map_le _ _)
    rw [hh, Polynomial.coeff_zero, ← map_homogeneousComponent] at ht
    exact ht.symm
  rw [← derivative_affineLinePolynomial, hh, map_zero]

/-- Grouping by the projective direction on the top form gives an `O(d⁶B)`
bound plus one point for each component of degree one. -/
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
  obtain ⟨K, hK, H⟩ := integer_projective_plane_reciprocal_height_sum
  refine ⟨2 * K, by positivity, ?_⟩
  intro f hir hd B hB S hcurve hmem
  obtain ⟨hdeg, hi⟩ := map_degree_and_irreducible_of_top_irreducible (Int.castRingHom ℚ) f
    (rational_irreducible_of_charZero_map _ hir)
  let T := S.filter fun I => 1 < count (idealZeroLocus I) B
  choose! p hp hD hcount using fun I (hI : I ∈ T) => by
    obtain ⟨hs, hc⟩ := Finset.mem_filter.mp hI
    have := (hcurve I hs).1
    exact line_direction f (hcurve I hs).2.2 (hmem I hs) hB hc
  have hfib (q : ProjectivePoint 2) :
      (T.filter fun I => p I = q).card ≤ f.totalDegree ^ 2 := by
    let D := directionalDerivative q.rep (map (Int.castRingHom ℚ) f)
    have hdegD := directionalDerivative_totalDegree_le q.rep (map (Int.castRingHom ℚ) f)
    have hnd : ¬map (Int.castRingHom ℚ) f ∣ D := by
      have hn : D ≠ 0 := surface_directionalDerivative_ne_zero f hir (by omega) _ q.rep_nonzero
      rintro ⟨a, ha⟩
      have ha0 : a ≠ 0 := right_ne_zero_of_mul (ha ▸ hn)
      have hh := totalDegree_mul_of_isDomain hi.ne_zero ha0
      rw [← ha, hdeg] at hh
      unfold D at hh
      omega
    have hh := surface_prime_curve_degree_sum_le _ D hi hnd (T.filter fun I => p I = q)
      (fun _ => 1) (by
        intro I hI
        obtain ⟨ht, rfl⟩ := Finset.mem_filter.mp hI
        have hs := (Finset.mem_filter.mp ht).1
        obtain ⟨h1,h2,h3⟩ := hcurve I hs
        exact ⟨⟨h1,h2,hmem I hs,h3⟩, hD I ht⟩)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hdeg] at hh
    rw [sq]
    exact hh.trans (Nat.mul_le_mul_left _ (hdegD.trans (by omega)))
  have hp' := H f.totalDegree hd _ (homogeneousComponent_isHomogeneous _ _) hir (T.image p)
    (by rintro q hq; obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hq; exact hp I hI)
  let w (q : ProjectivePoint 2) := 2 * B / q.mulHeight
  have hsum : ∑ I ∈ T, w (p I) ≤ (2 * K) * (f.totalDegree:ℝ)^6 * B := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := T.image p) (g := p)
      (fun I h => Finset.mem_image_of_mem p h)]
    apply le_trans (b := ((f.totalDegree:ℝ)^2 * (2 * B)) * ∑ q ∈ T.image p, 1/q.mulHeight)
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q _
      rw [Finset.sum_congr rfl (show ∀ I ∈ T.filter (fun I => p I = q), w (p I) = w q
        from fun I h => congrArg w (Finset.mem_filter.mp h).2), Finset.sum_const, nsmul_eq_mul]
      convert mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (hfib q))
        (show 0 ≤ w q by unfold w; positivity) using 1
      unfold w; push_cast; ring
    convert mul_le_mul_of_nonneg_left hp' (show 0 ≤ (f.totalDegree:ℝ)^2 * (2*B) by positivity) using 1
    ring
  apply (Nat.cast_le (α := ℝ) |>.mpr (count_biUnion_finset_le S idealZeroLocus B)).trans
  rw [Nat.cast_sum]
  apply le_trans (b := ∑ I ∈ S, ((if 1 < count (idealZeroLocus I) B then w (p I) else 0) + 1))
  · apply Finset.sum_le_sum
    intro I hI
    split_ifs with h
    · rw [add_comm]; exact hcount I (Finset.mem_filter.mpr ⟨hI,h⟩)
    simp only [zero_add]; exact_mod_cast le_of_not_gt h
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simpa using add_le_add_left hsum (S.card : ℝ)

end
end CCDN
