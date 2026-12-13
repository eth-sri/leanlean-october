/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Statements
import CCDN.Curve.CurveCounts
import CCDN.Hypersurface.AffineHypersurfaceCount
import CCDN.Hypersurface.NonabsoluteHypersurfaceCount
import CCDN.Projection.Curves
import CCDN.Projection.Fiber
import CCDN.Projection.HomogeneousProjectionEquation
import CCDN.Hilbert.PrimeIdealDimensionDrop
import CCDN.Hilbert.ProperHilbertDimension
import CCDN.Hilbert.PrincipalHilbertPolynomial

/-! Projective dimension growth. In dimension at least two, count all
integral points of the affine cone. Only in codimension at least two
do we need the height and fiber losses of a projection. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Matrix

private lemma count_projection {r n d : ℕ} {I : Ideal (CoordinatePolynomial n)}
    {P : Matrix (Fin r) (Fin n) ℤ} {f : CoordinatePolynomial r}
    (hp : ∀ i j, |P i j| ≤ integerBirationalProjectionHeight n d)
    (h : RingHom.ker (projectionCoordinateMap I (intForms P)) = Ideal.span {f})
    (hr : Reduces I (intForms P) (n*d)) {B : ℝ} (hB : 1 ≤ B) :
    count (idealZeroLocus I) B ≤ (n+n*d)^n * count (zeroLocus f) (projectionBoxFactor n d * B) := by
  let S := integralPoints (idealZeroLocus I) B
  let L := fun x => P *ᵥ x
  apply le_trans (Finset.card_le_mul_card_image (f := L) S _ ?_)
  · exact Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.image_subset_iff.mpr
      fun _ hx => projection_point hp h hB hx))
  intro y _
  let T := S.filter fun x => L x = y
  change T.card ≤ _
  rw [← Fintype.card_coe]
  refine hr.fiber (fun x : T => rationalPoint x.val) ?_
    (fun x => (mem_integralPoints.mp (Finset.mem_filter.mp x.property).1).2) (rationalPoint y) ?_
  · exact fun _ _ he => Subtype.ext (funext fun i => Int.cast_injective (congrFun he i))
  · intro x i
    rw [← (Finset.mem_filter.mp x.property).2]
    exact congrFun (rationalPoint_degreeProjection P x).symm i

private lemma cone_count {n : ℕ} (I : Ideal (CoordinatePolynomial (n+1))) (B : ℝ) :
    projectiveCount (projectiveIdealZeroLocus I) B ≤ count (idealZeroLocus I) B := by
  refine Finset.card_le_card_of_injOn primitiveProjectiveRep ?_ primitiveProjectiveRep_injective.injOn
  intro x hx
  obtain ⟨hb,hi⟩ := mem_projectivePoints.mp hx
  exact mem_integralPoints.mpr ⟨fun i => (primitiveProjectiveRep_bound x i).trans hb,
    hi _ _ (primitiveProjectiveRep_mk _)⟩

private theorem cone_equation_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : CoordinatePolynomial (m+3), f.IsHomogeneous f.totalDegree →
      Irreducible f → 5 ≤ f.totalDegree → ∀ B : ℝ, 1 ≤ B →
      (count (zeroLocus f) B : ℝ) ≤ C * (f.totalDegree : ℝ) ^ (18+3*m) * B ^ (m+1) := by
  obtain ⟨C,hC,h⟩ := (affineHypersurfaceGrowth m).rational
  let A : ℝ := (3 * ((m+1:ℕ) + 2) : ℝ) ^ (m+1)
  refine ⟨C+A,by positivity,fun f hh hf hd B hB => ?_⟩
  by_cases ha : AbsolutelyIrreducibleRat f
  · apply (h f (by unfold HasAbsIrreducibleTopFormRat; rwa [homogeneousComponent_eq_self hh])
      hd B hB).trans
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · apply (nonabsolute_hypersurface_dimension_growth f hf ha hB).trans
    have : (1:ℝ) ≤ f.totalDegree := by exact_mod_cast (show 1 ≤ f.totalDegree by omega)
    gcongr <;> first | exact le_add_of_nonneg_left hC.le | omega

def projectiveGrowthExponent (n : ℕ) := 2*n^2+5*n-5

private theorem high_growth (n m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ (1 ≤ m → m+2 ≤ n → ∀ I : Ideal (CoordinatePolynomial (n+1)), I.IsPrime →
      IsHomogeneousIdeal I → ∀ d, 5 ≤ d → HasProjectiveDimensionDegree I (m+1) d →
      ∀ B : ℝ, 1 ≤ B → (count (idealZeroLocus I) B : ℝ) ≤
        C * (d:ℝ)^projectiveGrowthExponent n * B^(m+1)) := by
  obtain ⟨C,hC,h⟩ := cone_equation_bound m
  by_cases hcod : m+2 = n
  · subst n
    refine ⟨C,hC,fun hm _ I hp hi d hd hdim B hB => ?_⟩
    obtain ⟨f,hf,hpos,he⟩ := exists_prime_generator_of_hilbert_dimension I hdim.natDegree_eq
    have hdeg := hdim.leadingCoeff_eq
    rw [he,principal_filteredHilbertPolynomial_leadingCoeff f hf.ne_zero hpos,
      div_left_inj' (by positivity)] at hdeg
    have hd' : f.totalDegree = d := by exact_mod_cast hdeg
    have hh := h f (principal_generator_isHomogeneous _ hi f hf.ne_zero he) hf.irreducible
      (by omega) B hB
    apply (Nat.cast_le.mpr (count_mono (X := idealZeroLocus I) (Y := zeroLocus f)
      (fun x hx => hx f (by simp [he])) le_rfl)).trans
    apply hh.trans
    rw [hd']
    have : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    gcongr
    unfold projectiveGrowthExponent
    have : 9 ≤ (m+2)^2 := by nlinarith
    omega
  let N := n+1
  let A : ℝ := (N+1:ℝ) * ((N+1:ℝ)*2)^(2*N)
  refine ⟨(2*N:ℝ)^N * (C*A^(m+1)),by unfold A N; positivity,
    fun hm hn I hp hi d hd hdim B hB => ?_⟩
  obtain ⟨P,f,hP,hf,hfd,hker,hr⟩ := bounded_projection I hdim
  have hh := h f (homogeneous_projection_equation I hi (intForms P)
    (fun _ => linearForm_isHomogeneous _) f hf.ne_zero hker) hf (by omega) _
      (one_le_mul_of_one_le_of_one_le (projectionBoxFactor_one_le N d) hB)
  rw [hfd] at hh
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hA : projectionBoxFactor N d ≤ A * (d:ℝ)^(2*N) := by
    unfold projectionBoxFactor A
    rw [← pow_mul,mul_assoc,← mul_pow, mul_assoc]
    gcongr
    linarith
  have hcap : (N:ℝ)+N*d ≤ 2*N*d := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  calc
    _ ≤ ((N:ℝ)+N*d)^N * count (zeroLocus f) (projectionBoxFactor N d * B) := by
      exact_mod_cast count_projection hP hker hr hB
    _ ≤ (2*N*d:ℝ)^N * (C * (d:ℝ)^(18+3*m) * ((A*(d:ℝ)^(2*N))*B)^(m+1)) := by
      have := projectionBoxFactor_one_le N d
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) hcap _) (hh.trans ?_) (by positivity)
        (by positivity)
      gcongr
    _ = (2*N:ℝ)^N * (C*A^(m+1)) * (d:ℝ)^(18+3*m+N+2*N*(m+1))*B^(m+1) := by
      simp only [pow_add,pow_mul,mul_pow]
      ring
    _ ≤ _ := by
      gcongr
      unfold N projectiveGrowthExponent
      have he : 18+3*m+(n+1)+2*(n+1)*(m+1) + 5 ≤ 2*n^2+5*n := by
        nlinarith [show m+3 ≤ n by omega]
      omega

/-- CCDN Theorem 1. The constants from the positive-dimensional cone
estimates range over only finitely many dimensions. -/
theorem projective_dimension_growth (n : ℕ) : ProjectiveGrowth n (projectiveGrowthExponent n) := by
  obtain ⟨C,hC,h⟩ := projective_curve_count n
  choose K hK hhigh using high_growth n
  obtain ⟨T,hT⟩ := ((Set.finite_Iic n).image K).bddAbove
  let A := max T 1 + C
  have hA : 1 ≤ A := by unfold A; grind
  refine ⟨A,by linarith,fun I hp hi d hd hl B hB => ?_⟩
  let r := (filteredHilbertPolynomial I).natDegree
  have hr : r ≤ n := by
    simpa [r,Nat.lt_succ_iff] using
      hilbert_dimension_lt_ambient_of_degree_gt_one I hp.ne_top d (by omega) hl
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  rcases le_or_gt r 1 with h1|h1
  · have hx : (filteredHilbertPolynomial I).coeff 1 ≤ ((d^projectiveGrowthExponent n : ℕ):ℚ) := by
      rcases h1.eq_or_lt with he | he
      · change (filteredHilbertPolynomial I).natDegree = 1 at he
        rw [show (filteredHilbertPolynomial I).coeff 1 = (filteredHilbertPolynomial I).leadingCoeff by rw [Polynomial.leadingCoeff,he], hl, he]
        simpa using (show (d:ℚ) ≤ ((d^projectiveGrowthExponent n : ℕ):ℚ) from
          by exact_mod_cast Nat.le_self_pow (show projectiveGrowthExponent n ≠ 0 by
            unfold projectiveGrowthExponent; have : 1 ≤ n^2 := by nlinarith [show n ≥ 1 by omega]
            omega) d)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt he]; positivity
    apply (Nat.cast_le.mpr (cone_small hi h1 hx B)).trans
    rw [Nat.cast_pow]
    exact (le_mul_of_one_le_left (by positivity) hA).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB))
  have : 2 ≤ n := by omega
  rcases (show r = 2 ∨ 3 ≤ r by omega) with he | he
  · change (filteredHilbertPolynomial I).natDegree = 2 at he
    have hcurve := (cone_curve hi (show 0 < d by omega)).mpr ⟨he,by simpa [he] using hl⟩
    apply (h I hp d (by omega) hcurve B hB).trans
    rw [he,show 2-1=1 from rfl,pow_one]
    rw [projectiveCurveEstimate,← mul_assoc]
    have hb : B^(2/(d:ℝ)) ≤ B := by
      simpa using Real.rpow_le_rpow_of_exponent_le hB
        ((div_le_one (by positivity : (0:ℝ)<d)).mpr (by exact_mod_cast (show 2 ≤ d by omega)))
    have hc : C ≤ A := by unfold A; grind
    have h4 : 4 ≤ projectiveGrowthExponent n := by unfold projectiveGrowthExponent; omega
    gcongr
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le' he
    have hdim : (filteredHilbertPolynomial I).natDegree = m+1+1+1 := hm
    apply (Nat.cast_le.mpr (cone_count I B)).trans
    apply (hhigh (m+1) (by omega) (by omega) I hp hi d hd
      ⟨hdim,by simpa [hdim] using hl⟩ B hB).trans
    have hle : K (m+1) ≤ T := hT (Set.mem_image_of_mem K (Set.mem_Iic.mpr (by omega)))
    rw [hdim,Nat.add_sub_cancel]
    gcongr
    unfold A
    grind

end
end CCDN
