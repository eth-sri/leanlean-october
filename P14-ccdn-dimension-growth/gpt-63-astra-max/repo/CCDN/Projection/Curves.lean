/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module
import CCDN.ForMathlib.MvPolynomial
import CCDN.ForMathlib.LinearMap

public import CCDN.Projection.DegreePreservingProjectionBox
public import CCDN.Hilbert.ConeHilbert
import CCDN.Algebra.CoordinateMap
import CCDN.Algebra.PolynomialSection
import CCDN.Hilbert.PlaneHilbert
import CCDN.Projection.HomogeneousProjectionEquation
import CCDN.Height.ProjectiveIntegerHeight
public import CCDN.Height.ProjectiveZeroLocus

/-! Interpolation on the plane, followed by a section bound on the source,
costs at most d² additional points, whether affine or projective. -/

@[expose] public section
namespace CCDN
open MvPolynomial Matrix
variable {n d : ℕ} {B : ℝ}

lemma projection_mem {r : ℕ} {I : Ideal (CoordinatePolynomial n)}
    {a : Fin r → CoordinatePolynomial n} {f : CoordinatePolynomial r}
    (h : RingHom.ker (projectionCoordinateMap I a) = Ideal.span {f}) (g : CoordinatePolynomial r) :
    aeval a g ∈ I ↔ f ∣ g := by
  rw [← Ideal.mem_span_singleton, ← h, RingHom.mem_ker]
  exact Ideal.Quotient.eq_zero_iff_mem.symm

lemma projection_point {r : ℕ} {I : Ideal (CoordinatePolynomial n)}
    {P : Matrix (Fin r) (Fin n) ℤ} {f : CoordinatePolynomial r}
    (hP : ∀ i j, |P i j| ≤ integerBirationalProjectionHeight n d)
    (h : RingHom.ker (projectionCoordinateMap I (intForms P)) = Ideal.span {f})
    (hB : 1 ≤ B) {x : IntPoint n} (hx : x ∈ integralPoints (idealZeroLocus I) B) :
    P *ᵥ x ∈ integralPoints (zeroLocus f) (projectionBoxFactor n d * B) := by
  obtain ⟨hx,hI⟩ := mem_integralPoints.mp hx
  refine mem_integralPoints.mpr ⟨degreeProjection_box hP (by linarith) hx,?_⟩
  change eval (rationalPoint _) f = 0
  rw [rationalPoint_degreeProjection, ← eval_polynomial_coordinate_map]
  exact hI _ ((projection_mem h f).mpr dvd_rfl)

private lemma plane_interpolate {ι : Type*} [Fintype ι] (z : ι → Fin n → ℚ)
    {f : CoordinatePolynomial n} (hd : 0 < d) (V : ℕ → Submodule ℚ (CoordinatePolynomial n))
    [∀ t, Module.Finite ℚ (V t)]
    (hV : ∀ t, d ≤ t → Module.finrank ℚ ((V t).map (Ideal.Quotient.mkₐ ℚ (Ideal.span {f})).toLinearMap) +
      (2 + (t-d)).choose (t-d) = (2+t).choose t) :
    ∃ M ≥ d, d*M ≤ Fintype.card ι + d^2 ∧ ∃ g ∈ V M, ¬ f ∣ g ∧ ∀ i, eval (z i) g = 0 := by
  let k := Fintype.card ι / d
  let M := k + d
  have hM : d ≤ M := Nat.le_add_left .. 
  refine ⟨M,hM, by unfold M k; rw [Nat.mul_add,pow_two]; gcongr; exact Nat.mul_div_le ..,?_⟩
  let φ := (Ideal.Quotient.mkₐ ℚ (Ideal.span {f})).toLinearMap
  let E := LinearMap.pi fun i => (aeval (z i) : CoordinatePolynomial n →ₐ[ℚ] ℚ).toLinearMap
  by_contra! h
  have hk : V M ⊓ E.ker ≤ φ.ker := by
    rintro g ⟨hg,he⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      (by_contra fun hn => by
        obtain ⟨i,hi⟩ := h g hg hn
        exact hi (congrFun (LinearMap.mem_ker.mp he) i)))
  have hh := finrank_map_add_kernel_subspace_le φ (V M) _ inf_le_left hk
  rw [← E.finrank_map_add_finrank_inf_ker (V M)] at hh
  have hle := (Nat.le_of_add_le_add_right hh).trans (Submodule.finrank_le _)
  rw [Module.finrank_pi] at hle
  have hdim := hV M hM
  rw [Nat.add_sub_cancel, Nat.add_comm 2 k, Nat.add_comm 2 M,
    Nat.choose_symm_add, Nat.choose_symm_add] at hdim
  have h0 : Fintype.card ι < (k+1)*d := Nat.div_lt_iff_lt_mul hd |>.mp (Nat.lt_succ_self k)
  change Module.finrank ℚ ((V M).map φ) + _ = _ at hdim
  unfold M at *
  nlinarith [two_mul_choose_add_two k,two_mul_choose_add_two (k+d)]
theorem exists_plane_count_reduction {n : ℕ}
    (I : Ideal (CoordinatePolynomial n)) [I.IsPrime]
    (d : ℕ) (hd : 0 < d) (hdegree : HasAffineCurveDegree I d) :
    ∃ f : MvPolynomial (Fin 2) ℚ, Irreducible f ∧ f.totalDegree = d ∧
      ∀ B : ℝ, 1 ≤ B → count (idealZeroLocus I) B ≤
        count (zeroLocus f) (projectionBoxFactor n d * B) + d ^ 2 := by
  have h : HasProjectiveDimensionDegree I 0 d := by
    obtain ⟨N, c, hc⟩ := hdegree
    have he : filteredHilbertPolynomial I =
        Polynomial.C (d : ℚ) * Polynomial.X + Polynomial.C (c : ℚ) := by
      apply filteredHilbertPolynomial_eq_of_eventual
      refine ⟨N, fun m hm => ?_⟩
      simpa [affineHilbertFunction] using congrArg (Int.cast (R := ℚ)) (hc m hm).symm
    have hne : (d : ℚ) ≠ 0 := by positivity
    constructor
    · grind
    · rw [he, Polynomial.leadingCoeff_linear hne]; simp
  obtain ⟨P,f,hP,hf,hfd,hker,_⟩ := bounded_projection I h
  refine ⟨f,hf,hfd,fun B hB => ?_⟩
  let T := integralPoints (zeroLocus f) (projectionBoxFactor n d * B)
  obtain ⟨M,_,hM,g,hg,hfg,hz⟩ := plane_interpolate (fun x : T => rationalPoint x.val)
    (f := f) hd (restrictTotalDegree _ ℚ) (by
      intro t ht
      rw [← hfd] at ht ⊢
      have hh := principal_filtered_finrank f hf.ne_zero ht
      rw [finrank_restrictTotalDegree,finrank_restrictTotalDegree,Fintype.card_fin] at hh
      exact hh)
  let S := integralPoints (idealZeroLocus I) B
  have hdeg : (aeval (intForms P) g).totalDegree ≤ M := by
    simpa using (aeval_totalDegree_le (intForms P) (fun _ => linearForm_totalDegree_le _) g).trans
      (Nat.mul_le_mul_left 1 ((mem_restrictTotalDegree ..).mp hg))
  have hx : Function.Injective (fun x : S => rationalPoint x.val) := by
    intro x y he
    exact Subtype.ext (funext fun i => Int.cast_injective (congrFun he i))
  rw [Fintype.card_coe] at hM
  change S.card ≤ _
  rw [← Fintype.card_coe]
  refine le_trans (polynomial_section_card_le_degree I d hdegree _
    (mt (projection_mem hker g).mp hfg) M hdeg _ hx
    (fun x => (mem_integralPoints.mp x.property).2) (fun x => ?_)) hM
  rw [eval_polynomial_coordinate_map, ← rationalPoint_degreeProjection]
  exact hz ⟨_,projection_point hP hker hB x.property⟩

/-- The linear projection may vanish. Positive-degree interpolation forms
vanish at the zero vector too, so no choice of projective chart is needed. -/
theorem exists_projective_plane_count_reduction
    (I : Ideal (CoordinatePolynomial (n+1))) [I.IsPrime]
    (hd : 0 < d) (hdegree : HasProjectiveCurveDegree I d) :
    ∃ f : CoordinatePolynomial 3, f.IsHomogeneous d ∧ Irreducible f ∧
      ∀ B : ℝ, 1 ≤ B → projectiveCount (projectiveIdealZeroLocus I) B ≤
        projectiveCount (projectiveZeroLocus f) (projectionBoxFactor (n+1) d * B) + d^2 := by
  classical
  obtain ⟨J,hji,hp,hh,hj⟩ := curve_core hdegree
  obtain ⟨P,f,hP,hf,hfd,hker,_⟩ := bounded_projection J ((cone_curve hh hd).mp hj)
  have hhom : f.IsHomogeneous d := hfd ▸ homogeneous_projection_equation J hh (intForms P)
    (fun _ => linearForm_isHomogeneous _) f hf.ne_zero hker
  refine ⟨f,hhom,hf,fun B hB => ?_⟩
  let T := projectivePoints (projectiveZeroLocus f) (projectionBoxFactor (n+1) d * B)
  have hfin (t : ℕ) := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) ℚ t)
  obtain ⟨M,hm,hM,g,hg,hfg,hz⟩ := plane_interpolate (fun x : T => x.val.rep)
    (f := f) hd (homogeneousSubmodule _ ℚ)
      (fun _ ht => principal_homogeneous_hilbert_count f hhom hf.ne_zero ht)
  let S := projectivePoints (projectiveIdealZeroLocus I) B
  have hs (x : S) : x.val ∈ projectiveIdealZeroLocus J := by
    intro v hv he f h
    exact (mem_projectivePoints.mp x.property).2 v hv he f (hji h)
  have hM' : (aeval (intForms P) g).IsHomogeneous M := by
    simpa using IsHomogeneous.aeval hg (intForms P) (fun _ => linearForm_isHomogeneous _)
  rw [Fintype.card_coe] at hM
  change S.card ≤ _
  rw [← Fintype.card_coe]
  refine le_trans (projective_section_card_le_degree J hj _ hM'
    (mt (projection_mem hker g).mp hfg) _ Subtype.val_injective hs (fun x => ?_)) hM
  apply (mem_projectiveZeroLocus_primitive hM' x.val).mpr
  rw [eval_polynomial_coordinate_map, ← rationalPoint_degreeProjection]
  let z := primitiveProjectiveRep x.val
  by_cases h0 : P *ᵥ z = 0
  · rw [h0,show rationalPoint (0 : IntPoint 3) = 0 by ext; simp [rationalPoint]]
    have he := homogeneous_eval_smul hg (0:ℚ) (0 : Fin 3 → ℚ)
    simpa [zero_pow (show M ≠ 0 by omega)] using he
  have hx : z ∈ integralPoints (idealZeroLocus J) B := mem_integralPoints.mpr
    ⟨fun i => (primitiveProjectiveRep_bound _ i).trans (mem_projectivePoints.mp x.property).1,
     hs x _ _ (primitiveProjectiveRep_mk _)⟩
  obtain ⟨hb,hz0⟩ := mem_integralPoints.mp (projection_point hP hker hB hx)
  refine (mem_projectiveZeroLocus_mk hg _ (rationalPoint_ne_zero h0)).mp ?_
  exact hz ⟨_,mem_projectivePoints.mpr ⟨projective_integer_height_le _ h0 hb,
    (mem_projectiveZeroLocus_mk hhom _ _).mpr hz0⟩⟩

end CCDN
