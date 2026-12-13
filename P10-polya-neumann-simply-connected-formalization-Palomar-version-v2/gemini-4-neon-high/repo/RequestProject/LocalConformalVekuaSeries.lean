module

public import RequestProject.LocalConformalHardyPrimitive
public import RequestProject.NeumannH1AffineMultiplier
public import RequestProject.NeumannH1VekuaWeakIdentity
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Metric Filter
open scoped Topology ComplexConjugate

def physicalVekuaCoeff (E : ℂ) (j : ℕ) : ℂ := (-E / 4) ^ j / (j.factorial : ℂ)

theorem physicalVekuaCoeff_zero (E : ℂ) : physicalVekuaCoeff E 0 = 1 := by simp [physicalVekuaCoeff]

theorem physicalVekuaCoeff_succ (E : ℂ) (j : ℕ) :
    physicalVekuaCoeff E (j + 1) * ((j + 1 : ℕ) : ℂ) = (-E / 4) * physicalVekuaCoeff E j := by
  have hj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hjs : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : j + 1 ≠ 0)
  simp only [physicalVekuaCoeff, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  field_simp [hj, hjs]

theorem norm_physicalVekuaCoeff (E : ℂ) (j : ℕ) :
    ‖physicalVekuaCoeff E j‖ = ‖-E / 4‖ ^ j / (j.factorial : ℝ) := by
  simp only [physicalVekuaCoeff, norm_div, norm_pow, Complex.norm_natCast]

private lemma norm_clm_pow_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (A : Z →L[ℂ] Z) (j : ℕ) : ‖A ^ j‖ ≤ ‖A‖ ^ j := by
  induction j with
  | zero => simp only [pow_zero]; exact ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := Z)
  | succ j ih => rw [pow_succ, pow_succ]; exact (norm_mul_le _ _).trans (by gcongr)

section BoundedSeries

variable {X H : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

def boundedPhysicalVekuaTerm (M : H →L[ℂ] H) (U : X →L[ℂ] H) (J : X →L[ℂ] X) (E : ℂ) (j : ℕ) :
    X →L[ℂ] H :=
  physicalVekuaCoeff E j • ((M ^ j).comp (U.comp (J ^ j)))

omit [CompleteSpace H] in
theorem summable_norm_boundedPhysicalVekuaTerm (M : H →L[ℂ] H) (U : X →L[ℂ] H) (J : X →L[ℂ] X) (E : ℂ) :
    Summable (fun j : ℕ => ‖boundedPhysicalVekuaTerm M U J E j‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    ((Real.summable_pow_div_factorial (‖-E / 4‖ * ‖M‖ * ‖J‖)).mul_left ‖U‖)
  calc ‖boundedPhysicalVekuaTerm M U J E j‖
      = ‖physicalVekuaCoeff E j‖ * ‖(M ^ j).comp (U.comp (J ^ j))‖ := norm_smul _ _
    _ ≤ ‖physicalVekuaCoeff E j‖ * (‖M ^ j‖ * (‖U‖ * ‖J ^ j‖)) :=
        mul_le_mul_of_nonneg_left (((M ^ j).opNorm_comp_le _).trans
          (mul_le_mul_of_nonneg_left (U.opNorm_comp_le _) (norm_nonneg _))) (norm_nonneg _)
    _ ≤ ‖physicalVekuaCoeff E j‖ * (‖M‖ ^ j * (‖U‖ * ‖J‖ ^ j)) := by
        gcongr; exact norm_clm_pow_le M j; exact norm_clm_pow_le J j
    _ = _ := by rw [norm_physicalVekuaCoeff]; simp only [mul_pow]; ring

def boundedPhysicalVekuaSeries (M : H →L[ℂ] H) (U : X →L[ℂ] H) (J : X →L[ℂ] X) (E : ℂ) : X →L[ℂ] H :=
  ∑' j : ℕ, boundedPhysicalVekuaTerm M U J E j

private lemma boundedPhysicalVekuaSeries_hasSum_apply (M : H →L[ℂ] H) (U : X →L[ℂ] H) (J : X →L[ℂ] X)
    (E : ℂ) (b : X) :
    HasSum (fun j : ℕ => physicalVekuaCoeff E j • (M ^ j) (U ((J ^ j) b)))
      (boundedPhysicalVekuaSeries M U J E b) := by
  have h := (ContinuousLinearMap.apply ℂ H b).hasSum (summable_norm_boundedPhysicalVekuaTerm M U J E).of_norm.hasSum
  exact h

end BoundedSeries

section PhysicalCoordinates
variable (D : ConformalChart)

def localConformalVekuaH1 (p E : ℂ) : L2Z →L[ℂ] NeumannH1 D.Ω :=
  boundedPhysicalVekuaSeries (neumannH1AffineMultiplier D.hb p)
    (localConformalHardyH1Extension D) (localConformalHardyPrimitive D) E

def localConformalVekuaH1AtBoundaryOrigin (E : ℂ) : L2Z →L[ℂ] NeumannH1 D.Ω :=
  localConformalVekuaH1 D (D.F 1) E

theorem localConformalVekuaH1_hasSum (p E : ℂ) (b : L2Z) :
    HasSum (fun j : ℕ => physicalVekuaCoeff E j • ((neumannH1AffineMultiplier D.hb p) ^ j)
      (localConformalHardyH1Extension D (((localConformalHardyPrimitive D) ^ j) b)))
      (localConformalVekuaH1 D p E b) :=
  boundedPhysicalVekuaSeries_hasSum_apply _ _ _ E b

theorem localConformalVekuaH1_halfTrace_hasSum (p E : ℂ) (b : L2Z) :
    HasSum (fun j : ℕ => physicalVekuaCoeff E j •
      localConformalDiskHalfTrace D.hR D.F D.hFs D.hL
        (((neumannH1AffineMultiplier D.hb p) ^ j)
          (localConformalHardyH1Extension D (((localConformalHardyPrimitive D) ^ j) b))))
      (localConformalDiskHalfTrace D.hR D.F D.hFs D.hL (localConformalVekuaH1 D p E b)) := by
  simpa only [map_smul] using
    (localConformalDiskHalfTrace D.hR D.F D.hFs D.hL).hasSum (localConformalVekuaH1_hasSum D p E b)

theorem localConformalHardyPrimitive_pow_nonpositive (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) (j : ℕ) :
    IsNonpositiveFourierSupport (((localConformalHardyPrimitive D) ^ j) b) := by
  induction j with
  | zero => simpa using hbn
  | succ j ih => rw [pow_succ', ContinuousLinearMap.mul_apply]; exact localConformalHardyPrimitive_nonpositive D _ ih

theorem localConformalHardyH1Extension_wirtingerDbar_primitive (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) :
    h1WirtingerDbar D.Ω (localConformalHardyH1Extension D (localConformalHardyPrimitive D b)) =
      h1Value D.Ω (localConformalHardyH1Extension D b) :=
  h1WirtingerDbar_eq_value_of_components _ _ _
    (localConformalHardyH1Extension_primitive_gradient D b hbn)
    (localConformalHardyH1Extension_primitive_gradient_y D b hbn)

theorem localConformalVekuaH1_wirtingerD (p E : ℂ) (b : L2Z) :
    h1WirtingerD D.Ω (localConformalVekuaH1 D p E b) =
      (-E / 4) • h1Value D.Ω (localConformalVekuaH1 D p E (localConformalHardyPrimitive D b)) := by
  set M := neumannH1AffineMultiplier D.hb p
  set U := localConformalHardyH1Extension D
  set J := localConformalHardyPrimitive D
  have hs := (h1WirtingerD D.Ω).hasSum (localConformalVekuaH1_hasSum D p E b)
  have hz : h1WirtingerD D.Ω (physicalVekuaCoeff E 0 • (M ^ 0) (U ((J ^ 0) b))) = 0 := by
    simp only [physicalVekuaCoeff_zero, pow_zero, ContinuousLinearMap.one_apply, one_smul]
    exact h1WirtingerD_eq_zero_of_cauchyRiemann _ _ (localConformalHardyH1Extension_cauchyRiemann D b)
  have hs1 := (hasSum_nat_add_iff' 1).2 hs
  rw [Finset.sum_range_one, hz, sub_zero] at hs1
  have hf : ∀ j : ℕ, h1WirtingerD D.Ω (physicalVekuaCoeff E (j + 1) • (M ^ (j + 1)) (U ((J ^ (j + 1)) b))) =
      (-E / 4) • h1Value D.Ω (physicalVekuaCoeff E j • (M ^ j) (U ((J ^ j) (J b)))) := fun j => by
    rw [map_smul, h1WirtingerD_affine_pow_of_antiholomorphic D.hb p _
      (localConformalHardyH1Extension_cauchyRiemann D _) j, smul_smul, physicalVekuaCoeff_succ,
      pow_succ, ContinuousLinearMap.mul_apply, map_smul, smul_smul]
  have hs2 : HasSum (fun j : ℕ => (-E / 4) • h1Value D.Ω (physicalVekuaCoeff E j • (M ^ j) (U ((J ^ j) (J b)))))
      (h1WirtingerD D.Ω (localConformalVekuaH1 D p E b)) := hs1.congr_fun fun j => (hf j).symm
  exact hs2.unique (((h1Value D.Ω).hasSum (localConformalVekuaH1_hasSum D p E (J b))).const_smul (-E / 4))

theorem localConformalVekuaH1_wirtingerDbar_primitive (p E : ℂ) (b : L2Z)
    (hbn : IsNonpositiveFourierSupport b) :
    h1WirtingerDbar D.Ω (localConformalVekuaH1 D p E (localConformalHardyPrimitive D b)) =
      h1Value D.Ω (localConformalVekuaH1 D p E b) := by
  set M := neumannH1AffineMultiplier D.hb p
  set U := localConformalHardyH1Extension D
  set J := localConformalHardyPrimitive D
  have hl := (h1WirtingerDbar D.Ω).hasSum (localConformalVekuaH1_hasSum D p E (J b))
  have hr := (h1Value D.Ω).hasSum (localConformalVekuaH1_hasSum D p E b)
  have he : ∀ j : ℕ, h1WirtingerDbar D.Ω (physicalVekuaCoeff E j • (M ^ j) (U ((J ^ j) (J b)))) =
      h1Value D.Ω (physicalVekuaCoeff E j • (M ^ j) (U ((J ^ j) b))) := fun j => by
    simp only [map_smul]; congr 1
    rw [show (J ^ j) (J b) = J ((J ^ j) b) by
      rw [← ContinuousLinearMap.mul_apply, ← pow_succ, pow_succ', ContinuousLinearMap.mul_apply],
      h1WirtingerDbar_affine_pow D.hb p _ j,
      localConformalHardyH1Extension_wirtingerDbar_primitive D _
        (localConformalHardyPrimitive_pow_nonpositive D b hbn j),
      ← h1Value_neumannH1AffineMultiplier_pow D.hb p _ j]
  have hl' : HasSum (fun j : ℕ => h1Value D.Ω (physicalVekuaCoeff E j • (M ^ j) (U ((J ^ j) b))))
      (h1WirtingerDbar D.Ω (localConformalVekuaH1 D p E (J b))) := hl.congr_fun fun j => (he j).symm
  exact hl'.unique hr

end PhysicalCoordinates

end PolyaNeumann

end
