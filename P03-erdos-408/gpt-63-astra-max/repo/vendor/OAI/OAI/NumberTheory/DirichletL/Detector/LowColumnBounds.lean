module

public import OAI.NumberTheory.DirichletL.Detector.LowRayAmplitude
public import OAI.NumberTheory.DirichletL.Moments.ReflectedChild

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open CompletedGauss CanonicalQuadraticSieve RayFourExpansion CenteredMomentGaussEnergy

section
variable (C : CalibrationData) (W1 : ℝ→ℂ) (Y : ℝ) (σ : RayRing) (v : ℝ)
  (s : {I : EisIdeal // Supported I})

def lowGaussColumn : ℂ :=
  if physicalIdealRay s=σ then
    (Y:ℂ)⁻¹*W1 (𝒩 s.val/Y)*lowArithmeticCoefficient C s*
      ((𝒩 s.val/Y:ℝ):ℂ)^(-(1/2:ℂ)+(v:ℂ)*Complex.I)
  else 0

lemma lowGaussColumn_row (m : Eis) :
    (if physicalIdealRay s=σ then lowAdditiveCoefficient C W1 Y s m v else 0)=
      lowGaussColumn C W1 Y σ v s*
        gaussRow (primaryGenerator s.val) (supported_span_primaryGenerator_iff s.val |>.mpr s.property) (-m) := by
  have he := primaryGenerator_spec s.val (supported_primaryGenerator_ne_zero s.val s.property) |>.1
  unfold lowGaussColumn gaussRow
  rw [congrArg Ideal.absNorm he]
  split_ifs
  · rw [lowAdditiveCoefficient_eq]
    ring
  · simp

end

section
variable (W1 : ℝ→ℂ) (hW1 : HasCompactSupport W1) (Y : ℝ) (hY : 0<Y)

def lowGaussColumns :
    Finset {I : EisIdeal // Supported I} :=
  idealWindow_finite_support W1 hW1 Y hY |>.preimage
    (f:=fun s : {I : EisIdeal // Supported I}=>s.val) Subtype.val_injective.injOn |>.toFinset

lemma lowGaussColumns_mem (s : {I : EisIdeal // Supported I}) :
    s∈lowGaussColumns W1 hW1 Y hY ↔ W1 (𝒩 s.val/Y)≠0 := by
  simp only [lowGaussColumns,Set.Finite.mem_toFinset,Set.mem_preimage,Function.mem_support]

end

section
variable (C : CalibrationData) (W1 : ℝ→ℂ) (hW1 : HasCompactSupport W1) (Y : ℝ)

lemma lowRayAmplitude_source_columns (hY : 0<Y) (σ : RayRing) (v : ℝ) (m : Eis) :
    lowRayAmplitude C W1 Y σ m v=
      CenteredMomentGaussEnergy.gaussPolynomial (lowGaussColumns W1 hW1 Y hY)
        (fun s=>primaryGenerator s.val)
        (fun s=>supported_span_primaryGenerator_iff s.val |>.mpr s.property)
        (lowGaussColumn C W1 Y σ v) (-m) := by
  unfold lowRayAmplitude
  rw [tsum_eq_sum (s:=lowGaussColumns W1 hW1 Y hY) fun s hs=>by
    simp only [lowAdditiveCoefficient_outer_zero C W1 Y s m v <| by
      simpa only [lowGaussColumns_mem,not_not] using hs,ite_self]]
  exact Finset.sum_congr rfl fun s _=>lowGaussColumn_row C W1 Y σ v s m

lemma lowGaussColumns_card (hY : 1≤Y)
    (a b : ℝ) (hW : Function.support W1⊆Set.Icc a b) :
    (lowGaussColumns W1 hW1 Y (lt_of_lt_of_le zero_lt_one hY) |>.card:ℝ)≤128*max 1 b*Y := by
  let F := lowGaussColumns W1 hW1 Y <| lt_of_lt_of_le zero_lt_one hY
  have hh := DescentFiberCost.finite_ideal_count_real (F.image Subtype.val) (max 1 b*Y) (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hY)
    (by intro I hI;obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hI;exact s.property.1)
    <| by
      intro I hI
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hI
      have hw := hW (lowGaussColumns_mem W1 hW1 Y _ s |>.mp hs) |>.2
      exact div_le_iff₀ (lt_of_lt_of_le zero_lt_one hY) |>.mp hw |>.trans <| mul_le_mul_of_nonneg_right (le_max_right _ _) <| le_trans zero_le_one hY
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hh
  linarith

end

lemma lowGaussColumn_norm_bound (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)
    (W1 : ℝ→ℂ) (a b B : ℝ) (ha : 0<a) (hB : 0≤B)
    (hW : Function.support W1⊆Set.Icc a b) (hWB : ∀x,‖W1 x‖≤B)
    (Y : ℝ) (hY : 0<Y) (σ : RayRing) (v : ℝ) (s : {I : EisIdeal // Supported I}) :
    ‖lowGaussColumn (calibrationForSet S hS) W1 Y σ v s‖≤
      B*a^(-(1/2:ℝ))/Y := by
  have hq : (0:ℝ)<Ideal.absNorm s.val := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr s.property.1
  by_cases hzero : W1 (𝒩 s.val/Y)=0
  · simp only [lowGaussColumn,hzero,mul_zero,zero_mul,ite_self,norm_zero]
    positivity
  have hqa := hW hzero |>.1
  have hp : ‖((𝒩 s.val/Y:ℝ):ℂ)^(-(1/2:ℂ)+(v:ℂ)*Complex.I)‖=
      (𝒩 s.val/Y)^(-(1/2:ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos <| div_pos hq hY]
    congr 1
    simp
  have hr : (𝒩 s.val/Y)^(-(1/2:ℝ))≤a^(-(1/2:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ha hqa <| by norm_num
  unfold lowGaussColumn
  split_ifs
  · rw [norm_mul,norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hY,hp]
    calc
      _ ≤ Y⁻¹*B*1*a^(-(1/2:ℝ)) := by
        gcongr
        · exact hWB _
        · exact lowArithmeticCoefficient_source_norm S hS s
      _ = _ := by ring
  · simp only [norm_zero]
    positivity

theorem lowGaussColumn_l2_bound (a b B : ℝ) (ha : 0<a) (hB : 0≤B) :
    ∃C : ℝ,0<C ∧ ∀S : EisIdeals,∀hS : ∀P∈S,P.IsMaximal,
      ∀W1 : ℝ→ℂ,∀hW1 : HasCompactSupport W1,
      Function.support W1⊆Set.Icc a b → (∀x,‖W1 x‖≤B) →
      ∀Y : ℝ,∀hY : 1≤Y,∀σ : RayRing,∀v : ℝ,
      (∑s∈lowGaussColumns W1 hW1 Y <| lt_of_lt_of_le zero_lt_one hY,
        ‖lowGaussColumn (calibrationForSet S hS) W1 Y σ v s‖^2)≤C/Y := by
  let C := 128*max 1 b*(B*a^(-(1/2:ℝ)))^2+1
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro S hS W1 hW1 hW hWB Y hY σ v
  have hy := lt_of_lt_of_le zero_lt_one hY
  have hcoef (s : {I : EisIdeal // Supported I}) := lowGaussColumn_norm_bound S hS W1 a b B ha hB hW hWB Y hy σ v s
  calc
    _ ≤ ∑_s∈lowGaussColumns W1 hW1 Y hy,(B*a^(-(1/2:ℝ))/Y)^2 := by
      bound
    _ ≤ 128*max 1 b*Y*(B*a^(-(1/2:ℝ))/Y)^2 :=
      le_of_eq_of_le (by simp) <| mul_le_mul_of_nonneg_right (lowGaussColumns_card W1 hW1 Y hY a b hW) <| sq_nonneg _
    _ = 128*max 1 b*(B*a^(-(1/2:ℝ)))^2/Y := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (by dsimp only [C];linarith) hy.le

end OAI.SevenEighths.ProbePhysical
