module

public import OAI.NumberTheory.DirichletL.Moments.ReflectedNormalization
public import OAI.NumberTheory.DirichletL.Moments.FrequencyScaleSupremum
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationConjugation
public import OAI.NumberTheory.DirichletL.Moments.ReflectionWeightedEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentReflectionRetainedLength
open scoped Classical
open Filter CenteredMomentComparisonReflection CenteredMomentReflectedTruncation
open CenteredMomentSectorLocalization

lemma retained_scale_lower (R Y : ℝ) (hY : 0<Y) (n : ℤ)
    (hn : n∈retainedAnnuli R Y hY) : 1≤dyadicScale n*Y := by
  obtain ⟨hr,q,hq,hne⟩ := retainedAnnuli_mem R Y hY n |>.mp hn
  have hh := mul_le_mul_of_nonneg_right (hq.trans (dyadicWeight_support n hne).2.le) hY.le
  simpa only [inv_mul_cancel₀ hY.ne'] using hh

theorem eventually_actual_retained_length (C box xi : ℝ) (hC : 0<C)
    (hbox : 1≤box) (hxi : 0<xi) :
    ∀ᶠ Z : ℝ in atTop,1<Z ∧ ∀(M a Q R d h : ℝ),
      0<Q → 0<d → Q*R≤C*Z^M → d≤R → 1≤h →
      ∀n : ℤ,∀hY : 0<Q*d/(Z^a*h),
      n∈retainedAnnuli (Z^(xi/4)) (Q*d/(Z^a*h)) hY →
      1≤dyadicScale n*(Q*d/(Z^a*h)) ∧
      0≤Real.logb Z (box*(dyadicScale n*(Q*d/(Z^a*h)))) ∧
      Real.logb Z (box*(dyadicScale n*(Q*d/(Z^a*h))))≤M-a+xi := by
  have hc := tendsto_rpow_atTop (show 0<xi/2 by linarith) |>.eventually
    <| eventually_ge_atTop <| box*C
  filter_upwards [eventually_gt_atTop (1:ℝ),hc,(tendsto_rpow_atTop (show 0<xi/4 by linarith) |>.eventually
    <| eventually_ge_atTop (4:ℝ))] with Z hZ hconst h4
  refine ⟨hZ,?_⟩
  intro M a Q R d h hQ hd hcap hdR hh n hY hn
  have hz := zero_lt_one.trans hZ
  have hs : dyadicScale n≤Z^(xi/2) := le_trans
      (retained_scale_le _ n (retainedAnnuli_mem _ _ hY n |>.mp hn).1)
      <| le_of_le_of_eq (mul_le_mul_of_nonneg_right h4 <| by positivity) <| by rw [←Real.rpow_add hz];congr 1;ring
  have hlo := retained_scale_lower _ _ hY n hn
  have hraw := reflected_scale_bound Z M a xi C Q R d h (dyadicScale n)
    hZ hC.le hQ.le hd.le (dyadicScale_pos n).le hcap hdR hh hs
  have hb : 1≤box*(dyadicScale n*(Q*d/(Z^a*h))) := le_of_eq_of_le (by ring) <| mul_le_mul hbox hlo zero_le_one <| by linarith
  refine ⟨hlo,Real.logb_nonneg hZ hb,?_⟩
  apply Real.logb_le_iff_le_rpow hZ (zero_lt_one.trans_le hb) |>.mpr
  calc
    _ ≤ box*C*Z^(M-a+xi/2) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left hraw <| by linarith) <| by ring
    _ ≤ Z^(M-a+xi) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right hconst <| by positivity) <| by rw [←Real.rpow_add hz];congr 1;ring

end OAI.SevenEighths.CenteredMomentReflectionRetainedLength

namespace OAI.SevenEighths.CenteredMomentOneReflectionScaleEnergy
open scoped Classical ContDiff ComplexConjugate
open Set CenteredMomentSectorLocalization
open CenteredMomentScaleSupremum (scaleTest)

lemma annulus_complex_support :
    Function.support (fun x : ℝ=>(annulus x:ℂ))⊆Icc (1/4) 1 := by
  intro x hx
  have hn : annulus x≠0 := by simpa using hx
  exact ⟨lt_of_not_ge (fun h=>hn <| annulus_zero_low x h) |>.le,
    lt_of_not_ge (fun h=>hn <| annulus_zero_high x h) |>.le⟩

lemma annulus_complex_smooth : ContDiff ℝ ∞ fun x : ℝ=>(annulus x:ℂ) :=
  Complex.ofRealCLM.contDiff.comp annulus_smooth

end OAI.SevenEighths.CenteredMomentOneReflectionScaleEnergy

namespace OAI.SevenEighths.CenteredMomentReflectedChoiceEnergy
open scoped Classical ContDiff
open HeckeFamily CenteredMomentSectorLocalization CenteredMomentReflectionWeightedEnergy
open CenteredMomentReflectedTruncation CenteredMomentReflectionDeletion
open CenteredMomentReflectionTailMass CenteredMomentNaturalPrimitive
open CenteredMomentReflectionRetainedLength Filter

theorem eventually_natural_choice_geometry (C xi : ℝ) (hC : 0<C) (hxi : 0<xi) :
    ∀ᶠ Z : ℝ in atTop,1<Z ∧ ∀(χ ψ : Character)(M a : ℝ),
      ψ.modulus.absNorm*(redundantIdeal χ.modulus ψ.modulus).absNorm≤χ.modulus.absNorm →
      (χ.modulus.absNorm:ℝ)≤C*Z^M →
      let S := redundantSet χ.modulus ψ.modulus
      ∀u : Index S,
      let Y := (ψ.modulus.absNorm:ℝ)*𝒩 (∏P∈u.1.1.val,P)/(Z^a*CenteredMomentReflectionDeletion.norm u.1.2.val)
      ∀hY : 0<Y,u.2∈retainedAnnuli (Z^(xi/4)) Y hY →
      1≤dyadicScale u.2*Y ∧
      0≤Real.log (dyadicScale u.2*Y) ∧
      Real.log (dyadicScale u.2*Y)≤(M-a+xi)*Real.log Z := by
  filter_upwards [eventually_actual_retained_length C 1 xi hC le_rfl hxi] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro χ ψ M a hcap hmod
  dsimp only
  intro u hY hu
  have hS := redundantSet_prime χ.modulus ψ.modulus
  have hQ : 0<(ψ.modulus.absNorm:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr ψ.modulus_ne_bot
  have hD := subset_product_norm_pos u.1.1.val
    fun P hP=>hS P <| Finset.mem_powerset.mp u.1.1.property hP
  have hh := hZ.2 M a _ _ _ _ hQ hD (by
    have hh : (ψ.modulus.absNorm:ℝ)*𝒩 (redundantIdeal χ.modulus ψ.modulus)≤(χ.modulus.absNorm:ℝ) := by exact_mod_cast hcap
    exact hh.trans hmod)
    (subset_norm_le _ _ hS <| Finset.mem_powerset.mp u.1.1.property)
    (restoration_norm_one _ u.1.2) u.2 hY hu
  simp only [one_mul] at hh
  refine ⟨hh.1,Real.log_nonneg hh.1,?_⟩
  have hlog := hh.2.2
  exact div_le_iff₀ (Real.log_pos hZ.1) |>.mp hlog

end OAI.SevenEighths.CenteredMomentReflectedChoiceEnergy
