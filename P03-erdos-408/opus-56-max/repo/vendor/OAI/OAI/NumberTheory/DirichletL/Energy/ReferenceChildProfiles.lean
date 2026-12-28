module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceChild

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentEnergyReferenceChildProfiles

open HeckeFamily HeckeDyadic CenteredMomentEnergyState CenteredMomentEnergyReferenceState CenteredMomentEnergyReferenceChild CenteredMomentEnergyProfiles CenteredMomentAllocatedNaturalRadial CenteredMomentCommonMaskExpansion CenteredMomentCommonMaskEnergy CenteredMomentInductionEnergy CenteredMomentOriginalRadialComparison CenteredMomentFiniteProfileExceptional CenteredMomentScaleSupremum CenteredMomentSectorLocalization CenteredMomentLattice

def reflectionProfiles {a b }(ha:0<a)(hlo:a≤1/4)(hhi:1≤b)
    (W:𝓢(ℝ,ℂ))(hs:Function.support W ⊆Set.Icc a b)
    (j k)(v t) :=
  independentProfiles ha (derivativeChoice (annulusSeed a b hlo hhi).profile j)
    (derivativeChoice W k)
    (derivativeChoice_support _ _ _ (annulusSeed a b hlo hhi).support j)
    (derivativeChoice_support _ _ _ hs k) (-2*Real.pi*v) t

theorem reflected_child_ray_energy {α }[Fintype α][DecidableEq α]
    {Z Bmask bΦ a b:ℝ}(s:NaturalState Z Bmask bΦ)(ha:0<a)(hlo:a≤1/4)(hhi:1≤b)
    (W:𝓢(ℝ,ℂ))(hs:Function.support W ⊆Set.Icc a b)
    (F)(pool:α→Finset (Ideal O))(ν:α→Character)(Wslot:α→ℝ→ℂ)(P σ freq:α→ℝ)
    (hp:∀i∈F,∀I∈pool i,Prime I)(hP:∀i∈F,0<P i)
    (j k)(v t X₁ X₂)(hX₁:0<X₁)(hX₂:0<X₂):
    radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false
      (scaleTest (fun y:ℝ=>(annulus y:ℂ)) j) X₁ 0 (-2*Real.pi*v) *
      polynomial (naturalCharacter s.character z) false (scaleTest W k) X₂ 0 t *
      ∏i∈F,naturalSlot (naturalCharacter s.character z) (pool i)
        (heightCoefficient (fun I=>idealCoeff (ν i) I*HeckePrimeAnnular.annularWeight (Wslot i) (P i) (σ i) (freq i) I) t) (P i))
      (effectiveState s).radial.keep s.radial.profile s.radial.scale=
    energy (unpuncturedState s).character (unpuncturedState s).mask 1 0
      ((reflectionProfiles ha hlo hhi W hs j k v t).profile 0)
      ((reflectionProfiles ha hlo hhi W hs j k v t).profile 1)
      (fun i:F=>pool i)
      (fun (i:F) I=>idealCoeff (ν i) I*HeckePrimeAnnular.annularWeight (Wslot i) (P i) (σ i) (t+freq i) I)
      (fun i:F=>P i) X₁ X₂
      (unpuncturedState s).radial.keep (unpuncturedState s).radial.profile (unpuncturedState s).radial.scale :=by
  simpa only [derivativeChoice_apply,show ((annulusSeed a b hlo hhi).profile:ℝ→ℂ)= fun y:ℝ=>(annulus y:ℂ) from funext annulusTemplate_apply,reflectionProfiles] using independent_child_ray_energy s ha
        (derivativeChoice (annulusSeed a b hlo hhi).profile j) (derivativeChoice W k)
        (derivativeChoice_support _ _ _ (annulusSeed a b hlo hhi).support j)
        (derivativeChoice_support _ _ _ hs k) F pool ν Wslot P σ freq hp hP
        t (-2*Real.pi*v) t X₁ X₂ hX₁ hX₂

theorem independent_profile_control (a b)(ha:0<a)(S):
    ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧
      ∀(W₁ W₂:𝓢(ℝ,ℂ)),∀hs₁:Function.support W₁ ⊆Set.Icc a b,
      ∀hs₂:Function.support W₂ ⊆Set.Icc a b,∀t₁ t₂:ℝ,
      (independentProfiles ha W₁ W₂ hs₁ hs₂ t₁ t₂).control S≤
        C*(sourceControl T W₁*sourceControl T W₂)*(1+‖t₁‖+‖t₂‖)^(2*n) :=by
  obtain ⟨n,T,C,hC,hc⟩:=normPowerProfile_source_control a b ha S
  refine ⟨n,T,C^2,sq_pos_of_pos hC,?_⟩
  intro W₁ W₂ hs₁ hs₂ t₁ t₂
  apply (mul_le_mul (show S.sup (schwartzSeminormFamily ℝ ℝ ℂ) (normPowerProfile W₁ a b ha hs₁ (W₁.smooth ⊤) t₁)≤C*sourceControl T W₁*(1+‖t₁‖+‖t₂‖)^n from (hc W₁ hs₁ t₁).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by simp) n) (mul_nonneg hC.le (sourceControl_nonneg _ _)))) (show S.sup (schwartzSeminormFamily ℝ ℝ ℂ) (normPowerProfile W₂ a b ha hs₂ (W₂.smooth ⊤) t₂)≤C*sourceControl T W₂*(1+‖t₁‖+‖t₂‖)^n from (hc W₂ hs₂ t₂).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by simp) n) (mul_nonneg hC.le (sourceControl_nonneg _ _)))) (apply_nonneg _ _)
    (mul_nonneg (mul_nonneg hC.le (sourceControl_nonneg _ _)) (by positivity))).trans_eq
  rw [show (1+‖t₁‖+‖t₂‖)^(2*n)=((1+‖t₁‖+‖t₂‖)^n)^2 by ring]
  ring

lemma derivative_choice_control (S):
    ∃T,∃C,0<C ∧ ∀W,∀j,
      sourceControl S (derivativeChoice W j)≤C*sourceControl T W :=by
  obtain ⟨T,C,hC,hc⟩:=OAI.EisensteinSchwartzPoisson.schwartzCLM_finite_seminorm_control DetectorDictionaryInverseUniform.scaleCLM S
  refine ⟨S∪T,1+C,by positivity,?_⟩
  intro W j
  by_cases hj:j=0
  · simp only [derivativeChoice,ite_eq_left hj]
    exact (Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_left) W).trans (le_mul_of_one_le_left (sourceControl_nonneg _ _) (by linarith))
  · simp only [derivativeChoice,ite_eq_right hj]
    exact (hc W).trans (mul_le_mul (by linarith) (Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_right) W) (sourceControl_nonneg _ _) (by positivity))
