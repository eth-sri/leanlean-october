module

public import OAI.NumberTheory.DirichletL.Moments.AllocatedChildCapacity
public import OAI.NumberTheory.DirichletL.Energy.InputParentCapacity
public import OAI.NumberTheory.DirichletL.Moments.FirstSecondCapacityDefect

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyDeletedChildCapacity

open HeckeFamily CenteredMomentAllocatedNaturalSource CenteredMomentAllocatedChildCapacity CenteredMomentRetainedProfile CenteredMomentDivisorAllocation CenteredMomentDivisorRaw CenteredMomentEnergyBands CenteredMomentEnergyInputParentCapacity CenteredMomentLiveCapacity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable (Z U : ℝ) (F : Finset (Ideal O))

def postmaskLength  :=
  length Z (clippedScale U/ (∏I∈F,I).absNorm)

lemma postmaskLength_le
    (hZ : 1<Z) (hF : ∀I∈F,I≠0) :
    postmaskLength Z U F≤Real.logb Z (clippedScale U) :=
  postmask_length_le Z U _ hZ (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
        (Finset.prod_ne_zero_iff.mpr hF)))

end

def deletedExcess (D : Ideal O)
    (a)
    (Z X₁ X₂ κ M) (P : ι→ℝ) (F₁ F₂) (J)  :=
  excess (liveIndices D a\J) (fun i=>Real.logb Z (P i))
    (postmaskLength Z (rawScale D a X₁ 0) F₁)
    (postmaskLength Z (rawScale D a X₂ 1) F₂) M κ

theorem child_paid_width (χ) (D)
    (a)
    (V₁ V₂) (pool) (β) (P : ι→ℝ)
    (t Z X₁ X₂ κ A M Mnom Mactual w ell δ₁ δ₂ θ : ℝ)
    (h₁ : 0<X₁) (h₂ : 0<X₂) (F₁ F₂) (J)
    (hZ : 1<Z) (hκ : 0≤κ) (hP : ∀i,1≤P i)
    (hF₁ : ∀I∈F₁,I≠0) (hF₂ : ∀I∈F₂,I≠0)
    (hne : child χ D a V₁ V₂ pool β P t X₁ X₂ h₁ h₂ F₁ F₂ J≠0)
    (hparent : A+(6*κ-1)* ∑i,Real.logb Z (P i) ≤M)
    (hshift : Real.logb Z (X₁*X₂*∏i,P i)-Mnom≤A-M+6*(w+ell)+δ₁)
    (hwidth : Mactual-Mnom≤δ₂) (hw : 0≤w) (hell : 0≤ell)
    (hδ₁ : 0≤δ₁) (hδ₂ : 0≤δ₂) (hθ : 0≤θ)
    (hclip : Real.logb Z (max 1 V₁.b*max 1 V₂.b)≤2*θ) :
    Mactual+deletedExcess D a Z X₁ X₂ κ Mactual P F₁ F₂ J/6≤
      Mnom+δ₂+w+ell+δ₁/6+θ/3 := by
  have he:=show deletedExcess D a Z X₁ X₂ κ Mactual P F₁ F₂ J≤ max (6*(w+ell)+δ₁+2*θ+Mnom-Mactual) 0 by
      obtain ⟨hs₁,hs₂⟩:=show 1≤rawScale D a X₁ 0*V₁.b ∧ 1≤rawScale D a X₂ 1*V₂.b by
          have hp:=left_ne_zero_of_mul hne
          exact ⟨profile_polynomial_survives χ V₁ _ (rawScale_pos D a X₁ h₁ 0) t _ 0 0
            (left_ne_zero_of_mul hp),
            profile_polynomial_survives χ V₂ _ (rawScale_pos D a X₂ h₂ 1) t _ 0 0
              (right_ne_zero_of_mul hp)⟩
      apply (show deletedExcess D a Z X₁ X₂ κ Mactual P F₁ F₂ J≤ max (plainLogs D a Z X₁ X₂+6*κ*remainingLogs D a Z P-Mactual) 0 by
          have h₁:=postmaskLength_le Z (rawScale D a X₁ 0) F₁ hZ hF₁
          have h₂:=postmaskLength_le Z (rawScale D a X₂ 1) F₂ hZ hF₂
          have hsum: ∑i∈liveIndices D a\J,Real.logb Z (P i) ≤remainingLogs D a Z P :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun i _ _=>Real.logb_nonneg hZ (hP i))
          unfold deletedExcess excess plainLogs
          gcongr).trans
      apply (show max (plainLogs D a Z X₁ X₂+6*κ*remainingLogs D a Z P-Mactual) 0≤ max (Real.logb Z (X₁*X₂*∏i,P i)-Real.logb Z (formalReductionFactor D a P)-Mactual+ (6*κ-1)*remainingLogs D a Z P+Real.logb Z (max 1 V₁.b*max 1 V₂.b)) 0 by
          have hP := (fun i=>zero_lt_one.trans_le (hP i))
          rw [show plainLogs D a Z X₁ X₂+6*κ*remainingLogs D a Z P-Mactual= Real.logb Z (X₁*X₂*∏i,P i)-Real.logb Z (formalReductionFactor D a P)-Mactual+ (6*κ-1)*remainingLogs D a Z P+ clippingLoss Z (rawScale D a X₁ 0) (rawScale D a X₂ 1) by
              have hv := show Real.logb Z (rawScale D a X₁ 0)+Real.logb Z (rawScale D a X₂ 1)+remainingLogs D a Z P= Real.logb Z (X₁*X₂*∏i,P i)-Real.logb Z (formalReductionFactor D a P) by
                  have hr : 0<formalReductionFactor D a P :=
                    mul_pos (selectedNorm_pos D a) (Finset.prod_pos (fun i _=>hP i))
                  have hh := congrArg (Real.logb Z) (show rawScale D a X₁ 0*rawScale D a X₂ 1* ∏i∈liveIndices D a,P i = (X₁*X₂*∏i,P i)/formalReductionFactor D a P by
                      have hr : 0<formalReductionFactor D a P :=
                        mul_pos (selectedNorm_pos D a) (Finset.prod_pos (fun i _=>hP i))
                      apply (eq_div_iff hr.ne').mpr
                      simpa only [rawScale,div_mul_div_comm,rawRemaining,selectedNorm] using
                        CenteredMomentDivisorRaw.raw_scale_identity D a (X₁*X₂) P)
                  rw [Real.logb_div (mul_pos (mul_pos h₁ h₂) (Finset.prod_pos (fun i _=>hP i))).ne' hr.ne',
                    Real.logb_mul (mul_pos (rawScale_pos D a X₁ h₁ 0) (rawScale_pos D a X₂ h₂ 1)).ne'
                      (Finset.prod_pos (fun i _=>hP i)).ne',
                    Real.logb_mul (rawScale_pos D a X₁ h₁ 0).ne' (rawScale_pos D a X₂ h₂ 1).ne',
                    Real.logb_prod _ _ (fun i _=>(hP i).ne')] at hh
                  exact hh
              rw [plainLogs,clipped_pair_log Z _ _ hZ (rawScale_pos D a X₁ h₁ 0) (rawScale_pos D a X₂ h₂ 1)]
              nlinarith]
          have hc := (show 0≤clippingLoss Z (OAI.SevenEighths.CenteredMomentAllocatedNaturalSource.rawScale D a X₁ 0) (OAI.SevenEighths.CenteredMomentAllocatedNaturalSource.rawScale D a X₂ 1) ∧ clippingLoss Z (OAI.SevenEighths.CenteredMomentAllocatedNaturalSource.rawScale D a X₁ 0) (OAI.SevenEighths.CenteredMomentAllocatedNaturalSource.rawScale D a X₂ 1)≤Real.logb Z (max 1 V₁.b*max 1 V₂.b) by
              have one (U b : ℝ) (hU : 0<U) (hs : 1≤U*b) :
                  max (-Real.logb Z U) 0≤Real.logb Z (max 1 b) := by
                have hl := Real.logb_le_logb_of_le hZ
                  (zero_lt_one.trans_le (clippedScale_ge_one U)) (show clippedScale U≤max 1 b*U by
                      apply max_le
                      · exact hs.trans (by nlinarith [le_max_right (1:ℝ) b])
                      · nlinarith [le_max_left (1:ℝ) b])
                rw [clipped_log Z U hZ hU,Real.logb_mul (show 0<max 1 b by positivity).ne' hU.ne'] at hl
                linarith
              refine ⟨add_nonneg (le_max_right _ _) (le_max_right _ _),?_⟩
              rw [Real.logb_mul (ne_of_gt (zero_lt_one.trans_le (le_max_left 1 V₁.b)))
                (ne_of_gt (zero_lt_one.trans_le (le_max_left 1 V₂.b)))]
              exact add_le_add (one (OAI.SevenEighths.CenteredMomentAllocatedNaturalSource.rawScale D a X₁ 0) V₁.b (rawScale_pos D a X₁ h₁ 0) hs₁) (one (OAI.SevenEighths.CenteredMomentAllocatedNaturalSource.rawScale D a X₂ 1) V₂.b (rawScale_pos D a X₂ h₂ 1) hs₂)).2
          gcongr).trans
      apply max_le_max _ le_rfl
      linarith [show -Real.logb Z (formalReductionFactor D a P)+(6*κ-1)*remainingLogs D a Z P≤ (6*κ-1)* ∑i,Real.logb Z (P i) by
          nlinarith [show ∑i,Real.logb Z (P i) -remainingLogs D a Z P≤ Real.logb Z (formalReductionFactor D a P) by
              have hp:∀i,0<P i:=by grind
              have hs:=congrArg (Real.logb Z) (split_slot_product D a P)
              rw [Real.logb_mul (Finset.prod_pos (fun i _=>hp i)).ne'
                (Finset.prod_pos (fun i _=>hp i)).ne',
                Real.logb_prod _ _ (fun i _=>(hp i).ne'),
                Real.logb_prod _ _ (fun i _=>(hp i).ne'),
                Real.logb_prod _ _ (fun i _=>(hp i).ne')] at hs
              rw [formalReductionFactor,Real.logb_mul (selectedNorm_pos D a).ne'
                (Finset.prod_pos (fun i _=>hp i)).ne',
                Real.logb_prod _ _ (fun i _=>(hp i).ne')]
              dsimp only [remainingLogs]
              linarith [Real.logb_nonneg hZ (selectedNorm_ge_one D a)], show remainingLogs D a Z P≤∑i,Real.logb Z (P i) from Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _=>Real.logb_nonneg hZ (hP i))]]
  grind
