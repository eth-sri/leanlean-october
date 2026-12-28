module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.SelectedExponents

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter Asymptotics MeasureTheory Real Finset Complex ShortDraftLatticeCount Ideal Set

open scoped Classical

namespace CubicEisenstein

lemma cosetHeight_continuous (r) : Continuous (cosetHeight r) := by
  induction r using Quotient.inductionOn with
  | _ M =>
    change Continuous (cosetHeight (cosetOf M))
    rw [funext (cosetHeight_cosetOf M)]
    exact hyperbolicHeight_continuous.comp (continuous_hyperbolic_action _)

lemma cuspCutoffCorrection_measurable (Y) (F) (hF : Measurable F) :
    Measurable (cuspCutoffCorrection Y F) := by
  unfold cuspCutoffCorrection
  apply Measurable.tsum
  intro r
  exact Measurable.ite ((isOpen_lt continuous_const (cosetHeight_continuous r)).measurableSet) (measurable_const.mul (hF.comp (cosetHeight_continuous r).measurable)) measurable_const

lemma cuspCutoffCorrection_norm_le (F) (C) (hC : 0≤C)
    (hF : ∀v,‖F v‖≤C) (w) : ‖cuspCutoffCorrection 1 F w‖≤C := by
  by_cases hh : ∃r : CuspCosets,1<cosetHeight r w
  · obtain ⟨r,hr⟩ := hh
    rw [show cuspCutoffCorrection 1 F w = (cosetCharacter r)⁻¹*F (cosetHeight r w) by
        unfold cuspCutoffCorrection
        rw [tsum_eq_single r]
        · simp [cuspCutoffTerm,hr]
        · intro y hy
          simp [cuspCutoffTerm,show ¬1<cosetHeight y w from fun hh => hy (high_coset_unique 1 le_rfl w y r hh hr)],norm_mul,norm_inv,
      norm_cosetCharacter,inv_one,one_mul]
    exact hF _
  · rwa [show cuspCutoffCorrection 1 F w=0 by
        unfold cuspCutoffCorrection
        rw [show (fun r => cuspCutoffTerm 1 F r w)= fun _ : CuspCosets => (0:ℂ) by
            funext r
            simp [cuspCutoffTerm,show ¬1<cosetHeight r w from fun h => hh ⟨r,h⟩],tsum_zero],norm_zero]

section
variable (a b : ℝ)

theorem kernelQuotientDefect_memLp (s) (ha : 0<a) (hab : a<b) :
    MemLp (kernelQuotientDefect a b s) 2 (integralQuotientVolume globalKubotaKernel) := by
  obtain ⟨C,hC,hbound⟩ := show ∃C : ℝ, 0≤C ∧ ∀w,‖smoothCuspSeedDefect a b s w‖≤C by
      obtain ⟨C,hC⟩ := (show HasCompactSupport (cuspSeedDefectProfile a b s) by
          apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
          intro v hv
          by_contra hn
          exact hv (cuspSeedDefectProfile_zero a b s v hab (by simpa only [Set.mem_Icc,not_and_or,not_le] using hn))).exists_bound_of_continuous
        (cuspSeedDefectProfile_continuous a b s ha hab)
      refine ⟨max C 0,le_max_right _ _,fun w => ?_⟩
      exact cuspCutoffCorrection_norm_le _ _ (le_max_right _ _) (fun v => (hC v).trans (le_max_left _ _)) w
  apply MemLp.of_bound (show Measurable (kernelQuotientDefect a b s) from measurable_from_quotient.mpr (cuspCutoffCorrection_measurable 1 _ (cuspSeedDefectProfile_continuous a b s ha hab).measurable)).aestronglyMeasurable C
  apply Filter.Eventually.of_forall
  intro q
  induction q using Quotient.inductionOn with
  | _ w => exact hbound w

section
variable (ha : 0<a) (hab : a<b) (s : ℂ)

def kernelL2Defect : KernelQuotientL2 :=
  (kernelQuotientDefect_memLp a b s ha hab).toLp (kernelQuotientDefect a b s)

lemma kernelL2Defect_ae_eq :
    kernelL2Defect a b ha hab s =ᵐ[integralQuotientVolume globalKubotaKernel]
      kernelQuotientDefect a b s :=
  MemLp.coeFn_toLp _

end

end

open scoped MatrixGroups

lemma cuspCutoffCorrection_add (F G) (w) :
    cuspCutoffCorrection 1 (F+G) w=cuspCutoffCorrection 1 F w+cuspCutoffCorrection 1 G w := by
  unfold cuspCutoffCorrection
  rw [←(cuspCutoffTerm_summable 1 le_rfl F w).tsum_add (cuspCutoffTerm_summable 1 le_rfl G w)]
  apply tsum_congr
  intro r
  simp only [cuspCutoffTerm,Pi.add_apply]
  grind

lemma cuspCutoffCorrection_smul (c : ℂ) (F) (w) :
    cuspCutoffCorrection 1 (c • F) w=c • cuspCutoffCorrection 1 F w := by
  unfold cuspCutoffCorrection
  rw [smul_eq_mul,←tsum_mul_left]
  apply tsum_congr
  intro r
  simp only [cuspCutoffTerm,Pi.smul_apply,smul_eq_mul]
  grind

variable (a b : ℝ)

section
variable (hab : a≤b)

def compactHeightProfile (F : C(Set.Icc a b,ℂ))  :=
  (Set.Icc a b).indicator (fun v => F (Set.projIcc a b hab v))

lemma compactHeightProfile_add (F G) :
    compactHeightProfile a b hab (F+G)=compactHeightProfile a b hab F+compactHeightProfile a b hab G := by
  funext v
  simp [compactHeightProfile,Set.indicator_add]

lemma compactHeightProfile_smul (c : ℂ) (F) :
    compactHeightProfile a b hab (c • F)=c • compactHeightProfile a b hab F := by
  funext v
  by_cases hv : v∈Set.Icc a b <;> simp [compactHeightProfile,hv]

section
variable (F : C(Set.Icc a b,ℂ))

def kernelCompactProfile :
    IntegralOrbitQuotient globalKubotaKernel → ℂ :=
  Quotient.lift (cuspCutoffCorrection 1 (compactHeightProfile a b hab F)) (by
    rintro w u ⟨M,hM⟩
    rw [←hM]
    obtain ⟨hM,hchar⟩ := (globalKubotaKernel_mem (M:SL(2,ActualEisensteinCubic.O))).mp M.property
    have he := cuspCutoffCorrection_automorphy 1 le_rfl (compactHeightProfile a b hab F)
      (⟨(M:SL(2,ActualEisensteinCubic.O)),hM⟩ : CubicKubota.levelThree) w
    rw [hchar,one_mul] at he
    exact he.symm)

lemma kernelCompactProfile_norm_le
    (q) : ‖kernelCompactProfile a b hab F q‖≤‖F‖ := by
  induction q using Quotient.inductionOn with
  | _ w =>
    exact cuspCutoffCorrection_norm_le _ _ (norm_nonneg F)
      (by
          intro v
          unfold compactHeightProfile
          by_cases hv : v∈Set.Icc a b
          · rw [Set.indicator_of_mem hv]
            exact F.norm_coe_le_norm _
          · rw [Set.indicator_of_notMem hv,norm_zero]
            exact norm_nonneg _) w

lemma kernelCompactProfile_memLp :
    MemLp (kernelCompactProfile a b hab F) 2 (integralQuotientVolume globalKubotaKernel) :=
  MemLp.of_bound (show Measurable (kernelCompactProfile a b hab F) from measurable_from_quotient.mpr (cuspCutoffCorrection_measurable 1 _
      ((F.continuous.comp continuous_projIcc).measurable.indicator measurableSet_Icc))).aestronglyMeasurable ‖F‖
    (Filter.Eventually.of_forall (kernelCompactProfile_norm_le a b hab F))

lemma kernelCompactProfile_add (G) :
    kernelCompactProfile a b hab (F+G)=kernelCompactProfile a b hab F+kernelCompactProfile a b hab G := by
  funext q
  induction q using Quotient.inductionOn with
  | _ w =>
    change cuspCutoffCorrection 1 _ w=_
    rw [compactHeightProfile_add,cuspCutoffCorrection_add]
    rfl

end

lemma kernelCompactProfile_smul (c : ℂ) (F) :
    kernelCompactProfile a b hab (c • F)=c • kernelCompactProfile a b hab F := by
  funext q
  induction q using Quotient.inductionOn with
  | _ w =>
    change cuspCutoffCorrection 1 _ w=_
    rw [compactHeightProfile_smul,cuspCutoffCorrection_smul]
    rfl

def compactProfileL2Linear : C(Set.Icc a b,ℂ) →ₗ[ℂ] KernelQuotientL2 where
  toFun F := (kernelCompactProfile_memLp a b hab F).toLp (kernelCompactProfile a b hab F)
  map_add' F G := by
    apply Lp.ext
    grw [MemLp.coeFn_toLp,Lp.coeFn_add,MemLp.coeFn_toLp,MemLp.coeFn_toLp]
    rw [kernelCompactProfile_add]
  map_smul' c F := by
    apply Lp.ext
    grw [MemLp.coeFn_toLp,Lp.coeFn_smul,MemLp.coeFn_toLp]
    rw [kernelCompactProfile_smul]
    simp

def compactProfileL2 : C(Set.Icc a b,ℂ) →L[ℂ] KernelQuotientL2 :=
  (compactProfileL2Linear a b hab).mkContinuous
    ((measureUnivNNReal (integralQuotientVolume globalKubotaKernel) : ℝ)^((2:ℝ)⁻¹))
    (by
        intro F
        apply Lp.norm_le_of_ae_bound (norm_nonneg F)
        filter_upwards [MemLp.coeFn_toLp (kernelCompactProfile_memLp a b hab F)] with q hq
        change ‖((kernelCompactProfile_memLp a b hab F).toLp (kernelCompactProfile a b hab F)) q‖≤‖F‖
        rw [hq]
        exact kernelCompactProfile_norm_le a b hab F q)

lemma compactProfileL2_ae_eq (F) :
    compactProfileL2 a b hab F =ᵐ[integralQuotientVolume globalKubotaKernel]
      kernelCompactProfile a b hab F :=
  MemLp.coeFn_toLp (kernelCompactProfile_memLp a b hab F)

end

def compactLogProfile (ha : 0<a) : C(Set.Icc a b,ℂ) :=
  ⟨fun v => (Real.log v ),Complex.continuous_ofReal.comp
    (continuous_subtype_val.log (fun v => (ha.trans_le v.2.1).ne'))⟩

def compactDefectSecond : C(Set.Icc a b,ℂ) where
  toFun v := (v:ℂ)^2*((deriv (deriv (cuspTransition a b)) (v:ℝ):ℝ):ℂ)
  continuous_toFun := by
    have hd := (contDiff_infty_iff_deriv.mp (cuspTransition_contDiff a b)).2
    have hdd := (contDiff_infty_iff_deriv.mp hd).2
    fun_prop

def compactDefectFirst : C(Set.Icc a b,ℂ) where
  toFun v := (v:ℂ)*((deriv (cuspTransition a b) (v:ℝ):ℝ):ℂ)
  continuous_toFun := by
    have hd := (contDiff_infty_iff_deriv.mp (cuspTransition_contDiff a b)).2
    fun_prop

variable (ha : 0<a)

section
variable (s : ℂ)

def compactDefectProfile  :=
  NormedSpace.exp (s • compactLogProfile a b ha)*
    (compactDefectSecond a b+(2*s-1) • compactDefectFirst a b)

lemma compactDefectProfile_apply (v) :
    compactDefectProfile a b ha s v=cuspSeedDefectProfile a b s v := by
  have hexp := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ v)
    (continuous_eval_const v) (s • compactLogProfile a b ha)
  change (NormedSpace.exp (s • compactLogProfile a b ha)) v*
    (compactDefectSecond a b v+(2*s-1)*compactDefectFirst a b v)=_
  change (NormedSpace.exp (s • compactLogProfile a b ha)) v=
    NormedSpace.exp ((s • compactLogProfile a b ha) v) at hexp
  rw [hexp,←Complex.exp_eq_exp_ℂ]
  simp only [compactLogProfile,ContinuousMap.smul_apply,smul_eq_mul,
    compactDefectSecond,compactDefectFirst,cuspSeedDefectProfile,positiveHeightPower,
    logRatioPower,Real.log_one,sub_zero,ContinuousMap.coe_mk]
  ring

end

theorem kernelL2Defect_entire (hab : a<b) :
    Differentiable ℂ (kernelL2Defect a b ha hab) := by
  rw [funext (fun s => (show compactProfileL2 a b hab.le (compactDefectProfile a b ha s)=kernelL2Defect a b ha hab s by
      apply Lp.ext
      grw [compactProfileL2_ae_eq,kernelL2Defect_ae_eq]
      apply Filter.Eventually.of_forall
      intro q
      induction q using Quotient.inductionOn with
      | _ w =>
        change cuspCutoffCorrection 1 (compactHeightProfile a b hab.le (compactDefectProfile a b ha s)) w=
          cuspCutoffCorrection 1 (cuspSeedDefectProfile a b s) w
        rw [show compactHeightProfile a b hab.le (compactDefectProfile a b ha s)=cuspSeedDefectProfile a b s by
            funext v
            by_cases hv : v∈Set.Icc a b
            · rw [compactHeightProfile,Set.indicator_of_mem hv,Set.projIcc_of_mem hab.le hv,
                compactDefectProfile_apply]
            · rw [compactHeightProfile,Set.indicator_of_notMem hv]
              exact (cuspSeedDefectProfile_zero a b s v hab (by grind)).symm]).symm)]
  exact (compactProfileL2 a b hab.le).differentiable.comp (by
      have he := differentiable_exp_smul_const ℂ (compactLogProfile a b ha)
      exact he.mul ((differentiable_const _).add
        (((differentiable_const (2:ℂ)).mul differentiable_id |>.sub (differentiable_const 1)).smul
          (differentiable_const (compactDefectFirst a b)))))
