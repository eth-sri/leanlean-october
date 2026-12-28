module

public import OAI.NumberTheory.DirichletL.Eisenstein.HyperbolicSpace
public import OAI.NumberTheory.DirichletL.CubicSieve.RowMajorants

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT Ideal NumberField RingOfIntegers Set

open scoped Classical

lemma breveE_embedding_div_traceLambda (n : O) :
    ShortDraftTrace.breveE (eisEmbedding n/eisLam)=1 := by
  rw [← ActualEisensteinCoordinates.eval_coords n,eisEmbedding_eval]
  exact ConcreteBreveE.breveE_period_coordinates _ _

def cuspFrequency (h : O)  := eisEmbedding h/(3*eisLam)

section
variable (h n : O)

lemma cuspFrequency_period :
    ShortDraftTrace.breveE (cuspFrequency h*(3*eisEmbedding n))=1 := by
  rw [show cuspFrequency h*(3*eisEmbedding n)=eisEmbedding (h*n)/eisLam by
      rw [cuspFrequency,map_mul]
      field_simp]
  exact breveE_embedding_div_traceLambda _

lemma cuspFrequency_negative_period (z) :
    ShortDraftTrace.breveE (-cuspFrequency h*(z+3*eisEmbedding n))=
      ShortDraftTrace.breveE (-cuspFrequency h*z) := by
  rw [mul_add,AddChar.map_add_eq_mul]
  have hp : ShortDraftTrace.breveE (-cuspFrequency h*(3*eisEmbedding n))=1 := by
    rw [neg_mul,AddChar.map_neg_eq_inv,cuspFrequency_period,inv_one]
  grind

end

lemma trace_mul_integrable (f) (hf : Integrable f) (freq) :
    Integrable (fun z => f z*ShortDraftTrace.breveE (-freq*z)) := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul (show Continuous (fun z : ℂ => ShortDraftTrace.breveE (-freq*z)) by
      change Continuous (fun z : ℂ => Complex.exp (2*Real.pi*Complex.I*
        (-freq*z +starRingEnd ℂ (-freq*z))))
      fun_prop).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun z => by simp only [norm_mul,breveE_norm,mul_one,le_refl]

lemma continuous_inverse_upper_operator (v) (hv : 0 < v) :
    Continuous (fun z => rowOperator (upperSection z v hv)⁻¹) := by
  apply continuous_clm_apply.mpr
  intro u
  apply continuous_pi
  intro i
  simp only [rowOperator_apply,upperSection,
    Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  fun_prop

lemma norm_mem_periodDomain (z) (hz : z ∈ periodDomain) :
    ‖z‖ ≤ ∑ i : Fin 2, ‖periodBasis i‖ := by
  simpa only [(ZSpan.fract_eq_self (b := periodBasis)).mpr hz] using ZSpan.norm_fract_le periodBasis z

lemma periodDomain_finiteMeasure : IsFiniteMeasure (volume.restrict periodDomain) := by
  constructor
  rw [Measure.restrict_apply_univ,periodDomain_volume]
  exact ENNReal.ofReal_lt_top

section

open CubicJacobiGlobal

section
variable (v : ℝ)

def shiftedHeightKernel (s b z)  :=
  v ^(-s)*hyperbolicKernel s ((z+b)/ v)

lemma shiftedHeightKernel_integrable (hv : 0 < v) (s b) (hs : 1 < s.re) :
    Integrable (shiftedHeightKernel v s b) := by
  apply ((((hyperbolicKernel_integrable s hs).comp_smul (inv_ne_zero hv.ne')).comp_add_right b).const_mul (v^(-s))).congr
  exact Eventually.of_forall fun z => by
    simp only [shiftedHeightKernel,Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

end

lemma primitiveTerm_eq_shiftedHeightKernel (z) (v) (hv : 0 < v)
    (s) (c d) (hc : c ≠ 0) :
    primitiveTerm z v s c d =
      eisEmbedding (symbol c d)*(‖eisEmbedding c‖^2:ℝ) ^ (-s) *
        shiftedHeightKernel v s (eisEmbedding d/eisEmbedding c) z := by
  have hc' := eisEmbedding_ne_zero hc
  have hnorm : 0 < ‖eisEmbedding c‖^2 := by positivity
  unfold primitiveTerm shiftedHeightKernel hyperbolicKernel
  rw [show v/(‖eisEmbedding c*z+eisEmbedding d‖^2+‖eisEmbedding c‖^2*v^2) = (‖eisEmbedding c‖^2*v *(1+‖(z+eisEmbedding d/eisEmbedding c)/v‖^2))⁻¹ by
      rw [show eisEmbedding c*z+eisEmbedding d = eisEmbedding c*(z+eisEmbedding d/eisEmbedding c) by field_simp,norm_mul,mul_pow,norm_div,Complex.norm_real,Real.norm_of_nonneg hv.le]
      field_simp
      ring,Complex.ofReal_inv,Complex.inv_cpow_ofReal_nonneg (by positivity),← Complex.cpow_neg, Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (mul_nonneg hnorm.le hv.le) (by positivity),
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hnorm.le hv.le]
  ring

lemma traceIntegral_translate (f : ℂ → ℂ) (b freq) :
    ∫ z : ℂ,f (z+b)*ShortDraftTrace.breveE (-freq*z) =
      ShortDraftTrace.breveE (freq*b)* ∫ z : ℂ,f z*ShortDraftTrace.breveE (-freq*z) := by
  have heq (z : ℂ) : f (z+b)*ShortDraftTrace.breveE (-freq*z)=
      ShortDraftTrace.breveE (freq*b)*(f (z+b)*ShortDraftTrace.breveE (-freq*(z+b))) := by
    rw [mul_left_comm (ShortDraftTrace.breveE (freq*b)),
      ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [heq]
  rw [integral_const_mul,integral_add_right_eq_self (fun z => f z*ShortDraftTrace.breveE (-freq*z)) b]

lemma traceIntegral_shiftedHeightKernel (v) (hv : 0 < v) (s b freq) :
    ∫ z : ℂ,shiftedHeightKernel v s b z*ShortDraftTrace.breveE (-freq*z) =
      v ^(2-s)*ShortDraftTrace.breveE (freq*b)*sourceFourierKernel s (freq*v) := by
  simp only [shiftedHeightKernel,mul_assoc]
  rw [integral_const_mul,traceIntegral_translate (fun z => hyperbolicKernel s (z/(v:ℂ))) b freq,
    show ∫ z : ℂ,hyperbolicKernel s (z/(v:ℂ))*ShortDraftTrace.breveE (-freq*z) = (v:ℂ)^2*sourceFourierKernel s (freq*v) by
        have heq (z : ℂ) : hyperbolicKernel s (z/(v:ℂ))*ShortDraftTrace.breveE (-freq*z)=
            (fun w : ℂ => hyperbolicKernel s w*ShortDraftTrace.breveE (-(freq*v)*w)) (v⁻¹ • z) := by
          simp only [Complex.real_smul,Complex.ofReal_inv]
          congr 2
          · ring
          · field_simp [Complex.ofReal_ne_zero.mpr hv.ne']
        simp_rw [heq]
        simpa only [Complex.finrank_real_complex,Complex.real_smul,Complex.ofReal_pow,sourceFourierKernel] using Measure.integral_comp_inv_smul_of_nonneg (volume : Measure ℂ)
              (fun w : ℂ => hyperbolicKernel s w*ShortDraftTrace.breveE (-(freq*v)*w)) hv.le]
  have hp : (v:ℂ)^(-s)*v^2=(v:ℂ)^(2-s) := by
    rw [← Complex.cpow_natCast,← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hv.ne')]
    congr 1
    ring
  grind

end

section

open scoped Pointwise

lemma period_integral_translation (f : ℂ → ℂ)
    (hperiod : ∀ (n : O) (z : ℂ), f (z+3*eisEmbedding n)=f z) (b) :
    ∫ z in periodDomain,f (b+z) =∫ z in periodDomain,f z := by
  have hperiod' (n : periodLattice) (z : ℂ) : f (n+ᵥz)=f z := by
    obtain ⟨m,rfl⟩ := periodEquiv.surjective n
    change f (3*eisEmbedding m+z)=f z
    simpa only [add_comm] using hperiod m z
  exact ((measurePreserving_add_left volume b).setIntegral_image_emb
        (measurableEmbedding_const_vadd b) f periodDomain).symm.trans (periodDomain_fundamental.setIntegral_eq (periodDomain_fundamental.vadd_of_comm b) hperiod').symm

variable (h : O)

lemma cuspFrequency_ne_zero (hh : h ≠ 0) : cuspFrequency h ≠ 0 :=
  div_ne_zero (eisEmbedding_ne_zero hh) (mul_ne_zero (by norm_num) eisLam_ne_zero)

theorem integral_cusp_character :
    ∫ z in periodDomain,ShortDraftTrace.breveE (-cuspFrequency h*z) =
      if h=0 then ((9*Real.sqrt 3/2:ℝ):ℂ) else 0 := by
  by_cases hh : h=0
  · subst h
    simp only [cuspFrequency,map_zero,zero_div,neg_zero,zero_mul,
      AddChar.map_zero_eq_one,ite_true,setIntegral_const,measureReal_def,periodDomain_volume,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 9*Real.sqrt 3/2),Complex.real_smul,mul_one]
  · rw [ite_eq_right hh]
    let freq := cuspFrequency h
    let b : ℂ := -(4*freq)⁻¹
    have hfreq : freq ≠ 0 := cuspFrequency_ne_zero h hh
    have heq := period_integral_translation
      (fun z => ShortDraftTrace.breveE (-freq*z))
      (fun n z => cuspFrequency_negative_period h n z) b
    have hpoint (z : ℂ) : ShortDraftTrace.breveE (-freq*(b+z))=
        -ShortDraftTrace.breveE (-freq*z) := by
      rw [mul_add,AddChar.map_add_eq_mul,show ShortDraftTrace.breveE (-freq*b)=-1 by rw [show -freq*b= 1/4 by grind, show ShortDraftTrace.breveE (1/4:ℂ)=-1 by
          change Complex.exp (2*Real.pi*Complex.I*(1/4 +starRingEnd ℂ (1/4)))=-1
          norm_num only [map_div₀,map_one,map_ofNat]
          convert Complex.exp_pi_mul_I using 1
          ring],neg_one_mul]
    simp_rw [hpoint,integral_neg] at heq
    grind

end

section

open CubicJacobiGlobal

section
variable (v : ℝ)

def primitiveRowIntegral (s freq) (c d)  :=
  ∫ z in periodDomain,primitiveTerm z v s c d*ShortDraftTrace.breveE (-freq*z)

section
variable (hv : 0 < v) (s freq : ℂ)
include hv

lemma hasSum_primitiveRowIntegrals (hs : 2 < s.re) :
    HasSum (fun p : Σ c : LevelLower,AdmissibleDenominator c.1 =>
      primitiveRowIntegral v s freq p.1.1 p.2.1)
      (∫ z in periodDomain,upperEisenstein z v hv s*ShortDraftTrace.breveE (-freq*z)) := by
  apply primitiveSigmaEquiv.hasSum_iff.mp
  apply primitiveRowEquiv.hasSum_iff.mp
  exact (show HasSum (fun x : CuspCosets => ∫ z in periodDomain, summand (upperSection z v hv) s x*ShortDraftTrace.breveE (-freq*z)) (∫ z in periodDomain,upperEisenstein z v hv s*ShortDraftTrace.breveE (-freq*z)) by
      let : Countable CuspCosets :=
        (rowCoordinates_injective.comp cosetRow_injective).countable
      let := periodDomain_finiteMeasure
      obtain ⟨M,hM,hMnonneg,hbound⟩ := show ∃ M : CuspCosets → ℝ, Summable M ∧ (∀ x,0 ≤ M x) ∧ ∀ z ∈ periodDomain, ∀ x, ‖summand (upperSection z v hv) s x‖ ≤ M x by
          obtain ⟨C,hC,hbound⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ z ∈ periodDomain, rowBound (upperSection z v hv) ≤ C by
              let R : ℝ := ∑ i : Fin 2, ‖periodBasis i‖
              obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) R).bddAbove_image
                (continuous_const.mul (continuous_const.add (continuous_inverse_upper_operator v hv).norm)).continuousOn
              refine ⟨max 1 C,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
              intro z hz
              apply (hC ?_).trans (le_max_right _ _)
              exact ⟨z,by simpa only [Metric.mem_closedBall,dist_zero_right] using norm_mem_periodDomain z hz,rfl⟩
          refine ⟨fun x => C^(2*s.re)*‖rowCoordinates (cosetRow x)‖^(-(2*s.re)), ((summable_integer_four_rpow (2*s.re) (by linarith)).comp_injective (rowCoordinates_injective.comp cosetRow_injective)).mul_left _,?_,?_⟩
          · intro x
            positivity
          · intro z hz x
            apply (norm_summand_bound (upperSection z v hv) s (by linarith) x).trans
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (rowBound_pos _).le (hbound z hz) (by linarith)) (by positivity)
      exact hasSum_integral_of_dominated_convergence
            («μ» := volume.restrict periodDomain)
            (fun x _ => M x)
            (fun x => ((show Continuous (fun z : ℂ => summand (upperSection z v hv) s x) by
                simp_rw [summand_upperSection]
                apply continuous_const.mul
                apply Continuous.cpow
                · apply Complex.continuous_ofReal.comp
                  apply continuous_const.div
                  · unfold heightDenominator
                    fun_prop
                  · intro z
                    exact (heightDenominator_pos z v hv _ (embeddedRow_ne_zero x)).ne'
                · exact continuous_const
                · intro z
                  apply Complex.ofReal_mem_slitPlane.mpr
                  exact div_pos hv (heightDenominator_pos z v hv _ (embeddedRow_ne_zero x))).mul (by
                change Continuous (fun z => Complex.exp (2*Real.pi*Complex.I*
                  (-freq*z +starRingEnd ℂ (-freq*z))))
                fun_prop)).aestronglyMeasurable.restrict)
            (fun x => (ae_restrict_mem periodDomain_measurable).mono fun z hz => by
              simpa only [Pi.mul_apply,norm_mul,breveE_norm,mul_one] using hbound z hz x)
            (Eventually.of_forall fun _ => hM)
            (integrable_const (∑' x,M x))
            (Eventually.of_forall fun z => (summable_summand (upperSection z v hv) s hs).hasSum.mul_right
              (ShortDraftTrace.breveE (-freq*z)))).congr_fun
    fun x => (show ∫ z in periodDomain,summand (upperSection z v hv) s x*ShortDraftTrace.breveE (-freq*z) = primitiveRowIntegral v s freq (cosetRow x 0) (cosetRow x 1) by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          dsimp only
          rw [summand_upperSection,inverse_cosetCharacter_eq_row_symbol]
          rfl).symm

lemma primitiveTerm_fourier_integral
    (c d) (hc : c ≠ 0) :
    ∫ z : ℂ,primitiveTerm z v s c d*ShortDraftTrace.breveE (-freq*z) =
      v ^(2-s)*sourceFourierKernel s (freq*v) *
        (‖eisEmbedding c‖^2:ℝ) ^(-s)*
        (eisEmbedding (symbol c d)*ShortDraftTrace.breveE (freq*eisEmbedding d/eisEmbedding c)) := by
  simp_rw [primitiveTerm_eq_shiftedHeightKernel _ v hv s c d hc,mul_assoc]
  rw [integral_const_mul,integral_const_mul,traceIntegral_shiftedHeightKernel v hv s _ freq]
  ring_nf

end

end

def arithmeticResidueSum (h c : O)  :=
  ∑' r : AdmissibleResidue c,eisEmbedding (symbol c (denominatorRep c r.1))*
    ShortDraftTrace.breveE (cuspFrequency h*eisEmbedding (denominatorRep c r.1)/eisEmbedding c)

end

section

open CubicJacobiGlobal

instance : DiscreteTopology periodLattice := by unfold periodLattice; infer_instance

instance : IsZLattice ℝ periodLattice := by unfold periodLattice; infer_instance

lemma summable_embedding_rpow (k : ℝ) (hk : k < -2) :
    Summable (fun n : O => ‖eisEmbedding n‖^k) := by
  apply ((periodEquiv.summable_iff.mpr (ZLattice.summable_norm_rpow periodLattice k (by rw [show Module.finrank ℤ periodLattice=2 by rw [ZLattice.rank ℝ periodLattice,Complex.finrank_real_complex]]; omega))).mul_left (((3:ℝ)^k)⁻¹)).congr
  intro n
  change ((3:ℝ)^k)⁻¹*‖(3:ℂ)*eisEmbedding n‖^k=‖eisEmbedding n‖^k
  rw [norm_mul,show ‖(3:ℂ)‖=3 by norm_num,
    Real.mul_rpow (by norm_num) (norm_nonneg _), ← mul_assoc,inv_mul_cancel₀ (Real.rpow_pos_of_pos (by norm_num) k).ne',one_mul]

lemma norm_row_symbol (c d) (hc : 3 ∣ c) (hd : denominatorCondition c d) :
    ‖eisEmbedding (symbol c d)‖=1 := by
  let r : PrimitiveRow := ⟨![c,d],hd.1,hc,hd.2⟩
  let x := primitiveRowEquiv.symm r
  rw [← show (cosetCharacter x)⁻¹=eisEmbedding (symbol c d) by
      rw [inverse_cosetCharacter_eq_row_symbol]
      rw [primitiveRowEquiv_symm_row r]
      rfl,norm_inv,norm_cosetCharacter,inv_one]

variable (s : ℂ)

section
variable (h : O) (c : LevelLower)

def arithmeticDirichletTerm  :=
  if c.1=0 then 0 else (‖eisEmbedding c.1‖^2:ℝ) ^(-s)*arithmeticResidueSum h c.1

lemma norm_arithmeticDirichletTerm_le :
    ‖arithmeticDirichletTerm s h c‖ ≤ 9*‖eisEmbedding c.1‖^(2-2*s.re) := by
  unfold arithmeticDirichletTerm
  split_ifs with hc
  · simp only [norm_zero]
    positivity
  · have hn := norm_pos_iff.mpr (eisEmbedding_ne_zero hc)
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (sq_pos_of_pos hn)]
    change (‖eisEmbedding c.1‖^2)^(-s.re)*‖arithmeticResidueSum h c.1‖ ≤ _
    calc
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (show ‖arithmeticResidueSum h c.1‖ ≤ 9*‖eisEmbedding c.1‖^2 by
            let : Finite (DenominatorResidue c.1) := finite_quotient_span (mul_ne_zero (by norm_num) hc)
            let : Fintype (DenominatorResidue c.1) := Fintype.ofFinite _
            let : Fintype (AdmissibleResidue c.1) := Fintype.ofFinite _
            rw [arithmeticResidueSum,tsum_fintype]
            calc
              _ ≤ _ :=
                norm_sum_le _ _
              _ = Fintype.card (AdmissibleResidue c.1) := by
                have hr (r : AdmissibleResidue c.1) :
                    ‖eisEmbedding (symbol c.1 (denominatorRep c.1 r.1))‖=1 :=
                  norm_row_symbol c.1 _ c.2 r.2
                simp only [norm_mul,hr,breveE_norm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
              _ ≤ Fintype.card (DenominatorResidue c.1) := by
                exact_mod_cast Fintype.card_subtype_le (fun r => denominatorCondition c.1 (denominatorRep c.1 r))
              _ = _ := show Fintype.card (DenominatorResidue c.1) =9*‖eisEmbedding c.1‖^2 by
                  have hh := eisEmbedding_norm_sq_eq_absNorm_span (3*c.1)
                  simp only [Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card] at hh
                  rw [← hh,map_mul,map_ofNat,norm_mul,mul_pow]
                  norm_num) (by positivity)
      _ = _ := by
        rw [← Real.rpow_natCast_mul hn.le 2 (-s.re), show 2-2*s.re=2+2* -s.re by ring,Real.rpow_add hn]
        norm_num only [Nat.cast_ofNat,Real.rpow_two]
        ring

end

theorem arithmeticDirichletTerm_summable_norm (hs : 2 < s.re) (h : O) :
    Summable (fun c => ‖arithmeticDirichletTerm s h c‖) := (((summable_embedding_rpow (2-2*s.re) (by linarith)).subtype
        (fun c => 3 ∣ c)).mul_left 9).of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_arithmeticDirichletTerm_le s h)

variable (h : O)

def arithmeticDirichletSeries  :=
  ∑' c : LevelLower,arithmeticDirichletTerm s h c

def scatteringCoefficient  :=
  arithmeticDirichletSeries s h/ (9*Real.sqrt 3/2:ℝ)

end

open CubicJacobiGlobal

variable (v : ℝ) (hv : 0 < v) (s : ℂ)

def eisensteinFourierCoefficient (h : O)  :=
  (∫ z in periodDomain,upperEisenstein z v hv s*ShortDraftTrace.breveE (-cuspFrequency h*z))/
    (9*Real.sqrt 3/2:ℝ)

variable (hs : 2 < s.re)
include hs

theorem eisensteinFourierCoefficient_formula (h : O) :
    eisensteinFourierCoefficient v hv s h=(if h=0 then (v:ℂ)^s else 0)+
      v ^(2-s)*sourceFourierKernel s (cuspFrequency h*v)*scatteringCoefficient s h := by
  rw [eisensteinFourierCoefficient, show ∫ z in periodDomain,upperEisenstein z v hv s*ShortDraftTrace.breveE (-cuspFrequency h*z) = (v:ℂ)^s*(if h=0 then ((9*Real.sqrt 3/2:ℝ):ℂ) else 0)+ (v:ℂ)^(2-s)*sourceFourierKernel s (cuspFrequency h*v) *arithmeticDirichletSeries s h by
      let c0 : LevelLower := ⟨0,dvd_zero _⟩
      let F (c : LevelLower) := ∑' d : AdmissibleDenominator c.1,
        primitiveRowIntegral v s (cuspFrequency h) c.1 d.1
      have hsum := hasSum_primitiveRowIntegrals v hv s (cuspFrequency h) hs
      have hF : Summable F := hsum.summable.sigma
      calc
        _ = _ := hsum.tsum_eq.symm.trans hsum.summable.tsum_sigma
        _ = _ := hF.tsum_eq_add_tsum_ite c0
        _ = _ := by
          rw [show F c0=v^s* if h=0 then ((9*Real.sqrt 3/2:ℝ):ℂ) else 0 from (show ∑' d : AdmissibleDenominator 0,primitiveRowIntegral v s (cuspFrequency h) 0 d.1 = (v:ℂ)^s* if h=0 then ((9*Real.sqrt 3/2:ℝ):ℂ) else 0 by
              let d0 : AdmissibleDenominator 0 := ⟨1,isCoprime_one_right,by simp⟩
              rw [tsum_eq_single d0]
              · simp only [d0,primitiveRowIntegral,primitiveTerm,map_zero,map_one,zero_mul,zero_add,
                  norm_one,norm_zero,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,
                  div_one,symbol_one,map_one]
                rw [integral_const_mul,integral_cusp_character,one_mul]
              · intro d hd
                exact False.elim (hd (Subtype.ext (by
                    apply A3_primary_unit_eq_one _ _ (lambda_sq_dvd_three.trans d.2.2)
                    simpa only [isCoprime_zero_left] using d.2.1))))]
          congr 1
          rw [arithmeticDirichletSeries,← tsum_mul_left]
          apply tsum_congr
          intro c
          by_cases hc : c.1=0
          · simp only [show c=c0 from Subtype.ext hc,ite_true,arithmeticDirichletTerm,c0,mul_zero]
          · rw [ite_eq_right (by grind)]
            change ∑' d : AdmissibleDenominator c.1,
              primitiveRowIntegral v s (cuspFrequency h) c.1 d.1 =_
            rw [show ∑' d : AdmissibleDenominator c.1,primitiveRowIntegral v s (cuspFrequency h) c.1 d.1 = (v:ℂ)^(2-s)*sourceFourierKernel s (cuspFrequency h*v) * ((‖eisEmbedding c.1‖^2:ℝ):ℂ)^(-s)*arithmeticResidueSum h c.1 by
                rw [((residueDenominatorEquiv c.1 hc).tsum_eq
                    (fun d => (primitiveRowIntegral v s (cuspFrequency h) c.1) d.1)).symm.trans ((residueDenominatorEquiv c.1 hc).summable_iff.mpr ((hasSum_primitiveRowIntegrals v hv s _ hs).summable.sigma_factor c)).tsum_prod]
                calc
                  _ = _ := by
                    apply tsum_congr
                    intro r
                    exact show ∑' n : O,primitiveRowIntegral v s (cuspFrequency h) c.1 (OAI.CubicEisenstein.denominatorRep ↑c ↑r +3*c.1*n) = ∫ z : ℂ,primitiveTerm z v s c.1 (OAI.CubicEisenstein.denominatorRep ↑c ↑r)*ShortDraftTrace.breveE (-cuspFrequency h*z) by
                        have hint := trace_mul_integrable (fun z => primitiveTerm z v s c.1 (OAI.CubicEisenstein.denominatorRep ↑c ↑r))
                          (by
                              simp_rw [primitiveTerm_eq_shiftedHeightKernel _ v hv s c.1 (OAI.CubicEisenstein.denominatorRep ↑c ↑r) hc]
                              exact (shiftedHeightKernel_integrable v hv s _ (by linarith)).const_mul _) (cuspFrequency h)
                        rw [integral_eq_period_integrals _ hint]
                        apply tsum_congr
                        intro n
                        apply integral_congr_ae
                        exact Eventually.of_forall fun z => by
                          dsimp only
                          rw [show primitiveTerm z v s c.1 (OAI.CubicEisenstein.denominatorRep ↑c ↑r +3*c.1*n)= primitiveTerm (z+3*eisEmbedding n) v s c.1 (OAI.CubicEisenstein.denominatorRep ↑c ↑r) by
                              unfold primitiveTerm
                              rw [row_symbol_shift c.1 (OAI.CubicEisenstein.denominatorRep ↑c ↑r) n c.2 r.2.2]
                              have harg : eisEmbedding c.1*z+eisEmbedding (OAI.CubicEisenstein.denominatorRep ↑c ↑r +3*c.1*n)=
                                  eisEmbedding c.1*(z+3*eisEmbedding n)+eisEmbedding (OAI.CubicEisenstein.denominatorRep ↑c ↑r) := by
                                simp only [map_add,map_mul,map_ofNat]
                                ring
                              grind,cuspFrequency_negative_period]
                  _ = _ := by
                    simp_rw [primitiveTerm_fourier_integral v hv s _ c.1 _ hc]
                    exact tsum_mul_left]
            simp only [arithmeticDirichletTerm,ite_eq_right hc]
            ring,scatteringCoefficient]
  have hvol : ((9*Real.sqrt 3/2:ℝ):ℂ) ≠ 0 := by simp
  grind

theorem eisensteinConstantCoefficient_formula :
    eisensteinFourierCoefficient v hv s 0= v ^s+
      v ^(2-s)*(Real.pi /(s-1))*scatteringCoefficient s 0 := by
  rw [eisensteinFourierCoefficient_formula v hv s hs 0]
  simp only [ite_true,cuspFrequency,map_zero,zero_div,zero_mul]
  rw [sourceFourierKernel_zero s (by linarith)]
