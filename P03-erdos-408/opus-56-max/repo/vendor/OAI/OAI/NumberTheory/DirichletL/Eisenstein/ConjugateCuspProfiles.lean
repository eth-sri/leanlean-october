module

public import OAI.NumberTheory.DirichletL.Eisenstein.ArbitraryCuspPullback
public import OAI.NumberTheory.DirichletL.Reciprocity.CubeCorrespondence

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter MeasureTheory Finset Complex ActualEisensteinCubic ShortDraftLatticeCount ConcreteTraceCRT Ideal RingOfIntegers Set

open scoped Classical

section
variable (x : ℝ) (hx : 0<x)
include hx

lemma cubicBesselIntegralDeriv_continuousAt :
    ContinuousAt (fun y =>∫t in Set.Ioi 0,cubicBesselDensityDeriv y t) x := by
  let delta := x/2
  have hdelta : 0<delta := half_pos hx
  apply continuousAt_of_dominated («μ» := volume.restrict (Set.Ioi (0:ℝ)))
    (bound:=fun t : ℝ=> 4/delta *(t^(-(2:ℝ)/3)*Real.exp (-t/2)))
  · exact Eventually.of_forall (fun y=>by unfold cubicBesselDensityDeriv cubicBesselDensity;fun_prop)
  · filter_upwards [Ioi_mem_nhds (show delta<x by grind)] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hyp : 0<y := hdelta.trans hy
    have htp : 0<t := ht
    calc
      _ ≤ 4/delta *Real.exp (-y/2)*(t^(-(2:ℝ)/3)*Real.exp (-t/2)) :=
        cubicBesselDensityDeriv_bound delta y t hdelta hy.le ht
      _ ≤ _ := by
        have he : Real.exp (-y/2)≤1 := Real.exp_le_one_iff.mpr (by linarith)
        calc
          _ ≤ 4/delta *1*(t^(-(2:ℝ)/3)*Real.exp (-t/2)) := by gcongr
          _ = _ := by ring
  · exact cubicBesselDerivativeMajorant_integrable.const_mul (4/delta)
  · exact Eventually.of_forall (fun t=>by unfold cubicBesselDensityDeriv cubicBesselDensity;fun_prop)

lemma schlafliBesselK_cubic_derivative_continuousAt :
    ContinuousAt schlafliBesselK_cubic_derivative x := by
  apply Complex.continuous_ofReal.continuousAt.comp
  exact ((continuousAt_const.mul ((continuousAt_id.div_const 2).rpow_const (Or.inl (div_ne_zero hx.ne' two_ne_zero)))).mul ((cubicBesselIntegral_hasDerivAt x hx).continuousAt)).add ((continuousAt_const.mul ((continuousAt_id.div_const 2).rpow_const (Or.inl (div_ne_zero hx.ne' two_ne_zero)))).mul (cubicBesselIntegralDeriv_continuousAt x hx))

end

namespace SubexponentialBesselCoefficients

variable (coeff : SubexponentialBesselCoefficients)

lemma amplitudeDeriv_continuousAt (v) (hv : 0<v) (h : ActualEisensteinCubic.O) :
    ContinuousAt (fun y =>coeff.amplitudeDeriv y h) v := by
  by_cases hh : h=0
  · simpa only [amplitudeDeriv,ite_eq_left hh] using continuousAt_const (y:=0) (x:=v)
  have hr : 0<‖cuspFrequency h‖ := norm_pos_iff.mpr (cuspFrequency_ne_zero h hh)
  have hK : ContinuousAt (fun y=>schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*y)) v :=
    (schlafliBesselK_cubic_hasDerivAt _ (by positivity)).continuousAt.comp (by fun_prop)
  have hD : ContinuousAt (fun y=>schlafliBesselK_cubic_derivative (4*Real.pi*‖cuspFrequency h‖*y)) v :=
    (schlafliBesselK_cubic_derivative_continuousAt _ (by positivity)).comp (by fun_prop)
  simp only [amplitudeDeriv,ite_eq_right hh]
  fun_prop

lemma termFDeriv_continuousAt (h : ActualEisensteinCubic.O) (p) (hp : 0<p.1) :
    ContinuousAt (coeff.termFDeriv h) p := by
  by_cases hh : h=0
  · rw [show coeff.termFDeriv h=fun _=>0 by
        funext q
        simp only [termFDeriv,ite_eq_left hh]]
    exact continuousAt_const
  rw [show coeff.termFDeriv h= fun q=> (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (coeff.amplitudeDeriv q.1 h*ShortDraftTrace.breveE (cuspFrequency h*q.2))+ coeff.term h q • (horizontalPhaseCLM (cuspFrequency h)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ) by
      funext q
      simp only [termFDeriv,ite_eq_right hh]]
  exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℂ) ℂ
        (ContinuousLinearMap.fst ℝ ℝ ℂ)).continuous.continuousAt.comp (((coeff.amplitudeDeriv_continuousAt p.1 hp h).comp continuousAt_fst).mul (by
            change ContinuousAt (fun q=>Complex.exp (2*Real.pi*Complex.I*
              (cuspFrequency h*q.2 +starRingEnd ℂ (cuspFrequency h*q.2)))) p
            fun_prop))).add (((coeff.term_continuousOn h).continuousAt
        ((isOpen_lt continuous_const continuous_fst).mem_nhds hp)).smul (continuousAt_const
        (y:=(horizontalPhaseCLM (cuspFrequency h)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))))

lemma seriesFDeriv_continuousOn_slab (a b) (ha : 0<a) (hab : a≤b) :
    ContinuousOn (fun p =>∑'h : ActualEisensteinCubic.O,coeff.termFDeriv h p)
      {p : ℝ × ℂ|p.1∈Set.Icc a b} := by
  obtain ⟨C,hC,hbound⟩ := coeff.termFDeriv_slab_bound a b ha hab
  apply continuousOn_tsum (u:=fun h=>C*((1+‖cuspFrequency h‖)*Real.exp (-(Real.pi*a)*‖cuspFrequency h‖)))
  · intro h p hp
    exact (coeff.termFDeriv_continuousAt h p (ha.trans_le hp.1)).continuousWithinAt
  · exact (summable_one_add_norm_exp_neg_cuspFrequency (Real.pi*a) (mul_pos Real.pi_pos ha)).mul_left C
  · exact hbound

lemma series_contDiffAt_one (p) (hp : 0<p.1) : ContDiffAt ℝ 1 coeff.series p := by
  apply contDiffAt_one_iff.mpr
  refine ⟨fun q=>∑'h : ActualEisensteinCubic.O,coeff.termFDeriv h q,
    {q : ℝ × ℂ|q.1∈Set.Icc (p.1/2) (2*p.1)}, continuousAt_fst.tendsto.eventually (Icc_mem_nhds (by linarith) (by linarith)), coeff.seriesFDeriv_continuousOn_slab _ _ (by linarith) (by linarith),?_⟩
  · intro q hq
    exact coeff.series_hasFDerivAt q (by grind)

end SubexponentialBesselCoefficients

section

open scoped MatrixGroups

def cuspSpatialInput (q : ℝ × ℂ) : SpatialCoordinates := ![q.2.re,q.2.im,q.1]

def cuspSpatialOutput (p)  := (p 2,spatialHorizontal p)

lemma cuspSpatialInput_contDiff : ContDiff ℝ 1 cuspSpatialInput := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact Complex.imCLM.contDiff.comp contDiff_snd
  · change ContDiff ℝ 1 (fun q : ℝ × ℂ=>q.1)
    fun_prop

lemma cuspSpatialOutput_contDiff : ContDiff ℝ 1 cuspSpatialOutput :=
  (contDiff_apply ℝ ℝ 2).prodMk (spatialHorizontal_contDiff.of_le (by simp))

lemma cuspSpatialAction_lift (g) (q) (hq : 0<q.1) :
    cuspCoordinateLift (cuspSpatialOutput (mobiusSpatial g (cuspSpatialInput q)))=
      g•cuspCoordinateLift q := by
  have he := mobiusSpatial_coordinates_global g (cuspCoordinateLift q)
  rw [show hyperbolicSpatialCoordinates (cuspCoordinateLift q)=cuspSpatialInput q by
      rw [show q=(q.1,q.2) from rfl,cuspCoordinateLift_positive q.1 q.2 hq]
      simp only [hyperbolicSpatialCoordinates,hyperbolicHorizontal_upperPoint,hyperbolicHeight_upperPoint,cuspSpatialInput]] at he
  rw [cuspSpatialOutput,cuspCoordinateLift_positive _ _ (mobiusSpatial_positive g _ hq)]
  refine Eq.trans ?_ (hyperbolicSpatialCoordinates_reconstruct (g•cuspCoordinateLift q))
  apply upperPoint_congr
  · rw [he]
    rfl
  · rw [he]

namespace SubexponentialBesselCoefficients

variable (coeff : SubexponentialBesselCoefficients)

variable (constant : ℂ)

lemma fullFunction_cusp_contDiffAt_one (p) (hp : 0<p.1) :
    ContDiffAt ℝ 1 (fun q =>coeff.fullFunction constant (cuspCoordinateLift q)) p := by
  have hcast := Complex.ofRealCLM.contDiff.contDiffAt.comp p (show ContDiffAt ℝ 1 (fun q=>q.1^(2/3:ℝ)) p from contDiff_fst.contDiffAt.rpow_const_of_ne hp.ne')
  apply ((contDiffAt_const.mul (by
          apply hcast.congr_of_eventuallyEq
          filter_upwards [continuousAt_fst.tendsto.eventually (Ioi_mem_nhds hp)] with q hq
          have he := Complex.ofReal_cpow (le_of_lt hq) (2/3)
          norm_num only [Complex.ofReal_div,Complex.ofReal_ofNat] at he
          exact he.symm)).add (coeff.series_contDiffAt_one p hp)).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.tendsto.eventually (Ioi_mem_nhds hp)] with q hq
  exact coeff.fullFunction_cusp_eq constant q hq

variable (g : SL(2,ℂ))

lemma fullFunction_translate_cusp_contDiffAt_one
    (p) (hp : 0<p.1) :
    ContDiffAt ℝ 1 (fun q =>coeff.fullFunction constant (g•cuspCoordinateLift q)) p := by
  apply ((coeff.fullFunction_cusp_contDiffAt_one constant _ (mobiusSpatial_positive g _ hp)).comp p (cuspSpatialOutput_contDiff.contDiffAt.comp p (((mobiusSpatial_contDiffAt g (cuspSpatialInput p) hp).of_le (by simp)).comp p
                cuspSpatialInput_contDiff.contDiffAt))).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.tendsto.eventually (Ioi_mem_nhds hp)] with q hq
  exact congrArg (coeff.fullFunction constant) (cuspSpatialAction_lift g q hq).symm

lemma fullFunction_translate_split_contDiffAt_one
    (p : ℂ × ℝ) (hp : 0<p.2) :
    ContDiffAt ℝ 1 (fun q : ℂ × ℝ=>coeff.fullFunction constant (g•cuspCoordinateLift (q.2,q.1))) p := by
  exact (coeff.fullFunction_translate_cusp_contDiffAt_one constant g (p.2,p.1) hp).comp p (show ContDiffAt ℝ 1 (fun q=>(q.2,q.1)) p by fun_prop)

end SubexponentialBesselCoefficients

section
variable (g : SL(2,ℂ)) (p : ℂ × ℝ) (hp : 0<p.2)
include hp

lemma cubicSourceResidualFunction_translate_split_contDiffAt_one :
    ContDiffAt ℝ 1 (fun q =>cubicSourceResidualFunction (g•cuspCoordinateLift (q.2,q.1))) p := by
  rw [cubicSourceResidualFunction_eq_bessel]
  exact sourceBesselCoefficients.fullFunction_translate_split_contDiffAt_one _ g p hp

lemma cubicSourceConjugateFunction_translate_split_contDiffAt_one :
    ContDiffAt ℝ 1 (fun q =>cubicSourceConjugateFunction (g•cuspCoordinateLift (q.2,q.1))) p := Complex.conjCLE.contDiff.contDiffAt.comp p
    (cubicSourceResidualFunction_translate_split_contDiffAt_one g p hp)

end

lemma cuspZProfile_continuousOn_of_contDiff (f)
    (hreg : ∀p : ℂ × ℝ,0<p.2 → ContDiffAt ℝ 1
      (fun q : ℂ × ℝ=>f (cuspCoordinateLift (q.2,q.1))) p) (z) :
    ContinuousOn (cuspZProfile f z) (Set.Ioi 0) := by
  let F : ℂ × ℝ→ℂ := fun q=>f (cuspCoordinateLift (q.2,q.1))
  intro v hv
  have hd : ContinuousAt (fderiv ℝ F) (z,v) :=
    (hreg (z,v) hv).continuousAt_fderiv (by norm_num)
  have hc : ContinuousAt (fun y=>(z,y)) v := continuousAt_const.prodMk continuousAt_id
  have h1 := (hd.comp hc).clm_apply (continuousAt_const (y:=(1,0)))
  have hI := (hd.comp hc).clm_apply (continuousAt_const (y:=(Complex.I,0)))
  apply ContinuousAt.continuousWithinAt
  apply (show ContinuousAt (fun y=> 1/2 * ((fderiv ℝ F (z,y)) (1,0)-Complex.I*(fderiv ℝ F (z,y)) (Complex.I,0))) v by fun_prop).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hv] with y hy
  exact horizontalWirtingerZ_eq_fderiv F (fderiv ℝ F (z,y)) z y
    ((hreg (z,y) hy).differentiableAt (by norm_num)).hasFDerivAt

lemma cuspZProfile_conjugate_translate_continuousOn (H : SL(2,ℂ)) (z) :
    ContinuousOn (cuspZProfile (fun w=>cubicSourceConjugateFunction (H•w)) z) (Set.Ioi 0) :=
  cuspZProfile_continuousOn_of_contDiff _
    (cubicSourceConjugateFunction_translate_split_contDiffAt_one H) z

end

section

open CubicRamified

lemma ninth_trace_character_period (c x : Eis) :
    ShortDraftTrace.breveE (eisEmbedding c/(9*eisLam) *(9*eisEmbedding x))=1 := by
  rw [show eisEmbedding c/(9*eisLam) *(9*eisEmbedding x)=eisEmbedding (c*x)/eisLam by grind,breveE_embedding_div_traceLambda]

section
variable (v : ℝ) (hv : 0<v) (x : Eis) (z : ℂ)

lemma ramifiedSource_scaled_periodic10 :
    ramifiedSourceFunction omega (upperPoint (3*(z+3*eisEmbedding x)) v hv)=
      ramifiedSourceFunction omega (upperPoint (3*z) v hv) := by
  have he : 3*(z+3*eisEmbedding x)=3*z+3*eisEmbedding (3*x) := by
    rw [map_mul,map_ofNat]
    ring
  rw [he,ramifiedSourceFunction_upper_shift10,show eisEmbedding (3*x)=3*eisEmbedding x by grind]
  have hp : ShortDraftTrace.breveE (ramifiedShift10*(3*(3*eisEmbedding x)))=1 := by
    simpa only [ramifiedShift10,show 3*(3*eisEmbedding x)=9*eisEmbedding x by ring] using
      ninth_trace_character_period _ x
  grind

lemma ramifiedSource_scaled_periodic19 :
    ramifiedSourceFunction (omega^2) (upperPoint (3*(z+3*eisEmbedding x)) v hv)=
      ramifiedSourceFunction (omega^2) (upperPoint (3*z) v hv) := by
  have he : 3*(z+3*eisEmbedding x)=3*z+3*eisEmbedding (3*x) := by
    rw [map_mul,map_ofNat]
    ring
  rw [he,ramifiedSourceFunction_upper_shift19,show eisEmbedding (3*x)=3*eisEmbedding x by grind]
  have hp : ShortDraftTrace.breveE (ramifiedShift19*(3*(3*eisEmbedding x)))=1 := by
    simpa only [ramifiedShift19,show 3*(3*eisEmbedding x)=9*eisEmbedding x by ring] using
      ninth_trace_character_period _ x
  grind

end

lemma periodic_integral_zero_of_eigen_translation (f : ℂ→ℂ)
    (hf : ∀x:Eis,∀z,f (z+3*eisEmbedding x)=f z) (b c)
    (hc : c≠1) (he : ∀z,f (b+z)=c*f z) :
    ∫z in periodDomain,f z =0 := by
  have hi := period_integral_translation f hf b
  simp_rw [he] at hi
  rw [integral_const_mul] at hi
  grind

variable (v : ℝ) (hv : 0<v)

theorem ramifiedSource_zero_mode10 :
    ∫z in periodDomain,ramifiedSourceFunction omega (upperPoint (3*z) v hv) =0 := by
  apply periodic_integral_zero_of_eigen_translation _
    (ramifiedSource_scaled_periodic10 v hv) 1 _
  · exact fun h => omega_primitive.ne_one (by decide) (eisEmbedding_injective (by simpa using h))
  · intro z
    rw [show 3*(1+z)=3*z+3*eisEmbedding (ActualEisensteinCoordinates.eval 1 0) by
        norm_num [ActualEisensteinCoordinates.eval]
        ring,ramifiedSourceFunction_upper_shift10,ramifiedShift10_period]
    norm_num [cubicExp]

theorem ramifiedSource_zero_mode19 :
    ∫z in periodDomain,ramifiedSourceFunction (omega^2) (upperPoint (3*z) v hv) =0 := by
  apply periodic_integral_zero_of_eigen_translation _
    (ramifiedSource_scaled_periodic19 v hv) 1 (eisEmbedding (omega^2))
  · intro h
    have he : omega^2=(1:Eis) := eisEmbedding_injective (by simpa using h)
    have hpoly := ramified_omega_relation
    grind
  · intro z
    have he : 3*(1+z)=3*z+3*eisEmbedding (ActualEisensteinCoordinates.eval 1 0) := by
      norm_num [ActualEisensteinCoordinates.eval]
      ring
    rw [he,ramifiedSourceFunction_upper_shift19,ramifiedShift19_period]
    norm_num [cubicExp]

end

open CubicJacobiGlobal

abbrev UnitLowerData := Σa:PrimaryLower,{d:PrimaryLower//IsCoprime a.val d.val}

section
variable (u : Eisˣ)

def unitLowerToPrimitive (p : UnitLowerData) : PrimitiveRow := by
  refine ⟨![(u:Eis)*(p.1.val-p.2.val.val),p.2.val.val],?_,?_,p.2.val.2⟩
  · change IsCoprime ((u:Eis)*(p.1.val-p.2.val.val)) p.2.val.val
    apply (isCoprime_mul_unit_left_left u.isUnit _ _).mpr
    apply IsCoprime.symm
    apply (isCoprime_right_congr_of_dvd p.2.val.val (p.1.val-p.2.val.val) p.1.val
      ⟨-1,by ring⟩).mpr
    exact p.2.2.symm
  · have hd : (3:Eis)∣p.1.val-p.2.val.val := by
      simpa only [sub_sub_sub_cancel_right] using dvd_sub p.1.2 p.2.val.2
    exact hd.mul_left (u:Eis)

lemma unitLowerToPrimitive_bijective :
    Function.Bijective (unitLowerToPrimitive u) := by
  constructor
  · rintro ⟨a,d,hd⟩ ⟨b,e,he⟩ h
    have hrow := congrArg Subtype.val h
    have hde : d=e := Subtype.ext (congrFun hrow 1)
    subst e
    have hab : a=b := by
      apply Subtype.ext
      have hh := congrFun hrow 0
      change u*(a.val-d.val)=u*(b.val-d.val) at hh
      linear_combination u.isUnit.mul_left_cancel hh
    subst b
    rfl
  · intro r
    let d : PrimaryLower := ⟨r.val 1,r.2.2.2⟩
    let a : PrimaryLower := ⟨↑u⁻¹ *r.val 0+r.val 1,by
      have hh := dvd_add (r.2.2.1.mul_left (↑u⁻¹)) r.2.2.2
      grind⟩
    refine ⟨⟨a,d,by
        apply IsCoprime.symm
        apply (isCoprime_right_congr_of_dvd d.val a.val (↑u⁻¹ *r.val 0)
          ⟨1,by ring⟩).mpr
        exact (isCoprime_mul_unit_left_right u⁻¹.isUnit _ _).mpr r.2.1.symm⟩,Subtype.ext ?_⟩
    funext i
    fin_cases i
    · change u*(↑u⁻¹ *r.val 0+r.val 1-r.val 1)=r.val 0
      simp
    · rfl

def unitLowerEquiv  :=
  Equiv.ofBijective _ (unitLowerToPrimitive_bijective u)

end

lemma rowOperator_lowerCusp (t) (v) :
    rowOperator (integralComplexMatrix (lowerCuspMatrix t)) v=
      ![v 0+eisEmbedding t*v 1,v 1] := by
  rw [rowOperator_apply]
  funext i
  simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two,integralComplexMatrix_apply]
  fin_cases i <;>
    simp [lowerCuspMatrix,mul_comm]

variable (u : Eisˣ)

lemma unitLower_row_phase (p) :
    (cosetCharacter (primitiveRowEquiv.symm (unitLowerEquiv u p)))⁻¹=
      eisEmbedding (symbol u p.2.val.val)*
        eisEmbedding (symbol p.2.val.val p.1.val) := by
  rw [inverse_cosetCharacter_eq_row_symbol,primitiveRowEquiv_symm_row]
  change eisEmbedding (symbol (u*(p.1.val-p.2.val.val)) p.2.val.val)=_
  rw [show symbol (u*(p.1.val-p.2.val.val)) p.2.val.val= symbol (u*p.1.val) p.2.val.val by exact symbol_congr ⟨-u,by ring⟩,symbol_mul_numerator _ _ _ (primaryLower_primary p.2.val),
    symbol_reciprocity p.1.val p.2.val.val (primaryLower_ne_zero p.1)
      (primaryLower_ne_zero p.2.val) (primaryLower_primary p.1)
        (primaryLower_primary p.2.val),map_mul]

variable (z : ℂ) (v : ℝ)

def unitLowerTerm (s : ℂ) (a d : Eis)  :=
  eisEmbedding (symbol u d)*eisEmbedding (symbol d a) *
    (v/(‖eisEmbedding (u *a)*z+eisEmbedding d‖^2+
      ‖eisEmbedding (u *a)‖^2*v^2):ℝ) ^s

lemma unitLower_summand (hv : 0<v)
    (s) (p) :
    summand (integralComplexMatrix (lowerCuspMatrix u)*upperSection z v hv) s
      (primitiveRowEquiv.symm (unitLowerEquiv u p))=
      unitLowerTerm u z v s p.1.val p.2.val.val := by
  let r : Fin 2→ℂ := ![eisEmbedding (u*p.1.val),eisEmbedding p.2.val.val]
  rw [summand,←rowOperator_mul,show rowOperator (integralComplexMatrix (lowerCuspMatrix (u:Eis))) (embeddedRow (primitiveRowEquiv.symm (unitLowerEquiv u p)))=r by
      rw [embeddedRow, primitiveRowEquiv_symm_row, rowOperator_lowerCusp]
      funext i
      fin_cases i <;>
        simp [unitLowerEquiv, Equiv.ofBijective_apply, unitLowerToPrimitive, r, map_mul, map_sub, mul_sub],rowEnergy_upperSection,unitLower_row_phase]
  change _= eisEmbedding (symbol u p.2.val.val)*eisEmbedding (symbol p.2.val.val p.1.val) *
    (v/heightDenominator z v r:ℝ)^s
  rw [show (v/heightDenominator z v r:ℝ)= ((heightDenominator z v r/v:ℝ):ℂ) ⁻¹ by simp,Complex.inv_cpow_ofReal_nonneg (div_nonneg (heightDenominator_pos z v hv r (by
          intro hh
          exact eisEmbedding_ne_zero (primaryLower_ne_zero p.2.val) (congrFun hh 1))).le hv.le),Complex.cpow_neg]
