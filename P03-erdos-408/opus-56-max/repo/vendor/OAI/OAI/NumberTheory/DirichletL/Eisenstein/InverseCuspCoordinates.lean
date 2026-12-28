module

public import OAI.NumberTheory.DirichletL.Eisenstein.BesselDerivatives

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter Asymptotics MeasureTheory Finset Complex ShortDraftLatticeCount Ideal Set

open scoped Topology Classical

section

open scoped MatrixGroups

section
variable (c d : ℂ) (v : ℝ)

section
variable (z : ℂ)

def inverseCuspCoordinates  :=
  (-d/c-star z/(c^2* (v^2+‖z‖^2:ℝ)),v/(‖c‖^2*(v^2+‖z‖^2)))

lemma inverseCuspCoordinates_height_pos
    (hc : c≠0) (hv : 0<v) : 0<(inverseCuspCoordinates c d v z).2 := by
  dsimp [inverseCuspCoordinates]
  positivity

end

lemma inverseCuspCoordinates_line (direction) (t : ℝ) :
    inverseCuspCoordinates c d v ((t:ℂ)*direction)=inverseCuspPath c d v direction t := by
  simp only [inverseCuspCoordinates,inverseCuspPath,star_mul,Complex.star_def,
    Complex.conj_ofReal,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]

end

theorem inverse_cusp_action (g : SL(2,ℂ)) (hc : g 1 0≠0)
    (v) (hv : 0<v) (z) :
    g⁻¹ • upperPoint (z+g 0 0/g 1 0) v hv =
      upperPoint (inverseCuspCoordinates (g 1 0) (g 1 1) v z).1
        (inverseCuspCoordinates (g 1 0) (g 1 1) v z).2
        (inverseCuspCoordinates_height_pos _ _ _ _ hc hv) := by
  have hdet : g 0 0*g 1 1-g 0 1*g 1 0=1 := by
    simpa only [Matrix.det_fin_two] using g.property
  have h10 : (g⁻¹) 1 0= -g 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  have h11 : (g⁻¹) 1 1=g 0 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  have hl : -g 1 0 *(z+g 0 0/g 1 0)+g 0 0= -(g 1 0*z) := by
    field_simp
    ; ring
  have hden : ‖-(g 1 0*z)‖^2+‖-g 1 0‖^2*v^2=
      ‖g 1 0‖^2*(v^2+‖z‖^2) := by rw [norm_neg,norm_neg,norm_mul,mul_pow];ring
  have hT : v^2+‖z‖^2≠0 := by positivity
  have hTc : ((v^2+‖z‖^2:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr hT
  have hcc : star (g 1 0)≠0 := star_ne_zero.mpr hc
  rw [mobius_upperPoint]
  apply upperPoint_congr
  · rw [show (g⁻¹) 0 0=g 1 1 by simp [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two],show (g⁻¹) 0 1= -g 0 1 by simp [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two],h10,h11,hl,show g 1 1*(z+g 0 0/g 1 0)+ -g 0 1 =g 1 1*z+1/g 1 0 by
      field_simp
      linear_combination hdet,hden]
    dsimp [inverseCuspCoordinates]
    rw [Complex.ofReal_mul,show (‖g 1 0‖^2:ℝ)=g 1 0*star (g 1 0) by simpa [Complex.normSq_eq_norm_sq,Complex.star_def] using (Complex.mul_conj (g 1 0)).symm]
    simp only [Complex.star_def,map_neg,map_mul]
    simp only [Complex.star_def] at hcc
    field_simp [hc,hcc,hTc]
    rw [Complex.ofReal_add,Complex.ofReal_pow,show (‖z‖^2:ℝ)=z*star z by simpa [Complex.normSq_eq_norm_sq,Complex.star_def] using (Complex.mul_conj z).symm]
    simp only [Complex.star_def,]
    ; ring
  · rw [h10,h11,hl,hden]
    rfl

end

section
variable (A : (ℂ×ℝ)→L[ℝ]ℂ)

lemma real_linear_horizontal_decompose (z) :
    A (z,0)= z.re *A (1,0)+ z.im *A (Complex.I,0) := by
  rw [show ((z,0):ℂ×ℝ)=z.re • (1,0)+z.im • (Complex.I,0) by simp,map_add,map_smul,map_smul]
  simp

lemma real_linear_wirtinger_swap (k) :
    1/2 *(A (k,0)+Complex.I*A (-Complex.I*k,0))=
      k*(1/2 *(A (1,0)-Complex.I*A (Complex.I,0))) := by
  rw [real_linear_horizontal_decompose A k,real_linear_horizontal_decompose A (-Complex.I*k)]
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,zero_mul,neg_mul,one_mul,
    zero_add,zero_sub,Complex.ofReal_neg]
  conv_rhs => lhs; rw [←k.re_add_im]
  ring_nf
  simp only [Complex.I_sq]
  ring

end

theorem inverse_cusp_wirtingerBar (c d) (v) (hc : c≠0) (hv : 0<v)
    (F : ℂ×ℝ→ℂ) (A : ℂ×ℝ →L[ℝ]ℂ)
    (hF : HasFDerivAt F A (-d/c,1/(‖c‖^2*v))) :
    horizontalWirtingerBar (fun z=>F (inverseCuspCoordinates c d v z)) 0=
      -1/(c^2* v ^2) *(1/2 *(A (1,0)-Complex.I*A (Complex.I,0))) := by
  rw [horizontalWirtingerBar]
  simp only [zero_add]
  rw [show (fun t : ℝ=>F _)= fun t=>F (inverseCuspPath c d v 1 t) by
      funext t
      rw [←inverseCuspCoordinates_line]
      simp,show (fun t : ℝ=>F (inverseCuspCoordinates c d v (t*Complex.I)))= fun t : ℝ=>F (inverseCuspPath c d v Complex.I t) by
      funext t
      rw [inverseCuspCoordinates_line],(inverseCuspPath_comp_hasDerivAt c d v 1 hc hv F A hF).deriv,(inverseCuspPath_comp_hasDerivAt c d v Complex.I hc hv F A hF).deriv]
  simp only [star_one,Complex.star_def,Complex.conj_I,neg_neg]
  convert real_linear_wirtinger_swap A _ using 1 ;
    ring

def horizontalWirtingerZ (f : ℂ→ℂ) (z)  :=
  1/2 *(deriv (fun t : ℝ=>f (z+ t)) 0-
    Complex.I*deriv (fun t : ℝ=>f (z+ t *Complex.I)) 0)

lemma horizontalWirtingerZ_eq_fderiv (F : ℂ×ℝ→ℂ) (A : ℂ×ℝ →L[ℝ]ℂ)
    (z) (v) (hF : HasFDerivAt F A (z,v)) :
    horizontalWirtingerZ (fun w=>F (w,v)) z=
      1/2 *(A (1,0)-Complex.I*A (Complex.I,0)) := by
  have hline (direction : ℂ) :
      HasDerivAt (fun t : ℝ=>F (z+t*direction,v)) (A (direction,0)) 0 := (show HasFDerivAt F A (z+0*direction,v) by simpa using hF).comp_hasDerivAt 0 ((show HasDerivAt (fun t : ℝ=>z+t*direction) direction 0 by simpa using ((hasDerivAt_id 0).ofReal_comp.mul_const direction).const_add z).prodMk (hasDerivAt_const 0 v))
  have h1 := (hline 1).deriv
  simp only [mul_one] at h1
  rw [horizontalWirtingerZ,h1,(hline Complex.I).deriv]

theorem cusp_mellin_reflection (g) (A s) (Q) (hQ : 0<Q) :
    mellin (fun v =>A*((v:ℂ)^(-2:ℂ)*g ((Q*v)⁻¹))) (2*s)=
      A* Q ^(2-2*s)*mellin g (2-2*s) := by
  rw [show (fun v : ℝ=>A*((v:ℂ)^(-2:ℂ)*g ((Q*v)⁻¹)))= fun v : ℝ=>A • (v:ℂ)^(-2:ℂ) • g ((Q*v)⁻¹) by simp,mellin_const_smul,mellin_cpow_smul]
  have hm := mellin_comp_mul_left (fun v=>g v⁻¹) (2*s+ -2) hQ
  rw [mellin_comp_inv] at hm
  rw [hm]
  simp only [smul_eq_mul]
  grind

theorem cusp_mellin_reflection_of_identity (f g) (A s)
    (Q : ℝ) (hQ : 0<Q)
    (hfg : ∀v : ℝ,0<v→f v=A*((v:ℂ)^(-2:ℂ)*g ((Q*v)⁻¹))) :
    mellin f (2*s)=A*(Q:ℂ)^(2-2*s)*mellin g (2-2*s) := by
  rw [←cusp_mellin_reflection g A s Q hQ]
  unfold mellin
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  grind

def horizontalPhaseCLM (freq : ℂ)  :=
  (2*Real.pi*Complex.I) •
    (freq • ContinuousLinearMap.id ℝ ℂ +
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (freq • ContinuousLinearMap.id ℝ ℂ))

lemma horizontalPhaseCLM_apply (freq direction) :
    horizontalPhaseCLM freq direction = horizontalPhaseMultiplier freq direction := by
  simp [horizontalPhaseCLM,horizontalPhaseMultiplier]
  ring

lemma brevePhase_hasFDerivAt (freq z) :
    HasFDerivAt (fun w => ShortDraftTrace.breveE (freq*w))
      (ShortDraftTrace.breveE (freq*z) • horizontalPhaseCLM freq) z := by
  convert! (horizontalPhaseCLM freq).hasFDerivAt.cexp (x:=z) using 1

namespace SubexponentialBesselCoefficients

variable (coeff : SubexponentialBesselCoefficients)

def amplitudeDeriv (v) (h : ActualEisensteinCubic.O)  :=
  if h=0 then 0 else coeff.value h*
    (schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v)+
      v *(4*Real.pi*‖cuspFrequency h‖:ℝ)*
        schlafliBesselK_cubic_derivative (4*Real.pi*‖cuspFrequency h‖*v))

lemma amplitude_hasDerivAt (v) (hv : 0<v) (h : ActualEisensteinCubic.O) :
    HasDerivAt (fun y => coeff.amplitude y h) (coeff.amplitudeDeriv v h) v := by
  by_cases hh : h=0
  · simp only [amplitude,amplitudeDeriv,ite_eq_left hh]
    exact hasDerivAt_const v 0
  have hr : 0<‖cuspFrequency h‖ := norm_pos_iff.mpr (cuspFrequency_ne_zero h hh)
  simp only [amplitude,amplitudeDeriv,ite_eq_right hh]
  convert! ((Complex.ofRealCLM.hasDerivAt (x:=v)).mul ((schlafliBesselK_cubic_hasDerivAt (4*Real.pi*‖cuspFrequency h‖*v)
        (by positivity)).scomp v (by simpa  using (hasDerivAt_id v).const_mul (4*Real.pi*‖cuspFrequency h‖)))).const_mul (coeff.value h) using 1 <;> simp [Function.comp_def,Pi.mul_apply,Complex.ofRealCLM_apply,Complex.real_smul,mul_assoc]

variable (h : ActualEisensteinCubic.O) (p : ℝ × ℂ)

def termFDeriv  :=
  if h=0 then 0 else
    (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight
      (coeff.amplitudeDeriv p.1 h*ShortDraftTrace.breveE (cuspFrequency h*p.2))+
    coeff.term h p • (horizontalPhaseCLM (cuspFrequency h)).comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ)

lemma term_hasFDerivAt (hp : 0<p.1) :
    HasFDerivAt (coeff.term h) (coeff.termFDeriv h p) p := by
  by_cases hh : h=0
  · rw [show coeff.term h= fun _ => 0 by
        funext q
        simp only [term,ite_eq_left hh],termFDeriv,ite_eq_left hh]
    fun_prop
  apply (show HasFDerivAt (fun q => coeff.amplitude q.1 h* ShortDraftTrace.breveE (cuspFrequency h*q.2)) (coeff.termFDeriv h p) p by
      convert! ((coeff.amplitude_hasDerivAt p.1 hp h).hasFDerivAt.comp p
            (hasFDerivAt_fst (𝕜:=ℝ) (p:=p))).mul ((brevePhase_hasFDerivAt (cuspFrequency h) p.2).comp p
            (hasFDerivAt_snd (𝕜:=ℝ) (p:=p))) using 1
      apply ContinuousLinearMap.ext
      intro direction
      simp only [termFDeriv,ite_eq_right hh]
      change direction.1*(coeff.amplitudeDeriv p.1 h*
          ShortDraftTrace.breveE (cuspFrequency h*p.2))+
        coeff.term h p*horizontalPhaseCLM (cuspFrequency h) direction.2 =
        coeff.amplitude p.1 h*(ShortDraftTrace.breveE (cuspFrequency h*p.2)*
          horizontalPhaseCLM (cuspFrequency h) direction.2)+
        ShortDraftTrace.breveE (cuspFrequency h*p.2)*
          (direction.1*coeff.amplitudeDeriv p.1 h)
      rw [coeff.term_eq_amplitude p.1 hp h p.2]
      ring).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.tendsto.eventually (Ioi_mem_nhds hp)] with q hq
  exact coeff.term_eq_amplitude q.1 hq h q.2

end SubexponentialBesselCoefficients

namespace SubexponentialBesselCoefficients

variable (coeff : SubexponentialBesselCoefficients)

lemma weighted_bessel_bounds (a) (ha : 0<a) :
    ∃A B,0≤A ∧ 0≤B ∧ ∀ h,h≠0 → ∀v,a≤v →
      ‖coeff.value h‖*‖schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v)‖≤
        A*Real.exp (-(Real.pi*a)*‖cuspFrequency h‖) ∧
      ‖coeff.value h‖*‖schlafliBesselK_cubic_derivative (4*Real.pi*‖cuspFrequency h‖*v)‖≤
        B*Real.exp (-(Real.pi*a)*‖cuspFrequency h‖) := by
  have hd : 0<‖(3:ℂ)*ConcreteTraceCRT.eisLam‖ := norm_pos_iff.mpr
    (mul_ne_zero (by norm_num) ConcreteTraceCRT.eisLam_ne_zero)
  let delta : ℝ := 4*Real.pi*a*‖(3:ℂ)*ConcreteTraceCRT.eisLam‖⁻¹
  have hdelta : 0<delta := by positivity
  have hKu := (cubicBesselUpperAway_pos delta hdelta).le
  have hKd := cubicBesselDerivativeUpper_nonneg delta hdelta
  obtain ⟨C,hC,hcoeff⟩ := coeff.growth (Real.pi*a) (mul_pos Real.pi_pos ha)
  refine ⟨C*cubicBesselUpperAway delta,C*cubicBesselDerivativeUpper delta,
    mul_nonneg hC hKu,mul_nonneg hC hKd,?_⟩
  intro h hh v hv
  have hr : 0<‖cuspFrequency h‖ := norm_pos_iff.mpr (cuspFrequency_ne_zero h hh)
  have hx : delta≤4*Real.pi*‖cuspFrequency h‖*v := by
    have hmul := mul_le_mul (cuspFrequency_norm_lower h hh) hv ha.le (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0≤4*Real.pi)]
  have hcombine (y D : ℝ) (hy : 0≤y) (hD : 0≤D)
      (hbound : y≤D*Real.exp (-(4*Real.pi*‖cuspFrequency h‖*v)/2)) :
      ‖coeff.value h‖*y≤ C*D *Real.exp (-(Real.pi*a)*‖cuspFrequency h‖) := by
    calc
      _ ≤ _ :=
        mul_le_mul (hcoeff h hh) hbound hy (by positivity)
      _ = C*D *Real.exp (Real.pi*a *‖cuspFrequency h‖-
          4*Real.pi*‖cuspFrequency h‖*v /2) := by
        rw [show Real.pi*a *‖cuspFrequency h‖- 4*Real.pi*‖cuspFrequency h‖*v /2=
          Real.pi*a *‖cuspFrequency h‖+ -(4*Real.pi*‖cuspFrequency h‖*v)/2 by ring,
          Real.exp_add]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hD)
        apply Real.exp_le_exp.mpr
        nlinarith
  exact ⟨hcombine _ _ (norm_nonneg _) hKu
    (schlafliBesselK_cubic_upper_away delta _ hdelta hx),
    hcombine _ _ (norm_nonneg _) hKd
    (schlafliBesselK_cubic_derivative_bound delta _ hdelta hx)⟩

lemma amplitudeDeriv_norm_le (v) (hv : 0<v) (h : ActualEisensteinCubic.O) (hh : h≠0) :
    ‖coeff.amplitudeDeriv v h‖≤
      ‖coeff.value h‖*‖schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v)‖+
      v*(4*Real.pi*‖cuspFrequency h‖) *
        (‖coeff.value h‖*‖schlafliBesselK_cubic_derivative (4*Real.pi*‖cuspFrequency h‖*v)‖) := by
  rw [amplitudeDeriv,ite_eq_right hh,norm_mul]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = _ := by
      rw [norm_mul,norm_mul,Complex.norm_of_nonneg hv.le,
        Complex.norm_of_nonneg (by positivity)]
      ring

lemma termFDeriv_norm_le (h : ActualEisensteinCubic.O) (p) :
    ‖coeff.termFDeriv h p‖≤‖coeff.amplitudeDeriv p.1 h‖+
      ‖coeff.term h p‖*(4*Real.pi*‖cuspFrequency h‖) := by
  by_cases hh : h=0
  · simp only [termFDeriv,ite_eq_left hh,norm_zero]
    positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro direction
  simp only [termFDeriv,ite_eq_right hh]
  change ‖direction.1*(coeff.amplitudeDeriv p.1 h*
      ShortDraftTrace.breveE (cuspFrequency h*p.2))+
    coeff.term h p*horizontalPhaseCLM (cuspFrequency h) direction.2‖≤_
  calc
    _ ≤ _ := norm_add_le _ _
    _ = _ := by
      rw [norm_mul,norm_mul,Complex.norm_real,breveE_norm,mul_one,norm_mul,
        horizontalPhaseCLM_apply]
    _ ≤ ‖direction‖*‖coeff.amplitudeDeriv p.1 h‖+
        ‖coeff.term h p‖*(4*Real.pi*‖cuspFrequency h‖ *‖direction‖) := by
      gcongr
      · exact norm_fst_le direction
      · exact (horizontalPhaseMultiplier_norm _ _).trans (by
          gcongr
          exact norm_snd_le direction)
    _ = _ := by ring

lemma termFDeriv_slab_bound (a b) (ha : 0<a) (hab : a≤b) :
    ∃C,0≤C ∧ ∀ h p,p.1∈Set.Icc a b →
      ‖coeff.termFDeriv h p‖≤C*((1+‖cuspFrequency h‖)*
        Real.exp (-(Real.pi*a)*‖cuspFrequency h‖)) := by
  obtain ⟨A,B,hA,hB,hweighted⟩ := coeff.weighted_bessel_bounds a ha
  obtain ⟨T,hT,hterm⟩ := coeff.slab_bound a b ha hab
  let D := B*b*(4*Real.pi)+T*(4*Real.pi)
  have hb : 0<b := ha.trans_le hab
  have hD : 0≤D := by positivity
  refine ⟨A+D,add_nonneg hA hD,?_⟩
  intro h p hp
  by_cases hh : h=0
  · simp only [termFDeriv,ite_eq_left hh,norm_zero]
    positivity
  have hv : 0<p.1 := ha.trans_le hp.1
  obtain ⟨hKu,hKd⟩ := hweighted h hh p.1 hp.1
  have hamp : ‖coeff.amplitudeDeriv p.1 h‖≤
      A*Real.exp (-(Real.pi*a)*‖cuspFrequency h‖)+
      b*(4*Real.pi*‖cuspFrequency h‖) *
        (B*Real.exp (-(Real.pi*a)*‖cuspFrequency h‖)) := by
    apply (coeff.amplitudeDeriv_norm_le p.1 hv h hh).trans
    gcongr
    exact hp.2
  calc
    _ ≤ ‖coeff.amplitudeDeriv p.1 h‖+
        ‖coeff.term h p‖*(4*Real.pi*‖cuspFrequency h‖) := coeff.termFDeriv_norm_le h p
    _ ≤ A*Real.exp (-(Real.pi*a)*‖cuspFrequency h‖)+
        b*(4*Real.pi*‖cuspFrequency h‖) *(B*Real.exp (-(Real.pi*a)*‖cuspFrequency h‖)) +
        T*Real.exp (-(Real.pi*a)*‖cuspFrequency h‖) *(4*Real.pi*‖cuspFrequency h‖) := by
      gcongr
      grind
    _ = (A+D*‖cuspFrequency h‖)*Real.exp (-(Real.pi*a)*‖cuspFrequency h‖) := by
      ring
    _ ≤ _ := by
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      nlinarith [mul_nonneg hA (norm_nonneg (cuspFrequency h))]

end SubexponentialBesselCoefficients

lemma summable_one_add_norm_exp_neg_cuspFrequency (a) (ha : 0<a) :
    Summable (fun h : ActualEisensteinCubic.O => (1+‖cuspFrequency h‖)*Real.exp (-a*‖cuspFrequency h‖)) := by
  simpa only [add_mul,one_mul] using
    (summable_exp_neg_cuspFrequency_norm a ha).add (summable_norm_mul_exp_neg_cuspFrequency a ha)

namespace SubexponentialBesselCoefficients

variable (coeff : SubexponentialBesselCoefficients)

section
variable (p : ℝ × ℂ) (hp : 0<p.1)
include hp

lemma series_hasFDerivAt :
    HasFDerivAt coeff.series (∑'h : ActualEisensteinCubic.O,coeff.termFDeriv h p) p := by
  let a := p.1/2
  let b := 2*p.1
  have ha : 0<a := by positivity
  have hap : a<p.1 := by grind
  have hpb : p.1<b := by linarith
  obtain ⟨C,hC,hbound⟩ := coeff.termFDeriv_slab_bound a b ha (by grind)
  let slab : Set (ℝ × ℂ) := Set.Ioo a b ×ˢ Set.univ
  have hpSlab : p∈slab := by grind
  exact hasFDerivAt_tsum_of_isPreconnected ((summable_one_add_norm_exp_neg_cuspFrequency (Real.pi*a)
        (mul_pos Real.pi_pos ha)).mul_left C) (isOpen_Ioo.prod isOpen_univ) (isPreconnected_Ioo.prod isPreconnected_univ)
    (fun h q hq => coeff.term_hasFDerivAt h q (ha.trans hq.1.1))
    (fun h q hq => hbound h q ⟨hq.1.1.le,hq.1.2.le⟩)
    hpSlab (coeff.summable p hp) hpSlab

lemma series_differentiableAt :
    DifferentiableAt ℝ coeff.series p := (coeff.series_hasFDerivAt p hp).differentiableAt

end

variable (constant : ℂ) (p : ℝ × ℂ) (hp : 0<p.1)
include hp

lemma fullFunction_cusp_eq :
    coeff.fullFunction constant (cuspCoordinateLift p)=
      constant* p.1 ^(2/3:ℂ)+coeff.series p := by
  rw [show p=(p.1,p.2) from rfl,cuspCoordinateLift_positive p.1 p.2 hp]
  simp only [fullFunction,function,hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint]

lemma fullFunction_cusp_differentiableAt :
    DifferentiableAt ℝ (fun q => coeff.fullFunction constant (cuspCoordinateLift q)) p := by
  have hc := ((hasDerivAt_ofReal_cpow_const hp.ne' (r:=(2/3))
    (by norm_num)).const_mul constant).differentiableAt.comp p
      (differentiableAt_fst (𝕜:=ℝ) (p:=p))
  apply (show DifferentiableAt ℝ (fun q : ℝ × ℂ => constant*(q.1:ℂ)^(2/3:ℂ)+coeff.series q) p by convert! hc.add (coeff.series_differentiableAt p hp) using 1).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.tendsto.eventually (Ioi_mem_nhds hp)] with q hq
  exact coeff.fullFunction_cusp_eq constant q hq

end SubexponentialBesselCoefficients

variable (c : ℝ)

section
variable (f : ℝ→ℂ)

def truncatedCuspProfile (x)  :=
  if c<x then f x else 0

lemma truncatedCuspProfile_eventually_top :
    truncatedCuspProfile c f =ᶠ[atTop] f := by
  filter_upwards [eventually_gt_atTop c] with x hx
  simp only [truncatedCuspProfile,ite_eq_left hx]

end

section
variable (hc : 0<c) (f : ℝ→ℂ)
include hc

lemma truncatedCuspProfile_eventually_zero :
    truncatedCuspProfile c f =ᶠ[𝓝[>] 0] 0 := by
  filter_upwards [(eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds] with x hx
  simp only [truncatedCuspProfile,ite_eq_right (not_lt_of_ge hx.le),Pi.zero_apply]

lemma truncatedCuspProfile_locallyIntegrable
    (hf : ContinuousOn f (Set.Ioi 0)) :
    LocallyIntegrable (truncatedCuspProfile c f) volume := by
  rw [show truncatedCuspProfile c f= (Set.Ioi c).indicator (fun x=>f (max (c/2) x)) by
      funext x
      by_cases hx : c<x
      · simp [truncatedCuspProfile,Set.indicator,hx,show max (c/2) x=x by grind]
      · simp [truncatedCuspProfile,Set.indicator,hx]]
  exact (hf.comp_continuous (continuous_const.max continuous_id)
        (fun x=>lt_of_lt_of_le (by linarith) (le_max_left _ _))).locallyIntegrable.indicator measurableSet_Ioi

end

theorem truncatedCuspProfile_mellin_entire (decay) (hc : 0<c) (hdecay : 0<decay)
    (f) (hf : ContinuousOn f (Set.Ioi 0))
    (hbound : f =O[atTop] fun x =>Real.exp (-decay*x)) :
    (∀s,MellinConvergent (truncatedCuspProfile c f) s) ∧
      Differentiable ℂ (mellin (truncatedCuspProfile c f)) := by
  have hlocal := (truncatedCuspProfile_locallyIntegrable c hc f hf).locallyIntegrableOn (Set.Ioi 0)
  have htop := hbound.congr' (truncatedCuspProfile_eventually_top c f).symm Filter.EventuallyEq.rfl
  have hzero (b : ℝ) : truncatedCuspProfile c f =O[𝓝[>] 0] fun x=>x^(-b) :=
    (Asymptotics.isBigO_zero (fun x=>x^(-b)) (𝓝[>] 0)).congr'
      (truncatedCuspProfile_eventually_zero c hc f).symm Filter.EventuallyEq.rfl
  constructor
  · intro s
    exact mellinConvergent_of_isBigO_rpow_exp hdecay hlocal htop (hzero (s.re-1)) (by linarith)
  · intro s
    exact mellin_differentiableAt_of_isBigO_rpow_exp hdecay hlocal htop (hzero (s.re-1)) (by linarith)
