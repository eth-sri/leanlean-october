module

public import OAI.NumberTheory.DirichletL.Eisenstein.SourceBesselExpansion
public import OAI.NumberTheory.DirichletL.Eisenstein.InverseCuspCoordinates
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter Asymptotics MeasureTheory Finset Complex ShortDraftLatticeCount Ideal Set

open scoped Classical

def reflectedCuspProfile (A) (Q) (g : ℝ→ℂ) (v)  :=
  A*(v ^(-2:ℂ)*g ((Q*v)⁻¹))

section
variable (g : ℝ→ℂ) (A s : ℂ) (Q : ℝ) (hQ : 0<Q)
include hQ

lemma reflectedCuspProfile_mellin :
    mellin (reflectedCuspProfile A Q g) s=
      A* Q ^(2-s)*mellin g (2-s) := by
  unfold reflectedCuspProfile
  have hh := cusp_mellin_reflection g A (s/2) Q hQ
  grind

lemma reflectedCuspProfile_mellinConvergent (hg : MellinConvergent g (2-s)) :
    MellinConvergent (reflectedCuspProfile A Q g) s := by
  unfold reflectedCuspProfile
  have hscale := (MellinConvergent.comp_mul_left (f := fun t : ℝ=>g t⁻¹)
    (s := s-2) hQ).mpr (by
        simpa only [Real.rpow_neg_one] using (MellinConvergent.comp_rpow (f := g) (s := s-2)
              (a := -1) (by norm_num : (-1:ℝ)≠0)).mpr
                (by
                  simpa only [show (s-2)/(-1:ℝ) =2-s by push_cast;ring] using hg))
  simpa  using ((MellinConvergent.cpow_smul (f := fun t : ℝ=>g (Q*t)⁻¹)
        (s := s) (a := -2)).mpr (by simpa only [sub_eq_add_neg] using hscale)).const_smul A

end

section
variable (f g : ℝ→ℂ) (A : ℂ) (Q : ℝ)

lemma cusp_truncation_reflection_ae (hQ : 0<Q)
    (hfg : ∀v,0<v→f v=reflectedCuspProfile A Q g v) :
    f =ᵐ[volume.restrict (Set.Ioi 0)]
      fun v=>truncatedCuspProfile 1 f v+
        reflectedCuspProfile A Q (truncatedCuspProfile (1/Q) g) v := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (Measure.ae_ne volume 1)] with v hv hv1
  have hrel : 1/Q<(Q*v)⁻¹ ↔ v<1 := by
    rw [inv_eq_one_div,div_lt_div_iff₀ hQ (mul_pos hQ hv)]
    constructor <;> intro hh <;> nlinarith
  by_cases hhi : 1<v
  · simp only [truncatedCuspProfile,ite_eq_left hhi,reflectedCuspProfile,ite_eq_right (show ¬1/Q<(Q*v)⁻¹ by grind),
      mul_zero,add_zero]
  · simp only [truncatedCuspProfile,ite_eq_right hhi,reflectedCuspProfile,ite_eq_left (show 1/Q<(Q*v)⁻¹ by grind),zero_add]
    exact hfg v hv

theorem cusp_mellin_entire (decayF decayG)
    (hQ : 0<Q) (hdecayF : 0<decayF) (hdecayG : 0<decayG)
    (hf : ContinuousOn f (Set.Ioi 0)) (hg : ContinuousOn g (Set.Ioi 0))
    (hfbound : f =O[atTop] fun v =>Real.exp (-decayF*v))
    (hgbound : g =O[atTop] fun v =>Real.exp (-decayG*v))
    (hfg : ∀v,0<v→f v=reflectedCuspProfile A Q g v) :
    (∀s,MellinConvergent f s) ∧ Differentiable ℂ (mellin f) := by
  obtain ⟨hfc,hfd⟩ := truncatedCuspProfile_mellin_entire 1 decayF (by norm_num) hdecayF f hf hfbound
  obtain ⟨hgc,hgd⟩ := truncatedCuspProfile_mellin_entire (1/Q) decayG
    (by positivity) hdecayG g hg hgbound
  have hae := cusp_truncation_reflection_ae f g A Q hQ hfg
  have hresult (s : ℂ) : HasMellin f s
      (mellin (truncatedCuspProfile 1 f) s+
        A*(Q:ℂ)^(2-s)*mellin (truncatedCuspProfile (1/Q) g) (2-s)) := by
    have hr := reflectedCuspProfile_mellinConvergent
      (truncatedCuspProfile (1/Q) g) A s Q hQ (hgc _)
    have hsum := hasMellin_add (hfc s) hr
    constructor
    · apply hsum.1.congr
      filter_upwards [hae] with v hv
      grind
    · rw [show mellin f s=mellin (fun v=>truncatedCuspProfile 1 f v+ reflectedCuspProfile A Q (truncatedCuspProfile (1/Q) g) v) s by
          unfold mellin
          apply integral_congr_ae
          filter_upwards [hae] with v hv
          grind,hsum.2,reflectedCuspProfile_mellin _ _ _ _ hQ]
  refine ⟨fun s=>(hresult s).1,?_⟩
  rw [funext (fun s=>(hresult s).2)]
  let : NeZero (Q:ℂ) := ⟨Complex.ofReal_ne_zero.mpr hQ.ne'⟩
  fun_prop

end

namespace SubexponentialBesselCoefficients

variable (coeff : SubexponentialBesselCoefficients)

def directionalTerm (h : ActualEisensteinCubic.O) (v) (z direction)  :=
  horizontalPhaseMultiplier (cuspFrequency h) direction*coeff.term h (v,z)

lemma term_horizontal_hasDerivAt (h : ActualEisensteinCubic.O) (v) (hv : 0<v)
    (z direction) (t : ℝ) :
    HasDerivAt (fun x : ℝ => coeff.term h (v,z+(x:ℂ)*direction))
      (coeff.directionalTerm h v (z+(t:ℂ)*direction) direction) t := by
  rw [show (fun x : ℝ => coeff.term h (v,z+x*direction))= fun x : ℝ => coeff.amplitude v h* ShortDraftTrace.breveE (cuspFrequency h*(z+x*direction)) by
      funext x
      exact coeff.term_eq_amplitude v hv h _]
  convert (brevePhase_hasDerivAt (cuspFrequency h) z direction t).const_mul
        (coeff.amplitude v h) using 1
  rw [directionalTerm,coeff.term_eq_amplitude v hv h]
  ring

lemma directionalTerm_slab_bound (a b) (ha : 0<a) (hab : a≤b)
    (direction) :
    ∃C,0≤C ∧ ∀ h v z,v∈Set.Icc a b →
      ‖coeff.directionalTerm h v z direction‖≤
        C*(‖cuspFrequency h‖*Real.exp (-(Real.pi*a)*‖cuspFrequency h‖)) := by
  obtain ⟨C,hC,hbound⟩ := coeff.slab_bound a b ha hab
  refine ⟨4*Real.pi*‖direction‖*C,by positivity,?_⟩
  intro h v z hv
  rw [directionalTerm,norm_mul]
  calc
    _ ≤ _ :=
      mul_le_mul (horizontalPhaseMultiplier_norm _ _) (hbound h _ hv)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma directionalTerm_summable (v) (hv : 0<v) (z direction) :
    Summable (fun h => coeff.directionalTerm h v z direction) := by
  obtain ⟨C,hC,hbound⟩ := coeff.directionalTerm_slab_bound v v hv le_rfl direction
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun h => norm_nonneg _) (fun h => hbound h v z ⟨le_rfl,le_rfl⟩)
  exact (summable_norm_mul_exp_neg_cuspFrequency (Real.pi*v) (mul_pos Real.pi_pos hv)).mul_left C

lemma series_horizontal_hasDerivAt (v) (hv : 0<v)
    (z direction) (t : ℝ) :
    HasDerivAt (fun x : ℝ => coeff.series (v,z+(x:ℂ)*direction))
      (∑'h : ActualEisensteinCubic.O,coeff.directionalTerm h v (z+(t:ℂ)*direction) direction) t := by
  obtain ⟨C,hC,hbound⟩ := coeff.directionalTerm_slab_bound v v hv le_rfl direction
  have hs := (summable_norm_mul_exp_neg_cuspFrequency (Real.pi*v) (mul_pos Real.pi_pos hv)).mul_left C
  exact hasDerivAt_tsum hs (fun h x => coeff.term_horizontal_hasDerivAt h v hv z direction x)
    (fun h x => hbound h v _ ⟨le_rfl,le_rfl⟩) (show Summable (fun h : ActualEisensteinCubic.O => coeff.term h (v,z+(0:ℂ)*direction)) by simpa only [zero_mul,add_zero] using coeff.summable (v,z) hv) t

lemma fullFunction_horizontal_hasDerivAt (constant) (v) (hv : 0<v)
    (z direction) (t : ℝ) :
    HasDerivAt (fun x : ℝ => coeff.fullFunction constant (upperPoint (z+(x:ℂ)*direction) v hv))
      (∑'h : ActualEisensteinCubic.O,coeff.directionalTerm h v (z+(t:ℂ)*direction) direction) t := by
  simpa only [fullFunction,function,
    hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint] using (coeff.series_horizontal_hasDerivAt v hv z direction t).const_add
          (constant*(v:ℂ)^(2/3:ℂ))

end SubexponentialBesselCoefficients

namespace SubexponentialBesselCoefficients

variable (coeff : SubexponentialBesselCoefficients)

section
variable (a : ℝ) (ha : 0<a)
include ha

lemma term_cusp_bound :
    ∃C,0≤C ∧ ∀ h v z,a≤v →
      ‖coeff.term h (v,z)‖≤C*v*Real.exp (-(Real.pi*v)*‖cuspFrequency h‖) := by
  have hd : 0<‖3*ConcreteTraceCRT.eisLam‖ := norm_pos_iff.mpr
    (mul_ne_zero (by norm_num) ConcreteTraceCRT.eisLam_ne_zero)
  let delta : ℝ := 4*Real.pi*a*‖3*ConcreteTraceCRT.eisLam‖⁻¹
  have hdelta : 0<delta := by positivity
  have hCu := cubicBesselUpperAway_pos delta hdelta
  obtain ⟨C,hC,hcoeff⟩ := coeff.growth (Real.pi*a) (mul_pos Real.pi_pos ha)
  refine ⟨C*cubicBesselUpperAway delta,mul_nonneg hC (cubicBesselUpperAway_pos delta hdelta).le,?_⟩
  intro h v z hav
  have hv := ha.trans_le hav
  by_cases hh : h=0
  · simp only [term,ite_eq_left hh,norm_zero]
    positivity
  have hx : delta≤4*Real.pi*‖cuspFrequency h‖*v := by
    have hmul := mul_le_mul (cuspFrequency_norm_lower h hh) hav ha.le (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0≤4*Real.pi)]
  rw [coeff.term_bessel h hh v hv z,norm_mul,norm_mul,norm_mul,
    breveE_norm,mul_one,Complex.norm_of_nonneg hv.le]
  calc
    _ ≤ _ :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hcoeff h hh) hv.le)
        (schlafliBesselK_cubic_upper_away delta _ hdelta hx) (norm_nonneg _) (by positivity)
    _ = C*cubicBesselUpperAway delta *v*Real.exp
        (Real.pi*a *‖cuspFrequency h‖- 4*Real.pi*‖cuspFrequency h‖*v /2) := by
      rw [Real.exp_sub,show -(4*Real.pi*‖cuspFrequency h‖*v)/2=
        -(4*Real.pi*‖cuspFrequency h‖*v/2) by ring,Real.exp_neg]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith

section
variable (direction : ℂ)

lemma directionalTerm_cusp_majorant :
    ∃D,0≤D ∧ ∀ h v z,a≤v →
      ‖coeff.directionalTerm h v z direction‖≤
        D*v*Real.exp (-(2*residualCuspDecayRate)*v) *
          (‖cuspFrequency h‖*Real.exp (-(Real.pi*a/2)*‖cuspFrequency h‖)) := by
  obtain ⟨C,hC,hbound⟩ := coeff.term_cusp_bound a ha
  refine ⟨4*Real.pi*‖direction‖*C,by positivity,?_⟩
  intro h v z hav
  have hv : 0<v := ha.trans_le hav
  by_cases hh : h=0
  · subst h
    simp only [directionalTerm,term,ite_true,mul_zero,norm_zero]
    positivity
  have hr : 0<‖cuspFrequency h‖ := norm_pos_iff.mpr (cuspFrequency_ne_zero h hh)
  have he : Real.exp (-(Real.pi*v)*‖cuspFrequency h‖)≤
      Real.exp (-(2*residualCuspDecayRate)*v)*Real.exp (-(Real.pi*a/2)*‖cuspFrequency h‖) := by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold residualCuspDecayRate
    nlinarith [mul_le_mul_of_nonneg_left (cuspFrequency_norm_lower h hh) (show 0≤Real.pi*v/2 by positivity), mul_le_mul_of_nonneg_left hav (show 0≤Real.pi*‖cuspFrequency h‖/2 by positivity)]
  rw [directionalTerm,norm_mul]
  calc
    _ ≤ _ :=
      mul_le_mul (horizontalPhaseMultiplier_norm _ _) (hbound h v z hav)
        (norm_nonneg _) (by positivity)
    _ ≤ 4*Real.pi*‖cuspFrequency h‖*‖direction‖ *
        (C*v*(Real.exp (-(2*residualCuspDecayRate)*v)*
          Real.exp (-(Real.pi*a/2)*‖cuspFrequency h‖))) := by
      gcongr
    _ = _ := by ring

lemma directionalSeries_cusp_decay :
    ∃C,0≤C ∧ ∀ v z,a≤v →
      ‖∑'h : ActualEisensteinCubic.O,coeff.directionalTerm h v z direction‖≤
        C*Real.exp (-residualCuspDecayRate*v) := by
  obtain ⟨D,hD,hbound⟩ := coeff.directionalTerm_cusp_majorant a ha direction
  have hc := residualCuspDecayRate_pos
  let S : ℝ := ∑'h : ActualEisensteinCubic.O,‖cuspFrequency h‖*Real.exp (-(Real.pi*a/2)*‖cuspFrequency h‖)
  refine ⟨D*S*(2/(2*residualCuspDecayRate)),by positivity,?_⟩
  intro v z hav
  calc
    _ ≤ _ := tsum_of_norm_bounded
          ((summable_norm_mul_exp_neg_cuspFrequency (Real.pi*a/2) (by positivity)).hasSum.mul_left (D*v*Real.exp (-(2*residualCuspDecayRate)*v)))
          (fun h => hbound h v z hav)
    _ = D*S *(v*Real.exp (-(2*residualCuspDecayRate)*v)) := by ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (norm_mul_exp_neg_bound (2*residualCuspDecayRate) v
        (mul_pos (by norm_num) residualCuspDecayRate_pos)) (mul_nonneg hD (by positivity))
    _ = _ := by
      grind

end

end

theorem fullFunction_wirtingerBar_cusp_decay (constant) (a) (ha : 0<a) :
    ∃C,0≤C ∧ ∀ v hv z,a≤v →
      ‖horizontalWirtingerBar (fun w => coeff.fullFunction constant (upperPoint w v hv)) z‖≤
        C*Real.exp (-residualCuspDecayRate*v) := by
  obtain ⟨C1,hC1,hbound1⟩ := coeff.directionalSeries_cusp_decay a ha 1
  obtain ⟨CI,hCI,hboundI⟩ := coeff.directionalSeries_cusp_decay a ha Complex.I
  refine ⟨(C1+CI)/2,by positivity,?_⟩
  intro v hv z hav
  have h1 := (coeff.fullFunction_horizontal_hasDerivAt constant v hv z 1 0).deriv
  have hI := (coeff.fullFunction_horizontal_hasDerivAt constant v hv z Complex.I 0).deriv
  simp only [mul_one,Complex.ofReal_zero,zero_mul,add_zero] at h1 hI
  rw [horizontalWirtingerBar,h1,hI,norm_mul, show ‖(1/2:ℂ)‖= 1/2 by norm_num]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = 1/2 *(‖∑'h : ActualEisensteinCubic.O,coeff.directionalTerm h v z 1‖+
        ‖∑'h : ActualEisensteinCubic.O,coeff.directionalTerm h v z Complex.I‖) := by
      simp
    _ ≤ 1/2 *(C1*Real.exp (-residualCuspDecayRate*v)+CI*Real.exp (-residualCuspDecayRate*v)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (hbound1 v z hav) (hboundI v z hav)
    _ = _ := by ring

end SubexponentialBesselCoefficients

section

open scoped MatrixGroups

lemma spatialComplexSplit_differentiable : Differentiable ℝ spatialComplexSplit := by
  change Differentiable ℝ (fun p : EuclideanSpatial => (p 2,(p 0:ℂ)+(p 1:ℂ)*Complex.I))
  fun_prop

lemma spatialComplexSplit_symm_differentiable : Differentiable ℝ spatialComplexSplit.symm := by
  change Differentiable ℝ (fun q : ℝ × ℂ => spatialComplexSplit.symm q)
  simp_rw [spatialComplexSplit_symm_eq]
  exact ((WithLp.linearEquiv 2 ℝ (Fin 3→ℝ)).symm.toContinuousLinearMap.differentiable).comp (by
      apply differentiable_pi.mpr
      intro j
      fin_cases j
      · change Differentiable ℝ (fun q : ℝ × ℂ => q.2.re)
        fun_prop
      · change Differentiable ℝ (fun q : ℝ × ℂ => q.2.im)
        fun_prop
      simp)

namespace SubexponentialBesselCoefficients

variable (coeff : SubexponentialBesselCoefficients)

variable (constant : ℂ)

lemma fullFunction_euclidean_differentiableAt (p) (hp : 0<p 2) :
    DifferentiableAt ℝ (fun q => coeff.fullFunction constant (euclideanToHyperbolic q)) p := by
  have hh := (coeff.fullFunction_cusp_differentiableAt constant (spatialComplexSplit p) hp).comp p
    spatialComplexSplit_differentiable.differentiableAt
  simpa only [Function.comp_def,cuspCoordinateLift,spatialComplexSplit.symm_apply_apply] using hh

variable (g : SL(2,ℂ))

lemma fullFunction_translate_cusp_differentiableAt
    (p) (hp : 0<p.1) :
    DifferentiableAt ℝ (fun q => coeff.fullFunction constant (g • cuspCoordinateLift q)) p := by
  have hx : 0<(spatialComplexSplit.symm p) 2 := by
    positivity
  obtain ⟨A,hA,hAn⟩ := hyperbolicDifferentialIsometry g (spatialComplexSplit.symm p) hx
  have hh := ((coeff.fullFunction_euclidean_differentiableAt constant
    (euclideanAction g (spatialComplexSplit.symm p)) (euclideanAction_positive _ _)).comp _
      hA.differentiableAt).comp p spatialComplexSplit_symm_differentiable.differentiableAt
  simpa only [Function.comp_def,euclideanAction,euclideanToHyperbolic_coordinates,cuspCoordinateLift] using hh

lemma fullFunction_translate_split_differentiableAt
    (p : ℂ × ℝ) (hp : 0<p.2) :
    DifferentiableAt ℝ
      (fun q : ℂ × ℝ => coeff.fullFunction constant (g • cuspCoordinateLift (q.2,q.1))) p := by
  exact (coeff.fullFunction_translate_cusp_differentiableAt constant g (p.2,p.1) hp).comp p (show DifferentiableAt ℝ (fun q => (q.2,q.1)) p from differentiableAt_snd.prodMk differentiableAt_fst)

end SubexponentialBesselCoefficients

lemma cubicSourceResidualFunction_translate_split_differentiableAt (g : SL(2,ℂ))
    (p : ℂ × ℝ) (hp : 0<p.2) :
    DifferentiableAt ℝ
      (fun q : ℂ × ℝ => cubicSourceResidualFunction (g • cuspCoordinateLift (q.2,q.1))) p := by
  rw [cubicSourceResidualFunction_eq_bessel]
  exact sourceBesselCoefficients.fullFunction_translate_split_differentiableAt
    (3*Real.pi *constantArithmeticResidue) g p hp

lemma cubicSourceResidualFunction_wirtingerBar_cusp_decay (a) (ha : 0<a) :
    ∃C,0≤C ∧ ∀ v hv z,a≤v →
      ‖horizontalWirtingerBar (fun w => cubicSourceResidualFunction (upperPoint w v hv)) z‖≤
        C*Real.exp (-residualCuspDecayRate*v) := by
  rw [cubicSourceResidualFunction_eq_bessel]
  exact sourceBesselCoefficients.fullFunction_wirtingerBar_cusp_decay _ a ha

lemma horizontalPhaseMultiplier_wirtingerZ (freq) :
    1/2 *(horizontalPhaseMultiplier freq 1-
      Complex.I*horizontalPhaseMultiplier freq Complex.I)=2*Real.pi*Complex.I*freq := by
  simp only [horizontalPhaseMultiplier,mul_one,star_mul,Complex.star_def,
    Complex.conj_I]
  ring_nf
  norm_num [Complex.I_sq,Complex.I_pow_three]
  ring

lemma horizontalWirtingerBar_star (f) (z) :
    horizontalWirtingerBar (fun w => star (f w)) z=star (horizontalWirtingerZ f z) := by
  unfold horizontalWirtingerBar horizontalWirtingerZ
  rw [deriv.star,deriv.star]
  simp []

namespace SubexponentialBesselCoefficients

variable (coeff : SubexponentialBesselCoefficients)

variable (constant : ℂ)

lemma fullFunction_wirtingerZ (v) (hv : 0<v) (z) :
    horizontalWirtingerZ (fun w => coeff.fullFunction constant (upperPoint w v hv)) z=
      ∑'h : ActualEisensteinCubic.O, 2*Real.pi*Complex.I*cuspFrequency h *coeff.term h (v,z) := by
  have h1 := (coeff.fullFunction_horizontal_hasDerivAt constant v hv z 1 0).deriv
  have hI := (coeff.fullFunction_horizontal_hasDerivAt constant v hv z Complex.I 0).deriv
  simp only [mul_one,Complex.ofReal_zero,zero_mul,add_zero] at h1 hI
  rw [horizontalWirtingerZ,h1,hI, ←tsum_mul_left,←(coeff.directionalTerm_summable v hv z 1).tsum_sub ((coeff.directionalTerm_summable v hv z Complex.I).mul_left Complex.I),←tsum_mul_left]
  apply tsum_congr
  intro h
  unfold directionalTerm
  grind [horizontalPhaseMultiplier_wirtingerZ]

lemma fullFunction_wirtingerZ_cusp_decay (a) (ha : 0<a) :
    ∃C,0≤C ∧ ∀ v hv z,a≤v →
      ‖horizontalWirtingerZ (fun w => coeff.fullFunction constant (upperPoint w v hv)) z‖≤
        C*Real.exp (-residualCuspDecayRate*v) := by
  obtain ⟨C1,hC1,hbound1⟩ := coeff.directionalSeries_cusp_decay a ha 1
  obtain ⟨CI,hCI,hboundI⟩ := coeff.directionalSeries_cusp_decay a ha Complex.I
  refine ⟨(C1+CI)/2,by positivity,?_⟩
  intro v hv z hav
  have h1 := (coeff.fullFunction_horizontal_hasDerivAt constant v hv z 1 0).deriv
  have hI := (coeff.fullFunction_horizontal_hasDerivAt constant v hv z Complex.I 0).deriv
  simp only [mul_one,Complex.ofReal_zero,zero_mul,add_zero] at h1 hI
  rw [horizontalWirtingerZ,h1,hI,norm_mul, show ‖(1/2:ℂ)‖= 1/2 by norm_num]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ = 1/2 *(‖∑'h : ActualEisensteinCubic.O,coeff.directionalTerm h v z 1‖+
        ‖∑'h : ActualEisensteinCubic.O,coeff.directionalTerm h v z Complex.I‖) := by
      simp
    _ ≤ 1/2 *(C1*Real.exp (-residualCuspDecayRate*v)+CI*Real.exp (-residualCuspDecayRate*v)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (hbound1 v z hav) (hboundI v z hav)
    _ = _ := by ring

end SubexponentialBesselCoefficients

lemma cubicSourceResidualFunction_wirtingerZ_cusp_decay (a) (ha : 0<a) :
    ∃C,0≤C ∧ ∀ v hv z,a≤v →
      ‖horizontalWirtingerZ (fun w => cubicSourceResidualFunction (upperPoint w v hv)) z‖≤
        C*Real.exp (-residualCuspDecayRate*v) := by
  rw [cubicSourceResidualFunction_eq_bessel]
  exact sourceBesselCoefficients.fullFunction_wirtingerZ_cusp_decay _ a ha

def cubicSourceConjugateFunction (w)  := star (cubicSourceResidualFunction w)

lemma cubicSourceConjugateFunction_translate_split_differentiableAt (g : SL(2,ℂ))
    (p : ℂ × ℝ) (hp : 0<p.2) :
    DifferentiableAt ℝ
      (fun q : ℂ × ℝ => cubicSourceConjugateFunction (g • cuspCoordinateLift (q.2,q.1))) p :=
  (cubicSourceResidualFunction_translate_split_differentiableAt g p hp).star

end

open scoped MatrixGroups

lemma horizontalWirtingerBar_translate (f) (a) :
    horizontalWirtingerBar (fun z=>f (z+a)) 0=horizontalWirtingerBar f a := by
  unfold horizontalWirtingerBar
  simp only [zero_add]
  have h1 : (fun t : ℝ=>f ((t:ℂ)+a))= fun t : ℝ=>f (a+t) := by
    funext t
    ring
  have hI : (fun t : ℝ=>f (t*Complex.I+a))= fun t : ℝ=>f (a+t*Complex.I) := by
    funext t
    ring
  grind

lemma cuspDerivative_of_transform (f : HyperbolicSpace→ℂ) (g H : SL(2,ℂ))
    (κ : ℂ) (htransform : ∀w,f (g•w)=κ*f (H•w)) (hc : g 1 0≠0)
    (v : ℝ) (hv : 0<v)
    (hD : DifferentiableAt ℝ
      (fun q : ℂ × ℝ=>f (H•cuspCoordinateLift (q.2,q.1)))
      (-g 1 1/g 1 0,1/(‖g 1 0‖^2*v))) :
    horizontalWirtingerBar (fun z=>f (upperPoint z v hv)) (g 0 0/g 1 0)=
      (κ*(-1/((g 1 0)^2*(v:ℂ)^2)))*
        horizontalWirtingerZ
          (fun z=>f (H•upperPoint z (1/(‖g 1 0‖^2*v)) (by positivity)))
          (-g 1 1/g 1 0) := by
  let FH : ℂ × ℝ→ℂ := fun q=>f (H•cuspCoordinateLift (q.2,q.1))
  let base : ℂ × ℝ := (-g 1 1/g 1 0,1/(‖g 1 0‖^2*v))
  let D := fderiv ℝ FH base
  have hF : HasFDerivAt FH D base := hD.hasFDerivAt
  have he := inverse_cusp_wirtingerBar (g 1 0) (g 1 1) v hc hv
    (fun q=>κ*FH q) (κ • D) (hF.const_mul κ)
  rw [show (fun z=>κ*FH _)= (fun z=>f (upperPoint (z+g 0 0/g 1 0) v hv)) by
      funext z
      have ht := htransform (g⁻¹•upperPoint (z+g 0 0/g 1 0) v hv)
      rw [smul_inv_smul,inverse_cusp_action g hc v hv z] at ht
      change κ*f _=_
      rw [cuspCoordinateLift_positive _ _ (inverseCuspCoordinates_height_pos _ _ _ _ hc hv)]
      exact ht.symm, horizontalWirtingerBar_translate (fun z=>f (upperPoint z v hv)) (g 0 0/g 1 0)] at he
  have hz := horizontalWirtingerZ_eq_fderiv FH D (-g 1 1/g 1 0) (1/(‖g 1 0‖^2*v)) hF
  rw [show (fun z=>FH _)= (fun z=>f _) by
      funext z
      exact congrArg (fun w=>f _) (cuspCoordinateLift_positive _ _ (by positivity))] at hz
  rw [hz, he]
  simp only [_root_.smul_apply,smul_eq_mul]
  ring

