module

public import OAI.NumberTheory.DirichletL.Eisenstein.SourceMellinInversion
public import OAI.NumberTheory.DirichletL.Mellin.VerticalContourShift

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Asymptotics MeasureTheory Finset Complex ShortDraftLatticeCount NumberField UniqueFactorizationMonoid Set

open scoped Classical ContDiff

namespace CompletedGauss

section

open CubicEisenstein

def completedBesselProfile (Ψ) (q)  :=
  radialBesselProfile completedMellinLength (completedMellinCoefficient Ψ) q

section
variable (q : ℝ) (s : ℂ)

def besselMellinFactor  :=
  2 ^(2*s-1)*Complex.Gamma (s+1/3)*Complex.Gamma (s+2/3) /
    (4*Real.pi*q:ℝ) ^(2*s+1)

def inverseBesselMellinFactor  :=
  (4*Real.pi*q:ℝ) ^(2*s+1)* 2 ^(1-2*s)*
    (Complex.Gamma (s+1/3)*Complex.Gamma (s+2/3))⁻¹

end

theorem completedBesselProfile_mellin (Ψ)
    (hΨ : ∀a,‖Ψ a‖≤1) (q) (hq : 0<q) (s) (hs : 3/2<s.re) :
    mellin (completedBesselProfile Ψ q) (2*s)=
      besselMellinFactor q s*completedDirichletSeries Ψ s := by
  let : Countable ActualEisensteinCubic.O :=
    ActualEisensteinCubic.latticeCoordEquiv.injective.countable
  let : Countable (Ideal ActualEisensteinCubic.O) :=
    ConcretePrimeRowBridge.idealGenerator_injective.countable
  have hsum := completedMellinCoefficient_summable Ψ hΨ (s.re-1/2) (by linarith)
  simp only [show -(s.re-1/2)=1/2-s.re by ring] at hsum
  exact radialBesselProfile_mellin completedMellinLength completedMellinLength_pos
    (completedMellinCoefficient Ψ) q hq s (by linarith) hsum

lemma inverseBesselMellinFactor_mul (q) (hq : 0<q) (s)
    (hs : -(1/3)<s.re) :
    inverseBesselMellinFactor q s*besselMellinFactor q s=1 := by
  have hq0 : ((4*Real.pi*q:ℝ):ℂ)^(2*s+1) ≠0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))
  have h1 : Complex.Gamma (s+1/3)≠0 := Complex.Gamma_ne_zero_of_re_pos (by simp;linarith)
  have h2 : Complex.Gamma (s+2/3)≠0 := Complex.Gamma_ne_zero_of_re_pos (by simp;linarith)
  have hp : (2:ℂ)^(1-2*s)*(2:ℂ)^(2*s-1)=1 := by
    rw [←Complex.cpow_add _ _ (by norm_num)]
    simp
  unfold inverseBesselMellinFactor besselMellinFactor
  grind

end

section
variable (F : ℝ→ℂ) (q : ℝ)

def continuedBesselDirichlet (s)  :=
  inverseBesselMellinFactor q s*mellin F (2*s)

theorem continuedBesselDirichlet_strip_bound (hq : 0<q)
    (a b : ℝ) (ha : MellinConvergent F (2*a:ℝ))
    (hb : MellinConvergent F (2*b:ℝ)) :
    ∃C : ℝ,0≤C ∧ ∀s : ℂ,s.re∈Set.Icc a b →
      ‖continuedBesselDirichlet F q s‖≤C*Real.exp (2*Real.pi*|s.im|) := by
  obtain ⟨Ci,hCi,hi⟩ := show ∃C : ℝ,0≤C ∧ ∀s : ℂ,s.re∈Set.Icc a b → ‖inverseBesselMellinFactor q s‖≤C*Real.exp (2*Real.pi*|s.im|) by
      obtain ⟨Cg,hCg,hg⟩ := CubicGammaExponential.inverse_cubic_Gamma_pair_strip_bound a b
      let Ca := (4*Real.pi*q)^(2*a+1)+(4*Real.pi*q)^(2*b+1)
      let Cb := (2:ℝ)^(1-2*b)+(2:ℝ)^(1-2*a)
      have hqpos : 0<4*Real.pi*q := by positivity
      have hCa : 0≤Ca := by positivity
      refine ⟨Ca*Cb*Cg,by positivity,?_⟩
      intro s hs
      simp only [inverseBesselMellinFactor,norm_mul]
      calc
        _≤_ :=
          mul_le_mul (mul_le_mul (by
              rw [Complex.norm_cpow_eq_rpow_re_of_pos hqpos, show (2*s+1).re=2*s.re+1 by simp]
              exact VerticalContourShift.rpow_between_endpoints _ _ _ _ hqpos
                (by grind) (by grind)) (by
              change ‖((2:ℝ):ℂ)^(1-2*s)‖≤Cb
              rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), show (1-2*s).re=1-2*s.re by simp]
              exact VerticalContourShift.rpow_between_endpoints _ _ _ _ (by norm_num)
                (by grind) (by grind)) (norm_nonneg _) hCa) (hg s hs)
            (norm_nonneg _) (mul_nonneg hCa (by positivity))
        _=_ := by ring
  obtain ⟨Cm,hCm,hm⟩ := VerticalContourShift.mellin_uniform_strip_bound F (2*a) (2*b) ha hb
  refine ⟨Ci*Cm,mul_nonneg hCi hCm,?_⟩
  intro s hs
  rw [continuedBesselDirichlet,norm_mul]
  calc
    _≤_ :=
      mul_le_mul (hi s hs) (hm _
            (by simp;grind) (by simp;grind)) (norm_nonneg _) (mul_nonneg hCi (Real.exp_pos _).le)
    _=_ := by ring

end

theorem continuedBesselDirichlet_eq_initial (Ψ)
    (hΨ : ∀a,‖Ψ a‖≤1) (q) (hq : 0<q) (s) (hs : 3/2<s.re) :
    continuedBesselDirichlet (completedBesselProfile Ψ q) q s=
      completedDirichletSeries Ψ s :=
  (show completedDirichletSeries Ψ s= inverseBesselMellinFactor q s*mellin (completedBesselProfile Ψ q) (2*s) by grind [completedBesselProfile_mellin, inverseBesselMellinFactor_mul]).symm

end CompletedGauss

namespace CubicEisenstein

lemma ramifiedSource_horizontal_hasDerivAt (side) (v) (hv:0<v)
    (z direction) (t:ℝ) :
    HasDerivAt (fun x:ℝ => ramifiedSourceFunction (ramifiedCuspRoot side:Eis)
      (upperPoint (z+(x:ℂ)*direction) v hv))
      (∑'h:Eis,(ramifiedBesselCoefficients side).directionalTerm h (v/3)
        (z/3+(t:ℂ)*(direction/3)) (direction/3)) t := by
  rw [show (fun x:ℝ => ramifiedSourceFunction (ramifiedCuspRoot side) (upperPoint (z+x*direction) v hv)) = fun x:ℝ => (ramifiedBesselCoefficients side).series (v/3,z/3+x*(direction/3)) by
      funext x
      rw [ramifiedSource_eq_series]
      congr 2
      ring]
  exact (ramifiedBesselCoefficients side).series_horizontal_hasDerivAt
    (v/3) (by positivity) (z/3) (direction/3) t

lemma ramifiedConjugate_zProfile_isBigO (side) (z) :
    cuspZProfile (fun w => cubicSourceConjugateFunction
      (integralComplexMatrix (lowerCuspMatrix (ramifiedCuspRoot side)) • w)) z
      =O[atTop] fun v => Real.exp (-(residualCuspDecayRate/3)*v) := by
  obtain ⟨C,hC,hb⟩ := show ∃C:ℝ,0≤C ∧ ∀(v:ℝ)(hv:0<v)(z:ℂ),1≤v → ‖horizontalWirtingerBar (fun w => ramifiedSourceFunction (ramifiedCuspRoot side:Eis) (upperPoint w v hv)) z‖ ≤ C*Real.exp (-(residualCuspDecayRate/3)*v) by
      obtain ⟨C1,hC1,h1b⟩ := (ramifiedBesselCoefficients side).directionalSeries_cusp_decay
        (1/3) (by positivity) (1/3)
      obtain ⟨CI,hCI,hIb⟩ := (ramifiedBesselCoefficients side).directionalSeries_cusp_decay
        (1/3) (by positivity) (Complex.I/3)
      refine ⟨(C1+CI)/2,by positivity,?_⟩
      intro v hv z hav
      have h1 := (ramifiedSource_horizontal_hasDerivAt side v hv z 1 0).deriv
      have hI := (ramifiedSource_horizontal_hasDerivAt side v hv z Complex.I 0).deriv
      simp only [mul_one,Complex.ofReal_zero,zero_mul,add_zero] at h1 hI
      have he : -residualCuspDecayRate*(v/3)=-(residualCuspDecayRate/3)*v := by ring
      have hb1 := h1b (v/3) (z/3) (by linarith)
      have hbI := hIb (v/3) (z/3) (by linarith)
      rw [he] at hb1 hbI
      rw [horizontalWirtingerBar,h1,hI,norm_mul, show ‖(1/2:ℂ)‖= 1/2 by norm_num]
      calc
        _ ≤ _ :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ = 1/2 *(‖∑'h:Eis,(ramifiedBesselCoefficients side).directionalTerm h (v/3) (z/3) (1/3)‖+
          ‖∑'h:Eis,(ramifiedBesselCoefficients side).directionalTerm h (v/3) (z/3) (Complex.I/3)‖) := by
            simp
        _ ≤ 1/2 *(C1*Real.exp (-(residualCuspDecayRate/3)*v)+
          CI*Real.exp (-(residualCuspDecayRate/3)*v)) :=
            mul_le_mul_of_nonneg_left (add_le_add hb1 hbI) (by norm_num)
        _ = _ := by ring
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop 1] with v hv
  have hvp:0<v := by positivity
  rw [cuspZProfile_positive _ _ _ hvp,Real.norm_of_nonneg (Real.exp_pos _).le]
  change ‖horizontalWirtingerZ (fun w => star (ramifiedSourceFunction
    (ramifiedCuspRoot side) (upperPoint w v hvp))) z‖ ≤ _
  rw [horizontalWirtingerZ_star,norm_star]
  grind

lemma reflectedCuspProfile_eq_inv_square (A) (Q) (g) (v) :
    reflectedCuspProfile A Q g v=A/ v ^2*g ((Q*v)⁻¹) := by
  unfold reflectedCuspProfile
  rw [Complex.cpow_neg,Complex.cpow_ofNat]
  ring

theorem cusp_mellin_entire_both (f g) (A) (hA:A≠0)
    (Q decayF decayG) (hQ:0<Q) (hdecayF:0<decayF) (hdecayG:0<decayG)
    (hf:ContinuousOn f (Set.Ioi 0)) (hg:ContinuousOn g (Set.Ioi 0))
    (hfbound:f =O[atTop] fun v =>Real.exp (-decayF*v))
    (hgbound:g =O[atTop] fun v =>Real.exp (-decayG*v))
    (hfg:∀v,0<v→f v=reflectedCuspProfile A Q g v) :
    ((∀s,MellinConvergent f s) ∧ Differentiable ℂ (mellin f)) ∧
    (∀s,MellinConvergent g s) ∧ Differentiable ℂ (mellin g) := by
  constructor
  · exact cusp_mellin_entire f g A Q decayF decayG hQ hdecayF hdecayG
      hf hg hfbound hgbound hfg
  · exact cusp_mellin_entire g f (A⁻¹/Q^2) Q decayG decayF hQ hdecayG hdecayF
      hg hf hgbound hfbound (by
          intro v hv
          have he:=hfg (Q*v)⁻¹ (by positivity)
          have harg:(Q*(Q*v)⁻¹)⁻¹=v := by field_simp
          rw [reflectedCuspProfile_eq_inv_square,harg] at he
          rw [reflectedCuspProfile_eq_inv_square,he,Complex.ofReal_inv,Complex.ofReal_mul]
          have hcQ:(Q:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hQ.ne'
          have hcv:(v:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hv.ne'
          field_simp)

end CubicEisenstein

namespace CompletedGauss

section
variable {I J I' J' : Ideal Eis}

theorem squarefree_cube_decomposition_unique
    (hJ:J≠0) (hJ':J'≠0) (hI:Squarefree I) (hI':Squarefree I')
    (h:I*J^3=I'*J'^3) : I=I' ∧ J=J' := by
  have hf:=congrArg normalizedFactors h
  rw [normalizedFactors_mul hI.ne_zero (pow_ne_zero _ hJ),
    normalizedFactors_mul hI'.ne_zero (pow_ne_zero _ hJ'),
    normalizedFactors_pow,normalizedFactors_pow] at hf
  have hc (P:Ideal Eis) :
      (normalizedFactors I).count P=(normalizedFactors I').count P ∧
      (normalizedFactors J).count P=(normalizedFactors J').count P := by
    have he:=congrArg (Multiset.count P) hf
    simp only [Multiset.count_add,Multiset.count_nsmul] at he
    have h1:=Multiset.nodup_iff_count_le_one.mp ((squarefree_iff_nodup_normalizedFactors hI.ne_zero).mp hI) P
    have h2:=Multiset.nodup_iff_count_le_one.mp ((squarefree_iff_nodup_normalizedFactors hI'.ne_zero).mp hI') P
    omega
  constructor
  · calc
      I=_:=(Ideal.prod_normalizedFactors_eq_self hI.ne_zero).symm
      _=_:=congrArg Multiset.prod (Multiset.ext.mpr (fun P=>(hc P).1))
      _=I':=Ideal.prod_normalizedFactors_eq_self hI'.ne_zero
  · calc
      J=_:=(Ideal.prod_normalizedFactors_eq_self hJ).symm
      _=_:=congrArg Multiset.prod (Multiset.ext.mpr (fun P=>(hc P).2))
      _=J':=Ideal.prod_normalizedFactors_eq_self hJ'

theorem primary_squarefree_cube_eq_iff
    (hI:Squarefree I) (hI':Squarefree I')
    (hgI:primaryGenerator I≠0) (hgJ:primaryGenerator J≠0)
    (hgI':primaryGenerator I'≠0) (hgJ':primaryGenerator J'≠0) :
    primaryGenerator I* primaryGenerator J ^3=
      primaryGenerator I'* primaryGenerator J' ^3 ↔ I=I' ∧ J=J' := by
  constructor
  · intro h
    have hleft:primaryGenerator (I*J^3)≠0:=by
      rw [primaryGenerator_mul,CubicEisenstein.primaryGenerator_pow]
      positivity
    have hright:primaryGenerator (I'*J'^3)≠0:=by
      rw [primaryGenerator_mul,CubicEisenstein.primaryGenerator_pow]
      positivity
    exact squarefree_cube_decomposition_unique
      (primaryGenerator_ne_zero_ideal J hgJ) (primaryGenerator_ne_zero_ideal J' hgJ') hI hI' (by
          calc
            I*J^3=Ideal.span {primaryGenerator (I*J^3)}:=(primaryGenerator_spec _ hleft).1.symm
            _=Ideal.span {primaryGenerator (I'*J'^3)}:=by
              apply congrArg (fun z:Eis => (Ideal.span {z}:Ideal Eis))
              simpa only [primaryGenerator_mul,CubicEisenstein.primaryGenerator_pow] using h
            _=I'*J'^3:=(primaryGenerator_spec _ hright).1)
  grind

end

theorem primary_squarefree_cube_injective :
    Function.Injective (fun x:
      {I:Ideal Eis // Squarefree I ∧ primaryGenerator I≠0} ×
      {J:Ideal Eis // primaryGenerator J≠0} =>
        primaryGenerator x.1.val* primaryGenerator x.2.val ^3) := by
  intro x y he
  have h:= (primary_squarefree_cube_eq_iff x.1.property.1 y.1.property.1
    x.1.property.2 x.2.property y.1.property.2 y.2.property).mp he
  grind

section
variable (F : ℝ→ℂ) (q : ℝ)

def besselSmoothingIntegrand (V) (X : ℝ) (s)  :=
  mellin V (s-1/2)* X ^(s-1/2)*continuedBesselDirichlet F q s

theorem besselSmoothingIntegrand_contour_eq (hq : 0<q)
    (hF : ∀s,MellinConvergent F s) (hFe : Differentiable ℂ (mellin F))
    (V) (a b) (ha : 0<a)
    (hVs : Function.support V⊆Set.Icc a b) (hV : ContDiff ℝ ∞ V)
    (X) (hX : 0<X) (lo hi : ℝ) (hlh : lo≤hi)
    (hl : Integrable (fun t : ℝ=>besselSmoothingIntegrand F q V X (lo +t*Complex.I)))
    (hh : Integrable (fun t : ℝ=>besselSmoothingIntegrand F q V X (hi +t*Complex.I))) :
    ∫t : ℝ,besselSmoothingIntegrand F q V X (lo +t*Complex.I) =
      ∫t : ℝ,besselSmoothingIntegrand F q V X (hi +t*Complex.I) := by
  obtain ⟨C,hC,hb⟩ := show ∃C : ℝ,0≤C ∧ ∀s : ℂ,s.re∈Set.Icc lo hi → ‖besselSmoothingIntegrand F q V X s‖≤C*Real.exp (2*Real.pi*|s.im|) by
      obtain ⟨Cd,hCd,hd⟩ := continuedBesselDirichlet_strip_bound F q hq lo hi (hF _) (hF _)
      have hVc (s : ℂ) := CubicReflectionKernel.compact_source_mellin_convergent V a b ha hVs hV s
      obtain ⟨Cv,hCv,hv⟩ := VerticalContourShift.mellin_uniform_strip_bound V (lo-1/2) (hi-1/2)
        (hVc _) (hVc _)
      let Cx : ℝ := X^(lo-1/2)+X^(hi-1/2)
      have hCx : 0≤Cx := by positivity
      refine ⟨Cv*Cx*Cd,mul_nonneg (mul_nonneg hCv hCx) hCd,?_⟩
      intro s hs
      rw [besselSmoothingIntegrand,norm_mul,norm_mul]
      calc
        _≤_ :=
          mul_le_mul (mul_le_mul (hv _
                (by simp;grind) (by simp;grind)) (by
              rw [Complex.norm_cpow_eq_rpow_re_of_pos hX, show (s-1/2).re=s.re-1/2 by simp]
              exact VerticalContourShift.rpow_between_endpoints X (lo-1/2) (hi-1/2) (s.re-1/2) hX
                (by grind) (by grind)) (norm_nonneg _) hCv) (hd s hs)
            (norm_nonneg _) (mul_nonneg hCv hCx)
        _=_ := by ring
  apply VerticalContourShift.integral_eq_of_exponential_strip_growth
    (besselSmoothingIntegrand F q V X) lo hi (2*Real.pi) C hlh (by positivity) hC
  · intro z hz1 hz2
    exact ((((CubicReflectionKernel.compact_source_mellin_differentiable V a b ha hVs hV).comp
            (show Differentiable ℂ (fun s : ℂ=>s-1/2) from by fun_prop)).mul ((show Differentiable ℂ (fun s : ℂ=>s-1/2) from by fun_prop).const_cpow
            (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne')))).mul ((show Differentiable ℂ (inverseBesselMellinFactor q) by
                  have hq0 : ((4*Real.pi*q:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by positivity)
                  have h1 : Differentiable ℂ (fun s : ℂ=>((4*Real.pi*q:ℝ):ℂ)^(2*s+1)) :=
                    (show Differentiable ℂ (fun s : ℂ=>2*s+1) from by fun_prop).const_cpow (Or.inl hq0)
                  have h4 : Differentiable ℂ (fun s : ℂ=>(Complex.Gamma (s+2/3))⁻¹) :=
                    Complex.differentiable_one_div_Gamma.comp (by fun_prop)
                  convert (h1.mul (show Differentiable ℂ (fun s : ℂ=>2^(1-2*s)) by fun_prop)).mul (h4.mul (show Differentiable ℂ (fun s : ℂ=>(Complex.Gamma (s+1/3))⁻¹) from Complex.differentiable_one_div_Gamma.comp (by fun_prop))) using 1
                  ext s
                  simp only [inverseBesselMellinFactor,Pi.mul_apply,mul_inv_rev]).mul (hFe.comp (by fun_prop)))) z
  · exact hl
  · exact hh
  · intro σ hσ t
    simpa  using
      hb (σ+t*Complex.I) (by simpa using hσ)

end

theorem completedT_mellin_shift (Ψ) (hΨ : ∀a,‖Ψ a‖≤1)
    (q) (hq : 0<q)
    (hF : ∀s,MellinConvergent (completedBesselProfile Ψ q) s)
    (hFe : Differentiable ℂ (mellin (completedBesselProfile Ψ q)))
    (W) (a b) (ha : 0<a)
    (hWs : Function.support W⊆Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (X) (hX : 0<X) (lo : ℝ) (hl : lo≤2)
    (hleft : Integrable (fun t : ℝ=>
      besselSmoothingIntegrand (completedBesselProfile Ψ q) q (Vstar W) X (lo +t*Complex.I))) :
    completedT Ψ W X= 1/(2*Real.pi) *∫t : ℝ,
      besselSmoothingIntegrand (completedBesselProfile Ψ q) q (Vstar W) X (lo +t*Complex.I) := by
  have hid (t : ℝ) :
      besselSmoothingIntegrand (completedBesselProfile Ψ q) q (Vstar W) X ((2:ℂ)+t*Complex.I)=
      mellin (Vstar W) ((3/2:ℂ)+t*Complex.I)*(X:ℂ)^((3/2:ℂ)+t*Complex.I)*
        completedDirichletSeries Ψ ((2:ℂ)+t*Complex.I) := by
    rw [besselSmoothingIntegrand,continuedBesselDirichlet_eq_initial Ψ hΨ q hq _ (by norm_num)]
    grind
  have hr : Integrable (fun t : ℝ=>
      besselSmoothingIntegrand (completedBesselProfile Ψ q) q (Vstar W) X ((2:ℂ)+t*Complex.I)) := by
    simp only [hid]
    have hsum := completedMellinCoefficient_summable Ψ hΨ (3/2) (by norm_num)
    have hc := weighted_vertical_series_continuous completedMellinLength completedMellinLength_pos
      (completedMellinCoefficient Ψ) (3/2) hsum
    simpa only [Complex.ofReal_div,Complex.ofReal_ofNat,completedDirichletSeries_initial,
      mul_comm (mellin (Vstar W) _)] using (vertical_power_mul_integrable _ (by
              simpa only [Complex.VerticalIntegrable,Complex.ofReal_div,Complex.ofReal_ofNat] using
                compactMellin_vertical_integrable _ a b ha (Vstar_support W a b hWs)
                  (Vstar_contDiff W a b ha hWs hW) (3/2)) X (3/2) hX).mul_bdd hc.aestronglyMeasurable (Filter.Eventually.of_forall (weighted_vertical_series_norm completedMellinLength completedMellinLength_pos
                        (completedMellinCoefficient Ψ) (3/2) hsum))
  have he := besselSmoothingIntegrand_contour_eq (completedBesselProfile Ψ q) q hq hF hFe
    (Vstar W) a b ha (Vstar_support W a b hWs) (Vstar_contDiff W a b ha hWs hW)
    X hX lo 2 hl hleft hr
  rw [he]
  simpa only [Complex.ofReal_ofNat,hid] using
    by
        let : Countable ActualEisensteinCubic.O := ActualEisensteinCubic.latticeCoordEquiv.injective.countable
        let : Countable (Ideal ActualEisensteinCubic.O) := ConcretePrimeRowBridge.idealGenerator_injective.countable
        have hWc : HasCompactSupport W :=
          HasCompactSupport.of_support_subset_isCompact isCompact_Icc hWs
        rw [show completedT Ψ W X=∑'p : CompletedMellinIndex, completedMellinCoefficient Ψ p*Vstar W (completedMellinLength p/X) by
            calc
              _=_ := by
                symm
                unfold completedT
                apply tsum_subtype_eq_of_support_subset
                  (s:={I:Ideal ActualEisensteinCubic.O|I≠0}) (f:=fun I=>∑'J:Ideal ActualEisensteinCubic.O,summand Ψ W X I J)
                intro I hI hz
                subst I
                exact hI (by simp only [summand_zero_left,tsum_zero])
              _=_ := by
                apply tsum_congr
                intro I
                symm
                apply tsum_subtype_eq_of_support_subset
                  (s:={J:Ideal ActualEisensteinCubic.O|J≠0}) (f:=summand Ψ W X I.1)
                intro J hJ hz
                subst J
                exact hJ (summand_zero_right Ψ W X I.1)
              _=_ := ((summable_of_hasFiniteSupport (completedT_finite_support Ψ W hWc X hX)).comp_injective (show Function.Injective (fun p : CompletedMellinIndex=>(p.1.1,p.2.1)) by
                      intro p q h
                      grind)).tsum_prod.symm
              _=_ := rfl]
        have hd (t : ℝ) : completedDirichletSeries Ψ ((2:ℂ)+t*Complex.I)=
            ∑'p : CompletedMellinIndex,completedMellinCoefficient Ψ p*
              (completedMellinLength p:ℂ)^(-((3/2:ℂ)+t*Complex.I)) := by
          unfold completedDirichletSeries
          ring
        simpa only [hd,Complex.ofReal_div,Complex.ofReal_ofNat] using weightedMellin_inversion completedMellinLength completedMellinLength_pos
              (completedMellinCoefficient Ψ) (3/2)
              (completedMellinCoefficient_summable Ψ hΨ (3/2) (by norm_num))
              (Vstar W) a b ha (Vstar_support W a b hWs) (Vstar_contDiff W a b ha hWs hW) X hX

open CubicEisenstein

section
variable (q d : ℝ)

section
variable (s : ℂ)

def besselReflectionFactor  :=
  (4*Real.pi*q:ℝ) ^(2*s+1)* 2 ^(2-4*s)/
    ((4*Real.pi*d:ℝ):ℂ)^(3-2*s)

lemma besselMellinFactor_reflection :
    inverseBesselMellinFactor q s*besselMellinFactor d (1-s)=
      besselReflectionFactor q d s*CubicReflectionKernel.gammaMultiplier (1/2-s) := by
  have hp : (2:ℂ)^(1-2*s)*(2:ℂ)^(1-2*s)=(2:ℂ)^(2-4*s) := by
    rw [←Complex.cpow_add _ _ (by norm_num)]
    congr 1
    ring
  unfold inverseBesselMellinFactor besselMellinFactor besselReflectionFactor
    CubicReflectionKernel.gammaMultiplier
  rw [show 2*(1-s)-1=1-2*s by ring,
    show 2*(1-s)+1=3-2*s by ring,
    show 1-s+1/3=4/3-s by ring,
    show 1-s+2/3=5/3-s by ring,
    show 7/6 +(1/2-s)=5/3-s by ring,
    show 5/6 +(1/2-s)=4/3-s by ring,
    show 7/6 -(1/2-s)=s+2/3 by ring,
    show 5/6 -(1/2-s)=s+1/3 by ring]
  grind

end

lemma besselReflectionFactor_norm (hq : 0<q) (hd : 0<d) (s) :
    ‖besselReflectionFactor q d s‖=
      (4*Real.pi*q)^(2*s.re+1)* 2 ^(2-4*s.re)/
        (4*Real.pi*d)^(3-2*s.re) := by
  unfold besselReflectionFactor
  rw [norm_div,norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
    show ‖(2:ℂ)^(2-4*s)‖=(2:ℝ)^(2-4*s.re) by
        simpa only [Complex.ofReal_ofNat,show (2-4*s).re=2-4*s.re by simp] using
          Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : 0<(2:ℝ)) (2-4*s),
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  norm_num

end

theorem continuedBesselDirichlet_reflection {α : Type*} [Countable α]
    (F) (r : α→ℝ) (hr : ∀i,0<r i) (a : α→ℂ)
    (q d Q) (hd : 0<d) (hQ : 0<Q) (A)
    (hreflect : ∀v : ℝ,0<v→F v=
      A*((v:ℂ)^(-2:ℂ)*radialBesselProfile r a d ((Q*v)⁻¹)))
    (s) (hs : s.re<4/3)
    (ha : Summable (fun i=>‖a i‖* r i ^(s.re-1/2))) :
    continuedBesselDirichlet F q s=
      A* Q ^(2-2*s)*besselReflectionFactor q d s *
        CubicReflectionKernel.gammaMultiplier (1/2-s)*
        ∑'i,a i* r i ^(s-1/2) := by
  have hm := radialBesselProfile_mellin r hr a d hd (1-s) (by
      simp
      linarith) (by
      convert ha using 1
      funext i
      congr 2
      simp
      ring)
  have hc := show mellin F (2*s)=A*(Q:ℂ)^(2-2*s)*mellin (radialBesselProfile r a d) (2-2*s) by
      rw [←cusp_mellin_reflection (radialBesselProfile r a d) A s Q hQ]
      unfold mellin
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      grind
  rw [show mellin (radialBesselProfile r a d) (2-2*s)= besselMellinFactor d (1-s)* ∑'i,a i*(r i:ℂ)^(s-1/2) by
      calc
        _=mellin (radialBesselProfile r a d) (2*(1-s)) := by ring
        _=_ := by simpa only [besselMellinFactor,show 1/2 -(1-s)=s-1/2 by ring] using hm] at hc
  rw [continuedBesselDirichlet,hc]
  grind [besselMellinFactor_reflection]
