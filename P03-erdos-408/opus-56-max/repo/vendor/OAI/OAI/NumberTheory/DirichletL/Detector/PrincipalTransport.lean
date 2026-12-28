module

public import OAI.NumberTheory.DirichletL.Detector.PrincipalContours
public import OAI.NumberTheory.DirichletL.ContinuationPolynomialContour

public section

namespace OAI

open Complex Set MeasureTheory Filter

open scoped Topology

namespace SevenEighths.ProbePrincipalTransport

open HeckeFamily ProbePhysical ProbeFiniteProductBounds ProbeFiniteProductX PrincipalMellinResidues ProbeMellinBoundary ProbePrincipalContours

local notation "Id" => Ideal ActualEisensteinCubic.O

section
variable (n : ℕ)

lemma gaussianMoment_even (t) : gaussianMoment n (-t)=gaussianMoment n t := by
  simp [gaussianMoment,height]

lemma shifted_gaussian_top (v) :
    Tendsto (fun t => gaussianMoment n (t+v)) atTop (𝓝 0) :=
  (show Tendsto (gaussianMoment n) atTop (𝓝 0) by
      have hb (t : ℝ) : gaussianMoment n t ≤ 2^(n-1)*Continuation.polynomialGaussian n t := by
        unfold gaussianMoment height Continuation.polynomialGaussian
        calc
          _ ≤ _ :=
            mul_le_mul_of_nonneg_right (add_pow_le (by norm_num : (0:ℝ)≤1) (abs_nonneg t) n) (Real.exp_pos _).le
          _ = _ := by ring
      exact squeeze_zero (gaussianMoment_nonneg n) hb
        (by simpa using (Continuation.polynomialGaussian_tendsto n).const_mul (2^(n-1)))).comp (tendsto_atTop_add_const_right _ v tendsto_id)

end

theorem verticalIntegral_eq_of_shifted_gaussian (F) {a c A }
    (n) (v) (hac : a≤c)
    (hF : DifferentiableOn ℂ F {s : ℂ | a≤s.re ∧ s.re≤c})
    (hb : ∀σ∈Icc a c,∀t : ℝ,‖F (σ +t*I)‖≤A*gaussianMoment n (t+v)) :
    verticalIntegral a F=verticalIntegral c F := by
  have hc (σ : ℝ) (hσ : σ∈Icc a c) : Continuous (fun t : ℝ => F ((σ:ℂ)+t*I)) :=
    hF.continuousOn.comp_continuous (by fun_prop) (by intro t; simpa using hσ)
  have hi (σ : ℝ) (hσ : σ∈Icc a c) : Integrable (fun t : ℝ => F ((σ:ℂ)+t*I)) :=
    (((measurePreserving_add_right volume v).integrable_comp_of_integrable (gaussianMoment_integrable n)).const_mul A).mono' (hc σ hσ).aestronglyMeasurable
      (Eventually.of_forall (hb σ hσ))
  have hj (T : ℝ) : ‖∫σ : ℝ in a..c,F ((σ:ℂ)+T*I)‖≤A*gaussianMoment n (T+v)*|c-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    grind
  unfold verticalIntegral
  congr 1
  exact Continuation.vertical_integral_eq_of_horizontal_vanish F hac hF
    (hi a ⟨le_rfl,hac⟩) (hi c ⟨hac,le_rfl⟩) (by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        exact squeeze_zero (fun _ => norm_nonneg _) (fun T => by simpa only [Complex.ofReal_neg] using hj (-T))
          (by simpa using ((show Tendsto (fun t : ℝ => gaussianMoment n (-t+v)) atTop (𝓝 0) by
              convert shifted_gaussian_top n (-v) using 1
              funext t
              rw [←gaussianMoment_even n _]
              congr 1
              ring).const_mul A).mul_const |c-a|)) (by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        exact squeeze_zero (fun _ => norm_nonneg _) hj
          (by simpa using ((shifted_gaussian_top n v).const_mul A).mul_const |c-a|))

theorem principal_box_majorant {ι : Type*} (η : Character) (S)
    (hS : SourceExclusions S) (J : Finset ι) (T)
    (b) (hT : ∀j∈J,∀P∈T j,P.val∉S)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (X Y Z a ξlo : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z)
    (ha : 7/8≤a) (hβ : HeckeZeroSupremum.beta<a) (hξlo : 1/6<ξlo) :
    ∃ A : ℝ,0≤A ∧ ∀σ∈Icc a 3,∀ξ∈Icc ξlo 2,∀p : HeightSpace,
      ‖continuedSourceMultiplier η S hS.prime J T b W0 W1 X Y Z
        ((σ:ℂ)+p.1.1*I) ((3:ℂ)+p.2*I) ((ξ:ℂ)+p.1.2*I)*
        LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+p.1.2*I))*
        LFunction (fixedSourcePrincipal S hS.prime) ((3:ℂ)+p.2*I)‖≤A*jointEnvelope 8 p := by
  obtain ⟨C,hC,hR⟩ := HeckeReciprocalGrowth.polynomial_reciprocal_bound
    (η.excludePrimes S hS.prime) a hβ
  obtain ⟨D,hD,hd⟩ := ProbeRadialMellin.radial_mellin_strip_decay W0 a0 b0 ha0 hW0 ξlo 2
    (by linarith) 10
  obtain ⟨E,hE,he⟩ := CubicReflectionKernel.compact_source_mellin_strip_decay W1 a1 b1 ha1 hW1
    (W1.smooth ⊤) 3 3 10
  let A := arithmeticAmplitude S J T b X Y Z a 3 2 3 C 2 (6*ξlo-1)
  let B := realGaussianBound a 3 ξlo 2*2^8*D*E
  have hA := arithmeticAmplitude_nonneg S hS.prime J T b X Y Z a 3 2 3 C 2 (6*ξlo-1)
    (by norm_num) hC (by norm_num) (by linarith)
  refine ⟨A*B,mul_nonneg hA (by
      dsimp [B]
      have := (realGaussianBound_pos a 3 ξlo 2).le
      positivity),?_⟩
  intro σ hσ ξ hξ p
  rw [←arithmetic_profile_eq_source,norm_mul]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (arithmetic_onLines_bound_of_gaps η S hS J T b hT X Y Z a 3 2 3 σ ξ 3 C
            hX hY hZ ha hσ (by grind) (by norm_num) (by norm_num) 2 (6*ξlo-1)
            (by norm_num) (by linarith) hC hR p (by
                convert pole_distance_vertical 1 3 p.2 using 1
                norm_num) (by
                have h := Complex.abs_re_le_norm (6*(ξ+p.1.2*I)-1)
                simp only [sub_re,mul_re,ofReal_re,ofReal_im,add_re,I_re,I_im,mul_zero,
                  zero_mul,sub_zero,add_zero,one_re] at h
                norm_num only [show (6:ℂ).re=6 by norm_num,show (6:ℂ).im=0 by norm_num,zero_mul,sub_zero] at h
                grind)) (norm_nonneg _)
    _ = _ := by
      simp only [onLines,ofReal_ofNat]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (profile_moment_majorant W0 W1 8 hσ hξ hD.le hE.le (hd ξ hξ)
          (he 3 ⟨le_rfl,le_rfl⟩) p) hA
    _ = _ := by ring

lemma verticalIntegral_swap (F : ℂ → ℂ → ℂ) (a b : ℝ)
    (hi : Integrable (fun q : ℝ×ℝ => F (a +q.1*I) (b +q.2*I)) (volume.prod volume)) :
    verticalIntegral a (fun z => verticalIntegral b (F z))=
      verticalIntegral b (fun w => verticalIntegral a (fun z => F z w)) := by
  simp only [verticalIntegral,integral_const_mul]
  congr 2
  exact integral_integral_swap (f:=fun t u => F _ _) hi

lemma verticalIntegral_triple_reverse (F : ℂ → ℂ → ℂ → ℂ) (a ξ υ : ℝ)
    (hi : Integrable (fun p => F (a +p.1.1*I) (υ +p.2*I)
      (ξ +p.1.2*I)) heightMeasure) :
    verticalIntegral a (fun s => verticalIntegral ξ (fun z => verticalIntegral υ (fun w => F s w z)))=
      verticalIntegral υ (fun w => verticalIntegral ξ (fun z => verticalIntegral a (fun s => F s w z))) := by
  have he := (integral_prod _ hi.integral_prod_left).symm.trans ((integral_prod _ hi).symm.trans ((integral_prod_symm _ hi).trans (by
      apply integral_congr_ae
      filter_upwards [hi.prod_left_ae] with u hu
      exact integral_prod_symm _ hu)))
  simp only [verticalIntegral,integral_const_mul]
  congr 3

lemma verticalIntegral_congr_line (F G) (a)
    (h : ∀t : ℝ,F (a +t*I)=G (a +t*I)) : verticalIntegral a F=verticalIntegral a G := by
  unfold verticalIntegral
  grind

variable {ι : Type*} (η : Character) (S : Finset Id)

section
variable (hS : SourceExclusions S) (J : Finset ι) (T : ι → Finset PrimeIdeal) (b : ι → PrimeIdeal → ℂ) (hT : ∀j∈J,∀P∈T j,P.val∉S) (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1) (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1) (X Y Z a ξ : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z)
include hT a0 b0 a1 b1 ha0 ha1 hW0 hW1 hX hY hZ

theorem continued_triple_x_shift
    (ha : 7/8<a) (ha3 : a≤3) (hβ : HeckeZeroSupremum.beta<a) (hξ : 1/6<ξ) (hξ2 : ξ≤2) :
    let F := fun s w z => continuedSourceMultiplier η S hS.prime J T b W0 W1 X Y Z s w z*
      LFunction (fixedSourcePrincipal S hS.prime) (6*z)*LFunction (fixedSourcePrincipal S hS.prime) w
    verticalIntegral a (fun s => verticalIntegral ξ (fun z => verticalIntegral 3 (fun w => F s w z)))=
      verticalIntegral 3 (fun s => verticalIntegral ξ (fun z => verticalIntegral 3 (fun w => F s w z))) := by
  let F := fun s w z => continuedSourceMultiplier η S hS.prime J T b W0 W1 X Y Z s w z*
    LFunction (fixedSourcePrincipal S hS.prime) (6*z)*LFunction (fixedSourcePrincipal S hS.prime) w
  change verticalIntegral a (fun s => verticalIntegral ξ (fun z => verticalIntegral 3 (fun w => F s w z)))=_
  rw [verticalIntegral_triple_reverse F a ξ 3 (continued_source_joint_integrable η S hS J T b hT W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
        X Y Z a ξ 3 3 hX hY hZ ha.le hβ (by linarith) (by norm_num) (by norm_num) (by linarith) (by norm_num)),verticalIntegral_triple_reverse F 3 ξ 3 (continued_source_joint_integrable η S hS J T b hT W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
        X Y Z 3 ξ 3 3 hX hY hZ (by norm_num) (hβ.trans_le ha3) (by linarith)
        (by norm_num) (by norm_num) (by linarith) (by norm_num))]
  apply verticalIntegral_congr_line
  intro u
  apply verticalIntegral_congr_line
  intro v
  exact show verticalIntegral a (fun s => continuedSourceMultiplier η S hS.prime J T b W0 W1 X Y Z s ((3:ℂ)+u*I) ((ξ:ℂ)+v*I)*LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+v*I))* LFunction (fixedSourcePrincipal S hS.prime) ((3:ℂ)+u*I)) = verticalIntegral 3 (fun s => continuedSourceMultiplier η S hS.prime J T b W0 W1 X Y Z s ((3:ℂ)+u*I) ((ξ:ℂ)+v*I)*LFunction (fixedSourcePrincipal S hS.prime) (6*((ξ:ℂ)+v*I))* LFunction (fixedSourcePrincipal S hS.prime) ((3:ℂ)+u*I)) by
      obtain ⟨A,hA,hb⟩ := principal_box_majorant η S hS J T b hT W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
        X Y Z a ξ hX hY hZ ha.le hβ hξ
      apply verticalIntegral_eq_of_shifted_gaussian _ 8 v ha3
        (((show DifferentiableOn ℂ (fun x => continuedSourceMultiplier η S hS.prime J T b W0 W1 X Y Z x ((3:ℂ)+u*I) ((ξ:ℂ)+v*I)) {x : ℂ | a≤x.re ∧ x.re≤3} by
            have hw : 9/10 ≤ ((3:ℂ)+u*I).re := (by norm_num)
            have hz : 4/25 ≤ ((ξ:ℂ)+v*I).re := (by simpa using by linarith)
            apply (show AnalyticOnNhd ℂ (fun x => continuedSourceMultiplier η S hS.prime J T b W0 W1 X Y Z x ((3:ℂ)+u*I) ((ξ:ℂ)+v*I)) {x : ℂ | max (7/8 : ℝ) HeckeZeroSupremum.beta < x.re} by
                have hn : (Z:ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
                apply DifferentiableOn.analyticOnNhd _ (Complex.isOpen_re_gt _)
                intro x hx
                have hx' : (7/8 : ℝ)<x.re := by grind
                have hβ : HeckeZeroSupremum.beta<x.re := by grind
                have hH := (globalClosedCorrection_analytic_x η S hS.tail ((3:ℂ)+u*I) ((ξ:ℂ)+v*I) hw hz x hx').differentiableAt
                have hB := (slot_analytic_x η S hS.tail J T b hT ((3:ℂ)+u*I) ((ξ:ℂ)+v*I) hw hz x hx').differentiableAt
                have hR := HeckeReciprocal.reciprocal_differentiableAt (η.excludePrimes S hS.prime) hβ
                apply DifferentiableAt.differentiableWithinAt
                unfold continuedSourceMultiplier
                fun_prop (disch := grind)).differentiableOn.mono
            intro x hx
            grind).mul_const _).mul_const _) (A:=A*cauchy v*cauchy u)
      intro σ hσ t
      simpa only [jointEnvelope,Prod.fst,Prod.snd,mul_assoc,mul_left_comm,mul_comm] using hb σ hσ ξ ⟨le_rfl,hξ2⟩ ((t,v),u)

theorem continued_triple_z_shift
    (ha : 7/8≤a) (ha3 : a≤3) (hβ : HeckeZeroSupremum.beta<a) (hξ : 1/6<ξ) (hξ2 : ξ≤2) :
    let F := fun s w z => continuedSourceMultiplier η S hS.prime J T b W0 W1 X Y Z s w z*
      LFunction (fixedSourcePrincipal S hS.prime) (6*z)*LFunction (fixedSourcePrincipal S hS.prime) w
    verticalIntegral a (fun s => verticalIntegral ξ (fun z => verticalIntegral 3 (fun w => F s w z)))=
      verticalIntegral a (fun s => verticalIntegral 2 (fun z => verticalIntegral 3 (fun w => F s w z))) := by
  let F := fun s w z => continuedSourceMultiplier η S hS.prime J T b W0 W1 X Y Z s w z*
    LFunction (fixedSourcePrincipal S hS.prime) (6*z)*LFunction (fixedSourcePrincipal S hS.prime) w
  obtain ⟨Cξ,Kξ,hCξ,hKξ,hξi⟩ := continued_source_slices η S hS J T b hT W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    X Y Z a ξ 3 3 hX hY hZ ha hβ (by linarith) (by norm_num) (by norm_num) (by linarith) (by norm_num) 0
  obtain ⟨C2,K2,hC2,hK2,h2i⟩ := continued_source_slices η S hS J T b hT W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    X Y Z a 2 3 3 hX hY hZ ha hβ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
  apply verticalIntegral_congr_line
  intro t
  rw [verticalIntegral_swap _ ξ 3 ((hξi .s t).1),
    verticalIntegral_swap _ 2 3 ((h2i .s t).1)]
  apply verticalIntegral_congr_line
  intro u
  obtain ⟨A,hA,hb⟩ := principal_box_majorant η S hS J T b hT W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    X Y Z a ξ hX hY hZ ha hβ hξ
  apply verticalIntegral_eq_of_shifted_gaussian _ 8 t hξ2
    ((show DifferentiableOn ℂ (fun z => continuedSourceMultiplier η S hS.prime J T b W0 W1 X Y Z (a+t*I) (3+u*I) z* LFunction (fixedSourcePrincipal S hS.prime) (6*z)*LFunction (fixedSourcePrincipal S hS.prime) (3+u*I)) {z : ℂ | 1/6<z.re} by
        apply (((show DifferentiableOn ℂ (fun z => continuedSourceMultiplier η S hS.prime J T b W0 W1 X Y Z (a+t*I) (3+u*I) z) {z : ℂ | 4/25<z.re} by
            have hM : DifferentiableOn ℂ (mellin (EisensteinSchwartzPoisson.paperRadialFourier W0))
                {z : ℂ | 4/25<z.re} := (ProbeRadialMellin.radial_mellin_differentiable W0).mono
                  (by grind)
            have hH := (combined_slot_analytic_z η S hS.tail J T b hT (a+t*I) (3+u*I) (by simpa using ha) (by norm_num)).differentiableOn
            rw [show continuedSourceMultiplier η S hS.prime J T b W0 W1 X Y Z (a+t*I) (3+u*I) = fun z => Y^(3+u*I -1)*mellin W1 (3+u*I)*HeckeReciprocal.reciprocal (η.excludePrimes S hS.prime) (a+t*I) * X^(1/2-z)*Z^(a+t*I +z-1)*Complex.exp ((a+t*I +z-1)^2)* mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) z* (globalClosedCorrection η S (a+t*I) (3+u*I) z*slotMultiplier η J T b (a+t*I) (3+u*I) z) by
                funext z
                unfold continuedSourceMultiplier
                ring]
            fun_prop (disch := first | assumption | exact Or.inl (by exact_mod_cast hX.ne') | exact Or.inl (by exact_mod_cast hZ.ne'))).mono (by intro z hz; change 4/25 <z.re; change 1/6 <z.re at hz; linarith)).mul ?_).mul_const
        intro z hz
        exact ((LFunction_differentiableAt (fixedSourcePrincipal S hS.prime) (by
            intro he
            have hh := congrArg Complex.re he
            norm_num at hh
            grind) (Or.inl (by
            intro he
            have hh := congrArg Complex.re he
            norm_num at hh
            grind))).comp z
          (differentiableAt_id.const_mul 6)).differentiableWithinAt).mono (by grind)) (A:=A*cauchy u)
  intro ζ hζ v
  calc
    _ ≤ A*(gaussianMoment 8 (t+v)*cauchy v*cauchy u) := hb a ⟨le_rfl,ha3⟩ ζ hζ ((t,v),u)
    _ ≤ A*(gaussianMoment 8 (t+v)*1*cauchy u) := by
      have hgu := gaussianMoment_nonneg 8 (t+v)
      have hcu := cauchy_nonneg u
      gcongr
      exact cauchy_le_one v
    _ = _ := by ring

end

lemma continued_triple_eq_raw
    (hS : ∀P∈S,Prime P) (J : Finset ι) (T : ι → Finset PrimeIdeal)
    (b : ι → PrimeIdeal → ℂ) (W0 W1) (X Y Z a ξ υ) :
    verticalIntegral a (fun s => verticalIntegral ξ (fun z => verticalIntegral υ (fun w =>
      continuedSourceMultiplier η S hS J T b W0 W1 X Y Z s w z*
      LFunction (fixedSourcePrincipal S hS) (6*z)*LFunction (fixedSourcePrincipal S hS) w)))=
    verticalIntegral a (fun s => verticalIntegral ξ (fun z => verticalIntegral υ (fun w =>
      sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS) s
        (globalClosedCorrection η S s) (slotMultiplier η J T b s) w z*
      LFunction (fixedSourcePrincipal S hS) (6*z)*LFunction (fixedSourcePrincipal S hS) w))) := by
  unfold verticalIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne volume 0] with t ht
  simp_rw [continued_source_eq_raw η S hS J T b W0 W1 X Y Z _ _ _ (show (a:ℂ)+t*I≠0 by
      intro h
      exact ht (by simpa using congrArg Complex.im h)) (show (a:ℂ)+t*I≠1 by
      intro h
      exact ht (by simpa using congrArg Complex.im h))]

variable (hS : SourceExclusions S) (J : Finset ι) (T : ι → Finset PrimeIdeal) (b : ι → PrimeIdeal → ℂ) (hT : ∀j∈J,∀P∈T j,P.val∉S) (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1) (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1) (X Y Z a e : ℝ) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z) (ha : 7/8<a) (ha3 : a≤3) (hβ : HeckeZeroSupremum.beta<a) (he : 0<e) (he2 : e≤11/6)
include hT a0 b0 a1 b1 ha0 ha1 hW0 hW1 hX hY hZ ha ha3 hβ he he2

theorem source_initial_placement :
    let K := fun s => sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS.prime) s
      (globalClosedCorrection η S s) (slotMultiplier η J T b s)
    let π := fixedSourcePrincipal S hS.prime
    verticalIntegral 3 (fun s => verticalIntegral 2 (fun z => verticalIntegral 3
      (fun w => K s w z*LFunction π (6*z)*LFunction π w)))=
    verticalIntegral a (fun s => verticalIntegral (1/6+e) (fun z => verticalIntegral 3
      (fun w => K s w z*LFunction π (6*z)*LFunction π w))) := by
  dsimp only
  rw [←continued_triple_eq_raw η S hS.prime J T b W0 W1 X Y Z 3 2 3,
    ←continued_triple_eq_raw η S hS.prime J T b W0 W1 X Y Z a (1/6+e) 3]
  exact (continued_triple_x_shift η S hS J T b hT W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
        X Y Z a 2 hX hY hZ ha ha3 hβ (by norm_num) le_rfl).symm.trans (continued_triple_z_shift η S hS J T b hT W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
        X Y Z a (1/6+e) hX hY hZ ha.le ha3 hβ (by linarith) (by linarith)).symm

theorem source_initial_joint_ordered_at_a :
    let K := fun s => sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS.prime) s
      (globalClosedCorrection η S s) (slotMultiplier η J T b s)
    let π := fixedSourcePrincipal S hS.prime
    let R := HeckeReciprocal.regularizedL π 1
    (1/(2*Real.pi):ℝ) ^3 * ∫p : HeightSpace,
      K (3 +p.1.1*I) (3 +p.2*I) (2 +p.1.2*I)*
        LFunction π (6*(2 +p.1.2*I))*LFunction π (3 +p.2*I) ∂heightMeasure =
    verticalIntegral a (fun s => verticalIntegral (1/6+e) (fun z => verticalIntegral (19/20)
      (fun w => K s w z*LFunction π (6*z)*LFunction π w)))+
    R*verticalIntegral a (fun s => verticalIntegral (33/200) (fun z => K s 1 z*LFunction π (6*z)))+
    R^2/6*verticalIntegral a (fun s => K s 1 (1/6)) := by
  let K := fun s => sourceMultiplier W0 W1 X Y Z (η.excludePrimes S hS.prime) s
    (globalClosedCorrection η S s) (slotMultiplier η J T b s)
  let π := fixedSourcePrincipal S hS.prime
  have hf := (source_joint_fubini η S hS J T b hT W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    X Y Z 3 2 3 3 hX hY hZ (by norm_num) (hβ.trans_le ha3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  exact (show ((1/(2*Real.pi):ℝ):ℂ)^3 * ∫p : HeightSpace, K ((3:ℂ)+p.1.1*I) ((3:ℂ)+p.2*I) ((2:ℂ)+p.1.2*I)* LFunction π (6*((2:ℂ)+p.1.2*I))*LFunction π ((3:ℂ)+p.2*I) ∂heightMeasure = verticalIntegral 3 (fun s => verticalIntegral 2 (fun z => verticalIntegral 3 (fun w => K s w z*LFunction π (6*z)*LFunction π w))) by
      dsimp [K,π]
      simp only [ofReal_ofNat] at hf
      rw [hf]
      simp only [verticalIntegral,integral_const_mul,ofReal_ofNat]
      ring).trans ((source_initial_placement η S hS J T b hT W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
          X Y Z a e hX hY hZ ha ha3 hβ he he2).trans
          (source_ordered_outer η S hS J T b hT W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
            X Y Z a e 3 hX hY hZ ha.le hβ (by norm_num) he))
