module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorFinite

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorProfiles
open scoped Classical ContDiff

def expNeg (x : ℝ) : ℂ := Complex.exp <| -(x : ℂ)
lemma expNeg_smooth : ContDiff ℝ ∞ expNeg := Complex.ofRealCLM.contDiff.neg.cexp

lemma expNeg_hasDerivAt (x : ℝ) : HasDerivAt expNeg (-expNeg x) x := by
  convert! (Complex.ofRealCLM.hasDerivAt (x := x) |>.neg).cexp using 1; simp [expNeg]

lemma iteratedDeriv_expNeg (n : ℕ) :
    iteratedDeriv n expNeg = fun x => (-1 : ℂ)^n*expNeg x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [deriv_const_mul_field, expNeg_hasDerivAt x |>.deriv, pow_succ]
    ring

lemma expNeg_derivative_norm (n : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ n expNeg x‖ = Real.exp (-x) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_expNeg]
  simp [expNeg, norm_pow, Complex.norm_exp]

lemma expNeg_derivative_decay (n i : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (1+x)^n*‖iteratedFDeriv ℝ i expNeg x‖ ≤ (n.factorial : ℝ)*Real.exp 1 := by
  rw [expNeg_derivative_norm]
  have hp := div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n) |>.mp <| Real.pow_div_factorial_le_exp (1+x) (by linarith : 0 ≤ 1+x) n
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le) <| by
      rw [mul_right_comm, ← Real.exp_add, show 1+x+(-x) = 1 by ring]
      ring

section
variable (Ω V T : ℝ → ℂ)

def logSourceFun (A B C y : ℝ) : ℂ :=
  Ω y*(1-V (A*Real.exp y))*expNeg (B*Real.exp y)*T (C*Real.exp y)

lemma logSource_smooth (hΩ : ContDiff ℝ ∞ Ω)
    (hV : ContDiff ℝ ∞ V) (hT : ContDiff ℝ ∞ T) (A B C : ℝ) :
    ContDiff ℝ ∞ <| logSourceFun Ω V T A B C := by
  unfold logSourceFun
  have hE := expNeg_smooth
  fun_prop

lemma logSource_compact (hΩ : HasCompactSupport Ω) (A B C : ℝ) :
    HasCompactSupport <| logSourceFun Ω V T A B C :=
  ((hΩ.mul_right).mul_right).mul_right

def logSource (hΩc : HasCompactSupport Ω)
    (hΩ : ContDiff ℝ ∞ Ω) (hV : ContDiff ℝ ∞ V) (hT : ContDiff ℝ ∞ T)
    (A B C : ℝ) : 𝒮ℂ :=
  logSource_compact Ω V T hΩc A B C |>.toSchwartzMap <| logSource_smooth Ω V T hΩ hV hT A B C

end

theorem scaled_derivatives_of_decay (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F)
    (L : ℝ) (hL : 0 ≤ L) (K : ℕ) (CF : ℝ) (hCF : 0 ≤ CF)
    (hdecay : ∀ i ≤ K, ∀ u : ℝ, 0 ≤ u →
      (1+u)^K*‖iteratedFDeriv ℝ i F u‖ ≤ CF) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → ∀ j ≤ K, ∀ y : ℝ, |y| ≤ L →
      ‖iteratedFDeriv ℝ j (fun z => F <| R*Real.exp z) y‖ ≤ C := by
  let m := Real.exp <| -L
  let H := Real.exp L
  let S := ∑ j ∈ Finset.range <| K+1, (j.factorial : ℝ)*CF*(H^2)^j
  have hm : 0 < m := Real.exp_pos _
  have hH : 1 ≤ H := Real.one_le_exp_iff.mpr hL
  have hS : 0 ≤ S := by dsimp [S]; positivity
  refine ⟨S/m^K,by positivity,?_⟩
  intro R hR j hj y hy
  have hh := FourierBridge.coupled_factor_uniform_derivative F R 1 y m H CF 0 K j hF
    hR hm (Real.exp_le_one_iff.mpr <| by linarith) hH (by simpa using hH)
    (Real.exp_le_exp.mpr <| by simpa using abs_le.mp hy |>.1)
    (Real.exp_le_exp.mpr <| by simpa using abs_le.mp hy |>.2)
    hj hCF <| by simpa using hdecay
  simp only [zero_add, pow_zero, mul_one, one_mul] at hh
  have hs : (j.factorial : ℝ)*CF*(H^2)^j ≤ S := by
    dsimp only [S]
    apply Finset.single_le_sum (s := Finset.range <| K+1)
      (f := fun i => (i.factorial : ℝ)*CF*(H^2)^i) (a := j)
    · intro i hi; positivity
    · exact Finset.mem_range.mpr <| by omega
  exact le_div_iff₀ (pow_pos hm K) |>.mpr <| by simpa [mul_comm] using hh.trans hs

section
variable (F : 𝒮ℂ) (L : ℝ) (hL : 0 ≤ L) (K : ℕ)
include hL

theorem scaled_schwartz_derivatives :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → ∀ j ≤ K, ∀ y : ℝ, |y| ≤ L →
      ‖iteratedFDeriv ℝ j (fun z => F <| R*Real.exp z) y‖ ≤ C := by
  apply scaled_derivatives_of_decay F (F.smooth ⊤) L hL K
    (FourierBridge.schwartzDerivativeDecayConstant F K K)
    <| FourierBridge.schwartzDerivativeDecayConstant_nonneg F K K
  intro i hi u hu
  simpa using FourierBridge.schwartz_derivative_decay_finite F 0 K K i u le_rfl hi hu

theorem scaled_expNeg_derivatives :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → ∀ j ≤ K, ∀ y : ℝ, |y| ≤ L →
      ‖iteratedFDeriv ℝ j (fun z => expNeg <| R*Real.exp z) y‖ ≤ C := by
  apply scaled_derivatives_of_decay expNeg expNeg_smooth L hL K
    ((K.factorial : ℝ)*Real.exp 1) <| by positivity
  intro i hi u hu
  exact expNeg_derivative_decay K i u hu

end

lemma const_one_derivative_norm (j : ℕ) (y : ℝ) :
    ‖iteratedFDeriv ℝ j (fun _ : ℝ => (1 : ℂ)) y‖ ≤ 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const]
  split_ifs <;> simp

lemma complement_derivative_bound (F : ℝ → ℂ) (hF : ContDiff ℝ ∞ F)
    (C : ℝ) (j : ℕ) (y : ℝ) (hbound : ‖iteratedFDeriv ℝ j F y‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (1-F ·) y‖ ≤ 1+C := by
  change ‖iteratedFDeriv ℝ j ((fun _ : ℝ => (1 : ℂ)) - F) y‖ ≤ _
  rw [iteratedFDeriv_sub contDiff_const <| hF.of_le <| by simp]
  exact norm_sub_le _ _ |>.trans <| add_le_add (const_one_derivative_norm j y) hbound

lemma product_derivative_bound (F G : ℝ → ℂ) (hF : ContDiff ℝ ∞ F)
    (hG : ContDiff ℝ ∞ G) (CF CG : ℝ) (hCF : 0 ≤ CF) (hCG : 0 ≤ CG)
    (K j : ℕ) (hj : j ≤ K) (y : ℝ)
    (hFb : ∀ i ≤ K, ‖iteratedFDeriv ℝ i F y‖ ≤ CF)
    (hGb : ∀ i ≤ K, ‖iteratedFDeriv ℝ i G y‖ ≤ CG) :
    ‖iteratedFDeriv ℝ j (fun z => F z*G z) y‖ ≤ (2 : ℝ)^K*CF*CG := by
  apply norm_iteratedFDeriv_mul_le hF hG y (n := j) (by simp) |>.trans
  calc
    _ ≤ ∑ i ∈ Finset.range <| j+1, (j.choose i : ℝ)*CF*CG := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ j := by simpa using Nat.le_of_lt_succ <| Finset.mem_range.mp hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hFb i <| hi'.trans hj) <| by positivity)
        (hGb (j-i) <| Nat.sub_le j i |>.trans hj) (norm_nonneg _) <| by positivity
    _ ≤ _ :=
      le_of_eq_of_le (by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j) <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hCF) hCG

lemma logSource_support (Ω V T : ℝ → ℂ) (A B C : ℝ) :
    tsupport (logSourceFun Ω V T A B C) ⊆ tsupport Ω :=
  tsupport_mul_subset_left.trans <| tsupport_mul_subset_left.trans tsupport_mul_subset_left

variable (Ω : ℝ → ℂ) (V T : 𝒮ℂ) (hΩc : HasCompactSupport Ω) (hΩ : ContDiff ℝ ∞ Ω)
  (L : ℝ) (hL : 0 ≤ L)
include hΩc hΩ hL

theorem logSource_window_derivatives (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B D : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ D →
      ∀ j ≤ K, ∀ y : ℝ, |y| ≤ L →
      ‖iteratedFDeriv ℝ j (logSourceFun Ω V T A B D) y‖ ≤ C := by
  obtain ⟨CΩ,hCΩ,hbΩ⟩ := hΩc.exists_bound_iteratedFDeriv hΩ K
  obtain ⟨CV,hCV,hbV⟩ := scaled_schwartz_derivatives V L hL K
  obtain ⟨CT,hCT,hbT⟩ := scaled_schwartz_derivatives T L hL K
  obtain ⟨CE,hCE,hbE⟩ := scaled_expNeg_derivatives L hL K
  let P := (2 : ℝ)^K
  refine ⟨P*(P*(P*CΩ*(1+CV))*CE)*CT,by positivity,?_⟩
  intro A B D hA hB hD j hj y hy
  let v := fun z => V <| A*Real.exp z
  let e := fun z => expNeg <| B*Real.exp z
  let t := fun z => T <| D*Real.exp z
  have hv : ContDiff ℝ ∞ v := V.smooth ⊤ |>.comp <| by fun_prop
  have he : ContDiff ℝ ∞ e := expNeg_smooth.comp <| by fun_prop
  have hcv : ContDiff ℝ ∞ (1-v ·) := contDiff_const.sub hv
  have hcomp (i : ℕ) (hi : i ≤ K) :=
    complement_derivative_bound v hv CV i y <| hbV A hA i hi y hy
  have hfirst (i : ℕ) (hi : i ≤ K) :=
    product_derivative_bound Ω _ hΩ hcv CΩ (1+CV) hCΩ (by positivity) K i hi y
      (fun q hq => hbΩ q hq y) hcomp
  have hsecond (i : ℕ) (hi : i ≤ K) :=
    product_derivative_bound _ e (hΩ.mul hcv) he _ CE (by positivity) hCE
      K i hi y hfirst fun q hq => hbE B hB q hq y hy
  exact product_derivative_bound _ t (hΩ.mul hcv |>.mul he) (T.smooth ⊤ |>.comp <| by fun_prop) _ CT
    (by positivity) hCT K j hj y hsecond fun q hq => hbT D hD q hq y hy

theorem logSource_uniform_seminorm (hwindow : tsupport Ω ⊆ Set.Icc (-L) L) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B D : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ D →
      ∀ k j : ℕ, j ≤ K →
      SchwartzMap.seminorm ℝ k j (logSource Ω V T hΩc hΩ (V.smooth ⊤) (T.smooth ⊤) A B D)
        ≤ L^k*C := by
  obtain ⟨C,hC,hb⟩ := logSource_window_derivatives Ω V T hΩc hΩ L hL K
  refine ⟨C,hC,?_⟩
  intro A B D hA hB hD k j hj
  apply SchwartzMap.seminorm_le_bound' ℝ k j _ <| by positivity
  intro y
  change ‖y‖^k*‖iteratedDeriv j (logSourceFun Ω V T A B D) y‖ ≤ L^k*C
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  by_cases hz : ‖iteratedFDeriv ℝ j (logSourceFun Ω V T A B D) y‖ = 0
  · rw [hz, mul_zero]; positivity
  have hy := abs_le.mpr <| hwindow <| logSource_support Ω V T A B D
    <| support_iteratedFDeriv_subset j <| by simpa [Function.mem_support] using hz
  bound

end OAI.SevenEighths.HeckeDetectorProfiles

namespace OAI.SevenEighths.HeckeDetectorFourier
open MeasureTheory
open scoped Classical ContDiff FourierTransform
open HeckeDetectorProfiles

theorem uniform_fourier_moment (Ω : ℝ → ℂ) (V T : 𝒮ℂ)
    (hΩc : HasCompactSupport Ω) (hΩ : ContDiff ℝ ∞ Ω)
    (L : ℝ) (hL : 0 ≤ L) (hwindow : tsupport Ω ⊆ Set.Icc (-L) L) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B D : ℝ, 0 ≤ A → 0 ≤ B → 0 ≤ D →
      (∫ t : ℝ, (1+‖t‖)^J *
        ‖(𝓕 <| logSource Ω V T hΩc hΩ (V.smooth ⊤) (T.smooth ⊤) A B D) t‖) ≤ C := by
  let p := (volume : Measure ℝ).integrablePower
  obtain ⟨C,hC,hb⟩ := logSource_uniform_seminorm Ω V T hΩc hΩ L hL hwindow <| J+p
  let C' := (1+L^p)*C
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  refine ⟨(2 : ℝ)^J*(FourierBridge.coefficientMomentBound 0 C'+
    FourierBridge.coefficientMomentBound J C'),?_,?_⟩
  · exact mul_nonneg (by positivity) <| add_nonneg
      (FourierBridge.coefficientMomentBound_nonneg 0 C' hC')
      <| FourierBridge.coefficientMomentBound_nonneg J C' hC'
  intro A B D hA hB hD
  have hh := FourierBridge.uniform_fourier_one_plus_moment
    (logSource Ω V T hΩc hΩ (V.smooth ⊤) (T.smooth ⊤) A B D) J 1 C'
    (by norm_num) hC' <| by
      intro i hi
      have h0 := hb A B D hA hB hD 0 i hi
      have hp := hb A B D hA hB hD p i hi
      linarith
  simpa using hh

theorem schwartz_weighted_tail (g : 𝒮ℂ) (J N : ℕ)
    (R : ℝ) (hR : 0 < R) :
    R^N*(∫ t : ℝ in {t | R < ‖t‖}, (1+‖t‖)^J*‖𝓕 g t‖) ≤
      ∫ t : ℝ, (1+‖t‖)^(J+N)*‖𝓕 g t‖ := by
  have hiJ := AnalyticBridge.schwartz_fourier_one_plus_integrable g J
  have hiN := AnalyticBridge.schwartz_fourier_one_plus_integrable g <| J+N
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hiJ.const_mul _).integrableOn hiN.integrableOn (measurableSet_lt measurable_const continuous_norm.measurable) ?_ |>.trans
    <| setIntegral_le_integral hiN <| Filter.Eventually.of_forall <| by intro t; positivity
  intro t ht
  have hp : R^N ≤ (1+‖t‖)^N := pow_le_pow_left₀ hR.le (by grind) N
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right hp <| by positivity) <| by ring

section
variable {α : Type*} (S : Finset α) (a : α → ℂ) (x : α → ℝ)

def phasePolynomial (t : ℝ) : ℂ :=
  ∑ i ∈ S, a i*FourierBridge.logPhase t (x i)

lemma phasePolynomial_continuous :
    Continuous <| phasePolynomial S a x := by
  apply continuous_finsetSum
  intro i hi
  exact continuous_const.mul <| FourierBridge.logPhase_continuous_left _

lemma phasePolynomial_norm (t : ℝ) :
    ‖phasePolynomial S a x t‖ ≤ ∑ i ∈ S, ‖a i‖ := le_of_le_of_eq (norm_sum_le _ _) <| by simp only [norm_mul, FourierBridge.logPhase_norm, mul_one]

end

lemma separated_pair_integrable {α β : Type*} (S : Finset α) (T : Finset β)
    (a : α → ℂ) (b : β → ℂ) (x : α → ℝ) (y : β → ℝ) (g : 𝒮ℂ) :
    Integrable fun t => 𝓕 g t*phasePolynomial S a x t*phasePolynomial T b y t := by
  have hmeas : AEStronglyMeasurable (fun t => phasePolynomial S a x t*phasePolynomial T b y t) volume :=
    phasePolynomial_continuous S a x |>.mul
    (phasePolynomial_continuous T b y) |>.aestronglyMeasurable
  simpa only [mul_assoc] using (𝓕 g |>.integrable.mul_bdd hmeas <| Filter.Eventually.of_forall fun t =>
    norm_mul _ _ |>.le.trans <| mul_le_mul (phasePolynomial_norm S a x t)
      (phasePolynomial_norm T b y t) (norm_nonneg _) <| Finset.sum_nonneg fun i hi => norm_nonneg _)

lemma schwartz_product_inversion (g : 𝒮ℂ) (x y : ℝ) :
    g (x+y) = ∫ t : ℝ,
      𝓕 g t*FourierBridge.logPhase t x*FourierBridge.logPhase t y := by
  rw [FourierBridge.schwartz_log_inversion g <| x+y]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [show Complex.exp (↑(2*Real.pi*inner ℝ t (x+y))*Complex.I) =
      FourierBridge.logPhase t x*FourierBridge.logPhase t y by
    rw [← FourierBridge.logPhase_add]
    simp only [FourierBridge.logPhase, RCLike.inner_apply, conj_trivial]
    congr 2
    ring_nf]
  ring

theorem finite_pair_separation {α β : Type*} (S : Finset α) (T : Finset β)
    (a : α → ℂ) (b : β → ℂ) (x : α → ℝ) (y : β → ℝ) (g : 𝒮ℂ) :
    (∑ i ∈ S, ∑ j ∈ T, a i*b j*g (x i+y j)) =
      ∫ t : ℝ, 𝓕 g t*phasePolynomial S a x t*phasePolynomial T b y t := by
  have hterm (i : α) (j : β) : Integrable fun t : ℝ =>
      𝓕 g t*(a i*FourierBridge.logPhase t (x i))*(b j*FourierBridge.logPhase t (y j)) := by
    simpa only [phasePolynomial, Finset.sum_singleton] using
      separated_pair_integrable {i} {j} a b x y g
  have hsum (t : ℝ) : 𝓕 g t*phasePolynomial S a x t*phasePolynomial T b y t =
      ∑ i ∈ S, ∑ j ∈ T,
        𝓕 g t*(a i*FourierBridge.logPhase t (x i))*(b j*FourierBridge.logPhase t (y j)) := by
    simp only [phasePolynomial, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  simp_rw [hsum]
  rw [integral_finsetSum S fun i hi => integrable_finsetSum T fun j hj => hterm i j]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum T fun j hj => hterm i j]
  apply Finset.sum_congr rfl
  intro j hj
  rw [schwartz_product_inversion g (x i) <| y j, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  ring

open HeckeFamily

def inverseCoefficient (χ : Character) (V W : ℝ → ℂ) (Dstar D : ℝ) (s : ℂ) (I : Ideal O) : ℂ :=
  (UniqueFactorizationMonoid.moebius I : ℂ)*IdealEuler.weighted (idealCoeff χ) s I*
    V (𝒩 I/Dstar)*W (𝒩 I/D)

def plainCoefficient (χ : Character) (W : ℝ → ℂ) (N : ℝ) (s : ℂ) (I : Ideal O) : ℂ :=
  IdealEuler.weighted (idealCoeff χ) s I*W (𝒩 I/N)

lemma scaled_exp_log_product (x y D N R : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hD : 0 < D) (hN : 0 < N) :
    D*N/R*Real.exp (Real.log (x/D)+Real.log (y/N)) = x*y/R := by
  rw [Real.exp_add, Real.exp_log <| div_pos hx hD, Real.exp_log <| div_pos hy hN]
  field_simp

theorem actual_pair_profile (χ : Character) (Ω V T W₁ W₂ : ℝ → ℂ)
    (Dstar D N Y U : ℝ) (hD : 0 < D) (hN : 0 < N) (s : ℂ)
    (I J : Ideal O) (hI : I ≠ 0) (hJ : J ≠ 0)
    (hΩ : W₁ (𝒩 I/D) ≠ 0 → W₂ (𝒩 J/N) ≠ 0 →
      Ω (Real.log (𝒩 I/D)+Real.log (𝒩 J/N)) = 1) :
    HeckeDetectorPartition.pairCoefficient χ V T Dstar Y U s (I,J)*
      W₁ (𝒩 I/D)*W₂ (𝒩 J/N) =
      inverseCoefficient χ V W₁ Dstar D s I*plainCoefficient χ W₂ N s J*
        logSourceFun Ω V T (2*D*N/Dstar) (D*N/Y) (D*N/U)
          (Real.log (𝒩 I/D)+Real.log (𝒩 J/N)) := by
  by_cases hW₁ : W₁ (𝒩 I/D) = 0
  · simp [hW₁, inverseCoefficient]
  by_cases hW₂ : W₂ (𝒩 J/N) = 0
  · simp [hW₂, plainCoefficient]
  have hx : 0 < 𝒩 I := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  have hscale (R : ℝ) := scaled_exp_log_product (Ideal.absNorm I) (Ideal.absNorm J) D N R hx (by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hJ) hD hN
  have htwo : 2*D*N/Dstar*Real.exp
      (Real.log (𝒩 I/D)+Real.log (𝒩 J/N)) =
        2*(𝒩 I*𝒩 J)/Dstar := by
    trans 2*(D*N/Dstar*Real.exp
        (Real.log (𝒩 I/D)+Real.log (𝒩 J/N)))
    · ring
    · rw [hscale]; ring
  unfold HeckeDetectorPartition.pairCoefficient inverseCoefficient plainCoefficient logSourceFun
  rw [hΩ hW₁ hW₂, one_mul, htwo, hscale Y, hscale U, map_mul]
  simp only [map_mul, Nat.cast_mul, expNeg]
  push_cast
  ring_nf

lemma frequency_interval_compl (R : ℝ) :
    (Set.Icc (-R) R)ᶜ = {t : ℝ | R < ‖t‖} := by
  ext t
  simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, Real.norm_eq_abs,
    ← abs_le, not_le]

private lemma exists_interval_norm_product (f h : ℝ → ℂ) (hf : Continuous f)
    (hh : Integrable h) (hprod : Integrable fun u => h u * f u)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ t : ℝ, ‖t‖ ≤ R ∧
      ‖∫ u : ℝ in Set.Icc (-R) R, h u * f u‖ ≤ (∫ u : ℝ, ‖h u‖) * ‖f t‖ := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (-R) R).Nonempty from ⟨0, by constructor <;> linarith⟩)
    hf.norm.continuousOn
  refine ⟨t, by simpa only [Real.norm_eq_abs, abs_le, Set.mem_Icc] using ht, ?_⟩
  have hb : Integrable (‖h ·‖ * ‖f t‖) := hh.norm.mul_const _
  calc
    _ ≤ _ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, ‖h u‖ * ‖f t‖ :=
      le_trans (by
      apply setIntegral_mono_on hprod.norm.integrableOn hb.integrableOn measurableSet_Icc
      intro u hu
      rw [norm_mul]
      bound) <| setIntegral_le_integral hb <| Filter.Eventually.of_forall <| by intro u; positivity
    _ = _ := integral_mul_const _ _

theorem exists_interval_frequency {α β : Type*} (S : Finset α) (T : Finset β)
    (a : α → ℂ) (b : β → ℂ) (x : α → ℝ) (y : β → ℝ)
    (g : 𝒮ℂ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ t : ℝ, ‖t‖ ≤ R ∧
      ‖∫ u : ℝ in Set.Icc (-R) R,
        𝓕 g u*phasePolynomial S a x u*phasePolynomial T b y u‖ ≤
        (∫ u : ℝ, ‖𝓕 g u‖)*
          ‖phasePolynomial S a x t*phasePolynomial T b y t‖ := by
  have hf :=
    phasePolynomial_continuous S a x |>.mul <| phasePolynomial_continuous T b y
  obtain ⟨t, ht, hb⟩ := exists_interval_norm_product
    (fun u => phasePolynomial S a x u * phasePolynomial T b y u)
    (𝓕 g ·) hf (𝓕 g).integrable (by
      simpa only [mul_assoc] using separated_pair_integrable S T a b x y g) R hR
  exact ⟨t, ht, by simpa only [mul_assoc] using hb⟩

private theorem integral_sub_interval_norm_le (f w : ℝ → ℂ) (E R : ℝ)
    (hf : Integrable f) (hw : Integrable w)
    (hbound : ∀ u, ‖f u‖ ≤ E * ‖w u‖) :
    ‖(∫ u : ℝ, f u) - (∫ u : ℝ in Set.Icc (-R) R, f u)‖ ≤
      E * (∫ u : ℝ in {u | R < ‖u‖}, ‖w u‖) := by
  have heq : (∫ u : ℝ, f u) - (∫ u : ℝ in Set.Icc (-R) R, f u) =
      ∫ u : ℝ in {u | R < ‖u‖}, f u := by
    rw [← integral_add_compl (s := Set.Icc (-R) R) measurableSet_Icc hf, frequency_interval_compl]
    abel
  rw [heq]
  exact le_trans
    (norm_integral_le_integral_norm _)
    <| le_of_le_of_eq (setIntegral_mono_on hf.norm.integrableOn (hw.norm.const_mul E).integrableOn (measurableSet_lt measurable_const continuous_norm.measurable)
        fun u _ => hbound u) <| integral_const_mul _ _

private theorem separated_pair_norm_le {α β : Type*} (S : Finset α) (T : Finset β)
    (a : α → ℂ) (b : β → ℂ) (x : α → ℝ) (y : β → ℝ) (z : ℂ) (u : ℝ) :
    ‖z * phasePolynomial S a x u * phasePolynomial T b y u‖ ≤
      (∑ i ∈ S, ‖a i‖) * (∑ j ∈ T, ‖b j‖) * ‖z‖ := by
  rw [mul_assoc, norm_mul, norm_mul, mul_comm ‖z‖]
  apply mul_le_mul_of_nonneg_right _ <| norm_nonneg z
  exact mul_le_mul (phasePolynomial_norm S a x u) (phasePolynomial_norm T b y u)
    (norm_nonneg _) <| Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem schwartz_tail_le (g : 𝒮ℂ) (R : ℝ)
    (hR : 0 < R) (N : ℕ) :
    (∫ u : ℝ in {u | R < ‖u‖}, ‖𝓕 g u‖) ≤
      (∫ u : ℝ, (1+‖u‖)^N * ‖𝓕 g u‖) / R^N := by
  apply le_div_iff₀ (pow_pos hR N) |>.mpr
  simpa only [pow_zero, one_mul, Nat.zero_add, mul_comm] using
    schwartz_weighted_tail g 0 N R hR

variable {α β : Type*} (S : Finset α) (T : Finset β) (a : α → ℂ) (b : β → ℂ) (x : α → ℝ)
  (y : β → ℝ)

private theorem separated_pair_tail_of_bound (w : ℝ → ℂ) (R M : ℝ) (N : ℕ)
    (hi : Integrable fun u => w u * phasePolynomial S a x u * phasePolynomial T b y u)
    (hw : Integrable w) (hbound : (∫ u : ℝ in {u | R < ‖u‖}, ‖w u‖) ≤ M / R^N) :
    ‖(∫ u : ℝ, w u * phasePolynomial S a x u * phasePolynomial T b y u) -
      (∫ u : ℝ in Set.Icc (-R) R,
        w u * phasePolynomial S a x u * phasePolynomial T b y u)‖ ≤
      (∑ i ∈ S, ‖a i‖) * (∑ j ∈ T, ‖b j‖) / R^N * M := by
  let E := (∑ i ∈ S, ‖a i‖) * (∑ j ∈ T, ‖b j‖)
  have hE : 0 ≤ E := mul_nonneg
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    <| Finset.sum_nonneg fun _ _ => norm_nonneg _
  exact le_trans (integral_sub_interval_norm_le
      (fun u => w u * phasePolynomial S a x u * phasePolynomial T b y u)
      w E R hi hw fun u => separated_pair_norm_le S T a b x y (w u) u) <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hbound hE) <| by rw [div_mul_eq_mul_div, mul_div_assoc]

variable (g : 𝒮ℂ) (R : ℝ) (hR : 0 < R) (N : ℕ)
include hR

theorem separated_pair_tail :
    ‖(∫ u : ℝ, 𝓕 g u*phasePolynomial S a x u*phasePolynomial T b y u) -
      (∫ u : ℝ in Set.Icc (-R) R,
        𝓕 g u*phasePolynomial S a x u*phasePolynomial T b y u)‖ ≤
      (∑ i ∈ S, ‖a i‖)*(∑ j ∈ T, ‖b j‖)/R^N *
        (∫ u : ℝ, (1+‖u‖)^N*‖𝓕 g u‖) := separated_pair_tail_of_bound S T a b x y (𝓕 g : 𝒮ℂ)
    R (∫ u : ℝ, (1+‖u‖)^N * ‖𝓕 g u‖) N
    (separated_pair_integrable S T a b x y g) (𝓕 g).integrable
    <| schwartz_tail_le g R hR N

theorem exists_bounded_frequency :
    ∃ t : ℝ, ‖t‖ ≤ R ∧
      ‖∑ i ∈ S, ∑ j ∈ T, a i*b j*g (x i+y j)‖ ≤
      (∑ i ∈ S, ‖a i‖)*(∑ j ∈ T, ‖b j‖)/R^N *
        (∫ u : ℝ, (1+‖u‖)^N*‖𝓕 g u‖) +
      (∫ u : ℝ, ‖𝓕 g u‖)*
        ‖phasePolynomial S a x t*phasePolynomial T b y t‖ := by
  obtain ⟨t,ht,hb⟩ := exists_interval_frequency S T a b x y g R hR.le
  refine ⟨t,ht,?_⟩
  rw [finite_pair_separation]
  exact norm_le_norm_sub_add _ _ |>.trans <| add_le_add (separated_pair_tail S T a b x y g R hR N) hb

end OAI.SevenEighths.HeckeDetectorFourier

namespace OAI.SevenEighths.HeckeDetectorCoefficientBounds
open scoped Classical
open HeckeFamily HeckeDetectorFourier HeckeDetectorTail ConcretePrimeRowBridge

lemma annular_norm_le_two (V : ℝ → ℂ) (hV : ∀ x, ‖V x‖ ≤ 1) (x : ℝ) :
    ‖DyadicTransfer.annularCutoff V x‖ ≤ 2 := norm_sub_le _ _ |>.trans <| by linarith [hV x,hV (2*x)]

section
variable (χ : Character) (V : ℝ → ℂ) (hV : ∀ x, ‖V x‖ ≤ 1) (Dstar D : ℝ) (N : ℝ) (s : ℂ)
  (hs : 0 ≤ s.re) (I : HeckeIdeal)
include hV hs

lemma inverseCoefficient_norm_le_two :
    ‖inverseCoefficient χ V (DyadicTransfer.annularCutoff V) Dstar D s I‖ ≤ 2 := by
  simp only [inverseCoefficient,norm_mul]
  calc
    _ ≤ (1 : ℝ)*1*1*2 := by
      gcongr
      · exact CubicEisenstein.norm_ideal_moebius_le_one I
      · exact weighted_norm_le_one χ s hs I
      · exact hV _
      · exact annular_norm_le_two V hV _
    _ = _ := by norm_num

lemma plainCoefficient_norm_le_two :
    ‖plainCoefficient χ (DyadicTransfer.annularCutoff V) N s I‖ ≤ 2 := by
  simp only [plainCoefficient,norm_mul]
  exact le_of_le_of_eq (mul_le_mul (weighted_norm_le_one χ s hs I)
      (annular_norm_le_two V hV _) (norm_nonneg _) <| by norm_num) <| by norm_num

end

def expandedSet (U : ℝ) : HeckeIdeals := idealsUpTo ⌈16*U^21⌉₊

lemma expandedSet_count (U : ℝ) (hU : 1 ≤ U) :
    (expandedSet U |>.card : ℝ) ≤ 4096*U^21 := by
  have hp : 1 ≤ U^21 := one_le_pow₀ hU
  have h := DescentFiberCost.finite_ideal_count_real (expandedSet U) (⌈16*U^21⌉₊ : ℝ) ((by linarith : (1 : ℝ) ≤ 16*U^21).trans <| Nat.le_ceil _)
    (fun I hI => Ideal.absNorm_eq_zero_iff.not.mp <| by have := mem_idealsUpTo.mp hI |>.1; omega)
    fun I hI => by exact_mod_cast mem_idealsUpTo.mp hI |>.2
  have hceil := Nat.ceil_lt_add_one <| show 0 ≤ 16*U^21 by positivity
  linarith

theorem coefficient_mass (χ : Character) (V : ℝ → ℂ) (hV : ∀ x, ‖V x‖ ≤ 1)
    (U Dstar D N : ℝ) (hU : 1 ≤ U) (s : ℂ) (hs : 0 ≤ s.re) :
    (∑ I ∈ expandedSet U, ‖inverseCoefficient χ V (DyadicTransfer.annularCutoff V) Dstar D s I‖)*
      (∑ I ∈ expandedSet U, ‖plainCoefficient χ (DyadicTransfer.annularCutoff V) N s I‖) ≤
      67108864*U^42 := by
  have hi : (∑ I ∈ expandedSet U,
      ‖inverseCoefficient χ V (DyadicTransfer.annularCutoff V) Dstar D s I‖) ≤ 8192*U^21 := by
    have h := Finset.sum_le_sum (s := expandedSet U)
      fun I hI => inverseCoefficient_norm_le_two χ V hV Dstar D s hs I
    simp only [Finset.sum_const, nsmul_eq_mul] at h
    linarith [expandedSet_count U hU]
  have hp : (∑ I ∈ expandedSet U,
      ‖plainCoefficient χ (DyadicTransfer.annularCutoff V) N s I‖) ≤ 8192*U^21 := by
    have h := Finset.sum_le_sum (s := expandedSet U)
      fun I hI => plainCoefficient_norm_le_two χ V hV N s hs I
    simp only [Finset.sum_const,nsmul_eq_mul] at h
    linarith [expandedSet_count U hU]
  apply mul_le_mul hi hp
    (Finset.sum_nonneg fun I hI => norm_nonneg _) (by positivity) |>.trans_eq
  ring

end OAI.SevenEighths.HeckeDetectorCoefficientBounds

namespace OAI.SevenEighths.HeckeDetectorProfiles
open scoped Classical ContDiff

abbrev cutoff : 𝒮ℂ := QuadraticInitialBound.sieveCutoff

section
variable (x : ℝ)

lemma cutoff_one (hx : 0 ≤ x) (hx1 : x ≤ 1) : cutoff x = 1 := by
  simp only [cutoff, QuadraticInitialBound.sieveCutoff_apply,
    QuadraticInitialBound.sieveBump_eq_one hx hx1, Complex.ofReal_one]

lemma cutoff_zero (hx : 2 ≤ x) : cutoff x = 0 := by
  rw [QuadraticInitialBound.sieveCutoff_apply]
  rw [QuadraticInitialBound.sieveBump.zero_of_le_dist (x := x)
    <| show QuadraticInitialBound.sieveBump.rOut ≤ dist x 0 by
      change 2 ≤ dist x 0
      simpa [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x)] using hx, Complex.ofReal_zero]

lemma cutoff_norm_le : ‖cutoff x‖ ≤ 1 := by
  rw [QuadraticInitialBound.sieveCutoff_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg QuadraticInitialBound.sieveBump.nonneg]
  exact QuadraticInitialBound.sieveBump.le_one

lemma annular_log_bound (hx : 0 ≤ x)
    (hactive : DyadicTransfer.annularCutoff cutoff x ≠ 0) : |Real.log x| ≤ Real.log 2 := by
  have hh := HeckeDetectorPartition.annular_support cutoff cutoff_one cutoff_zero x hx 0
    <| by simpa using hactive
  norm_num at hh
  have hx0 : 0 < x := by linarith
  have hlo := Real.log_le_log (by norm_num : 0 < (2 : ℝ)⁻¹)
    <| show (2 : ℝ)⁻¹ ≤ x by linarith
  rw [Real.log_inv] at hlo
  exact abs_le.mpr ⟨hlo,Real.log_le_log hx0 hh.2.le⟩

end

theorem exists_product_log_cutoff :
    ∃ Ω : ℝ → ℂ, HasCompactSupport Ω ∧ ContDiff ℝ ∞ Ω ∧
      tsupport Ω ⊆ Set.Icc (-(2*Real.log 2+1)) (2*Real.log 2+1) ∧
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        DyadicTransfer.annularCutoff cutoff x ≠ 0 → DyadicTransfer.annularCutoff cutoff y ≠ 0 →
        Ω (Real.log x+Real.log y) = 1 := by
  obtain ⟨Ω,hc,hs,hone,hsupp,hzero⟩ :=
    FourierBridge.exists_complex_smooth_cutoff (2*Real.log 2) <| by positivity
  refine ⟨Ω,hc,hs,hsupp,?_⟩
  intro x y hx hy hax hay
  apply hone
  have hb1 := annular_log_bound x hx hax
  have hb2 := annular_log_bound y hy hay
  exact abs_add_le _ _ |>.trans <| by linarith

end OAI.SevenEighths.HeckeDetectorProfiles
