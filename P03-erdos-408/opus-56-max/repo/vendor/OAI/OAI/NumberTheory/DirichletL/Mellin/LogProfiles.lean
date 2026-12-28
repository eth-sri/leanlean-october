module

public import OAI.NumberTheory.DirichletL.Mellin.ExponentialSmoothing

@[expose] public section

namespace OAI

open Filter Asymptotics MeasureTheory

namespace FiniteRingSieve

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

noncomputable local instance : Fintype (MulChar R ℂ) := Fintype.ofFinite _

theorem sum_chars (a : R) :
    ∑ χ : MulChar R ℂ, χ a =
      if a = 1 then (Fintype.card Rˣ : ℂ) else 0 := by
  split_ifs with ha
  · subst a
    exact_mod_cast by
        simpa  using
          MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity R ℂ
  · obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity R ℂ ha
    refine eq_zero_of_mul_eq_self_left hχ ?_
    simp only [Finset.mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun χ' => rfl

theorem unit_char_orthogonal (u v : Rˣ) :
    ∑ χ : MulChar R ℂ, star (χ (u : R)) * χ (v : R) =
      if u = v then (Fintype.card Rˣ : ℂ) else 0 := by
  calc
    _ = ∑ χ : MulChar R ℂ, χ (u⁻¹ * v : Rˣ) := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit,
        Units.val_mul, map_mul]
    _ = _ :=
      sum_chars _
    _ = _ := by simp only [Units.val_eq_one, inv_mul_eq_one]

end FiniteRingSieve

namespace FiniteFieldSieve

variable {F : Type*} [Field F] [Fintype F]

theorem primitive_gauss_norm_sq (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
    (hχ : χ ≠ 1) (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ ^ 2 = Fintype.card F := by
  have h := gaussSum_mul_gaussSum_eq_card hχ hψ
  rw [← star_gaussSum_eq] at h
  apply Complex.ofReal_inj.mp
  rwa [show (‖gaussSum χ ψ‖ ^ 2 : ℝ) = gaussSum χ ψ * star (gaussSum χ ψ) by
      rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
      simp only [starRingEnd_apply, mul_comm]]

end FiniteFieldSieve

open scoped FourierTransform SchwartzMap ContDiff

namespace FourierBridge

theorem schwartz_log_inversion (g : 𝓢(ℝ, ℂ)) (y) :
    g y = ∫ t : ℝ,
      Complex.exp (↑(2 * Real.pi * inner ℝ t y) * Complex.I) * (𝓕 g) t := by
  have h := congrArg (fun f : 𝓢(ℝ, ℂ) => f y) (show 𝓕⁻ (𝓕 g) = g by simp)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
  simpa  using h.symm

theorem exp_argument_derivative_bound
    (R a y H) (i)
    (hR : 0 ≤ R) (hH : 1 ≤ H)
    (ha : |a| ≤ H) (hexp : Real.exp (a * y) ≤ H)
    (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun z => R * Real.exp (a * z)) y‖ ≤
      (H ^ 2 * (1 + R)) ^ i := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hR,
    abs_of_pos (Real.exp_pos _), abs_pow]
  have hpowH : H ≤ H ^ i := by
    calc H = _ := by ring
         _ ≤ _ := pow_le_pow_right₀ hH hi
  have hpowR : R ≤ (1 + R) ^ i := by
    calc R ≤ 1 + R := by linarith
         _ = (1 + R) ^ 1 := by ring
         _ ≤ _ := pow_le_pow_right₀ (by linarith) hi
  calc
    _ ≤ R * (H ^ i * H) := by gcongr
    _ ≤ (1 + R) ^ i * (H ^ i * H ^ i) := by gcongr
    _ = (H ^ 2 * (1 + R)) ^ i := by simp only [mul_pow, pow_two]; ring

theorem derivative_scale_absorption
    (R u m H CF : ℝ) (A n j)
    (hR : 0 ≤ R) (hm : 0 < m)
    (_hH : 0 ≤ H) (hCF : 0 ≤ CF)
    (hu : 0 ≤ u) (hlower : m * (1 + R) ≤ 1 + u)
    (hj : j ≤ n) :
    m ^ (A + n) * (1 + R) ^ A *
      (j.factorial * (CF / (1 + u) ^ (A + n)) *
        (H ^ 2 * (1 + R)) ^ j) ≤
      j.factorial * CF * (H ^ 2) ^ j := by
  have hRp : 1 ≤ 1 + R := by linarith
  let Q : ℝ := j.factorial * CF * (H ^ 2) ^ j
  have hQscale : Q * (m ^ (A + n) * (1 + R) ^ A * (1 + R) ^ j) ≤
      Q * (1 + u) ^ (A + n) := mul_le_mul_of_nonneg_left (by
          calc
            _ =
                m ^ (A + n) * (1 + R) ^ (A + j) := by ring
            _ ≤ _ :=
              mul_le_mul_of_nonneg_left (show (1 + R) ^ (A + j) ≤ (1 + R) ^ (A + n) by gcongr) (by positivity)
            _ = (m * (1 + R)) ^ (A + n) := by rw [mul_pow]
            _ ≤ _ := by gcongr) (by positivity)
  calc
    _ =
      Q * (m ^ (A + n) * (1 + R) ^ A * (1 + R) ^ j) /
        (1 + u) ^ (A + n) := by rw [mul_pow]; ring
    _ ≤ Q := (div_le_iff₀ (show 0 < (1 + u) ^ (A + n) by positivity)).mpr (by omega)
    _ = _ := rfl

section
variable (g : 𝓢(ℝ, ℂ))

theorem uniform_fourier_seminorm_transfer (k) (S C)
    (hS : 0 ≤ S) (_hC : 0 ≤ C)
    (hsource : ∀ i ≤ k,
      S * ((SchwartzMap.seminorm ℝ 0 i) g +
        (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower i) g) ≤ C) :
    S * (SchwartzMap.seminorm ℝ k 0) (𝓕 g) ≤
      2 ^ k * (k + 1) *
        (2 ^ (volume : Measure ℝ).integrablePower *
          ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) * C := by
  let V : ℝ := 2 ^ (volume : Measure ℝ).integrablePower *
    ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)
  have hI (i : ℕ) (hi : i ≤ k) :
      S * ∫ t : ℝ, ‖iteratedFDeriv ℝ i g t‖ ≤ V * C := by
    have hbase := SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℝ volume g 0 i
    calc
      _ ≤
          _ :=
        mul_le_mul_of_nonneg_left (show ∫ t : ℝ, ‖iteratedFDeriv ℝ i g t‖ ≤ V * ((SchwartzMap.seminorm ℝ 0 i) g + (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower i) g) by grind) hS
      _ = V * (S * ((SchwartzMap.seminorm ℝ 0 i) g +
            (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower i) g)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsource i hi) (by positivity)
  calc
    _ ≤
      _ :=
      mul_le_mul_of_nonneg_left (show (SchwartzMap.seminorm ℝ k 0) (𝓕 g) ≤ (2 : ℝ) ^ k * ∑ p ∈ Finset.range 1 ×ˢ Finset.range (k + 1), ∫ v : ℝ, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 g v‖ by
          have hpoint (w : ℝ) :=
            Real.pow_mul_norm_iteratedFDeriv_fourier_le
              (K := ⊤) (N := ⊤) (f := g) (g.smooth ⊤)
              (by intro a b ha hb; exact g.integrable_pow_mul_iteratedFDeriv volume a b)
              (k := 0) (n := k) (by simp) (by simp) w
          have hpoint' (w : ℝ) :
              ‖w‖ ^ k * ‖(𝓕 g) w‖ ≤
                2 ^ k *
                  ∑ p ∈ Finset.range 1 ×ˢ Finset.range (k + 1),
                    ∫ v : ℝ, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 g v‖ := by
            simpa [SchwartzMap.fourier_coe] using hpoint w
          apply SchwartzMap.seminorm_le_bound ℝ k 0 (𝓕 g) (by positivity)
          intro w
          simpa using hpoint' w) hS
    _ = 2 ^ k *
      ∑ p ∈ Finset.range 1 ×ˢ Finset.range (k + 1),
        S * ∫ t : ℝ, ‖t‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 g t‖ := by
      simp only [Finset.mul_sum]
      ring_nf
    _ ≤ 2 ^ k *
      ∑ _p ∈ Finset.range 1 ×ˢ Finset.range (k + 1), V * C := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro p hp
      simpa [show p.1 = 0 by grind] using hI p.2 (by grind)
    _ = 2 ^ k * (k + 1) * V * C := by
      simp []
      ring
    _ = _ := rfl

theorem uniform_fourier_coefficient_moment (J) (S C)
    (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hsource : ∀ i ≤ J + (volume : Measure ℝ).integrablePower,
      S * ((SchwartzMap.seminorm ℝ 0 i) g +
        (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower i) g) ≤ C) :
    S * ∫ t : ℝ, ‖t‖ ^ J * ‖(𝓕 g) t‖ ≤
      (2 ^ (volume : Measure ℝ).integrablePower *
        ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) *
      (2 ^ 0 * (0 + 1) *
        (2 ^ (volume : Measure ℝ).integrablePower *
          ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) * C +
        2 ^ (J + (volume : Measure ℝ).integrablePower) *
          (J + (volume : Measure ℝ).integrablePower + 1) *
          (2 ^ (volume : Measure ℝ).integrablePower *
            ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) * C) := by
  let p := (volume : Measure ℝ).integrablePower
  let V : ℝ := 2 ^ p * ∫ t : ℝ, (1 + ‖t‖) ^ (-(p : ℝ))
  let K := J + p
  have hV : 0 ≤ V := by positivity
  have hfourier_zero := uniform_fourier_seminorm_transfer g 0 S C hS hC
    (by grind)
  have hfourier_K := uniform_fourier_seminorm_transfer g K S C hS hC
    (by grind)
  have hmoment := show ∫ t : ℝ, ‖t‖ ^ J * ‖(𝓕 g) t‖ ≤ (2 ^ (volume : Measure ℝ).integrablePower * ∫ t : ℝ, (1 + ‖t‖) ^ (-(volume : Measure ℝ).integrablePower : ℝ)) * ((SchwartzMap.seminorm ℝ 0 0) (𝓕 g) + (SchwartzMap.seminorm ℝ (J + (volume : Measure ℝ).integrablePower) 0) (𝓕 g)) by simpa using SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℝ volume (𝓕 g) J 0
  calc
    _ ≤
        _ :=
      mul_le_mul_of_nonneg_left (by omega) hS
    _ = V * (S * (SchwartzMap.seminorm ℝ 0 0) (𝓕 g) +
        S * (SchwartzMap.seminorm ℝ K 0) (𝓕 g)) := by ring
    _ ≤ V * (2 ^ 0 * (0 + 1) * V * C +
        2 ^ K * (K + 1) * V * C) := by
      apply mul_le_mul_of_nonneg_left _ hV
      grind
    _ = _ := by grind

end

section
variable (J : ℕ) (C : ℝ)

noncomputable def coefficientMomentBound  :=
  let p := (volume : Measure ℝ).integrablePower
  let V : ℝ := 2 ^ p * ∫ t : ℝ, (1 + ‖t‖) ^ (-(p : ℝ))
  V * (V * C + 2 ^ (J + p) * (J + p + 1) * V * C)

theorem coefficientMomentBound_nonneg (hC : 0 ≤ C) :
    0 ≤ coefficientMomentBound J C := by
  unfold coefficientMomentBound
  positivity

end

theorem uniform_fourier_one_plus_moment
    (g : 𝓢(ℝ, ℂ)) (J) (S C)
    (hS : 0 ≤ S) (hC : 0 ≤ C)
    (hsource : ∀ i ≤ J + (volume : Measure ℝ).integrablePower,
      S * ((SchwartzMap.seminorm ℝ 0 i) g +
        (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower i) g) ≤ C) :
    S * ∫ t : ℝ, (1 + ‖t‖) ^ J * ‖(𝓕 g) t‖ ≤
      (2 : ℝ) ^ J *
        (coefficientMomentBound 0 C + coefficientMomentBound J C) := by
  let b := 𝓕 g
  have hIJ : Integrable (fun t : ℝ => ‖t‖ ^ J * ‖b t‖) volume :=
    b.integrable_pow_mul volume J
  have hIrhs : Integrable
      (fun t : ℝ => (2 : ℝ) ^ J *
        (‖b t‖ + ‖t‖ ^ J * ‖b t‖)) volume :=
    by fun_prop
  have hpoint (t : ℝ) :
      (1 + ‖t‖) ^ J * ‖b t‖ ≤
        (2 : ℝ) ^ J * (‖b t‖ + ‖t‖ ^ J * ‖b t‖) := by
    have htwo : (2 : ℝ) ^ (J - 1) ≤ (2 : ℝ) ^ J :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le J 1)
    calc
      _ ≤
          _ :=
        mul_le_mul_of_nonneg_right (add_pow_le (show (0 : ℝ) ≤ 1 by norm_num) (norm_nonneg t) J) (norm_nonneg _)
      _ ≤ (2 : ℝ) ^ J * (1 ^ J + ‖t‖ ^ J) * ‖b t‖ := by
        gcongr
      _ = (2 : ℝ) ^ J * (‖b t‖ + ‖t‖ ^ J * ‖b t‖) := by
        simp; ring
  calc
    _ ≤
        _ :=
      mul_le_mul_of_nonneg_left (by
          calc
            _ ≤ _ :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall (by intro t; positivity))
                hIrhs (Filter.Eventually.of_forall hpoint)
            _ = _ := by
              rw [integral_const_mul, integral_add (by fun_prop) hIJ]) hS
    _ = (2 : ℝ) ^ J *
        (S * (∫ t : ℝ, ‖b t‖) +
          S * ∫ t : ℝ, ‖t‖ ^ J * ‖b t‖) := by ring
    _ ≤ (2 : ℝ) ^ J *
        (coefficientMomentBound 0 C + coefficientMomentBound J C) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · simpa [coefficientMomentBound, b] using uniform_fourier_coefficient_moment g 0 S C hS hC
            (by grind)
      · simpa [coefficientMomentBound, b] using uniform_fourier_coefficient_moment g J S C hS hC hsource

noncomputable def logPhase (t y)  :=
  Complex.exp ((2 * Real.pi * t * y : ℝ) * Complex.I)

theorem logPhase_add (t u v) :
    logPhase t (u + v) = logPhase t u * logPhase t v := by
  unfold logPhase
  convert Complex.exp_add _ _ using 1 ; push_cast ; ring_nf

theorem logPhase_zero (t) : logPhase t 0 = 1 := by
  simp [logPhase]

section
variable {ι : Type*}

theorem logPhase_sum [DecidableEq ι]
    (s) (t) (z : ι → ℝ) :
    logPhase t (∑ i ∈ s, z i) = ∏ i ∈ s, logPhase t (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logPhase_zero]
  | @insert i s hi ih => simp [hi, logPhase_add, ih]

theorem coupled_cutoff_active [Fintype ι]
    (W : ι → ℝ → ℂ) (V : ℝ → ℂ) (a y M : ι → ℝ)
    (hwindow : ∀ j z, W j z ≠ 0 → |z| ≤ M j)
    (hVone : ∀ s,
      |s| ≤ ∑ j : ι, |a j| * M j → V s = 1)
    (hprod : ∏ j : ι, W j (y j) ≠ 0) :
    V (∑ j : ι, a j * y j) = 1 := by
  classical
  apply hVone
  calc
    _ ≤ ∑ j : ι, |a j * y j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hwindow j _ ((Finset.prod_ne_zero_iff.mp hprod) j (Finset.mem_univ j))) (abs_nonneg _)

end

section
variable (T : ℝ)

theorem exists_complex_smooth_cutoff (hT : 0 ≤ T) :
    ∃ V : ℝ → ℂ,
      HasCompactSupport V ∧
      ContDiff ℝ ∞ V ∧
      (∀ s, |s| ≤ T → V s = 1) ∧
      tsupport V ⊆ Set.Icc (-(T + 1)) (T + 1) ∧
      V 0 = 1 := by
  let U : Set ℝ := Set.Ioo (-(T + 1)) (T + 1)
  let K : Set ℝ := Set.Icc (-T) T
  obtain ⟨f, hf, _, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_Ioo isClosed_Icc (show K ⊆ U by grind)
  let V : ℝ → ℂ := fun s => (f s)
  have hVs : ContDiff ℝ ∞ V := Complex.ofRealCLM.contDiff.comp (by simpa using hf)
  have hVsupport : Function.support V = Function.support f := by
    ext s
    simp [V, Function.mem_support]
  have hVsupportI : Function.support V ⊆
      Set.Icc (-(T + 1)) (T + 1) := by
    grind
  have hVtsupportI : tsupport V ⊆
      Set.Icc (-(T + 1)) (T + 1) :=
    closure_minimal hVsupportI isClosed_Icc
  have hVc : HasCompactSupport V :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hVsupportI
  have hone' : ∀ s, |s| ≤ T → V s = 1 := by
    intro s hs
    have hsK : s ∈ K := by grind
    simp [V, show f s = 1 by grind]
  grind

theorem exists_complex_smooth_cutoff_with_derivative_bounds (K) (hT : 0 ≤ T) :
    ∃ (V : ℝ → ℂ) (CW : ℝ),
      HasCompactSupport V ∧ ContDiff ℝ ∞ V ∧
      (∀ s, |s| ≤ T → V s = 1) ∧
      0 ≤ CW ∧
      (∀ i ≤ K, ∀ y, ‖iteratedFDeriv ℝ i V y‖ ≤ CW) ∧
      ∀ y,
        (∃ i ≤ K, ‖iteratedFDeriv ℝ i V y‖ ≠ 0) →
          Real.exp (-(T + 1)) ≤ Real.exp y ∧
          Real.exp y ≤ Real.exp (T + 1) ∧ |y| ≤ T + 1 := by
  obtain ⟨V, hVc, hVs, hVone, hVsupport, _⟩ :=
    exists_complex_smooth_cutoff T hT
  obtain ⟨CW, hCW, hVderiv⟩ :=
    hVc.exists_bound_iteratedFDeriv hVs K
  refine ⟨V, CW, hVc, hVs, hVone, hCW, hVderiv, ?_⟩
  intro y hy
  obtain ⟨i, hi, hnonzero⟩ := hy
  have hyinterval := hVsupport ((support_iteratedFDeriv_subset i) (by simpa [Function.mem_support] using hnonzero))
  constructor
  · exact Real.exp_le_exp.mpr hyinterval.1
  constructor
  · exact Real.exp_le_exp.mpr hyinterval.2
  grind

end

variable (F : 𝓢(ℝ, ℂ))

section
variable (M K : ℕ)

noncomputable def schwartzDerivativeDecayConstant  :=
  2 ^ M *
    ∑ i ∈ Finset.range (K + 1),
      ((SchwartzMap.seminorm ℝ 0 i) F +
        (SchwartzMap.seminorm ℝ M i) F)

theorem schwartzDerivativeDecayConstant_nonneg :
    0 ≤ schwartzDerivativeDecayConstant F M K := by
  unfold schwartzDerivativeDecayConstant
  positivity

end

theorem schwartz_derivative_decay_finite (A K j i) (u)
    (hj : j ≤ K) (hi : i ≤ j) (hu : 0 ≤ u) :
    (1 + u) ^ (A + j) * ‖iteratedFDeriv ℝ i F u‖ ≤
      schwartzDerivativeDecayConstant F (A + K) K := by
  let M := A + K
  let T : ℝ := (SchwartzMap.seminorm ℝ 0 i) F +
    (SchwartzMap.seminorm ℝ M i) F
  let N : ℝ := ‖iteratedFDeriv ℝ i F u‖
  have hN : 0 ≤ N := by positivity
  have htwo : 2 ^ (M - 1) ≤ (2 : ℝ) ^ M :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le M 1)
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) hN
    _ ≤ _ := show (1 + u) ^ M * N ≤ (2 : ℝ) ^ M * (N + u ^ M * N) by
        calc
          _ ≤
              _ :=
            mul_le_mul_of_nonneg_right (add_pow_le (show (0 : ℝ) ≤ 1 by norm_num) hu M) hN
          _ ≤ (2 : ℝ) ^ M * (1 ^ M + u ^ M) * N := by
            gcongr
          _ = (2 : ℝ) ^ M * (N + u ^ M * N) := by
            simp; ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (add_le_add (by simpa [N] using SchwartzMap.le_seminorm ℝ 0 i F u) (by
              simpa [N, Real.norm_eq_abs, abs_of_nonneg hu] using
                SchwartzMap.le_seminorm ℝ M i F u)) (by positivity)
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (by
          apply Finset.single_le_sum
            (f := fun k =>
              (SchwartzMap.seminorm ℝ 0 k) F +
                (SchwartzMap.seminorm ℝ M k) F)
            (a := i)
          · intro k hk
            positivity
          grind) (by positivity)
    _ = _ := rfl
