module

public import OAI.NumberTheory.DirichletL.GaussSum.FiniteFourier

@[expose] public noncomputable section

namespace OAI

open Filter MeasureTheory Finset Complex ActualEisensteinCubic Ideal

open scoped FourierTransform SchwartzMap Classical

namespace ActualEisensteinCubic

theorem A3_primary_unit_eq_one (x) (hx : IsUnit x)
    (hprimary : lambda ^ 2 ∣ x - 1) : x = 1 := by
  let v : Oˣ := hx.unit
  have hv : (v : O) = x := hx.unit_spec
  have hvprimary : lambda ^ 2 ∣ (v : O) - 1 := by
    grind
  rcases by
      apply IsCyclotomicExtension.Rat.Three.eq_one_or_neg_one_of_unit_of_congruent
        (IsCyclotomicExtension.zeta_spec 3 ℚ K) v
      refine ⟨(1 : ℤ), ?_⟩
      simpa only [lambda, omega, Int.cast_one] using hvprimary with h1 | hneg
  · calc
      x = _ := hv.symm
      _ = 1 := by rw [h1]; rfl
  · rw [show (v : O) - 1 = -(2 : O) by
        rw [hneg]
        norm_num] at hvprimary
    exact False.elim (lambda_not_dvd_two
      ((dvd_pow_self lambda (by decide)).trans ((dvd_neg).mp hvprimary)))

end ActualEisensteinCubic

open scoped ContDiff

namespace LocalLogFourier

section
variable (F : ℝ → ℂ)

noncomputable def eulerDeriv (j) (x)  :=
  iteratedDeriv j (fun t => F (x * Real.exp t)) 0

theorem iteratedDeriv_log_eq_euler (R s) (j) :
    iteratedDeriv j (fun z => F (R * Real.exp z)) s =
      eulerDeriv F j (R * Real.exp s) := by
  let G : ℝ → ℂ := fun z => F (R * Real.exp z)
  unfold eulerDeriv
  rw [show (fun t : ℝ => F (R * Real.exp s * Real.exp t)) = fun t : ℝ => G (s + t) by
      funext t
      simp only [G, Real.exp_add, mul_assoc]]
  simpa [G] using (congrArg (fun h => h 0)
    (iteratedDeriv_comp_const_add j G s)).symm

end

section
variable (V F : ℝ → ℂ) (R : ℝ)

noncomputable def positiveLogProfile
    (hVc : HasCompactSupport V)
    (hVs : ContDiff ℝ ∞ V)
    (hFpos : ContDiffOn ℝ ∞ F (Set.Ioi 0))
    (hR : 0 < R) : 𝓢(ℝ, ℂ) := by
  let arg : ℝ → ℝ := fun s => R * Real.exp s
  have harg : ContDiff ℝ ∞ arg := by
    fun_prop
  have hargpos : ∀ s, arg s ∈ Set.Ioi (0 : ℝ) := by
    intro s
    exact mul_pos hR (Real.exp_pos _)
  have hG : ContDiff ℝ ∞ (fun s => F (arg s)) := by
    simpa only [Function.comp_def] using hFpos.comp_contDiff harg hargpos
  have hH : ContDiff ℝ ∞ (fun s => V s * F (arg s)) := hVs.mul hG
  have hc : HasCompactSupport (fun s => V s * F (arg s)) := hVc.mul_right
  exact hc.toSchwartzMap hH

section
variable (s : ℝ) (hVc : HasCompactSupport V) (hVs : ContDiff ℝ ∞ V) (hFpos : ContDiffOn ℝ ∞ F (Set.Ioi 0)) (hR : 0 < R)

@[simp] theorem positiveLogProfile_apply :
    positiveLogProfile V F R hVc hVs hFpos hR s =
      V s * F (R * Real.exp s) := rfl

theorem positive_log_separation :
    V s * F (R * Real.exp s) =
      ∫ t : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ t s) * Complex.I) *
        (𝓕 (positiveLogProfile V F R hVc hVs hFpos hR)) t := by
  rw [← positiveLogProfile_apply V F R s hVc hVs hFpos hR]
  exact FourierBridge.schwartz_log_inversion _ _

end

theorem positive_log_uniform_seminorm (m Lwin CW CF) (A n k)
    (hVc : HasCompactSupport V)
    (hVs : ContDiff ℝ ∞ V)
    (hFpos : ContDiffOn ℝ ∞ F (Set.Ioi 0))
    (hR : 0 < R) (hm : 0 < m) (hm1 : m ≤ 1)
    (hL : 0 ≤ Lwin) (hCW : 0 ≤ CW) (hCF : 0 ≤ CF)
    (hVderiv : ∀ i ≤ n, ∀ s,
      ‖iteratedFDeriv ℝ i V s‖ ≤ CW)
    (hwindow : ∀ s,
      (∃ i ≤ n, ‖iteratedFDeriv ℝ i V s‖ ≠ 0) →
        m ≤ Real.exp s ∧ |s| ≤ Lwin)
    (hEuler : ∀ i ≤ n, ∀ x, 0 < x →
      (1 + x) ^ A * ‖eulerDeriv F i x‖ ≤ CF) :
    m ^ A * (1 + R) ^ A *
      (SchwartzMap.seminorm ℝ k n)
        (positiveLogProfile V F R hVc hVs hFpos hR) ≤
      Lwin ^ k *
        ∑ i ∈ Finset.range (n + 1), n.choose i * CW * CF := by
  let g := positiveLogProfile V F R hVc hVs hFpos hR
  let S := m ^ A * (1 + R) ^ A
  let C := ∑ i ∈ Finset.range (n + 1), n.choose i * CW * CF
  have hS : 0 < S := by positivity
  have hLC : 0 ≤ Lwin ^ k * C := by positivity
  have hgeq : g =
      fun z => V z * F (R * Real.exp z) := by
    funext z
    exact positiveLogProfile_apply V F R z hVc hVs hFpos hR
  have hpoint (s : ℝ) :
      S * (|s| ^ k * ‖iteratedDeriv n g s‖) ≤ Lwin ^ k * C := by
    by_cases hactive : ∃ i ≤ n, ‖iteratedFDeriv ℝ i V s‖ ≠ 0
    · obtain ⟨hms, habs⟩ := hwindow s hactive
      have hraw := show m ^ A * (1 + R) ^ A * ‖iteratedFDeriv ℝ n (fun z : ℝ => V z * F (R * Real.exp z)) s‖ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * CW * CF by
          have hwindow : ∀ s, (∃ i ≤ n, ‖iteratedFDeriv ℝ i V s‖ ≠ 0) → m ≤ Real.exp s := (by grind)
          let G : ℝ → ℂ := fun z => F (R * Real.exp z)
          have harg : ContDiff ℝ ∞ (fun z : ℝ => R * Real.exp z) := by fun_prop
          have hprod := norm_iteratedFDeriv_mul_le hVs (show ContDiff ℝ ∞ G by
              simpa only [Function.comp_def] using
                hFpos.comp_contDiff harg (by intro z; exact mul_pos hR (Real.exp_pos _))) s (n := n) (by simp)
          have hS : 0 ≤ m ^ A * (1 + R) ^ A := by positivity
          calc
            _ ≤
              _ :=
              mul_le_mul_of_nonneg_left (by omega) hS
            _ = ∑ i ∈ Finset.range (n + 1),
              n.choose i * ‖iteratedFDeriv ℝ i V s‖ *
                (m ^ A * (1 + R) ^ A * ‖iteratedFDeriv ℝ (n - i) G s‖) := by
              rw [Finset.mul_sum]
              ring
            _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * CW * CF := by
              apply Finset.sum_le_sum
              intro i hi
              have hi' : i ≤ n := by grind
              by_cases hVi : ‖iteratedFDeriv ℝ i V s‖ = 0
              · simp [hVi]
                positivity
              have hGi := show m ^ A * (1 + R) ^ A * ‖iteratedFDeriv ℝ (n - i) (fun z : ℝ => F (R * Real.exp z)) s‖ ≤ CF by
                  have hms := (hwindow s ⟨i, hi', hVi⟩)
                  have hF : (1 + R * Real.exp s) ^ A * ‖eulerDeriv F (n - i) (R * Real.exp s)‖ ≤ CF := (hEuler (n - i) (Nat.sub_le n i) _ (by positivity))
                  have hscale : m * (1 + R) ≤ 1 + R * Real.exp s := by
                    nlinarith
                  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
                    iteratedDeriv_log_eq_euler]
                  calc
                    _ =
                      (m * (1 + R)) ^ A * ‖eulerDeriv F (n - i) (R * Real.exp s)‖ := by rw [mul_pow]
                    _ ≤ _ :=
                      mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _)
                    _ ≤ CF := hF
              have hVi' := hVderiv i hi' s
              gcongr
      calc
        _ =
          |s| ^ k * (S * ‖iteratedDeriv n g s‖) := by ring
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (show S * ‖iteratedDeriv n g s‖ ≤ C by
              rw [hgeq]
              simpa [S, C, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hraw) (pow_nonneg (abs_nonneg _) _)
        _ ≤ Lwin ^ k * C :=
          mul_le_mul_of_nonneg_right (by gcongr) (by positivity)
    · have hprod := norm_iteratedFDeriv_mul_le hVs (by
          simpa  using
            hFpos.comp_contDiff (show ContDiff ℝ ∞ (fun z => R * Real.exp z) by fun_prop) (by intro z; exact mul_pos hR (Real.exp_pos _))) s (n := n) (by simp)
      simp [show ‖iteratedDeriv n g s‖ = 0 by
          rw [hgeq]
          simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using le_antisymm (hprod.trans_eq (by
                  apply Finset.sum_eq_zero
                  grind)) (norm_nonneg _), hLC]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (by
          apply SchwartzMap.seminorm_le_bound' ℝ k n g (div_nonneg hLC hS.le)
          intro s
          exact (le_div_iff₀ hS).mpr
            (by grind)) hS.le
    _ = Lwin ^ k * C := by field_simp

end

noncomputable def derivativeConstant (n) (CW CF)  :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * CW * CF

noncomputable def momentConstant (K) (Lwin CW CF)  :=
  ∑ n ∈ Finset.range (K + 1),
    (1 + Lwin ^ (volume : Measure ℝ).integrablePower) *
      derivativeConstant n CW CF

theorem derivativeConstant_nonneg (n) (CW CF)
    (hCW : 0 ≤ CW) (hCF : 0 ≤ CF) :
    0 ≤ derivativeConstant n CW CF := by
  unfold derivativeConstant
  positivity

theorem momentConstant_nonneg (K) (Lwin CW CF)
    (hL : 0 ≤ Lwin) (hCW : 0 ≤ CW) (hCF : 0 ≤ CF) :
    0 ≤ momentConstant K Lwin CW CF := by
  unfold momentConstant
  apply Finset.sum_nonneg
  intro n hn
  exact mul_nonneg (by positivity)
    (derivativeConstant_nonneg n CW CF hCW hCF)

theorem momentConstant_dominates (K n) (Lwin CW CF)
    (hL : 0 ≤ Lwin) (hCW : 0 ≤ CW) (hCF : 0 ≤ CF)
    (hn : n ≤ K) :
    (1 + Lwin ^ (volume : Measure ℝ).integrablePower) *
      derivativeConstant n CW CF ≤ momentConstant K Lwin CW CF := by
  unfold momentConstant
  apply Finset.single_le_sum
    (f := fun i =>
      (1 + Lwin ^ volume.integrablePower) *
        derivativeConstant i CW CF)
    (a := n)
  · intro i hi
    exact mul_nonneg (by positivity)
      (derivativeConstant_nonneg i CW CF hCW hCF)
  grind

section
variable (V F : ℝ → ℂ) (R m Lwin CW CF : ℝ)

theorem positive_log_source_pair (C) (A K n)
    (hVc : HasCompactSupport V)
    (hVs : ContDiff ℝ ∞ V)
    (hFpos : ContDiffOn ℝ ∞ F (Set.Ioi 0))
    (hR : 0 < R) (hm : 0 < m) (hm1 : m ≤ 1)
    (hL : 0 ≤ Lwin) (hCW : 0 ≤ CW) (hCF : 0 ≤ CF)
    (hn : n ≤ K)
    (hVderiv : ∀ i ≤ K, ∀ s,
      ‖iteratedFDeriv ℝ i V s‖ ≤ CW)
    (hwindow : ∀ s,
      (∃ i ≤ K, ‖iteratedFDeriv ℝ i V s‖ ≠ 0) →
        m ≤ Real.exp s ∧ |s| ≤ Lwin)
    (hEuler : ∀ i ≤ K, ∀ x, 0 < x →
      (1 + x) ^ A * ‖eulerDeriv F i x‖ ≤ CF)
    (hCbound : ∀ j ≤ K,
      (1 + Lwin ^ (volume : Measure ℝ).integrablePower) *
        derivativeConstant j CW CF ≤ C) :
    m ^ A * (1 + R) ^ A *
      ((SchwartzMap.seminorm ℝ 0 n)
          (positiveLogProfile V F R hVc hVs hFpos hR) +
        (SchwartzMap.seminorm ℝ (volume : Measure ℝ).integrablePower n)
          (positiveLogProfile V F R hVc hVs hFpos hR)) ≤ C := by
  let p := (volume : Measure ℝ).integrablePower
  let D : ℝ := derivativeConstant n CW CF
  let g := positiveLogProfile V F R hVc hVs hFpos hR
  have hVderiv_n : ∀ i ≤ n, ∀ s,
      ‖iteratedFDeriv ℝ i V s‖ ≤ CW := by
    grind
  have hwindow_n : ∀ s,
      (∃ i ≤ n, ‖iteratedFDeriv ℝ i V s‖ ≠ 0) →
        m ≤ Real.exp s ∧ |s| ≤ Lwin := by
    grind
  have hEuler_n : ∀ i ≤ n, ∀ x : ℝ, 0 < x →
      (1 + x) ^ A * ‖eulerDeriv F i x‖ ≤ CF := by
    grind
  have hzero := positive_log_uniform_seminorm
    V F R m Lwin CW CF A n 0 hVc hVs hFpos hR hm hm1
    hL hCW hCF hVderiv_n hwindow_n hEuler_n
  have hp := positive_log_uniform_seminorm
    V F R m Lwin CW CF A n p hVc hVs hFpos hR hm hm1
    hL hCW hCF hVderiv_n hwindow_n hEuler_n
  calc
    _ =
        m ^ A * (1 + R) ^ A *
          (SchwartzMap.seminorm ℝ 0 n) g +
        m ^ A * (1 + R) ^ A *
          (SchwartzMap.seminorm ℝ p n) g := by ring
    _ ≤ D + Lwin ^ p * D := by
      apply add_le_add
      · simpa [D, derivativeConstant, g] using hzero
      · simpa [D, derivativeConstant, g, p] using hp
    _ = (1 + Lwin ^ p) * D := by ring
    _ ≤ C := by grind

theorem positive_log_fourier_bound (A J)
    (hVc : HasCompactSupport V)
    (hVs : ContDiff ℝ ∞ V)
    (hFpos : ContDiffOn ℝ ∞ F (Set.Ioi 0))
    (hR : 0 < R) (hm : 0 < m) (hm1 : m ≤ 1)
    (hL : 0 ≤ Lwin) (hCW : 0 ≤ CW) (hCF : 0 ≤ CF)
    (hVderiv : ∀ i ≤ J + (volume : Measure ℝ).integrablePower, ∀ s,
      ‖iteratedFDeriv ℝ i V s‖ ≤ CW)
    (hwindow : ∀ s,
      (∃ i ≤ J + (volume : Measure ℝ).integrablePower,
        ‖iteratedFDeriv ℝ i V s‖ ≠ 0) →
        m ≤ Real.exp s ∧ |s| ≤ Lwin)
    (hEuler : ∀ i ≤ J + (volume : Measure ℝ).integrablePower,
      ∀ x, 0 < x →
        (1 + x) ^ A * ‖eulerDeriv F i x‖ ≤ CF) :
    (1 + R) ^ A *
      ∫ t : ℝ, (1 + ‖t‖) ^ J *
        ‖(𝓕 (positiveLogProfile V F R hVc hVs hFpos hR)) t‖ ≤
      2 ^ J *
        (FourierBridge.coefficientMomentBound 0
          (momentConstant (J + (volume : Measure ℝ).integrablePower)
            Lwin CW CF) +
         FourierBridge.coefficientMomentBound J
          (momentConstant (J + (volume : Measure ℝ).integrablePower)
            Lwin CW CF)) / m ^ A := by
  apply (le_div_iff₀ (pow_pos hm _)).mpr
  linarith [show m ^ A * (1 + R) ^ A * ∫ t : ℝ, (1 + ‖t‖) ^ J * ‖(𝓕 (positiveLogProfile V F R hVc hVs hFpos hR)) t‖ ≤ (2 : ℝ) ^ J * (FourierBridge.coefficientMomentBound 0 (momentConstant (J + (volume : Measure ℝ).integrablePower) Lwin CW CF) + FourierBridge.coefficientMomentBound J (momentConstant (J + (volume : Measure ℝ).integrablePower) Lwin CW CF)) by
      let K := J + (volume : Measure ℝ).integrablePower
      let C := momentConstant K Lwin CW CF
      apply FourierBridge.uniform_fourier_one_plus_moment _ J _ C (by positivity) (momentConstant_nonneg K Lwin CW CF hL hCW hCF)
      intro n hn
      exact positive_log_source_pair V F R m Lwin CW CF C A K n
        hVc hVs hFpos hR hm hm1 hL hCW hCF
        (by omega)
        (by grind)
        (by grind)
        (by grind)
        (by
          grind [momentConstant_dominates])]

end

theorem coupled_positive_log_separation
    {ι } [Fintype ι]
    (W : ι → ℝ → ℂ) (F V) (R)
    (a y : ι → ℝ)
    (hVc : HasCompactSupport V)
    (hVs : ContDiff ℝ ∞ V)
    (hFpos : ContDiffOn ℝ ∞ F (Set.Ioi 0))
    (hR : 0 < R)
    (hactive : ∏ j : ι, W j (y j) ≠ 0 →
      V (∑ j : ι, a j * y j) = 1) :
    (∏ j : ι, W j (y j)) *
      F (R * Real.exp (∑ j : ι, a j * y j)) =
      ∫ t : ℝ,
        (∏ j : ι, W j (y j) *
          FourierBridge.logPhase t (a j * y j)) *
          (𝓕 (positiveLogProfile V F R hVc hVs hFpos hR)) t := by
  classical
  let s : ℝ := ∑ j : ι, a j * y j
  let P : ℂ := ∏ j : ι, W j (y j)
  let b := 𝓕 (positiveLogProfile V F R hVc hVs hFpos hR)
  have hsep : V s * F (R * Real.exp s) =
      ∫ t : ℝ, FourierBridge.logPhase t s * b t := by
    calc
      _ =
          ∫ t : ℝ, Complex.exp
            (↑(2 * Real.pi * inner ℝ t s) * Complex.I) * b t := by
        grind [positive_log_separation]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with t
        congr 1
        simp only [FourierBridge.logPhase, Real.inner_apply]
        ring
  calc
    _ = _ := show P * F (R * Real.exp s) = P * (V s * F (R * Real.exp s)) by
        by_cases hP : P = 0
        · grind
        grind
    _ = P * ∫ t : ℝ, FourierBridge.logPhase t s * b t := by grind
    _ = ∫ t : ℝ, P * (FourierBridge.logPhase t s * b t) := by
      rw [integral_const_mul]
    _ = ∫ t : ℝ,
          (∏ j : ι, W j (y j) * FourierBridge.logPhase t (a j * y j)) * b t := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [show FourierBridge.logPhase t s =
          ∏ j : ι, FourierBridge.logPhase t (a j * y j) by
        simpa [s] using FourierBridge.logPhase_sum
          Finset.univ t (fun j => a j * y j), Finset.prod_mul_distrib]
      ring
