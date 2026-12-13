module

public import Erdos821.P5.MomentNumerics
public import Erdos821.Blueprint.Ideal
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! A weighted mean value for Dirichlet polynomials, uniform under shifts,
from the proved mean-square input on unit-scale intervals. -/

@[expose] public noncomputable section

namespace Erdos821.P5Marked

section
open MeasureTheory Blueprint.Analytic

/-- The quadratic decay weight `(1+|h t|)⁻²`. -/
def wt (h t : ℝ) : ℝ := ((1 + |h * t|) ^ 2)⁻¹

theorem wt_nonneg (h t : ℝ) : 0 ≤ wt h t := by unfold wt; positivity

theorem continuous_wt (h : ℝ) : Continuous <| wt h := by
  unfold wt
  apply Continuous.inv₀ <| by fun_prop
  intro t; positivity

theorem wt_le_inv_one_add_sq (h t : ℝ) : wt h t ≤ (1 + (h * t) ^ 2)⁻¹ := by
  unfold wt
  apply inv_anti₀ <| by positivity
  nlinarith [sq_abs (h * t), abs_nonneg (h * t)]

theorem wt_le_of_le_abs (h t d : ℝ) (hd : 0 ≤ d) (hdt : d ≤ |h * t|) :
    wt h t ≤ ((1 + d) ^ 2)⁻¹ := by
  unfold wt
  apply inv_anti₀ <| by positivity
  nlinarith

section
variable {h : ℝ}

theorem integrable_inv_one_add_sq_mul (hh : h ≠ 0) :
    Integrable fun t : ℝ => (1 + (h * t) ^ 2)⁻¹ :=
  integrable_inv_one_add_sq.comp_mul_left' hh

theorem integral_inv_one_add_sq_mul (hh : 0 < h) :
    ∫ t : ℝ, (1 + (h * t) ^ 2)⁻¹ = Real.pi / h := by
  rw [Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) h, integral_univ_inv_one_add_sq, abs_of_pos <| inv_pos.mpr hh, smul_eq_mul]
  field_simp

theorem intervalIntegral_inv_one_add_sq_mul (hh : 0 < h) (T : ℝ) :
    ∫ t in (-T)..T, (1 + (h * t) ^ 2)⁻¹ = 2 * Real.arctan (h * T) / h := by
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹)
    (a := -T) (b := T) hh.ne', integral_inv_one_add_sq, smul_eq_mul, mul_neg, Real.arctan_neg]
  field_simp
  ring

end

section
variable (s : Finset ℕ) (g : ℕ → ℂ)

theorem norm_dp_le_sum (t : ℝ) :
    ‖dp s g t‖ ≤ ∑ n ∈ s, ‖g n‖ := by
  unfold dp
  refine norm_sum_le _ _ |>.trans <| Finset.sum_le_sum fun n _ => ?_
  simp

theorem sum_norm_sq_le_card :
    (∑ n ∈ s, ‖g n‖) ^ 2 ≤ (s.card : ℝ) * sqNorm s g := by
  exact sq_sum_le_card_mul_sum_sq

end

theorem sum_inv_succ_sq_le_two (n : ℕ) :
    ∑ m ∈ Finset.range n, (((m : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
  have key : ∀ n : ℕ, ∑ m ∈ Finset.range <| n + 1, (((m : ℝ) + 1) ^ 2)⁻¹ ≤
      2 - ((n : ℝ) + 1)⁻¹ := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
      have hstep : (((k : ℝ) + 2) ^ 2)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ := by
        rw [show ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ = (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ by
          field_simp; ring]
        exact inv_anti₀ (by positivity) <| by nlinarith
      linarith
  rcases n with _ | n
  · simp
  · have := key n
    have : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    linarith

theorem nat_mul_log_nonneg' (N : ℕ) : 0 ≤ (N : ℝ) * Real.log (2 * N) := by
  by_cases hN : N = 0
  · simp [hN]
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    bound

/-- Weighted mean value, uniform in the shift `c`. -/
theorem weighted_mean_value : ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (g : ℕ → ℂ) (h c : ℝ), 0 < h →
    Integrable (fun t => wt h t * ‖dp (Finset.Icc 1 N) g <| t + c‖ ^ 2) ∧
    ∫ t, wt h t * ‖dp (Finset.Icc 1 N) g <| t + c‖ ^ 2 ≤
      K * (1 / h + N * Real.log (2 * N)) * sqNorm (Finset.Icc 1 N) g := by
  obtain ⟨KMS, hKMS, hMS⟩ := Erdos821.Classical.blueprint_meanSquares
  refine ⟨4 * KMS + 2, by positivity, ?_⟩
  intro N g h c hh
  set s := Finset.Icc 1 N with hs
  set D : ℝ → ℂ := fun t => dp s g <| t + c with hD
  set M := ∑ n ∈ s, ‖g n‖ with hMdef
  set q := sqNorm s g with hqdef
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => by positivity
  have hNlog := nat_mul_log_nonneg' N
  have hDc : Continuous D := P5Core.continuous_dp s g |>.comp <| continuous_id.add continuous_const
  have hDle : ∀ t, ‖D t‖ ≤ M := fun t => norm_dp_le_sum s g _
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hM2 : M ^ 2 ≤ N * q := by
    have := sum_norm_sq_le_card s g
    simpa [s, Nat.card_Icc] using this
  set f : ℝ → ℝ := fun t => wt h t * ‖D t‖ ^ 2 with hfdef
  have hfc : Continuous f := continuous_wt h |>.mul <| hDc.norm.pow 2
  have hfnn : ∀ t, 0 ≤ f t := fun t => mul_nonneg (wt_nonneg h t) <| by positivity
  have hv : Integrable fun t : ℝ => (1 + (h * t) ^ 2)⁻¹ := integrable_inv_one_add_sq_mul hh.ne'
  have hfle : ∀ t, f t ≤ M ^ 2 * (1 + (h * t) ^ 2)⁻¹ := by
    intro t
    have h1 := wt_le_inv_one_add_sq h t
    have h2 : ‖D t‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hDle t) 2
    have h3 : 0 ≤ (1 + (h * t) ^ 2)⁻¹ := by positivity
    calc f t = wt h t * ‖D t‖ ^ 2 := rfl
      _ ≤ (1 + (h * t) ^ 2)⁻¹ * M ^ 2 :=
          mul_le_mul h1 h2 (by positivity) h3
      _ = _ := mul_comm _ _
  have hfi : Integrable f := by
    refine hv.const_mul (M ^ 2) |>.mono' hfc.aestronglyMeasurable
      <| Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg <| hfnn t]
    exact hfle t
  refine ⟨hfi, ?_⟩
  set n : ℕ := N + 1 with hn
  have hnpos : (0 : ℝ) < n := by positivity
  set T : ℝ := (n : ℝ) / h with hT
  have hT0 : 0 ≤ T := by positivity
  have hhT : h * T = n := by rw [hT]; field_simp
  rw [← integral_add_compl measurableSet_Icc hfi]
  -- tail
  have htail : ∫ t in (Set.Icc (-T) T)ᶜ, f t ≤ 2 * q / h := by
    have h1 : ∫ t in (Set.Icc (-T) T)ᶜ, f t ≤
        ∫ t in (Set.Icc (-T) T)ᶜ, M ^ 2 * (1 + (h * t) ^ 2)⁻¹ :=
      setIntegral_mono hfi.integrableOn (hv.const_mul _).integrableOn hfle
    have h2 : ∫ t in (Set.Icc (-T) T)ᶜ, (1 + (h * t) ^ 2)⁻¹ =
        Real.pi / h - 2 * Real.arctan (h * T) / h := by
      have hsplit := integral_add_compl (measurableSet_Icc (a := -T) (b := T)) hv
      rw [integral_inv_one_add_sq_mul hh] at hsplit
      have hI : ∫ t in Set.Icc (-T) T, (1 + (h * t) ^ 2)⁻¹ = 2 * Real.arctan (h * T) / h := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le <| by linarith,
          intervalIntegral_inv_one_add_sq_mul hh]
      linarith
    have h3 : Real.pi / h - 2 * Real.arctan (h * T) / h ≤ 2 / (n * h) := by
      rw [hhT]
      have harc := Real.arctan_inv_of_pos hnpos
      have hle := Real.arctan_le_self <| inv_nonneg.mpr hnpos.le
      have : Real.pi / h - 2 * Real.arctan n / h = 2 * Real.arctan (n : ℝ)⁻¹ / h := by
        rw [harc]; ring
      rw [this]
      calc 2 * Real.arctan (n : ℝ)⁻¹ / h ≤ 2 * (n : ℝ)⁻¹ / h := by gcongr
        _ = 2 / (n * h) := by field_simp
    rw [integral_const_mul, h2] at h1
    have hNn : (N : ℝ) ≤ n := by rw [hn]; push_cast; linarith
    have hpos3 : 0 ≤ Real.pi / h - 2 * Real.arctan (h * T) / h := by
      have := Real.arctan_lt_pi_div_two <| h * T
      have e : Real.pi / h - 2 * Real.arctan (h * T) / h =
          (Real.pi - 2 * Real.arctan (h * T)) / h := by ring
      rw [e]
      apply div_nonneg _ hh.le
      linarith
    have hfrac : (N : ℝ) / n ≤ 1 := div_le_one hnpos |>.mpr hNn
    calc ∫ t in (Set.Icc (-T) T)ᶜ, f t ≤ M ^ 2 * (Real.pi / h - 2 * Real.arctan (h * T) / h) := h1
      _ ≤ N * q * (2 / (n * h)) := mul_le_mul hM2 h3 hpos3 <| by positivity
      _ = 2 * q / h * (N / n) := by field_simp
      _ ≤ 2 * q / h * 1 := by
          apply mul_le_mul_of_nonneg_left hfrac
          positivity
      _ = 2 * q / h := mul_one _
  -- middle
  set B := KMS * (1 / h + N * Real.log (2 * N)) * q with hBdef
  have hB0 : 0 ≤ B := by positivity
  let a : ℕ → ℝ := fun k => ((k : ℝ) - n) / h
  let d : ℕ → ℕ := fun k => if n ≤ k then k - n else n - 1 - k
  let sk : ℕ → ℝ := fun k => ((1 + (d k : ℝ)) ^ 2)⁻¹
  have hpiece : ∀ k : ℕ, ∫ t in (a k)..(a <| k + 1), f t ≤ sk k * B := by
    intro k
    have hak : a k ≤ a (k + 1) := by
      simp only [a]; apply div_le_div_of_nonneg_right _ hh.le; push_cast; linarith
    have hw : ∀ t ∈ Set.Icc (a k) <| a <| k + 1, f t ≤ sk k * ‖D t‖ ^ 2 := by
      intro t ht
      apply mul_le_mul_of_nonneg_right _ <| by positivity
      apply wt_le_of_le_abs h t _ <| Nat.cast_nonneg _
      simp only [d]
      split_ifs with hk
      · have : (k : ℝ) - n ≤ h * t := by
          have := ht.1; simp only [a] at this
          rw [div_le_iff₀ hh] at this; linarith
        rw [Nat.cast_sub hk]
        exact this.trans <| le_abs_self _
      · have hk' : k + 1 ≤ n := by omega
        have : h * t ≤ (k : ℝ) + 1 - n := by
          have := ht.2; simp only [a] at this
          rw [le_div_iff₀ hh] at this; push_cast at this; linarith
        rw [Nat.cast_sub <| by omega, Nat.cast_sub <| by omega]
        have hk'' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk'
        rw [Nat.cast_one]
        calc (n : ℝ) - 1 - k ≤ -(h * t) := by linarith
          _ ≤ |h * t| := neg_le_abs _
    calc ∫ t in (a k)..(a <| k + 1), f t ≤ ∫ t in (a k)..(a <| k + 1), sk k * ‖D t‖ ^ 2 :=
          intervalIntegral.integral_mono_on hak (hfc.intervalIntegrable _ _)
            (continuous_const.mul (hDc.norm.pow 2) |>.intervalIntegrable _ _) hw
      _ = sk k * ∫ t in (a k + c)..(a (k + 1) + c), ‖dp s g t‖ ^ 2 := by
          rw [intervalIntegral.integral_const_mul]
          congr 1
          exact intervalIntegral.integral_comp_add_right (fun t => ‖dp s g t‖ ^ 2) c
      _ ≤ sk k * (KMS * (a (k + 1) + c - (a k + c) + N * Real.log (2 * N)) * q) :=
          mul_le_mul_of_nonneg_left (hMS N g _ _ <| by linarith).1 <| by positivity
      _ = sk k * B := by
          congr 1
          simp only [hBdef, a]
          congr 2
          push_cast
          field_simp
          ring
  have hsum : ∑ k ∈ Finset.range <| n + n, sk k ≤ 4 := by
    rw [Finset.sum_range_add]
    have e1 : ∑ k ∈ Finset.range n, sk k = ∑ k ∈ Finset.range n, (((k : ℝ) + 1) ^ 2)⁻¹ := by
      rw [← Finset.sum_range_reflect (fun m : ℕ => (((m : ℝ) + 1) ^ 2)⁻¹) n]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [sk, d, ite_eq_right <| show ¬ n ≤ k by omega]
      ring_nf
    have e2 : ∑ k ∈ Finset.range n, sk (n + k) =
        ∑ k ∈ Finset.range n, (((k : ℝ) + 1) ^ 2)⁻¹ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [sk, d, ite_eq_left <| show n ≤ n + k by omega, Nat.add_sub_cancel_left]
      ring_nf
    rw [e1, e2]
    linarith [sum_inv_succ_sq_le_two n]
  have hmid : ∫ t in Set.Icc (-T) T, f t ≤ 4 * B := by
    have ha0 : a 0 = -T := by simp only [a, hT]; push_cast; ring
    have ha2 : a (n + n) = T := by simp only [a, hT]; push_cast; ring
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le <| by linarith,
      ← ha0, ← ha2, ← intervalIntegral.sum_integral_adjacent_intervals
        fun k _ => hfc.intervalIntegrable _ _]
    calc ∑ k ∈ Finset.range <| n + n, ∫ t in (a k)..(a <| k + 1), f t
        ≤ ∑ k ∈ Finset.range <| n + n, sk k * B := Finset.sum_le_sum fun k _ => hpiece k
      _ = (∑ k ∈ Finset.range <| n + n, sk k) * B := by rw [Finset.sum_mul]
      _ ≤ 4 * B := mul_le_mul_of_nonneg_right hsum hB0
  have hfin : 2 * q / h ≤ 2 * (1 / h + N * Real.log (2 * N)) * q := by
    have : 2 * q / h = 2 * (1 / h) * q := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_right _ hq
    linarith
  calc (∫ t in Set.Icc (-T) T, f t) + ∫ t in (Set.Icc (-T) T)ᶜ, f t
      ≤ 4 * B + 2 * q / h := add_le_add hmid htail
    _ ≤ 4 * B + 2 * (1 / h + N * Real.log (2 * N)) * q := by linarith
    _ = (4 * KMS + 2) * (1 / h + N * Real.log (2 * N)) * q := by rw [hBdef]; ring

end

/-! The local-energy weight `(1+|h t|)^(-j)` and the split of its weighted
integral into a medium time range and a weighted tail. -/

section
open MeasureTheory

section
variable (j : ℕ) (h t : ℝ)

/-- The weight of `LocalMellinEnergyTask`. -/
def wj : ℝ := (1 + |h * t|) ^ (-(j : ℤ))

theorem wj_eq : wj j h t = ((1 + |h * t|) ^ j)⁻¹ := by
  unfold wj; simp

theorem wj_nonneg : 0 ≤ wj j h t := by rw [wj_eq]; positivity

theorem wj_le_one : wj j h t ≤ 1 := by
  rw [wj_eq]
  bound

end

variable {j : ℕ} (hj : 4 ≤ j)
include hj

/-- Pointwise: beyond `L/h` the weight gains `(1+L)^(4-j)` against the shifted `wt`. -/
theorem wj_le_shift {h L c t : ℝ} (hh : 0 < h) (hL : 1 ≤ L)
    (hc : |c| ≤ L / h) (ht : L / h < |t|) :
    wj j h t ≤ ((1 + L) ^ (j - 4))⁻¹ * wt h (t + c) := by
  rw [wj_eq]; unfold wt
  have hht : L < |h * t| := by
    rw [abs_mul, abs_of_pos hh]
    rwa [div_lt_iff₀ hh, mul_comm] at ht
  have hhc : |h * c| ≤ L := by
    rw [abs_mul, abs_of_pos hh]
    rwa [le_div_iff₀ hh, mul_comm] at hc
  set u := 1 + |h * t| with hu
  have hshift : 1 + |h * (t + c)| ≤ 2 * u := by
    have : |h * (t + c)| ≤ |h * t| + |h * c| := by rw [mul_add]; exact abs_add_le _ _
    linarith
  rw [show u ^ j = u ^ (j - 4) * u ^ 4 by
    rw [← pow_add]; congr 1; omega, mul_inv]
  apply mul_le_mul _ _ (by positivity) <| by positivity
  · gcongr <;> linarith
  · apply inv_anti₀ <| by positivity
    calc _ ≤ 4 * u ^ 2 := le_of_le_of_eq (pow_le_pow_left₀ (by positivity) hshift 2) <| by ring
      _ ≤ _ := by
          have h4 : 4 ≤ u ^ 2 := by nlinarith
          nlinarith [sq_nonneg u]

/-- Split of the weighted integral of a shifted continuous function. -/
theorem wj_integral_split {h L c : ℝ} (hh : 0 < h) (hL : 1 ≤ L)
    (hc : |c| ≤ L / h) (F : ℝ → ℂ) (hF : Continuous F)
    (hFi : Integrable fun s => wt h s * ‖F s‖ ^ 2) :
    ∫ t, wj j h t * ‖F <| t + c‖ ^ 2 ≤
      (∫ s in (-(2 * L / h))..(2 * L / h), ‖F s‖ ^ 2) +
        ((1 + L) ^ (j - 4))⁻¹ * ∫ s, wt h s * ‖F s‖ ^ 2 := by
  have hLh : 0 ≤ L / h := by positivity
  set I := Set.Icc (-(L / h)) <| L / h with hI
  let g1 := I.indicator fun t => ‖F <| t + c‖ ^ 2
  let g2 := fun t => ((1 + L) ^ (j - 4))⁻¹ * (wt h (t + c) * ‖F <| t + c‖ ^ 2)
  have hFc : Continuous fun t => ‖F <| t + c‖ ^ 2 := by fun_prop
  have hg1 : Integrable g1 := (hFc.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hg2 : Integrable g2 := hFi.comp_add_right c |>.const_mul _
  have hpt : ∀ t, wj j h t * ‖F <| t + c‖ ^ 2 ≤ g1 t + g2 t := by
    intro t
    have hg1n : 0 ≤ g1 t := by
      simp only [g1, Set.indicator]; split_ifs <;> positivity
    have hg2n : 0 ≤ g2 t := by
      simp only [g2]; have := wt_nonneg h <| t + c; positivity
    by_cases ht : |t| ≤ L / h
    · have hmem : t ∈ I := abs_le.mp ht
      have : g1 t = ‖F <| t + c‖ ^ 2 := Set.indicator_of_mem hmem _
      have hw := wj_le_one j h t
      have : wj j h t * ‖F <| t + c‖ ^ 2 ≤ ‖F <| t + c‖ ^ 2 := by
        have := sq_nonneg ‖F <| t + c‖
        nlinarith [wj_nonneg j h t]
      linarith
    · rw [not_le] at ht
      have hw := wj_le_shift hj hh hL hc ht
      have : wj j h t * ‖F <| t + c‖ ^ 2 ≤ g2 t := by
        simp only [g2]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hw <| by positivity
      linarith
  have hmono : ∫ t, wj j h t * ‖F <| t + c‖ ^ 2 ≤ ∫ t, (g1 t + g2 t) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun t =>
      mul_nonneg (wj_nonneg j h t) <| by positivity) (hg1.add hg2)
      <| Filter.Eventually.of_forall hpt
  rw [integral_add hg1 hg2] at hmono
  refine hmono.trans <| add_le_add ?_ ?_
  · simp only [g1]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le <| by linarith,
      intervalIntegral.integral_comp_add_right (‖F ·‖ ^ 2) c]
    have hcabs := abs_le.mp hc
    have h2L : 2 * L / h = L / h + L / h := by ring
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) <| by linarith
    · exact Filter.Eventually.of_forall fun s => by positivity
    · exact hF.norm.pow 2 |>.intervalIntegrable _ _
  · simp only [g2]
    rw [integral_const_mul]
    apply le_of_eq
    congr 1
    exact integral_add_right_eq_self (fun s => wt h s * ‖F s‖ ^ 2) c

end

/-! The full integer factorization `w = m p_s p r` of a marked endpoint (paper
§4, four-factor endpoint): the endpoint times the residual mark sum is a
four-fold Dirichlet convolution. -/

/-! ### Group-part facts -/

/-! ### Endpoint coefficient functions -/

/-! ### The four-fold identity -/

/-! ### Rational phases by characters -/

open Classical Blueprint.Analytic

theorem e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  rw [show 2 * (Real.pi : ℂ) * ((k : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]

theorem e_add' (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e_periodic (a : ℝ) (k : ℤ) : e (a + k) = e a := by
  rw [e_add', e_int, mul_one]

variable (r : ℕ)

section
variable (u : ℤ) (χ : DirichletCharacter ℂ r) (k : ℕ)

/-- The character coefficient of the rational phase. -/
def cchi : ℂ :=
  ((Nat.totient r : ℂ))⁻¹ * ∑ a ∈ Finset.range r |>.filter fun a => Nat.Coprime a r,
    χ ((a : ZMod r)⁻¹) * e (u * a * k / r)

theorem norm_cchi_le : ‖cchi r u χ k‖ ≤ 1 := by
  unfold cchi
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hcard : (Finset.range r |>.filter (Nat.Coprime · r)).card = Nat.totient r := by
    rw [Nat.totient]
    congr 1
    ext a
    simp only [Finset.mem_filter]
    rw [Nat.coprime_comm]
  rcases Nat.eq_zero_or_pos <| Nat.totient r with h0 | hpos
  · rw [h0]; simp
  · rw [inv_mul_le_iff₀ <| by exact_mod_cast hpos, mul_one]
    calc _ ≤ ∑ _a ∈ Finset.range r |>.filter fun a => Nat.Coprime a r, (1 : ℝ) :=
        le_trans (norm_sum_le _ _) <| by
          apply Finset.sum_le_sum
          intro a _
          rw [norm_mul]
          have h1 := χ.norm_le_one <| (a : ZMod r)⁻¹
          rw [show ‖e <| u * a * k / r‖ = 1 by
            unfold e; rw [Complex.norm_exp]; simp, mul_one]; exact h1
      _ = _ := by rw [Finset.sum_const, hcard]; simp

end

/-- Character expansion of the rational phase on units. -/
theorem e_eq_sum_cchi (hr : 1 ≤ r) (u : ℤ) (v k : ℕ) (hv : Nat.Coprime v r) :
    e (u * (v * k : ℕ) / r) = ∑ χ : DirichletCharacter ℂ r, cchi r u χ k * χ (v : ZMod r) := by
  have : NeZero r := ⟨by omega⟩
  unfold cchi
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ a ∈ Finset.range r |>.filter (Nat.Coprime · r),
      ∑ χ : DirichletCharacter ℂ r, ((Nat.totient r : ℂ))⁻¹ * (χ ((a : ZMod r)⁻¹) *
        e (u * a * k / r)) * χ (v : ZMod r) =
      if a = v % r then e <| u * a * k / r else 0 := by
    intro a ha
    have horth := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (ZMod.isUnit_iff_coprime a r |>.mpr (Finset.mem_filter.mp ha).2) (v : ZMod r)
    have hrw : ∀ χ : DirichletCharacter ℂ r, ((Nat.totient r : ℂ))⁻¹ * (χ ((a : ZMod r)⁻¹) *
        e (u * a * k / r)) * χ (v : ZMod r) =
        ((Nat.totient r : ℂ))⁻¹ * e (u * a * k / r) * (χ ((a : ZMod r)⁻¹) * χ (v : ZMod r)) := by
      intro χ; ring
    rw [Finset.sum_congr rfl fun χ _ => hrw χ, ← Finset.mul_sum, horth]
    have hiff : (a : ZMod r) = (v : ZMod r) ↔ a = v % r := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt <| Finset.mem_range.mp
        (Finset.mem_filter.mp ha).1]
    have htot : (Nat.totient r : ℂ) ≠ 0 := by
      exact_mod_cast Nat.totient_pos.mpr (by omega) |>.ne'
    by_cases h : a = v % r
    · rw [ite_eq_left <| hiff.mpr h, ite_eq_left h]; field_simp
    · simp [*]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  rw [ite_eq_left <| by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr <| Nat.mod_lt _ <| by omega, ?_⟩
    show Nat.gcd (v % r) r = 1
    rw [← Nat.gcd_rec r v]
    exact hv.symm]
  -- periodicity
  have hdecomp : (u : ℝ) * ((v * k : ℕ) : ℝ) / r =
      (u : ℝ) * ((v % r : ℕ) : ℝ) * k / r + ((u * ((v / r : ℕ) : ℤ) * k : ℤ) : ℝ) := by
    have hv' : (v : ℝ) = ((v % r : ℕ) : ℝ) + r * ((v / r : ℕ) : ℝ) := by
      exact_mod_cast Nat.mod_add_div v r |>.symm
    have hrpos : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [hv']
    field_simp
  rw [hdecomp, e_periodic]

end Erdos821.P5Marked
