module
public import GuthMaynard.NativeSource.GuthMaynard.ZetaBounds
public import GuthMaynard.NativeSource.GuthMaynard.WeylZeta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

@[expose] public section

open Real Complex Finset Set Filter MeasureTheory
open GuthMaynard.NativeMoment
open scoped BigOperators InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace MathCollab.Density

/-! ## Second-order Euler–Maclaurin truncation for `riemannZeta` (replaces `ZetaAppendix`) -/

private lemma hasDerivAt_cpow_ofReal {s : ℂ} {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ s) (s * (t : ℂ) ^ (s - 1)) t := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ s) (s * (t : ℂ) ^ (s - 1)) (t : ℂ) := by
    have h := (hasDerivAt_id (t : ℂ)).cpow_const (c := s) (Or.inl (by simpa using ht))
    simpa [mul_comm] using h
  simpa using h1.comp_ofReal

private lemma integral_fract_Ioc_nat {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    -s * (∫ t in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      ((n + 1 : ℕ) : ℂ) ^ (-s) + ((n + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1) -
        (n : ℂ) ^ (1 - s) / (s - 1) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hs1'  := sub_ne_zero.mpr hs1.symm
  have hs1''  := sub_ne_zero.mpr hs1
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hab : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcongr : ∫ t in Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((t - (n : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hne : ∀ᵐ t ∂volume, t ≠ ((n + 1 : ℕ) : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with t htn ht
    have htlt : t < (n : ℝ) + 1 := by
      have : t < ((n + 1 : ℕ) : ℝ) := lt_of_le_of_ne ht.2 htn
      push_cast at this; exact this
    have hfl  := Int.floor_eq_iff.mpr ⟨by exact_mod_cast ht.1.le, by exact_mod_cast htlt⟩
    rw [Int.fract, hfl]; simp
  rw [hcongr]
  let F : ℝ → ℂ := fun t => (t : ℂ) ^ (1 - s) / (1 - s) + (n : ℂ) * (t : ℂ) ^ (-s) / s
  have hF : ∀ t ∈ uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt F (((t - (n : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hnR ht.1
    have htC  := Complex.ofReal_ne_zero.mpr ht0.ne'
    have h1 := ((hasDerivAt_cpow_ofReal (s := 1 - s) ht0).div_const (1 - s))
    have h2 := (((hasDerivAt_cpow_ofReal (s := -s) ht0).const_mul (n : ℂ)).div_const s)
    convert h1.add h2 using 1
    rw [show (1 - s) - 1 = -s by ring, show -s - 1 = -(s + 1) by ring]
    have htc : (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      simpa [Complex.cpow_one, show (1 : ℂ) + -(s + 1) = -s by ring] using
        Complex.cpow_add (1 : ℂ) (-(s + 1)) htC
    push_cast; rw [htc]; field_simp [hs0, hs1']; ring
  have hint : IntervalIntegrable (fun t : ℝ => ((t - (n : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    refine (Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.sub continuousOn_const)).mul ?_
    intro t ht
    have ht0  := lt_of_lt_of_le hnR ht.1
    exact ((Complex.continuousAt_ofReal_cpow_const t _ (Or.inr ht0.ne')).comp continuousAt_id).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp only [F]
  have hn1C : (((n + 1 : ℕ) : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by norm_cast
  have hnC : ((n : ℝ) : ℂ) = (n : ℂ) := by norm_cast
  rw [hn1C, hnC]
  have hpow1 : ((n + 1 : ℕ) : ℂ) ^ (1 - s) = ((n + 1 : ℕ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simpa [Complex.cpow_one, show (1 : ℂ) + -s = 1 - s by ring] using
      Complex.cpow_add (1 : ℂ) (-s) hne
  have hpow0 : (n : ℂ) ^ (1 - s) = (n : ℂ) * (n : ℂ) ^ (-s) := by
    have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simpa [Complex.cpow_one, show (1 : ℂ) + -s = 1 - s by ring] using
      Complex.cpow_add (1 : ℂ) (-s) hne
  rw [hpow1, hpow0, show (1 : ℂ) - s = -(s - 1) by ring]
  field_simp [hs0, hs1'']
  push_cast
  ring

private lemma norm_integral_fract_sub_half_Ioc_nat {s : ℂ} {m : ℕ} (hm : 1 ≤ m) :
    ‖∫ t in Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ),
        (((Int.fract t - 1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖ ≤
      ‖s + 1‖ / 8 * ∫ t in Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ), t ^ (-s.re - 2) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hab : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcongr : ∫ t in Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ),
        (((Int.fract t - 1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ),
        (((t - (m : ℝ) - 1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hne : ∀ᵐ t ∂volume, t ≠ ((m + 1 : ℕ) : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with t htm ht
    have htlt : t < (m : ℝ) + 1 := by
      have : t < ((m + 1 : ℕ) : ℝ) := lt_of_le_of_ne ht.2 htm
      push_cast at this; exact this
    have hfl  := Int.floor_eq_iff.mpr ⟨by exact_mod_cast ht.1.le, by exact_mod_cast htlt⟩
    rw [Int.fract, hfl]; simp
  rw [hcongr]
  let P : ℝ → ℂ := fun t => (((t - (m : ℝ)) * (t - (m : ℝ) - 1) / 2 : ℝ) : ℂ)
  let P' : ℝ → ℂ := fun t => ((t - (m : ℝ) - 1 / 2 : ℝ) : ℂ)
  let v : ℝ → ℂ := fun t => (t : ℂ) ^ (-(s + 1))
  let v' : ℝ → ℂ := fun t => (-(s + 1)) * (t : ℂ) ^ (-(s + 2))
  have hP : ∀ t ∈ uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ), HasDerivAt P (P' t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x - (m : ℝ)) 1 t := (hasDerivAt_id t).sub_const (m : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => x - (m : ℝ) - 1) 1 t := h1.sub_const 1
    have hr : HasDerivAt (fun x : ℝ => (x - (m : ℝ)) * (x - (m : ℝ) - 1) / 2) (t - (m : ℝ) - 1 / 2) t := by
      convert (h1.mul h2).div_const 2 using 1
      ring
    exact hr.ofReal_comp
  have hv : ∀ t ∈ uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ), HasDerivAt v (v' t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht0  := lt_of_lt_of_le hmR ht.1
    have h := hasDerivAt_cpow_ofReal (s := -(s + 1)) ht0
    convert h using 1; dsimp [v']; congr 2; ring
  have hP'_int : IntervalIntegrable P' volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
    exact (Complex.continuous_ofReal.comp (by fun_prop)).intervalIntegrable _ _
  have hv'_int : IntervalIntegrable v' volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab (continuousOn_const.mul ?_)
    intro t ht
    have ht0  := lt_of_lt_of_le hmR ht.1
    exact ((Complex.continuousAt_ofReal_cpow_const t _ (Or.inr ht0.ne')).comp continuousAt_id).continuousWithinAt
  have hibp_raw := intervalIntegral.integral_mul_deriv_eq_deriv_mul hP hv hP'_int hv'_int
  have hPm : P (m : ℝ) = 0 := by simp [P]
  have hPm1 : P ((m + 1 : ℕ) : ℝ) = 0 := by simp [P]
  have hibp : ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), P' t * v t =
      -(∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), P t * v' t) := by grind
  change ‖∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), P' t * v t‖ ≤ _
  rw [hibp, norm_neg]
  calc ‖∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), P t * v' t‖
      ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), ‖P t * v' t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (‖s + 1‖ / 8) * t ^ (-s.re - 2) := by
        refine intervalIntegral.integral_mono_on hab ?_ ?_ fun t ht => ?_
        · refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
          refine ContinuousOn.norm ?_
          refine (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn.mul (continuousOn_const.mul ?_)
          intro t ht
          have ht0  := lt_of_lt_of_le hmR ht.1
          exact ((Complex.continuousAt_ofReal_cpow_const t _ (Or.inr ht0.ne')).comp continuousAt_id).continuousWithinAt
        · refine ContinuousOn.intervalIntegrable_of_Icc hab (continuousOn_const.mul ?_)
          intro t ht
          exact (Real.continuousAt_rpow_const t _ (Or.inl (lt_of_lt_of_le hmR ht.1).ne')).continuousWithinAt
        · have ht0 : 0 < t := lt_of_lt_of_le hmR ht.1
          have ht1 : t ≤ (m : ℝ) + 1 := by exact_mod_cast ht.2
          have hPbd : ‖P t‖ ≤ 1 / 8 := by
            dsimp [P]; rw [Complex.norm_real, Real.norm_eq_abs]
            have h1 : 0 ≤ t - (m : ℝ) := by linarith [ht.1]
            have h2 : 0 ≤ (m : ℝ) + 1 - t := by linarith
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((t - (m : ℝ)) - 1 / 2)]
          rw [norm_mul]
          dsimp [v']
          rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          have hre : (-(s + 2)).re = -s.re - 2 := by simp; ring
          rw [hre]
          have hnn : 0 ≤ ‖s + 1‖ * t ^ (-s.re - 2) := by positivity
          calc ‖P t‖ * (‖s + 1‖ * t ^ (-s.re - 2))
              ≤ (1 / 8) * (‖s + 1‖ * t ^ (-s.re - 2)) := mul_le_mul_of_nonneg_right hPbd hnn
            _ = ‖s + 1‖ / 8 * t ^ (-s.re - 2) := by ring
    _ = ‖s + 1‖ / 8 * ∫ t in Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ), t ^ (-s.re - 2) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab]

/-- Second-order Euler–Maclaurin truncation for `riemannZeta` on `Re(s) > 0, s ≠ 1`. -/
theorem riemannZeta_eulerMaclaurin_truncation {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) -
        (N : ℂ) ^ (1 - s) / (s - 1)‖ ≤
      (1 / 2) * (N : ℝ) ^ (-s.re) +
        ‖s‖ * ‖s + 1‖ / (8 * (s.re + 1)) * (N : ℝ) ^ (-s.re - 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hs1'  := sub_ne_zero.mpr hs1
  have hint1 := integrableOn_abelZetaRemainder_integrand hs
  have hsplit : ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (∫ t in Ioc (1 : ℝ) (N : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) +
        (∫ t in Ioi (N : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    rw [← Ioc_union_Ioi_eq_Ioi hN1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint1.mono_set Ioc_subset_Ioi_self) (hint1.mono_set (Ioi_subset_Ioi hN1))]
  have hfin : -s * (∫ t in Ioc (1 : ℝ) (N : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) - s / (s - 1) := by
    clear hNpos hN1 hsplit
    induction N, hN using Nat.le_induction with
    | base =>
      simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton, Complex.one_cpow]
      rw [Set.Ioc_self, setIntegral_empty, mul_zero]
      field_simp [hs1']; ring
    | succ k hk ih =>
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hkk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hu  :=
        (Ioc_union_Ioc_eq_Ioc hk1 hkk).symm
      rw [hu, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint1.mono_set Ioc_subset_Ioi_self)
        (hint1.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hk1))), mul_add, ih,
        integral_fract_Ioc_nat hs hs1 hk]
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      ring
  have hrem : riemannZeta s - (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) - (N : ℂ) ^ (1 - s) / (s - 1) =
      -s * ∫ t in Ioi (N : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    rw [riemannZeta_eq_abel hs hs1, abelZetaRemainder_eq_integral hs, hsplit]
    linear_combination hfin
  rw [hrem]
  have hhalf_int : IntegrableOn (fun t : ℝ => ((1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (N : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt (by simp; linarith) hNpos).const_mul _
  have htail_int : IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (N : ℝ)) :=
    hint1.mono_set (Ioi_subset_Ioi hN1)
  have hdiff_int : IntegrableOn (fun t : ℝ => (((Int.fract t - 1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))) (Ioi (N : ℝ)) := by
    refine (htail_int.sub hhalf_int).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul]
  have hsplit2 : ∫ t in Ioi (N : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (∫ t in Ioi (N : ℝ), (((Int.fract t - 1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))) +
        (∫ t in Ioi (N : ℝ), ((1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    rw [← integral_add hdiff_int hhalf_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [Complex.ofReal_sub, sub_mul]; ring
  have hhalf_val : -s * ∫ t in Ioi (N : ℝ), ((1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      -(1 / 2 : ℂ) * (N : ℂ) ^ (-s) := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt (by simp; linarith) hNpos]
    rw [show -(s + 1) + 1 = -s by ring]
    have hNC : ((N : ℝ) : ℂ) = (N : ℂ) := by norm_cast
    rw [hNC]; push_cast; field_simp [hs0]
  rw [hsplit2, mul_add, hhalf_val]
  have htri := norm_add_le
    (-s * ∫ t in Ioi (N : ℝ), (((Int.fract t - 1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))))
    (-(1 / 2 : ℂ) * (N : ℂ) ^ (-s))
  have hhalf_norm : ‖-(1 / 2 : ℂ) * (N : ℂ) ^ (-s)‖ = (1 / 2) * (N : ℝ) ^ (-s.re) := by
    rw [norm_mul, norm_neg, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    simp
  have hunion : Ioi (N : ℝ) = ⋃ k : ℕ, Ioc ((N + k : ℕ) : ℝ) (((N + k) + 1 : ℕ) : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro ht
      have hceil_gt  := Nat.lt_ceil.mpr ht
      refine ⟨⌈t⌉₊ - 1 - N, ?_, ?_⟩
      · have heq : N + (⌈t⌉₊ - 1 - N) = ⌈t⌉₊ - 1 := by omega
        rw [heq]
        by_contra hle; push Not at hle
        have : ⌈t⌉₊ ≤ ⌈t⌉₊ - 1 := Nat.ceil_le.mpr hle
        omega
      · have heq : N + (⌈t⌉₊ - 1 - N) + 1 = ⌈t⌉₊ := by omega
        rw [heq]; exact Nat.le_ceil t
    · rintro ⟨k, h1, _⟩; exact lt_of_le_of_lt (by exact_mod_cast Nat.le_add_right N k) h1
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => Ioc ((N + k : ℕ) : ℝ) (((N + k) + 1 : ℕ) : ℝ)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (((N + i) + 1 : ℕ) : ℝ) ≤ ((N + j : ℕ) : ℝ) := by exact_mod_cast (show N + i + 1 ≤ N + j by omega)
      linarith [hxi.2, hxj.1]
    · have : (((N + j) + 1 : ℕ) : ℝ) ≤ ((N + i : ℕ) : ℝ) := by exact_mod_cast (show N + j + 1 ≤ N + i by omega)
      linarith [hxj.2, hxi.1]
  have hsum_diff : HasSum
      (fun k : ℕ => ∫ t in Ioc ((N + k : ℕ) : ℝ) (((N + k) + 1 : ℕ) : ℝ),
        (((Int.fract t - 1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))))
      (∫ t in Ioi (N : ℝ), (((Int.fract t - 1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))) := by
    rw [hunion]
    exact hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hdisj (hunion ▸ hdiff_int)
  have hrpow_int : IntegrableOn (fun t : ℝ => t ^ (-s.re - 2)) (Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
  have hsum_rpow : HasSum
      (fun k : ℕ => ∫ t in Ioc ((N + k : ℕ) : ℝ) (((N + k) + 1 : ℕ) : ℝ), t ^ (-s.re - 2))
      (∫ t in Ioi (N : ℝ), t ^ (-s.re - 2)) := by
    rw [hunion]
    exact hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hdisj (hunion ▸ hrpow_int)
  have hbound_k : ∀ k : ℕ,
      ‖∫ t in Ioc ((N + k : ℕ) : ℝ) (((N + k) + 1 : ℕ) : ℝ),
          (((Int.fract t - 1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖ ≤
        (‖s + 1‖ / 8) * ∫ t in Ioc ((N + k : ℕ) : ℝ) (((N + k) + 1 : ℕ) : ℝ), t ^ (-s.re - 2) :=
    fun k => norm_integral_fract_sub_half_Ioc_nat (by omega)
  have hsum_norm  :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound_k (hsum_rpow.summable.mul_left _)
  have hdiff_bound : ‖∫ t in Ioi (N : ℝ),
        (((Int.fract t - 1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖ ≤
      (‖s + 1‖ / (8 * (s.re + 1))) * (N : ℝ) ^ (-s.re - 1) := by
    rw [← hsum_diff.tsum_eq]
    calc ‖∑' k : ℕ, ∫ t in Ioc ((N + k : ℕ) : ℝ) (((N + k) + 1 : ℕ) : ℝ),
            (((Int.fract t - 1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖
        ≤ ∑' k : ℕ, ‖∫ t in Ioc ((N + k : ℕ) : ℝ) (((N + k) + 1 : ℕ) : ℝ),
            (((Int.fract t - 1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, (‖s + 1‖ / 8) *
            ∫ t in Ioc ((N + k : ℕ) : ℝ) (((N + k) + 1 : ℕ) : ℝ), t ^ (-s.re - 2) :=
          hsum_norm.tsum_le_tsum hbound_k (hsum_rpow.summable.mul_left _)
      _ = (‖s + 1‖ / 8) * ∫ t in Ioi (N : ℝ), t ^ (-s.re - 2) := by
          rw [tsum_mul_left, hsum_rpow.tsum_eq]
      _ = (‖s + 1‖ / 8) * ((N : ℝ) ^ (-s.re - 1) / (s.re + 1)) := by
          rw [integral_Ioi_rpow_of_lt (by linarith) hNpos, show -s.re - 2 + 1 = -(s.re + 1) by ring,
            neg_div_neg_eq, show -(s.re + 1) = -s.re - 1 by ring]
      _ = (‖s + 1‖ / (8 * (s.re + 1))) * (N : ℝ) ^ (-s.re - 1) := by field_simp
  calc ‖-s * (∫ t in Ioi (N : ℝ), (((Int.fract t - 1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))) +
          -(1 / 2 : ℂ) * (N : ℂ) ^ (-s)‖
      ≤ ‖-s * (∫ t in Ioi (N : ℝ), (((Int.fract t - 1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))))‖ +
          ‖-(1 / 2 : ℂ) * (N : ℂ) ^ (-s)‖ := htri
    _ = ‖s‖ * ‖∫ t in Ioi (N : ℝ), (((Int.fract t - 1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖ +
          (1 / 2) * (N : ℝ) ^ (-s.re) := by rw [norm_mul, norm_neg, hhalf_norm]
    _ ≤ ‖s‖ * ((‖s + 1‖ / (8 * (s.re + 1))) * (N : ℝ) ^ (-s.re - 1)) +
          (1 / 2) * (N : ℝ) ^ (-s.re) := by gcongr
    _ = (1 / 2) * (N : ℝ) ^ (-s.re) +
          ‖s‖ * ‖s + 1‖ / (8 * (s.re + 1)) * (N : ℝ) ^ (-s.re - 1) := by ring

/-! # Direct Weyl bound `|ζ(1/2 + it)| ≤ C (1 + |t|)^(1/6 + η₀)` from `GuthMaynard.NativeSource` -/

private lemma sum_inv_sqrt_Icc_le (H : ℕ) :
    ∑ r ∈ Finset.Icc 1 H, (1 : ℝ) / Real.sqrt r ≤ 2 * Real.sqrt H := by
  induction H with
  | zero => simp
  | succ k ih =>
    have hmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hset : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp; omega
    rw [hset, Finset.sum_insert hmem]
    have hpos : (0 : ℝ) < Real.sqrt (k + 1 : ℕ) := Real.sqrt_pos.mpr (by positivity)
    have hstep : (1 : ℝ) / Real.sqrt (k + 1 : ℕ) ≤
        2 * Real.sqrt (k + 1 : ℕ) - 2 * Real.sqrt k := by
      rw [div_le_iff₀ hpos]
      have hsq1 : Real.sqrt (k + 1 : ℕ) ^ 2 = (k : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
      have hsq0 : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
      have hle : Real.sqrt k ≤ Real.sqrt (k + 1 : ℕ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      have hprod : Real.sqrt (k + 1 : ℕ) * Real.sqrt k ≤ Real.sqrt (k + 1 : ℕ) ^ 2 - 1 / 2 := by
        nlinarith [sq_nonneg (Real.sqrt (k + 1 : ℕ) - Real.sqrt k)]
      nlinarith
    linarith

/-- Averaged Weyl differencing on `[A, A + N)` for `Y ≤ A ≤ Y^2`, `t = Y^3`, `N ≤ A`. -/
private lemma norm_logarithmicSum_weyl_mid
    {Y : ℝ} {A N : ℕ} (hY : 2 ≤ Y) (hA : 0 < A) (hYA : Y ≤ A)
    (hAY2 : (A : ℝ) ≤ Y ^ 2) (hNA : N ≤ A) :
    ‖logarithmicSum (Y ^ 3) A (A + N)‖ ≤ 30 * Real.sqrt ((A : ℝ) * Y) := by
  set H : ℕ := Nat.floor ((A : ℝ) / Y)
  have hYpos : 0 < Y := by linarith
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA
  have hH_pos : 0 < H := Nat.floor_pos.mpr ((one_le_div hYpos).mpr hYA)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH_pos
  have hHY : (H : ℝ) * Y ≤ A := (le_div_iff₀ hYpos).mp (Nat.floor_le (div_nonneg hApos.le hYpos.le))
  have hAHY : (A : ℝ) ≤ 2 * (H : ℝ) * Y := by
    have hlt := Nat.lt_floor_add_one ((A : ℝ) / Y)
    have h1 : (1 : ℝ) ≤ H := by exact_mod_cast hH_pos
    have := (div_le_iff₀ hYpos).mp (show (A : ℝ) / Y ≤ 2 * H by linarith)
    linarith
  have hH_le_A : H ≤ A := by
    have : (H : ℝ) ≤ A := by nlinarith
    exact_mod_cast this
  by_cases hHN : H ≤ N
  · let s : Finset ℤ := Finset.Ico (-(H : ℤ)) (N : ℤ)
    let rset : Finset ℕ := Finset.range H
    let b : ℤ → ℕ → ℂ := fun n h => paddedShift (integerLogarithmicTerm (Y ^ 3) A) N n h
    let S : ℂ := ∑ n ∈ Finset.Ico (0 : ℤ) N, integerLogarithmicTerm (Y ^ 3) A n
    have hS_eq : S = logarithmicSum (Y ^ 3) A (A + N) := integerLogarithmicSum_eq (Y ^ 3) A N
    have hsum_u : ∑ n ∈ s, ∑ h ∈ rset, b n h = H • S := by
      rw [Finset.sum_comm]
      have h1 : ∀ h ∈ rset, ∑ n ∈ s, b n h = S := fun h hh =>
        sum_paddedShift_eq _ N H h (Finset.mem_range.mp hh)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range]
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq s (fun n => ∑ h ∈ rset, b n h)
    rw [hsum_u, RCLike.norm_nsmul ℂ, nsmul_eq_mul] at hcs
    have hexpand : ∑ n ∈ s, ‖∑ h ∈ rset, b n h‖ ^ 2 =
        ∑ h ∈ rset, ∑ k ∈ rset, ∑ n ∈ s, ⟪b n h, b n k⟫_ℝ := by
      simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro h _
      rw [Finset.sum_comm]
    rw [hexpand] at hcs
    have hdiag : ∀ h ∈ rset, ∑ n ∈ s, ⟪b n h, b n h⟫_ℝ ≤ (N : ℝ) := by
      intro h hh
      simp_rw [real_inner_self_eq_norm_sq]
      rw [sum_norm_sq_paddedShift_eq _ N H h (Finset.mem_range.mp hh)]
      calc ∑ m ∈ Finset.Ico (0 : ℤ) N, ‖integerLogarithmicTerm (Y ^ 3) A m‖ ^ 2
          ≤ ∑ _m ∈ Finset.Ico (0 : ℤ) N, (1 : ℝ) := Finset.sum_le_sum fun m _ => by
            unfold integerLogarithmicTerm; simp
        _ = (N : ℝ) := by simp [Int.card_Ico]
    have hoff : ∀ h ∈ rset, ∀ k ∈ rset, h ≠ k →
        ∑ n ∈ s, ⟪b n h, b n k⟫_ℝ ≤
          32 * Y + 52 * ((A : ℝ) * Real.sqrt (A : ℝ) / (Y * Real.sqrt Y)) *
            ((1 : ℝ) / Real.sqrt (shiftDistance h k)) := by
      intro h hh k hk hne
      have hre : ∑ n ∈ s, ⟪b n h, b n k⟫_ℝ = (∑ n ∈ s, star (b n h) * b n k).re := by
        rw [Complex.re_sum]; apply Finset.sum_congr rfl; intro n _; simp; ring
      rw [hre]
      have hle_corr : (∑ n ∈ s, star (b n h) * b n k).re ≤
          logarithmicCorrelationBound (Y ^ 3) A N (shiftDistance h k) :=
        (Complex.re_le_norm _).trans
          (padded_logarithmic_correlation_norm_le (Y ^ 3) A N H h k (by positivity) hApos
            hHN (by exact_mod_cast hNA) (Finset.mem_range.mp hh) (Finset.mem_range.mp hk) hne)
      refine hle_corr.trans ?_
      set r : ℕ := shiftDistance h k
      have hr_pos : 0 < r := by dsimp [r, shiftDistance]; omega
      have hr_le : r ≤ H := by
        have := Finset.mem_range.mp hh; have := Finset.mem_range.mp hk
        dsimp [r, shiftDistance]; omega
      have hrR_pos : (0 : ℝ) < r := by exact_mod_cast hr_pos
      have hrR_le : (r : ℝ) ≤ H := by exact_mod_cast hr_le
      unfold logarithmicCorrelationBound
      set q : ℝ := Y ^ 3 * (r : ℝ) / (8 * (A : ℝ) ^ 3)
      have hq_pos : 0 < q := by positivity
      have hM_le : ((N - r - 1 : ℕ) : ℝ) ≤ A := by
        have : N - r - 1 ≤ A := by omega
        exact_mod_cast this
      have hfac1 : ((N - r - 1 : ℕ) : ℝ) * (4 * Y ^ 3 * (r : ℝ) / (A : ℝ) ^ 3) / (2 * Real.pi) + 2 ≤
          Y ^ 3 * (r : ℝ) / (A : ℝ) ^ 2 + 2 := by
        have h1 : ((N - r - 1 : ℕ) : ℝ) * (4 * Y ^ 3 * (r : ℝ) / (A : ℝ) ^ 3) ≤
            4 * Y ^ 3 * (r : ℝ) / (A : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hM_le (by positivity : 0 ≤ 4 * Y ^ 3 * (r : ℝ) / (A : ℝ) ^ 3)
          exact this.trans_eq (by field_simp)
        have hpi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have h2 : (4 * Y ^ 3 * (r : ℝ) / (A : ℝ) ^ 2) / (2 * Real.pi) ≤ Y ^ 3 * (r : ℝ) / (A : ℝ) ^ 2 := by
          rw [div_le_iff₀ Real.two_pi_pos]
          have hmul := mul_le_mul_of_nonneg_left hpi (show 0 ≤ Y ^ 3 * (r : ℝ) / (A : ℝ) ^ 2 by positivity)
          rw [show 4 * Y ^ 3 * (r : ℝ) / (A : ℝ) ^ 2 = Y ^ 3 * (r : ℝ) / (A : ℝ) ^ 2 * 4 by ring]
          exact hmul
        have h3 := (div_le_div_of_nonneg_right h1 Real.two_pi_pos.le).trans h2
        linarith
      have hsqrt_q : Real.sqrt q = (Y * Real.sqrt Y * Real.sqrt r) / (Real.sqrt 8 * (A : ℝ) * Real.sqrt A) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        have hY3 : Real.sqrt (Y ^ 3) = Y * Real.sqrt Y := by
          rw [show Y ^ 3 = Y ^ 2 * Y by ring, Real.sqrt_mul (sq_nonneg Y), Real.sqrt_sq hYpos.le]
        have hA3 : Real.sqrt ((A : ℝ) ^ 3) = (A : ℝ) * Real.sqrt A := by
          rw [show (A : ℝ) ^ 3 = (A : ℝ) ^ 2 * (A : ℝ) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hApos.le]
        rw [hY3, hA3]; ring
      have hinv_q : 1 / Real.sqrt q ≤ 3 * ((A : ℝ) * Real.sqrt A / (Y * Real.sqrt Y)) * (1 / Real.sqrt r) := by
        rw [hsqrt_q, one_div_div]
        have h8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hrew : Real.sqrt 8 * (A : ℝ) * Real.sqrt A / (Y * Real.sqrt Y * Real.sqrt r) =
            Real.sqrt 8 * ((A : ℝ) * Real.sqrt A / (Y * Real.sqrt Y)) * (1 / Real.sqrt r) := by
          field_simp
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (by positivity)) (by positivity)
      have hfac2 : 2 * Real.pi / Real.sqrt q + 2 * (Real.sqrt q / q + 1) ≤
          26 * ((A : ℝ) * Real.sqrt A / (Y * Real.sqrt Y)) * (1 / Real.sqrt r) + 2 := by
        have hsq_div : Real.sqrt q / q = 1 / Real.sqrt q := by
          rw [div_eq_div_iff hq_pos.ne' (Real.sqrt_pos.mpr hq_pos).ne', one_mul, Real.mul_self_sqrt hq_pos.le]
        rw [hsq_div]
        have hpi : 2 * Real.pi + 2 ≤ 26 / 3 := by linarith [Real.pi_lt_d2]
        have hrew : 2 * Real.pi / Real.sqrt q + 2 * (1 / Real.sqrt q + 1) =
            (2 * Real.pi + 2) * (1 / Real.sqrt q) + 2 := by ring
        rw [hrew]
        have h1 := mul_le_mul hpi hinv_q (by positivity) (by norm_num)
        linarith
      have hmul := mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
      refine hmul.trans ?_
      have ht1 : (Y ^ 3 * (r : ℝ) / (A : ℝ) ^ 2) *
          (26 * ((A : ℝ) * Real.sqrt A / (Y * Real.sqrt Y)) * (1 / Real.sqrt r)) ≤ 26 * Y := by
        have hrew : (Y ^ 3 * (r : ℝ) / (A : ℝ) ^ 2) *
            (26 * ((A : ℝ) * Real.sqrt A / (Y * Real.sqrt Y)) * (1 / Real.sqrt r)) =
            26 * Y * (Y * Real.sqrt r / (Real.sqrt Y * Real.sqrt A)) := by
          have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hApos.le
          have hsqY : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hYpos.le
          have hsqr : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hrR_pos.le
          field_simp [hApos.ne', hYpos.ne', (Real.sqrt_pos.mpr hApos).ne',
            (Real.sqrt_pos.mpr hYpos).ne', (Real.sqrt_pos.mpr hrR_pos).ne']
          nlinarith [hsqA, hsqY, hsqr]
        rw [hrew]
        have hle1 : Y * Real.sqrt r / (Real.sqrt Y * Real.sqrt A) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hrA : (r : ℝ) * Y ≤ A := (mul_le_mul_of_nonneg_right hrR_le hYpos.le).trans hHY
          have hsq : (Y * Real.sqrt r) ^ 2 ≤ (Real.sqrt Y * Real.sqrt A) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hrR_pos.le, Real.sq_sqrt hYpos.le, Real.sq_sqrt hApos.le]
            nlinarith
          exact le_of_sq_le_sq hsq (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hle1 (by positivity)]
      have ht2 : (Y ^ 3 * (r : ℝ) / (A : ℝ) ^ 2) * 2 ≤ 2 * Y := by
        have h1 : (r : ℝ) * Y ≤ A := (mul_le_mul_of_nonneg_right hrR_le hYpos.le).trans hHY
        rw [mul_comm, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hApos)]
        have h2 : Y ^ 2 * ((r : ℝ) * Y) ≤ Y ^ 2 * (A : ℝ) := mul_le_mul_of_nonneg_left h1 (sq_nonneg Y)
        have h3 : Y ^ 2 * (A : ℝ) ≤ Y * (A : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hYA (mul_nonneg hYpos.le hApos.le); linarith
        linarith [show Y ^ 2 * ((r : ℝ) * Y) = Y ^ 3 * (r : ℝ) by ring]
      linarith
    have hrow : ∀ h ∈ rset, ∑ k ∈ rset, ∑ n ∈ s, ⟪b n h, b n k⟫_ℝ ≤
        (N : ℝ) + (H : ℝ) * (32 * Y) +
          52 * ((A : ℝ) * Real.sqrt A / (Y * Real.sqrt Y)) * (4 * Real.sqrt H) := by
      intro h hh
      have hterm : ∀ k ∈ rset, ∑ n ∈ s, ⟪b n h, b n k⟫_ℝ ≤
          (if k = h then (N : ℝ) else 0) + 32 * Y +
            52 * ((A : ℝ) * Real.sqrt A / (Y * Real.sqrt Y)) *
              (if k = h then 0 else (1 : ℝ) / Real.sqrt (shiftDistance h k)) := by
        intro k hk
        by_cases hkh : k = h
        · subst hkh; simp only [ite_true, mul_zero, add_zero]
          linarith [hdiag k hk]
        · simp only [ite_false, hkh, zero_add]
          exact hoff h hh k hk (Ne.symm hkh)
      have hinv_sum : ∑ k ∈ rset, (if k = h then (0 : ℝ) else 1 / Real.sqrt (shiftDistance h k)) ≤
          4 * Real.sqrt H := by
        have hrew_ite : ∑ k ∈ rset, (if k = h then (0 : ℝ) else 1 / Real.sqrt (shiftDistance h k)) =
            ∑ k ∈ rset.filter (· ≠ h), (1 : ℝ) / Real.sqrt (shiftDistance h k) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro k _; by_cases hkh : k = h <;> simp [hkh]
        rw [hrew_ite]
        have hsplit : ∑ k ∈ rset.filter (· ≠ h), (1 : ℝ) / Real.sqrt (shiftDistance h k) ≤
            (∑ k ∈ rset.filter (· < h), (1 : ℝ) / Real.sqrt ((h - k : ℕ) : ℝ)) +
            (∑ k ∈ rset.filter (h < ·), (1 : ℝ) / Real.sqrt ((k - h : ℕ) : ℝ)) := by
          have hsub : rset.filter (· ≠ h) ⊆ rset.filter (· < h) ∪ rset.filter (h < ·) := by
            intro k hk; rw [Finset.mem_filter] at hk
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            rcases lt_or_gt_of_ne hk.2 with hlt | hgt
            · exact Or.inl ⟨hk.1, hlt⟩
            · exact Or.inr ⟨hk.1, hgt⟩
          have hdisj : Disjoint (rset.filter (· < h)) (rset.filter (h < ·)) := by
            rw [Finset.disjoint_left]; intro k hk1 hk2
            have := (Finset.mem_filter.mp hk1).2; have := (Finset.mem_filter.mp hk2).2; omega
          calc ∑ k ∈ rset.filter (· ≠ h), (1 : ℝ) / Real.sqrt (shiftDistance h k)
              ≤ ∑ k ∈ rset.filter (· < h) ∪ rset.filter (h < ·),
                  (1 : ℝ) / Real.sqrt (shiftDistance h k) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ = (∑ k ∈ rset.filter (· < h), (1 : ℝ) / Real.sqrt (shiftDistance h k)) +
                (∑ k ∈ rset.filter (h < ·), (1 : ℝ) / Real.sqrt (shiftDistance h k)) :=
                Finset.sum_union hdisj
            _ = _ := by
                congr 1
                · apply Finset.sum_congr rfl; intro k hk
                  have := (Finset.mem_filter.mp hk).2
                  simp [shiftDistance, Nat.sub_eq_zero_of_le (le_of_lt this)]
                · apply Finset.sum_congr rfl; intro k hk
                  have := (Finset.mem_filter.mp hk).2
                  simp [shiftDistance, Nat.sub_eq_zero_of_le (le_of_lt this)]
        have hlo_le : ∑ k ∈ rset.filter (· < h), (1 : ℝ) / Real.sqrt ((h - k : ℕ) : ℝ) ≤
            ∑ r ∈ Finset.Icc 1 H, (1 : ℝ) / Real.sqrt r := by
          have hinj : Set.InjOn (fun k : ℕ => h - k) (rset.filter (· < h) : Set ℕ) := by
            intro a ha b hb hab
            dsimp only at hab
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega
          have himg := Finset.sum_image (f := fun r : ℕ => (1 : ℝ) / Real.sqrt (r : ℝ)) hinj
          rw [← himg]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro r hr; rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
          have hk' := Finset.mem_filter.mp hk
          have hh' := Finset.mem_range.mp hh
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hhi_le : ∑ k ∈ rset.filter (h < ·), (1 : ℝ) / Real.sqrt ((k - h : ℕ) : ℝ) ≤
            ∑ r ∈ Finset.Icc 1 H, (1 : ℝ) / Real.sqrt r := by
          have hinj : Set.InjOn (fun k : ℕ => k - h) (rset.filter (h < ·) : Set ℕ) := by
            intro a ha b hb hab
            dsimp only at hab
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega
          have himg := Finset.sum_image (f := fun r : ℕ => (1 : ℝ) / Real.sqrt (r : ℝ)) hinj
          rw [← himg]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro r hr; rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
          have hk' := Finset.mem_filter.mp hk
          have hkR := Finset.mem_range.mp hk'.1
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        linarith [sum_inv_sqrt_Icc_le H]
      calc ∑ k ∈ rset, ∑ n ∈ s, ⟪b n h, b n k⟫_ℝ
          ≤ ∑ k ∈ rset, ((if k = h then (N : ℝ) else 0) + 32 * Y +
              52 * ((A : ℝ) * Real.sqrt A / (Y * Real.sqrt Y)) *
                (if k = h then 0 else (1 : ℝ) / Real.sqrt (shiftDistance h k))) :=
            Finset.sum_le_sum hterm
        _ = (∑ k ∈ rset, if k = h then (N : ℝ) else 0) + (H : ℝ) * (32 * Y) +
              52 * ((A : ℝ) * Real.sqrt A / (Y * Real.sqrt Y)) *
                ∑ k ∈ rset, (if k = h then (0 : ℝ) else 1 / Real.sqrt (shiftDistance h k)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, ← Finset.mul_sum, rset]
        _ ≤ (N : ℝ) + (H : ℝ) * (32 * Y) +
              52 * ((A : ℝ) * Real.sqrt A / (Y * Real.sqrt Y)) * (4 * Real.sqrt H) := by
            rw [Finset.sum_ite_eq' rset h (fun _ => (N : ℝ)), ite_eq_left hh]
            have := mul_le_mul_of_nonneg_left hinv_sum (by positivity :
              0 ≤ 52 * ((A : ℝ) * Real.sqrt A / (Y * Real.sqrt Y)))
            linarith
    have htot : ∑ h ∈ rset, ∑ k ∈ rset, ∑ n ∈ s, ⟪b n h, b n k⟫_ℝ ≤ (H : ℝ) ^ 2 * (336 * Y) := by
      have h1 := Finset.sum_le_sum hrow
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      refine h1.trans ?_
      have hN_le  := (by exact_mod_cast hNA : (N : ℝ) ≤ A).trans hAHY
      have hmain_term : 52 * ((A : ℝ) * Real.sqrt A / (Y * Real.sqrt Y)) * (4 * Real.sqrt H) ≤
          300 * (H : ℝ) * Y := by
        have hsq : (208 * (A : ℝ) * Real.sqrt A * Real.sqrt H) ^ 2 ≤
            (300 * (H : ℝ) * Y * (Y * Real.sqrt Y)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
            Real.sq_sqrt hApos.le, Real.sq_sqrt hHpos.le, Real.sq_sqrt hYpos.le]
          have hA3 : (A : ℝ) ^ 3 ≤ 2 * (H : ℝ) * Y ^ 5 := by
            have hA2 : (A : ℝ) ^ 2 ≤ Y ^ 4 := by nlinarith
            nlinarith [sq_nonneg (A : ℝ), pow_nonneg hYpos.le 4]
          have h43 : (208 : ℝ) ^ 2 * 2 ≤ 300 ^ 2 := by norm_num
          nlinarith [mul_nonneg hHpos.le (pow_nonneg hYpos.le 5)]
        have hle := le_of_sq_le_sq hsq (by positivity)
        have hrew : 52 * ((A : ℝ) * Real.sqrt A / (Y * Real.sqrt Y)) * (4 * Real.sqrt H) =
            (208 * (A : ℝ) * Real.sqrt A * Real.sqrt H) / (Y * Real.sqrt Y) := by ring
        rw [hrew, div_le_iff₀ (by positivity)]
        exact hle
      nlinarith [hHpos]
    have hs_card : (s.card : ℝ) ≤ 2 * (A : ℝ) := by
      have hc : (s.card : ℝ) = (N : ℝ) + (H : ℝ) := by
        dsimp [s]
        rw [Int.card_Ico, sub_neg_eq_add, show ((N : ℤ) + (H : ℤ)).toNat = N + H by omega]
        push_cast; rfl
      have hNR : (N : ℝ) ≤ A := by exact_mod_cast hNA
      have hHR : (H : ℝ) ≤ A := by exact_mod_cast hH_le_A
      linarith
    have hsq_S : ‖S‖ ^ 2 ≤ (30 * Real.sqrt ((A : ℝ) * Y)) ^ 2 := by
      have hmul : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ (H : ℝ) ^ 2 * (672 * (A : ℝ) * Y) := by
        calc (H : ℝ) ^ 2 * ‖S‖ ^ 2 = ((H : ℝ) * ‖S‖) ^ 2 := by ring
          _ ≤ (s.card : ℝ) * ∑ h ∈ rset, ∑ k ∈ rset, ∑ n ∈ s, ⟪b n h, b n k⟫_ℝ := hcs
          _ ≤ (2 * (A : ℝ)) * ((H : ℝ) ^ 2 * (336 * Y)) :=
              mul_le_mul hs_card htot (by
                rw [← hexpand]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          _ = (H : ℝ) ^ 2 * (672 * (A : ℝ) * Y) := by ring
      have hle := le_of_mul_le_mul_left hmul (sq_pos_of_pos hHpos)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonneg hApos.le hYpos.le]
    rw [← hS_eq]
    exact le_of_sq_le_sq hsq_S (by positivity)
  · have htriv : ‖logarithmicSum (Y ^ 3) A (A + N)‖ ≤ (N : ℝ) := by
      simpa using norm_logarithmicSum_le_length (Y ^ 3) A (A + N)
    have hN_le  :=
      (by exact_mod_cast (le_of_not_ge hHN) : (N : ℝ) ≤ H).trans
        (Nat.floor_le (div_nonneg hApos.le hYpos.le))
    have hsq : ((A : ℝ) / Y) ^ 2 ≤ (Real.sqrt ((A : ℝ) * Y)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_pow, div_le_iff₀ (sq_pos_of_pos hYpos)]
      have hAY3 : (A : ℝ) ≤ Y ^ 3 := hAY2.trans (by nlinarith)
      nlinarith [hApos, hYpos]
    have hle := le_of_sq_le_sq hsq (by positivity)
    linarith [htriv, hN_le, hle, Real.sqrt_nonneg ((A : ℝ) * Y)]

/-- Second-derivative test on `[A, A + N)` for `√t ≤ A ≤ 6*t`, `N ≤ A`, `t ≥ 8`. -/
private lemma norm_logarithmicSum_vdc
    {t : ℝ} {A N : ℕ} (ht : 8 ≤ t) (hA : 0 < A) (hA_lo : Real.sqrt t ≤ (A : ℝ))
    (hA_hi : (A : ℝ) ≤ 6 * t) (hNA : N ≤ A) :
    ‖logarithmicSum t A (A + N)‖ ≤ 400 * Real.sqrt t := by
  have htpos : 0 < t := by linarith
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [logarithmicSum, phaseSum]
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  rw [logarithmicSum_eq_sum_range, show N = (N - 1) + 1 by omega]
  let f : ℕ → ℝ := fun n => logarithmicPhase t (A + n)
  let lam : ℝ := t / (8 * (A : ℝ) ^ 2)
  let Lam : ℝ := t / (A : ℝ) ^ 2
  have hlam : 0 < lam := by positivity
  have hdiff : ∀ n : ℕ, n < N - 1 →
      lam ≤ (f (n + 2) - f (n + 1)) - (f (n + 1) - f n) ∧
      (f (n + 2) - f (n + 1)) - (f (n + 1) - f n) ≤ Lam := by
    intro n hn
    have hmv := second_order_mean_value
      (fun x => -t * Real.log ((A : ℝ) + x))
      (fun x => -t / ((A : ℝ) + x))
      (fun x => t / ((A : ℝ) + x) ^ 2) n
      (fun x hx => by
        have hpos : 0 < (A : ℝ) + x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
        have h1 : HasDerivAt (fun y : ℝ => (A : ℝ) + y) 1 x := (hasDerivAt_id x).const_add (A : ℝ)
        have h2 := ((Real.hasDerivAt_log hpos.ne').comp x h1).const_mul (-t)
        convert h2 using 1
        · funext y; simp [Function.comp]
        · ring)
      (fun x hx => by
        have hpos : 0 < (A : ℝ) + x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
        have h1 : HasDerivAt (fun y : ℝ => (A : ℝ) + y) 1 x := (hasDerivAt_id x).const_add (A : ℝ)
        convert (hasDerivAt_const x (-t)).div h1 hpos.ne' using 1; field_simp; ring)
    obtain ⟨ξ, hξ, heq⟩ := hmv
    have hξ_lo : (A : ℝ) ≤ (A : ℝ) + ξ := by linarith [hξ.1, Nat.cast_nonneg (α := ℝ) n]
    have hξ_hi : (A : ℝ) + ξ ≤ 2 * (A : ℝ) + 1 := by
      have : (n : ℝ) + 2 ≤ (N : ℝ) + 1 := by exact_mod_cast (show n + 2 ≤ N + 1 by omega)
      have : (N : ℝ) ≤ A := by exact_mod_cast hNA
      linarith [hξ.2]
    have hξ_hi3 : (A : ℝ) + ξ ≤ Real.sqrt 8 * (A : ℝ) := by
      have hsq : (2 * (A : ℝ) + 1) ^ 2 ≤ (Real.sqrt 8 * (A : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have h2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show 2 ≤ A by omega)
        nlinarith
      exact hξ_hi.trans (le_of_sq_le_sq hsq (by positivity))
    have hf_eq : (f (n + 2) - f (n + 1)) - (f (n + 1) - f n) = t / ((A : ℝ) + ξ) ^ 2 := by
      dsimp only [f, logarithmicPhase]; push_cast; linarith
    rw [hf_eq]
    constructor
    · dsimp only [lam]
      apply div_le_div_of_nonneg_left htpos.le (pow_pos (by linarith) 2)
      calc ((A : ℝ) + ξ) ^ 2 ≤ (Real.sqrt 8 * (A : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hξ_hi3 2
        _ = 8 * (A : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    · dsimp only [Lam]
      exact div_le_div_of_nonneg_left htpos.le (sq_pos_of_pos hApos) (pow_le_pow_left₀ hApos.le hξ_lo 2)
  have hB := vanDerCorput_B_process f (N - 1) lam Lam hlam
    (fun n hn => (hdiff n hn).1) (fun n hn => (hdiff n hn).2)
  have hsum_eq : ∑ n ∈ Finset.range (N - 1 + 1), unitaryPhase (logarithmicPhase t (↑A + ↑n)) =
      ∑ n ∈ Finset.range (N - 1 + 1), unitaryPhase (f n) := by
    apply Finset.sum_congr rfl; intro n _; dsimp [f]
  rw [hsum_eq]
  refine hB.trans ?_
  have hsqrt_lam : Real.sqrt lam = Real.sqrt t / (Real.sqrt 8 * (A : ℝ)) := by
    rw [Real.sqrt_div htpos.le, Real.sqrt_mul (by norm_num), Real.sqrt_sq hApos.le]
  have h1 : ((N - 1 : ℕ) : ℝ) * Lam / (2 * Real.pi) + 2 ≤ t / (A : ℝ) + 2 := by
    have hNle : ((N - 1 : ℕ) : ℝ) ≤ A := by exact_mod_cast (show N - 1 ≤ A by omega)
    have hmul : ((N - 1 : ℕ) : ℝ) * (t / (A : ℝ) ^ 2) ≤ t / (A : ℝ) := by
      have := mul_le_mul_of_nonneg_right hNle (by positivity : 0 ≤ t / (A : ℝ) ^ 2)
      exact this.trans_eq (by field_simp)
    have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hdiv := div_le_self (by positivity : 0 ≤ t / (A : ℝ)) hpi
    have := (div_le_div_of_nonneg_right hmul Real.two_pi_pos.le).trans hdiv
    linarith
  have h2 : 2 * Real.pi / Real.sqrt lam + 2 * (Real.sqrt lam / lam + 1) ≤
      30 * (A : ℝ) / Real.sqrt t + 2 := by
    have hsq_div : Real.sqrt lam / lam = 1 / Real.sqrt lam := by
      rw [div_eq_div_iff hlam.ne' (Real.sqrt_pos.mpr hlam).ne', one_mul, Real.mul_self_sqrt hlam.le]
    rw [hsq_div, hsqrt_lam]
    have h8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hpi : 2 * Real.pi + 2 ≤ 10 := by linarith [Real.pi_lt_four]
    have hrew : 2 * Real.pi / (Real.sqrt t / (Real.sqrt 8 * (A : ℝ))) +
        2 * (1 / (Real.sqrt t / (Real.sqrt 8 * (A : ℝ))) + 1) =
        ((2 * Real.pi + 2) * Real.sqrt 8) * ((A : ℝ) / Real.sqrt t) + 2 := by
      field_simp; ring
    rw [hrew]
    have hconst : (2 * Real.pi + 2) * Real.sqrt 8 ≤ 30 := by nlinarith [Real.sqrt_nonneg 8]
    have hle := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ (A : ℝ) / Real.sqrt t)
    rw [show 30 * (A : ℝ) / Real.sqrt t = 30 * ((A : ℝ) / Real.sqrt t) by ring]
    linarith
  have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
  refine hmul.trans ?_
  have hA_le_t : (A : ℝ) / Real.sqrt t ≤ 6 * Real.sqrt t := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr htpos), mul_assoc, Real.mul_self_sqrt htpos.le]
    exact hA_hi
  have ht_ge1 : 1 ≤ Real.sqrt t := by rw [Real.le_sqrt (by norm_num) htpos.le]; linarith
  have htA : t / (A : ℝ) * (30 * (A : ℝ) / Real.sqrt t) = 30 * Real.sqrt t := by
    have hsq := Real.mul_self_sqrt htpos.le
    field_simp [hApos.ne', (Real.sqrt_pos.mpr htpos).ne']; nlinarith
  have htA2 : t / (A : ℝ) ≤ Real.sqrt t := by
    rw [div_le_iff₀ hApos]
    calc t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt htpos.le).symm
      _ ≤ Real.sqrt t * (A : ℝ) := mul_le_mul_of_nonneg_left hA_lo (Real.sqrt_nonneg _)
  have hexp : (t / (A : ℝ) + 2) * (30 * (A : ℝ) / Real.sqrt t + 2) =
      t / (A : ℝ) * (30 * (A : ℝ) / Real.sqrt t) + 2 * (t / (A : ℝ)) +
        60 * ((A : ℝ) / Real.sqrt t) + 4 := by ring
  rw [hexp, htA]
  linarith

/-- Critical-line Weyl estimate for `t ≥ 16`: `‖ζ(1/2 + it)‖ ≤ 3000 * (1 + log t) * t^(1/6)`. -/
private lemma norm_riemannZeta_critical_weyl_large {t : ℝ} (ht : 16 ≤ t) :
    ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ 3000 * (1 + Real.log t) * t ^ (1 / 6 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.im h; simp [s] at this; linarith
  have hsre : s.re = 1 / 2 := by simp [s]
  set Ntot : ℕ := ⌈t ^ (4 / 3 : ℝ)⌉₊
  have hNtot_ge : t ^ (4 / 3 : ℝ) ≤ (Ntot : ℝ) := Nat.le_ceil _
  have hNtot_pos : 0 < Ntot := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos ht0 _)
  have hNtot_Rpos : (0 : ℝ) < Ntot := by exact_mod_cast hNtot_pos
  have hNtot_le : (Ntot : ℝ) ≤ 2 * t ^ (4 / 3 : ℝ) := by
    have h1 : (1 : ℝ) ≤ t ^ (4 / 3 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
    have h2 : (Ntot : ℝ) < t ^ (4 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hEM := riemannZeta_eulerMaclaurin_truncation (s := s) (by rw [hsre]; norm_num) hs1 hNtot_pos
  have hErr : ‖riemannZeta s - (∑ n ∈ Finset.Icc 1 Ntot, (n : ℂ) ^ (-s)) -
      (Ntot : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 2 := by
    refine hEM.trans ?_
    rw [hsre]
    have hN1 : (1 : ℝ) ≤ (Ntot : ℝ) := by exact_mod_cast hNtot_pos
    have ht1_le : (Ntot : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
    have hs_bd : ‖s‖ ≤ 2 * t := by
      calc ‖s‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
        _ = 1 / 2 + t := by simp [abs_of_pos ht0]
        _ ≤ 2 * t := by linarith
    have hs1_bd : ‖s + 1‖ ≤ 2 * t := by
      calc ‖s + 1‖ ≤ ‖((3 / 2 : ℝ) : ℂ)‖ + ‖(t : ℂ) * I‖ := by
            rw [show s + 1 = ((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I by dsimp [s]; push_cast; ring]
            exact norm_add_le _ _
        _ = 3 / 2 + t := by simp [abs_of_pos ht0]
        _ ≤ 2 * t := by linarith
    have hNpow : (Ntot : ℝ) ^ (-(1 / 2 : ℝ) - 1) ≤ t ^ (-(2 : ℝ)) := by
      calc (Ntot : ℝ) ^ (-(1 / 2 : ℝ) - 1)
          ≤ (t ^ (4 / 3 : ℝ)) ^ (-(3 / 2 : ℝ)) := by
            rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
            exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht0 _) hNtot_ge (by norm_num)
        _ = t ^ (-(2 : ℝ)) := by rw [← Real.rpow_mul ht0.le]; norm_num
    have hprod : ‖s‖ * ‖s + 1‖ * (Ntot : ℝ) ^ (-(1 / 2 : ℝ) - 1) ≤ 4 := by
      calc ‖s‖ * ‖s + 1‖ * (Ntot : ℝ) ^ (-(1 / 2 : ℝ) - 1)
          ≤ (2 * t) * (2 * t) * t ^ (-(2 : ℝ)) := by gcongr
        _ = 4 * (t ^ (2 : ℝ) * t ^ (-(2 : ℝ))) := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ = 4 := by rw [← Real.rpow_add ht0]; norm_num
    have hsec : ‖s‖ * ‖s + 1‖ / (8 * (1 / 2 + 1)) * (Ntot : ℝ) ^ (-(1 / 2 : ℝ) - 1) ≤ 1 := by
      rw [show ‖s‖ * ‖s + 1‖ / (8 * (1 / 2 + 1)) * (Ntot : ℝ) ^ (-(1 / 2 : ℝ) - 1) =
        (‖s‖ * ‖s + 1‖ * (Ntot : ℝ) ^ (-(1 / 2 : ℝ) - 1)) / 12 by ring]
      linarith
    linarith
  have hpole : ‖(Ntot : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 2 := by
    rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNtot_Rpos]
    simp only [sub_re, one_re, hsre]
    have hden : t ≤ ‖s - 1‖ := by
      calc t = |(s - 1).im| := by simp [s, abs_of_pos ht0]
        _ ≤ ‖s - 1‖ := abs_im_le_norm _
    have hnum : (Ntot : ℝ) ^ (1 - (1 / 2 : ℝ)) ≤ 2 * t := by
      calc (Ntot : ℝ) ^ (1 - (1 / 2 : ℝ))
          ≤ (2 * t ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
            exact Real.rpow_le_rpow hNtot_Rpos.le hNtot_le (by norm_num)
        _ = 2 ^ (1 / 2 : ℝ) * (t ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * t ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_mul ht0.le, show (4 / 3 : ℝ) * (1 / 2) = 2 / 3 by norm_num]
            have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
            gcongr
        _ ≤ 2 * t := by
            have : t ^ (2 / 3 : ℝ) ≤ t := by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
            linarith
    rw [div_le_iff₀ (lt_of_lt_of_le ht0 hden)]; nlinarith
  set J : ℕ := Nat.log 2 Ntot
  have hNtot_lt : Ntot < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) Ntot
  set Y : ℝ := t ^ (1 / 3 : ℝ)
  have hY2 : 2 ≤ Y := by
    have : (2 : ℝ) ^ (3 : ℝ) ≤ t := by norm_num; linarith
    have h := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (by norm_num)] at h; norm_num at h; exact h
  have hY3 : Y ^ 3 = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hYsqrt : Real.sqrt Y = t ^ (1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le]; norm_num
  have hblock : ∀ j ∈ Finset.range (J + 1),
      ‖∑ n ∈ Finset.Ico (2 ^ j) (min (2 ^ (j + 1)) (Ntot + 1)), (n : ℂ) ^ (-s)‖ ≤
        400 * t ^ (1 / 6 : ℝ) := by
    intro j _
    set A : ℕ := 2 ^ j
    set B : ℕ := min (2 ^ (j + 1)) (Ntot + 1)
    have hA_pos : 0 < A := by positivity
    have hA_Rpos : (0 : ℝ) < A := by exact_mod_cast hA_pos
    by_cases hAB : B ≤ A
    · rw [Finset.Ico_eq_empty (not_lt.mpr hAB), Finset.sum_empty, norm_zero]; positivity
    push Not at hAB
    set L : ℕ := B - A
    have hL_pos : 0 < L := by omega
    have hLA : L ≤ A := by
      have : B ≤ 2 ^ (j + 1) := min_le_left _ _
      have : 2 ^ (j + 1) = 2 * A := by dsimp [A]; ring
      omega
    have hA_le_Ntot : A ≤ Ntot := by
      have : A < Ntot + 1 := lt_of_lt_of_le hAB (min_le_right _ _)
      omega
    have hA_le_N : (A : ℝ) ≤ 2 * t ^ (4 / 3 : ℝ) :=
      (by exact_mod_cast hA_le_Ntot : (A : ℝ) ≤ Ntot).trans hNtot_le
    have hrewrite : ∑ n ∈ Finset.Ico A B, (n : ℂ) ^ (-s) =
        ∑ i ∈ Finset.range L, (((A + i : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) •
          unitaryPhase (logarithmicPhase t (A + i)) := by
      rw [show B = A + L by omega, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      apply Finset.sum_congr rfl; intro i _
      rw [Complex.real_smul, show ((A : ℝ) + (i : ℝ)) = ((A + i : ℕ) : ℝ) by push_cast; rfl,
        unitaryPhase_logarithmicPhase_eq_cpow t (A + i) (by omega)]
      have hpos : (0 : ℝ) < (A + i : ℕ) := by positivity
      have hne : ((A + i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [show -s = ((-(1 / 2 : ℝ) : ℝ) : ℂ) + (-(t : ℂ) * I) by dsimp [s]; push_cast; ring]
      rw [Complex.cpow_add _ _ hne, ← Complex.ofReal_natCast,
        Complex.ofReal_cpow hpos.le, Complex.ofReal_natCast]
    rw [hrewrite]
    by_cases h1 : (A : ℝ) ≤ Y
    · calc ‖∑ i ∈ Finset.range L, (((A + i : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) •
              unitaryPhase (logarithmicPhase t (A + i))‖
          ≤ ∑ i ∈ Finset.range L, ‖(((A + i : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) •
              unitaryPhase (logarithmicPhase t (A + i))‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range L, (A : ℝ) ^ (-(1 / 2 : ℝ)) := Finset.sum_le_sum fun i _ => by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_unitaryPhase, mul_one]
            exact Real.rpow_le_rpow_of_nonpos hA_Rpos (by exact_mod_cast Nat.le_add_right A i) (by norm_num)
        _ = (L : ℝ) * (A : ℝ) ^ (-(1 / 2 : ℝ)) := by simp
        _ ≤ (A : ℝ) * (A : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hLA) (by positivity)
        _ = Real.sqrt A := by
            rw [Real.sqrt_eq_rpow, show (A : ℝ) * (A : ℝ) ^ (-(1 / 2 : ℝ)) =
              (A : ℝ) ^ (1 : ℝ) * (A : ℝ) ^ (-(1 / 2 : ℝ)) by rw [Real.rpow_one],
              ← Real.rpow_add hA_Rpos]; norm_num
        _ ≤ Real.sqrt Y := Real.sqrt_le_sqrt h1
        _ = t ^ (1 / 6 : ℝ) := hYsqrt
        _ ≤ 400 * t ^ (1 / 6 : ℝ) := by linarith [Real.rpow_pos_of_pos ht0 (1 / 6 : ℝ)]
    push Not at h1
    by_cases h2 : (A : ℝ) ≤ Y ^ 2
    · have habel := norm_weighted_sum_le_of_antitone
        (fun i => ((A + i : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
        (fun i => unitaryPhase (logarithmicPhase t (A + i))) L
        (30 * Real.sqrt ((A : ℝ) * Y)) hL_pos
        (fun _ _ => by positivity)
        (fun i _ => Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast (show A + i ≤ A + (i + 1) by omega)) (by norm_num))
        (fun m hm => by
          rw [← logarithmicSum_eq_sum_range, ← hY3]
          exact norm_logarithmicSum_weyl_mid hY2 hA_pos h1.le h2 (hm.trans hLA))
      refine habel.trans ?_
      simp only [Nat.add_zero]
      have hrew : (A : ℝ) ^ (-(1 / 2 : ℝ)) * (30 * Real.sqrt ((A : ℝ) * Y)) = 30 * Real.sqrt Y := by
        rw [Real.sqrt_mul hA_Rpos.le, Real.sqrt_eq_rpow (A : ℝ)]
        have h1 : (A : ℝ) ^ (-(1 / 2 : ℝ)) * (A : ℝ) ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hA_Rpos]; norm_num
        calc (A : ℝ) ^ (-(1 / 2 : ℝ)) * (30 * ((A : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt Y))
            = 30 * ((A : ℝ) ^ (-(1 / 2 : ℝ)) * (A : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt Y := by ring
          _ = 30 * Real.sqrt Y := by rw [h1]; ring
      rw [hrew, hYsqrt]
      linarith [Real.rpow_pos_of_pos ht0 (1 / 6 : ℝ)]
    push Not at h2
    by_cases h3 : (A : ℝ) ≤ 6 * t
    · have habel := norm_weighted_sum_le_of_antitone
        (fun i => ((A + i : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
        (fun i => unitaryPhase (logarithmicPhase t (A + i))) L
        (400 * Real.sqrt t) hL_pos
        (fun _ _ => by positivity)
        (fun i _ => Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast (show A + i ≤ A + (i + 1) by omega)) (by norm_num))
        (fun m hm => by
          rw [← logarithmicSum_eq_sum_range]
          have hsqrt_le : Real.sqrt t ≤ (A : ℝ) := by
            have h1 : Real.sqrt t ≤ Y ^ 2 := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul ht0.le]
              exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
            exact h1.trans h2.le
          exact norm_logarithmicSum_vdc (by linarith) hA_pos hsqrt_le h3 (hm.trans hLA))
      refine habel.trans ?_
      simp only [Nat.add_zero]
      have hA_neg : (A : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (Y ^ 2) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h2.le (by norm_num)
      have hY_neg : (Y ^ 2) ^ (-(1 / 2 : ℝ)) * Real.sqrt t = t ^ (1 / 6 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ (1 / 3 : ℝ)) 2,
          ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
        congr 1; norm_num
      calc (A : ℝ) ^ (-(1 / 2 : ℝ)) * (400 * Real.sqrt t)
          ≤ (Y ^ 2) ^ (-(1 / 2 : ℝ)) * (400 * Real.sqrt t) :=
            mul_le_mul_of_nonneg_right hA_neg (by positivity)
        _ = 400 * ((Y ^ 2) ^ (-(1 / 2 : ℝ)) * Real.sqrt t) := by ring
        _ = 400 * t ^ (1 / 6 : ℝ) := by rw [hY_neg]
    -- Large regime `6 * t < A ≤ 2 * t^(4/3)`: Kusmin–Landau!
    push Not at h3
    have habel := norm_weighted_sum_le_of_antitone
      (fun i => ((A + i : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
      (fun i => unitaryPhase (logarithmicPhase t (A + i))) L
      (1 + 6 * Real.pi * (A : ℝ) / t) hL_pos
      (fun _ _ => by positivity)
      (fun i _ => Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast (show A + i ≤ A + (i + 1) by omega)) (by norm_num))
      (fun m hm => by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp; positivity
        rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ']
        have hhead : ‖unitaryPhase (logarithmicPhase t (A + (0 : ℕ)))‖ = 1 := norm_unitaryPhase _
        have htail : ‖∑ k ∈ Finset.range (m - 1), unitaryPhase (logarithmicPhase t (A + ((k + 1 : ℕ) : ℝ)))‖ ≤
            6 * Real.pi * (A : ℝ) / t := by
          have hcongr : ∑ k ∈ Finset.range (m - 1), unitaryPhase (logarithmicPhase t (A + ((k + 1 : ℕ) : ℝ))) =
              ∑ k ∈ Finset.range (m - 1), unitaryPhase (logarithmicPhase t (A + 1 + k)) :=
            Finset.sum_congr rfl fun k _ => by congr 2; push_cast; ring
          rw [hcongr]
          have hmA : m - 1 ≤ A := by have := hm.trans hLA; omega
          exact norm_logarithmicPhase_prefix_le_div A (m - 1) t hA_pos hmA (by linarith) (by linarith)
        have hsum_kl : ‖∑ k ∈ Finset.range (m - 1), unitaryPhase (logarithmicPhase t ((A : ℝ) + ((k + 1 : ℕ) : ℝ))) +
            unitaryPhase (logarithmicPhase t ((A : ℝ) + ((0 : ℕ) : ℝ)))‖ ≤ 1 + 6 * Real.pi * (A : ℝ) / t :=
          (norm_add_le _ _).trans (by rw [hhead]; linarith [htail])
        simpa using hsum_kl)
    refine habel.trans ?_
    simp only [Nat.add_zero]
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_pos
    have hA_neg1 : (A : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA1 (by norm_num)
    have hAsqrt : (A : ℝ) ^ (-(1 / 2 : ℝ)) * (A : ℝ) = (A : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (A : ℝ) ^ (-(1 / 2 : ℝ)) * (A : ℝ) = (A : ℝ) ^ (-(1 / 2 : ℝ)) * (A : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hA_Rpos]; norm_num
    have hA_half : (A : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * t := by
      calc (A : ℝ) ^ (1 / 2 : ℝ)
          ≤ (2 * t ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hA_Rpos.le hA_le_N (by norm_num)
        _ = 2 ^ (1 / 2 : ℝ) * t ^ (2 / 3 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ht0.le]; norm_num
        _ ≤ 2 * t := by
            have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
            have ht23 : t ^ (2 / 3 : ℝ) ≤ t := by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
            exact mul_le_mul h2 ht23 (by positivity) (by norm_num)
    have hterm2 : (A : ℝ) ^ (-(1 / 2 : ℝ)) * (6 * Real.pi * (A : ℝ) / t) ≤ 12 * Real.pi := by
      rw [show (A : ℝ) ^ (-(1 / 2 : ℝ)) * (6 * Real.pi * (A : ℝ) / t) =
        6 * Real.pi * ((A : ℝ) ^ (-(1 / 2 : ℝ)) * (A : ℝ)) / t by ring, hAsqrt]
      rw [div_le_iff₀ ht0]
      nlinarith [Real.pi_pos]
    have ht16 : 1 ≤ t ^ (1 / 6 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
    nlinarith [Real.pi_lt_four]
  have hpart : ∑ n ∈ Finset.Icc 1 Ntot, (n : ℂ) ^ (-s) =
      ∑ j ∈ Finset.range (J + 1),
        ∑ n ∈ Finset.Ico (2 ^ j) (min (2 ^ (j + 1)) (Ntot + 1)), (n : ℂ) ^ (-s) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext n
      simp
      constructor
      · rintro ⟨hn1, hnN⟩
        refine ⟨Nat.log 2 n, ?_, Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self (by norm_num) n, by omega⟩
        have := Nat.log_mono_right (b := 2) hnN; omega
      · rintro ⟨j, _, hlo, _, hhi⟩
        exact ⟨le_trans (Nat.one_le_pow j 2 (by norm_num)) hlo, by omega⟩
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro n hni hnj
      rw [Finset.mem_Ico, lt_min_iff] at hni hnj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
        omega
      · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
        omega
  have hJ_le : ((J + 1 : ℕ) : ℝ) ≤ 5 * (1 + Real.log t) := by
    have hpow  :=
      (by exact_mod_cast (Nat.pow_log_le_self 2 hNtot_pos.ne') : (2 : ℝ) ^ J ≤ Ntot).trans hNtot_le
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos ht0 _).ne',
      Real.log_rpow ht0] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hJ : (J : ℝ) ≤ 2 + 3 * Real.log t := by nlinarith [Real.log_nonneg ht1]
    push_cast; linarith [Real.log_nonneg ht1]
  have hsum_bd : ‖∑ n ∈ Finset.Icc 1 Ntot, (n : ℂ) ^ (-s)‖ ≤
      2000 * (1 + Real.log t) * t ^ (1 / 6 : ℝ) := by
    rw [hpart]
    calc _ ≤ ∑ j ∈ Finset.range (J + 1),
            ‖∑ n ∈ Finset.Ico (2 ^ j) (min (2 ^ (j + 1)) (Ntot + 1)), (n : ℂ) ^ (-s)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (J + 1), (400 * t ^ (1 / 6 : ℝ)) := Finset.sum_le_sum hblock
      _ = ((J + 1 : ℕ) : ℝ) * (400 * t ^ (1 / 6 : ℝ)) := by simp
      _ ≤ (5 * (1 + Real.log t)) * (400 * t ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_right hJ_le (by positivity)
      _ = 2000 * (1 + Real.log t) * t ^ (1 / 6 : ℝ) := by ring
  have htri : ‖riemannZeta s‖ ≤
      ‖∑ n ∈ Finset.Icc 1 Ntot, (n : ℂ) ^ (-s)‖ +
        ‖(Ntot : ℂ) ^ (1 - s) / (s - 1)‖ + 2 := by
    have hsub : riemannZeta s =
        (riemannZeta s - (∑ n ∈ Finset.Icc 1 Ntot, (n : ℂ) ^ (-s)) -
          (Ntot : ℂ) ^ (1 - s) / (s - 1)) +
          ((∑ n ∈ Finset.Icc 1 Ntot, (n : ℂ) ^ (-s)) + (Ntot : ℂ) ^ (1 - s) / (s - 1)) := by ring
    rw [hsub]
    have h1 := norm_add_le
      (riemannZeta s - (∑ n ∈ Finset.Icc 1 Ntot, (n : ℂ) ^ (-s)) - (Ntot : ℂ) ^ (1 - s) / (s - 1))
      ((∑ n ∈ Finset.Icc 1 Ntot, (n : ℂ) ^ (-s)) + (Ntot : ℂ) ^ (1 - s) / (s - 1))
    have h2 := norm_add_le (∑ n ∈ Finset.Icc 1 Ntot, (n : ℂ) ^ (-s)) ((Ntot : ℂ) ^ (1 - s) / (s - 1))
    linarith
  have h1_le : (1 : ℝ) ≤ (1 + Real.log t) * t ^ (1 / 6 : ℝ) := by
    have h1 := Real.one_le_rpow ht1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have h2  := Real.log_nonneg ht1
    nlinarith
  change ‖riemannZeta s‖ ≤ _
  linarith

/-- All-real-height Weyl bound on the critical line `‖ζ(1/2 + it)‖ ≤ C (1 + |t|)^(1/6 + η₀)`. -/
theorem actual_zeta_weyl_input {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ (1 / 6 + η₀) := by
  have hl := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) hη₀).tendsto_div_nhds_zero
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds one_pos))
  set T₀ : ℝ := max 16 (max T₁ 1)
  have hT₀_16 : 16 ≤ T₀ := le_max_left _ _
  have hT₀_1 : 1 ≤ T₀ := by linarith
  have hcont : Continuous (fun t : ℝ => riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    refine continuous_iff_continuousAt.mpr fun t =>
      (differentiableAt_riemannZeta ?_).continuousAt.comp (by fun_prop)
    intro h; have := congrArg Complex.re h; norm_num at this
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T₀)).exists_bound_of_continuousOn
    hcont.continuousOn
  set C : ℝ := max (max B 1) 6000
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun t => ?_⟩
  have hsym : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ =
      ‖riemannZeta ((1 / 2 : ℂ) + ((|t| : ℝ) : ℂ) * I)‖ := by
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg (lt_of_not_ge ht)]
      have harg : (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I =
          starRingEnd ℂ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
        apply Complex.ext <;> simp
      rw [harg, _root_.riemannZeta_conj, RCLike.norm_conj]
  rw [hsym]
  by_cases hbig : T₀ ≤ |t|
  · have ht16 : 16 ≤ |t| := hT₀_16.trans hbig
    have ht1 : 1 ≤ |t| := by linarith
    have htpos : 0 < |t| := by linarith
    have hlog_le : Real.log |t| ≤ |t| ^ η₀ := by
      have h := hT₁ |t| ((le_max_left _ _).trans ((le_max_right _ _).trans hbig))
      rw [Real.rpow_one] at h
      exact ((div_lt_iff₀ (Real.rpow_pos_of_pos htpos _)).mp h).le.trans_eq (one_mul _)
    have h1_le  := Real.one_le_rpow ht1 hη₀.le
    have hw := norm_riemannZeta_critical_weyl_large ht16
    calc ‖riemannZeta ((1 / 2 : ℂ) + ((|t| : ℝ) : ℂ) * I)‖
        ≤ 3000 * (1 + Real.log |t|) * |t| ^ (1 / 6 : ℝ) := hw
      _ ≤ 3000 * (2 * |t| ^ η₀) * |t| ^ (1 / 6 : ℝ) := by
          gcongr; linarith
      _ = 6000 * (|t| ^ (1 / 6 : ℝ) * |t| ^ η₀) := by ring
      _ = 6000 * |t| ^ (1 / 6 + η₀) := by rw [← Real.rpow_add htpos]
      _ ≤ C * (1 + |t|) ^ (1 / 6 + η₀) :=
          mul_le_mul (le_max_right _ _)
            (Real.rpow_le_rpow htpos.le (by linarith) (by positivity))
            (by positivity) hC_pos.le
  · have hcompact := hB |t| ⟨abs_nonneg t, le_of_not_ge hbig⟩
    have h1_le : (1 : ℝ) ≤ (1 + |t|) ^ (1 / 6 + η₀) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
    have hBC : B ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    nlinarith

end MathCollab.Density
