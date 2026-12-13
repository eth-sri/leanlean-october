/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Assembly.KernelTail

/-! Finite-barrier two-root kernels as tilted Gaussian rectangle probabilities, their uniform
off-diagonal convergence, and the off-diagonal uniform Cauchy property of the growing-barrier
kernels. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- Pairs of points of `K` at distance at least `s₀`. -/
def separatedPairs (K : Set ℂ) (s₀ : ℝ) : Set (ℂ × ℂ) :=
  (K ×ˢ K) ∩ {p | s₀ ≤ ‖p.1 - p.2‖}

/-- The two-root growing-barrier Wick kernel of one admissible regularization. -/
noncomputable abbrev growingPairKernel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ → ℂ → ℝ) (g a : ℝ) (k₀ : ℕ) (r s : ℝ) (p : ℂ × ℂ) : ℝ≥0∞ :=
  compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel P Y Y g a k₀ r s p.1 p.2 true true

private def pairScale (k₀ m : ℕ) (i : Fin ((m + 1 - k₀) * 2)) : ℕ :=
  k₀ + ((finProdFinEquiv.symm i).1 : ℕ)

private def pairCenter (k₀ m : ℕ) (p : ℂ × ℂ) (i : Fin ((m + 1 - k₀) * 2)) : ℂ :=
  if (finProdFinEquiv.symm i).2 = 0 then p.1 else p.2

private lemma finiteBarrier_eq_rect {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ) (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (g a : ℝ) (k₀ m : ℕ) (hk₀cut : Real.exp (-(k₀ : ℝ)) ≤ ε₀)
    (ε δ : ℝ) (hε : 0 < ε) (hεcut : ε ≤ ε₀) (hδ : 0 < δ) (hδcut : δ ≤ ε₀) (p : ℂ × ℂ) :
    compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m ε δ p.1 p.2 true true =
      ENNReal.ofReal (Real.exp (g ^ 2 * gaussianCovariance P (fun ω => Y ω ε p.1) (fun ω => Y ω δ p.2)) *
        ∫ ω, gaussianRectangleIndicator
          (fun ω i => Y ω (Real.exp (-(pairScale k₀ m i : ℝ))) (pairCenter k₀ m p i))
          (fun i => a * (pairScale k₀ m i : ℝ))
          (fun i => g * gaussianCovariance P
              (fun ω => Y ω (Real.exp (-(pairScale k₀ m i : ℝ))) (pairCenter k₀ m p i)) (fun ω => Y ω ε p.1) +
            g * gaussianCovariance P
              (fun ω => Y ω (Real.exp (-(pairScale k₀ m i : ℝ))) (pairCenter k₀ m p i)) (fun ω => Y ω δ p.2)) ω ∂P) := by
  classical
  set n := (m + 1 - k₀) * 2
  set scale := pairScale k₀ m; set center := pairCenter k₀ m p
  let tup : Fin n ⊕ Bool → ℝ × ℂ
    | .inl j => (Real.exp (-(scale j : ℝ)), center j)
    | .inr false => (ε, p.1)
    | .inr true => (δ, p.2)
  set V : Ω → Fin n ⊕ Bool → ℝ := fun ω i => Y ω (tup i).1 (tup i).2
  have hV : IsCenteredJointlyGaussian P V := by
    let e := Fintype.equivFin (Fin n ⊕ Bool)
    have hq : ∀ i, 0 < (tup i).1 ∧ (tup i).1 ≤ ε₀ := fun i => by
      rcases i with j | b
      · exact ⟨Real.exp_pos _, (Real.exp_le_exp.2 (by
          have : (k₀ : ℝ) ≤ (scale j : ℝ) := by exact_mod_cast Nat.le_add_right k₀ _
          linarith)).trans hk₀cut⟩
      · cases b <;> [exact ⟨hε, hεcut⟩; exact ⟨hδ, hδcut⟩]
    simpa [V] using centeredJointlyGaussian_reindex P e _ (hY.gaussian (Fintype.card _) (fun j => tup (e.symm j)) fun j => hq _)
  set barrier : Fin n → ℝ := fun j => a * (scale j : ℝ)
  have htilt := finite_gaussian_wick_pair_tilt_with_coarse_rectangle P V hV (.inr false) (.inr true) g Sum.inl barrier
  have hbar_iff (ω : Ω) : ((ω, p.1) ∈ admissibleGrowingBarrierSet Y a k₀ (m : ℝ) ∧
      (ω, p.2) ∈ admissibleGrowingBarrierSet Y a k₀ (m : ℝ)) ↔ ∀ i, V ω (Sum.inl i) ≤ barrier i := by
    constructor
    · rintro ⟨hx, hy⟩ i
      have hle : ((scale i : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (show k₀ + ((finProdFinEquiv.symm i).1 : ℕ) ≤ m by
          have := ((finProdFinEquiv.symm i).1).isLt; omega)
      change Y ω (Real.exp (-(scale i : ℝ))) (center i) ≤ a * (scale i : ℝ)
      unfold center pairCenter; split_ifs
      · exact hx _ (Nat.le_add_right _ _) hle
      · exact hy _ (Nat.le_add_right _ _) hle
    · intro h
      have hc (k : ℕ) (hk₀ : k₀ ≤ k) (hkm : (k : ℝ) ≤ (m : ℝ)) (c : Fin 2) :
          Y ω (Real.exp (-(k : ℝ))) (if c = 0 then p.1 else p.2) ≤ a * (k : ℝ) := by
        have hkm' : k ≤ m := by exact_mod_cast hkm
        have hlt : k - k₀ < m + 1 - k₀ := by omega
        have hi := h (finProdFinEquiv (⟨k - k₀, hlt⟩, c))
        have hsymm : finProdFinEquiv.symm (finProdFinEquiv (⟨k - k₀, hlt⟩, c)) = (⟨k - k₀, hlt⟩, c) := by simp
        have hsc : scale (finProdFinEquiv (⟨k - k₀, hlt⟩, c)) = k := by unfold scale pairScale; rw [hsymm]; simp only; omega
        have hct : center (finProdFinEquiv (⟨k - k₀, hlt⟩, c)) = if c = 0 then p.1 else p.2 := by unfold center pairCenter; rw [hsymm]
        change Y ω (Real.exp (-(scale _ : ℝ))) (center _) ≤ a * (scale _ : ℝ) at hi
        rwa [hsc, hct] at hi
      exact ⟨fun k hk₀ hkm => by simpa using hc k hk₀ hkm 0, fun k hk₀ hkm => by simpa using hc k hk₀ hkm 1⟩
  have hleft : compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m ε δ p.1 p.2 true true =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (g * V ω (.inr false) - g ^ 2 / 2 * gaussianVariance P (fun ω => V ω (.inr false)))) *
        ENNReal.ofReal (Real.exp (g * V ω (.inr true) - g ^ 2 / 2 * gaussianVariance P (fun ω => V ω (.inr true)))) *
        Set.indicator {z : Fin n ⊕ Bool → ℝ | ∀ i, z (Sum.inl i) ≤ barrier i} (fun _ => (1 : ℝ≥0∞)) (V ω) ∂P := by
    refine lintegral_congr fun ω => ?_
    simp only [ite_self, mul_assoc]
    congr 2
    by_cases hbar : ∀ i, V ω (Sum.inl i) ≤ barrier i
    · have hb := (hbar_iff ω).2 hbar
      rw [Set.indicator_of_mem hb.1, Set.indicator_of_mem hb.2,
        Set.indicator_of_mem (show V ω ∈ {z : Fin n ⊕ Bool → ℝ | ∀ i, z (Sum.inl i) ≤ barrier i} from hbar), mul_one]
    · rw [Set.indicator_of_notMem (show V ω ∉ {z : Fin n ⊕ Bool → ℝ | ∀ i, z (Sum.inl i) ≤ barrier i} from hbar)]
      by_cases hx : (ω, p.1) ∈ admissibleGrowingBarrierSet Y a k₀ (m : ℝ)
      · rw [Set.indicator_of_notMem (fun hy => hbar ((hbar_iff ω).1 ⟨hx, hy⟩)), mul_zero]
      · rw [Set.indicator_of_notMem hx, zero_mul]
  set Z : Ω → Fin n → ℝ := fun ω j => Y ω (Real.exp (-(scale j : ℝ))) (center j)
  set shift : Fin n → ℝ := fun j =>
    g * gaussianCovariance P (fun ω => Z ω j) (fun ω => Y ω ε p.1) +
      g * gaussianCovariance P (fun ω => Z ω j) (fun ω => Y ω δ p.2)
  have hrectMeas : Measurable (gaussianRectangleIndicator Z barrier shift) := by
    have hset : MeasurableSet {ω | ∀ i, Z ω i + shift i ≤ barrier i} := by
      rw [show {ω | ∀ i, Z ω i + shift i ≤ barrier i} = ⋂ i, {ω | Z ω i + shift i ≤ barrier i} by ext; simp]
      exact MeasurableSet.iInter fun i =>
        measurableSet_le ((admissible_field_measurable_sample P U dens ε₀ Y hY _ _).add measurable_const) measurable_const
    rw [show gaussianRectangleIndicator Z barrier shift =
        {ω | ∀ i, Z ω i + shift i ≤ barrier i}.indicator (fun _ => (1 : ℝ)) from
      funext fun ω => by unfold gaussianRectangleIndicator Set.indicator; by_cases h : ∀ i, Z ω i + shift i ≤ barrier i <;> simp [h]]
    exact measurable_const.indicator hset
  have hrectInt : Integrable (gaussianRectangleIndicator Z barrier shift) P :=
    Integrable.of_bound hrectMeas.aestronglyMeasurable 1 (ae_of_all _ fun ω => by unfold gaussianRectangleIndicator; split_ifs <;> simp)
  have hright : (∫⁻ ω, Set.indicator {z : Fin n ⊕ Bool → ℝ | ∀ i, z (Sum.inl i) ≤ barrier i}
      (fun _ => (1 : ℝ≥0∞)) (fun i => V ω i + g * gaussianCovariance P (fun ω => V ω i) (fun ω => V ω (.inr false)) +
        g * gaussianCovariance P (fun ω => V ω i) (fun ω => V ω (.inr true))) ∂P) =
      ENNReal.ofReal (∫ ω, gaussianRectangleIndicator Z barrier shift ω ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hrectInt (ae_of_all _ fun ω => by unfold gaussianRectangleIndicator; split_ifs <;> norm_num)]
    refine lintegral_congr fun ω => ?_
    set v : Fin n ⊕ Bool → ℝ := fun i => V ω i + g * gaussianCovariance P (fun ω => V ω i) (fun ω => V ω (.inr false)) +
      g * gaussianCovariance P (fun ω => V ω i) (fun ω => V ω (.inr true))
    have hiff : (∀ i, v (Sum.inl i) ≤ barrier i) ↔ ∀ i, Z ω i + shift i ≤ barrier i :=
      forall_congr' fun i => by simp only [v, Z, shift, V, tup, add_assoc]
    by_cases hc : ∀ i, Z ω i + shift i ≤ barrier i
    · rw [Set.indicator_of_mem (show v ∈ {z : Fin n ⊕ Bool → ℝ | ∀ i, z (Sum.inl i) ≤ barrier i} from hiff.2 hc)]
      unfold gaussianRectangleIndicator; simp [hc]
    · rw [Set.indicator_of_notMem (show v ∉ {z : Fin n ⊕ Bool → ℝ | ∀ i, z (Sum.inl i) ≤ barrier i} from fun h => hc (hiff.1 h))]
      unfold gaussianRectangleIndicator; simp [hc]
  have hpre : Real.exp (g ^ 2 / 2 * (gaussianCovariance P (fun ω => V ω (.inr false)) (fun ω => V ω (.inr true)) +
      gaussianCovariance P (fun ω => V ω (.inr true)) (fun ω => V ω (.inr false)))) =
      Real.exp (g ^ 2 * gaussianCovariance P (fun ω => Y ω ε p.1) (fun ω => Y ω δ p.2)) := by
    have hsymm : gaussianCovariance P (fun ω => Y ω δ p.2) (fun ω => Y ω ε p.1) =
        gaussianCovariance P (fun ω => Y ω ε p.1) (fun ω => Y ω δ p.2) := by
      unfold gaussianCovariance; congr 1; funext ω; ring
    change Real.exp (g ^ 2 / 2 * (gaussianCovariance P (fun ω => Y ω ε p.1) (fun ω => Y ω δ p.2) +
      gaussianCovariance P (fun ω => Y ω δ p.2) (fun ω => Y ω ε p.1))) = _
    rw [hsymm]; congr 1; ring
  rw [hleft]; simp only at htilt
  rw [htilt, hright, hpre, ← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Off-diagonal uniform Cauchy property of the growing-barrier kernels, uniformly for charges in
`[gLo, gHi]` with `gHi < a`. The kernels are finite there. -/
theorem growingPairKernel_offDiagonal_uniform_cauchy
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (gLo gHi a : ℝ) (hgLo : 0 < gLo) (hgLoHi : gLo ≤ gHi) (hga : gHi < a)
    (k₀ : ℕ) (hk₀cut : Real.exp (-(k₀ : ℝ)) ≤ ε₀)
    (hvar : ∀ k : ℕ, k₀ ≤ k → ∀ x ∈ K,
      1 ≤ gaussianVariance P (fun ω => Y ω (Real.exp (-(k : ℝ))) x))
    (s₀ : ℝ) (hs₀ : 0 < s₀) (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∀ r s r' s' : ℝ, R ≤ r → R ≤ s → R ≤ r' → R ≤ s' →
      ∀ g ∈ Icc gLo gHi, ∀ p ∈ separatedPairs K s₀,
        growingPairKernel P Y g a k₀ r s p ≠ ⊤ ∧
        |(growingPairKernel P Y g a k₀ r s p).toReal -
          (growingPairKernel P Y g a k₀ r' s' p).toReal| < η := by
  obtain ⟨C, hC, htail⟩ := finiteBarrierPairKernel_le_growing_add_tail P U dens ε₀ Y hY K hK hKU
  set L : ℝ := Real.log (1 / s₀)
  set cHi : ℝ≥0∞ := ENNReal.ofReal (Real.exp (gHi ^ 2 * max (L + C) 0))
  set THi : ℕ → ℝ≥0∞ := fun N => ∑' j : ℕ, ENNReal.ofReal (Real.exp (-((a - gHi) ^ 2 * ((j + N : ℕ) : ℝ) / 16)))
  have herr : Tendsto (fun m : ℕ => 2 * (cHi * THi (m + 1))) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul
      ((tendsto_compatible_mixed_double_root_barrier_tail_sum gHi a hga).comp (tendsto_add_atTop_nat 1))
      (Or.inr (ENNReal.ofReal_ne_top : cHi ≠ ⊤))
    rw [mul_zero] at h1
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    rwa [mul_zero] at h2
  have hev : ∀ᶠ m : ℕ in atTop, k₀ ≤ m ∧ C < (m : ℝ) ∧
      gHi * (|L| + 2 * C) ≤ (a - gHi) * (m : ℝ) / 2 ∧
      2 * (cHi * THi (m + 1)) < ENNReal.ofReal (η / 4) := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * (gHi * (|L| + 2 * C)) / (a - gHi))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt C
    filter_upwards [eventually_ge_atTop k₀, eventually_ge_atTop N₂, eventually_ge_atTop N₁,
      herr.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : 0 < η / 4)))] with m h1 h2 h3 h4
    refine ⟨h1, hN₂.trans_le (by exact_mod_cast h2), ?_, h4⟩
    have hm1 : (N₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3
    have := (div_lt_iff₀ (sub_pos.2 hga)).1 (hN₁.trans_le hm1)
    nlinarith
  obtain ⟨m, hk₀m, hCm, hlinm, herrm⟩ := hev.exists
  have hmcut : Real.exp (-(m : ℝ)) ≤ ε₀ := by
    have hkm : (k₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk₀m
    exact (Real.exp_le_exp.2 (by linarith)).trans hk₀cut
  have hR_ex : ∃ R : ℝ, ∀ r s r' s' : ℝ, R ≤ r → R ≤ s → R ≤ r' → R ≤ s' → ∀ g ∈ Icc gLo gHi,
      ∀ p ∈ separatedPairs K s₀,
        |(compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m (Real.exp (-r)) (Real.exp (-s)) p.1 p.2 true true).toReal -
          (compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m (Real.exp (-r')) (Real.exp (-s')) p.1 p.2 true true).toReal| < η / 2 := by
    have : Nonempty (Fin ((m + 1 - k₀) * 2)) := ⟨⟨0, by omega⟩⟩
    have hcm (p : ℂ × ℂ) (hp : p ∈ separatedPairs K s₀) (i : Fin ((m + 1 - k₀) * 2)) : pairCenter k₀ m p i ∈ K := by
      unfold pairCenter; split_ifs <;> [exact hp.1.1; exact hp.1.2]
    obtain ⟨H, _, cK, hconv⟩ := compatible_finite_mixed_pair_kernel_tendsto_uniformly
      P U dens ε₀ ε₀ Y Y hY hY (isCompatibleAdmissibleRegularizations_self P U dens ε₀ Y hY) K hK hKU
      (separatedPairs K s₀) ((hK.prod hK).inter_right (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm))
      inter_subset_left s₀ hs₀ (fun p hp => hp.2) (pairScale k₀ m)
      (fun i => by rw [min_self]; exact (Real.exp_le_exp.2 (by
        have : (k₀ : ℝ) ≤ pairScale k₀ m i := by exact_mod_cast Nat.le_add_right k₀ _
        linarith)).trans hk₀cut)
      (fun p i => pairCenter k₀ m p i) hcm (fun p hp i => hvar _ (Nat.le_add_right _ _) _ (hcm p hp i))
      (fun i => a * (pairScale k₀ m i : ℝ)) true true (Icc gLo gHi) gHi (hgLo.le.trans hgLoHi)
      (fun g hg => by rw [abs_of_pos (hgLo.trans_le hg.1)]; exact hg.2)
    obtain ⟨δ, hδ, hδc⟩ := hconv (η / 4) (by linarith)
    have hcut : 0 < min δ ε₀ := lt_min hδ hY.cutoffPositive
    refine ⟨-Real.log (min δ ε₀), fun r s r' s' hr hs hr' hs' g hg p hp => ?_⟩
    have hexp (t : ℝ) (ht : -Real.log (min δ ε₀) ≤ t) : Real.exp (-t) ≤ min δ (min ε₀ ε₀) := by
      rw [min_self]; exact (Real.exp_le_exp.2 (by linarith)).trans_eq (Real.exp_log hcut)
    have hle (t : ℝ) (ht : -Real.log (min δ ε₀) ≤ t) : Real.exp (-t) ≤ ε₀ := by
      have := hexp t ht; rw [min_self] at this; exact this.trans (min_le_right _ _)
    have h1 := hδc (Real.exp (-r)) (Real.exp (-s)) (Real.exp_pos _) (hexp r hr) (Real.exp_pos _) (hexp s hs) g hg p hp
    have h2 := hδc (Real.exp (-r')) (Real.exp (-s')) (Real.exp_pos _) (hexp r' hr') (Real.exp_pos _) (hexp s' hs') g hg p hp
    simp only [ite_self] at h1 h2
    have hnn (ε δ' : ℝ) : 0 ≤ Real.exp (g ^ 2 * gaussianCovariance P (fun ω => Y ω ε p.1) (fun ω => Y ω δ' p.2)) *
        ∫ ω, gaussianRectangleIndicator (fun ω i => Y ω (Real.exp (-(pairScale k₀ m i : ℝ))) (pairCenter k₀ m p i))
          (fun i => a * (pairScale k₀ m i : ℝ))
          (fun i => g * gaussianCovariance P (fun ω => Y ω (Real.exp (-(pairScale k₀ m i : ℝ))) (pairCenter k₀ m p i)) (fun ω => Y ω ε p.1) +
            g * gaussianCovariance P (fun ω => Y ω (Real.exp (-(pairScale k₀ m i : ℝ))) (pairCenter k₀ m p i)) (fun ω => Y ω δ' p.2)) ω ∂P :=
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun ω => by unfold gaussianRectangleIndicator; split_ifs <;> norm_num)
    rw [finiteBarrier_eq_rect P U dens ε₀ Y hY g a k₀ m hk₀cut _ _ (Real.exp_pos _) (hle r hr) (Real.exp_pos _) (hle s hs) p,
      finiteBarrier_eq_rect P U dens ε₀ Y hY g a k₀ m hk₀cut _ _ (Real.exp_pos _) (hle r' hr') (Real.exp_pos _) (hle s' hs') p,
      ENNReal.toReal_ofReal (hnn _ _), ENNReal.toReal_ofReal (hnn _ _)]
    calc _ ≤ _ := abs_sub_le _ (Real.exp (g ^ 2 * (Real.log (1 / ‖p.1 - p.2‖) + H p.1 p.2)) *
          ∫ ω, gaussianRectangleIndicator (fun ω i => Y ω (Real.exp (-(pairScale k₀ m i : ℝ))) (pairCenter k₀ m p i))
            (fun i => a * (pairScale k₀ m i : ℝ))
            (fun i => g * cK (pairScale k₀ m i) p.1 (pairCenter k₀ m p i) + g * cK (pairScale k₀ m i) p.2 (pairCenter k₀ m p i)) ω ∂P) _
      _ < η / 4 + η / 4 := add_lt_add h1 (by rw [abs_sub_comm]; exact h2)
      _ = η / 2 := by ring
  obtain ⟨R, hR⟩ := hR_ex
  have htrunc (r s : ℝ) (hmr : (m : ℝ) ≤ r) (hms : (m : ℝ) ≤ s) (g : ℝ) (hg : g ∈ Icc gLo gHi)
      (p : ℂ × ℂ) (hp : p ∈ separatedPairs K s₀) :
      growingPairKernel P Y g a k₀ r s p ≠ ⊤ ∧
      |(compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m (Real.exp (-r)) (Real.exp (-s)) p.1 p.2 true true).toReal -
        (growingPairKernel P Y g a k₀ r s p).toReal| < η / 4 := by
    have hgpos : 0 < g := hgLo.trans_le hg.1
    have hpos : 0 < ‖p.1 - p.2‖ := hs₀.trans_le hp.2
    have hLp : Real.log (1 / ‖p.1 - p.2‖) ≤ L := Real.log_le_log (one_div_pos.2 hpos) (one_div_le_one_div_of_le hs₀ hp.2)
    have hfin : compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m (Real.exp (-r)) (Real.exp (-s)) p.1 p.2 true true ≠ ⊤ := by
      rw [finiteBarrier_eq_rect P U dens ε₀ Y hY g a k₀ m hk₀cut _ _ (Real.exp_pos _)
        ((Real.exp_le_exp.2 (by linarith)).trans hmcut) (Real.exp_pos _) ((Real.exp_le_exp.2 (by linarith)).trans hmcut) p]
      exact ENNReal.ofReal_ne_top
    have hle := compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel_le_finiteBarrier P Y Y g a k₀ m r s p.1 p.2 true true hmr hms
    have hup := htail k₀ m hCm hmcut r s hmr hms p.1 hp.1.1 p.2 hp.1.2 L hpos hLp g a hgpos (hg.2.trans_lt hga) (by
      have h1 := mul_le_mul_of_nonneg_right hg.2 (show 0 ≤ |L| + 2 * C by positivity)
      have h2 := mul_le_mul_of_nonneg_right (show a - gHi ≤ a - g by linarith [hg.2]) (Nat.cast_nonneg (α := ℝ) m)
      linarith)
    have hcg : ENNReal.ofReal (Real.exp (g ^ 2 * (L + C))) ≤ cHi :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 <|
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg g)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgpos.le hg.2 2) (le_max_right _ _)))
    have hTg : ∑' j : ℕ, ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * ((j + (m + 1) : ℕ) : ℝ) / 16))) ≤ THi (m + 1) :=
      ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 <| by
        have hsq : (a - gHi) ^ 2 ≤ (a - g) ^ 2 := pow_le_pow_left₀ (sub_pos.2 hga).le (by linarith [hg.2]) 2
        have := mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (α := ℝ) (j + (m + 1)))
        linarith)
    have herrfin : 2 * (cHi * THi (m + 1)) ≠ ⊤ := ne_top_of_lt herrm
    refine ⟨ne_top_of_le_ne_top hfin hle, ?_⟩
    rw [← ENNReal.toReal_sub_of_le hle hfin, abs_of_nonneg ENNReal.toReal_nonneg]
    have hsub := tsub_le_iff_left.2 (hup.trans (add_le_add_right (show _ ≤ 2 * (cHi * THi (m + 1)) by gcongr) _))
    refine (ENNReal.toReal_mono herrfin hsub).trans_lt ?_
    have := (ENNReal.toReal_lt_toReal herrfin ENNReal.ofReal_ne_top).2 herrm
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  refine ⟨max R m, fun r s r' s' hr hs hr' hs' g hg p hp => ?_⟩
  obtain ⟨htop, h1⟩ := htrunc r s ((le_max_right _ _).trans hr) ((le_max_right _ _).trans hs) g hg p hp
  obtain ⟨-, h2⟩ := htrunc r' s' ((le_max_right _ _).trans hr') ((le_max_right _ _).trans hs') g hg p hp
  have h3 := hR r s r' s' ((le_max_left _ _).trans hr) ((le_max_left _ _).trans hs)
    ((le_max_left _ _).trans hr') ((le_max_left _ _).trans hs') g hg p hp
  refine ⟨htop, ?_⟩
  set A := (growingPairKernel P Y g a k₀ r s p).toReal
  set A' := (growingPairKernel P Y g a k₀ r' s' p).toReal
  set F := (compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m (Real.exp (-r)) (Real.exp (-s)) p.1 p.2 true true).toReal
  set F' := (compatibleAdmissibleSelectedFiniteBarrierPairKernel P Y Y g a k₀ m (Real.exp (-r')) (Real.exp (-s')) p.1 p.2 true true).toReal
  calc |A - A'| = |(F - A') - (F - A)| := by ring_nf
    _ ≤ |F - A'| + |F - A| := abs_sub _ _
    _ ≤ (|F - F'| + |F' - A'|) + |F - A| := by gcongr; exact abs_sub_le _ _ _
    _ < (η / 2 + η / 4) + η / 4 := by gcongr
    _ = η := by ring

end DOZZ.Assembly
