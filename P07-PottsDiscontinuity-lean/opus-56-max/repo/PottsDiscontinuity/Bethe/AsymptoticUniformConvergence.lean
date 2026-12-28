module

public import PottsDiscontinuity.Bethe.AsymptoticCompactness
public import PottsDiscontinuity.Bethe.AsymptoticSubsequenceLimit

/-! # Compactness and uniqueness imply convergence of the whole family -/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology BigOperators UniformConvergence

namespace PottsDiscontinuity.Bethe

theorem offset_uniform_convergence_of_geometry {Δ : ℝ} (hΔ : Δ < -1)
    (r : ℕ) (N : ℕ → ℕ) (h4 : ∀ i, 4 ∣ N i) (hr : ∀ i, r ≤ N i / 2)
    (hN : ∀ i, 0 < N i) (hn : ∀ i, 0 < N i / 2 - r)
    (p : ∀ i, Fin (N i / 2) → ℝ) (q : ∀ i, Fin (N i / 2 - r) → ℝ)
    (hp : ∀ i, p i ∈ S_n (N i / 2)) (hq : ∀ i, q i ∈ S_n (N i / 2 - r))
    (hpBE : ∀ i, DiscreteBetheEquation Δ (N i) (N i / 2) (p i))
    (hqBE : ∀ i, DiscreteBetheEquation Δ (N i) (N i / 2 - r) (q i))
    (hNlim : Tendsto (fun i => (N i : ℝ)) atTop atTop)
    (B R DP DQ : ℝ) (hR : 0 ≤ R) (hDP : 0 ≤ DP) (K : NNReal)
    (hbound : ∀ i j, |offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) j| ≤ B)
    (hpair : ∀ i j k,
      |offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) j -
        offsetDisplacement (N i) r (h4 i) (hr i) (p i) (q i) k| ≤ K * |q i j - q i k|)
    (hnear : ∀ i j, |offsetLowerRoot (N i) r (hr i) (p i) j - q i j| ≤ R / N i ∧
      |offsetUpperRoot (N i) r (hr i) (p i) j - q i j| ≤ R / N i)
    (hmeshP : ∀ i, ∀ j : Fin (N i / 2 + 1),
      rootPartitionPoint (N i / 2) (p i) (by have := hn i; omega) j.succ -
        rootPartitionPoint (N i / 2) (p i) (by have := hn i; omega) j.castSucc ≤ DP / N i)
    (hmeshQ : ∀ i, ∀ j : Fin (N i / 2 - r + 1),
      rootPartitionPoint (N i / 2 - r) (q i) (hn i) j.succ -
        rootPartitionPoint (N i / 2 - r) (q i) (hn i) j.castSucc ≤ DQ / N i)
    (hweak : ∀ g : ℝ → ℝ, Continuous g →
      Tendsto (fun i => (∑ j, g (q i j)) / (N i)) atTop
        (𝓝 (∫ y in (-Real.pi)..Real.pi, g y * rho Δ y))) :
    TendstoUniformlyOn (fun i x => rho Δ x * offsetFunction (N i) r (h4 i) (hr i) (p i) (q i) (hn i) x)
      (fun x => r * tauCont Δ x) atTop (Icc (-Real.pi) Real.pi) := by
  let X := Icc (-Real.pi) Real.pi
  let U : ℕ → X →ᵤ ℝ := fun i => UniformFun.ofFun
    (fun x => rho Δ x * offsetFunction _ r (h4 i) (hr i) (p i) (q i) (hn i) x)
  let V : X →ᵤ ℝ := UniformFun.ofFun fun x => (r : ℝ) * tauCont Δ x
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
  apply UniformFun.tendsto_iff_tendstoUniformly.mp
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  have hNns  := hNlim.comp hns
  have hdQ : Tendsto (fun i => DQ / (N (ns i))) atTop (𝓝 0) := by
    simpa  [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.comp hNns).const_mul DQ
  obtain ⟨f, hf, φ, hφ, hF⟩ := exists_offset_subseq_of_geometry r _
    (by grind) (by grind) (by grind)
    (fun i => p (ns i)) (fun i => q (ns i)) (by grind) K B
    (by grind) (by grind)
    _ hdQ (by grind)
  let t : ℕ → ℕ := ns ∘ φ
  have ht : Tendsto t atTop atTop := hns.comp hφ.tendsto_atTop
  have hNt  := hNlim.comp ht
  have hinvt  := tendsto_inv_atTop_zero.comp hNt
  have hdPt : Tendsto (fun i => DP / (N (t i) : ℝ)) atTop (𝓝 0) := by
    simpa  [div_eq_mul_inv, mul_zero] using hinvt.const_mul DP
  have hdQt : Tendsto (fun i => DQ / (N (t i) : ℝ)) atTop (𝓝 0) := by
    simpa  [div_eq_mul_inv, mul_zero] using hinvt.const_mul DQ
  have hweakt (g : ℝ → ℝ) (hg : Continuous g) :
      Tendsto (fun i => (∑ j, g (q (t i) j)) / (N (t i) : ℝ)) atTop
        (𝓝 (∫ y in (-Real.pi)..Real.pi, g y * rho Δ y)) := (hweak g hg).comp ht
  have hid := offset_uniform_limit_identification hΔ r (fun i => N (t i))
    (by grind) (by grind) (by grind) (by grind)
    (fun i => p (t i)) (fun i => q (t i)) (by grind) (by grind)
    (by grind) (by grind) hNt B R hR
    (by grind) (by grind)
    (fun i => DP / (N (t i) : ℝ)) (fun i => DQ / (N (t i) : ℝ)) hdPt hdQt
    (fun i => by positivity)
    (by grind) (by grind) hweakt hf hF
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_rho hΔ).continuousOn
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hρ : TendstoUniformlyOn (fun _i : ℕ => rho Δ) (rho Δ) atTop X := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact Eventually.of_forall (fun i x hx => by simpa using hε)
  have hprod := tendstoUniformlyOn_mul_of_bounds hρ hF
    (show 0 ≤ max M₀ 1 by linarith [le_max_right M₀ 1])
    (show 0 ≤ max C₀ 1 by linarith [le_max_right C₀ 1])
    (fun i x hx => (show |rho Δ x| ≤ M₀ by simpa  using hM₀ x hx).trans (le_max_left _ _))
    (fun x hx => (show |f x| ≤ C₀ by simpa  using hC₀ x hx).trans (le_max_left _ _))
  refine ⟨φ, ?_⟩
  apply UniformFun.tendsto_iff_tendstoUniformly.mpr
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp (hprod.congr_right hid)

end PottsDiscontinuity.Bethe
