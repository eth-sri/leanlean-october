module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

@[expose] public section
namespace HypoellipticAleksandrov.KineticAleksandrov
open Real
open MeasureTheory Metric Set

section
open scoped Pointwise Convolution
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compact set inside an open set carries a smooth `[0,1]`-valued cutoff equal to `1` on
the set and vanishing off a thickening whose double still lies in the open set. -/
theorem exists_smooth_cutoff {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ cthickening (2 * ε₀) K ⊆ U ∧
      ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
        (∀ z ∈ K, χ z = 1) ∧ ∀ z, z ∉ cthickening ε₀ K → χ z = 0 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨δ / 2, half_pos hδ, by rwa [mul_div_cancel₀ _ two_ne_zero], ?_⟩
  have hs : IsClosed (thickening (δ / 2) K)ᶜ := isOpen_thickening.isClosed_compl
  have hd : Disjoint (thickening (δ / 2) K)ᶜ K :=
    disjoint_compl_left_iff.2 (self_subset_thickening (half_pos hδ) K)
  obtain ⟨χ, hχ, hrange, hzero, hone⟩ :=
    exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞)) hs hK.isClosed hd
  refine ⟨χ, hχ, fun z => hrange (mem_range_self z), fun z hz => (hone z).1 hz, fun z hz => ?_⟩
  refine (hzero z).1 ?_
  exact fun hz' => hz (thickening_subset_cthickening _ _ hz')

variable [MeasurableSpace E] [BorelSpace E]

/-- A continuous, compactly supported, nonnegative function is uniformly approximated by a
nonnegative smooth function vanishing off the `r`-thickening of any set carrying the
function. -/
theorem exists_smooth_uniform_approx (μ : Measure E) [μ.IsAddHaarMeasure]
    {H : E → ℝ} (hH : Continuous H) (hHc : HasCompactSupport H) (hnn : ∀ z, 0 ≤ H z)
    {S : Set E} (hS : ∀ z, z ∉ S → H z = 0) {r : ℝ} (hr : 0 < r) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ z, 0 ≤ ψ z) ∧ (∀ z, |ψ z - H z| ≤ η) ∧
      ∀ z, z ∉ cthickening r S → ψ z = 0 := by
  obtain ⟨δ', hδ', hu⟩ := Metric.uniformContinuous_iff.1
    (hHc.uniformContinuous_of_continuous hH) η hη
  set rad : ℝ := min r δ' with hrad
  have hrad_pos := lt_min hr hδ'
  let φ : ContDiffBump (0 : E) := ⟨rad / 2, rad, half_pos hrad_pos, half_lt_self hrad_pos⟩
  refine ⟨φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] H, ?_, ?_, ?_, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hH.locallyIntegrable
  · intro z
    rw [convolution_def]
    refine integral_nonneg fun t => ?_
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    exact mul_nonneg (φ.nonneg_normed t) (hnn _)
  · intro z
    have := φ.dist_normed_convolution_le (μ := μ) (x₀ := z) (ε := η)
      hH.aestronglyMeasurable (fun x hx => (hu (lt_of_lt_of_le (mem_ball.1 hx)
        (min_le_right _ _))).le)
    simpa only [dist_eq] using this
  · intro z hz
    by_contra hne
    have hmem := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ)
      (f := φ.normed μ) (g := H) hne
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hmem
    rw [φ.support_normed_eq] at ha
    have hbS : b ∈ S := by
      by_contra hbS
      exact hb (hS b hbS)
    refine hz (mem_cthickening_of_dist_le _ b r S hbS ?_)
    have : ‖a‖ < rad := by simpa using ha
    rw [dist_add_self_left, ← dist_zero_right] at *
    exact (this.trans_le (min_le_left _ _)).le
end

section
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Smooth, compactly supported, nonnegative majorants with sharp `Lᵖ` control.

The construction is: smooth cutoff `χ` equal to `1` on `K`, mollify `χ h`, add the uniform
mollification error times `χ`.  The error is controlled in `Lᵖ` by the finite measure of a
compact thickening of `K` inside `U`. -/
theorem exists_smooth_majorant_eLpNorm_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {h F : E → ℝ} (hcont : ContinuousOn h U) (hnn : ∀ z ∈ U, 0 ≤ h z)
    (hF : ∀ᵐ z ∂(μ.restrict U), h z ≤ F z)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      (∀ z, 0 ≤ g z) ∧ (∀ z ∈ K, h z ≤ g z) ∧
      eLpNorm g p (μ.restrict U) ≤ eLpNorm F p (μ.restrict U) + ENNReal.ofReal ε := by
  obtain ⟨ε₀, hε₀, hS2U, χ, hχ, hχ01, hχK, hχ0⟩ := exists_smooth_cutoff hU hK hKU
  have hS1c : IsCompact (cthickening ε₀ K) := hK.cthickening
  have hS2c : IsCompact (cthickening (2 * ε₀) K) := hK.cthickening
  have hS1S2 : cthickening ε₀ K ⊆ cthickening (2 * ε₀) K :=
    cthickening_mono (by linarith) K
  have hS1U := hS1S2.trans hS2U
  set H : E → ℝ := fun z => χ z * h z with hHdef
  have hH0 : ∀ z, z ∉ cthickening ε₀ K → H z = 0 := fun z hz => by simp [hHdef, hχ0 z hz]
  have hHnn : ∀ z, 0 ≤ H z := by
    intro z
    by_cases hz : z ∈ U
    · exact mul_nonneg (hχ01 z).1 (hnn z hz)
    · rw [hH0 z (fun h' => hz (hS1U h'))]
  have hHcont : Continuous H := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ U
    · exact hχ.continuous.continuousAt.mul (hcont.continuousAt (hU.mem_nhds hz))
    · have hnhds : (cthickening ε₀ K)ᶜ ∈ nhds z :=
        isClosed_cthickening.isOpen_compl.mem_nhds fun h' => hz (hS1U h')
      have hev : H =ᶠ[nhds z] fun _ => 0 := by
        filter_upwards [hnhds] with w hw
        exact hH0 w hw
      exact continuousAt_const.congr hev.symm
  have hHc := HasCompactSupport.intro hS1c hH0
  set m : ℝ≥0∞ := μ (cthickening (2 * ε₀) K) ^ (1 / p.toReal) with hm
  have hmt : m ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hS2c.measure_lt_top.ne
  set η : ℝ := ε / (2 * (m.toReal + 1)) with hηdef
  have hMpos : 0 < 2 * (m.toReal + 1) := by positivity
  have hη : 0 < η := div_pos hε hMpos
  obtain ⟨ψ, hψ, hψ0, hψH, hψS⟩ :=
    exists_smooth_uniform_approx μ hHcont hHc hHnn hH0 hε₀ hη
  have hS1S2' : cthickening ε₀ (cthickening ε₀ K) ⊆ cthickening (2 * ε₀) K := by
    refine (cthickening_cthickening_subset hε₀.le hε₀.le K).trans ?_
    rw [two_mul]
  have hψS2 : ∀ z, z ∉ cthickening (2 * ε₀) K → ψ z = 0 :=
    fun z hz => hψS z fun h' => hz (hS1S2' h')
  have hχS2 : ∀ z, z ∉ cthickening (2 * ε₀) K → χ z = 0 :=
    fun z hz => hχ0 z fun h' => hz (hS1S2 h')
  have hHS2 : ∀ z, z ∉ cthickening (2 * ε₀) K → H z = 0 :=
    fun z hz => hH0 z fun h' => hz (hS1S2 h')
  have hgS2 : ∀ z, z ∉ cthickening (2 * ε₀) K → ψ z + η * χ z = 0 :=
    fun z hz => by rw [hψS2 z hz, hχS2 z hz]; ring
  have hgc := HasCompactSupport.intro hS2c hgS2
  have hts : tsupport (fun z => ψ z + η * χ z) ⊆ U := by
    refine (closure_minimal ?_ isClosed_cthickening).trans hS2U
    intro z hz
    by_contra hz'
    exact hz (hgS2 z hz')
  refine ⟨fun z => ψ z + η * χ z, ContDiff.add hψ (contDiff_const.mul hχ), hgc, hts,
    fun z => add_nonneg (hψ0 z) (mul_nonneg hη.le (hχ01 z).1), ?_, ?_⟩
  · intro z hz
    have h1 : H z = h z := by simp [hHdef, hχK z hz]
    have h2 := (abs_le.1 (hψH z)).1
    have h3 := hχK z hz
    show h z ≤ ψ z + η * χ z
    rw [h3, ← h1]
    linarith
  · set G : E → ℝ := fun z => (ψ z - H z) + η * χ z with hG
    have hGcont : Continuous G :=
      ((hψ.continuous.sub hHcont).add (continuous_const.mul hχ.continuous))
    have hsplit : (fun z => ψ z + η * χ z) = H + G := by
      funext z
      simp only [hG, Pi.add_apply]
      ring
    have hGbd : ∀ z, ‖G z‖ ≤ (cthickening (2 * ε₀) K).indicator (fun _ => 2 * η) z := by
      intro z
      by_cases hz : z ∈ cthickening (2 * ε₀) K
      · rw [indicator_of_mem hz, norm_eq_abs]
        have h1 := hψH z
        have h2 : |η * χ z| ≤ η := by
          rw [abs_of_nonneg (mul_nonneg hη.le (hχ01 z).1)]
          exact mul_le_of_le_one_right hη.le (hχ01 z).2
        calc |G z| ≤ |ψ z - H z| + |η * χ z| := abs_add_le _ _
          _ ≤ 2 * η := by linarith
      · rw [indicator_of_notMem hz]
        have : G z = 0 := by
          simp only [hG, hψS2 z hz, hχS2 z hz, hHS2 z hz]
          ring
        simp [this]
    have hS2m : MeasurableSet (cthickening (2 * ε₀) K) := isClosed_cthickening.measurableSet
    have hGn : eLpNorm G p (μ.restrict U) ≤ ENNReal.ofReal ε := by
      calc eLpNorm G p (μ.restrict U)
          ≤ eLpNorm ((cthickening (2 * ε₀) K).indicator fun _ => 2 * η) p (μ.restrict U) :=
            eLpNorm_mono_ae_real hGcont.aestronglyMeasurable (Filter.Eventually.of_forall hGbd)
        _ = ‖(2 * η : ℝ)‖ₑ * (μ.restrict U) (cthickening (2 * ε₀) K) ^ (1 / p.toReal) :=
            eLpNorm_indicator_const hS2m.nullMeasurableSet (zero_lt_one.trans_le hp).ne' hpt
        _ = ENNReal.ofReal (2 * η) * m := by
            rw [Measure.restrict_eq_self _ hS2U, enorm_eq_ofReal (by positivity)]
        _ = ENNReal.ofReal (2 * η * m.toReal) := by
            rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * η), ENNReal.ofReal_toReal hmt]
        _ ≤ ENNReal.ofReal ε := by
            refine ENNReal.ofReal_le_ofReal ?_
            have : 2 * η * (m.toReal + 1) = ε := by
              rw [hηdef]
              field_simp
            nlinarith [this, hη]
    have hHn : eLpNorm H p (μ.restrict U) ≤ eLpNorm F p (μ.restrict U) := by
      refine eLpNorm_mono_ae_real hHcont.aestronglyMeasurable ?_
      filter_upwards [hF, ae_restrict_mem hU.measurableSet] with z hzF hzU
      rw [norm_eq_abs, abs_of_nonneg (hHnn z)]
      calc H z = χ z * h z := rfl
        _ ≤ h z := mul_le_of_le_one_left (hnn z hzU) (hχ01 z).2
        _ ≤ F z := hzF
    rw [hsplit]
    calc eLpNorm (H + G) p (μ.restrict U)
        ≤ eLpNorm H p (μ.restrict U) + eLpNorm G p (μ.restrict U) := eLpNorm_add_le hp
      _ ≤ eLpNorm F p (μ.restrict U) + ENNReal.ofReal ε := add_le_add hHn hGn

/-- Real-valued form of `exists_smooth_majorant_eLpNorm_le` when `F ∈ Lᵖ(U)`. -/
theorem exists_smooth_majorant_toReal_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {h F : E → ℝ} (hcont : ContinuousOn h U) (hnn : ∀ z ∈ U, 0 ≤ h z)
    (hF : ∀ᵐ z ∂(μ.restrict U), h z ≤ F z)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (hFp : MemLp F p (μ.restrict U))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      (∀ z, 0 ≤ g z) ∧ (∀ z ∈ K, h z ≤ g z) ∧
      (eLpNorm g p (μ.restrict U)).toReal ≤ (eLpNorm F p (μ.restrict U)).toReal + ε := by
  obtain ⟨g, hg1, hg2, hg3, hg4, hg5, hg6⟩ :=
    exists_smooth_majorant_eLpNorm_le μ hU hK hKU hcont hnn hF hp hpt hε
  refine ⟨g, hg1, hg2, hg3, hg4, hg5, ?_⟩
  have hfin : eLpNorm F p (μ.restrict U) + ENNReal.ofReal ε ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨hFp.eLpNorm_ne_top, ENNReal.ofReal_ne_top⟩
  calc (eLpNorm g p (μ.restrict U)).toReal
      ≤ (eLpNorm F p (μ.restrict U) + ENNReal.ofReal ε).toReal :=
        ENNReal.toReal_mono hfin hg6
    _ = (eLpNorm F p (μ.restrict U)).toReal + ε := by
        rw [ENNReal.toReal_add hFp.eLpNorm_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hε.le]
end

end HypoellipticAleksandrov.KineticAleksandrov
