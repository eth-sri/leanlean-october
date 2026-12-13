/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ClassificationCutCrossingJets

public section

namespace DOZZ.Proofs

open Filter Set
open scoped Topology

/-! Real endpoint limits identify the connection Cramer coefficients. -/

private theorem gaussSlitPlane_isOpen_for_endpointLimits : IsOpen gaussSlitPlane := by
  exact (isOpen_ne.preimage Complex.continuous_im).union
    (isOpen_Iio.preimage Complex.continuous_re)

/-- Every characterized family member tends to its normalized value `1` at the regular origin. -/
theorem gaussFamily_tendsto_one_at_zero
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℂ) (hc : ∀ n : ℕ, c ≠ -n) :
    Tendsto (H a b c) (𝓝 0) (𝓝 1) := by
  have hchar := hH a b c hc
  have hmem : 0 ∈ gaussSlitPlane := by simp [gaussSlitPlane]
  simpa [hchar.2 0 (by norm_num)] using ((hchar.1 0 hmem).differentiableAt
    (gaussSlitPlane_isOpen_for_endpointLimits.mem_nhds hmem)).continuousAt.tendsto

private theorem tendsto_one_sub_ofReal_cpow_zero (δ : ℂ) (hδ : 0 < δ.re) :
    Tendsto (fun x : ℝ => (1 - (x : ℂ)) ^ δ) (𝓝[Iio 1] 1) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let F : Filter ℝ := 𝓝[Iio 1] 1
  have hsub : Tendsto (1 - ·) F (𝓝 0) := by
    have hid : Tendsto id F (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hconst : Tendsto (fun _ => (1 : ℝ)) F (𝓝 1) := tendsto_const_nhds
    simpa using hconst.sub hid
  have hrpow : Tendsto (fun x => (1 - x) ^ δ.re) F (𝓝 0) := by
    have h := (Real.continuousAt_rpow _ (Or.inr hδ)).tendsto.comp (hsub.prodMk_nhds tendsto_const_nhds)
    simpa [Function.comp_def, Real.zero_rpow hδ.ne'] using h
  rw [tendsto_congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxpos := sub_pos.mpr hx
    rw [show 1 - x = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hxpos])]
  exact hrpow

/-- If the zero-basis solution has a finite real-axis endpoint limit and `Re(c-a-b)>0`,
the first midpoint Cramer coefficient is exactly that limit. The basis limits are `G₋→1` and
`G₊→0`; the separate Euler integral supplies the endpoint value in applications. -/
theorem connectionMinusFirstCramer_eq_of_endpoint_limit
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain)
    {L : ℂ} (hδ : 0 < (p.2.2 - p.1 - p.2.1).re)
    (hF : Tendsto (fun x : ℝ => gaussFMinus H p.1 p.2.1 p.2.2 x)
      (𝓝[Iio 1] 1) (𝓝 L)) :
    connectionMinusFirstCramerCoefficient H p = L := by
  let δ : ℂ := p.2.2 - p.1 - p.2.1
  let F : Filter ℝ := 𝓝[Iio 1] 1
  have hcMinus : ∀ n : ℕ, (1 + p.1 + p.2.1 - p.2.2) ≠ -n := by
    intro n hn
    have hδn : δ = (n + 1 : ℕ) := by
      dsimp [δ]
      trans 1 - (-n)
      · rw [← hn]
        ring
      push_cast; ring
    exact hp.2 (n + 1) (by assumption)
  have hcPlus : ∀ n : ℕ, (1 + p.2.2 - p.1 - p.2.1) ≠ -n := by
    intro n hn
    have hδn : δ = -(n + 1 : ℕ) := by
      dsimp [δ]
      trans -n - 1
      · rw [← hn]
        ring
      push_cast; ring
    have hInt := hp.2 (-(n + 1))
    apply hInt
    simpa [δ] using hδn
  have harg : Tendsto (fun x : ℝ => 1 - (x : ℂ)) F (𝓝 0) := by
    have hsub : Tendsto (1 - ·) F (𝓝 0) := by
      have hid : Tendsto id F (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hconst : Tendsto (fun _ => (1 : ℝ)) F (𝓝 1) := tendsto_const_nhds
      simpa using hconst.sub hid
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hsub
  have hGminus : Tendsto
      (fun x : ℝ => gaussGMinus H p.1 p.2.1 p.2.2 (x : ℂ)) F (𝓝 1) := by
    have hzero := gaussFamily_tendsto_one_at_zero hH p.1 p.2.1
      _ hcMinus
    simpa [gaussGMinus, F, Function.comp_def] using hzero.comp harg
  have hGplus : Tendsto
      (fun x : ℝ => gaussGPlus H p.1 p.2.1 p.2.2 x) F (𝓝 0) := by
    simpa [gaussGPlus, δ, F] using (tendsto_one_sub_ofReal_cpow_zero δ hδ).mul ((gaussFamily_tendsto_one_at_zero hH _ _ _ hcPlus).comp harg)
  let C₁ := connectionMinusFirstCramerCoefficient H p
  let C₂ := connectionMinusSecondCramerCoefficient H p
  have hRHS : Tendsto
      (fun x : ℝ => C₁ * gaussGMinus H p.1 p.2.1 p.2.2 (x : ℂ) +
        C₂ * gaussGPlus H p.1 p.2.1 p.2.2 (x : ℂ)) F (𝓝 C₁) := by
    simpa [C₁, C₂] using
      (tendsto_const_nhds.mul hGminus).add (tendsto_const_nhds.mul hGplus)
  have hcut : ∀ᶠ x : ℝ in F, (x : ℂ) ∈ gaussCutPlane := by
    have hlt : ∀ᶠ x : ℝ in F, x < 1 := by
      simpa only [mem_Iio] using
        (eventually_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[Iio 1] 1, x ∈ Iio 1)
    have hpos : ∀ᶠ x : ℝ in F, 0 < x := by
      exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_gt_nhds (show 0 < 1 from by norm_num))
    filter_upwards [hlt, hpos] with x hxlt hxpos
    right
    exact ⟨hxpos, hxlt⟩
  have hEq : (fun x : ℝ => gaussFMinus H p.1 p.2.1 p.2.2 x) =ᶠ[F]
      (fun x => C₁ * gaussGMinus H p.1 p.2.1 p.2.2 x +
        C₂ * gaussGPlus H p.1 p.2.1 p.2.2 x) := by
    filter_upwards [hcut] with x hx
    exact gaussFMinus_eq_connectionMidpointCramer hH hp _ hx
  have hFne : NeBot F := by
    exact isLUB_Iio.nhdsWithin_neBot ⟨0, by norm_num⟩
  exact tendsto_nhds_unique' hFne hRHS (hF.congr' hEq)

/-- If the singularly rescaled zero-basis solution has a finite real-axis endpoint limit and
`Re(c-a-b)<0`, the second midpoint Cramer coefficient is that limit. The first one-basis term
vanishes after rescaling, while the powered second one-basis term tends to `1`. -/
theorem connectionMinusSecondCramer_eq_of_scaled_endpoint_limit
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain)
    {L : ℂ} (hδ : 0 < (p.1 + p.2.1 - p.2.2).re)
    (hF : Tendsto
      (fun x : ℝ => (1 - (x : ℂ)) ^ (-(p.2.2 - p.1 - p.2.1)) *
        gaussFMinus H p.1 p.2.1 p.2.2 (x : ℂ))
      (𝓝[Iio 1] 1) (𝓝 L)) :
    connectionMinusSecondCramerCoefficient H p = L := by
  let δ : ℂ := p.2.2 - p.1 - p.2.1
  let F : Filter ℝ := 𝓝[Iio 1] 1
  have hcMinus : ∀ n : ℕ, (1 + p.1 + p.2.1 - p.2.2) ≠ -n := by
    intro n hn
    have hδn : δ = (n + 1 : ℕ) := by
      dsimp [δ]
      trans 1 - (-n)
      · rw [← hn]
        ring
      push_cast; ring
    exact hp.2 (n + 1) (by assumption)
  have hcPlus : ∀ n : ℕ, (1 + p.2.2 - p.1 - p.2.1) ≠ -n := by
    intro n hn
    have hcast : -((n + 1 : ℕ) : ℂ) = (-(n + 1 : ℤ) : ℂ) := by norm_cast
    have hδn : δ = -(n + 1 : ℕ) := by
      dsimp [δ]
      trans -n - 1
      · rw [← hn]
        ring
      push_cast; ring
    have hInt := hp.2 (-(n + 1))
    apply hInt
    simpa [δ] using hδn
  have harg : Tendsto (fun x : ℝ => 1 - (x : ℂ)) F (𝓝 0) := by
    have hsub : Tendsto (1 - ·) F (𝓝 0) := by
      have hid : Tendsto id F (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hconst : Tendsto (fun _ => (1 : ℝ)) F (𝓝 1) := tendsto_const_nhds
      simpa using hconst.sub hid
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hsub
  have hGminus : Tendsto
      (fun x : ℝ => gaussGMinus H p.1 p.2.1 p.2.2 (x : ℂ)) F (𝓝 1) := by
    have hzero := gaussFamily_tendsto_one_at_zero hH p.1 p.2.1
      _ hcMinus
    simpa [gaussGMinus, F, Function.comp_def] using hzero.comp harg
  have hshift : Tendsto
      (fun x : ℝ => H (p.2.2 - p.2.1) (p.2.2 - p.1)
        (1 + p.2.2 - p.1 - p.2.1) (1 - (x : ℂ))) F (𝓝 1) := by
    exact (gaussFamily_tendsto_one_at_zero hH _ _ _ hcPlus).comp harg
  have hpower : Tendsto (fun x : ℝ => (1 - (x : ℂ)) ^ (-δ)) F (𝓝 0) := by
    apply tendsto_one_sub_ofReal_cpow_zero _
    conv_rhs => equals p.1.re + p.2.1.re - p.2.2.re =>
      simp [δ]
      ring
    assumption
  have hscaledMinus : Tendsto
      (fun x : ℝ => (1 - (x : ℂ)) ^ (-δ) *
        gaussGMinus H p.1 p.2.1 p.2.2 (x : ℂ)) F (𝓝 0) := by
    simpa using hpower.mul hGminus
  have hscaledPlus : Tendsto
      (fun x : ℝ => (1 - (x : ℂ)) ^ (-δ) *
        gaussGPlus H p.1 p.2.1 p.2.2 (x : ℂ)) F (𝓝 1) := by
    have heq : (fun x : ℝ => (1 - x) ^ (-δ) *
        gaussGPlus H p.1 p.2.1 p.2.2 x) =ᶠ[F]
        (fun x => H (p.2.2 - p.2.1) (p.2.2 - p.1)
          (1 + p.2.2 - p.1 - p.2.1) (1 - x)) := by
      filter_upwards [eventually_mem_nhdsWithin] with x hx
      have hxlt : x < 1 := by assumption
      erw [← mul_assoc, ← Complex.cpow_add _ _ (by
        apply sub_ne_zero.mpr
        exact_mod_cast (ne_of_lt hxlt).symm), neg_add_cancel,
        Complex.cpow_zero, one_mul]
    exact hshift.congr' heq.symm
  let C₁ := connectionMinusFirstCramerCoefficient H p
  let C₂ := connectionMinusSecondCramerCoefficient H p
  have hRHS : Tendsto
      (fun x : ℝ => C₁ * ((1 - (x : ℂ)) ^ (-δ) *
          gaussGMinus H p.1 p.2.1 p.2.2 (x : ℂ)) +
        C₂ * ((1 - (x : ℂ)) ^ (-δ) *
          gaussGPlus H p.1 p.2.1 p.2.2 (x : ℂ))) F (𝓝 C₂) := by
    simpa [C₁, C₂] using
      (tendsto_const_nhds.mul hscaledMinus).add
        (tendsto_const_nhds.mul hscaledPlus)
  have hcut : ∀ᶠ x : ℝ in F, (x : ℂ) ∈ gaussCutPlane := by
    filter_upwards [(by
      change ∀ᶠ x : ℝ in 𝓝[Iio 1] 1, x < 1
      simpa only [mem_Iio] using
        (eventually_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[Iio 1] 1, x ∈ Iio 1)), (by
      exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_gt_nhds (show 0 < 1 from by norm_num)))] with x hxlt hxpos
    right
    exact ⟨hxpos, hxlt⟩
  have hFne : NeBot F := by
    exact isLUB_Iio.nhdsWithin_neBot ⟨0, by norm_num⟩
  refine tendsto_nhds_unique' hFne hRHS (hF.congr' ?_)
  filter_upwards [hcut] with x hx
  rw [gaussFMinus_eq_connectionMidpointCramer hH hp (x : ℂ) hx]
  ring

/-- Generic first-coefficient extraction from any cut-plane expansion in the one-end basis. -/
private theorem firstCramer_eq_of_endpoint_expansion
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain)
    {L C₁ C₂ : ℂ} (δ : ℂ) (hδeq : δ = p.2.2 - p.1 - p.2.1)
    (hδ : 0 < δ.re) (f : ℂ → ℂ)
    (hF : Tendsto (fun x : ℝ => f x) (𝓝[Iio 1] 1) (𝓝 L))
    (hExpansion : ∀ z ∈ gaussCutPlane,
      f z = C₁ * gaussGMinus H p.1 p.2.1 p.2.2 z +
        C₂ * gaussGPlus H p.1 p.2.1 p.2.2 z) :
    C₁ = L := by
  let F : Filter ℝ := 𝓝[Iio 1] 1
  have hcMinus : ∀ n : ℕ, (1 + p.1 + p.2.1 - p.2.2) ≠ -n := by
    intro n hn
    have hδn : δ = (n + 1 : ℕ) := by
      rw [hδeq]
      trans 1 - (-n)
      · rw [← hn]
        ring
      push_cast; ring
    apply hp.2 (n + 1)
    exact Eq.trans hδeq.symm hδn
  have hcPlus : ∀ n : ℕ, (1 + p.2.2 - p.1 - p.2.1) ≠ -n := by
    intro n hn
    have hδn : δ = -(n + 1 : ℕ) := by
      rw [hδeq]
      trans -n - 1
      · rw [← hn]
        ring
      push_cast; ring
    have hInt := hp.2 (-(n + 1))
    apply hInt
    simpa [hδeq] using hδn
  have harg : Tendsto (fun x : ℝ => 1 - (x : ℂ)) F (𝓝 0) := by
    have hsub : Tendsto (1 - ·) F (𝓝 0) := by
      have hid : Tendsto id F (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hconst : Tendsto (fun _ => (1 : ℝ)) F (𝓝 1) := tendsto_const_nhds
      simpa using hconst.sub hid
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hsub
  have hGminus : Tendsto
      (fun x : ℝ => gaussGMinus H p.1 p.2.1 p.2.2 (x : ℂ)) F (𝓝 1) := by
    have hzero := gaussFamily_tendsto_one_at_zero hH p.1 p.2.1
      _ hcMinus
    simpa [gaussGMinus, F, Function.comp_def] using hzero.comp harg
  have hGplus : Tendsto
      (fun x : ℝ => gaussGPlus H p.1 p.2.1 p.2.2 x) F (𝓝 0) := by
    simpa [gaussGPlus, hδeq, F] using (tendsto_one_sub_ofReal_cpow_zero δ hδ).mul ((gaussFamily_tendsto_one_at_zero hH _ _ _ hcPlus).comp harg)
  have hcut : ∀ᶠ x : ℝ in F, (x : ℂ) ∈ gaussCutPlane := by
    filter_upwards [(by
      change ∀ᶠ x : ℝ in 𝓝[Iio 1] 1, x < 1
      simpa only [mem_Iio] using
        (eventually_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[Iio 1] 1, x ∈ Iio 1)), (by
      exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_gt_nhds (show 0 < 1 from by norm_num)))] with x hxlt hxpos
    right
    exact ⟨hxpos, hxlt⟩
  have hRight := hF.congr' (by
          filter_upwards [hcut] with x hx
          exact hExpansion _ hx)
  have hFne : NeBot F := by
    exact isLUB_Iio.nhdsWithin_neBot ⟨0, by norm_num⟩
  exact tendsto_nhds_unique' hFne (by
    simpa using (tendsto_const_nhds.mul hGminus).add
      (tendsto_const_nhds.mul hGplus)) hRight

/-- Generic second-coefficient extraction from a rescaled cut-plane expansion in the one-end
basis. -/
private theorem secondCramer_eq_of_scaled_endpoint_expansion
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain)
    {L C₁ C₂ : ℂ} (δ : ℂ) (hδeq : δ = p.2.2 - p.1 - p.2.1)
    (hδ : 0 < (-δ).re) (f : ℂ → ℂ)
    (hF : Tendsto (fun x : ℝ => (1 - x) ^ (-δ) * f x)
      (𝓝[Iio 1] 1) (𝓝 L))
    (hExpansion : ∀ z ∈ gaussCutPlane,
      f z = C₁ * gaussGMinus H p.1 p.2.1 p.2.2 z +
        C₂ * gaussGPlus H p.1 p.2.1 p.2.2 z) :
    C₂ = L := by
  let F : Filter ℝ := 𝓝[Iio 1] 1
  have hcMinus : ∀ n : ℕ, (1 + p.1 + p.2.1 - p.2.2) ≠ -n := by
    intro n hn
    have hδn : δ = (n + 1 : ℕ) := by
      rw [hδeq]
      trans 1 - (-n)
      · rw [← hn]
        ring
      push_cast; ring
    apply hp.2 (n + 1)
    exact Eq.trans hδeq.symm hδn
  have hcPlus : ∀ n : ℕ, (1 + p.2.2 - p.1 - p.2.1) ≠ -n := by
    intro n hn
    have hδn : δ = -(n + 1 : ℕ) := by
      rw [hδeq]
      trans -n - 1
      · rw [← hn]
        ring
      push_cast; ring
    have hInt := hp.2 (-(n + 1))
    apply hInt
    simpa [hδeq] using hδn
  have harg : Tendsto (fun x : ℝ => 1 - (x : ℂ)) F (𝓝 0) := by
    have hsub : Tendsto (1 - ·) F (𝓝 0) := by
      have hid : Tendsto id F (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hconst : Tendsto (fun _ => (1 : ℝ)) F (𝓝 1) := tendsto_const_nhds
      simpa using hconst.sub hid
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hsub
  have hGminus : Tendsto
      (fun x : ℝ => gaussGMinus H p.1 p.2.1 p.2.2 (x : ℂ)) F (𝓝 1) := by
    have hzero := gaussFamily_tendsto_one_at_zero hH p.1 p.2.1
      _ hcMinus
    simpa [gaussGMinus, F, Function.comp_def] using hzero.comp harg
  have hshift : Tendsto
      (fun x : ℝ => H (p.2.2 - p.2.1) (p.2.2 - p.1)
        (1 + p.2.2 - p.1 - p.2.1) (1 - (x : ℂ))) F (𝓝 1) := (gaussFamily_tendsto_one_at_zero hH _ _ _ hcPlus).comp harg
  have hscaledMinus : Tendsto
      (fun x : ℝ => (1 - (x : ℂ)) ^ (-δ) *
        gaussGMinus H p.1 p.2.1 p.2.2 (x : ℂ)) F (𝓝 0) := by
    simpa using (tendsto_one_sub_ofReal_cpow_zero _ hδ).mul hGminus
  have hscaledPlus : Tendsto
      (fun x : ℝ => (1 - (x : ℂ)) ^ (-δ) *
        gaussGPlus H p.1 p.2.1 p.2.2 (x : ℂ)) F (𝓝 1) := by
    have heq : (fun x : ℝ => (1 - x) ^ (-δ) *
        gaussGPlus H p.1 p.2.1 p.2.2 x) =ᶠ[F]
        (fun x => H (p.2.2 - p.2.1) (p.2.2 - p.1)
          (1 + p.2.2 - p.1 - p.2.1) (1 - x)) := by
      filter_upwards [eventually_mem_nhdsWithin] with x hx
      have hxlt := hx
      simp [gaussGPlus, ← hδeq]
      rw [← mul_assoc, ← Complex.cpow_add _ _ (by
        apply sub_ne_zero.mpr
        exact_mod_cast (ne_of_lt hxlt).symm), neg_add_cancel,
        Complex.cpow_zero, one_mul]
    exact hshift.congr' heq.symm
  have hcut : ∀ᶠ x : ℝ in F, (x : ℂ) ∈ gaussCutPlane := by
    have hlt := (eventually_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[Iio 1] 1, x ∈ Iio 1)
    simp only [mem_Iio] at hlt
    have hpos : ∀ᶠ x : ℝ in F, 0 < x := Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_gt_nhds (show 0 < 1 from by norm_num))
    filter_upwards [hlt, hpos] with x hxlt hxpos
    right
    exact ⟨hxpos, hxlt⟩
  have hRight : Tendsto
      (fun x : ℝ => C₁ * ((1 - (x : ℂ)) ^ (-δ) *
          gaussGMinus H p.1 p.2.1 p.2.2 (x : ℂ)) +
        C₂ * ((1 - (x : ℂ)) ^ (-δ) *
          gaussGPlus H p.1 p.2.1 p.2.2 (x : ℂ))) F (𝓝 L) := hF.congr' (by
            filter_upwards [hcut] with x hx
            rw [hExpansion (x : ℂ) hx]
            ring)
  have hFne : NeBot F := by
    exact isLUB_Iio.nhdsWithin_neBot ⟨0, by norm_num⟩
  exact tendsto_nhds_unique' hFne (by
    simpa using (tendsto_const_nhds.mul hscaledMinus).add
      (tendsto_const_nhds.mul hscaledPlus)) hRight

/-- The same endpoint extraction applies to the second zero-basis solution `F₊`; its midpoint
Cramer coefficients are thus identified by the corresponding (possibly rescaled) Euler limits. -/
theorem connectionPlusFirstCramer_eq_of_endpoint_limit
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain)
    {L : ℂ} (hδ : 0 < (p.2.2 - p.1 - p.2.1).re)
    (hF : Tendsto (fun x : ℝ => gaussFPlus H p.1 p.2.1 p.2.2 x)
      (𝓝[Iio 1] 1) (𝓝 L)) :
    connectionPlusFirstCramerCoefficient H p = L := by
  exact firstCramer_eq_of_endpoint_expansion hH hp
    (δ := p.2.2 - p.1 - p.2.1) rfl hδ _
    hF (gaussFPlus_eq_connectionMidpointCramer hH hp)

/-- The rescaled endpoint extraction also identifies the second Cramer coefficient of `F₊`. -/
theorem connectionPlusSecondCramer_eq_of_scaled_endpoint_limit
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    {p : ℂ × ℂ × ℂ} (hp : p ∈ gaussConnectionParameterDomain)
    {L : ℂ} (hδ : 0 < (p.1 + p.2.1 - p.2.2).re)
    (hF : Tendsto
      (fun x : ℝ => (1 - (x : ℂ)) ^ (-(p.2.2 - p.1 - p.2.1)) *
        gaussFPlus H p.1 p.2.1 p.2.2 (x : ℂ))
      (𝓝[Iio 1] 1) (𝓝 L)) :
    connectionPlusSecondCramerCoefficient H p = L := secondCramer_eq_of_scaled_endpoint_expansion hH hp
    (δ := p.2.2 - p.1 - p.2.1) rfl (by
      have hreal : (-(p.2.2 - p.1 - p.2.1)).re =
          (p.1 + p.2.1 - p.2.2).re := by ring
      exact hreal ▸ hδ) _
    hF (gaussFPlus_eq_connectionMidpointCramer hH hp)

end DOZZ.Proofs

section

/-! Evaluation of the first zero-basis connection coefficient from the real Euler integral. -/

namespace DOZZ.Proofs

open Filter Set
open scoped Topology

/-- On the real Euler region, the first midpoint Cramer coefficient is the first Gamma
coefficient. Nonintegrality is retained only for the ODE connection-basis hypotheses. -/
theorem connectionMinusFirstCramer_eq_gamma_of_real
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < c - a - b)
    (hcInt : (c : ℂ) ∈ gaussConnectionIntegerRangeᶜ)
    (hδInt : ((c - a - b : ℝ) : ℂ) ∈ gaussConnectionIntegerRangeᶜ) :
    connectionMinusFirstCramerCoefficient H (a, b, c) =
      gaussConnectionMinusGammaCoefficient₁ (a, b, c) := by
  let p : ℂ × ℂ × ℂ := (a, b, c)
  have hc : 0 < c := by linarith
  have hcb : 0 < c - b := by linarith
  have hca : 0 < c - a := by linarith
  have hp : p ∈ gaussConnectionParameterDomain := by
    constructor
    · intro n heq
      apply hcInt
      exact ⟨n, heq.symm⟩
    · intro n heq
      apply hδInt
      refine ⟨n, ?_⟩
      refine Eq.trans heq.symm ?_
      push_cast; ring
  have hEulerEq : ∀ᶠ x : ℝ in 𝓝[Iio 1] 1,
      H a b c x =
        ((Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) : ℝ) : ℂ) *
          realGaussEulerKernelIntegral a b c x := by
    filter_upwards [(Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_gt_nhds (show 0 < 1 by norm_num))), (by
      change ∀ᶠ x : ℝ in 𝓝[Iio 1] 1, x ∈ Iio 1
      simpa only [mem_Iio] using
        (eventually_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[Iio 1] 1, x ∈ Iio 1))] with x hx hx1
    simpa [realGaussEulerKernelIntegral] using (realGaussEulerIntegral_eq_family hH a b c x ha hb hcb hx hx1).symm
  have hF := Filter.Tendsto.congr' (hEulerEq.mono fun x hx => hx.symm) (by
      convert Complex.continuous_ofReal.continuousAt.tendsto.comp
        (realGaussEulerKernelIntegral_tendsto_gauss_value a b c ha hb hδ) using 1
      · funext x
        simp)
  have hGamma :
      (Real.Gamma c * Real.Gamma (c - a - b) /
          (Real.Gamma (c - a) * Real.Gamma (c - b)) : ℝ) =
        gaussConnectionMinusGammaCoefficient₁ p := by
    dsimp [gaussConnectionMinusGammaCoefficient₁, p]
    rw [show c - a - b = ((c - a - b : ℝ) : ℂ) by push_cast; ring,
      show c - a = ((c - a : ℝ) : ℂ) by push_cast; ring,
      show c - b = ((c - b : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal (c - b)]
    push_cast
    field_simp [(Real.Gamma_pos_of_pos hc).ne', (Real.Gamma_pos_of_pos hδ).ne', (Real.Gamma_pos_of_pos hca).ne', (Real.Gamma_pos_of_pos hcb).ne']
  refine (connectionMinusFirstCramer_eq_of_endpoint_limit hH hp ?_ hF).trans hGamma
  conv_rhs => arg 1; equals ((c - a - b : ℝ) : ℂ) => push_cast; ring
  exact hδ

end DOZZ.Proofs

end

section

/-! Evaluation of the second zero-basis connection coefficient from Euler's transformation. -/

namespace DOZZ.Proofs

open Filter Set
open scoped Topology

/-- On the negative-excess real Euler region, the second midpoint Cramer coefficient is the
second Gamma coefficient. Euler's transformation converts the endpoint into a positive-excess
Euler integral, where dominated convergence applies. -/
theorem connectionMinusSecondCramer_eq_gamma_of_real
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hca : 0 < c - a) (hcb : 0 < c - b) (hδ : c - a - b < 0)
    (hcInt : (c : ℂ) ∈ gaussConnectionIntegerRangeᶜ)
    (hδInt : ((c - a - b : ℝ) : ℂ) ∈ gaussConnectionIntegerRangeᶜ) :
    connectionMinusSecondCramerCoefficient H (a, b, c) =
      gaussConnectionMinusGammaCoefficient₂ (a, b, c) := by
  let p : ℂ × ℂ × ℂ := (a, b, c)
  have hc : 0 < c := by linarith
  have heta : 0 < a + b - c := by linarith
  have hp : p ∈ gaussConnectionParameterDomain := by
    constructor
    · intro n heq
      apply hcInt
      exact ⟨n, heq.symm⟩
    · intro n heq
      apply hδInt
      refine ⟨n, ?_⟩
      refine Eq.trans heq.symm ?_
      push_cast; ring
  let F : Filter ℝ := 𝓝[Iio 1] 1
  let η : ℝ := a + b - c
  have hη : η = c - (c - a) - (c - b) := by ring
  have hη' : c - (c - a) - (c - b) = η := hη.symm
  have hca' : c - (c - a) = a := by ring
  have hcb' : c - (c - b) = b := by ring
  have hη'' : a - (c - b) = η := by ring
  have hcbTrans : 0 < c - (c - b) := by
    simpa using hb
  have hEulerValue := realGaussEulerKernelIntegral_tendsto_gauss_value
    _ _ c hca hcb (by linarith)
  have hEulerValueC : Tendsto
      (fun x : ℝ =>
        ((Real.Gamma c / (Real.Gamma (c - b) * Real.Gamma b) : ℂ) *
          (realGaussEulerKernelIntegral (c - a) (c - b) c x : ℂ)))
      F
      (𝓝 ((Real.Gamma c * Real.Gamma η /
        (Real.Gamma a * Real.Gamma b) : ℝ) : ℂ)) := by
    have hvalue' : Tendsto
        ((Real.Gamma c / (Real.Gamma (c - b) * Real.Gamma b)) *
            realGaussEulerKernelIntegral (c - a) (c - b) c ·)
        F (𝓝 (Real.Gamma c * Real.Gamma η /
          (Real.Gamma a * Real.Gamma b))) := by
      simpa [hca', hcb', hη''] using hEulerValue
    have hvalueC0 : Tendsto
        (fun x : ℝ =>
          (((Real.Gamma c / (Real.Gamma (c - b) * Real.Gamma b) : ℝ) *
            realGaussEulerKernelIntegral (c - a) (c - b) c x : ℝ) : ℂ))
        F (𝓝 ((Real.Gamma c * Real.Gamma η /
          (Real.Gamma a * Real.Gamma b) : ℝ) : ℂ)) := by
      simpa only [Function.comp_def] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hvalue')
    apply hvalueC0.congr'
    filter_upwards with x
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul]
  have hxpos : ∀ᶠ x : ℝ in F, 0 < x := by
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num))
  have hxlt : ∀ᶠ x : ℝ in F, x < 1 := by
    dsimp [F]
    simpa only [mem_Iio] using
      (eventually_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[Iio (1 : ℝ)] 1, x ∈ Iio 1)
  have hδcast : ((c - a - b : ℝ) : ℂ) = (c : ℂ) - a - b := by
    push_cast
    ring
  have hEulerEq :
      (fun x : ℝ => (1 - (x : ℂ)) ^ (-((c : ℂ) - (a : ℂ) - (b : ℂ))) *
        gaussFMinus H (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)) =ᶠ[F]
      (fun x : ℝ =>
        Real.Gamma c /
          (Real.Gamma (c - b) * Real.Gamma b) *
          realGaussEulerKernelIntegral (c - a) (c - b) c x) := by
    filter_upwards [hxpos, hxlt] with x hx hx1
    have htransform := realGaussEulerTransform_family hH a b c x ha hb hca hcb hx hx1
    have hbase : (1 : ℂ) - x ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast (ne_of_lt hx1).symm
    conv_lhs => rhs; equals H a b (c : ℂ) (x : ℂ) => rfl
    rw [htransform, ← mul_assoc, ← Complex.cpow_add _ _ hbase, neg_add_cancel,
      Complex.cpow_zero, one_mul]
    simpa [realGaussEulerKernelIntegral, Complex.ofReal_div,
      Complex.ofReal_mul] using (realGaussEulerIntegral_eq_family hH (c - a) (c - b) c x
        hca hcb hcbTrans hx hx1).symm
  have hcoeff := connectionMinusSecondCramer_eq_of_scaled_endpoint_limit
    hH hp (by
      conv_rhs => arg 1; equals ((a + b - c : ℝ) : ℂ) =>
        push_cast
        ring
      exact heta) (by simpa [F, p, η] using hEulerValueC.congr' hEulerEq.symm)
  have hGamma :
      ((Real.Gamma c * Real.Gamma η /
          (Real.Gamma a * Real.Gamma b) : ℝ) : ℂ) =
        gaussConnectionMinusGammaCoefficient₂ p := by
    dsimp [gaussConnectionMinusGammaCoefficient₂, p, η]
    conv_rhs => arg 1; arg 1; arg 2; arg 1; equals ((a + b - c : ℝ) : ℂ) => push_cast; ring
    rw [Complex.Gamma_ofReal c, Complex.Gamma_ofReal, Complex.Gamma_ofReal a,
      Complex.Gamma_ofReal b]
    push_cast
    field_simp [(Real.Gamma_pos_of_pos hc).ne', (Real.Gamma_pos_of_pos heta).ne', (Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hb).ne']
  simpa [p] using hcoeff.trans (by
    simpa only [Complex.ofReal_mul, Complex.ofReal_div] using hGamma)

end DOZZ.Proofs

end

section

/-! Euler endpoint evaluations for the two `F₊` connection coefficients. -/

namespace DOZZ.Proofs

open Filter Set
open scoped Topology

private theorem gaussPlus_power_tendsto_one (c : ℝ) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ ((1 - c : ℝ) : ℂ))
      (𝓝[Iio 1] 1) (𝓝 1) := by
  simpa [Function.comp_def] using (Complex.continuousAt_ofReal_cpow_const 1 _
    (Or.inr (by norm_num))).tendsto.comp (tendsto_id.mono_left nhdsWithin_le_nhds)

/-- In the positive-excess Euler region, the first midpoint coefficient of `F₊` is its Gamma
value. The ordinary Euler integral applies to the shifted parameters in the definition of `F₊`. -/
theorem connectionPlusFirstCramer_eq_gamma_of_real
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℝ) (hA : 0 < a - c + 1) (hB : 0 < b - c + 1)
    (hδ : 0 < c - a - b)
    (hcInt : (c : ℂ) ∈ gaussConnectionIntegerRangeᶜ)
    (hδInt : ((c - a - b : ℝ) : ℂ) ∈ gaussConnectionIntegerRangeᶜ) :
    connectionPlusFirstCramerCoefficient H (a, b, c) =
      gaussConnectionPlusGammaCoefficient₁ (a, b, c) := by
  let A := a - c + 1
  let B := b - c + 1
  let C := 2 - c
  let p : ℂ × ℂ × ℂ := (a, b, c)
  have hδ' : C - A - B = c - a - b := by ring
  have hCA : C - A = 1 - a := by ring
  have hCB : C - B = 1 - b := by ring
  have hCpos : 0 < C := by
    have hCApos : 0 < C - A := by linarith
    linarith
  have hCApos : 0 < C - A := by linarith
  have hCBpos : 0 < C - B := by linarith
  have hp : p ∈ gaussConnectionParameterDomain := by
    constructor
    · intro n hn
      apply hcInt
      exact ⟨n, hn.symm⟩
    · intro n hn
      apply hδInt
      refine ⟨n, ?_⟩
      refine Eq.trans hn.symm ?_
      push_cast; ring
  let K := realGaussEulerKernelIntegral A B C
  let N := Real.Gamma C / (Real.Gamma B * Real.Gamma (C - B))
  let L := Real.Gamma C * Real.Gamma (C - A - B) /
    (Real.Gamma (C - A) * Real.Gamma (C - B))
  have hEuler := realGaussEulerKernelIntegral_tendsto_gauss_value A B C hA hB
    (by exact hδ' ▸ hδ)
  have hEulerC : Tendsto (fun x : ℝ => ((N * K x : ℝ) : ℂ))
      (𝓝[Iio 1] 1) (𝓝 L) := by
    simpa only [Function.comp_def, N, K, L] using Complex.continuous_ofReal.continuousAt.tendsto.comp hEuler
  have hFvalue : Tendsto (fun x : ℝ =>
      (x : ℂ) ^ ((1 - c : ℝ) : ℂ) * ((N * K x : ℝ) : ℂ))
      (𝓝[Iio 1] 1) (𝓝 (L : ℂ)) := by
    simpa using (gaussPlus_power_tendsto_one c).mul hEulerC
  have hEulerEq : (fun x : ℝ => gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)) =ᶠ[𝓝[Iio 1] 1]
      (fun x : ℝ => (x : ℂ) ^ ((1 - c : ℝ) : ℂ) * ((N * K x : ℝ) : ℂ)) := by
    have hxlt : ∀ᶠ x : ℝ in 𝓝[Iio 1] 1, x < 1 := by
      simpa only [mem_Iio] using
        (eventually_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[Iio 1] 1, x ∈ Iio 1)
    filter_upwards [(Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_gt_nhds (show 0 < 1 by norm_num))), hxlt] with x hx hx1
    have hEulerFamily := realGaussEulerIntegral_eq_family hH A B C x hA hB hCBpos hx hx1
    have hEulerFamily' : N * K x =
        H A B C x := by
      assumption
    have hAc : (a : ℂ) - c + 1 = A := by dsimp [A]; push_cast; ring
    have hBc : (b : ℂ) - c + 1 = B := by dsimp [B]; push_cast; ring
    have hCc : (2 : ℂ) - c = C := by dsimp [C]; push_cast; ring
    trans x ^ ((1 - c : ℝ) : ℂ) *
      H A B C x
    · simp only [gaussFPlus]
      simp_all
    rw [← hEulerFamily', ← Complex.ofReal_mul]
  have hF := hFvalue.congr' hEulerEq.symm
  have hδre : 0 < ((c : ℂ) - a - b).re := by
    conv_rhs => arg 1; equals ((c - a - b : ℝ) : ℂ) => push_cast; ring
    exact hδ
  have hGamma : L = gaussConnectionPlusGammaCoefficient₁ p := by
    have hΓδ : Real.Gamma (C - A - B) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by exact hδ' ▸ hδ)).ne'
    dsimp [L, gaussConnectionPlusGammaCoefficient₁, p]
    rw [show (2 : ℂ) - c = C by simp [C],
      show c - a - b = ((c - a - b : ℝ) : ℂ) by push_cast; ring,
      show 1 - a = ((C - A : ℝ) : ℂ) by simp [hCA],
      show 1 - b = ((C - B : ℝ) : ℂ) by simp [hCB],
      Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal (C - B)]
    conv_rhs => lhs; lhs; rhs; rhs; equals Real.Gamma (C - A - B) => rw [hδ']
    push_cast
    field_simp [(Real.Gamma_pos_of_pos hCpos).ne', hΓδ, (Real.Gamma_pos_of_pos hCApos).ne', (Real.Gamma_pos_of_pos hCBpos).ne']
  exact (connectionPlusFirstCramer_eq_of_endpoint_limit hH hp hδre hF).trans hGamma

/-- In the negative-excess Euler region, the second midpoint coefficient of `F₊` is its Gamma
value. Euler's transformation moves the shifted integral to positive excess before taking the
endpoint limit. -/
theorem connectionPlusSecondCramer_eq_gamma_of_real
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c : ℝ) (hA : 0 < a - c + 1) (hB : 0 < b - c + 1)
    (h1a : 0 < 1 - a) (h1b : 0 < 1 - b) (hδ : c - a - b < 0)
    (hcInt : (c : ℂ) ∈ gaussConnectionIntegerRangeᶜ)
    (hδInt : ((c - a - b : ℝ) : ℂ) ∈ gaussConnectionIntegerRangeᶜ) :
    connectionPlusSecondCramerCoefficient H (a, b, c) =
      gaussConnectionPlusGammaCoefficient₂ (a, b, c) := by
  let A : ℝ := a - c + 1
  let B : ℝ := b - c + 1
  let C := 2 - c
  let A' := 1 - a
  let B' := 1 - b
  let p : ℂ × ℂ × ℂ := (a, b, c)
  have hδ' : C - A - B = c - a - b := by ring
  have hCA : C - A = A' := by ring
  have hCB : C - B = B' := by ring
  have htransA : C - A' = A := by ring
  have htransB : C - B' = B := by ring
  have heta : 0 < a + b - c := by linarith
  have heta' : C - A' - B' = a + b - c := by ring
  have hp : p ∈ gaussConnectionParameterDomain := by
    constructor
    · intro n hn
      apply hcInt
      exact ⟨n, hn.symm⟩
    · intro n hn
      apply hδInt
      refine ⟨n, ?_⟩
      refine Eq.trans hn.symm ?_
      push_cast; ring
  let K := realGaussEulerKernelIntegral A' B' C
  let N := Real.Gamma C / (Real.Gamma B' * Real.Gamma (C - B'))
  let L := Real.Gamma C * Real.Gamma (C - A' - B') /
    (Real.Gamma (C - A') * Real.Gamma (C - B'))
  have hEuler := realGaussEulerKernelIntegral_tendsto_gauss_value A' B' C h1a h1b
    (heta' ▸ heta)
  have hEulerC := Complex.continuous_ofReal.continuousAt.tendsto.comp hEuler
  have hFvalue := (gaussPlus_power_tendsto_one c).mul hEulerC
  have hEulerEq : (fun x : ℝ =>
      (1 - (x : ℂ)) ^ (-((c : ℂ) - (a : ℂ) - (b : ℂ))) *
        gaussFPlus H (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)) =ᶠ[𝓝[Iio 1] 1]
      (fun x : ℝ => (x : ℂ) ^ ((1 - c : ℝ) : ℂ) * ((N * K x : ℝ) : ℂ)) := by
    filter_upwards [(Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_gt_nhds (show 0 < 1 by norm_num))), (by
      change ∀ᶠ x : ℝ in 𝓝[Iio 1] 1, x ∈ Iio 1
      simpa only [mem_Iio] using
        (eventually_mem_nhdsWithin : ∀ᶠ x : ℝ in 𝓝[Iio 1] 1, x ∈ Iio 1))] with x hx hx1
    have hfamily := realGaussEulerIntegral_eq_family hH A' B' C x
      h1a h1b (htransB ▸ hB) hx hx1
    have hbase : (1 : ℂ) - x ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast (ne_of_lt hx1).symm
    have hdeltaCast : (C : ℂ) - A - B =
        c - a - b := by
      have hreal : C - A - B = c - a - b := by
        ring
      trans ((C - A - B : ℝ) : ℂ)
      · push_cast
        ring
      rw [congrArg Complex.ofReal hreal]
      push_cast; ring
    have hAc : (a : ℂ) - c + 1 = A := by dsimp [A]; push_cast; ring
    have hBc : (b : ℂ) - c + 1 = B := by dsimp [B]; push_cast; ring
    have hCc : (2 : ℂ) - c = C := by dsimp [C]; push_cast; ring
    calc
      _ = (1 - (x : ℂ)) ^ (-((c : ℂ) - a - b)) *
          ((x : ℂ) ^ ((1 - c : ℝ) : ℂ) *
            ((1 - (x : ℂ)) ^ ((C : ℂ) - (A : ℂ) - (B : ℂ)) *
              H (A' : ℂ) (B' : ℂ) (C : ℂ) (x : ℂ))) := by
        conv_lhs => arg 2; equals x ^ ((1 - c : ℝ) : ℂ) * H A B C x =>
          simp only [gaussFPlus]
          simp_all
        rw [realGaussEulerTransform_family hH A B C x
          hA hB (by exact hCA ▸ h1a) (by exact hCB ▸ h1b) hx hx1, hdeltaCast, hCA, hCB]
      _ = x ^ ((1 - c : ℝ) : ℂ) *
          H A' B' C x := by
        trans (x : ℂ) ^ ((1 - c : ℝ) : ℂ) *
          ((1 - (x : ℂ)) ^ (-((c : ℂ) - (a : ℂ) - (b : ℂ))) *
            ((1 - (x : ℂ)) ^ ((c : ℂ) - (a : ℂ) - (b : ℂ)) *
              H (A' : ℂ) (B' : ℂ) (C : ℂ) (x : ℂ)))
        · rw [hdeltaCast]
          ac_rfl
        conv_lhs => arg 2; rw [← mul_assoc, ← Complex.cpow_add _ _ hbase,
            neg_add_cancel, Complex.cpow_zero, one_mul]
      _ = (x : ℂ) ^ ((1 - c : ℝ) : ℂ) * ((N * K x : ℝ) : ℂ) := by
        conv_lhs => arg 2; equals N * K x =>
          symm
          assumption
        rw [← Complex.ofReal_mul]
  have hscaled := hFvalue.congr' hEulerEq.symm
  have hδendpoint : 0 < (p.1 + p.2.1 - p.2.2).re := by
    conv_rhs => arg 1; equals ((a + b - c : ℝ) : ℂ) =>
      push_cast
      ring
    exact heta
  have hcoeff := connectionPlusSecondCramer_eq_of_scaled_endpoint_limit
    hH hp hδendpoint (by assumption)
  apply hcoeff.trans
  have hΓη : Real.Gamma (a + b - c) ≠ 0 := (Real.Gamma_pos_of_pos heta).ne'
  have hΓA := (Real.Gamma_pos_of_pos hA).ne'
  dsimp [L, gaussConnectionPlusGammaCoefficient₂, p]
  rw [show (2 : ℂ) - c = C by simp [C],
    show a + b - c = ((a + b - c : ℝ) : ℂ) by push_cast; ring,
    show (a : ℂ) - c + 1 = A by simp [A], show (b : ℂ) - c + 1 = B by simp [B],
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal B,
    show C - A' - B' = a + b - c by ring, show C - A' = A by ring, show C - B' = B by ring]
  push_cast
  field_simp [hΓη, hΓA, (Real.Gamma_pos_of_pos hB).ne']

end DOZZ.Proofs

end
