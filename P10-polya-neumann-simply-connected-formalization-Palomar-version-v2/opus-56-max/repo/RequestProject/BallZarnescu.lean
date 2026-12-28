module

public import RequestProject.SmoothDomain
public import RequestProject.Transport
public import RequestProject.LipschitzChange
public import RequestProject.JordanWinding
public import RequestProject.GreenWinding
public import RequestProject.ExteriorConnected
public import RequestProject.WeightedMass
public import RequestProject.BZMap

/-!
# The Ball–Zarnescu approximation (External theorem BZ and Section 10)

* `BallZarnescuApprox Ω`: the data of External theorem BZ along a sequence `ε_n → 0`
  (homeomorphisms `f_n` of the plane with `f_n(Ω) = Ω_n ⊂ Ω` smooth, uniformly bi-Lipschitz on the
  closures, equal to the identity off shrinking closed collars, converging uniformly to the
  identity on `Ω̄`), and its existence `exists_ballZarnescu` (proved, via the flow-collar
  construction of `BZDist`–`BZMap`);
* `eventually_boundaryParam_ballZarnescu` (proved): for all large `n`, the transported curve
  `f_n ∘ γ` is a monotone Lipschitz reparametrization of a positively oriented boundary
  parametrization of `Ω_n`.
-/

@[expose] public section

open scoped Real ComplexConjugate
open MeasureTheory Filter Topology

noncomputable section

namespace PolyaNeumann

/-- The data of External theorem BZ (smooth topology-preserving inner approximation), along a
sequence `ε_n → 0` of the approximation parameter: homeomorphisms `f_n` of `ℝ² = ℂ` with
`f_n(Ω) = Ω_n ⊂ Ω` a bounded smooth domain (and hence `f_n(∂Ω) = ∂Ω_n`), uniformly bi-Lipschitz on
the closures, equal to the identity off closed boundary collars `C_n` which shrink to `∂Ω` (every
point of `Ω` lies outside `C_n` for all large `n`), and converging uniformly to the identity on
`Ω̄`. -/
structure BallZarnescuApprox (Ω : Set ℂ) where
  /-- The homeomorphisms `f_n`. -/
  map : ℕ → ℂ ≃ₜ ℂ
  smooth : ∀ n, IsSmoothDomain (map n '' Ω)
  subset : ∀ n, map n '' Ω ⊆ Ω
  /-- A common bi-Lipschitz constant. -/
  lip : NNReal
  lipschitz : ∀ n, LipschitzOnWith lip (map n) (closure Ω)
  lipschitz_symm : ∀ n, LipschitzOnWith lip (map n).symm (closure (map n '' Ω))
  /-- The boundary collars `C_n`. -/
  collar : ℕ → Set ℂ
  collar_closed : ∀ n, IsClosed (collar n)
  eq_self : ∀ n x, x ∉ collar n → map n x = x
  collar_shrink : ∀ x ∈ Ω, ∀ᶠ n in atTop, x ∉ collar n
  tendsto : TendstoUniformlyOn (fun n => (map n : ℂ → ℂ)) id atTop (closure Ω)
  /-- `f_n(Ω̄) ⊂ Ω`. -/
  closure_subset : ∀ n, map n '' closure Ω ⊆ Ω
  lip_pos : 0 < lip
  /-- The maps and their inverses are globally `lip`-Lipschitz. -/
  lipschitzWith : ∀ n, LipschitzWith lip (map n)
  lipschitzWith_symm : ∀ n, LipschitzWith lip (map n).symm

/-- External theorem BZ (Ball–Zarnescu, inner approximation case of Theorem 5.1(ii) and
Remark 5.3), along the sequence `ε_n = ε₀/(n+2)`: a bounded Lipschitz domain admits the
approximation data of `BallZarnescuApprox`. In the notation of the paper's External theorem BZ,
`C_ε = {|ρ| ≤ 3ε}` is closed, and `⋂_δ ⋃_{ε<δ} C_ε ⊂ ∂Ω` gives `collar_shrink`.

Proved here (rather than cited) by a flow-collar construction: `f_n` pushes points of the collar
`{|d_Ω| ≤ 2 M T_n}` along the flow of a field transversal to `∂Ω`, so that the boundary is moved
onto a level set `{ρ_n = ε_n}` of a smooth function close to the signed distance; here the
parameter is `T_n = T₀/(n+1)` instead of `ε₀/(n+2)`, which plays no role downstream. -/
theorem exists_ballZarnescu {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) : Nonempty (BallZarnescuApprox Ω) := by
  have hΩu : Ωᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    refine ⟨((|R| + 1 : ℝ) : ℂ), fun h => ?_⟩
    have := hR h
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at this
    linarith [le_abs_self R]
  obtain ⟨S⟩ := exists_bzSetting hb hL hL.1.2.nonempty hΩu
  set T : ℕ → ℝ := fun n => S.T₀ * (1 / ((n : ℝ) + 1))
  have hTpos : ∀ n, 0 < T n := fun n => by have := S.T₀_pos; positivity
  have hTle : ∀ n, T n ≤ S.T₀ := fun n => by
    have := S.T₀_pos
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    simp only [T]; nlinarith
  have hTlim : Tendsto T atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul S.T₀
    rwa [mul_zero] at h
  choose D hD using fun n => exists_bzLevelData S (hTpos n) (hTle n)
  have hM := S.M_pos
  refine ⟨{
    map := fun n => (D n).homeo
    smooth := fun n => (D n).isSmoothDomain_image hL.1 hΩu
    subset := fun n => by
      rintro _ ⟨x, hx, rfl⟩
      exact (D n).f_mem hL.1.1 hΩu hx
    lip := Real.toNNReal (max S.K₁ S.K₂)
    lipschitz := fun n => ((D n).lipschitzWith_f.weaken
      (Real.toNNReal_le_toNNReal (le_max_left _ _))).lipschitzOnWith
    lipschitz_symm := fun n => ((D n).lipschitzWith_g.weaken
      (Real.toNNReal_le_toNNReal (le_max_right _ _))).lipschitzOnWith
    collar := fun n => {x | |signedDist Ω x| ≤ 2 * S.M * T n}
    collar_closed := fun n =>
      isClosed_le (continuous_signedDist Ω).abs continuous_const
    eq_self := fun n x hx => by
      have hx' : 2 * S.M * (D n).T < |signedDist Ω x| := by
        rw [hD n]; exact not_le.mp hx
      exact (D n).f_eq_self hx'
    collar_shrink := fun x hx => by
      have hd : 0 < signedDist Ω x := (signedDist_pos_iff hL.1.1 hΩu).mpr hx
      have h1 : Tendsto (fun n => 2 * S.M * T n) atTop (𝓝 0) := by
        have h := hTlim.const_mul (2 * S.M)
        rwa [mul_zero] at h
      filter_upwards [h1.eventually (gt_mem_nhds hd)] with n hn
      simp only [not_le, abs_of_pos hd]
      exact hn
    tendsto := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro e he
      have h1 : Tendsto (fun n => S.M * (T n / 2)) atTop (𝓝 0) := by
        simpa using (hTlim.div_const 2).const_mul S.M
      filter_upwards [h1.eventually (gt_mem_nhds he)] with n hn x _
      rw [dist_comm, dist_eq_norm]
      have := (D n).norm_f_sub_le x
      rw [hD n] at this
      exact lt_of_le_of_lt this hn
    closure_subset := fun n => by
      rintro _ ⟨x, hx, rfl⟩
      exact (D n).f_mem_of_mem_closure hL.1.1 hΩu hx
    lip_pos := by
      have : (0 : ℝ) < S.K₁ := by
        unfold BZSetting.K₁
        have := S.La_nonneg; have := S.Lb_nonneg
        positivity
      exact Real.toNNReal_pos.mpr (lt_of_lt_of_le this (le_max_left _ _))
    lipschitzWith := fun n => (D n).lipschitzWith_f.weaken
      (Real.toNNReal_le_toNNReal (le_max_left _ _))
    lipschitzWith_symm := fun n => (D n).lipschitzWith_g.weaken
      (Real.toNNReal_le_toNNReal (le_max_right _ _)) }⟩

end PolyaNeumann

end
