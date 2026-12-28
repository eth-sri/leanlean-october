module

public import RequestProject.Poincare
public import RequestProject.Finite
public import RequestProject.CutTrace
public import RequestProject.SmallEnergy
public import RequestProject.PhaseInduction
public import RequestProject.BoundaryConnected
public import RequestProject.Resonance

/-!
# The strict Neumann Pólya inequality on simply connected planar domains

* `PolyaNeumann.strict_neumann_polya`: for every bounded simply connected Lipschitz domain
  `Ω ⊂ ℝ²` and every `j ≥ 1`, `|Ω| μ_j(Ω) < 4π j`;
* `PolyaNeumann.strict_neumann_polya_count`: for every `E > 0`, `N_N(E) > |Ω| E / (4π)`.

The phase count `M(E)` of the monodromy `U_E` equals `1` at small energies, is constant between
Neumann eigenvalues and jumps by at most the multiplicity at an eigenvalue, by the Cayley rank bounds
`small_energy_cayley_rank_bound` and `uniform_cayley_rank_bound`, both proved directly on Lipschitz
domains.  Hence `N_N(E) ≥ M(E) ≥ |Ω| E / (4π) + ‖U_E - 1‖ / (2π)`, and `U_E ≠ 1`.
-/

@[expose] public section

open scoped Real ComplexConjugate
open MeasureTheory Filter Topology

noncomputable section

namespace PolyaNeumann

/-! ### Lemma 3.3: the discrete Neumann spectrum -/

/-- Lemma 3.3: the Neumann eigenvalues of a Lipschitz domain are finite. -/
theorem neumannEigenvalue_lt_top {Ω : Set ℂ} (hL : IsLipschitzDomain Ω) (j : ℕ) :
    neumannEigenvalue Ω j < ⊤ :=
  neumannEigenvalue_lt_top_of_isOpen hL.1.1 hL.1.2.nonempty j

/-! ### Boundary parametrization and transport (Section 10) -/

/-- External theorem E3 (planar Lipschitz boundaries), in the form used here: the boundary of a
bounded simply connected Lipschitz domain is a single Lipschitz Jordan curve. That is, `∂Ω` has
a Lipschitz `2π`-periodic parametrization `γ` that is injective on `[0, 2π)` and has image
`∂Ω`.
Proved from `isPreconnected_frontier_of_simplyConnected` (the boundary is connected,
`BoundaryConnected.lean`) and `exists_jordanParam_of_isPreconnected_frontier` (a connected
Lipschitz boundary is a single Lipschitz Jordan curve, obtained by walking along the boundary
through uniform Lipschitz charts, `BoundaryChart.lean`, `BoundaryWalk.lean`, `BoundaryLoop.lean`). -/
theorem exists_lipschitzJordanParam_topological {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (hsc : SimplyConnectedSpace Ω) :
    ∃ γ : ℝ → ℂ, (∃ K, LipschitzWith K γ) ∧ Function.Periodic γ (2 * π) ∧
      Set.InjOn γ (Set.Ico 0 (2 * π)) ∧ γ '' Set.Icc 0 (2 * π) = frontier Ω :=
  exists_jordanParam_of_isPreconnected_frontier hb hL
    (isPreconnected_frontier_of_simplyConnected hb hL hsc)

/-- External theorem E3, exterior part: the exterior `ℂ \ Ω̄` of a bounded simply connected
Lipschitz domain is connected. Proved from `exists_lipschitzJordanParam_topological` (the
boundary is a continuous image of an interval, hence connected) and
`isConnected_compl_closure_of_frontier`. -/
theorem isConnected_compl_closure {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (hsc : SimplyConnectedSpace Ω) :
    IsConnected (closure Ω)ᶜ := by
  obtain ⟨γ, ⟨K, hK⟩, -, -, him⟩ := exists_lipschitzJordanParam_topological hb hL hsc
  refine isConnected_compl_closure_of_frontier hb hL ?_
  rw [← him]
  exact isPreconnected_Icc.image γ hK.continuous.continuousOn

/-- External theorem E3 with the winding-number form of Jordan separation: the boundary of a
bounded simply connected Lipschitz domain has a Lipschitz `2π`-periodic parametrization `γ`,
injective on `[0, 2π)` with image `∂Ω`, whose winding number is a constant `σ = ±1` on `Ω` (the
orientation) and vanishes off `Ω̄`.
Proved from `exists_lipschitzJordanParam_topological`, `isConnected_compl_closure` and
`windingNumber_pm_one_of_jordan`: winding numbers of closed Lipschitz curves are integers,
continuous off the curve and zero far away (`WindingNumber.lean`), hence constant on the
connected sets `Ω` and `ℂ \ Ω̄`; the jump of the winding number across the boundary at a
Lipschitz chart point is `±1` (`windingNumber_jump`). -/
theorem exists_lipschitzJordanParam_winding {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (hsc : SimplyConnectedSpace Ω) :
    ∃ γ : ℝ → ℂ, (∃ K, LipschitzWith K γ) ∧ Function.Periodic γ (2 * π) ∧
      Set.InjOn γ (Set.Ico 0 (2 * π)) ∧ γ '' Set.Icc 0 (2 * π) = frontier Ω ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (∀ z ∈ Ω, windingNumber γ z = σ) ∧
        ∀ z, z ∉ closure Ω → windingNumber γ z = 0 := by
  obtain ⟨γ, ⟨K, hK⟩, hper, hinj, him⟩ := exists_lipschitzJordanParam_topological hb hL hsc
  exact ⟨γ, ⟨K, hK⟩, hper, hinj, him, windingNumber_pm_one_of_jordan hb hL hK hper hinj him
    (isConnected_compl_closure hb hL hsc)⟩

/-- External theorem E3 (planar Lipschitz boundaries) with Green's formula: the boundary of a
bounded simply connected Lipschitz domain is a single Lipschitz Jordan curve. It has a Lipschitz
`2π`-periodic parametrization that is injective on `[0, 2π)`, and by Green's formula the
signed-area integral `∫₀^{2π} Im(conj γ · γ')` of this parametrization is `±2|Ω|` (the sign
depending on the orientation).
Proved from the topological statement `exists_lipschitzJordanParam_winding` and Green's formula
in its winding-number form (`integral_signedAreaDensity_of_winding`, `GreenWinding.lean`). -/
theorem exists_lipschitzJordanParam {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (hsc : SimplyConnectedSpace Ω) :
    ∃ γ : ℝ → ℂ, (∃ K, LipschitzWith K γ) ∧ Function.Periodic γ (2 * π) ∧
      Set.InjOn γ (Set.Ico 0 (2 * π)) ∧ γ '' Set.Icc 0 (2 * π) = frontier Ω ∧
      |∫ θ in (0 : ℝ)..(2 * π), signedAreaDensity γ θ| = 2 * (volume Ω).toReal := by
  obtain ⟨γ, ⟨K, hK⟩, hper, hinj, him, σ, hσ, hin, hout⟩ :=
    exists_lipschitzJordanParam_winding hb hL hsc
  refine ⟨γ, ⟨K, hK⟩, hper, hinj, him, ?_⟩
  rw [integral_signedAreaDensity_of_winding hL.1.1 hb hK him σ hin hout, abs_mul, abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg]
  rcases hσ with rfl | rfl <;> norm_num

/-- External theorem E3 and Definition 10.1: a bounded simply connected Lipschitz domain has
a single Lipschitz Jordan boundary curve, which admits a positively oriented
rescaled-arclength parametrization. Proved from the topological statement
`exists_lipschitzJordanParam` by reparametrizing by rescaled arclength and, if necessary,
reversing the orientation. -/
theorem exists_boundaryParam {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (hsc : SimplyConnectedSpace Ω) :
    ∃ γ : ℝ → ℂ, IsBoundaryParam Ω γ := by
  obtain ⟨γ, ⟨K, hK⟩, hper, hinj, him, harea⟩ := exists_lipschitzJordanParam hb hL hsc
  obtain ⟨γ1, ⟨K1, hK1⟩, hper1, hinj1, him1, ⟨c, hc, hspeed⟩, harea1, -⟩ :=
    exists_constSpeed_reparam hK hper hinj
  have hv : (0 : ℝ) ≤ 2 * (volume Ω).toReal := by positivity
  rcases (abs_eq hv).mp harea with hpos | hneg
  · exact ⟨γ1, ⟨⟨K1, hK1⟩, hper1, hinj1, him1.trans him, ⟨c, hc, hspeed⟩,
      show ∫ θ in (0 : ℝ)..(2 * π), signedAreaDensity γ1 θ = _ by rw [harea1, hpos]⟩⟩
  · obtain ⟨γ2, hK2, hper2, hinj2, him2, hspeed2, harea2⟩ :=
      exists_reverse_param hK1 hper1 hinj1 hspeed
    exact ⟨γ2, ⟨⟨K1, hK2⟩, hper2, hinj2, him2.trans (him1.trans him), ⟨c, hc, hspeed2⟩,
      show ∫ θ in (0 : ℝ)..(2 * π), signedAreaDensity γ2 θ = _ by
        rw [harea2, harea1, hneg, neg_neg]⟩⟩

/-! ### The counting inequality (Section 9) -/

/-- For a closed Lipschitz curve, the signed area integral does not depend on the base point:
`∫ Im(conj(γ - γ(0)) γ') = ∫ Im(conj γ · γ')`. -/
lemma integral_areaDensity_eq {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    (hclosed : γ (2 * π) = γ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), areaDensity γ θ = ∫ θ in (0 : ℝ)..(2 * π), signedAreaDensity γ θ := by
  have hloc : LocallyIntegrable (deriv γ) volume := locallyIntegrable_of_bounded
      (measurable_deriv γ).aestronglyMeasurable (norm_deriv_le_of_lipschitzWith hK)
  have hint : IntervalIntegrable (deriv γ) volume 0 (2 * π) :=
    (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hint1 : IntervalIntegrable (fun θ => conj (γ 0) * deriv γ θ) volume 0 (2 * π) :=
    hint.const_mul _
  have hint2 : IntervalIntegrable (fun θ => Complex.imCLM (conj (γ 0) * deriv γ θ)) volume 0
      (2 * π) := ⟨Complex.imCLM.integrable_comp hint1.1, Complex.imCLM.integrable_comp hint1.2⟩
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 (2 * π))
    (f := fun θ => γ θ - γ 0) (hK.continuous.sub continuous_const).continuousOn
  have hA : IntervalIntegrable (areaDensity γ) volume 0 (2 * π) := by
    refine (intervalIntegrable_const (c := R * K)).mono_fun'
      (areaDensity_aestronglyMeasurable hK.continuous).restrict ?_
    rw [Set.uIoc_of_le (by positivity)]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun θ hθ => ?_)
    show ‖areaDensity γ θ‖ ≤ R * K
    rw [Real.norm_eq_abs]
    exact abs_areaDensity_le hK hR ⟨hθ.1.le, hθ.2⟩
  have h1 : (fun θ => signedAreaDensity γ θ) =
      fun θ => areaDensity γ θ + Complex.imCLM (conj (γ 0) * deriv γ θ) := by
    funext θ; simp only [areaDensity, signedAreaDensity, map_sub, sub_mul, Complex.sub_im,
      Complex.imCLM_apply]; ring
  have h0 : ∫ θ in (0 : ℝ)..(2 * π), Complex.imCLM (conj (γ 0) * deriv γ θ) = 0 := by
    rw [Complex.imCLM.intervalIntegral_comp_comm hint1, intervalIntegral.integral_const_mul,
      integral_deriv_of_lipschitz hK, hclosed, sub_self, mul_zero, map_zero]
  rw [h1, intervalIntegral.integral_add hA hint2, h0, add_zero]

/-- The real form of the left-hand side of the counting inequality. -/
lemma count_lhs_eq_ofReal {Ω : Set ℂ} (hvol : volume Ω ≠ ⊤) {E : ℝ} (hE : 0 ≤ E)
    (U : Ell2 →L[ℂ] Ell2) :
    volume Ω * ENNReal.ofReal E / ENNReal.ofReal (4 * π) +
        ENNReal.ofReal (‖U - 1‖ / (2 * π)) =
      ENNReal.ofReal ((volume Ω).toReal * E / (4 * π) + ‖U - 1‖ / (2 * π)) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 4 * π),
    ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < 2 * π),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hvol]

/-- Lemma 9.3, analytic core (trace of the cut logarithm): for a closed Lipschitz curve, let
`0 < ε < 2π` and let `[E₁, E₂] ⊂ (0, ∞)` be an interval on which `e^{iε}` avoids the spectrum of
`U_E`. Then `tr(-i log_ε U_E) = ∑_{z ≠ 1} mult(z) argCut ε z` increases on `[E₁, E₂]` at the
constant rate `tr L_E = (1/4) ∫₀^{2π} b` of Lemma 4.7, i.e.
`tr(-i log_ε U_{E₂}) - tr(-i log_ε U_{E₁}) = (E₂ - E₁) · (1/4) ∫ b`.
(Proved in `CutTrace.lean` (`cutPhaseSum_monodromyAt_sub'`) without the determinant identities of
External theorem E9: an absolutely convergent Fourier series `argCut ε z = ∑ₙ 2 Re(cₙ (zⁿ - 1))`
valid away from the cut reduces the claim to the traces `tr(U_E^n - I)`, which are differentiated
in `E` through the curvature formula `∂_E U_E = i Q_E U_E`.) -/
theorem cutPhaseSum_monodromyAt_sub {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    (hclosed : γ (2 * π) = γ 0) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 2 * π) (E₁ E₂ : ℝ)
    (h1 : 0 < E₁) (h12 : E₁ ≤ E₂)
    (hcut : ∀ E ∈ Set.Icc E₁ E₂,
      Complex.exp (ε * Complex.I) ∉ spectrum ℂ (monodromyAt γ E)) :
    cutPhaseSum ε (monodromyAt γ E₂) - cutPhaseSum ε (monodromyAt γ E₁) =
      (E₂ - E₁) * ((1 / 4) * ∫ θ in (0 : ℝ)..(2 * π), areaDensity γ θ) :=
  cutPhaseSum_monodromyAt_sub' hK hclosed hε0 hε E₁ E₂ h1 h12 hcut

/-- Lemma 9.3 (continuity of a cut logarithm), for the monodromy of a bounded smooth Jordan
domain: let `0 < ε < 2π` and let `[E₁, E₂] ⊂ (0, ∞)` be an interval on which `e^{iε}` (hence the
whole radial cut through it) avoids the spectrum of `U_E`. Then the cut phase count
`J_ε(E) = (E|Ω|/2 - tr(-i log_ε U_E)) / (2π)` takes the same value at `E₁` and `E₂`. Here the
trace is written as the multiplicity-weighted eigenvalue sum `∑_{z ≠ 1} mult(z) argCut ε z`.
Proved from `cutPhaseSum_monodromyAt_sub` and Green's formula `∫ b = 2|Ω|` (part of the
boundary parametrization). -/
theorem cutPhaseCount_const {Ω : Set ℂ} {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < 2 * π) (E₁ E₂ : ℝ) (h1 : 0 < E₁) (h12 : E₁ ≤ E₂)
    (hcut : ∀ E ∈ Set.Icc E₁ E₂,
      Complex.exp (ε * Complex.I) ∉ spectrum ℂ (monodromyAt γ E)) :
    cutPhaseCount Ω γ ε E₂ = cutPhaseCount Ω γ ε E₁ := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
  have h := cutPhaseSum_monodromyAt_sub hK hclosed hε0 hε E₁ E₂ h1 h12 hcut
  have harea : ∫ θ in (0 : ℝ)..(2 * π), areaDensity γ θ = 2 * (volume Ω).toReal := by
    rw [integral_areaDensity_eq hK hclosed]; exact hγ.area
  rw [harea] at h
  unfold cutPhaseCount
  rw [div_left_inj' (by positivity)]
  linarith

/-- Proposition 7.10 and the Cayley correspondence (Cayley bound at a nonresonant energy, on
eigenvectors): for a bounded smooth Jordan domain and a nonresonant energy `E > 0`, the Cayley
transform `K_E` is bounded above, `K_E ≤ A`. Through the Cayley correspondence (an eigenvalue
`e^{it}` of `U_E`, `0 < t < 2π`, is the eigenvalue `cot(t/2)` of `K_E`), this is stated on
eigenvectors: `U_E v = e^{it} v` with `v ≠ 0` and `0 < t < 2π` implies `cot(t/2) ≤ A`.
Proved from `uniform_cayley_rank_bound` with `m = 0`. -/
theorem cayley_eigenvalue_bound {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) (E : ℝ)
    (hE : 0 < E) (hnr : ∀ j, neumannEigenvalue Ω j ≠ ENNReal.ofReal E) :
    ∃ A : ℝ, ∀ t : ℝ, 0 < t → t < 2 * π → ∀ v : Ell2, v ≠ 0 →
      monodromyAt γ E v = Complex.exp (t * Complex.I) • v → Real.cot (t / 2) ≤ A := by
  have hm : {i | neumannEigenvalue Ω i = ENNReal.ofReal E}.encard = ((0 : ℕ) : ℕ∞) := by
    rw [Nat.cast_zero, Set.encard_eq_zero]
    exact Set.eq_empty_of_forall_notMem fun i hi => hnr i hi
  obtain ⟨A, a, ha, hA⟩ := uniform_cayley_rank_bound hb hL hγ hE hm
  exact ⟨A, fun t ht0 ht v hv hUv =>
    (hA E hE (by rw [sub_self, abs_zero]; exact ha)).cot_le ht0 ht hv hUv⟩

/-- Lemma 9.1 (finitely many upper-semicircle eigenphases): for a bounded smooth Jordan domain
and a nonresonant energy `E > 0`, only finitely many eigenvalues of the monodromy `U_E` lie in
the open upper half-plane. Proved, as in the paper, from the Cayley bound `K_E ≤ A`
(`cayley_eigenvalue_bound`), which keeps these eigenvalues at distance at least
`1/(|A| + 1)` from `1`, and the convergence of `∑ mult(z) |z - 1|` (Lemma 4.7), which allows
only finitely many eigenvalues at a fixed positive distance from `1`. -/
theorem upper_eigenvalues_finite {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) (E : ℝ)
    (hE : 0 < E) (hnr : ∀ j, neumannEigenvalue Ω j ≠ ENNReal.ofReal E) :
    {z : ℂ | 0 < z.im ∧ ∃ v : Ell2, v ≠ 0 ∧ monodromyAt γ E v = z • v}.Finite := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
  obtain ⟨W, hW⟩ := transport_exists_of_lipschitz γ hK E
  obtain ⟨A, hA⟩ := cayley_eigenvalue_bound hb hL hγ E hE hnr
  rw [monodromyAt_eq hK hW] at hA ⊢
  have hUunit : monodromy W ∈ unitary (Ell2 →L[ℂ] Ell2) := by
    rw [monodromy, ← ContinuousLinearMap.star_eq_adjoint]
    exact Unitary.star_mem (transport_mem_unitary hK hW ⟨by positivity, le_rfl⟩)
  exact upper_eigen_finite_of_cot_bound hUunit
    (isCompactOperator_monodromy_sub_one hK hclosed hE.le hW)
    (summable_eigenMult_monodromy hK hclosed hE.le hW) A hA

/-- Lemma 9.1 (absolute summability): for a bounded smooth Jordan domain and a nonresonant
energy `E > 0`, the multiplicity-weighted negative-branch phase sum
`∑_{z ∈ σ_p(U_E) \ {1}} Arg₋ z` is absolutely convergent. (The paper also shows that `M(E)` is an
integer; that part is not needed here.) Proved, as in the paper, from the finiteness of the
upper-semicircle eigenvalues (`upper_eigenvalues_finite`), the bound
`|Arg₋ z| ≤ (π/2)|z - 1|` on the lower semicircle and the trace-class property of `U_E - I`
(Lemma 4.7, `summable_eigenMult_monodromy`), which makes `∑ mult(z) |z - 1|` finite. -/
theorem phase_summable {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) (E : ℝ)
    (hE : 0 < E) (hnr : ∀ j, neumannEigenvalue Ω j ≠ ENNReal.ofReal E) :
    Summable (phaseTerm (monodromyAt γ E)) := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
  obtain ⟨W, hW⟩ := transport_exists_of_lipschitz γ hK E
  have hfin := upper_eigenvalues_finite hb hL hγ E hE hnr
  rw [monodromyAt_eq hK hW] at hfin ⊢
  have hUunit : monodromy W ∈ unitary (Ell2 →L[ℂ] Ell2) := by
    rw [monodromy, ← ContinuousLinearMap.star_eq_adjoint]
    exact Unitary.star_mem (transport_mem_unitary hK hW ⟨by positivity, le_rfl⟩)
  exact summable_phaseTerm_of_upper_finite hUunit hfin
    (summable_eigenMult_monodromy hK hclosed hE.le hW)

/-- Lemma 8.8 (initial value of the phase count): for a bounded smooth Jordan domain,
`M(E) = 1` for all sufficiently small `E > 0`. Proved, as in the paper (Lemmas 8.7–8.8): the
trace-norm bound `‖U_E - I‖_{𝒮₁} ≤ C E` keeps `-1` out of the spectrum and makes the principal
phase sum `O(E)`; the principal cut phase count `J_π` is constant (`cutPhaseCount_const`) and
tends to `0`, so `∑ θ_j = E|Ω|/2`; exactly one principal phase is positive
(`small_energy_cayley_rank_bound`, and the sum is positive), and `M = J_π + 1 = 1`. -/
theorem phaseCount_initial {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) :
    ∃ δ > 0, ∀ E, 0 < E → E < δ → phaseCount Ω γ E = 1 := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
  obtain ⟨Cq, hCq0, hT⟩ := exists_linear_traceBound_monodromyAt hK hclosed
  obtain ⟨δr, hδr, hrank⟩ := small_energy_cayley_rank_bound hb hL hγ
  set v := (volume Ω).toReal with hv
  have hvpos : 0 < v := ENNReal.toReal_pos
    (hL.1.1.measure_pos volume hL.1.2.nonempty).ne' hb.measure_lt_top.ne
  have hpi := Real.pi_pos
  set δ := min δr (1 / (Cq + 1)) with hδ
  have hδpos : 0 < δ := lt_min hδr (by positivity)
  have hsmall : ∀ E, 0 < E → E < δ → Cq * E < 2 := by
    intro E hE hEδ
    have h1 : E < 1 / (Cq + 1) := hEδ.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith
  -- `-1` avoids the spectrum
  have hcut : ∀ E, 0 < E → E < δ →
      Complex.exp (π * Complex.I) ∉ spectrum ℂ (monodromyAt γ E) := by
    intro E hE hEδ hmem
    rw [Complex.exp_pi_mul_I] at hmem
    obtain ⟨w, hw0, hw⟩ := exists_eigen_of_mem_spectrum
      (isCompactOperator_monodromyAt_sub_one hK hclosed hE.le) hmem (by norm_num)
    exact not_eigen_neg_one_of_traceBound (monodromyAt_mem_unitary hK E)
      (isCompactOperator_monodromyAt_sub_one hK hclosed hE.le) (hT E hE.le)
      (hsmall E hE hEδ) hw0 hw
  -- `J_π(E) = O(E)`
  set c := (v / 2 + π / 2 * Cq) / (2 * π) with hc
  have hJb : ∀ E, 0 < E → E < δ → |cutPhaseCount Ω γ π E| ≤ c * E := by
    intro E hE hEδ
    obtain ⟨-, hP⟩ := cutPhaseSum_pi_bound (monodromyAt_mem_unitary hK E)
      (isCompactOperator_monodromyAt_sub_one hK hclosed hE.le) (hT E hE.le)
    rw [cutPhaseCount, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      div_le_iff₀ (by positivity)]
    have h1 : |v * E / 2 - cutPhaseSum π (monodromyAt γ E)| ≤
        v * E / 2 + π / 2 * (Cq * E) := by
      have := abs_sub (v * E / 2) (cutPhaseSum π (monodromyAt γ E))
      rw [abs_of_pos (by positivity : (0 : ℝ) < v * E / 2)] at this
      linarith
    calc |v * E / 2 - cutPhaseSum π (monodromyAt γ E)| ≤ v * E / 2 + π / 2 * (Cq * E) := h1
      _ = c * E * (2 * π) := by rw [hc]; field_simp
  -- `J_π = 0`
  have hJ0 : ∀ E, 0 < E → E < δ → cutPhaseCount Ω γ π E = 0 := by
    intro E hE hEδ
    have hev : ∀ᶠ F in 𝓝[>] (0 : ℝ), |cutPhaseCount Ω γ π E| ≤ c * F := by
      filter_upwards [Ioo_mem_nhdsGT hE] with F hF
      rw [cutPhaseCount_const hγ hpi (by linarith) F E hF.1 hF.2.le
        (fun G hG => hcut G (hF.1.trans_le hG.1) (hG.2.trans_lt hEδ))]
      exact hJb F hF.1 (hF.2.trans hEδ)
    have hlim : Tendsto (fun F => c * F) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Tendsto (fun F : ℝ => c * F) (𝓝 (0 : ℝ)) (𝓝 (c * 0)) :=
        tendsto_id.const_mul c
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact abs_nonpos_iff.mp (ge_of_tendsto hlim hev)
  refine ⟨δ, hδpos, fun E hE hEδ => ?_⟩
  set U := monodromyAt γ E with hUdef
  have hUu : U ∈ unitary (Ell2 →L[ℂ] Ell2) := monodromyAt_mem_unitary hK E
  have hUc : IsCompactOperator ⇑(U - 1) := isCompactOperator_monodromyAt_sub_one hK hclosed hE.le
  obtain ⟨hsa, hle⟩ := arcCount_le (ε := π) (A := 0) hUu hUc (by linarith)
    (fun t ht0 htπ => by
      rw [Real.cot_eq_cos_div_sin]
      exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
    (hrank E hE (hEδ.trans_le (min_le_left _ _)))
  obtain ⟨hcs, -⟩ := cutPhaseSum_pi_bound hUu hUc (hT E hE.le)
  have hps : Summable (phaseTerm U) := by
    have : phaseTerm U = fun z => cutPhaseTerm π U z - 2 * π * arcTerm π U z := by
      funext z; rw [cutPhaseTerm_eq]; ring
    rw [this]; exact hcs.sub (hsa.mul_left _)
  have hdec := cutPhaseSum_eq_add hps hsa
  have hJ := hJ0 E hE hEδ
  have hM : phaseCount Ω γ E = cutPhaseCount Ω γ π E + arcCount π U := by
    rw [phaseCount, cutPhaseCount, ← hUdef, hdec]; field_simp; ring
  -- the principal phase sum is `E|Ω|/2 > 0`
  have hP : cutPhaseSum π U = v * E / 2 := by
    rw [cutPhaseCount, div_eq_zero_iff] at hJ
    rcases hJ with h | h
    · linarith
    · linarith
  have hge : 1 ≤ arcCount π U := by
    by_contra hlt
    push_neg at hlt
    have hall : ∀ z, arcTerm π U z = 0 := by
      intro z
      by_contra hz
      have h1 : 1 ≤ arcTerm π U z := by
        unfold arcTerm at hz ⊢
        split_ifs at hz ⊢ with h
        · have : eigenMult U z ≠ 0 := by exact_mod_cast hz
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
        · exact absurd rfl hz
      have h2 : arcTerm π U z ≤ arcCount π U :=
        hsa.le_tsum z (fun j _ => arcTerm_nonneg π U j)
      linarith
    have hnp : cutPhaseSum π U ≤ 0 := by
      refine tsum_nonpos fun z => ?_
      rw [cutPhaseTerm_eq, hall z, mul_zero, add_zero, phaseTerm]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (argNeg_nonpos _)
    have : 0 < v * E / 2 := by positivity
    linarith
  rw [hM, hJ0 E hE hEδ, zero_add]
  exact le_antisymm (by exact_mod_cast hle) hge

/-- Lemma 9.4 (constancy away from the Neumann spectrum): `M` is constant on every interval
`[E₁, E₂] ⊆ (0, ∞)` containing no Neumann eigenvalue. Proved, as in the paper: locally the
uniform Cayley bound `K_E ≤ A` (`uniform_cayley_rank_bound`) excludes an arc
`{e^{it} : 0 < t ≤ ε}` from the spectrum of `U_E`, so `M = J_ε` there, and `J_ε` is locally
constant (`cutPhaseCount_const`); local constancy on an interval gives constancy. -/
theorem phaseCount_const {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) (E₁ E₂ : ℝ)
    (h1 : 0 < E₁) (h12 : E₁ ≤ E₂)
    (hno : ∀ j, ∀ E ∈ Set.Icc E₁ E₂, neumannEigenvalue Ω j ≠ ENNReal.ofReal E) :
    phaseCount Ω γ E₂ = phaseCount Ω γ E₁ := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
  -- local constancy
  have hloc : ∀ E₀ ∈ Set.Icc E₁ E₂, ∃ a > 0, ∀ E ∈ Set.Icc E₁ E₂, ∀ E' ∈ Set.Icc E₁ E₂,
      |E - E₀| < a → |E' - E₀| < a → E ≤ E' → phaseCount Ω γ E' = phaseCount Ω γ E := by
    intro E₀ hE₀
    have hpos₀ : 0 < E₀ := h1.trans_le hE₀.1
    have hm : {i | neumannEigenvalue Ω i = ENNReal.ofReal E₀}.encard = ((0 : ℕ) : ℕ∞) := by
      rw [Nat.cast_zero, Set.encard_eq_zero]
      exact Set.eq_empty_of_forall_notMem fun i hi => hno i E₀ hE₀ hi
    obtain ⟨A, a, ha, hA⟩ := uniform_cayley_rank_bound hb hL hγ hpos₀ hm
    obtain ⟨ε, hε0, hεπ, hεA⟩ := exists_cot_half_gt A
    have hnoarc : ∀ E ∈ Set.Icc E₁ E₂, |E - E₀| < a → ∀ t, 0 < t → t ≤ ε → ∀ v : Ell2,
        v ≠ 0 → monodromyAt γ E v ≠ Complex.exp (t * Complex.I) • v := fun E hE hEa =>
      (hA E (h1.trans_le hE.1) hEa).no_arc_eigen hεπ hεA
    have hJ : ∀ E ∈ Set.Icc E₁ E₂, |E - E₀| < a →
        phaseCount Ω γ E = cutPhaseCount Ω γ ε E := by
      intro E hE hEa
      rw [phaseCount, cutPhaseCount, cutPhaseSum_eq_phaseSum (monodromyAt_mem_unitary hK E)
        (isCompactOperator_monodromyAt_sub_one hK hclosed (h1.trans_le hE.1).le)
        (fun t ht0 htε => hnoarc E hE hEa t ht0 htε.le)]
    refine ⟨a, ha, fun E hE E' hE' hEa hE'a hEE' => ?_⟩
    rw [hJ E hE hEa, hJ E' hE' hE'a]
    refine cutPhaseCount_const hγ hε0 (by linarith [Real.pi_pos]) E E'
      (h1.trans_le hE.1) hEE' (fun F hF => ?_)
    have hFI : F ∈ Set.Icc E₁ E₂ := ⟨hE.1.trans hF.1, hF.2.trans hE'.2⟩
    have hFa : |F - E₀| < a := by
      rw [abs_lt] at hEa hE'a ⊢; constructor <;> linarith [hF.1, hF.2]
    exact exp_mul_I_notMem_spectrum (isCompactOperator_monodromyAt_sub_one hK hclosed
      (h1.trans_le hFI.1).le) hε0 hεπ (fun v hv => hnoarc F hFI hFa ε hε0 le_rfl v hv)
  -- constancy on the interval
  let f : Set.Icc E₁ E₂ → ℝ := fun E => phaseCount Ω γ E
  have hf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨a, ha, hx⟩ := hloc x x.2
    filter_upwards [Metric.ball_mem_nhds x ha] with y hy
    have hy' : |(y : ℝ) - x| < a := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hy; exact hy
    have hx0 : |(x : ℝ) - x| < a := by rw [sub_self, abs_zero]; exact ha
    rcases le_total (y : ℝ) x with h | h
    · exact (hx y y.2 x x.2 hy' hx0 h).symm
    · exact hx x x.2 y y.2 hx0 hy' h
  haveI : PreconnectedSpace (Set.Icc E₁ E₂) := Subtype.preconnectedSpace isPreconnected_Icc
  exact hf.apply_eq_of_preconnectedSpace ⟨E₂, h12, le_rfl⟩ ⟨E₁, le_rfl, h12⟩

/-- Lemma 9.5 (bound on a jump): let `μ = μ_j > 0` be a Neumann eigenvalue of multiplicity
`m`, here the number of indices `i` with `μ_i = μ`. Then, for nonresonant energies
`0 < E₁ < μ < E₂` close enough to `μ`, `M(E₂) ≤ M(E₁) + m`. Proved, as in the paper: take `A` from
the resonance rank bound (`uniform_cayley_rank_bound`) and a cut `e^{iε}` with `cot(ε/2) > A`
outside the (countable) set of eigenvalues of `U_μ`; it stays outside the spectrum of `U_E` for
`E` near `μ`, so `J_ε` is constant there (`cutPhaseCount_const`), and
`M(E) = J_ε(E) + n_{(0,ε)}(U_E)` with `0 ≤ n_{(0,ε)}(U_E) ≤ m`. -/
theorem phaseCount_jump {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) (j : ℕ)
    (hj : 0 < neumannEigenvalue Ω j) (m : ℕ)
    (hm : {i | neumannEigenvalue Ω i = neumannEigenvalue Ω j}.encard = m) :
    ∃ δ > 0, ∀ E₁ E₂, 0 < E₁ → (neumannEigenvalue Ω j).toReal - δ < E₁ →
      E₁ < (neumannEigenvalue Ω j).toReal → (neumannEigenvalue Ω j).toReal < E₂ →
      E₂ < (neumannEigenvalue Ω j).toReal + δ →
      (∀ i, neumannEigenvalue Ω i ≠ ENNReal.ofReal E₁) →
      (∀ i, neumannEigenvalue Ω i ≠ ENNReal.ofReal E₂) →
      phaseCount Ω γ E₂ ≤ phaseCount Ω γ E₁ + m := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
  have hfin := (neumannEigenvalue_lt_top hL j).ne
  set μ := (neumannEigenvalue Ω j).toReal with hμdef
  have hμ0 : 0 < μ := ENNReal.toReal_pos hj.ne' hfin
  have hm' : {i | neumannEigenvalue Ω i = ENNReal.ofReal μ}.encard = m := by
    rw [hμdef, ENNReal.ofReal_toReal hfin]; exact hm
  obtain ⟨A, a, ha, hA⟩ := uniform_cayley_rank_bound hb hL hγ hμ0 hm'
  obtain ⟨ε₀, hε₀, hε₀π, hε₀A⟩ := exists_cot_half_gt A
  -- the cut directions in `(0, ε₀)` that are eigenvalues of `U_μ` form a countable set
  set S : Set ℝ := {t | t ∈ Set.Ioo 0 ε₀ ∧ ∃ v : Ell2, v ≠ 0 ∧
    monodromyAt γ μ v = Complex.exp (t * Complex.I) • v} with hSdef
  have hS_count : S.Countable := by
    obtain ⟨W, hW⟩ := transport_exists_of_lipschitz γ hK μ
    have hsum := summable_eigenMult_monodromy hK hclosed hμ0.le hW
    rw [← monodromyAt_eq hK hW] at hsum
    refine Set.MapsTo.countable_of_injOn (f := fun t : ℝ => Complex.exp (t * Complex.I))
      (t := Subtype.val '' Function.support
        (fun z : {z : ℂ // z ≠ 1} => (eigenMult (monodromyAt γ μ) z : ℝ) * ‖(z : ℂ) - 1‖))
      ?_ ?_ (hsum.countable_support.image _)
    · rintro t ⟨⟨ht0, htε⟩, v, hv0, hv⟩
      have hne : Complex.exp (t * Complex.I) ≠ 1 := by
        intro h1
        have := congrArg Complex.im h1
        rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at this
        linarith [Real.sin_pos_of_pos_of_lt_pi ht0 (htε.trans hε₀π)]
      refine ⟨⟨_, hne⟩, ?_, rfl⟩
      haveI := finiteDimensional_eigenspace
        (isCompactOperator_monodromyAt_sub_one hK hclosed hμ0.le) hne
      have hpos : 0 < eigenMult (monodromyAt γ μ) (Complex.exp (t * Complex.I)) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨v, Module.End.mem_eigenspace_iff.mpr hv⟩, fun h => hv0 (by simpa using h)⟩
      have hn : 0 < ‖Complex.exp (t * Complex.I) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      exact (mul_pos (by exact_mod_cast hpos) hn).ne'
    · intro s hs t ht hst
      have := congrArg Complex.arg hst
      simp only at this
      rwa [Complex.arg_exp_mul_I, Complex.arg_exp_mul_I, (toIocMod_eq_self _).mpr,
        (toIocMod_eq_self _).mpr] at this
      all_goals constructor <;> linarith [hs.1.1, hs.1.2, ht.1.1, ht.1.2]
  -- choose the cut
  obtain ⟨ε, ⟨hε0, hεε₀⟩, hεS⟩ : (Set.Ioo 0 ε₀ \ S).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hne
    have h0 := measure_mono_null hne (hS_count.measure_zero MeasureTheory.volume)
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h0
    linarith
  have hεπ : ε < π := hεε₀.trans hε₀π
  have hεA : A < Real.cot (ε / 2) :=
    lt_of_lt_of_le hε₀A (cot_half_le_cot_half hε0 hεε₀.le hε₀π)
  have hspecμ : Complex.exp (ε * Complex.I) ∉ spectrum ℂ (monodromyAt γ μ) :=
    exp_mul_I_notMem_spectrum (isCompactOperator_monodromyAt_sub_one hK hclosed hμ0.le) hε0 hεπ
      (fun v hv h => hεS ⟨⟨hε0, hεε₀⟩, v, hv, h⟩)
  -- the cut stays outside the spectrum near `μ`
  have hnhds : {E : ℝ | IsUnit (algebraMap ℂ (Ell2 →L[ℂ] Ell2) (Complex.exp (ε * Complex.I)) -
      monodromyAt γ E)} ∈ 𝓝 μ := by
    rw [spectrum.mem_iff, not_not] at hspecμ
    exact (continuousAt_const.sub (continuousAt_monodromyAt hK hclosed hμ0)).preimage_mem_nhds
      (Units.isOpen.mem_nhds hspecμ)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨min a δ₁, lt_min ha hδ₁, ?_⟩
  intro E₁ E₂ hE₁0 hE₁lo hE₁hi hE₂lo hE₂hi hnr₁ hnr₂
  have hcut : ∀ E ∈ Set.Icc E₁ E₂,
      Complex.exp (ε * Complex.I) ∉ spectrum ℂ (monodromyAt γ E) := by
    intro E hE
    have hEb : E ∈ Metric.ball μ δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_right a δ₁, hE.1, hE.2]
    have := hball hEb
    rw [spectrum.mem_iff, not_not]
    exact this
  have hJ := cutPhaseCount_const hγ hε0 (by linarith [Real.pi_pos]) E₁ E₂ hE₁0
    (by linarith) hcut
  -- `M = J_ε + n_{(0,ε)}` with `0 ≤ n_{(0,ε)} ≤ m`
  have hdec : ∀ E, 0 < E → |E - μ| < a → (∀ i, neumannEigenvalue Ω i ≠ ENNReal.ofReal E) →
      phaseCount Ω γ E = cutPhaseCount Ω γ ε E + arcCount ε (monodromyAt γ E) ∧
        arcCount ε (monodromyAt γ E) ≤ m := by
    intro E hE hEa hnr
    obtain ⟨hsa, hle⟩ := arcCount_le (monodromyAt_mem_unitary hK E)
      (isCompactOperator_monodromyAt_sub_one hK hclosed hE.le) (by linarith [Real.pi_pos])
      (fun t ht0 htε => lt_of_lt_of_le hεA (cot_half_le_cot_half ht0 htε.le hεπ))
      (hA E hE hEa)
    refine ⟨?_, hle⟩
    rw [phaseCount, cutPhaseCount, cutPhaseSum_eq_add (phase_summable hb hL hγ E hE hnr) hsa]
    have := Real.pi_pos
    field_simp
    ring
  have hE₁a : |E₁ - μ| < a := by
    rw [abs_lt]; constructor <;> linarith [min_le_left a δ₁]
  have hE₂a : |E₂ - μ| < a := by
    rw [abs_lt]; constructor <;> linarith [min_le_left a δ₁]
  obtain ⟨h1eq, -⟩ := hdec E₁ hE₁0 hE₁a hnr₁
  obtain ⟨h2eq, h2le⟩ := hdec E₂ (by linarith) hE₂a hnr₂
  rw [h1eq, h2eq, hJ]
  linarith [arcCount_nonneg ε (monodromyAt γ E₁)]

/-- Lemma 9.6 (comparison with the strict count): for a bounded smooth Jordan domain and every
nonresonant `E > 0`, `M(E) ≤ N_N(E)`. Proved, as in the paper, by induction across the
finitely many eigenvalues below `E`, from the initial value (Lemma 8.8), the constancy away
from the spectrum (Lemma 9.4) and the jump bound (Lemma 9.5). -/
theorem phaseCount_le_count {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) (E : ℝ)
    (hE : 0 < E) (hnr : ∀ j, neumannEigenvalue Ω j ≠ ENNReal.ofReal E) :
    ENNReal.ofReal (phaseCount Ω γ E) ≤ (neumannCount Ω (ENNReal.ofReal E) : ENNReal) := by
  have hfin : ∀ j, neumannEigenvalue Ω j ≠ ⊤ := fun j => (neumannEigenvalue_lt_top hL j).ne
  set lam : ℕ → ℝ := fun j => (neumannEigenvalue Ω j).toReal with hlam
  have hμ : ∀ j, neumannEigenvalue Ω j = ENNReal.ofReal (lam j) := fun j =>
    (ENNReal.ofReal_toReal (hfin j)).symm
  have hlam0 : ∀ j, 0 ≤ lam j := fun j => ENNReal.toReal_nonneg
  -- conversions between the two descriptions of the spectrum
  have hne : ∀ j (t : ℝ), 0 ≤ t → (neumannEigenvalue Ω j ≠ ENNReal.ofReal t ↔ lam j ≠ t) := by
    intro j t ht
    rw [hμ j, ne_eq, ne_eq, ENNReal.ofReal_eq_ofReal_iff (hlam0 j) ht]
  have hlt : ∀ (t : ℝ), 0 < t → {j | neumannEigenvalue Ω j < ENNReal.ofReal t} =
      {j | lam j < t} := by
    intro t ht
    ext j
    simp only [Set.mem_setOf_eq]
    rw [hμ j, ENNReal.ofReal_lt_ofReal_iff ht]
  have hcount : neumannCount Ω (ENNReal.ofReal E) = {j | lam j < E}.encard := by
    rw [neumannCount, hlt E hE]
  by_cases hinf : {j | lam j < E}.Finite
  swap
  · rw [hcount, Set.encard_eq_top_iff.mpr hinf, ENat.toENNReal_top]; exact le_top
  have h0 : lam 0 = 0 := by
    simp [hlam, neumannEigenvalue_zero Ω hL.1.1 hL.1.2.nonempty hb]
  have key := phase_le_count_of_jumps lam h0 (phaseCount Ω γ)
    (by
      obtain ⟨δ, hδ, h⟩ := phaseCount_initial hb hL hγ
      exact ⟨δ, hδ, fun E hE hEδ _ => (h E hE hEδ).le⟩)
    (by
      intro E₁ E₂ h1 h12 hno
      refine (phaseCount_const hb hL hγ E₁ E₂ h1 h12 fun j t ht => ?_).le
      rw [hne j t (h1.le.trans ht.1)]
      rintro rfl
      exact hno j ht)
    (by
      intro j hj m hm
      have hj' : 0 < neumannEigenvalue Ω j := by
        rw [hμ j]; exact ENNReal.ofReal_pos.mpr hj
      have hset : {i | neumannEigenvalue Ω i = neumannEigenvalue Ω j} = {i | lam i = lam j} := by
        ext i
        simp only [Set.mem_setOf_eq]
        exact ENNReal.toReal_eq_toReal_iff' (hfin i) (hfin j) |>.symm
      obtain ⟨δ, hδ, h⟩ := phaseCount_jump hb hL hγ j hj' m (hset ▸ hm)
      refine ⟨δ, hδ, fun E₁ E₂ h1 h2 h3 h4 h5 h6 h7 => h E₁ E₂ h1 h2 h3 h4 h5 ?_ ?_⟩
      · intro i; rw [hne i E₁ h1.le]; exact h6 i
      · intro i; rw [hne i E₂ (h1.trans (h3.trans h4)).le]; exact h7 i)
    E hE (fun j => (hne j E hE.le).mp (hnr j)) hinf
  rw [hcount, ← hinf.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal key

/-- Lemmas 9.1 and 9.6 (the phase count at a nonresonant energy): for a bounded smooth Jordan
domain and a nonresonant energy `E > 0` (no Neumann eigenvalue equals `E`), the nonunit
eigenvalues of `U_E` can be listed, with multiplicity, as a family `z_i` of unimodular numbers
`≠ 1` whose negative arguments `Arg₋ z_i` are summable, and the phase integer
`M(E) = (E|Ω|/2 - ∑ Arg₋ z_i)/(2π)` is at most `N_N(E)`. Proved from Lemma 9.1
(`phase_summable`), Lemma 9.6 (`phaseCount_le_count`) and the compactness of `U_E - I`
(Lemma 4.7), which makes every eigenspace at `z ≠ 1` finite-dimensional. -/
theorem smooth_phase_count {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) (E : ℝ)
    (hE : 0 < E) (hnr : ∀ j, neumannEigenvalue Ω j ≠ ENNReal.ofReal E)
    (W : ℝ → Ell2 →L[ℂ] Ell2) (hW : IsTransport γ E W) :
    ∃ (ι : Type) (z : ι → ℂ), (∀ i, ‖z i‖ = 1) ∧ (∀ i, z i ≠ 1) ∧
      (∀ (c : ℂ) (v : Ell2), v ≠ 0 → monodromy W v = c • v → c ≠ 1 → ∃ i, z i = c) ∧
      Summable (fun i => argNeg (z i)) ∧
      ENNReal.ofReal (((volume Ω).toReal * E / 2 - ∑' i, argNeg (z i)) / (2 * π)) ≤
        (neumannCount Ω (ENNReal.ofReal E) : ENNReal) := by
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
  have hUunit : monodromy W ∈ unitary (Ell2 →L[ℂ] Ell2) := by
    rw [monodromy, ← ContinuousLinearMap.star_eq_adjoint]
    exact Unitary.star_mem (transport_mem_unitary hK hW ⟨by positivity, le_rfl⟩)
  have hs := phase_summable hb hL hγ E hE hnr
  rw [monodromyAt_eq hK hW] at hs
  obtain ⟨ι, z, hz, h1, hall, hsum, htsum⟩ := exists_eigen_family hUunit
    (isCompactOperator_monodromy_sub_one hK hclosed hE.le hW) hs
  refine ⟨ι, z, hz, h1, hall, hsum, ?_⟩
  have h := phaseCount_le_count hb hL hγ E hE hnr
  rwa [phaseCount, monodromyAt_eq hK hW, ← htsum] at h

/-- Theorem 9.7 at nonresonant energies (Lemma 9.2 combined with the phase count): for a
bounded smooth Jordan domain and a nonresonant `E > 0`,
`N_N(E) ≥ E |Ω| / (4π) + ‖U_E - I‖ / (2π)`. `U_E - I` is compact (Lemma 4.7), so if
`U_E ≠ I` its norm is `|z - 1|` for an eigenvalue `z ≠ 1` of `U_E` (Lemma 9.2). -/
theorem smooth_count_nonresonant {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) {γ : ℝ → ℂ}
    (hγ : IsBoundaryParam Ω γ) (E : ℝ) (hE : 0 < E)
    (hnr : ∀ j, neumannEigenvalue Ω j ≠ ENNReal.ofReal E) (W : ℝ → Ell2 →L[ℂ] Ell2)
    (hW : IsTransport γ E W) :
    volume Ω * ENNReal.ofReal E / ENNReal.ofReal (4 * π) +
        ENNReal.ofReal (‖monodromy W - 1‖ / (2 * π)) ≤
      (neumannCount Ω (ENNReal.ofReal E) : ENNReal) := by
  obtain ⟨ι, z, hz, h1, hall, hs, hM⟩ := smooth_phase_count hb hL hγ E hE hnr W hW
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
  have hUunit : monodromy W ∈ unitary (Ell2 →L[ℂ] Ell2) := by
    rw [monodromy, ← ContinuousLinearMap.star_eq_adjoint]
    exact Unitary.star_mem (transport_mem_unitary hK hW ⟨by positivity, le_rfl⟩)
  have hr : ‖monodromy W - 1‖ = 0 ∨ ∃ j, ‖z j - 1‖ = ‖monodromy W - 1‖ := by
    by_cases hU1 : monodromy W = 1
    · left; rw [hU1, sub_self, norm_zero]
    · right
      obtain ⟨c, v, hv0, hv, hc1, hcn⟩ := exists_eigenvalue_norm_sub_one hUunit
        (isCompactOperator_monodromy_sub_one hK hclosed hE.le hW) hU1
      obtain ⟨i, rfl⟩ := hall c v hv0 hv hc1
      exact ⟨i, hcn⟩
  have key := phase_integer_ge hz h1 hs E (volume Ω).toReal _ hr
  rw [count_lhs_eq_ofReal hb.measure_lt_top.ne hE.le]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hM
  rw [mul_comm ((volume Ω).toReal) E]
  exact key

/-- Theorem 9.7 (quantitative smooth counting inequality): for a bounded smooth Jordan
domain and every `E > 0`, `N_N(E) ≥ E |Ω| / (4π) + ‖U_E - I‖ / (2π)`. Proved, as in the paper,
from the nonresonant case by approaching `E` from below through nonresonant energies, using
the continuity of `E ↦ U_E` (Lemma 4.7). -/
theorem smooth_count {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    {γ : ℝ → ℂ} (hγ : IsBoundaryParam Ω γ) (E : ℝ)
    (hE : 0 < E) (W : ℝ → Ell2 →L[ℂ] Ell2) (hW : IsTransport γ E W) :
    volume Ω * ENNReal.ofReal E / ENNReal.ofReal (4 * π) +
        ENNReal.ofReal (‖monodromy W - 1‖ / (2 * π)) ≤
      (neumannCount Ω (ENNReal.ofReal E) : ENNReal) := by
  classical
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hclosed : γ (2 * π) = γ 0 := by simpa using hγ.periodic 0
  choose Ws hWs using fun E' : ℝ => transport_exists_of_lipschitz γ hK E'
  have hWE : monodromy (Ws E) = monodromy W := by
    unfold monodromy
    rw [transport_unique_of_lipschitz γ hK E (hWs E) hW ⟨by positivity, le_rfl⟩]
  set N : ℕ∞ := neumannCount Ω (ENNReal.ofReal E) with hNdef
  by_cases hN : N = ⊤
  · rw [hN, ENat.toENNReal_top]; exact le_top
  set T := {j : ℕ | neumannEigenvalue Ω j < ENNReal.ofReal E} with hTdef
  have hT : T.Finite := Set.encard_ne_top_iff.mp hN
  have hN' : (N : ENNReal) ≠ ⊤ := by simpa using hN
  have hvol : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
  -- the real form of the left-hand side
  set g : ℝ → ℝ := fun E' => (volume Ω).toReal * E' / (4 * π) +
    ‖monodromy (Ws E') - 1‖ / (2 * π) with hg
  -- nonresonant energies just below `E`
  have hev1 : ∀ᶠ E' in 𝓝[<] E, E' ∈ Set.Ioo 0 E := Ioo_mem_nhdsLT hE
  have hev2 : ∀ᶠ E' in 𝓝[<] E, ∀ j ∈ T, (neumannEigenvalue Ω j).toReal < E' :=
    hT.eventually_all.mpr fun j hj => by
      have hne : neumannEigenvalue Ω j ≠ ⊤ := ne_top_of_lt hj
      have hlt : (neumannEigenvalue Ω j).toReal < E :=
        (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).mpr hj |>.trans_le
          (by rw [ENNReal.toReal_ofReal hE.le])
      exact Ioo_mem_nhdsLT hlt |> Filter.mem_of_superset <| fun x hx => hx.1
  have hev : ∀ᶠ E' in 𝓝[<] E, g E' ≤ (N : ENNReal).toReal := by
    filter_upwards [hev1, hev2] with E' hE' hT'
    have hlt : ENNReal.ofReal E' < ENNReal.ofReal E :=
      (ENNReal.ofReal_lt_ofReal_iff hE).mpr hE'.2
    have hnr : ∀ j, neumannEigenvalue Ω j ≠ ENNReal.ofReal E' := by
      intro j hj
      have hjT : j ∈ T := by
        show neumannEigenvalue Ω j < _
        rw [hj]; exact hlt
      have := hT' j hjT
      rw [hj, ENNReal.toReal_ofReal hE'.1.le] at this
      exact lt_irrefl _ this
    have hcount : neumannCount Ω (ENNReal.ofReal E') = N := by
      rw [hNdef, neumannCount, neumannCount]
      congr 1
      ext j
      simp only [Set.mem_setOf_eq]
      constructor
      · intro h; exact h.trans hlt
      · intro h
        have hne : neumannEigenvalue Ω j ≠ ⊤ := ne_top_of_lt h
        rw [← ENNReal.ofReal_toReal hne]
        exact (ENNReal.ofReal_lt_ofReal_iff hE'.1).mpr (hT' j h)
    have h := smooth_count_nonresonant hb hL hγ E' hE'.1 hnr (Ws E') (hWs E')
    rw [hcount, count_lhs_eq_ofReal hvol hE'.1.le] at h
    exact (ENNReal.ofReal_le_iff_le_toReal hN').mp h
  -- continuity of `g` at `E`
  have hcont : ContinuousAt g E := by
    have hm := (hasDerivAt_monodromy_energy hK hclosed hWs hE).continuousAt
    exact ((continuous_const.mul continuous_id).div_const _).continuousAt.add
      ((hm.sub continuousAt_const).norm.div_const _)
  have hgE : g E ≤ (N : ENNReal).toReal :=
    le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
  rw [count_lhs_eq_ofReal hvol hE.le, ← hWE]
  exact (ENNReal.ofReal_le_iff_le_toReal hN').mpr hgE

/-- **Theorem 10.16, counting form.** For every bounded simply connected Lipschitz domain
and every `E > 0`, `N_N(E) > |Ω| E / (4π)`. -/
theorem strict_neumann_polya_count (Ω : Set ℂ) (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (hsc : SimplyConnectedSpace Ω) (E : ℝ) (hE : 0 < E) :
    volume Ω * ENNReal.ofReal E / ENNReal.ofReal (4 * π) <
      (neumannCount Ω (ENNReal.ofReal E) : ENNReal) := by
  obtain ⟨γ, hγ⟩ := exists_boundaryParam hb hL hsc
  obtain ⟨K, hK⟩ := hγ.lipschitz
  obtain ⟨W, hW⟩ := transport_exists_of_lipschitz γ hK E
  have hU := norm_sub_one_pos (monodromy_ne_one hb hL hγ hE hW)
  refine (ENNReal.lt_add_right ?_ (ENNReal.ofReal_pos.2 (by positivity)).ne').trans_le
    (smooth_count hb hL hγ E hE W hW)
  exact ENNReal.div_ne_top (ENNReal.mul_ne_top hb.measure_lt_top.ne ENNReal.ofReal_ne_top)
    (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-- **Theorem 10.16 (strict Neumann Pólya inequality).** For every bounded simply connected
Lipschitz domain `Ω ⊂ ℝ²` and every integer `j ≥ 1`, `|Ω| μ_j(Ω) < 4π j`. -/
theorem strict_neumann_polya (Ω : Set ℂ) (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (hsc : SimplyConnectedSpace Ω) (j : ℕ) (hj : 1 ≤ j) :
    volume Ω * neumannEigenvalue Ω j < ENNReal.ofReal (4 * π * j) :=
  eigen_of_count _ _ (neumannEigenvalue_monotone Ω) (neumannEigenvalue_pos hb hL)
    (fun j _ => (neumannEigenvalue_lt_top hL j).ne) (strict_neumann_polya_count Ω hb hL hsc) j hj

end PolyaNeumann

end
