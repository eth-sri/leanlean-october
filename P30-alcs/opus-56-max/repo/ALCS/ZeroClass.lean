import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Ideal
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic

/-!
# Continuity of solutions to abstract linear control systems with `L^∞` inputs

This file proves the two main results of F. Marbach, *Continuity of solutions to abstract linear
control systems*, for a strongly continuous semigroup `T` on a Banach space `X` and input maps
`Φ t : L^∞(ℝ₊; U) → X` satisfying the concatenation identity
`Φ (τ + t) (u ◇_τ v) = T t (Φ τ u) + Φ t v`:

* `PalomarALCS.zero_class` (Theorem 1.5): `‖Φ t‖ → 0` as `t → 0⁺`;
* `PalomarALCS.continuousOn_Phi` (Corollary 1.6): `t ↦ Φ t u` is continuous on `[0, ∞)`.

## Setup

We work with *controls* `g : D`, i.e. honest strongly measurable functions `ℝ → U`. Truncating a
control at height `1` gives a class `cl g` in the unit ball of `L^∞(ℝ₊; U)`, and every element of
the unit ball arises in this way (`rep`). Controls can be concatenated (`J`), cut (`split`), and
glued along infinite sequences, and `hJ` is the concatenation identity in terms of controls.

## Strategy for Theorem 1.5

Suppose `c ≤ ‖Φ t‖` for arbitrarily small `t`. Fix a horizon `S > 0` nearly minimizing `‖Φ S‖`.
We build a control `G` such that `T t (Φ S G) - Φ S G` does not tend to `0`, contradicting strong
continuity. A *state* is a pair `(w, ρ)`: the control is prescribed to be `w` before time `S - ρ`.
States are ordered by extension, and `G` is obtained from a generic increasing sequence of states
(the Rasiowa–Sikorski lemma, `Order.sequenceOfCofinals`).

The density step extends `(w, ρ)` by an idle period followed by a nearly optimal pulse `u` of short
length `d`, ending at time `S - r`. If `g` is any control with this prefix, with tail `v`, then
`Φ S g = y + p + q` with `y` depending only on `w`, `p = T r (Φ d u)` and `q = Φ r v`. If
`T t (Φ S g) ≈ Φ S g` for the chosen small time `t`, then running "pulse, `v`" and then
"pulse, `-v`" yields the state `T t (p + q) + (p - q) ≈ 2 p`, so that `2 ‖Φ d u‖ ≤ ‖Φ S‖` up to
small errors: impossible, since `‖Φ d u‖` is nearly `‖Φ d‖`, which is at least about `‖Φ S‖`.
-/

open MeasureTheory Filter Topology Set

/-- Lebesgue measure on `[0, ∞)`. -/
local notation "ν" => volume.restrict (Ici (0 : ℝ))

variable {𝕜 : Type*} [RCLike 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]

set_option hygiene false in
/-- Controls: strongly measurable functions, defined everywhere. -/
local notation "D" => {g : ℝ → U // StronglyMeasurable g}

noncomputable section

variable (τ t : ℝ) (f h g : D)

/-- Concatenation: `f` up to time `τ`, then `h`. -/
def J : D :=
  ⟨(if · < τ then _ else _),
    .ite measurableSet_Iio f.2 (h.2.comp_measurable (measurable_sub_const τ))⟩

-- unfolded or used by `grind` throughout
attribute [grind] J norm_zero indicator EqOn Real.ball_eq_Ioo

/-- The truncation of a control at height `1` is in `L^∞`. -/
def hm := memLp_top_of_bound (μ := ν) (g.2.indicator (g.2.norm.measurable (ClosedIicTopology.isClosed_Iic 1).measurableSet)).aestronglyMeasurable
    1 (by
    -- `grind` would make `hm` depend on these variables
    clear f h
    filter_upwards
    grind)

/-- The class in `L^∞(ℝ₊; U)` of the truncation of a control at height `1`. -/
def cl := (hm g).toLp

variable (T : ℝ → X →L[𝕜] X) (Φ : ℝ → Lp U ⊤ ν →L[𝕜] X)
  (hT_zero : T 0 = .id 𝕜 X)
  (hT_semigroup : ∀ t s, 0 ≤ t → 0 ≤ s → T (t + s) = T t ∘L T s)
  (hT_cont : ∀ x, Tendsto (T · x) (𝓝[≥] 0) (𝓝 x))
  (hΦ_concat : ∀ τ t, 0 ≤ τ → 0 ≤ t → ∀ u v w : Lp U ⊤ ν,
    (w =ᵐ[ν] fun s => if s < τ then u s else v (s - τ)) → Φ (τ + t) w = T t (Φ τ u) + Φ t v) {τ t f h g}

/-- Classes of controls lie in the unit ball. -/
lemma cl_le : ‖cl g‖ ≤ 1 := by
  rw [cl, Lp.norm_toLp, eLpNorm_exponent_top (hm g).aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal zero_le_one
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards
  grind

/-- Every element of the unit ball is the class of a control. -/
lemma rep : ‖u‖ ≤ 1 → ∃ g : D, cl g = u := by
  intro
  use ⟨u, Lp.stronglyMeasurable u⟩
  ext
  apply (hm _).coeFn_toLp.trans
  filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp u)]
  grind [Lp.norm_def, lpNorm]

/-- A control which agrees with `f` before time `τ` is `f` followed by some tail `v`. -/
lemma split : EqOn g.1 f.1 (Iio τ) → ∃ v, J τ f v = g := by
  intro
  use ⟨_, g.2.comp_measurable (measurable_add_const τ)⟩
  ext
  grind

/-- The concatenation identity for controls: if `0 ≤ τ` and `0 ≤ t - τ`, then
`Φ t (cl (J τ f h)) = T (t - τ) (Φ τ (cl f)) + Φ (t - τ) (cl h)`. -/
def hJ := fun h₁ h₂ => add_sub_cancel τ t ▸ hΦ_concat τ (t - τ) h₁ h₂ (cl f) (cl h) (cl (J τ f h)) (by
  clear g
  apply (hm _).coeFn_toLp.trans
  filter_upwards [(hm f).coeFn_toLp, ae_restrict_of_ae ((measurePreserving_sub_right volume τ).quasiMeasurePreserving.ae
    (ae_imp_of_ae_restrict (hm h).coeFn_toLp))]
  grind [cl])

set_option maxHeartbeats 0
include hT_zero hT_semigroup hT_cont hΦ_concat
/-- **Theorem 1.5** (zero-class property): `‖Φ t‖ → 0` as `t → 0⁺`. -/
theorem PalomarALCS.zero_class : Tendsto (‖Φ ·‖) (𝓝[≥] 0) (𝓝 0) := by
  -- `f` represents elements of the unit ball by controls; `o` is an idle control
  choose f hf using @rep U
  let o := f (norm_zero.trans_le zero_le_one)
  apply tendsto_zero_iff_norm_tendsto_zero.1
  apply NormedAddGroup.tendsto_nhds_zero.2
  intro c hc
  by_contra! H
  have hε : 0 < c / 8 := by positivity
  -- the horizon `S > 0` nearly minimizes `‖Φ S‖`
  obtain ⟨S, hm⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ S : Ioi (0 : ℝ), ‖Φ S‖) hε)
  obtain ⟨B, hB⟩ := (𝓝[>] (0 : ℝ)).exists_antitone_basis
  -- strong continuity of the semigroup at `x`
  have ev x := NormedAddGroup.tendsto_nhds_zero.1 (tendsto_sub_nhds_zero_iff.2 (tendsto_nhdsWithin_mono_left Ioi_subset_Ici_self (hT_cont x))) _ hε
  -- states `q = (w, ρ)`, the sets `C q` of admissible controls, and the order by extension
  let C (q : D × Ioc 0 S.1) := {g : D | EqOn g.1 q.1.1 (Iio (S - q.2))}
  let := Preorder.lift (OrderDual.toDual ∘ C)
  -- the states which force `T t (Φ S g) - Φ S g` to be large for some `t` in the `k`-th neighborhood
  let 𝒟 k := Order.Cofinal.mk {q | ∀ g ∈ C q, ¬B k ⊆ {t | ‖(T t - 1) (Φ S (cl g))‖ < c / 8}} fun ⟨w, ρ⟩ => by
    obtain ⟨t, hy, hk, ht⟩ := ((ev (T ρ (Φ _ (cl w)))).and (.and (hB.mem k) (Ioo_mem_nhdsGT (half_pos ρ.2.1)))).exists
    obtain ⟨d, hd, hdt⟩ := (H.and_eventually (Ico_mem_nhdsGE ht.1)).exists
    obtain ⟨u, hu, hcu⟩ := (Φ d).exists_lt_apply_of_lt_opNorm (sub_lt_self _ hε)
    obtain ⟨r, hr', hr⟩ := ((ev (Φ d u)).and (Ioo_mem_nhdsGT (sub_pos.2 hdt.2))).exists
    -- `b s v` has length `s`: idle, then the pulse `u`, then `v` during time `r`
    let b s := J (s - r) (J (s - r - d) o (f hu.le))
    use (J (S - ρ) w (b ρ o), ⟨r, by grind⟩)
    constructor
    · intro g hg h
      obtain ⟨v, rfl⟩ := split hg
      -- `2 Φ d u` is a combination of a state at time `S` and of small errors
      have := norm_sub_le_of_le (norm_add_le_of_le (norm_sub_le_of_le ((Φ S).unit_le_opNorm
        (cl (J (S - t) (b (S - t) v) (b t (f (norm_neg (cl v) ▸ cl_le))))) cl_le) (h hk).le) hy.le) (norm_add_le_of_le hr'.le hr'.le)
      simp +zetaDelta (disch := grind) [hJ T, hf, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.comp_assoc, ← hT_semigroup] at this
      abel_nf at this
      simp [norm_zsmul 𝕜] at this
      -- `d ≠ 0` because `Φ 0 = 0`, so near-minimality of `S` applies to `d`
      grw [ciInf_le ⟨0, by simp [mem_lowerBounds]⟩ ⟨d, by
        specialize hΦ_concat 0 0 le_rfl le_rfl u u u
        simp_all
        grind⟩] at hm
      linarith
    intro g hg s
    grind [@hg s]
  -- glue a generic sequence of states into a single control
  exact (hB.mem_iff.1 (ev _)).elim fun k => Order.sequenceOfCofinals.encode_mem (o, ⟨S, by grind⟩) 𝒟 k
    ⟨_, StronglyMeasurable.limUnder fun _ => Subtype.prop _⟩ fun s hs => (tendsto_atTop_of_eventually_const
      fun j hj => Order.sequenceOfCofinals.monotone _ 𝒟 hj (eqOn_refl _ _) hs).limUnder_eq

/-- **Corollary 1.6**: for every input `u`, the state `t ↦ Φ t u` is continuous on `[0, ∞)`. -/
theorem PalomarALCS.continuousOn_Phi u : ContinuousOn (Φ · u) (Ici 0) := by
  wlog! hu : ‖u‖ ≤ 1 generalizing u
  · have h := norm_pos_iff.1 (one_pos.trans hu)
    specialize this _ (norm_smul_inv_norm (𝕜 := 𝕜) h).le
    simp_all [continuousOn_const_smul_iff₀]
  obtain ⟨g, rfl⟩ := rep hu
  apply continuousOn_of_locally_uniform_approx_of_continuousWithinAt
  intro s hs V hV
  obtain ⟨ε, hε, hV⟩ := Metric.mem_uniformity_dist.1 hV
  -- `T r x → 0` as `(r, x) → (0⁺, 0)`: along sequences, `T r` is equicontinuous (Banach–Steinhaus)
  obtain ⟨P, hP, Q, hQ, H⟩ := eventually_prod_iff.1 (eventually_iff_seq_eventually.2 fun p hp => by
    filter_upwards [hp.snd.eventually (Metric.equicontinuousAt_iff_right.1 ((PolynormableSpace.banach_steinhaus fun x =>
      ((hT_cont x).comp hp.fst).isVonNBounded_range 𝕜).equicontinuous 0) _ (half_pos hε))]
    simp_all
    : ∀ᶠ p in _ ×ˢ _, ‖T p.1 p.2‖ < ε / 2)
  obtain ⟨δ, hδ, hK⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (hP.and
    ((zero_class T Φ hT_zero hT_semigroup hT_cont hΦ_concat).eventually_lt_const (half_pos hε)))
  -- compare `Φ t g`, for `t` near `s`, with the fixed state `T (a - m) (Φ m g)`,
  -- where `m ≤ a := max (s - η / 2) m ≤ t` are close to `s`
  let m := max (s - δ / 2) 0
  obtain ⟨v, hv⟩ := split (eqOn_refl g.1 (Iio m))
  obtain ⟨η, hη, hQ⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    (tendsto_sub_nhds_zero_iff.2 (hT_cont _) hQ)
  exact ⟨_, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds s (half_pos (lt_min hδ hη))),
    _, continuousWithinAt_const, fun t ht => hV (by
      rw [← hv, hJ T, ← sub_add_sub_cancel' (max (s - η / 2) m), hT_semigroup, dist_eq_norm, add_sub_right_comm,
        ContinuousLinearMap.comp_apply, ← map_sub]
      grw [norm_add_le, H (hK ?_).1 (hQ ?_), ContinuousLinearMap.unit_le_opNorm _ _ cl_le, (hK ?_).2]
      all_goals grind)⟩
