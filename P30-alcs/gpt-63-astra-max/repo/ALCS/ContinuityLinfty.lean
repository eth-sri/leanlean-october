module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Zero-class and continuity for abstract systems with `L^∞` inputs

Theorem 1.5 and Corollary 1.6 of F. Marbach, *Continuity of solutions to abstract
linear control systems* (<https://hexagonmath.org/2610.00022>).

The key observation here is that if a unit-ball input `v` packs disjoint pulses `yᵢ`,
then `2yᵢ - v` is also in the unit ball: it just reverses the sign off pulse `i`.
This lets us use strong continuity on the **single state** `Φ a v`, without passing
through an operator on `ℓ^∞` or invoking Phillips' lemma.
-/

open MeasureTheory Filter Topology Set

variable {𝕜 : Type*} [RCLike 𝕜]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  {U} [NormedAddCommGroup U] [NormedSpace 𝕜 U]

local notation "atZero" => 𝓝[≥] 0
local notation "μ" => Real.measureSpace.volume.restrict (Ici 0)

/-- Represent a measurable bounded function by an input of the same bound. -/
lemma realize f c (hf : StronglyMeasurable f)
    (h : ∀ᵐ s ∂μ, ‖f s‖ ≤ NNReal.toReal c) : ∃ u : Lp U ⊤ μ, ‖u‖ ≤ c ∧ u =ᵐ[μ] f := by
  refine ⟨_, ?_, (memLp_top_of_bound hf.aestronglyMeasurable _ h).coeFn_toLp⟩
  grw [Lp.norm_toLp, eLpNorm_le_of_ae_bound hf.aestronglyMeasurable h]
  all_goals simp

/-- Transport an a.e. property as long as the translated time is nonnegative. -/
abbrev shift a (h : (ae μ).Eventually P) :=
  ae_restrict_of_ae (s := Ici 0) <|
    (eventually_sub_right_iff volume a).mpr <|
      (ae_restrict_iff' measurableSet_Ici).mp h

/-- Concatenate with the larger of the two bounds. For negative `a` this produces the tail of `v`. -/
abbrev splice a (u v : Lp U ⊤ μ) :=
    realize (fun s => if s < a then u s else v (s - a)) ‖(u, v)‖₊
      (by apply StronglyMeasurable.ite <;> measurability) <| by
  filter_upwards [ae_le_lpNorm_exponent_top u.prop,
    shift a (ae_le_lpNorm_exponent_top v.prop)]
  simp
  grind [Lp.norm_def, lpNorm]

variable [CompleteSpace U] (T : ℝ → X →L[𝕜] X) (Φ : ℝ → Lp U ⊤ μ →L[𝕜] X)
  (hT_zero : T 0 = ContinuousLinearMap.id 𝕜 X)
  (hT_semigroup : ∀ t s, 0 ≤ t → 0 ≤ s → T (t + s) = T t ∘L T s)
  (hT_cont : ∀ x, Tendsto (T · x) atZero (𝓝 x))
  (hΦ_concat : ∀ {τ t}, 0 ≤ τ → 0 ≤ t → ∀ {u v w},
    (↑w =ᵐ[μ] fun s => if s < τ then u s else v (s - τ)) →
      Φ (τ + t) w = T t (Φ τ u) + Φ t v)

include hT_zero hT_semigroup hT_cont hΦ_concat

-- Keep the full system hypotheses: the first proof needs only strong continuity
-- at zero and concatenation, not the semigroup law or completeness of X.
set_option linter.unusedSectionVars false in
/-- **Theorem 1.5.** Every abstract system with `L^∞` inputs is zero-class. -/
public theorem PalomarALCS.zero_class : Tendsto (‖Φ ·‖) atZero (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp <| NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε => by
  have hε4 := div_pos hε zero_lt_four
  -- Choose M within ε/4 of the infimum over positive times. Delaying any input
  -- by b - s makes M an upper bound for the whole interval [0,b], including 0.
  choose b hb using exists_mem_image.mp <| Real.lt_sInf_add_pos (nonempty_Ioi.image (‖Φ ·‖)) hε4
  let M := ‖Φ b‖
  have bound s v : s ∈ Icc 0 b ∧ ‖v‖ ≤ 1 → ‖Φ s v‖ ≤ M := by
    choose w hw using splice (b - s) 0 v
    intro h
    specialize hΦ_concat (sub_nonneg.mpr h.1.2) h.1.1 hw.2
    simp_all
    grind [ContinuousLinearMap.unit_le_opNorm]
  suffices M < ε from mem_of_superset (Icc_mem_nhdsGE hb.1) fun s _ =>
    this.trans_le' (by grind [ContinuousLinearMap.opNorm_le_of_unit_norm])
  by_contra
  let a := b / 2
  have ha := half_pos hb.1

  -- For arbitrarily short durations tᵢ, pick controls with ‖xᵢ‖ > M - ε/4.
  -- Then 3‖xᵢ‖ > 2M + ε/4, and this gap survives a short wait rᵢ on two copies.
  choose t _ ht tlim using exists_seq_strictAnti_tendsto' (half_pos ha)
  choose u hu using fun i => ContinuousLinearMap.exists_lt_apply_of_lt_opNorm _ <|
    (sub_lt_iff_lt_add.mpr hb.2).trans_le <|
      csInf_le ⟨0, by simp [lowerBounds]⟩ (mem_image_of_mem _ (ht i).1)
  choose r hr using fun i =>
    let x := Φ (t i) (u i)
    Filter.Eventually.exists_gt <| (eventually_lt_nhds (ht i).1).and <|
      eventually_nhdsWithin_iff.mp <|
        ((hT_cont (x + x)).const_add x).norm.eventually_const_lt (u := M + M + ε / 4) <| by
          rw [← three_nsmul, RCLike.norm_nsmul 𝕜]
          grind

  -- Delay and cut off to put pulse i in [a - rᵢ - tᵢ, a - rᵢ). Since rᵢ < tᵢ,
  -- thinning so that every later tⱼ < rᵢ/2 makes the intervals disjoint.
  choose w hw ew using fun i => splice (a - r i - t i) 0 (u i)
  choose p hp ep using fun i => splice (a - r i) (w i) 0
  choose k hk using hasAntitoneBasis_atTop.subbasis_with_rel
    fun i => tlim.eventually_lt_const (half_pos (hr i).1)
  let q := p ∘ k
  let f s := ∑' i, q i s
  have packed i : ∀ᵐ s ∂μ, q i s = 0 ∨ f s = q i s := by
    have Z := Lp.coeFn_zero U ⊤ μ
    filter_upwards [ae_all_iff.mpr ep, ae_all_iff.mpr ew, Z,
      ae_all_iff.mpr fun i => shift (a - r i) Z]
    simp [or_iff_not_imp_left]
    intros
    apply tsum_eq_single
    intro _ hji
    grind only [lt_or_gt_of_ne hji]
  choose v hv using realize f 1 (by fun_prop) <| by
    filter_upwards [ae_all_iff.mpr packed, ae_all_iff.mpr fun i => ae_le_lpNorm_exponent_top (q i).prop]
    -- Either one pulse computes the sum, or all the summands vanish.
    simp_all
    grind [Lp.norm_def, lpNorm, tsum_zero]

  -- Choose a pulse whose duration hardly moves the fixed state Φ a v.
  choose n small using Filter.Eventually.exists <| (tlim.comp hk.1.tendsto_atTop).eventually <|
    eventually_nhdsWithin_iff.mp <| hT_cont (Φ a v) (eventually_norm_sub_lt _ hε4)
  let i := k n
  let y := q n
  -- Pointwise, y + y - v is either v or -v.
  have reflected := bound a (y + y - v) <| by
    constructor
    · grind
    refine (Lp.norm_le_norm_of_ae_le ?_).trans hv.1
    filter_upwards [packed n, hv.2, Lp.coeFn_sub (y + y) v, Lp.coeFn_add y y]
    simp +contextual [or_imp, y]
  specialize ht i
  specialize hr i
  choose z hz using splice a v (u i)
  -- The two splices defining y give Φ a y = T(rᵢ)xᵢ. Appending uᵢ to v
  -- gives Φ (a + tᵢ) z = T(tᵢ)(Φ a v) + xᵢ.
  have := hΦ_concat (by grind) ht.1.le (ew i)
  have := hΦ_concat (by grind) hr.1.le (ep i)
  specialize hΦ_concat ha.le ht.1.le hz.2
  simp at hv hz
  -- Add the appended and reflected outputs and subtract T(tᵢ)(Φ a v) - Φ a v.
  -- This gives xᵢ + 2 T(rᵢ)xᵢ, now of norm at most M + M + ε/4, a contradiction.
  specialize small ht.1.le
  apply not_le.mpr (hr.2.2 hr.1.le)
  convert norm_sub_le_of_le
    (norm_add_le_of_le (bound (a + t i) z (by grind)) reflected)
    small.le using 2
  grind

/-- **Corollary 1.6.** Every fixed bounded input gives a continuous state trajectory. -/
public theorem PalomarALCS.continuousOn_Phi u : ContinuousOn (Φ · u) (Ici 0) :=
    Metric.continuousOn_iff.mpr fun t ht ε hε => by
  -- Joint smallness near (0,0). Banach–Steinhaus is needed only along a
  -- sequence of times tending to zero, where pointwise boundedness is immediate.
  choose _ hP _ hQ using eventually_prod_iff.mp <|
    show ∀ᶠ p in atZero ×ˢ 𝓝 0, ‖T p.1 p.2‖ + ‖Φ p.1‖ * ‖u‖ < ε / 2 from
      eventually_iff_seq_eventually.mpr fun p hp => by
    choose C hC using banach_steinhaus
      fun x => ⟨_, le_ciSup ((hT_cont x).comp hp.fst).norm.bddAbove_range⟩
    grw [ContinuousLinearMap.le_opNorm, hC]
    apply Tendsto.eventually_lt_const _ <| (hp.snd.norm.const_mul C).add
      ((PalomarALCS.zero_class T Φ hT_zero hT_semigroup hT_cont hΦ_concat).comp hp.fst |>.mul_const _)
    simpa using half_pos hε
  choose d hd using nhdsGE_basis_Icc.eventually_iff.mp hP

  -- Restart just before t, at a fixed time a. The same tail v is used at
  -- both comparison times, even when the neighborhood includes time zero.
  let a := 0 ⊔ (t - d / 2)
  choose v hv using splice (-a) u u
  replace hΦ_concat s h := @hΦ_concat a (s - a) le_sup_left h u v u <| by
    filter_upwards [shift a hv.2]
    grind
  simp at hv hΦ_concat
  choose η hη using mem_nhdsGE_iff_exists_Icc_subset.mp <|
    tendsto_sub_nhds_zero_iff.mpr (hT_cont (Φ a u)) hQ.1

  -- For a ≤ r ≤ s ≤ a + d and s - r ≤ η, the semigroup law writes the free
  -- difference as T(r-a) applied to the increment of Φ a u over s-r.
  -- Apply the joint estimate to that increment at both elapsed times to
  -- get the bound ε/2 + ε/2.
  have step r s hgap :=
    have := @hη.2 (s - r) hgap
    show r - a ∈ Icc 0 d → s - a ∈ Icc 0 d → dist (Φ s u) (Φ r u) < ε by
      intros
      grw [hΦ_concat r, hΦ_concat, dist_add_add_le, dist_eq_norm, dist_le_norm_add_norm,
        ContinuousLinearMap.le_opNorm, ContinuousLinearMap.le_opNorm, hv.1]
      all_goals grind [norm_nonneg]
  exists d / 2 ⊓ η
  clear hΦ_concat
  grind [dist_comm, Real.dist_eq]
