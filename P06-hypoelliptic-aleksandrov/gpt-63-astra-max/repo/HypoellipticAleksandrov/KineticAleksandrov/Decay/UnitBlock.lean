module

public import HypoellipticAleksandrov.KineticAleksandrov.Decay.ContinuedPhase
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.CorridorSelection
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.FourierDecay
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.Minorant
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Filter
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.Interval.Finset.Fin

/-!
# Two opposite-phase paths

Step 1 of the proof of the contraction at unit frequency (Proposition 3.9 and the
tube inclusion (3.17)).  With the tent profile `𝖿 = tent L₀` we set
`γ₁ ≡ v₀` and `γ₂(r) = v₀ + α 𝖿(clamp (r - σ)) ξ`, where `clamp` is the constant extension
outside `[σ, σ + L₀]`.  The drift gap
`Δ(α) = ∫₀^{L₀} ξ · (b(v₀ + α 𝖿(t) ξ) - b(v₀)) dt` is continuous, vanishes at `α = 0`, and
satisfies `Δ(1/2) ≥ (m + 2π)/2 > π` by the unit-direction coercivity of `b`; the intermediate
value theorem gives `α ∈ (0, 1/2)` with `Δ(α) = π`.

This file also introduces the literal source notions `HasCurveSpeedOn` (Euclidean speed bound
at differentiable interior times) and `phaseCenter`.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Decay

open MeasureTheory Set
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-- A finite set of breakpoints cuts every compact interval into finitely many consecutive
pieces with no breakpoint in the interior of a piece. -/
theorem exists_partition_avoiding (S : Finset ℝ) {a b} (hab : a < b) :
    ∃ (N : ℕ) (t : Fin (N + 2) → ℝ), StrictMono t ∧ t 0 = a ∧ t (Fin.last (N + 1)) = b ∧
      ∀ i : Fin (N + 1), ∀ s ∈ S, ¬ (t i.castSucc < s ∧ s < t i.succ) := by
  classical
  set T : Finset ℝ := insert a (insert b (S.filter fun s => a < s ∧ s < b)) with hT
  have hmemT : ∀ x, x ∈ T ↔ x = a ∨ x = b ∨ x ∈ S ∧ a < x ∧ x < b := by
    intro x; simp [hT]
  have hcard : 2 ≤ T.card := by
    have : ({a, b}) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (hmemT _).2 (Or.inl rfl)
      · exact (hmemT _).2 (Or.inr (Or.inl rfl))
    calc 2 = ({a, b} : Finset ℝ).card := by
          rw [Finset.card_pair hab.ne]
      _ ≤ T.card := Finset.card_le_card this
  obtain ⟨N, hN⟩ : ∃ N, T.card = N + 2 := ⟨T.card - 2, by omega⟩
  let t := T.orderEmbOfFin hN
  have hbd : ∀ i, a ≤ t i ∧ t i ≤ b := by
    intro i
    rcases (hmemT _).1 ((Finset.orderEmbOfFin_mem T hN) i) with h | h | ⟨_, h1, h2⟩
    · grind
    · grind
    · exact ⟨h1.le, h2.le⟩
  have hsurj : ∀ x ∈ T, ∃ j, t j = x := by
    intro x hx
    have : x ∈ Set.range t := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  refine ⟨N, t, t.strictMono, ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hsurj a ((hmemT _).2 (Or.inl rfl))
    apply le_antisymm
    · rw [← hj]; exact t.monotone (Fin.zero_le _)
    · exact (hbd 0).1
  · obtain ⟨j, hj⟩ := hsurj b ((hmemT _).2 (Or.inr (Or.inl rfl)))
    apply le_antisymm
    · exact (hbd _).2
    · rw [← hj]; exact t.monotone (Fin.le_last _)
  · intro i s hs ⟨h1, h2⟩
    obtain ⟨j, hj⟩ := hsurj s ((hmemT _).2 (Or.inr (Or.inr
      ⟨hs, lt_of_le_of_lt (hbd _).1 h1, lt_of_lt_of_le h2 (hbd _).2⟩)))
    rw [← hj] at h1 h2
    have h1' := t.lt_iff_lt.1 h1
    have h2' := t.lt_iff_lt.1 h2
    rw [Fin.lt_def] at h1' h2'
    simp at h1' h2'
    omega

/-- Continuity and affine/`C¹` behaviour between consecutive breakpoints give a continuous
piecewise `C¹` curve in the sense of `IsContinuousPiecewiseC1`. -/
theorem isContinuousPiecewiseC1_of_breakpoints {n} (γ : ℝ → PDE.Vec n)
    (hγ : Continuous γ) (S : Finset ℝ)
    (hS : ∀ x y, x < y → (∀ s ∈ S, ¬ (x < s ∧ s < y)) → ContDiffOn ℝ 1 γ (Icc x y)) :
    IsContinuousPiecewiseC1 γ := by
  refine ⟨hγ, fun a b hab => ?_⟩
  obtain ⟨N, t, ht, h0, hl, hno⟩ := exists_partition_avoiding S hab
  refine ⟨N, t, ht, h0, hl, fun i => hS _ _ (ht Fin.castSucc_lt_succ) (hno i)⟩

section
variable {d : ℕ}

/-- The Euclidean dot product with `ξ` as a continuous linear functional. -/
def dotCLM (ξ : PDE.Vec d) : PDE.Vec d →L[ℝ] ℝ :=
  ∑ i, ξ i • ContinuousLinearMap.proj i

@[simp]
theorem dotCLM_apply (ξ w : PDE.Vec d) : dotCLM ξ w = PDE.vecDot ξ w := by
  classical
  unfold dotCLM PDE.vecDot
  simp

/-- The line `r ↦ v₀ + h(r) ξ` with `h` `α`-Lipschitz has Euclidean speed at most `α`
wherever it is differentiable. -/
theorem speed_line_le (ξ v0 : PDE.Vec d) (hξ : PDE.vecNormSq ξ = 1) (h : ℝ → ℝ)
    α (hα : 0 ≤ α) (hlip : ∀ r r', |h r - h r'| ≤ α * |r - r'|) r
    (hdiff : DifferentiableAt ℝ (fun r => v0 + h r • ξ) r) :
    PDE.vecEuclideanNorm (deriv (fun r => v0 + h r • ξ) r) ≤ α := by
  have hhfun : h = fun r => dotCLM ξ (v0 + h r • ξ - v0) := by
    funext r
    simp
    have : PDE.vecDot ξ ξ = 1 := hξ
    rw [this, mul_one]
  have hhd : DifferentiableAt ℝ h r := by
    rw [hhfun]
    exact (dotCLM ξ).differentiableAt.comp r (hdiff.sub_const v0)
  have hL : LipschitzWith α.toNNReal h := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hα]
    exact hlip x y
  have hbd := by
    have := norm_deriv_le_of_lipschitz (x₀ := r) hL
    simpa [Real.coe_toNNReal _ hα] using this
  rw [((HasDerivAt.smul_const hhd.hasDerivAt ξ).const_add v0).deriv, PDE.vecEuclideanNorm_smul]
  have h1 : PDE.vecEuclideanNorm ξ = 1 := by
    unfold PDE.vecEuclideanNorm; rw [hξ, Real.sqrt_one]
  rw [h1, mul_one]
  simpa using hbd

end

/-! ## The clamped tent -/

/-- The tent profile extended by `0` outside `[0, L₀]`, the source's constant extension. -/
def tentPulse (L0 t : ℝ) : ℝ := tent L0 (max 0 (min L0 t))

section
variable {L0 : ℝ} (h : 0 ≤ L0)
include h

theorem tent_zero : tent L0 0 = 0 := by
  simp [tent, h]

theorem tent_self : tent L0 L0 = 0 := by
  simp [tent, h]

end

theorem continuous_tent L0 : Continuous (tent L0) := by
  unfold tent; fun_prop

theorem continuous_tentPulse L0 : Continuous (tentPulse L0) := (continuous_tent L0).comp (by fun_prop)

theorem tent_nonneg {L0 t} (h0 : 0 ≤ t) (h1 : t ≤ L0) : 0 ≤ tent L0 t := le_min h0 (le_min zero_le_one (by linarith))

theorem tentPulse_nonneg {L0} (h : 0 ≤ L0) t : 0 ≤ tentPulse L0 t :=
  tent_nonneg (le_max_left _ _) (max_le h (min_le_left _ _))

theorem abs_tent_sub_tent_le L0 x y : |tent L0 x - tent L0 y| ≤ |x - y| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  rw [show L0 - x - (L0 - y) = -(x - y) by ring, abs_neg]

theorem abs_tentPulse_sub_le L0 x y : |tentPulse L0 x - tentPulse L0 y| ≤ |x - y| := by
  refine (abs_tent_sub_tent_le _ _ _).trans ?_
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

theorem continuous_vecDot_right {d} (ξ : PDE.Vec d) : Continuous (PDE.vecDot ξ) := by
  have : PDE.vecDot ξ = dotCLM ξ := by funext w; simp
  rw [this]; exact (dotCLM ξ).continuous

theorem vecDot_smul_right {d} (ξ w : PDE.Vec d) c :
    PDE.vecDot ξ (c • w) = c * PDE.vecDot ξ w := by
  rw [← dotCLM_apply, map_smul, dotCLM_apply, smul_eq_mul]

/-! ## The integral of the tent and the drift gap -/

theorem integral_tent {L0} (hL0 : 2 ≤ L0) :
    ∫ t in 0..L0, tent L0 t = L0 - 1 := by
  have hi : ∀ a b, IntervalIntegrable (tent L0) MeasureTheory.volume a b :=
    (continuous_tent L0).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 L0),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 1 (L0 - 1)) (hi (L0 - 1) L0)]
  have e1 : ∫ t in 0..1, tent L0 t = ∫ t in 0..1, t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only [tent, min_def]; split_ifs <;> linarith [ht.1, ht.2]
  have e2 : ∫ t in 1..(L0 - 1), tent L0 t = ∫ t in 1..(L0 - 1), (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp [tent, min_def]; split_ifs <;> linarith [ht.1, ht.2]
  have e3 : ∫ t in (L0 - 1)..L0, tent L0 t = ∫ t in (L0 - 1)..L0, (L0 - t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp [tent, min_def]; split_ifs <;> linarith [ht.1, ht.2]
  have e4 : ∫ t in (L0 - 1)..L0, (L0 - t) = ∫ t in (0 : ℝ)..1, t := by
    have := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x) (a := L0 - 1) (b := L0) L0
    simpa using this
  rw [e1, e2, e3, e4]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

section
variable {d : ℕ}

/-- The source drift gap `Δ(α) = ∫₀^{L₀} ξ · (b(v₀ + α 𝖿(t) ξ) - b(v₀)) dt`. -/
def driftGap (ξ v0 : PDE.Vec d) (b : PDE.Vec d → PDE.Vec d)
    (L0 α : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..L0,
    (PDE.vecDot ξ (b (v0 + (α * tent L0 t) • ξ)) - PDE.vecDot ξ (b v0))

theorem driftGap_zero (ξ v0 : PDE.Vec d) b L0 :
    driftGap ξ v0 b L0 0 = 0 := by
  simp [driftGap]

/-- The pointwise coercivity increment: `ξ · (b(v₀ + a f ξ) - b(v₀)) ≥ m a f` for `a, f ≥ 0`. -/
theorem drift_increment_ge {m} {b}
    (hb : IsSmoothDrift b) (hco : HasUnitDirectionDriftCoercivity m b)
    (ξ v0 : PDE.Vec d) (hξ : PDE.vecNormSq ξ = 1) {f α} (hf : 0 ≤ f) (hα : 0 ≤ α) :
    m * α * f ≤ PDE.vecDot ξ (b (v0 + (α * f) • ξ)) - PDE.vecDot ξ (b v0) := by
  let k := fun a => PDE.vecDot ξ (b (v0 + (a * f) • ξ)) - m * a * f
  have hk : ∀ a, HasDerivAt k
      (PDE.vecDot ξ ((fderiv ℝ b (v0 + (a * f) • ξ)) ((1 * f) • ξ)) - m * 1 * f) a := by
    intro a
    have hd := (dotCLM ξ).hasFDerivAt.comp_hasDerivAt a
      (((hb.differentiable (by simp)) (v0 + (a * f) • ξ)).hasFDerivAt.comp_hasDerivAt a
        ((HasDerivAt.smul_const ((hasDerivAt_id a).mul_const f) ξ).const_add v0))
    have hs := HasDerivAt.sub hd (((hasDerivAt_id a).const_mul m).mul_const f)
    convert hs using 1
    · funext a; simp [k]
    · simp only [dotCLM_apply]
  have hmono : Monotone k := by
    refine monotone_of_deriv_nonneg (fun a => (hk a).differentiableAt) fun a => ?_
    rw [(hk a).deriv]
    have := hco (v0 + (a * f) • ξ) ξ (by
      unfold PDE.vecEuclideanNorm; rw [hξ, Real.sqrt_one])
    rw [map_smul]
    simp only [one_mul, mul_one, vecDot_smul_right]
    nlinarith
  have := hmono hα
  simp only [k, zero_mul, zero_smul, add_zero, mul_zero] at this
  linarith

theorem driftGap_ge {m} {b}
    (hb : IsSmoothDrift b) (hco : HasUnitDirectionDriftCoercivity m b)
    (ξ v0 : PDE.Vec d) (hξ : PDE.vecNormSq ξ = 1) {L0} (hL0 : 2 ≤ L0) {α}
    (hα : 0 ≤ α) : m * α * (L0 - 1) ≤ driftGap ξ v0 b L0 α := by
  have hlow : Continuous fun t => m * α * tent L0 t := by
    have := continuous_tent L0; fun_prop
  have hmono := intervalIntegral.integral_mono_on (by linarith : 0 ≤ L0)
    (hlow.intervalIntegrable (μ := MeasureTheory.volume) 0 L0)
    ((show Continuous fun t => PDE.vecDot ξ (b (v0 + (α * tent L0 t) • ξ)) - PDE.vecDot ξ (b v0) from by
        have hc := continuous_tent L0
        exact ((continuous_vecDot_right ξ).comp (hb.continuous.comp (by fun_prop))).sub continuous_const).intervalIntegrable 0 L0)
    (fun t ht => drift_increment_ge hb hco ξ v0 hξ (tent_nonneg ht.1 ht.2) hα)
  rw [intervalIntegral.integral_const_mul, integral_tent hL0] at hmono
  exact hmono

/-- A tube of radius `η ≤ 1/4` around a point within Euclidean distance `1/2` of `v₀` lies in
the fitting ball `B_{R_*}(v₀)`. -/
theorem euclideanBall_subset_of_close {m Lb} (hLb : 0 < Lb) (hm : 0 < m)
    {D} {v0 c : PDE.Vec d}
    (hfit : PDE.euclideanBall v0 (blockOuter Lb) ⊆ D)
    (hc : PDE.vecEuclideanNorm (c - v0) ≤ 1 / 2) :
    PDE.euclideanBall c (blockEta m Lb) ⊆ D := by
  intro x hx
  have hη4 : blockEta m Lb ≤ 1 / 4 := blockEta_le_quarter
  have hρ := blockRho_pos hLb
  have hout : 0 < blockOuter Lb := by unfold blockOuter; positivity
  apply hfit
  rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hout]
  rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (blockEta_pos hm hLb)] at hx
  have hsplit : x - v0 = x - c + (c - v0) := by abel
  have h1 := PDE.vecEuclideanNorm_add_le (x - c) (c - v0)
  rw [← hsplit] at h1
  have : 1 ≤ blockOuter Lb := by unfold blockOuter; linarith
  linarith

/-- Proposition 3.9 and (3.17): two paths from `v₀` to `v₀` of speed at
most `1/2`, whose `ξ`-phase centers differ by exactly `π`, with tubes inside `D`. -/
theorem exists_opposite_paths m Lb σ (hm : 0 < m) (hmLb : m ≤ Lb)
    D b
    (hb : IsSmoothDrift b) (hbounds : HasTransportBounds m Lb b)
    ξ v0 (hξ : PDE.vecNormSq ξ = 1)
    (hfit : PDE.euclideanBall v0 (blockOuter Lb) ⊆ D) :
    ∃ α, 0 < α ∧ α < 1 / 2 ∧
      let γ1 : ℝ → PDE.Vec d := fun _ => v0
      let γ2 : ℝ → PDE.Vec d := fun r =>
        v0 + (α * tent (blockL0 m) (max 0 (min (blockL0 m) (r - σ)))) • ξ
      IsContinuousPiecewiseC1 γ1 ∧ IsContinuousPiecewiseC1 γ2 ∧
      γ1 σ = v0 ∧ γ2 σ = v0 ∧
      γ1 (σ + blockL0 m) = v0 ∧ γ2 (σ + blockL0 m) = v0 ∧
      HasCurveSpeedOn (1 / 2) γ1 σ (σ + blockL0 m) ∧
      HasCurveSpeedOn (1 / 2) γ2 σ (σ + blockL0 m) ∧
      (∀ r,
        PDE.euclideanBall (γ1 r) (blockEta m Lb) ⊆ D ∧
        PDE.euclideanBall (γ2 r) (blockEta m Lb) ⊆ D) ∧
      phaseCenter ξ b γ2 σ (σ + blockL0 m) -
        phaseCenter ξ b γ1 σ (σ + blockL0 m) = Real.pi := by
  have hLb := hm.trans_le hmLb
  have hL0 := two_le_blockL0 hm
  have hge := driftGap_ge hb hbounds.2 ξ v0 hξ (two_le_blockL0 hm) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hval : m * (1 / 2) * (blockL0 m - 1) = (m + 2 * Real.pi) / 2 := by
    unfold blockL0; field_simp; ring
  rw [hval] at hge
  have hpi := Real.pi_pos
  have hcont := (show Continuous (driftGap ξ v0 b (blockL0 m)) from by
      let L0 := blockL0 m
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 L0
      refine ((continuous_vecDot_right ξ).comp (hb.continuous.comp ?_)).sub continuous_const
      have h2 : Continuous fun p : ℝ × ℝ => tent L0 p.2 := (continuous_tent L0).comp continuous_snd
      fun_prop).continuousOn
    (s := Set.Icc 0 (1 / 2))
  have hmem : Real.pi ∈ Set.Ioo (driftGap ξ v0 b (blockL0 m) 0)
      (driftGap ξ v0 b (blockL0 m) (1 / 2)) := by
    rw [driftGap_zero]; constructor <;> linarith
  obtain ⟨α, hα, hΔ⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont hmem
  have hα0 := hα.1
  have hα1 := hα.2
  refine ⟨α, hα0, hα1, ?_⟩
  intro γ1 γ2
  set L0 := blockL0 m with hL0def
  have hγ2 : γ2 = fun r => v0 + (α * tentPulse L0 (r - σ)) • ξ := rfl
  have hγ2c : Continuous γ2 := by
    have h2 : Continuous fun r => tentPulse L0 (r - σ) :=
      (continuous_tentPulse L0).comp (by fun_prop)
    rw [hγ2]; fun_prop
  -- piecewise C¹
  have hpc2 : IsContinuousPiecewiseC1 γ2 := by
    refine isContinuousPiecewiseC1_of_breakpoints γ2 hγ2c {σ, σ + 1, σ + L0 - 1, σ + L0}
      fun x y hxy hno => ?_
    obtain ⟨c, e, hce⟩ : ∃ c e, ∀ r ∈ Icc x y, tentPulse L0 (r - σ) = c + e * r := by
      have h0 := hno σ (by simp)
      have h1 := hno (σ + 1) (by simp)
      have h2 := hno (σ + L0 - 1) (by simp)
      have h3 := hno (σ + L0) (by simp)
      by_cases ha : x < σ
      · have hy : y ≤ σ := by by_contra hc; exact h0 ⟨ha, not_le.1 hc⟩
        refine ⟨0, 0, fun r hr => ?_⟩
        have := hr.2
        simp only [tentPulse, tent, min_def, max_def]
        split_ifs <;> linarith
      by_cases hb : x < σ + 1
      · have hy : y ≤ σ + 1 := by by_contra hc; exact h1 ⟨hb, not_le.1 hc⟩
        refine ⟨-σ, 1, fun r hr => ?_⟩
        have := hr.2
        have := hr.1
        simp only [tentPulse, tent, min_def, max_def]
        split_ifs <;> linarith
      by_cases hc : x < σ + L0 - 1
      · have hy : y ≤ σ + L0 - 1 := by by_contra hc'; exact h2 ⟨hc, not_le.1 hc'⟩
        refine ⟨1, 0, fun r hr => ?_⟩
        have := hr.2
        have := hr.1
        simp only [tentPulse, tent, min_def, max_def]
        split_ifs <;> linarith
      by_cases hd : x < σ + L0
      · have hy : y ≤ σ + L0 := by by_contra hc'; exact h3 ⟨hd, not_le.1 hc'⟩
        refine ⟨σ + L0, -1, fun r hr => ?_⟩
        have := hr.2
        have := hr.1
        simp only [tentPulse, tent, min_def, max_def]
        split_ifs <;> linarith
      · refine ⟨0, 0, fun r hr => ?_⟩
        have := hr.1
        simp only [tentPulse, tent, min_def, max_def]
        split_ifs <;> linarith
    have hsm : ContDiff ℝ 1 fun r => v0 + (α * (c + e * r)) • ξ := by fun_prop
    refine hsm.contDiffOn.congr fun r hr => ?_
    rw [hγ2]
    simp only [hce r hr]
  have hp0 : tent L0 (max 0 (min L0 (σ - σ))) = 0 := by
    rw [sub_self, min_eq_right (by linarith), max_self]; exact tent_zero (by linarith)
  have hp1 : tent L0 (max 0 (min L0 (σ + L0 - σ))) = 0 := by
    rw [add_sub_cancel_left, min_self, max_eq_right (by linarith)]; exact tent_self (by linarith)
  have hnorm0 : PDE.vecEuclideanNorm (0 : PDE.Vec d) = 0 := by
    unfold PDE.vecEuclideanNorm PDE.vecNormSq PDE.vecDot; simp
  have hdev : ∀ r, PDE.vecEuclideanNorm (γ2 r - v0) ≤ α := by
    intro r
    have : γ2 r - v0 = (α * tentPulse L0 (r - σ)) • ξ := add_sub_cancel_left _ _
    rw [this, PDE.vecEuclideanNorm_smul, show PDE.vecEuclideanNorm ξ = 1 from by
        unfold PDE.vecEuclideanNorm; rw [hξ, Real.sqrt_one], mul_one, abs_of_nonneg (mul_nonneg hα0.le
      (tentPulse_nonneg (by linarith) _))]
    calc α * tentPulse L0 (r - σ) ≤ α * 1 :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hα0.le
      _ = α := mul_one α
  refine ⟨isContinuousPiecewiseC1_of_breakpoints γ1 continuous_const ∅ fun x y _ _ =>
    contDiffOn_const, hpc2, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show v0 + (α * tent L0 (max 0 (min L0 (σ - σ)))) • ξ = v0
    rw [hp0]; simp
  · show v0 + (α * tent L0 (max 0 (min L0 (σ + L0 - σ)))) • ξ = v0
    rw [hp1]; simp
  · intro r _ hd
    have : deriv γ1 r = 0 := deriv_const r v0
    show PDE.vecEuclideanNorm (deriv (fun _ => v0) r) ≤ 1 / 2
    rw [deriv_const, hnorm0]; norm_num
  · intro r _ hd
    have : PDE.vecEuclideanNorm (deriv γ2 r) ≤ α :=
      speed_line_le ξ v0 hξ (fun r => α * tentPulse L0 (r - σ)) α hα0.le (by
        intro r r'
        rw [← mul_sub, abs_mul, abs_of_pos hα0]
        refine mul_le_mul_of_nonneg_left ?_ hα0.le
        refine (abs_tentPulse_sub_le L0 _ _).trans ?_
        simp) r hd
    linarith
  · intro r
    refine ⟨?_, ?_⟩
    · refine euclideanBall_subset_of_close hLb hm hfit ?_
      show PDE.vecEuclideanNorm (v0 - v0) ≤ 1 / 2
      rw [sub_self, hnorm0]; norm_num
    · exact euclideanBall_subset_of_close hLb hm hfit ((hdev r).trans hα1.le)
  · have phaseCenter_sub_eq_driftGap :
      phaseCenter ξ b (fun r => v0 + (α * tent L0 (max 0 (min L0 (r - σ)))) • ξ) σ (σ + L0) -
      phaseCenter ξ b (fun _ => v0) σ (σ + L0) = driftGap ξ v0 b L0 α := by
      have hA : Continuous fun r =>
          PDE.vecDot ξ (b (v0 + (α * tent L0 (max 0 (min L0 (r - σ)))) • ξ)) := by
        have h2 : Continuous fun r => tentPulse L0 (r - σ) := (continuous_tentPulse L0).comp (by fun_prop)
        have hp : Continuous fun r => v0 + (α * tentPulse L0 (r - σ)) • ξ := by fun_prop
        exact (continuous_vecDot_right ξ).comp (hb.continuous.comp hp)
      unfold phaseCenter
      rw [← intervalIntegral.integral_sub (hA.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) _ _)]
      unfold driftGap
      have := intervalIntegral.integral_comp_add_left
        (fun r : ℝ => PDE.vecDot ξ (b (v0 + (α * tent L0 (max 0 (min L0 (r - σ)))) • ξ))
          - PDE.vecDot ξ (b v0)) (a := 0) (b := L0) σ
      rw [add_zero] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      have := (show tentPulse L0 t = tent L0 t from by
          unfold tentPulse
          rw [min_eq_right ht.2, max_eq_right ht.1])
      simp only [tentPulse] at this
      simp [this]
    rw [phaseCenter_sub_eq_driftGap]
    exact hΔ

end

open scoped ENNReal

/-!
# Common marginal trimming

Two finite measures `E₁, E₂` on `Vec d × Vec d` whose sum is dominated by `M`, and whose
first marginals both dominate a measure `Θ`, can be *trimmed* to measures `F₁ ≤ E₁`, `F₂ ≤ E₂`
that have first marginal exactly `Θ` and still satisfy `F₁ + F₂ ≤ M`.  The trimming is the
weighted restriction `Fᵢ = Eᵢ.withDensity (gᵢ ∘ Prod.fst)`, where `gᵢ` is a measurable
Radon-Nikodym density of `Θ` with respect to the first marginal of `Eᵢ`.  It is not a
restriction to a set.  No integrability premise is needed: all measures are finite and the
densities are bounded by one almost everywhere.
-/

/-- One trimming step: a measure below the first marginal of a finite measure `E` is the
first marginal of a trimmed `F ≤ E`. -/
theorem exists_trimming_of_le_map_fst {d}
    (E : Measure (EvolutionAmbientState d)) [IsFiniteMeasure E]
    Θ (hΘ : Θ ≤ E.map Prod.fst) :
    ∃ g, Measurable g ∧ (∀ᵐ w ∂E.map Prod.fst, g w ≤ 1) ∧
      Θ = (E.map Prod.fst).withDensity g ∧
      (E.withDensity (g ∘ Prod.fst)).map Prod.fst = Θ ∧
      E.withDensity (g ∘ Prod.fst) ≤ E := by
  have : IsFiniteMeasure Θ := isFiniteMeasure_of_le _ hΘ
  have hle : ∀ᵐ w ∂E.map Prod.fst, Θ.rnDeriv (E.map Prod.fst) w ≤ 1 := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hΘ] with w hw using hw
  have hΘeq :=
    (Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hΘ)).symm
  have hmeas : Measurable (Θ.rnDeriv (E.map Prod.fst)) := Measure.measurable_rnDeriv _ _
  refine ⟨Θ.rnDeriv (E.map Prod.fst), hmeas, hle, hΘeq, ?_, ?_⟩
  · rw [show (E.withDensity (Θ.rnDeriv (Measure.map Prod.fst E) ∘ Prod.fst)).map Prod.fst = (E.map Prod.fst).withDensity (Θ.rnDeriv (Measure.map Prod.fst E)) from by
        ext A hA
        rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
          withDensity_apply _ hA, Measure.restrict_map measurable_fst hA,
          lintegral_map hmeas measurable_fst]
        rfl]
    exact hΘeq.symm
  · have hae :=
      ae_of_ae_map measurable_fst.aemeasurable hle
    calc E.withDensity (Θ.rnDeriv (E.map Prod.fst) ∘ Prod.fst)
        ≤ E.withDensity (fun _ => 1) := withDensity_mono hae
      _ = E := withDensity_one

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic

/-! # Integrating the source minorant and selecting common marginals -/

private theorem integrated_minorant {d} {D}
    {γ} K {s T} hsT
    R [IsFiniteMeasure R]
    a h (ha : 0 < a) (hmass : R.real univ = a)
    (ν : Measure (PDE.Vec d))
    (hminor : ∀ᵐ p ∂R, ENNReal.ofReal h • ν ≤
      (K.master (evolutionQueryOfState D γ s T hsT p)).map Prod.fst) :
    ENNReal.ofReal (a * h) • ν ≤ (continuedMeasure K hsT R).map Prod.fst := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_fst hA, continuedMeasure_apply K hsT R (measurable_fst hA)]
  have hmass' : R univ = ENNReal.ofReal a := by
    rw [← hmass]
    simp
  calc
    ENNReal.ofReal (a * h) * ν A =
        ∫⁻ _p, ENNReal.ofReal h * ν A ∂R := by
      rw [lintegral_const, hmass', ENNReal.ofReal_mul ha.le]
      ring
    _ ≤ _ := lintegral_mono_ae (by
      filter_upwards [hminor] with p hp
      simpa [Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_fst hA] using hp A)

/-- Integrating the source terminal minorant supplies two dominated portions
with exactly the same first marginal and the uniform source mass floor. -/
theorem continued_common_minorant_trimming d (hd : 1 ≤ d)
    lam Lam (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ h q0, 0 < h ∧ 0 < q0 ∧
      ∀ m Lb D B
        b, SourceSetting lam Lam m Lb D B b →
      ∀ v0 ρ T, v0 ∈ D → 0 < ρ →
        PDE.euclideanBall v0 (4 * ρ) ⊆ D →
      ∀ S
        K,
        RealizesTerminalEvolution (PDE.euclideanBall v0 (4 * ρ)) stationary
          (PDE.isOpen_euclideanBall v0 (4 * ρ)).measurableSet
          (zIndependentCoefficient B) b S K →
        HasParabolicMarginalBundle (PDE.euclideanBall v0 (4 * ρ)) stationary
          (PDE.isOpen_euclideanBall v0 (4 * ρ)).measurableSet
          (zIndependentCoefficient B) K →
        IsDomainMonotoneEvolution (PDE.euclideanBall v0 (4 * ρ)) stationary
          (zIndependentCoefficient B) b K →
      ∀ s a η, s = T - 4 * ρ ^ 2 →
      ∀ hsT, 0 < a → 0 < η → η < ρ →
      ∀ (R1 R2 : Measure (EvolutionState (PDE.euclideanBall v0 (4 * ρ)) stationary s)),
        IsFiniteMeasure R1 → IsFiniteMeasure R2 →
        R1.real univ = a → R2.real univ = a →
        (∀ᵐ p ∂R1, p.1.1 ∈ PDE.euclideanBall v0 η) →
        (∀ᵐ p ∂R2, p.1.1 ∈ PDE.euclideanBall v0 η) →
      ∀ E1 E2 M, IsFiniteMeasure M →
        (∀ A, MeasurableSet A → E1 A =
          ∫⁻ p, K.master (movingQuery s T hsT p.1.1 p.1.2 p.2.1) A ∂R1) →
        (∀ A, MeasurableSet A → E2 A =
          ∫⁻ p, K.master (movingQuery s T hsT p.1.1 p.1.2 p.2.1) A ∂R2) →
        E1 + E2 ≤ M →
      ∀ qlate,
        qlate.1 = (T - ρ ^ 2, T, v0) →
        let Θ := ENNReal.ofReal (a * h) •
          P K (PDE.isOpen_euclideanBall v0 (4 * ρ)).measurableSet qlate
        Θ ≤ E1.map Prod.fst ∧ Θ ≤ E2.map Prod.fst ∧ a * h * q0 ≤ Θ.real univ ∧
        ∃ F1 F2 : Measure (EvolutionAmbientState d),
          F1 ≤ E1 ∧ F2 ≤ E2 ∧ F1 + F2 ≤ M ∧
          F1.map Prod.fst = Θ ∧ F2.map Prod.fst = Θ := by
  obtain ⟨h, hh, hcomp⟩ := scaled_minorant_comparison d hd lam Lam hlam hlamLam
  obtain ⟨C, q0, _hC, _hq, hq0, hmass⟩ := minorant_mass_floor d hd lam Lam hlam hlamLam
  have hminor : ∀ m Lb D B b, SourceSetting lam Lam m Lb D B b → ∀ (v0 : PDE.Vec d) ρ T, v0 ∈ D → 0 < ρ → PDE.euclideanBall v0 (4 * ρ) ⊆ D → ∀ S K, RealizesTerminalEvolution (PDE.euclideanBall v0 (4 * ρ)) stationary (PDE.isOpen_euclideanBall v0 (4 * ρ)).measurableSet (zIndependentCoefficient B) b S K → HasParabolicMarginalBundle (PDE.euclideanBall v0 (4 * ρ)) stationary (PDE.isOpen_euclideanBall v0 (4 * ρ)).measurableSet (zIndependentCoefficient B) K → IsDomainMonotoneEvolution (PDE.euclideanBall v0 (4 * ρ)) stationary (zIndependentCoefficient B) b K → ∀ qearly qlate, qearly.1 = (T - 4 * ρ ^ 2, T, qearly.1.2.2) → qlate.1 = (T - ρ ^ 2, T, v0) → qearly.1.2.2 ∈ PDE.euclideanBall v0 ρ → ENNReal.ofReal h • P K (PDE.isOpen_euclideanBall v0 (4 * ρ)).measurableSet qlate ≤ P K (PDE.isOpen_euclideanBall v0 (4 * ρ)).measurableSet qearly ∧ ENNReal.ofReal q0 ≤ P K (PDE.isOpen_euclideanBall v0 (4 * ρ)).measurableSet qlate (PDE.euclideanBall v0 (4 * ρ)) := by
    intro m Lb D B b hset v0 ρ T hv0 hρ hsub S K hreal hpar hmono
      qearly qlate hqe hql hv
    have _ := And.intro hv0 (And.intro hsub (And.intro hreal hmono))
    exact ⟨hcomp B hset.1 v0 ρ T hρ K hpar qearly qlate hqe hql hv,
      hmass B hset.1 v0 ρ T (4 * ρ) hρ rfl K hpar qlate hql⟩
  refine ⟨h, q0, hh, hq0, ?_⟩
  intro m Lb D B b hsetting v0 ρ T hv0 hρ hsub S K hreal hpar hmono
    s a η hs hsT ha hη hηρ R1 R2 hf1 hf2 hmass1 hmass2 hsupport1 hsupport2
    E1 E2 M hfM hE1 hE2 hdom qlate hql
  let ν := P K (PDE.isOpen_euclideanBall v0 (4 * ρ)).measurableSet qlate
  let Θ := ENNReal.ofReal (a * h) • ν
  have hpoint (R : Measure (EvolutionState (PDE.euclideanBall v0 (4 * ρ)) stationary s))
      (hsupport : ∀ᵐ p ∂R, p.1.1 ∈ PDE.euclideanBall v0 η) :
      ∀ᵐ p ∂R, ENNReal.ofReal h • ν ≤
        (K.master (evolutionQueryOfState _ stationary s T hsT p)).map Prod.fst := by
    filter_upwards [hsupport] with p hp
    have hh' := (hminor m Lb D B b hsetting v0 ρ T hv0 hρ hsub S K hreal hpar
      hmono (scalarQuery s T hsT p.1.1 p.2.1) qlate
      (Prod.ext hs (Prod.ext rfl rfl)) hql
        (PDE.euclideanBall_mono hη.le hηρ.le hp)).1
    rw [show P K (PDE.isOpen_euclideanBall v0 (4 * ρ)).measurableSet (scalarQuery s T hsT p.1.1 p.2.1) = (K.master (evolutionQueryOfState (PDE.euclideanBall v0 (4 * ρ)) stationary s T hsT p)).map Prod.fst from by
        obtain ⟨Q, hfirst, _⟩ := hpar (fun _ _ _ _ => rfl)
        change Measure.map Subtype.val
          (parabolicMarginalKernel K ((PDE.isOpen_euclideanBall v0 (4 * ρ)).measurableSet) s T hsT ⟨p.1.1, p.2.1⟩) = _
        rw [hfirst s T hsT ⟨p.1.1, p.2.1⟩ p.1.2,
          K.map_fiberFirstMarginal_eq_firstMarginal]
        rfl] at hh'
    exact hh'
  have heq1 := eq_continuedMeasure_of_apply K hsT R1 hE1
  have heq2 := eq_continuedMeasure_of_apply K hsT R2 hE2
  have hmin1 : Θ ≤ E1.map Prod.fst := by
    rw [heq1]
    exact integrated_minorant K hsT R1 a h ha hmass1 ν (hpoint R1 hsupport1)
  have hmin2 : Θ ≤ E2.map Prod.fst := by
    rw [heq2]
    exact integrated_minorant K hsT R2 a h ha hmass2 ν (hpoint R2 hsupport2)
  have hfE1 : IsFiniteMeasure E1 := heq1.symm ▸ inferInstance
  have hfE2 : IsFiniteMeasure E2 := heq2.symm ▸ inferInstance
  have hνmass : q0 ≤ ν.real univ := by
    let p : EvolutionPosition (PDE.euclideanBall v0 (4 * ρ)) stationary s :=
      ⟨v0, by
        rw [movingDomain_stationary]
        simpa only [PDE.euclideanBall, PDE.euclideanSqDist, mem_ofPred_eq, sub_self,
          PDE.vecNormSq, PDE.vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
          using sq_pos_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hρ)⟩
    have hpρ : v0 ∈ PDE.euclideanBall v0 ρ := by
      simpa only [PDE.euclideanBall, PDE.euclideanSqDist, mem_ofPred_eq, sub_self,
        PDE.vecNormSq, PDE.vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
        using sq_pos_of_pos hρ
    have he := (hminor m Lb D B b hsetting v0 ρ T hv0 hρ hsub S K hreal hpar
      hmono (scalarQuery s T hsT v0 p.2) qlate
      (Prod.ext hs (Prod.ext rfl rfl)) hql hpρ).2
    have hfν : IsFiniteMeasure ν := inferInstance
    have h' := ENNReal.toReal_mono (measure_ne_top ν univ)
      (he.trans (measure_mono (subset_univ _)))
    simpa [ENNReal.toReal_ofReal hq0.le, measureReal_def] using h'
  have hfloor : a * h * q0 ≤ Θ.real univ := by
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (mul_pos ha hh).le]
    gcongr
  obtain ⟨g1, hg1, hgle1, hΘ1, hmap1, hF1⟩ := exists_trimming_of_le_map_fst E1 Θ hmin1
  obtain ⟨g2, hg2, hgle2, hΘ2, hmap2, hF2⟩ := exists_trimming_of_le_map_fst E2 Θ hmin2
  exact ⟨hmin1, hmin2, hfloor, E1.withDensity (g1 ∘ Prod.fst),
    E2.withDensity (g2 ∘ Prod.fst), hF1, hF2, (add_le_add hF1 hF2).trans hdom,
    hmap1, hmap2⟩

/-! # Recovering valid-fiber measures from supported ambient measures -/

/-- A supported ambient measure is exactly the pushforward of its valid-fiber comap. -/
theorem map_comap_evolutionState_eq {d} {D}
    {γ} (hD : MeasurableSet D) s
    μ
    (hsupport : μ (evolutionStateSet D γ s)ᶜ = 0) :
    Measure.map (Subtype.val : EvolutionState D γ s → EvolutionAmbientState d)
      (μ.comap Subtype.val) = μ := by
  rw [(MeasurableEmbedding.subtype_coe (measurableSet_evolutionStateSet hD s)).map_comap, Subtype.range_coe]
  apply Measure.restrict_eq_self_of_ae_mem
  exact ae_iff.mpr hsupport

/-! # Retained measures on the valid stationary continuation fiber -/

/-- Comap lifts an ambient retained ball measure to the larger valid source fiber,
preserving its measure, mass and smaller-ball support. -/
theorem retained_ball_comap_properties {d} v η r s
    (hη : 0 ≤ η) (hηr : η ≤ r)
    (μ : Measure (EvolutionAmbientState d)) [IsFiniteMeasure μ]
    (hsupport : μ (PDE.euclideanBall v η ×ˢ univ)ᶜ = 0) :
    let R := μ.comap (Subtype.val :
      EvolutionState (PDE.euclideanBall v r) stationary s → EvolutionAmbientState d)
    R.map Subtype.val = μ ∧ R.real univ = μ.real univ ∧
      (∀ᵐ p ∂R, p.1.1 ∈ PDE.euclideanBall v η) := by
  intro R
  have hs : μ (evolutionStateSet (PDE.euclideanBall v r) stationary s)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (fun x hx => ⟨by rw [movingDomain_stationary]; exact PDE.euclideanBall_mono hη hηr hx.1,
        mem_univ _⟩)) hsupport
  have hm := map_comap_evolutionState_eq (PDE.isOpen_euclideanBall v r).measurableSet s μ hs
  refine ⟨hm, by
      simpa [map_measureReal_apply_of_aemeasurable
        measurable_subtype_coe.aemeasurable MeasurableSet.univ,
        preimage_univ] using congrArg (·.real univ)
          (map_comap_evolutionState_eq (PDE.isOpen_euclideanBall v r).measurableSet s μ hs), ?_⟩
  have hae :=
    ae_iff.mpr hsupport
  rw [← hm] at hae
  exact (ae_of_ae_map measurable_subtype_coe.aemeasurable hae).mono (fun p hp => hp.1)

/-! # Local supplied evolutions from the authorized evolution statement -/

/-- The sole authorized evolution input constructs a local tube realization
with the structural clauses on the same constructed kernel. -/
theorem exists_unitBlock_evolution (hEvol : IterationEvolutionStatement)
    {d} (hd : 1 ≤ d) lam Lam m Lb
    D (B : CoefficientField d) b
    (hsetting : SourceSetting lam Lam m Lb D B b)
    Ω γ
    hΩ (hγ : IsContinuousPiecewiseC1 γ) :
    ∃ (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ),
      RealizesTerminalEvolution Ω γ (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
        (zIndependentCoefficient B) b S K ∧
      IsDomainMonotoneEvolution Ω γ (zIndependentCoefficient B) b K ∧
      HasParabolicMarginalBundle Ω γ (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
        (zIndependentCoefficient B) K ∧
      IsTranslationCovariantEvolution Ω γ
        (measurableSet_of_isAdmissibleEvolutionDomain hΩ) K := by
  obtain ⟨hBs, hBy, hBell⟩ := sectionTwoCoefficient_fullBounds lam Lam B hsetting.1
  obtain ⟨S, K, hclass, -, -, -, -, hint,
    -, -, -, -, hend, hcomp, hcov, hmono, hmargin⟩ :=
    hEvol d hd lam Lam m Lb hsetting.1.1 hsetting.1.2.1 hsetting.2.2.1
      hsetting.2.2.2.1 Ω γ (zIndependentCoefficient B) b hΩ hγ hBs hBy hBell
      hsetting.2.1 hsetting.2.2.2.2.1.1 hsetting.2.2.2.2.1.2
  exact ⟨S, K, ⟨hclass, hint, hend, hcomp⟩, hmono, hmargin,
    hcov (fun _ _ _ _ => rfl)⟩

/-! # The source unit-frequency block in case W -/

/-- The exact case-W unit-block conditions, conditional only on the authorized
terminal-evolution existence statement. -/
theorem unit_frequency_block_W (hEvol : IterationEvolutionStatement)
    d hd lam Lam hlam hlamLam :
    UnitBlockStatementW d hd lam Lam 1 1 hlam hlamLam zero_lt_one le_rfl := by
  obtain ⟨Cstar, hC, hcorr⟩ := corridors_retained_dominated d hd lam Lam hlam hlamLam
  obtain ⟨h, q0, hh, hq0, hcommon⟩ :=
    continued_common_minorant_trimming d hd lam Lam hlam hlamLam
  let δ0 := 3 / 4 * blockMass Cstar 1 1 * h * q0
  let δ := min δ0 (1 / 2)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have htime := (block_parameters Cstar h q0 1 1 hC hh hq0 zero_lt_one le_rfl).2.2.2.2.2.2.1
  refine ⟨blockTime 1 1, δ, htime, lt_min (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 4)
    (Real.exp_pos _)) hh) hq0) (by norm_num), hδ1, ?_⟩
  intro D B b hsetting hDW hD S K hreal hmono hpar hcov ξ hξ σ v hv hL ν hν
  subst D
  let ρ := blockRho 1
  let η := blockEta 1 1
  let s := σ + blockL0 1
  let T := σ + blockTime 1 1
  let Ω := PDE.euclideanBall v (4 * ρ)
  have hρ := blockRho_pos zero_lt_one
  have hη := blockEta_pos zero_lt_one zero_lt_one
  have hηρ : η < ρ := blockEta_lt_rho zero_lt_one
  have hστ : σ ≤ s := le_add_of_nonneg_right (blockL0_pos zero_lt_one).le
  have hsT : s ≤ T := by
    dsimp [s, T, blockTime]
    nlinarith only [sq_nonneg ρ]
  have hfit : PDE.euclideanBall v (blockOuter 1) ⊆ univ := subset_univ _
  obtain ⟨α, -, -, hpaths⟩ := exists_opposite_paths 1 1 σ zero_lt_one le_rfl
    univ b hsetting.2.1 hsetting.2.2.2.2.1 ξ v hξ hfit
  let γ1 : ℝ → PDE.Vec d := fun _ => v
  let γ2 := fun r =>
    v + (α * tent (blockL0 1) (max 0 (min (blockL0 1) (r - σ)))) • ξ
  obtain ⟨hγ1, hγ2, hstart1, hstart2, hend1, hend2,
    hspeed1, hspeed2, htube, hphase⟩ := hpaths
  change γ1 σ = v at hstart1
  change γ2 σ = v at hstart2
  have hadm : IsAdmissibleEvolutionDomain (PDE.euclideanBall (0 : PDE.Vec d) η) :=
    Or.inr (Or.inl ⟨0, η, hη, rfl⟩)
  have hΩadm : IsAdmissibleEvolutionDomain Ω :=
    Or.inr (Or.inl ⟨v, 4 * ρ, mul_pos (by norm_num) hρ, rfl⟩)
  obtain ⟨S1, K1, hreal1, -, hpar1, -⟩ :=
    exists_unitBlock_evolution hEvol hd lam Lam 1 1 univ B b hsetting _ γ1 hadm hγ1
  obtain ⟨S2, K2, hreal2, -, hpar2, -⟩ :=
    exists_unitBlock_evolution hEvol hd lam Lam 1 1 univ B b hsetting _ γ2 hadm hγ2
  obtain ⟨S0, K0, hreal0, hmono0, hpar0, -⟩ :=
    exists_unitBlock_evolution hEvol hd lam Lam 1 1 univ B b hsetting Ω stationary
      hΩadm (zeroCurve_piecewiseC1 d)
  have hv1 : v ∈ movingDomain (PDE.euclideanBall 0 η) γ1 σ := by
    rw [mem_movingDomain_euclideanBall_iff, hstart1]
    simp [add_zero, sub_self, PDE.vecNormSq, PDE.vecDot, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero]
    exact sq_pos_of_pos hη
  have hv2 : v ∈ movingDomain (PDE.euclideanBall 0 η) γ2 σ := by
    rw [mem_movingDomain_euclideanBall_iff, hstart2]
    simp [add_zero, sub_self, PDE.vecNormSq, PDE.vecDot, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero]
    exact sq_pos_of_pos hη
  let q1 := movingQuery σ s hστ v 0 hv1
  let q2 := movingQuery σ s hστ v 0 hv2
  let qD := movingQuery σ s hστ v 0 hv
  let qT := movingQuery σ T hL v 0 hv
  obtain ⟨-, -, -, -, hsupp1, hsupp2, hmass1, hmass2, hdom⟩ :=
    hcorr 1 1 σ univ B b hsetting S K hD hreal hmono γ1 γ2 v 0
      hγ1 hγ2 hstart1 hstart2 hend1 hend2 hspeed1 hspeed2
      (fun r => (htube r).1) (fun r => (htube r).2)
      S1 K1 S2 K2 hreal1 hreal2 hpar1 hpar2 q1 q2 qD rfl rfl rfl
  let μ1 := K1.master q1
  let μ2 := K2.master q2
  have hfμ1 : IsFiniteMeasure μ1 := ⟨(K1.mass_le_one q1).trans_lt ENNReal.one_lt_top⟩
  have hfμ2 : IsFiniteMeasure μ2 := ⟨(K2.mass_le_one q2).trans_lt ENNReal.one_lt_top⟩
  let N1 := ENNReal.ofReal (blockMass Cstar 1 1 / (2 * μ1.real univ)) • μ1
  let N2 := ENNReal.ofReal (blockMass Cstar 1 1 / (2 * μ2.real univ)) • μ2
  have hfN1 : IsFiniteMeasure N1 := by
    refine ⟨?_⟩
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ1 univ)
  have hfN2 : IsFiniteMeasure N2 := by
    refine ⟨?_⟩
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ2 univ)
  let R1 := N1.comap (Subtype.val : EvolutionState Ω stationary s → EvolutionAmbientState d)
  let R2 := N2.comap (Subtype.val : EvolutionState Ω stationary s → EvolutionAmbientState d)
  have hη4ρ : η ≤ 4 * ρ := by linarith
  obtain ⟨hR1, hmR1, hsupport1⟩ := retained_ball_comap_properties v η (4 * ρ) s
    hη.le hη4ρ N1 (by
      rw [Measure.smul_apply, hsupp1, smul_zero])
  obtain ⟨hR2, hmR2, hsupport2⟩ := retained_ball_comap_properties v η (4 * ρ) s
    hη.le hη4ρ N2 (by
      rw [Measure.smul_apply, hsupp2, smul_zero])
  have hfR1 : IsFiniteMeasure R1 := inferInstance
  have hfR2 : IsFiniteMeasure R2 := inferInstance
  let E1 := continuedMeasure K0 hsT R1
  let E2 := continuedMeasure K0 hsT R2
  have hE1 : ∀ A, MeasurableSet A → E1 A =
      ∫⁻ p, K0.master (movingQuery s T hsT p.1.1 p.1.2 p.2.1) A ∂R1 :=
    fun A ↦ continuedMeasure_apply K0 hsT R1
  have hE2 : ∀ A, MeasurableSet A → E2 A =
      ∫⁻ p, K0.master (movingQuery s T hsT p.1.1 p.1.2 p.2.1) A ∂R2 :=
    fun A ↦ continuedMeasure_apply K0 hsT R2
  let M := K.master qT
  have hfM : IsFiniteMeasure M := ⟨(K.mass_le_one qT).trans_lt ENNReal.one_lt_top⟩
  have hcontinued : E1 + E2 ≤ M := by
    apply continued_measures_dominated univ Ω hD (PDE.isOpen_euclideanBall v (4 * ρ)).measurableSet
      B b S K S0 K0 hreal hreal0 hmono hΩadm (subset_univ _) σ s T hστ hsT qD qT
      ⟨rfl, rfl⟩ rfl R1 R2 _ E1 E2 hE1 hE2
    rw [hR1, hR2]
    exact hdom
  have hvΩ : v ∈ movingDomain Ω stationary (T - ρ ^ 2) := by
    rw [movingDomain_stationary]
    change PDE.vecNormSq (v - v) < _
    simpa [sub_self, PDE.vecNormSq, PDE.vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero] using sq_pos_of_pos (mul_pos (by norm_num) hρ)
  let qlate := scalarQuery (T - ρ ^ 2) T (sub_le_self _ (sq_nonneg ρ)) v hvΩ
  obtain ⟨-, -, hfloor, F1, F2, hF1, hF2, hFsum, hmap1, hmap2⟩ :=
    hcommon 1 1 univ B b hsetting v ρ T (mem_univ _) hρ (subset_univ _)
      S0 K0 hreal0 hpar0 hmono0 s (blockMass Cstar 1 1 / 2) η (by dsimp [s, T, blockTime]; ring) hsT
        (div_pos (Real.exp_pos _) (by norm_num)) hη hηρ
      R1 R2 hfR1 hfR2 (hmR1.trans hmass1) (hmR2.trans hmass2) hsupport1 hsupport2
      E1 E2 M hfM hE1 hE2 hcontinued qlate rfl
  let Θ := ENNReal.ofReal (blockMass Cstar 1 1 / 2 * h) •
    P K0 (PDE.isOpen_euclideanBall v (4 * ρ)).measurableSet qlate
  have hfE1 : IsFiniteMeasure E1 := inferInstance
  have hfE2 : IsFiniteMeasure E2 := inferInstance
  have hfF1 := isFiniteMeasure_of_le _ hF1
  have hfF2 := isFiniteMeasure_of_le _ hF2
  obtain ⟨hΦ, -, -, hf1, hf2⟩ := block_continued_phase_error hd lam Lam 1 1 Cstar σ
    univ B b hsetting hC ξ v 0 hξ hfit γ1 γ2 hγ1 hγ2 hstart1 hstart2 hend1 hend2
    (fun r => (htube r).1) (fun r => (htube r).2) hphase
    S1 K1 S2 K2 S0 K0 hreal1 hreal2 hreal0 hpar1 hpar2 hpar0 q1 q2 rfl rfl
    R1 R2 hR1 hR2 hsT E1 E2 F1 F2 hE1 hE2 hF1 hF2
  have hmass : blockMass Cstar 1 1 * h * q0 / 2 ≤ Θ.real univ := by
    convert hfloor using 1
    ring
  have hphaseν : IsPhaseProjection (phaseCoordinate ξ 0) M ν := by
    intro A hA
    exact hν A hA
  have hcancel := (block_interior_cancellation ξ 0 M F1 F2 Θ (blockMass Cstar 1 1)
    h q0 _ _ (ENNReal.toReal_mono ENNReal.one_ne_top (K.mass_le_one qT)) hFsum hmap1 hmap2 hmass hΦ hf1 hf2 ν hphaseν).2
  exact hcancel.trans (sub_le_sub_left (min_le_left δ0 (1 / 2)) 1)

end HypoellipticAleksandrov.KineticAleksandrov.Decay
