/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Roots.CubeContinuation
public import DOZZ.ShiftEquations.Gluing.Coefficient
public import DOZZ.ShiftEquations.Shift.Wrappers

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology

/-!
# One representative with both shifts

The first structure shift (`structureConstant_first_shift_strip`) and the first-case dual structure
shift (`structureConstant_dual_shift_strip_first_case`, `η ≤ γ/4`) are separate existential
statements. Their functions agree with the structure constant on `(2η, Q)`, hence as germs on a
common strip. Cutting one of them off outside a thinner strip gives a single function, meromorphic
on the thinner strip, that satisfies both shifts along the codiscrete filter of `ℂ`
(`exists_joint_representative`).
-/

/-- The cut-off of `F` outside the strip `S_k`. -/
def cutoffStrip (k : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  if |z.im| < k then F z else 0

theorem cutoffStrip_of_lt {k : ℝ} {F : ℂ → ℂ} {z : ℂ} (hz : |z.im| < k) :
    cutoffStrip k F z = F z := by
  simp [cutoffStrip, hz]

theorem cutoffStrip_of_not_lt {k : ℝ} {F : ℂ → ℂ} {z : ℂ} (hz : ¬ |z.im| < k) :
    cutoffStrip k F z = 0 := by
  simp [cutoffStrip, hz]

theorem abs_im_add_ofReal (z : ℂ) (t : ℝ) : |(z + t).im| = |z.im| := by
  simp

/-- **Cut-off representatives.** A relation `F (z + t₁) = m z * F (z + t₂)` with real `t₁, t₂`,
holding near every point of `S_h`, holds along the codiscrete filter of `ℂ` for the cut-off of
`F` outside `S_{h/2}`. -/
theorem cutoff_relation_codiscrete {F m : ℂ → ℂ} {h : ℝ} (hh : 0 < h) (t₁ t₂ : ℝ)
    (hrel : ∀ w ∈ horizontalStrip h, ∀ᶠ z in 𝓝[≠] w, F (z + t₁) = m z * F (z + t₂)) :
    ∀ᶠ z in codiscrete ℂ,
      cutoffStrip (h / 2) F (z + t₁) = m z * cutoffStrip (h / 2) F (z + t₂) := by
  have hzero : ∀ z : ℂ, ¬ |z.im| < h / 2 →
      cutoffStrip (h / 2) F (z + t₁) = m z * cutoffStrip (h / 2) F (z + t₂) := fun z hz => by
    rw [cutoffStrip_of_not_lt (by rwa [abs_im_add_ofReal]),
      cutoffStrip_of_not_lt (by rwa [abs_im_add_ofReal]), mul_zero]
  rw [eventually_codiscrete_iff_forall_eventually_nhdsNE]
  intro x
  by_cases hx : |x.im| < h
  · filter_upwards [hrel x hx] with z hz
    by_cases hzk : |z.im| < h / 2
    · rw [cutoffStrip_of_lt (by rwa [abs_im_add_ofReal]),
        cutoffStrip_of_lt (by rwa [abs_im_add_ofReal])]
      exact hz
    · exact hzero z hzk
  · have hxo : h / 2 < |x.im| := by
      have := not_lt.mp hx
      linarith
    filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds hxo)] with z hz
    exact hzero z (not_lt.mpr (le_of_lt hz))

/-- The cut-off is meromorphic on the thinner strip. -/
theorem meromorphicOn_cutoffStrip {F : ℂ → ℂ} {h : ℝ} (hF : MeromorphicOn F (horizontalStrip h))
    {k : ℝ} (hk : k ≤ h) : MeromorphicOn (cutoffStrip k F) (horizontalStrip k) := by
  intro z hz
  have hz' := hz
  refine (hF z (lt_of_lt_of_le hz' hk)).congr ?_
  filter_upwards [nhdsWithin_le_nhds ((isOpen_horizontalStrip k).mem_nhds hz')] with w hw
  exact (cutoffStrip_of_lt hw).symm

/-- **The joint representative**: from a γ/2-shift function and a 2/γ-shift function, both equal to
the structure constant on `(2η, Q)`, one function meromorphic on a strip with both shifts along the
codiscrete filter of `ℂ`. -/
theorem exists_joint_representative {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) {γ μ η α₂ α₃ : ℝ} (hηQ : 2 * η < Q γ)
    (h51 : ∃ h : ℝ, 0 < h ∧ ∃ C : ℂ → ℂ, MeromorphicOn C {z | |z.im| < h} ∧
      (∀ α : ℝ, 2 * η < α → α < Q γ → C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
      ∀ᶠ z in codiscrete ℂ, C (z + γ / 2) =
        -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ * C (z - γ / 2))
    (hDualStripFirstCase : ∃ h : ℝ, 0 < h ∧ ∃ C : ℂ → ℂ, MeromorphicOn C {z | |z.im| < h} ∧
      (∀ α : ℝ, 2 * η < α → α < Q γ → C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
      ∀ᶠ z in codiscrete ℂ, C (z + 2 / γ) =
        -(1 / (Real.pi * dualMu γ μ)) * shiftCoeffA γ (2 / γ) z α₂ α₃ *
          C (z - 2 / γ)) :
    ∃ h : ℝ, 0 < h ∧ ∃ C : ℂ → ℂ, MeromorphicOn C (horizontalStrip h) ∧
      (∀ α : ℝ, 2 * η < α → α < Q γ → C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
      (∀ᶠ z in codiscrete ℂ, C (z + γ / 2) =
        -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ * C (z - γ / 2)) ∧
      ∀ᶠ z in codiscrete ℂ, C (z + 2 / γ) =
        -(1 / (Real.pi * dualMu γ μ)) * shiftCoeffA γ (2 / γ) z α₂ α₃ *
          C (z - 2 / γ) := by
  obtain ⟨h₁, hh₁, C₁, hC₁m, hC₁v, hC₁s⟩ := h51
  obtain ⟨h₂, hh₂, C₂, hC₂m, hC₂v, hC₂s⟩ := hDualStripFirstCase
  set h := min h₁ h₂ with hhdef
  have hh : 0 < h := lt_min hh₁ hh₂
  have hC₁m' : MeromorphicOn C₁ (horizontalStrip h) := fun z hz =>
    hC₁m z (show |z.im| < h₁ from lt_of_lt_of_le (show |z.im| < h from hz) (min_le_left _ _))
  have hC₂m' : MeromorphicOn C₂ (horizontalStrip h) := fun z hz =>
    hC₂m z (show |z.im| < h₂ from lt_of_lt_of_le (show |z.im| < h from hz) (min_le_right _ _))
  -- the two functions have the same germs on the strip
  set x₀ : ℝ := (2 * η + Q γ) / 2 with hx₀
  have hx₀1 : 2 * η < x₀ := by linarith
  have hx₀2 : x₀ < Q γ := by linarith
  have hx₀S : (x₀ : ℂ) ∈ horizontalStrip h := by
    change _ < h
    simpa using hh
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] x₀, C₁ t = C₂ t :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem (Ioo_mem_nhds hx₀1 hx₀2)
      fun t ht => (hC₁v t ht.1 ht.2).trans (hC₂v t ht.1 ht.2).symm)
  have hgerm : ∀ w ∈ horizontalStrip h, C₁ =ᶠ[𝓝[≠] w] C₂ := fun w hw =>
    ShiftGluing.meromorphicOn_eventuallyEq_of_frequently hC₁m' hC₂m'
      (isPreconnected_horizontalStrip h) hx₀S hw
      ((tendsto_ofReal_nhdsNE_slice x₀).frequently hev.frequently)
  -- the first shift near every point, in translation form
  have hfirst : ∀ w ∈ horizontalStrip h, ∀ᶠ z in 𝓝[≠] w,
      C₁ (z + ((γ / 2 : ℝ) : ℂ)) = (-(1 / (Real.pi * μ)) *
        shiftCoeffA γ (γ / 2) z (α₂ : ℂ) (α₃ : ℂ)) * C₁ (z + ((-(γ / 2) : ℝ) : ℂ)) :=
    fun w _ => ((eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hC₁s) w).mono
      fun z hz => by
        conv_lhs => rhs; equals z + γ / 2 => push_cast; ring
        conv_rhs => arg 2; arg 1; equals z - γ / 2 => push_cast; ring
        exact hz
  -- the dual shift near every point, transported from the second function
  have hdual : ∀ w ∈ horizontalStrip h, ∀ᶠ z in 𝓝[≠] w,
      C₁ (z + ((2 / γ : ℝ) : ℂ)) = (-(1 / (Real.pi * dualMu γ μ)) *
        shiftCoeffA γ (2 / γ) z (α₂ : ℂ) (α₃ : ℂ)) * C₁ (z + ((-(2 / γ)) : ℝ)) := by
    intro w hw
    have hm := ShiftGluing.eventually_comp_add (z := w) ((-(2 / γ) : ℝ) : ℂ)
      (hgerm _ (add_ofReal_mem_horizontalStrip_glue hw (-(2 / γ))))
    filter_upwards [(ShiftGluing.eventually_comp_add (z := w) ((2 / γ : ℝ) : ℂ)
      (hgerm _ (add_ofReal_mem_horizontalStrip_glue hw (2 / γ)))), hm, (eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hC₂s) w]
      with z h1 h2 h3
    rw [h1, h2]
    conv_lhs => rhs; equals z + 2 / γ => push_cast; ring
    conv_rhs => arg 2; arg 1; equals z - 2 / γ => push_cast; ring
    exact h3
  refine ⟨h / 2, half_pos hh, cutoffStrip (h / 2) C₁,
    meromorphicOn_cutoffStrip hC₁m' (half_le_self hh.le), fun α h1 h2 => ?_, ?_, ?_⟩
  · rw [cutoffStrip_of_lt (by simpa using half_pos hh)]
    exact hC₁v α h1 h2
  · refine (cutoff_relation_codiscrete hh (γ / 2) (-(γ / 2)) hfirst).mono fun z hz => ?_
    conv_lhs => arg 3; equals z + (γ / 2 : ℝ) => push_cast; ring
    convert hz using 3
    push_cast; ring
  · refine (cutoff_relation_codiscrete hh (2 / γ) (-(2 / γ)) hdual).mono fun z hz => ?_
    conv_lhs => arg 3; equals z + (2 / γ : ℝ) => push_cast; ring
    convert hz using 3
    push_cast; ring

/-!
# The quotient is constant on each slice

For fixed `α₂, α₃` near `Q`, a joint representative `C` of `α₁ ↦ C(α₁, α₂, α₃)` with both shifts
gives, through the removable-periodic quotient
(`structureConstant_DOZZ_quotient_removable_periodic`), a factor `Ψ` with periods `γ` and `4/γ` and
`Ψ D = C` off a discrete set. Since `γ²` is irrational the periods are dense, so `Ψ` is a constant
`c`, and `C(t, α₂, α₃) = c D(t, α₂, α₃)` near every point of `(2η, Q)`.
-/

/-- **The quotient is constant on a slice.** -/
theorem slice_constant_of_joint {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) {γ μ η α₂ α₃ : ℝ} {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hγirr : Irrational (γ ^ 2)) (hμ : 0 < μ) (hη : 0 < η ∧ Q γ - 2 * η > γ)
    (hα₂ : Q γ - η < α₂ ∧ α₂ < Q γ) (hα₃ : Q γ - η < α₃ ∧ α₃ < Q γ) (hU : IsUpsilon γ U)
    (hjoint : ∃ h : ℝ, 0 < h ∧ ∃ C : ℂ → ℂ, MeromorphicOn C (horizontalStrip h) ∧
      (∀ α : ℝ, 2 * η < α → α < Q γ → C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
      (∀ᶠ z in codiscrete ℂ, C (z + γ / 2) =
        -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ * C (z - γ / 2)) ∧
      ∀ᶠ z in codiscrete ℂ, C (z + 2 / γ) =
        -(1 / (Real.pi * dualMu γ μ)) * shiftCoeffA γ (2 / γ) z α₂ α₃ *
          C (z - 2 / γ)) :
    ∃ c : ℂ, ∀ x : ℝ, 2 * η < x → x < Q γ → ∀ᶠ t : ℝ in 𝓝[≠] x,
      (structureConstant P M γ μ t α₂ α₃ : ℂ) = c * dozzFormula γ μ U t α₂ α₃ := by
  /- The two periods `γ` and `4/γ` are incommensurable when `γ²` is irrational. -/
  have periods_irrational : ∀ q : ℚ, γ / (4 / γ) ≠ q := by
    intro q hq
    apply hγirr
    refine ⟨4 * q, ?_⟩
    have h : γ / (4 / γ) = γ ^ 2 / 4 := by field_simp
    rw [h] at hq
    push_cast
    linarith
  obtain ⟨h, hh, C, hCm, hCv, hfirst, hdual⟩ := hjoint
  obtain ⟨Ψ, hΨd, hΨD, hΨper⟩ := structureConstant_DOZZ_quotient_removable_periodic γ μ η U
    α₂ α₃ h hh hγ hγ2 hγirr hμ hη hα₂ hα₃ hU C hCm hfirst hdual
  have hSo := isOpen_horizontalStrip h
  obtain ⟨c, hc, -⟩ := meromorphicOn_strip_constant_of_dense_periods h hh Ψ (fun z hz =>
    (hΨd.analyticAt (hSo.mem_nhds hz)).meromorphicAt) γ _ hγ
    (by positivity) (periods_irrational) (fun z hz => eventually_nhdsWithin_of_eventually_nhds
      (eventually_of_mem (hSo.mem_nhds hz) fun w hw => (hΨper w hw).1)) (fun z hz => eventually_nhdsWithin_of_eventually_nhds
      (eventually_of_mem (hSo.mem_nhds hz) fun w hw => by
        have := (hΨper w hw).2
        push_cast
        exact this))
  refine ⟨c, fun x hx1 hx2 => ?_⟩
  have hxS : (x : ℂ) ∈ horizontalStrip h := by
    change _ < h
    simpa using hh
  filter_upwards [((tendsto_ofReal_nhdsNE_slice x).eventually (((eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hΨD) x).and (nhdsWithin_le_nhds (hSo.mem_nhds hxS)))), (eventually_nhdsWithin_of_eventually_nhds (eventually_of_mem (Ioo_mem_nhds hx1 hx2)
    fun t ht => ht))] with t ht hIt
  rw [← hCv t hIt.1 hIt.2, ← ht.1, (fun z hz =>
    tendsto_nhds_unique
      ((hΨd.differentiableAt (hSo.mem_nhds hz)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hc z hz).symm)) _ ht.2]

/-!
# The zero-mode limit of the DOZZ formula

As `α₁ → 2Q - α₂ - α₃` (so `s = (Σαᵢ - 2Q)/γ → 0`), the product `μ^s Γ(s)⁻¹ D(α₁, α₂, α₃)`
converges to `2/γ`: the simple zero of `Υ` at `0` in the denominator cancels the simple pole of
`Γ(s)`, the reflection `Υ(Q - x) = Υ(x)` cancels the remaining charge factors, and the
exponentials `μ^s B^(-s)` and `Γ(s + 1)⁻¹` tend to `1`.

The proof splits into four elementary limits (`cpow` at exponent `0`, `Γ` at `1`, the slope of
the entire function `Υ` at its zero `0`, and the ratio of the six non-singular `Υ`-values), a
pure-algebra rewrite of the product on the punctured neighbourhood, and the assembly.
-/

/-- **The rewrite as pure algebra.** With `Γ(s + 1) = s Γ(s)`, `Υ(w) = w q` and `w = g s / 2`,
the product `m Γ(s)⁻¹ · (b D₀ u₁ u₂ u₃ / (v₀ v₁ v₂ v₃))` equals
`(m b) Γ(s + 1)⁻¹ (2 / g) (D₀ / q) (u₁ u₂ u₃ / (v₁ v₂ v₃))`. No nonvanishing hypotheses are
needed: only the distributivity of `⁻¹` over products. -/
theorem zeroMode_algebra {m b G G₁ s g D₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ w q : ℂ}
    (hG : G₁ = s * G) (hv : v₀ = w * q) (hw : w = g * s / 2) :
    m / G * (b * (D₀ * u₁ * u₂ * u₃) / (v₀ * v₁ * v₂ * v₃)) =
      m * b * G₁⁻¹ * (2 / g) * (D₀ / q) * (u₁ * u₂ * u₃ / (v₁ * v₂ * v₃)) := by
  subst hG hv hw
  ring

/-- A complex power with fixed nonzero base tends to `1` as the exponent tends to `0`. -/
theorem zeroMode_tendsto_cpow {ι : Type*} {l : Filter ι} {a : ℂ} (ha : a ≠ 0) {s : ι → ℂ}
    (hs : Tendsto s l (𝓝 0)) : Tendsto (a ^ s ·) l (𝓝 1) := by
  simpa [Function.comp_def] using (continuousAt_const_cpow ha).tendsto.comp hs

/-- The slope limit along the shifted variable `w = (t - t₀) / 2`, as `t → t₀` with `t ≠ t₀`. -/
theorem zeroMode_tendsto_slope_comp {U : ℂ → ℂ} (hU : Differentiable ℂ U) (h0 : U 0 = 0)
    (t₀ : ℝ) :
    Tendsto (fun t : ℝ => U (((t - t₀) / 2 : ℝ) : ℂ) / (((t - t₀) / 2 : ℝ) : ℂ))
      (𝓝[≠] t₀) (𝓝 (deriv U 0)) := by
  /- The slope of an entire function vanishing at `0`: `U(x) / x → U'(0)` along real `x → 0`. -/
  have zeroMode_tendsto_slope : Tendsto (fun x : ℝ => U x / x) (𝓝[≠] 0) (𝓝 (deriv U 0)) := by
    refine (HasDerivAt.comp_ofReal (DifferentiableAt.hasDerivAt (hU 0))).tendsto_slope_zero.congr (fun x => ?_)
    simp [h0, Complex.real_smul, div_eq_inv_mul]
  refine (zeroMode_tendsto_slope).comp ?_
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hc : Continuous (fun t => (t - t₀) / 2) := by fun_prop
    have h := hc.tendsto t₀
    rw [sub_self, zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using sub_ne_zero.mpr ht

/-- `Υ` does not vanish at a real point of the open strip `0 < x < Q`. -/
theorem zeroMode_ne_zero {γ : ℝ} {U : ℂ → ℂ} (hU : IsUpsilon γ U) {x : ℝ} (hx : 0 < x)
    (hx' : x < Q γ) : U x ≠ 0 := by
  exact hU.2 (x : ℂ) (hx) (hx') ▸ Complex.exp_ne_zero _

/-- **The product on the punctured neighbourhood.** For `t ≠ t₀` (so `s = sExp ≠ 0`),
`μ^s Γ(s)⁻¹ D(t, α₂, α₃)` factors as `(μ^s B^(-s)) Γ(s + 1)⁻¹ (2/γ) (Υ'(0) / q) · bracket`,
where `q = Υ(w) / w` with `w = (t - t₀) / 2`. -/
theorem zeroMode_formula_eq {γ μ : ℝ} {U : ℂ → ℂ} (hγ : 0 < γ) {α₂ α₃ t t₀ : ℝ}
    (ht₀ : t₀ + α₂ + α₃ = 2 * Q γ) (ht : t ≠ t₀) :
    (μ ^ (sExp γ t α₂ α₃ : ℂ) / Complex.Gamma (sExp γ t α₂ α₃)) *
        dozzFormula γ μ U t α₂ α₃ =
      ((μ : ℂ) ^ (sExp γ t α₂ α₃ : ℂ) *
          ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) ^ (-(sExp γ t α₂ α₃ : ℂ))) *
        (Complex.Gamma ((sExp γ t α₂ α₃ : ℂ) + 1))⁻¹ * (2 / (γ : ℂ)) *
        (deriv U 0 / (U (((t - t₀) / 2 : ℝ) : ℂ) / (((t - t₀) / 2 : ℝ) : ℂ))) *
        (U t * U α₂ * U α₃ / (U ((t + α₂ + α₃) / 2 - t) *
          U ((t + α₂ + α₃) / 2 - α₂) * U ((t + α₂ + α₃) / 2 - α₃))) := by
  have hγc := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hQ : (2 * (Q γ : ℂ)) = (t₀ : ℂ) + α₂ + α₃ := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) ht₀
    push_cast at h
    exact h.symm
  have hs : sExp γ t α₂ α₃ = (t - t₀) / γ := by
    unfold sExp
    congr 1
    linarith
  have hwne :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr ht) two_ne_zero)
  have hexp : (2 * (Q γ : ℂ) - (t + α₂ + α₃)) / γ = -sExp γ t α₂ α₃ := by
    rw [hs]
    push_cast
    rw [hQ]
    ring
  have hw : (((t - t₀) / 2 : ℝ) : ℂ) = γ * sExp γ t α₂ α₃ / 2 := by
    rw [hs]
    push_cast
    field_simp
  have hG := Complex.Gamma_add_one _ (hs ▸ Complex.ofReal_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr ht) hγ.ne'))
  unfold dozzFormula
  refine hexp ▸ zeroMode_algebra hG ?_ hw
  rw [mul_div_cancel₀ _ hwne]
  congr 1
  push_cast
  rw [hQ]
  ring

/-- The zero-mode limit with the critical value presented as a free `t₀` satisfying
`t₀ + α₂ + α₃ = 2Q`. -/
theorem zeroMode_limit_aux {γ μ : ℝ} {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hU : IsUpsilon γ U) {α₂ α₃ t₀ : ℝ} (ht₀ : t₀ + α₂ + α₃ = 2 * Q γ) (h₁ : 0 < t₀)
    (h₁' : t₀ < Q γ) (h₂ : 0 < α₂) (h₂' : α₂ < Q γ) (h₃ : 0 < α₃) (h₃' : α₃ < Q γ) :
    Tendsto (fun t => ((μ : ℂ) ^ (sExp γ t α₂ α₃ : ℂ) / Complex.Gamma (sExp γ t α₂ α₃)) *
        dozzFormula γ μ U t α₂ α₃) (𝓝[≠] t₀) (𝓝 (2 / γ)) := by
  /- **The bracket of non-singular `Υ`-values tends to `1`.** At `t = t₀` (where
`t₀ + α₂ + α₃ = 2Q`) the half-sum is `Q`, so the denominator is `Υ(Q - t₀) Υ(Q - α₂) Υ(Q - α₃)
= Υ(t₀) Υ(α₂) Υ(α₃)` by reflection, which equals the (nonzero) numerator. -/
  have zeroMode_bracket_limit :
      Tendsto (fun t : ℝ => U t * U α₂ * U α₃ /
        (U (((t : ℂ) + α₂ + α₃) / 2 - t) * U ((t + α₂ + α₃) / 2 - α₂) *
          U ((t + α₂ + α₃) / 2 - α₃))) (𝓝[≠] t₀) (𝓝 1) := by
    have hUc := hU.1.continuous
    have hhalf : ((t₀ : ℂ) + α₂ + α₃) / 2 = Q γ := by
      conv_lhs => lhs; equals ((t₀ + α₂ + α₃ : ℝ) : ℂ) => push_cast; ring
      rw [ht₀]
      push_cast
      ring
    have hN : Continuous (fun t : ℝ => U t * U α₂ * U α₃) := by fun_prop
    have hD : Continuous (fun t : ℝ => U (((t : ℂ) + α₂ + α₃) / 2 - t) *
        U (((t : ℂ) + α₂ + α₃) / 2 - α₂) * U (((t : ℂ) + α₂ + α₃) / 2 - α₃)) := by fun_prop
    have hDt₀ : U (((t₀ : ℂ) + α₂ + α₃) / 2 - t₀) * U (((t₀ : ℂ) + α₂ + α₃) / 2 - α₂) *
        U (((t₀ : ℂ) + α₂ + α₃) / 2 - α₃) = U t₀ * U α₂ * U α₃ := by
      rw [hhalf, IsUpsilon.reflect hγ hγ2 hU, IsUpsilon.reflect hγ hγ2 hU,
        IsUpsilon.reflect hγ hγ2 hU]
    have hne :=
      mul_ne_zero (mul_ne_zero (zeroMode_ne_zero hU h₁ h₁') (zeroMode_ne_zero hU h₂ h₂'))
        (zeroMode_ne_zero hU h₃ h₃')
    have hlim := (hN.tendsto t₀).div (hD.tendsto t₀) (hDt₀ ▸ hne)
    rw [hDt₀, div_self hne] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  have hμc := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hBc : ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (mul_pos (dozzBase_pos hγ hγ2 hμ) (Real.rpow_pos_of_pos (by positivity) _)).ne'
  /- `Υ'(0) = Υ(γ / 2) ≠ 0`, since `γ / 2` lies in the open strip. -/
  have hD : deriv U 0 ≠ 0 := by
    rw [IsUpsilon.deriv_zero hγ hγ2 hU]
    have h2 : 0 < 2 / γ := by positivity
    simpa using zeroMode_ne_zero hU (x := γ / 2) (by positivity) (by unfold Q; linarith)
  have hs : Tendsto (fun t => (sExp γ t α₂ α₃ : ℂ)) (𝓝[≠] t₀) (𝓝 0) := by
    have hc : Continuous (fun t => (sExp γ t α₂ α₃ : ℂ)) := by
      unfold sExp
      fun_prop
    have h := hc.tendsto t₀
    rw [show sExp γ t₀ α₂ α₃ = 0 by
      unfold sExp
      simp [ht₀], Complex.ofReal_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hmain := (((((zeroMode_tendsto_cpow hμc hs).mul (zeroMode_tendsto_cpow hBc (by simpa using hs.neg))).mul (by
      have h2 := Complex.continuousAt_Gamma_one.tendsto.comp (by simpa using hs.add_const 1)
      rw [Complex.Gamma_one] at h2
      simpa using h2.inv₀ one_ne_zero)).mul (tendsto_const_nhds (x := (2 / (γ : ℂ))))).mul
    ((tendsto_const_nhds (x := deriv U 0)).div (zeroMode_tendsto_slope_comp hU.1 (by
        rw [IsUpsilon.eq_zero_iff hγ hγ2 hU]
        exact ⟨0, 0, Or.inl (by simp)⟩) t₀) hD)).mul (zeroMode_bracket_limit)
  rw [div_self hD] at hmain
  simp only [one_mul, mul_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (zeroMode_formula_eq hγ ht₀ ht).symm

/-!
# Calibration of the slice constant at the zero mode

Fix `α₂, α₃` near `Q` and suppose `C(t, α₂, α₃) = c D(t, α₂, α₃)` near every point of `(2η, Q)`.
Along the line `z ↦ (z, α₂, α₃)` the holomorphic extension `C̄ₕ` of the unit-volume structure
constant (`unitVolumeStructureConstant_holomorphic_near_extended_domain`) and `c` times the
normalized companion `μ^s Γ(s)⁻¹ D` agree near `(2η, Q)`, hence on the connected component through
the real interval `(|α₂ - α₃|, Q)`. That interval contains the zero mode `α₁⁰ = 2Q - α₂ - α₃`
(`s = 0`), where `C̄ = (2/γ) E[ρ⁰] = 2/γ` and the normalized companion tends to `2/γ`. Hence `c = 1`
and `C̄ = μ^s Γ(s)⁻¹ D` on the slice.
-/

/-- The charge line `z ↦ (z, v, w)`. -/
def tripleFirst (v w : ℂ) (z : ℂ) : Fin 3 → ℂ := ![z, v, w]

theorem differentiable_tripleFirst (v w : ℂ) : Differentiable ℂ (tripleFirst v w) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact differentiable_id
  · exact differentiable_const _
  · exact differentiable_const _

theorem tripleFirst_ofReal (t v w : ℝ) :
    tripleFirst v w t = complexifyNCharges ![t, v, w] := by
  funext i
  fin_cases i <;> simp [tripleFirst, complexifyNCharges]

/-- **The unit-volume structure constant at the zero mode** is `2/γ`. -/
theorem unitVolumeStructureConstant_zeroMode {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : Ω → Measure ℂ) {γ α₁ α₂ α₃ : ℝ}
    (hs : sExp γ α₁ α₂ α₃ = 0) : unitVolumeStructureConstant P M γ α₁ α₂ α₃ = 2 / γ := by
  simp [unitVolumeStructureConstant, hs, neg_zero]

/-- The structure constant is `μ^{-s} Γ(s) C̄`. -/
theorem structureConstant_eq_mul_unitVolume {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) (γ μ α₁ α₂ α₃ : ℝ) :
    structureConstant P M γ μ α₁ α₂ α₃ =
      μ ^ (-sExp γ α₁ α₂ α₃) * Real.Gamma (sExp γ α₁ α₂ α₃) *
        unitVolumeStructureConstant P M γ α₁ α₂ α₃ := by
  unfold structureConstant unitVolumeStructureConstant
  ring

/-- For `s > 0`, `C̄ = μ^s Γ(s)⁻¹ C` as complex numbers. -/
theorem unitVolume_eq_normalized {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) {γ μ α₁ α₂ α₃ : ℝ} (hμ : 0 < μ) (hs : 0 < sExp γ α₁ α₂ α₃) :
    (unitVolumeStructureConstant P M γ α₁ α₂ α₃ : ℂ) =
      ((μ : ℂ) ^ (sExp γ α₁ α₂ α₃ : ℂ) / Complex.Gamma (sExp γ α₁ α₂ α₃)) *
        (structureConstant P M γ μ α₁ α₂ α₃ : ℂ) := by
  have hΓ := (Real.Gamma_pos_of_pos hs).ne'
  have hμs : μ ^ sExp γ α₁ α₂ α₃ * μ ^ (-sExp γ α₁ α₂ α₃) = 1 := by
    rw [← Real.rpow_add hμ, add_neg_cancel, Real.rpow_zero]
  conv_lhs => arg 1; equals μ ^ sExp γ α₁ α₂ α₃ / Real.Gamma (sExp γ α₁ α₂ α₃) *
    structureConstant P M γ μ α₁ α₂ α₃ =>
    rw [structureConstant_eq_mul_unitVolume]
    trans (μ ^ sExp γ α₁ α₂ α₃ * μ ^ (-sExp γ α₁ α₂ α₃)) *
      (Real.Gamma (sExp γ α₁ α₂ α₃) / Real.Gamma (sExp γ α₁ α₂ α₃)) *
        unitVolumeStructureConstant P M γ α₁ α₂ α₃
    · grind
    ring
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_cpow hμ.le,
    Complex.Gamma_ofReal]

/-- The slice `(t, α₂, α₃)` lies in the extended domain for `|α₂ - α₃| < t < Q`. -/
theorem extendedSeiberg3_slice {γ η α₂ α₃ t : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hη : 0 < η ∧ Q γ - 2 * η > γ) (hα₂ : Q γ - η < α₂ ∧ α₂ < Q γ)
    (hα₃ : Q γ - η < α₃ ∧ α₃ < Q γ) (ht₁ : max (α₂ - α₃) (α₃ - α₂) < t) (ht₂ : t < Q γ) :
    ExtendedSeiberg3 γ t α₂ α₃ := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγh : γ / 2 < 2 / γ := by
    rw [div_lt_div_iff₀ (by norm_num) hγ]
    nlinarith
  have h42 : 4 / γ = 2 * (2 / γ) := by ring
  have hm1 := le_max_left (α₂ - α₃) (α₃ - α₂)
  have hm2 := le_max_right (α₂ - α₃) (α₃ - α₂)
  refine extendedSeiberg3_of_lt hγ ht₂ hα₂.2 hα₃.2 ?_ ?_ ?_ ?_ <;> linarith [hη.1, hη.2]

/-- **The calibrated slice identity.** If the structure constant is `c` times the DOZZ formula
near every point of `(2η, Q)` on the slice `(·, α₂, α₃)`, then the unit-volume structure constant
equals the normalized companion `μ^s Γ(s)⁻¹ D` at every point of that interval (and `c = 1`). -/
theorem slice_identity_calibrated {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (M : Ω → Measure ℂ) {γ μ η α₂ α₃ : ℝ} {U : ℂ → ℂ} (hγ : 0 < γ)
    (hγ2 : γ < 2) (hμ : 0 < μ) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hU : IsUpsilon γ U) (hη : 0 < η ∧ Q γ - 2 * η > γ) (hα₂ : Q γ - η < α₂ ∧ α₂ < Q γ)
    (hα₃ : Q γ - η < α₃ ∧ α₃ < Q γ) {c : ℂ}
    (hslice : ∀ x : ℝ, 2 * η < x → x < Q γ → ∀ᶠ t : ℝ in 𝓝[≠] x,
      (structureConstant P M γ μ t α₂ α₃ : ℂ) = c * dozzFormula γ μ U t α₂ α₃) :
    ∀ α₁ : ℝ, 2 * η < α₁ → α₁ < Q γ →
      (unitVolumeStructureConstant P M γ α₁ α₂ α₃ : ℂ) =
        ((μ : ℂ) ^ (sExp γ α₁ α₂ α₃ : ℂ) / Complex.Gamma (sExp γ α₁ α₂ α₃)) *
          dozzFormula γ μ U α₁ α₂ α₃ := by
  have : IsProbabilityMeasure P := hX.1
  obtain ⟨hη0, hηQ⟩ := hη
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hQη : 2 * η < Q γ := by linarith
  -- the holomorphic extension along the line `z ↦ (z, α₂, α₃)`
  obtain ⟨V₃, hV₃, hV₃mem, f₃, hf₃, hf₃eq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM
  set L₀ : ℝ := max (α₂ - α₃) (α₃ - α₂) with hL₀
  have hL₀η : L₀ < 2 * η := by
    have : L₀ < η := max_lt (by linarith) (by linarith)
    linarith
  have hES : ∀ t : ℝ, L₀ < t → t < Q γ → ExtendedSeiberg3 γ t α₂ α₃ := fun t => extendedSeiberg3_slice hγ hγ2 ⟨hη0, hηQ⟩ hα₂ hα₃
  set ℓ := tripleFirst α₂ α₃ with hℓ
  set D₀ : Set ℂ := ℓ ⁻¹' V₃ with hD₀
  have hD₀o : IsOpen D₀ := hV₃.preimage (differentiable_tripleFirst _ _).continuous
  have hD₀mem : ∀ t : ℝ, L₀ < t → t < Q γ → (t : ℂ) ∈ D₀ := fun t h1 h2 => by
    change tripleFirst α₂ α₃ t ∈ V₃
    rw [tripleFirst_ofReal]
    exact hV₃mem _ (hES t h1 h2)
  set g : ℂ → ℂ := fun z => f₃ (ℓ z) with hg
  have hgval : ∀ t : ℝ, L₀ < t → t < Q γ →
      g t = (unitVolumeStructureConstant P M γ t α₂ α₃ : ℂ) := fun t h1 h2 => by
    change f₃ (tripleFirst α₂ α₃ t) = _
    rw [tripleFirst_ofReal]
    exact hf₃eq _ (hES t h1 h2)
  have hgd : DifferentiableOn ℂ g D₀ :=
    hf₃.comp (differentiable_tripleFirst _ _).differentiableOn fun _ hz => hz
  have hgan : ∀ z ∈ D₀, AnalyticAt ℂ g z := fun z hz => hgd.analyticAt (hD₀o.mem_nhds hz)
  -- the normalized companion along the same line
  set A : Fin 3 → ℂ → ℂ := ![id, fun _ => α₂, fun _ => α₃] with hA
  have hAd : ∀ i, Differentiable ℂ (A i) := by
    intro i
    fin_cases i
    · exact differentiable_id
    · exact differentiable_const _
    · exact differentiable_const _
  set N : ℂ → ℂ := fun z => (μ ^ ((A 0 z + A 1 z + A 2 z - 2 * Q γ) / γ) /
      Complex.Gamma ((A 0 z + A 1 z + A 2 z - 2 * Q γ) / γ)) *
        dozzFormula γ μ U (A 0 z) (A 1 z) (A 2 z) with hN
  have hNm : MeromorphicOn N univ := roots_formula_line_meromorphic hγ hγ2 hμ hU A hAd
  have hNval : ∀ t : ℝ, N t = (μ ^ (sExp γ t α₂ α₃ : ℂ) /
      Complex.Gamma (sExp γ t α₂ α₃)) * dozzFormula γ μ U t α₂ α₃ := fun t => by
    have hexp : ((t : ℂ) + α₂ + α₃ - 2 * Q γ) / γ = sExp γ t α₂ α₃ := by
      unfold sExp
      push_cast
      ring
    simp_all
  -- agreement near a point of `(2η, Q)`
  set x₁ : ℝ := (2 * η + Q γ) / 2 with hx₁
  have hx₁1 : 2 * η < x₁ := by linarith
  have hx₁2 : x₁ < Q γ := by linarith
  have hagree : ∀ᶠ t : ℝ in 𝓝[≠] x₁, g t = c * N t := by
    filter_upwards [hslice x₁ hx₁1 hx₁2, eventually_nhdsWithin_of_eventually_nhds
      (eventually_of_mem (Ioo_mem_nhds hx₁1 hx₁2) fun t ht => ht)] with t ht hIt
    have hs : 0 < sExp γ t α₂ α₃ := by
      exact div_pos (by grind) hγ
    rw [hgval t (by linarith [hIt.1]) hIt.2, unitVolume_eq_normalized P M hμ hs, ht, hNval]
    ring
  -- the identity theorem along the connected component through the slice
  set W := connectedComponentIn D₀ x₁ with hW
  have hWo : IsOpen W := hD₀o.connectedComponentIn
  have hWsub : W ⊆ D₀ := connectedComponentIn_subset D₀ _
  have hx₁W : (x₁ : ℂ) ∈ W := mem_connectedComponentIn (hD₀mem x₁ (by linarith) hx₁2)
  have hgm : MeromorphicOn g W := fun z hz => (hgan z (hWsub hz)).meromorphicAt
  have hNcm : MeromorphicOn (c * N ·) W := fun z _ =>
    (MeromorphicAt.const c z).mul (hNm z (mem_univ z))
  have hEq : ∀ w ∈ W, g =ᶠ[𝓝[≠] w] (c * N ·) := fun w hw =>
    ShiftGluing.meromorphicOn_eventuallyEq_of_frequently hgm hNcm
      isPreconnected_connectedComponentIn hx₁W hw
      ((tendsto_ofReal_nhdsNE_slice x₁).frequently hagree.frequently)
  have hIW : ∀ t : ℝ, L₀ < t → t < Q γ → (t : ℂ) ∈ W := by
    intro t h1 h2
    have hsub : (fun s : ℝ => (s : ℂ)) '' Ioo L₀ (Q γ) ⊆ W :=
      (isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
        ⟨x₁, ⟨by linarith, hx₁2⟩, rfl⟩ (image_subset_iff.mpr fun s hs => hD₀mem s hs.1 hs.2)
    exact hsub ⟨t, ⟨h1, h2⟩, rfl⟩
  -- calibration at the zero mode `s = 0`
  set t₀ : ℝ := 2 * Q γ - α₂ - α₃ with ht₀
  have ht₀1 : L₀ < t₀ := max_lt (by linarith) (by linarith)
  have ht₀2 : t₀ < Q γ := by linarith
  have hs₀ : sExp γ t₀ α₂ α₃ = 0 := by
    unfold sExp
    rw [ht₀]
    ring_nf
  have hlim₁ : Tendsto (fun t : ℝ => g t) (𝓝[≠] t₀) (𝓝 (2 / γ : ℝ)) := by
    have h : Tendsto (fun t : ℝ => g t) (𝓝[≠] t₀) (𝓝 (g t₀)) :=
      ((hgan _ (hD₀mem t₀ ht₀1 ht₀2)).continuousAt.tendsto.comp
        (Complex.continuous_ofReal.tendsto t₀)).mono_left nhdsWithin_le_nhds
    rw [hgval t₀ ht₀1 ht₀2, unitVolumeStructureConstant_zeroMode P M hs₀] at h
    exact h
  have hlim₂ : Tendsto (fun t : ℝ => c * N t) (𝓝[≠] t₀) (𝓝 (c * (2 / γ))) := by
    /- **The DOZZ companion at the zero mode.** As `α₁ → 2Q - α₂ - α₃` (so `s → 0`),
`μ^s Γ(s)⁻¹ D(α₁, α₂, α₃) → 2/γ`: the zero of `Υ` at `0` in the denominator cancels the pole of
`Γ(s)`, and `Υ(Q - x) = Υ(x)` cancels the remaining charge factors. -/
    have hL1 :
        Tendsto (fun t => (μ ^ (sExp γ t α₂ α₃ : ℂ) / Complex.Gamma (sExp γ t α₂ α₃)) *
          dozzFormula γ μ U t α₂ α₃) (𝓝[≠] (2 * Q γ - α₂ - α₃)) (𝓝 (2 / γ)) := zeroMode_limit_aux hγ hγ2 hμ hU (by ring) (by linarith) (by linarith) (by linarith) hα₂.2 (by linarith) hα₃.2
    exact (hL1.const_mul c).congr fun t => by rw [hNval]
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] t₀, g t = c * N t :=
    (tendsto_ofReal_nhdsNE_slice t₀).eventually (hEq _ (hIW t₀ ht₀1 ht₀2))
  have hc1 : c = 1 := by
    have h := tendsto_nhds_unique (hlim₁.congr' hev) hlim₂
    have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
    have h2γ : (2 / (γ : ℂ)) ≠ 0 := div_ne_zero two_ne_zero hγ0
    have h' : (c - 1) * (2 / γ) = 0 := by
      rw [sub_mul, one_mul, ← h]
      push_cast
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right h2γ)
  -- pointwise identity on the slice
  intro α₁ h1 h2
  have hL₀α : L₀ < α₁ := by linarith
  have hs : 0 < sExp γ α₁ α₂ α₃ := by
    exact div_pos (by linarith) hγ
  have hcont₁ : ContinuousAt g α₁ := (hgan _ (hD₀mem α₁ hL₀α h2)).continuousAt
  have hNan : AnalyticAt ℂ N α₁ :=
    roots_formula_line_analyticAt hγ hγ2 hμ hU A _ (fun i => (hAd i).analyticAt _)
      α₁ α₂ α₃ rfl rfl rfl (hES α₁ hL₀α h2)
      (fun n hn => by
        linarith)
  have hcont₂ : ContinuousAt (c * N ·) α₁ :=
    (analyticAt_const.mul hNan).continuousAt
  have hpt : g α₁ = c * N α₁ :=
    tendsto_nhds_unique (hcont₁.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont₂.tendsto.mono_left nhdsWithin_le_nhds).congr' (hEq _ (hIW α₁ hL₀α h2)).symm)
  grind

end DOZZ.Proofs
