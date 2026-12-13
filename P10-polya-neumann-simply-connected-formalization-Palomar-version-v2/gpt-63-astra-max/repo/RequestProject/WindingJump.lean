module

public import RequestProject.WindingNumber

/-!
# The jump of the winding number across a curve

For a closed Lipschitz curve `γ` that passes through `0` at `θ = 0`, whose arc
`γ([-η, η])` is injective after projection onto the real axis, and which stays away from `0`
on the rest of the period, the winding numbers at `is` and `-is` differ by `±1` in the limit
`s → 0⁺` (`windingNumber_jump`).
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ComplexConjugate Real Topology

noncomputable section

namespace PolyaNeumann

/-- Along an arc on which `c (γ - z)` stays in the slit plane, the integral of `γ'/(γ - z)` is
the increment of the branch `log (c (· - z))`. -/
lemma integral_deriv_div_eq_log_sub {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    {a b : ℝ} (hab : a ≤ b) {z c : ℂ} (hc : c ≠ 0)
    (hslit : ∀ θ ∈ Icc a b, c * (γ θ - z) ∈ Complex.slitPlane) :
    ∫ t in a..b, deriv γ t / (γ t - z) =
      Complex.log (c * (γ b - z)) - Complex.log (c * (γ a - z)) := by
  have hne : ∀ θ ∈ Icc a b, γ θ - z ≠ 0 := fun θ hθ h0 => by
    have := hslit θ hθ
    rw [h0, mul_zero] at this
    exact Complex.slitPlane_ne_zero this rfl
  have hz : ∀ θ ∈ Icc a b, γ θ ≠ z := fun θ hθ => sub_ne_zero.mp (hne θ hθ)
  apply integral_log_branch hK hab hz
  · exact fun θ hθ => (continuousAt_clog (hslit θ hθ)).comp_continuousWithinAt (f := fun θ => c * (γ θ - z))
      ((continuous_const.mul (hK.continuous.sub continuous_const)).continuousWithinAt)
  intro θ hθ
  rw [Complex.exp_sub,Complex.exp_log (Complex.slitPlane_ne_zero (hslit θ hθ)),
    Complex.exp_log (Complex.slitPlane_ne_zero (hslit a (left_mem_Icc.mpr hab))),
    mul_div_mul_left _ _ hc]

/-- The two branches `log (i u)` and `log (-i u)` differ by `πi` on the right half-plane. -/
lemma log_I_mul_sub_log_neg_I_mul_of_re_pos {u : ℂ} (hu : 0 < u.re) :
    Complex.log (Complex.I * u) - Complex.log (-Complex.I * u) = π * Complex.I := by
  have him : 0 < (Complex.I * u).im := by simpa using hu
  rw [neg_mul, Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
  push_cast
  ring

/-- The two branches `log (i u)` and `log (-i u)` differ by `-πi` on the left half-plane. -/
lemma log_I_mul_sub_log_neg_I_mul_of_re_neg {u : ℂ} (hu : u.re < 0) :
    Complex.log (Complex.I * u) - Complex.log (-Complex.I * u) = -(π * Complex.I) := by
  have him : (Complex.I * u).im < 0 := by simpa using hu
  rw [neg_mul, Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg him]
  push_cast
  ring

/-- For a `2π`-periodic Lipschitz curve avoiding `z` on `[a, a + 2π]`, the winding number
splits at any intermediate point. -/
lemma windingNumber_eq_split {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    (hper : Function.Periodic γ (2 * π)) {a m : ℝ} (ham : a ≤ m) (hm : m ≤ a + 2 * π) {z : ℂ}
    (hz : ∀ θ ∈ Icc a (a + 2 * π), γ θ ≠ z) :
    windingNumber γ z = (2 * π * Complex.I)⁻¹ *
      ((∫ θ in a..m, deriv γ θ / (γ θ - z)) + ∫ θ in m..(a + 2 * π), deriv γ θ / (γ θ - z)) := by
  have hdper := deriv_periodic hper
  have hgp : Function.Periodic (fun θ => deriv γ θ / (γ θ - z)) (2 * π) := by
    intro θ; simp only [hdper θ, hper θ]
  rw [windingNumber]
  congr 1
  have := hgp.intervalIntegral_add_eq 0 a
  rw [zero_add] at this
  rw [this, intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_deriv_div hK ham fun θ hθ => hz θ ⟨hθ.1, hθ.2.trans hm⟩)
    (intervalIntegrable_deriv_div hK hm fun θ hθ => hz θ ⟨ham.trans hθ.1, hθ.2⟩)]

/-- The winding number under a rigid motion `w ↦ c (w - p)` (`c ≠ 0`). -/
lemma windingNumber_affine (γ : ℝ → ℂ) {c : ℂ} (hc : c ≠ 0) (p w : ℂ) :
    windingNumber (fun θ => c * (γ θ - p)) w = windingNumber γ (p + c⁻¹ * w) := by
  unfold windingNumber
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hd : deriv (fun θ => c * (γ θ - p)) θ = c * deriv γ θ := by
    rw [deriv_const_mul_field']
    exact congrArg _ (deriv_sub_const p)
  have he : c * (γ θ - p) - w = c * (γ θ - (p + c⁻¹ * w)) := by
    field_simp
    ring
  simp only [hd, he]
  exact mul_div_mul_left _ _ hc

open Complex in
/-- On the short arc take the logarithm in the slit plane with cut
pointing away from the approaching point. The remaining arc contributes
the same limit from either side. -/
theorem windingNumber_jump {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    (hp : Function.Periodic γ (2 * π)) {η : ℝ} (hη : 0 < η) (hπ : η < π) (h0 : γ 0 = 0)
    (hi : InjOn (fun t => (γ t).re) (Icc (-η) η)) (hf : ∀ t ∈ Icc η (-η + 2*π), γ t ≠ 0) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ Tendsto (fun s : ℝ => windingNumber γ (s * I) -
      windingNumber γ (-(s * I))) (𝓝[>] 0) (𝓝 σ) := by
  let A := γ (-η)
  let B := γ η
  let M := -η + 2*π
  let F z := ∫ t in η..M, deriv γ t / (γ t - z)
  have h : -η ≤ η := by linarith
  have hm : η ≤ M := by unfold M; linarith
  have hz : (0:ℝ) ∈ Icc (-η) η := ⟨by linarith,hη.le⟩
  have ha := left_mem_Icc.mpr h
  have hb := right_mem_Icc.mpr h
  have hn t (ht : t ∈ Icc (-η) η) (hne : t ≠ 0) : (γ t).re ≠ 0 := by
    intro he
    exact hne (hi ht hz (by simpa [h0]))
  let P d := (2*π*I)⁻¹ * ((log (d * B) - log (d * A)) + F 0)
  have lim (d : ℂ) (hd : d = I ∨ d = -I) :
      Tendsto (fun s : ℝ => windingNumber γ (s * d)) (𝓝[>] 0) (𝓝 (P d)) := by
    have hd0 : d ≠ 0 := by rcases hd with rfl|rfl <;> simp
    have slit {z : ℂ} (h : z.re ≠ 0) : d * z ∈ slitPlane := by
      right; rcases hd with rfl|rfl <;> simpa
    have hc {z : ℂ} (h : z.re ≠ 0) : ContinuousAt (fun w => log (d * (z - w))) 0 := by
      exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).clog (by simpa using slit h)
    have hc' : ContinuousAt (fun w => (2*π*I)⁻¹ * ((log (d * (B-w)) - log (d * (A-w))) + F w)) 0 :=
      continuousAt_const.mul (((hc (hn _ hb hη.ne')).sub (hc (hn _ ha (by linarith)))).add
        (continuousAt_integral_deriv_div hK hm hf))
    have ht : Tendsto (fun s : ℝ => s * d) (𝓝[>] 0) (𝓝 (0:ℂ)) :=
      ((continuous_ofReal.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    have hfar : (γ '' Icc η M)ᶜ ∈ 𝓝 0 :=
      (isCompact_Icc.image hK.continuous).isClosed.isOpen_compl.mem_nhds
        (by rintro ⟨t,ht,he⟩; exact hf t ht he)
    have H := hc'.tendsto.comp ht
    rw [sub_zero,sub_zero] at H
    refine H.congr' ?_
    · filter_upwards [self_mem_nhdsWithin,ht hfar] with s hs hsf
      change 0 < s at hs
      have hs' t (htm : t ∈ Icc (-η) η) : d * (γ t - s*d) ∈ slitPlane := by
        by_cases he : t = 0
        · left; rcases hd with rfl|rfl <;> simp [he,h0,hs]
        · apply slit; rcases hd with rfl|rfl <;> simpa using hn t htm he
      have hne t (ht : t ∈ Icc (-η) M) : γ t ≠ s*d := by
        intro he
        rcases le_total t η with hl|hr
        · exact slitPlane_ne_zero (hs' t ⟨ht.1,hl⟩) (by rw [he,sub_self,mul_zero])
        exact hsf ⟨t,⟨hr,ht.2⟩,he⟩
      rw [windingNumber_eq_split hK hp h hm hne,integral_deriv_div_eq_log_sub hK h hd0 hs']
      rfl
  refine ⟨P I - P (-I),?_,by simpa only [mul_neg] using (lim I (.inl rfl)).sub (lim (-I) (.inr rfl))⟩
  have hc := (continuous_re.comp hK.continuous).continuousOn
    |>.strictMonoOn_of_injOn_Icc' h hi
  unfold P
  rw [← mul_sub,add_sub_add_right_eq_sub,sub_sub_sub_comm]
  have hn : (2*π*I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rcases hc with hc|hc
  · have h1 : 0 < B.re := by simpa [h0] using hc hz hb hη
    have h2 : A.re < 0 := by simpa [h0] using hc ha hz (by linarith)
    left
    rw [log_I_mul_sub_log_neg_I_mul_of_re_pos h1,log_I_mul_sub_log_neg_I_mul_of_re_neg h2]
    field_simp;ring
  · have h1 : B.re < 0 := by simpa [h0] using hc hz hb hη
    have h2 : 0 < A.re := by simpa [h0] using hc ha hz (by linarith)
    right
    rw [log_I_mul_sub_log_neg_I_mul_of_re_neg h1,log_I_mul_sub_log_neg_I_mul_of_re_pos h2]
    field_simp;ring

end PolyaNeumann
