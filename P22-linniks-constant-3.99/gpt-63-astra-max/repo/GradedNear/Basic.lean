module

public import GradedNear.Defs

/-!
# Prime sums and quadratic forms

Use the same normalized wave `χ(n) n^(-δ/log q - iγ)` for the response,
the Gram matrix and every sieve cell. A symmetric entry majorant `M` above
a common charge `b` can be paid for on the diagonal by charging each row
for its own entry and the positive parts of all its other entries.
-/

@[expose] public section

noncomputable section
open Finset Complex Filter MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
namespace GradedNear

/-!
## Uniform decay on vertical strips

Apply the Riemann–Lebesgue lemma once with values in the Banach space `C(K, ℂ)`.
Its sup norm gives decay simultaneously for all real parts in the compact set `K`.
-/

section
open Set

lemma laplace_re_conj (g : ℝ → ℝ) (z : ℂ) :
    (laplace g ((starRingEnd ℂ) z)).re = (laplace g z).re := by
  unfold laplace
  conv_rhs => rw [← conj_re, ← integral_conj]
  simp only [map_mul, conj_ofReal, ← exp_conj, map_neg]

lemma laplace_real (g : ℝ → ℝ) (x : ℝ) :
    (laplace g x).re = ∫ t in Set.Ioi 0, g t * Real.exp (-(x*t)) := by
  simp only [laplace, ← ofReal_mul, ← ofReal_neg, ← ofReal_exp, integral_complex_ofReal, ofReal_re]

variable {f : ℝ → ℝ} {x₀ B : ℝ}

lemma Condition1.integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hf : Condition1 f x₀ B) {g : ℝ → E} (hg : Continuous g) :
    IntegrableOn (fun t => f t • g t) (Ioi 0) := by
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := Icc 0 x₀)
    ((hf.cont.mono Icc_subset_Ici_self).smul hg.continuousOn).integrableOn_Icc
    measurableSet_Ioi fun t ht => ?_
  simp [hf.vanish t (by grind)]

theorem laplace_decay (hf : Condition1 f x₀ B) {K : Set ℝ} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) : ∃ M, 0 < M ∧ ∀ x ∈ K, ∀ Y, M ≤ |Y| →
      ‖laplace f (x +ᵢ Y)‖ ≤ ε := by
  have := isCompact_iff_compactSpace.mp hK
  let g : C(ℝ × K, ℂ) := ⟨fun p => exp (-(p.2.val * p.1 : ℂ)), by fun_prop⟩
  have h := (Real.tendsto_integral_exp_smul_cocompact
    ((Set.Ioi 0).indicator (fun t => f t • g.curry t))).comp
    (tendsto_cocompact_mul_right₀ (a := (2*Real.pi)⁻¹) (by positivity))
  rw [cocompact_eq_atBot_atTop, ← comap_abs_atTop] at h
  obtain ⟨C,hC,H⟩ := ((atTop_basis' 1).comap abs).eventually_iff.mp
    ((tendsto_zero_iff_norm_tendsto_zero.mp h).eventually_le_const hε)
  refine ⟨C, by positivity, fun x hx Y hY => ?_⟩
  specialize H (x := Y) hY
  simp only [Function.comp_apply, ← indicator_smul, integral_indicator measurableSet_Ioi] at H
  convert (ContinuousMap.norm_le _ hε.le).mp H ⟨x,hx⟩ using 2
  rw [ContinuousMap.integral_apply]
  · unfold laplace
    congr 1; ext t
    simp [g, Circle.smul_def, Real.fourierChar_apply, Complex.real_smul]
    rw [mul_left_comm, ← exp_add]
    congr 2; field
  · simp_rw [smul_comm _ (f _)]
    exact hf.integrable (by fun_prop)

end

/-! ## Prime sums and waves -/

section
variable {q n : ℕ} {ι : Type*}

lemma log_limit : Tendsto (fun q : ℕ => Real.log q) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma sqrt_limit : Tendsto (fun q : ℕ => Real.sqrt (Real.log (Real.log q))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp log_limit)

-- Common finite cutoff for the prime sums.
scoped notation:max "Cut " q:arg X:arg => Icc 1 ⌊q ^ᵣ X⌋₊

def NearData.X (D : NearData) := max D.xf D.xg

def tn (q n : ℕ) := Real.log n / Real.log q

lemma log_q_pos (hq : 2 ≤ q) : 0 < Real.log q :=
  Real.log_pos (Nat.one_lt_cast.mpr hq)

lemma tn_nonneg (q n : ℕ) : 0 ≤ tn q n :=
  by unfold tn; positivity

lemma tn_iff (hq : 2 ≤ q) (hn : 1 ≤ n) (t : ℝ) :
    q ^ᵣ t ≤ n ↔ t ≤ tn q n := by
  rw [tn, le_div_iff₀ (log_q_pos hq), Real.rpow_le_iff_le_log (by positivity) (by positivity)]

lemma outside_cut {X : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n) (h : n ∉ Cut q X) : X ≤ tn q n :=
  (tn_iff hq hn _).mp (Nat.lt_of_floor_lt (by simpa [hn] using h)).le

lemma point_region (h : 0 < Real.log q) {σ γ : ℝ}
    (hs : |σ| ≤ Real.sqrt (Real.log (Real.log q))) (hg : |γ| ≤ Real.log q) :
    LemmaRegion q (Probe q σ γ) := by
  simp [LemmaRegion, -ofReal_div, hg, abs_div, abs_of_pos h]
  gcongr

lemma point_arg (h : 0 < Real.log q) (σ γ : ℝ) (ρ : ℂ) :
    (Probe q σ γ - ρ) * Real.log q =
      (λZ q ρ - σ +ᵢ (γ - ρ.im) * Real.log q) := by
  apply Complex.ext <;> simp [-ofReal_div, -natCast_log]; field

def tilt (q : ℕ) (δ γ : ℝ) := δ / Real.log q +ᵢ γ

def wave (χ : DirichletCharacter ℂ q) (δ γ : ℝ) (n : ℕ) :=
  χ n * cexp (-tilt q δ γ * Real.log n)

def weight (q : ℕ) (f : ℝ → ℝ) (s : ℝ) (n : ℕ) :=
  Λ n / n * (f (tn q n) * Real.exp (s * tn q n))

/-- A change of anchor extracts a common real weight. -/
lemma primeSum_eq (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q) {f : ℝ → ℝ} {X : ℝ}
    (hf : ∀ x, X ≤ x → f x = 0) (s δ γ : ℝ) :
    primeSum χ f (Probe q (s-δ) γ) =
      ∑ n ∈ Cut q X, weight q f s n * wave χ δ γ n := by
  unfold primeSum
  refine (tsum_eq_sum ?_).trans (sum_congr rfl ?_)
  · rintro (_ | n) hn
    · simp
    erw [hf _ (outside_cut hq (Nat.succ_pos n) hn)]; simp
  · intro n hn
    have h : (n : ℂ) ≠ 0 := by norm_cast; grind
    rw [cpow_def_of_ne_zero h, show log n * -Probe q (s-δ) γ =
        -log n + (s * tn q n : ℝ) + -tilt q δ γ * Real.log n by
          rw [← natCast_log]; unfold tn tilt; push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_neg, exp_log h, ← ofReal_exp]
    unfold weight wave tn; push_cast; ring

-- Use atTop to combine finitely many estimates on the moduli.
lemma largeQ {p : ∀ q, [NeZero q] → Prop} :
    (LargeQ q, p q) ↔ ∀ᶠ q in atTop, ∀ [NeZero q], p q := by
  simp only [forall_comm (α := NeZero _) (β := _ ≤ _), ← eventually_atTop]

-- Shared quantifier for the quadratic and threshold forms. Use binder notation
-- so their statements expand to ordinary quantifiers, with no extra hypotheses.
set_option quotPrecheck false in
scoped notation "OnEntries " D:arg q:arg i:arg E ", " P =>
  ∀ T, 0 ≤ T → T ≤ Real.log q / 3 →
    SafeAnchor q (NearData.s₁ D) (2*T+1) → ∀ (i : Type) [Fintype i] (E : Entries q i),
    (∀ j, Entries.χ E j ≠ 1) → (∀ j, |Entries.γ E j| ≤ T) → (∀ j, Entries.δ E j ∈ NearData.Δ D) →
    ((∃ k < NearData.m D, NearData.h D k ≠ 0) → Function.Injective (Entries.χ E)) → P

variable [Fintype ι] (E : Entries q ι) (a : ι → ℝ)

def Yn (n : ℕ) :=
  ∑ j, a j * wave (E.χ j) (E.δ j) (E.γ j) n

open Classical in
/-- A single bookkeeping inequality for the Gram matrix and the sieve cells.
Only positive off-diagonal excesses are charged. -/
lemma energy_bound (ha : ∀ j, 0 ≤ a j) (S : Finset ℕ) (w : ℕ → ℝ) (M : ι → ι → ℝ) (b : ℝ)
    (hs : ∀ j k, M j k = M k j)
    (h : ∀ j k, (∑ n ∈ S, w n *
      wave (E.χ j * (E.χ k)⁻¹) (E.δ j + E.δ k) (E.γ j - E.γ k) n).re / Real.log q ≤ M j k + b) :
    (∑ n ∈ S, w n * ‖Yn E a n‖^2) / Real.log q ≤
      ∑ j, (M j j + ∑ k, if k ≠ j then max 0 (M j k) else 0) * a j^2 + b * (∑ j, a j)^2 := by
  let P j k := (if k = j then M j j else max 0 (M j k)) * a j^2
  simp_rw [← real_inner_self_eq_norm_sq, Yn, ← Complex.real_smul, inner_sum, sum_inner,
    real_inner_smul_right, real_inner_smul_left, Complex.inner, mul_sum]
  rw [sum_comm]
  refine le_trans (b := ∑ j, ∑ k, ((P j k + P k j)/2 + b*(a j*a k))) ?_ ?_
  · rw [sum_div]
    gcongr 1 with j
    rw [sum_comm, sum_div]
    gcongr 1 with k
    have h0 := mul_nonneg (ha j) (ha k)
    refine le_trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (h j k) h0)) ?_
    · rw [re_sum, ← mul_div_assoc, mul_sum]
      congr! 2 with n
      rw [re_ofReal_mul, ← mul_assoc (a j), mul_left_comm]
      congr 3
      unfold wave
      rw [map_mul, mul_mul_mul_comm, ← exp_conj, ← Complex.exp_add]
      simp [← MulChar.star_apply', tilt,-natCast_log]
      ring_nf; simp
    by_cases e : k = j
    · subst k; simp [P]; linarith
    simp [P, e, Ne.symm e, hs k j]
    grw [le_max_right 0 (M j k)]
    linarith only [mul_nonneg (le_max_left 0 (M j k)) (sq_nonneg (a j - a k))]
  · simp only [sum_add_distrib, ← sum_div, ← mul_sum, ← sum_mul]
    rw [sum_comm (f := fun j k => P k j), add_self_div_two]
    simp only [P, ← sum_mul, sum_ite]
    simp [sum_filter, sq, -sum_const]

end

/-!
## The Gram matrix

Equal characters use the principal estimate. Charge the excess above `d₁` on
such pairs to the respective diagonals. For all other pairs the safe anchor
puts the zeros in the local formula in the half-plane of positivity of `G`.
-/

open scoped NearData

lemma gram_bound (h₁ : XylourisLemma31) (h₂ : XylourisLemma32)
    (D : NearData) (hD : D.Valid) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], OnEntries D q ι E,
      ∀ a : ι → ℝ, (∀ j, 0 ≤ a j) →
        (∑ n ∈ Cut q D.X, weight q D.g D.s₁ n * ‖Yn E a n‖^2) / Real.log q ≤
          ∑ j, (gramDiag D (E.δ j) - D.d₁ + pairExcess D E j) * a j^2 +
            (D.d₁ + ε) * (∑ j, a j)^2 := by
  classical
  obtain ⟨C,Q,hC⟩ := h₁ _ _ _ hD.g_cond1
  obtain ⟨δ,_,hδ,N,hN⟩ := h₂ _ _ _ hD.g_cond1 (hD.g_cond2.nonneg 0 le_rfl) ε hε
  have he := (tendsto_const_nhds (x := C)).div_atTop (Real.tendsto_log_atTop.comp log_limit)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop Q, eventually_ge_atTop N,
    he.eventually_le_const hε, (Finset.eventually_all D.Δ).mpr (fun d _ =>
      (Finset.eventually_all D.Δ).mpr (fun e _ => sqrt_limit.eventually_ge_atTop |D.s₁-(d+e)|))]
    with q hq hQ hn he hs _ T _ hT safe ι _ E _ hγ hΔ _ a ha
  have hL := log_q_pos hq
  let R j k := (laplace D.g (-(D.s₁ - E.δ j - E.δ k) +ᵢ (E.γ j - E.γ k) * Real.log q)).re
  let M j k := if E.χ k = E.χ j then R j k - D.d₁ else 0
  refine (energy_bound E a ha _ _ M (D.d₁+ε) ?_ ?_).trans_eq ?_
  · intro j k
    have hr : R j k = R k j := by
      unfold R
      rw [← laplace_re_conj]
      congr 2; simp [-natCast_log]; ring
    grind
  · intro j k
    let σ := D.s₁ - (E.δ j + E.δ k)
    let γ := E.γ j - E.γ k
    let z := Probe q σ γ
    have hr : LemmaRegion q z := point_region hL (hs _ (hΔ j) _ (hΔ k)) (by grind)
    rw [← primeSum_eq hq _ (X := D.X) (fun _ h => hD.g_cond1.vanish _ ((le_max_right ..).trans h))]
    rw [div_le_iff₀ hL]
    unfold M
    split_ifs with eq
    · rw [mul_inv_eq_one.mpr eq.symm]
      have hb := (re_le_norm _).trans (hC q hQ z hr)
      rw [sub_re, re_ofReal_mul, mul_div_right_comm] at hb
      simp at he
      grw [sub_le_iff_le_add.mp hb, he]
      unfold z
      rw [point_arg hL]
      simp [R, σ, γ, sub_add_eq_sub_sub]
      ring_nf; rfl
    · let ψ := E.χ j * (E.χ k)⁻¹
      have hψ : ψ ≠ 1 := mt mul_inv_eq_one.mp (Ne.symm eq)
      have hb := hN q hn ψ hψ z hr
      have hZ : 0 ≤ zeroSum ψ D.g z δ := by
        refine finsum_nonneg fun ρ => finsum_nonneg fun hρ => ?_
        refine mul_nonneg (Nat.cast_nonneg _) (hD.g_cond2.re_nonneg _ ?_)
        rw [re_mul_ofReal, sub_re]
        refine mul_nonneg (sub_nonneg.mpr ((safe ψ hψ ρ hρ.2 ?_).trans ?_)) hL.le
        · have hy := (abs_im_le_norm _).trans hρ.1
          simp [z,-ofReal_div] at hy
          grind
        · simp [z,-ofReal_div]
          field_simp
          have := hD.Δ_nonneg; grind only
      unfold NearData.d₁
      linarith only [hb, mul_nonneg hL.le hZ]
  · simp [M, R, pairExcess, sameCharOthers, sum_filter, ite_and, apply_ite (max (0:ℝ)),
      laplace_real, -ofReal_neg, -ofReal_sub, ← neg_mul, two_mul, sub_add_eq_sub_sub]

end GradedNear
