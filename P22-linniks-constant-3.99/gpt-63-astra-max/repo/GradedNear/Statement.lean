module

public import GradedNear.FirstFactor
public import GradedNear.SievePart
public import GradedNear.Response

/-!
# The graded near lemma: statement

Paper §8.2 (Theorem 8.4). For fixed data, every `η > 0` and
all large `q`: for every finite family of entries of height at most `T ≤ (log q)/3` under the
safe-anchor hypothesis at height `2T + 1`, and every `a ≥ 0`,
`(Σ a_j R_j)_+² ≤ (1 + η) I_B [Σ_j (D(δ_j) - d₁ + e_j) a_j² + (d₁ + η)(Σ_j a_j)²]`.
Entries of the same character are allowed only when the sieve weight vanishes.
-/

public section

namespace GradedNear

open NearData Filter Finset Complex
open scoped ArithmeticFunction.vonMangoldt

lemma NearData.Valid.d₁_nonneg {D : NearData} (hD : D.Valid) : 0 ≤ D.d₁ :=
  div_nonneg (hD.g_cond2.nonneg 0 le_rfl) (by norm_num)

variable (hX31 : XylourisLemma31) (hX32 : XylourisLemma32)
    (hBur : BurgessPrimitive) (hGr : GrahamEstimate) (D : NearData) (hD : D.Valid)
    (hf2 : Condition2 D.f) (K₀ : ℕ) {η : ℝ} (hη : 0 < η)

local notation:max "Diag " E:arg j:arg =>
  D.Dδ (Entries.δ E j) - D.d₁ + pairExcess D E j

include hD

/-- **Same-character pairs at separated heights have no pair excess.** If `g(0) > 0`, there is an
`M > 0` such that an entry `j` has `e_j = 0` whenever every other entry of the same character is
at normalized height distance `|γ_j - γ_k| log q ≥ M` from it. The reason is that
`|G(x + iY)| ≤ d₁` for `|Y| ≥ M` and `x` in the fixed range of `-σ_jk`. -/
theorem pairExcess_eq_zero (hg0 : 0 < D.g 0) :
    ∃ M, 0 < M ∧ ∀ {q : ℕ} {ι : Type} [Fintype ι] (E : Entries q ι), (∀ j, E.δ j ∈ D.Δ) →
      ∀ j, (∀ k, k ≠ j → E.χ k = E.χ j → M ≤ |E.γ j - E.γ k| * Real.log q) →
        pairExcess D E j = 0 := by
  classical
  have hΔ := D.Δ.finite_toSet
  gconvert laplace_decay hD.g_cond1
    (hΔ.image2 (fun a b => -(D.s₁ - a - b)) hΔ).isCompact (show 0 < D.d₁ by
      unfold NearData.d₁; positivity)
  intro q ι _ E hd j h
  apply Finset.sum_eq_zero
  intro k hk
  obtain ⟨_,hne,heq⟩ := Finset.mem_filter.mp hk
  refine max_eq_left (sub_nonpos.mpr ((re_le_norm _).trans (this _
    (Set.mem_image2_of_mem (hd j) (hd k)) _ ?_)))
  rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg q)]
  exact h k hne heq

include hX31 hX32 hBur hGr hη

/-- **The graded near lemma** (paper Theorem 8.4, slightly generalized). Assumes the four printed
inputs (`XylourisLemma31`, `XylourisLemma32`, `BurgessPrimitive`, `GrahamEstimate`), data `D` with
`D.Valid`, and, for the modulus `q`, the zero-free case hypothesis `SafeAnchor q D.s₁ (2T + 1)`
(not a printed result; it is provable when `s₁ ≤ 0`, and in the application it is the case
hypothesis `s₁ ≤ λ₁` together with [X, Lemma 3.3]). Then for `q ≥ q₀`, all non-principal entries
of height `≤ T ≤ (log q)/3` with offsets in `D.Δ` (distinct characters when the sieve weight is
nonzero) and all `a ≥ 0`:
`(Σ a_j R_j)_+² ≤ (1+η) I_B [Σ_j (D(δ_j) - d₁ + e_j) a_j² + (d₁+η)(Σ_j a_j)²]`. -/
theorem graded_near_lemma :
    LargeQ q, OnEntries D q ι E, ∀ a : ι → ℝ, (∀ j, 0 ≤ a j) →
          (max 0 (∑ j, a j * response D E j)) ^ 2 ≤
            (1 + η) * D.IB *
              (∑ j, Diag E j * a j ^ 2 +
                (D.d₁ + η) * (∑ j, a j) ^ 2) := by
  have hi := hD.IB_pos
  have hF := (first_factor D hD).eventually_le_const (show D.IB < (1+η)*D.IB by nlinarith)
  have hG := gram_bound hX31 hX32 D hD (half_pos hη)
  have hS := sieve_part_bound hGr (burgessBound_of_primitive hBur) D hD (half_pos hη)
  apply largeQ.mpr
  filter_upwards [eventually_ge_atTop 2, hF, hG, hS] with q hq hf hg hsieve _
  gconvert hg using 13 with T h0 hT hs ι _ E hχ hγ hΔ hinj a ha
  have hL := log_q_pos hq
  let N := ⌊q ^ᵣ D.X⌋₊
  let w n := Λ n / n * D.omega (tn q n) * ‖Yn E a n‖^2
  have hω (n) : 0 ≤ D.omega (tn q n) := by
    refine add_nonneg (by positivity [hD.g_cond2.nonneg _ (tn_nonneg q n)])
      (sum_nonneg fun k hk => ?_)
    split <;> positivity [hD.h_nonneg _ (mem_range.mp hk)]
  have hw n (_ : n ∈ Icc 1 N) : 0 ≤ w n := by positivity [hω n]
  -- Gram and sieve contributions to the second factor.
  have h₂ := add_le_add this (hsieve T h0 hT hs ι E hχ hγ hΔ hinj a ha N)
  refine le_trans ?_ (mul_le_mul hf (show (∑ n ∈ Icc 1 N, w n) / Real.log q ≤ _ from ?_)
    (div_nonneg (sum_nonneg hw) hL.le) (by positivity))
  · have he χ := primeSum_eq hq χ (X := D.X)
      (fun _ h => hD.f_cond.vanish _ ((le_max_left ..).trans h)) D.s
    conv_lhs =>
      simp only [response, he, mul_div_assoc', mul_neg, ← re_ofReal_mul, ← sum_div, sum_neg_distrib,
        ← re_sum, mul_sum, mul_left_comm _ (weight _ _ _ _ : ℂ)]
      rw [sum_comm,re_sum]
      simp only [← mul_sum]
    grw [max_le (abs_nonneg _) (le_abs_self _)]
    rw [sq_abs, div_pow, neg_sq, div_mul_div_comm, ← sq]
    gcongr
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ ?_ hw ?_
    · intro n _; positivity [hω n]
    intro n _
    rw [re_ofReal_mul, mul_pow, ← sq_abs (re _)]
    grw [abs_re_le_norm]
    unfold weight w Yn
    by_cases h : D.f (tn q n) = 0
    · simp [h]
    obtain ⟨c,hc,homega⟩ := hD.omega_lb
    have hpos := hc.trans_le (homega _ (tn_nonneg _ _) h)
    rw [mul_assoc (2 : ℝ), two_mul, Real.exp_add]
    field_simp; rfl
  · convert h₂ using 1
    · simp [N, w, weight, omega, mul_add, add_mul, sum_add_distrib, add_div]
    · simp only [Dδ, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
      ring

/-!
## The graded near lemma in zero form (paper §§8.2, 8.6)

`graded_near_threshold` combines the graded near lemma (`graded_near_lemma`), the response lemma
(`response_lemma`) and the threshold identity (`threshold_of_quadratic`). Its hypotheses and
conclusion mention zeros of `L(s, χ)` and the data of the row, but no prime sums.

For each entry `j` a finite set `S_j` of zeros of `L(s, χ_j)` in the local disc about
`1 + iγ_j` is kept. Put

* `r_j = Σ_{ρ ∈ S_j} m_ρ Re F((λ_ρ - s_j) + i(γ_j - Im ρ)𝓛) - f(0)/6 - η`, where
  `λ_ρ = (1 - Re ρ)𝓛` and `s_j = s - δ_j` (`keptBound`);
* `v_j = r_j / N` with `N = √((1 + η) I_B(s) D_n)`;
* `D_j = (D(δ_j) - d₁ + e_j) / D_n` and `d = (d₁ + η) / D_n`.

Then some `τ ∈ [0, √d]` satisfies `Σ_j (v_j - τ)_+² / D_j ≤ 1 - τ²/d`. Any normalizer
`D_n > 0` works (Corollary 8.10 of the paper calls it `D_u`), since the quadratic form inequality is homogeneous.
-/

open DirichletCharacter

-- Separation and multiplicity hypotheses on every omitted zero.
set_option quotPrecheck false in
local notation "Omitted " M:arg δ:arg q:arg E:arg
    " (" j:arg z " => " skip ")" ", " P =>
  (∀ j, ∀ z, LFunction (Entries.χ E j) z = 0 → distZ (Entries.γ E j) z ≤ δ →
      skip → λZ q z < D.s - Entries.δ E j →
      M ≤ |Entries.γ E j - im z| * Real.log q) →
    (∀ j, (∑ᶠ z ∈ {z | LFunction (Entries.χ E j) z = 0 ∧ distZ (Entries.γ E j) z ≤ δ ∧
      skip ∧ λZ q z < D.s - Entries.δ E j}, zmult (Entries.χ E j) z) ≤ K₀) → P

-- Quantify over all admissible choices of kept zeros.
set_option quotPrecheck false in
local notation "ForZeros " E:arg S ", " P =>
  WithGap M δ, LargeQ q, OnEntries D q ι E, ∀ S : ι → Finset ℂ,
    (∀ j, ∀ ρ ∈ S j, LFunction (Entries.χ E j) ρ = 0 ∧ distZ (Entries.γ E j) ρ ≤ δ) →
    Omitted M δ q E (j ρ => ρ ∉ S j), P

set_option quotPrecheck false in
local notation "Normalized " E:arg j ", " r =>
  ∀ N, 0 < N → (∀ i, 0 < Diag E i) →
    Threshold j : r / Real.sqrt ((1+η)*D.IB*N), Diag E j / N, (D.d₁+η)/N

include hf2

/-- **The graded near lemma in zero form.** Fix the row data `D`, a zero count `K₀` and `η > 0`.
There are a separation `M`, a disc radius `δ < 1` and a `q₀` such that the following holds for
`q ≥ q₀`, a height `T ≤ log q / 3` and a safe anchor `s₁` at height `2T + 1`. Take entries as in
`graded_near_lemma`, and for each entry a finite set `S_j` of zeros of `L(s, χ_j)` in the disc
of radius `δ` about `1 + iγ_j`. Suppose that every other disc zero with `λ_ρ < s_j` is at
normalized height distance `≥ M` from `γ_j`, and that there are at most `K₀` of them, with
multiplicity. Then the entries satisfy the threshold form (T) with the features
`keptBound / N`, provided every diagonal numerator `D(δ_j) - d₁ + e_j` is positive, for any
normalizer `D_n > 0`. -/
theorem graded_near_threshold :
    ForZeros E Sz, Normalized E j, keptBound D E Sz η j := by
  have hQ := graded_near_lemma hX31 hX32 hBur hGr D hD hη
  gconvert response_lemma hX32 hD.f_cond hf2 (∑ d ∈ D.Δ, |D.s-d|) K₀ hη using 5
  apply largeQ.mpr
  filter_upwards [largeQ.mp hQ, largeQ.mp this] with q hq hr _
  have := hD.IB_pos
  have := hD.d₁_nonneg
  gconvert hq with T _ hT _ _ _ _ hχ hγ hΔ
  intro Sz hSz hsep hK N hN hDg
  refine threshold_of_quadratic _ _ _ (fun j => div_pos (hDg j) hN) (by positivity) ?_
  intro a ha
  simp_rw [← mul_div_assoc, div_mul_eq_mul_div, ← sum_div, ← add_div]
  rw [← zero_div (Real.sqrt _), max_div_div_right (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt (by positivity)]
  field_simp
  gconvert this a ha with j
  · exact ha j
  refine hr _ (hχ j) _ _ ?_ (by grind) _ (hSz j) (hsep j) (hK j)
  exact single_le_sum (f := fun d => |D.s-d|) (by intros; positivity) (hΔ j)

/-- Rows with singleton kept sets: replace the features by the bounds at `hi j`. -/
theorem single_zero_threshold :
    WithGap M δ, LargeQ q, OnEntries D q ι E,
      ∀ (ρ : ι → ℂ) (hi : ι → ℝ),
        (∀ j, LFunction (E.χ j) (ρ j) = 0 ∧ (ρ j).im = E.γ j ∧
          distZ (E.γ j) (ρ j) ≤ δ ∧ λZ q (ρ j) ≤ hi j) →
        Omitted M δ q E (j z => z ≠ ρ j),
          Normalized E j, Peak D E j (hi j) - D.f 0 / 6 - η := by
  gconvert graded_near_threshold hX31 hX32 hBur hGr D hD hf2 K₀ hη
  rename_i hχ _ _ _
  intro ρ b hρ hsep hK N hN hDg
  gconvert this (fun j => {ρ j})
    (by simp; grind)
    (by simpa using hsep) (by simpa using hK) N hN hDg
  · positivity [hDg j]
  refine keptBound_single D hD hf2 E _ η j (hχ j) rfl ?_ ?_ ?_ <;> grind

/-!
## The graded near lemma in the leaf builders' normalization

The leaf builders (`computations/sieve_near/sieve_inputs.py` in the research repository) normalize the threshold form
as in Corollary 8.10 of the paper, not as in Proposition 8.8. For a row with an upper bound `I_u ≥ I_B` and a normalizer `D_u > 0`
(an upper bound for `D(0)`), they compute:
* the feature `r_j / √(I_u D_u) - η` of an entry, where `r_j` is a lower bound for its kept terms
  minus `f(0)/6`;
* the diagonal `(1 + η) D_j⁺ / D_u`, where `D_j⁺ ≥ D(δ_j) - d₁ + e_j`;
* the radius `(1 + η)(d₁ / D_u + η)`.

`builder_threshold` proves (T) for exactly these quantities, with no numerical side conditions.
It applies the zero form `graded_near_threshold` with the smaller allowance
`η' = η · min(1, √(I_B D_u), D_u)` and the normalizer `D_n = D_u / (1 + η')`. Every builder
quantity is then on the safe side of the corresponding quantity of the zero form.

`pairExcess_eq_zero` shows that same-character pairs at separated normalized heights have no pair
excess, as the rows of §6.5 assume for them.
-/

/-- **The graded near lemma in the normalization of the leaf builders.** Fix the row data `D`, a
zero count `K₀`, the allowance `η > 0`, an upper bound `I_u ≥ I_B` and a normalizer `D_u > 0`.
There are `M`, `δ < 1` and `q₀` such that, for entries with kept zeros as in
`graded_near_threshold`, the following holds. Suppose each `r_j` is at most the entry's kept
terms minus `f(0)/6` (`keptBound … 0`), or `r_j ≤ 0`, and each `D_j⁺` is at least the entry's
diagonal numerator `D(δ_j) - d₁ + e_j > 0`. Then (T) holds with the features
`r_j / √(I_u D_u) - η`, the diagonals `(1 + η) D_j⁺ / D_u` and the radius
`(1 + η)(d₁ / D_u + η)`. -/
theorem builder_threshold {Iu Du : ℝ} (hIu : D.IB ≤ Iu)
    (hDu : 0 < Du) :
    ForZeros E Sz, ∀ r De : _ → ℝ, (∀ j, r j ≤₊ keptBound D E Sz 0 j) →
      (∀ j, 0 < Diag E j) → (∀ j, Diag E j ≤ De j) →
      Threshold j : r j / Real.sqrt (Iu*Du) - η, (1+η)*De j/Du, (1+η)*(D.d₁/Du + η) := by
  have := hD.IB_pos
  have := hD.d₁_nonneg
  let N := Real.sqrt (D.IB*Du)
  let ε := min η (min (η*N) (η*Du))
  have hN : 0 < N := by positivity
  have hε : 0 < ε := by positivity
  gconvert graded_near_threshold hX31 hX32 hBur hGr D hD hf2 K₀ hε
  intro r De hr hp he
  specialize this (Du/(1+ε)) (by positivity) hp
  rw [show (1+ε)*D.IB*(Du/(1+ε)) = D.IB*Du by field_simp] at this
  have hdd : (D.d₁+ε)/(Du/(1+ε)) ≤ (1+η)*(D.d₁/Du+η) := by
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, add_div]
    gcongr <;> simp [ε, div_le_iff₀ hDu]
  grw [hdd] at this
  gconvert this using 5 with τ hτ _ j

  refine term_le ?_ hτ (by positivity [hp j]) ?_
  · rcases le_or_gt (r j) 0 with h0|h0
    · right; grw [h0]; simp [hη.le]
    left
    have hrj := (hr j).resolve_right h0.not_ge
    simp only [keptBound,sub_zero] at hrj ⊢
    rw [sub_div]
    gcongr
    · exact h0.le.trans hrj
    · exact (div_le_iff₀ hN).mpr (by simp [ε])
  · rw [div_div_eq_mul_div, mul_comm]
    have := hp j
    gcongr <;> [simp [ε]; exact he j]

end GradedNear
