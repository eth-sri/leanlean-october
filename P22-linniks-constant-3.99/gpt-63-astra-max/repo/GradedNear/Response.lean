module

public import GradedNear.Basic
public import GradedNear.Threshold

/-!
# Zeros, responses and the row entry bounds

## Zeros of a non-principal `L`-function in a closed disc are finite

`L(s, χ)` is entire for `χ ≠ 1` and not identically zero (it does not vanish at `s = 1`), so
its zeros are isolated and a compact disc contains finitely many.
-/

public section

namespace GradedNear

open Complex DirichletCharacter Filter MeasureTheory
open scoped ComplexConjugate

section
open Set

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
include hχ

lemma L_analytic : AnalyticOnNhd ℂ (LFunction χ) univ :=
  analyticOnNhd_univ_iff_differentiable.mpr (differentiable_LFunction hχ)

lemma L_one : LFunction χ 1 ≠ 0 := LFunction_ne_zero_of_one_le_re χ (.inl hχ) le_rfl

lemma one_le_zmult {ρ : ℂ} (hρ : LFunction χ ρ = 0) : 1 ≤ zmult χ ρ := by
  refine Nat.one_le_cast.mpr (ENat.toNat_pos ((L_analytic hχ ρ trivial).analyticOrderAt_ne_zero.mpr hρ) ?_)
  rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero _ (differentiable_LFunction hχ).analyticAt]
  exact fun h => L_one hχ (congrFun h 1)

theorem LFunction_zeros_finite (c : ℂ) (r : ℝ) : {ρ | ‖c - ρ‖ ≤ r ∧ LFunction χ ρ = 0}.Finite := by
  have h := (L_analytic hχ).preimage_zero_mem_codiscrete (L_one hχ)
  simpa [Metric.closedBall, dist_comm _ c, dist_eq_norm, sdiff_eq, inter_def] using
    (isCompact_closedBall c r).finite_sdiff_of_mem_codiscreteWithin
      (codiscreteWithin_mono (subset_univ _) h)

/-! ## Conjugate zeros of a real-valued character

Apply the identity theorem to `s ↦ conj L(conj s)` and `L`. The same symmetry holds for
every iterated derivative, hence also for the order of vanishing.
-/

theorem zmult_conj
    (hreal : ∀ a, conj (χ a) = χ a) (ρ : ℂ) :
    zmult χ (conj ρ) = zmult χ ρ := by
  have ha := L_analytic hχ
  have he n : conj ∘ iteratedDeriv n (LFunction χ) ∘ conj = iteratedDeriv n (LFunction χ) := by
    induction n with
    | succ n ih => rw [iteratedDeriv_succ, ← deriv_conj_conj, ih]
    | zero =>
      rw [iteratedDeriv_zero]
      refine AnalyticOnNhd.eq_of_eventuallyEq ?_ ha (z₀ := 2) ?_
      · exact analyticOnNhd_univ_iff_differentiable.mpr fun z =>
          differentiableAt_conj_conj_iff.mpr (differentiable_LFunction hχ _)
      filter_upwards [(continuous_re.tendsto 2).eventually_const_lt (u := 1) (by norm_num)] with z hz
      simp (disch := simp [Real.pi_pos.ne]) [LFunction_eq_LSeries χ hz,
        LFunction_eq_LSeries χ (show 1 < (conj z).re by simpa), LSeries,
        conj_tsum, LSeries.term, apply_ite conj, hreal, ← conj_cpow]
  unfold zmult analyticOrderNatAt
  congr 2
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  simp only [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha _ trivial)]
  exact forall_congr' fun i => by rw [← congrFun (he i) ρ]; simp

end

/-!
## The response lemma (paper Lemma 8.7)

For an entry `(χ, γ, σ)`, the response `R = -𝓛⁻¹ Re Σ Λ(n) χ(n) n^{-((1 - σ/𝓛) + iγ)} f(t_n)`
is bounded below by the zeros kept in a finite set `S` of zeros of `L(s, χ)` in the local disc:
`R ≥ Σ_{ρ ∈ S} m_ρ Re F((1 - Re ρ)𝓛 - σ + i(γ - Im ρ)𝓛) - f(0)/6 - η`, provided every disc zero
not in `S` either lies at or to the left of the test point (`(1 - Re ρ)𝓛 ≥ σ`) or is at normalized
height distance `≥ M`, and at most `K₀` of the latter (with multiplicity) lie to its right.

Proof: [X, Lemma 3.2]; the disc zeros are finite; zeros at or to the left have `Re F ≥ 0` by
Condition 2; the adverse zeros have `|F| ≤ ε` with `K₀ ε < η/2` by the decay of `F`.
-/

open Finset

lemma zeroTerm_nonneg {f : ℝ → ℝ} (hf : Condition2 f) {q : ℕ} {σ γ : ℝ} {ρ : ℂ}
    (h : σ ≤ λZ q ρ) : 0 ≤ zeroTerm f q σ γ ρ :=
  hf.re_nonneg _ (by simpa [-ofReal_sub, -ofReal_mul] using sub_nonneg.mpr h)

scoped notation "WithGap " M:arg δ ", " P =>
  ∃ M, 0 < M ∧ ∃ δ, 0 < δ ∧ δ < 1 ∧ P

/-- **The response lemma** (paper Lemma 8.7; [X, Lemma 3.2]). Fix a test `f` satisfying Conditions 1
and 2, a bound `σmax` for the anchors, a count `K₀` and `η > 0`. There are a separation `M > 0`, a
disc radius `δ < 1` and a `q₀` such that the following holds for `q ≥ q₀`, a non-principal `χ`,
an anchor `|σ| ≤ σmax` and a height `|γ| ≤ log q`. Keep a finite set `S` of zeros of `L(s, χ)` in
the disc of radius `δ` about `1 + iγ`. Suppose every other disc zero with `λ_ρ = (1 - Re ρ) log q
< σ` is at normalized height distance `≥ M`, and there are at most `K₀` of them, with
multiplicity. Then the response of `(χ, γ, σ)` is at least
`Σ_{ρ ∈ S} m_ρ Re F((λ_ρ - σ) + i(γ - Im ρ) log q) - f(0)/6 - η`. -/
theorem response_lemma (hX32 : XylourisLemma32) {f : ℝ → ℝ} {x₀ B : ℝ}
    (hf1 : Condition1 f x₀ B) (hf2 : Condition2 f) (σmax : ℝ) (K₀ : ℕ) {η : ℝ}
    (hη : 0 < η) :
    WithGap M δ, LargeQ q,
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ σ γ, |σ| ≤ σmax → |γ| ≤ Real.log q →
      ∀ Sz : Finset ℂ,
        (∀ ρ ∈ Sz, LFunction χ ρ = 0 ∧ distZ γ ρ ≤ δ) →
        (∀ ρ, LFunction χ ρ = 0 → distZ γ ρ ≤ δ →
          ρ ∉ Sz → λZ q ρ < σ → M ≤ |γ - ρ.im| * Real.log q) →
        (∑ᶠ ρ ∈ {ρ | LFunction χ ρ = 0 ∧
            distZ γ ρ ≤ δ ∧ ρ ∉ Sz ∧ λZ q ρ < σ},
          zmult χ ρ) ≤ K₀ →
        ∑ ρ ∈ Sz, zmult χ ρ * zeroTerm f q σ γ ρ - f 0 / 6 - η ≤ responseAt χ f σ γ := by
  classical
  obtain ⟨δ,hδ,h1,Q,H⟩ := hX32 _ _ _ hf1 (hf2.nonneg 0 le_rfl) _ (half_pos hη)
  obtain ⟨ε,hε,hK₀⟩ := exists_pos_mul_lt (half_pos hη) (K₀ : ℝ)
  gconvert laplace_decay hf1 (K := Set.Icc (-σmax) 0) isCompact_Icc hε
  refine ⟨δ,hδ,h1,largeQ.mpr ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop Q, sqrt_limit.eventually_ge_atTop σmax]
    with q hq hQ hs _ χ hχ σ γ hσ hγ Sz hSz hsep hK
  have hL := log_q_pos hq
  have h := H q hQ χ hχ _ (point_region hL (hσ.trans hs) hγ)
  have hf := LFunction_zeros_finite hχ (1 + γ*I) δ
  have hsub : Sz ⊆ hf.toFinset := fun ρ hρ => hf.mem_toFinset.mpr (hSz ρ hρ).symm
  simp only [zeroSum, point_arg hL, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add] at h
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, ← sum_sdiff hsub] at h
  let T := hf.toFinset \ Sz
  -- Only adverse zeros incur a cost, bounded by ε times their multiplicity.
  have hk : ∑ ρ ∈ T with λZ q ρ < σ, zmult χ ρ ≤ K₀ := by
    rw [← finsum_mem_coe_finset]
    convert hK using 4
    simp [T, and_assoc, and_comm, and_left_comm]
  have hadv : -(η / 2) ≤ ∑ ρ ∈ T, zmult χ ρ * zeroTerm f q σ γ ρ := by
    grw [← hK₀, ← hk]
    rw [← mul_neg, sum_mul, sum_filter]
    gcongr with ρ hρ
    split_ifs with ha
    · simp [T] at hρ
      have hr : ρ.re < 1 := lt_of_not_ge fun h => LFunction_ne_zero_of_one_le_re χ (.inl hχ) h hρ.1.2
      gcongr
      refine neg_le_of_abs_le ((abs_re_le_norm _).trans (this _ ⟨?_, sub_nonpos.mpr ha.le⟩ _ ?_))
      · nlinarith [le_abs_self σ]
      · rw [abs_mul, abs_of_pos hL]; exact hsep ρ hρ.1.2 hρ.1.1 hρ.2 ha
    · positivity [zeroTerm_nonneg hf2 (γ := γ) (le_of_not_gt ha)]
  unfold responseAt
  rw [le_div_iff₀ hL]
  linarith! only [h, mul_le_mul_of_nonneg_left hadv hL.le]

/-!
## Entry bounds of the rows (paper §9.4)

The rows of §6.5 bound an entry's response through the zeros it keeps.

* **A kept zero at the entry's height.** This covers an ordinary character's representative
  `ρ_j`, the first family's `ρ₁`, the reserved second family's representative, the outside
  global zero and a hidden column. If `Im ρ = γ_j` and `λ_ρ ≤ hi`, the zero contributes at least
  `F(hi - s_j)`:
  * its multiplicity is at least one;
  * the argument `λ_ρ - s_j` of its term is real;
  * `F` is nonnegative and decreasing on the real line, since `f ≥ 0`.
* **A kept zero with `λ_ρ ≥ s_j`**, which lies at or left of the test point. It contributes at
  least its term `Re F(z) ≥ 0`, counted once. The `rc` pair's conjugate zero and the first
  family's second zero are of this kind.

`keptBound_single` and `keptBound_pair` are the resulting lower bounds for `keptBound`, the
numerator of an entry's feature in `graded_near_threshold`.
-/

lemma zeroTerm_conj (f : ℝ → ℝ) (q : ℕ) (σ γ : ℝ) (ρ : ℂ) :
    zeroTerm f q σ (-γ) ((starRingEnd ℂ) ρ) = zeroTerm f q σ γ ρ := by
  unfold zeroTerm
  rw [← laplace_re_conj]
  congr 2; simp [-natCast_log]; ring

scoped notation:max "Peak " D:arg E:arg j:arg h:arg =>
  Complex.re (laplace (NearData.f D) ((h - (NearData.s D - Entries.δ E j) : ℝ) : ℂ))

-- The real-character result takes `[NeZero q]` before the index type;
-- the other four bounds take it after the index type.
variable {q : ℕ} {nr : NeZero q} {ι : Type*} [ne : NeZero q] (D : NearData) (hD : D.Valid) (hf : Condition2 D.f)
    (E : Entries q ι) (Sz : ι → Finset ℂ) (η : ℝ) (j : ι)

local notation "Z" => zeroTerm D.f q (D.s - E.δ j) (E.γ j)

variable (hχ : E.χ j ≠ 1) (hreal : ∀ a, conj (E.χ j a) = E.χ j a)
    {ρ ρ' : ℂ} {hi C : ℝ} (hS : Sz j = {ρ})
    (hc : ρ ≠ conj ρ) (hP : Sz j = {ρ, conj ρ})
    (hne : ρ ≠ ρ') (hp : Sz j = {ρ, ρ'}) (hρ : LFunction (E.χ j) ρ = 0)
    (hm : 2 ≤ zmult (E.χ j) ρ) (hγ : ρ.im = E.γ j) (hhi : λZ q ρ ≤ hi)
    (hρ' : LFunction (E.χ j) ρ' = 0)

include hD hf hγ hhi

variable {D E j} in
omit nr ne in
/-- At the entry's height, `Re F` is nonnegative and decreases with the real argument. -/
lemma at_height : Peak D E j hi ≤ Z ρ ∧ 0 ≤ Z ρ := by
  have hint (x : ℝ) := hD.f_cond.integrable (g := fun t => Real.exp (-(x*t))) (by fun_prop)
  simp [zeroTerm, hγ, laplace_real, -ofReal_sub, -ofReal_mul]
  constructor
  · refine setIntegral_mono_on (hint _) (hint _) measurableSet_Ioi fun t ht => ?_
    change 0 < t at ht
    gcongr; exact hf.nonneg t ht.le
  · exact setIntegral_nonneg measurableSet_Ioi fun t ht => by positivity [hf.nonneg t (le_of_lt ht)]

section
omit nr

include hχ hS hρ in
theorem keptBound_single : Peak D E j hi - D.f 0 / 6 - η ≤ keptBound D E Sz η j := by
  rw [keptBound, hS, Finset.sum_singleton]
  nlinarith [at_height hD hf hγ hhi, one_le_zmult hχ hρ]

include hχ hne hp hρ hρ' in
theorem keptBound_pair (hleft : D.s - E.δ j ≤ λZ q ρ') :
    Peak D E j hi + Z ρ' - D.f 0 / 6 - η ≤ keptBound D E Sz η j := by
  rw [keptBound, hp, Finset.sum_pair hne]
  nlinarith [at_height hD hf hγ hhi, one_le_zmult hχ hρ,
    one_le_zmult hχ hρ', zeroTerm_nonneg hf (γ := E.γ j) hleft]

include hS hm in
theorem keptBound_double : Peak D E j hi + Z ρ - D.f 0 / 6 - η ≤ keptBound D E Sz η j := by
  rw [keptBound, hS, Finset.sum_singleton]
  nlinarith [at_height hD hf hγ hhi]

include hχ hne hp hρ' in
/-- Even a negative second term can be used when its multiplicity is no greater
than that of the nonnegative term. Nonpositive features need no lower bound. -/
theorem keptBound_pair_neg (hord : zmult (E.χ j) ρ' ≤ zmult (E.χ j) ρ) (hC : -C ≤ Z ρ') :
    Peak D E j hi - C - D.f 0 / 6 ≤₊ keptBound D E Sz 0 j := by
  rw [keptBound, hp, Finset.sum_pair hne]
  by_contra! hn
  nlinarith [at_height hD hf hγ hhi, one_le_zmult hχ hρ', hf.nonneg 0 le_rfl]

end

variable [nr]
omit ne
include hχ hreal hc hP

/-- The multiplicity hypothesis of `keptBound_pair_neg` is automatic here. -/
theorem keptBound_pair_neg_real (hρ' : @LFunction _ nr (E.χ j) (conj ρ) = 0)
    (hC : -C ≤ Z (conj ρ)) :
    Peak D E j hi - C - D.f 0 / 6 ≤₊ @keptBound _ _ nr D E Sz 0 j :=
  keptBound_pair_neg D hD hf E Sz j hχ hc hP hγ hhi hρ' (zmult_conj hχ hreal ρ).le hC

end GradedNear
