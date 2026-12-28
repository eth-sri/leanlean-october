module
public import CoxeterGrowth.Triangle

public section

/-!
# Growth of the triangle Coxeter groups `(p, q, ∞)`

Proofs of the challenge statements. `CoxeterGrowth.Triangle` defines normal forms ("states") and computes
their generating function. In `growth_series` the group acts on the states by right multiplication, which
identifies spheres with sets of normal forms. The coefficient form `rec` of the growth series then yields
sphere sizes, monotonicity and growth rates.
-/

open PowerSeries Finset Filter Topology CoxeterSystem
namespace TriangleGrowth
-- `X + ⋯ + X ^ (m - 1)`, and the rate equation for `(p, q)` at `t`
local notation "𝒮" m:max x:max => ∑ i ∈ Ico 1 m, x ^ i
local notation "ℰ" p:max q:max t:max => 𝒮 p t⁻¹ * 𝒮 q t⁻¹ = 1
attribute [local simp] Fin.forall_fin_succ sum_range_succ sum_Ico_succ_top zero_pow_eq
/-- **(2) Non-vacuity**: the Coxeter matrix of type `(p, q, ∞)` exists for all `p, q ≥ 2`. -/
theorem triangle_matrix_exists (p q) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ M : CoxeterMatrix (Fin 3), M 0 1 = 0 ∧ M 0 2 = p ∧ M 1 2 = q := by
  use ⟨!![1, 0, p; 0, 1, q; p, q, 1], ?_, ?_, ?_⟩
  all_goals simp [Matrix.IsSymm.ext_iff]
  omega
variable {W W' : Type*} [Group W] [Group W'] {M M' : CoxeterMatrix (Fin 3)}
  (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W') {p q p' q'} (hp : 2 ≤ p) (hq : 2 ≤ q)
  (hpq : (p, q) ≠ (2, 2)) (hpp : p ≤ p') (hqq : q ≤ q') (h01 : M 0 1 = 0) (h02 : M 0 2 = p) (h12 : M 1 2 = q)
  (h01' : M' 0 1 = 0) (h2 : M 0 2 = 2) (h3 : M 1 2 = 3) (τ : ℝ) (hτ : 1 < τ) (hτeq : ℰ p q τ)
  (ρ : ℝ) (hρ : 1 < ρ) (hρ3 : ρ ^ 3 = ρ + 1) (n : ℕ)
-- for the system `cs`: sphere size, growth series, root limit
local notation "𝒩" n:max => Nat.card {w // cs.length w = n}
local notation "𝒲" => PowerSeries.mk fun n => (𝒩 n : ℤ)
local notation "ℛ" t => Tendsto (fun n => (𝒩 n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 t)
section
include hp hq h01 h02 h12
set_option maxHeartbeats 4000000 in
attribute [local grind =] alternatingWord wordProd simple_mul_simple_self mul_assoc mul_one CoxeterMatrix.diagonal pow_zero pow_one length_one Nat.iterate mem_Z Set.BijOn Set.MapsTo Set.InjOn Set.SurjOn in
/-- **(1) The growth series of the triangle Coxeter group `(p, q, ∞)`.** -/
theorem growth_series :
    𝒲 * (1 - 𝒮 p X * 𝒮 q X) = (1 + X) * (∑ i ∈ range p, X ^ i) * ∑ i ∈ range q, X ^ i := by
  subst h02 h12
  have hM : ∀ i ≠ 2, 1 < M i 2 := by simp; omega
  -- spheres are counted by normal forms
  have B n : 𝒩 n = #(Z M 2 n) := by
    clear hp hq
    -- the group element of a state
    let E (x : S) := (x.2.map fun b => cs.wordProd (alternatingWord 2 b.1 b.2)).reverse.prod * cs.simple 2 ^ x.1.toNat
    -- right multiplication by `sᵢ`; `f i ∘ f 2` is rotation by `2`
    let f i x := G M i x (1 - ·)
    have P i k (hk : k ≤ M i 2) x : (f i ∘ f 2)^[k] x = G M i x (· + 2 * k) := by
      induction k generalizing x <;> rcases x with ⟨_, _ | ⟨_, _ | _⟩⟩ <;> grind (splits := 20)
    -- one step: validity, length, involution, evaluation; and only the state of `1` has no descent
    have k x i (h : V M 2 x.2) : let y := f i x; V M 2 y.2 ∧ L y ≤ L x + 1 ∧ f i y = x ∧ E y = E x * cs.simple i ∧ (x = o ∨ L (f (if x.1 then 2 else x.2.head!.1) x) < L x) := by
      and_intros
      on_goal 4 =>
        have s n := And.intro (cs.prod_alternatingWord_eq_prod_alternatingWord_sub i 2 (2 * M i 2 - 3 - n + 1)) (alternatingWord_succ 2 i (n + 1))
        have := s 0
        have := s x.2.head!.2
        have := alternatingWord_succ 2 i 0
        clear s
      all_goals rcases x with ⟨_ | _, _ | ⟨⟨_, _ | _ | _⟩, _ | _⟩⟩ <;> grind (splits := 20)
    -- the `f i` satisfy the Coxeter relations, so `W` acts; `g w` is the normal form of `w`
    let F i := Function.Involutive.toPerm (f i) fun x => by grind
    have h4 : M.IsLiftable F := by
      have h2 i : (F i * F 2) ^ M i 2 = 1 := Equiv.ext fun x => (P i _ le_rfl x).trans (by cases h : x.2 <;> grind : _ = x)
      have h3 i := inv_eq_one.1 ((inv_pow (F 2 * F i) _).symm.trans (h2 i))
      have h i : F i * F i = 1 := Equiv.ext (F i).left_inv
      simp_all [CoxeterMatrix.IsLiftable, M.symmetric 1 0, M.symmetric 2]
    let g w := cs.lift ⟨F, h4⟩ w⁻¹ o
    have : g 1 = o ∧ ∀ i w, g (w * cs.simple i) = f i (g w) := by simp [g, cs.lift_apply_simple h4, -map_inv]; tauto
    have h6 w : let x := g w; V M 2 x.2 ∧ E x = w ∧ L x ≤ cs.length w := by
      obtain ⟨ω, h, rfl⟩ := cs.exists_isReduced w
      rw [h.eq]
      clear h
      induction ω using List.reverseRecOn <;> grind
    have h7 x (h : V M 2 x.2) : ∃ w, g w = x ∧ cs.length w ≤ L x := by
      induction hn : L x using Nat.strong_induction_on generalizing x
      grind [cs.length_mul_simple, (k x 2 h).2.2.2.2, -G]
    exact (show Set.BijOn g {w | _} _ by grind [-Prod]).ncard_eq.trans (Set.ncard_coe_finset _)
  have h := trec M
  simp [Fin.sum_univ_three, B, sum_range_eq_add_Ico, two_pos.trans_le hp, two_pos.trans_le hq] at h ⊢
  grind
/-- Coefficient form of `growth_series`. -/
theorem rec : 𝒩 n = #{z ∈ range q ×ˢ range p ×ˢ range 2 | n = z.2.2 + z.2.1 + z.1} +
    ∑ z ∈ Ico 1 p ×ˢ Ico 1 q with z.1 + z.2 ≤ n, 𝒩 (n - (z.1 + z.2)) := by
  have := congr(coeff n $(growth_series cs hp hq h01 h02 h12))
  rw [mul_sub, sum_mul_sum, add_comm, ← geom_sum_two] at this
  simp only [mul_sum, sum_mul, ← pow_add, mul_one, map_sub, map_sum, coeff_mul_X_pow', coeff_X_pow, coeff_mk, sub_eq_iff_eq_add] at this
  simp only [card_filter, sum_filter, sum_product]
  exact_mod_cast this
include hτ hτeq in
/-- **(16) Growth rate of every member**: `a(n)^{1/n} → τ`, the root of the rate equation. -/
theorem sphere_root_tendsto_rate : ℛ τ := by
  have R := rec cs hp hq h01 h02 h12
  have P n : 0 < 𝒩 n := n.strong_induction_on fun n ih => by
    by_contra h
    simp [R n] at h
    have := h.1 0 0 n
    have := h.2 1 1
    have := ih (n - 2)
    grind
  have h0 := one_pos.trans hτ
  let b n := 𝒩 n * τ⁻¹ ^ n
  have hb n : 0 < b n := by bound [P n]
  have e : (range (p + q)).Nonempty := by grind
  obtain ⟨m, _, hm⟩ := exists_min_image _ b e
  obtain ⟨k, _, hk⟩ := exists_max_image _ b e
  have H n : b n ∈ Set.Icc (b m) (b k) := n.strong_induction_on fun n ih => by
    by_cases n < p + q
    · grind
    rw [show b n = ∑ z ∈ Ico 1 p ×ˢ Ico 1 q, τ⁻¹ ^ (z.1 + z.2) • b (n - (z.1 + z.2)) from ?_]
    · apply (convex_Icc _ _).sum_mem (by bound) (by simpa only [pow_add, sum_product, ← sum_mul_sum])
      grind
    unfold b
    rw [R, filter_false_of_mem (by grind), filter_true_of_mem (by grind)]
    simp [sum_mul]
    congr! 1
    rw [pow_sub₀ _ h0.ne' (by grind)]
    field_simp
  have := ((bdd_le_mul_tendsto_zero (.of_forall fun n => Real.log_le_log (hb m) (H n).1) (.of_forall fun n => Real.log_le_log (hb n) (H n).2) tendsto_inv_atTop_nhds_zero_nat).add_const (Real.log τ)).rexp
  norm_num [Real.exp_log h0] at this
  apply this.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp [Real.rpow_def_of_pos, b, Real.log_mul, P, ne_of_gt, h0]
  field_simp
  simp
include h01'
/-- **(13) Symmetry**: `a_{p,q}(n) = a_{q,p}(n)`. -/
theorem sphere_symm (h02' : M' 0 2 = q) (h12' : M' 1 2 = p) (n) : 𝒩 n = Nat.card {w // cs'.length w = n} := by
  have h := growth_series cs hp hq h01 h02 h12
  rw [mul_right_comm, mul_comm (𝒮 p _), ← growth_series cs' hq hp h01' h02' h12'] at h
  simpa using congr(coeff n $(mul_right_cancel₀ (fun h => by simpa using congr(constantCoeff $h)) h))
include hpp hqq
/-- **(12) Monotonicity** in `(p, q)`: `a_{p,q}(n) ≤ a_{p',q'}(n)` for `p ≤ p'`, `q ≤ q'`. -/
theorem sphere_mono (h02' : M' 0 2 = p') (h12' : M' 1 2 = q') (n) : 𝒩 n ≤ Nat.card {w // cs'.length w = n} := by
  refine n.strong_induction_on fun n ih => ?_
  rw [rec cs hp hq h01 h02 h12, rec cs' (hp.trans hpp) (hq.trans hqq) h01' h02' h12']
  grw [hpp, hqq]
  gcongr
  apply ih
  grind
end
include hρ in
/-- The rate equation of `(2, 3)` is the equation of the plastic number. -/
theorem conv : ℰ 2 3 ρ ↔ ρ ^ 3 = ρ + 1 := by
  simp
  field_simp
  grind
section
include h01
/-- **(5) `(3,3,∞)`.** -/
theorem growth_series_33 (h02 : M 0 2 = 3) (h12 : M 1 2 = 3) : 𝒲 * (1 - X ^ 2 - 2 * X ^ 3 - X ^ 4) = (1 + X) * (1 + X + X ^ 2) ^ 2 := by
  have := growth_series cs Nat.AtLeastTwo.prop Nat.AtLeastTwo.prop h01 h02 h12
  simp at this
  grind
include h2
/-- **(4) `(2,4,∞)`.** -/
theorem growth_series_24 (h12 : M 1 2 = 4) : 𝒲 * (1 - X ^ 2 - X ^ 3 - X ^ 4) = (1 + X) ^ 2 * (1 + X + X ^ 2 + X ^ 3) := by
  have := growth_series cs Nat.AtLeastTwo.prop Nat.AtLeastTwo.prop h01 h2 h12
  simp at this
  grind
include h3
/-- **(3) `(2,3,∞)`.** -/
theorem growth_series_23 : 𝒲 * (1 - X ^ 2 - X ^ 3) = (1 + X) ^ 2 * (1 + X + X ^ 2) := by
  have := growth_series cs Nat.AtLeastTwo.prop Nat.AtLeastTwo.prop h01 h2 h3
  simp at this
  grind
/-- **(6) `(2,3,∞)` sphere sizes**: `1, 3, 5, 7, 9`, then `a(n+5) = a(n+3) + a(n+2)`. -/
theorem sphere23_values : 𝒩 0 = 1 ∧ 𝒩 1 = 3 ∧ 𝒩 2 = 5 ∧ 𝒩 3 = 7 ∧ 𝒩 4 = 9 ∧
      ∀ n, 𝒩 (n + 5) = 𝒩 (n + 3) + 𝒩 (n + 2) := by
  have h := rec cs Nat.AtLeastTwo.prop Nat.AtLeastTwo.prop h01 h2 h3
  simp [card_filter, sum_filter, sum_product, -sum_boole] at h
  have := fun k : Fin 5 => h k
  have := fun n => h (n + 5)
  simp at *
  grind
/-- **(7)** The recursion of (6) fails one step earlier: `a(4) ≠ a(2) + a(1)`. -/
theorem sphere23_rec_fails_at_4 : 𝒩 4 ≠ 𝒩 2 + 𝒩 1 := by
  grind [sphere23_values cs h01 h2 h3]
/-- **(8) Padovan**: `a(n) = Pad(n + 5)` for `n ≥ 2`. -/
theorem sphere23_padovan (pad : ℕ → ℕ) (hp0 : pad 0 = 1) (hp1 : pad 1 = 1) (hp2 : pad 2 = 1)
    (hpr : ∀ n, pad (n + 3) = pad (n + 1) + pad n) (n) (hn : 2 ≤ n) : 𝒩 n = pad (n + 5) := by
  have := sphere23_values cs h01 h2 h3
  induction n using Nat.strong_induction_on with | _ n
  rcases n with _ | _ | _ | _ | _ | n
  iterate 5 grind
  rw [this.2.2.2.2.2]
  grind
include hρ hρ3
/-- **(10) Two-sided growth bound** for `(2,3,∞)`: `2ρⁿ ≤ a(n) ≤ 4ρⁿ`, `n ≥ 2`. -/
theorem sphere23_growth_bounds :
    2 * ρ ^ (n + 2) ≤ 𝒩 (n + 2) ∧ 𝒩 (n + 2) ≤ 4 * ρ ^ (n + 2) := by
  have h := sphere23_values cs h01 h2 h3
  refine n.strong_induction_on fun n ih => ?_
  rcases n with _ | _ | _ | n
  iterate 3 simp [h]; constructor <;> nlinarith [sq_nonneg ρ]
  have := ih n
  have := ih (n + 1)
  have := congr(ρ ^ (n + 2) * $hρ3)
  push_cast [h]
  ring_nf at *
  grind
/-- **(11) Growth rate** of `(2,3,∞)`: `a(n)^{1/n} → ρ`, the plastic number. -/
theorem sphere23_root_tendsto : ℛ ρ :=
  sphere_root_tendsto_rate cs le_rfl Nat.AtLeastTwo.prop h01 h2 h3 ρ hρ ((conv ρ hρ).2 hρ3)
end
include hp hq hpq in
/-- **(15) The rate equation** has exactly one root `τ > 1` for every hyperbolic `(p, q)`. -/
theorem rate_exists_unique : ∃! τ : ℝ, 1 < τ ∧ ℰ p q τ := by
  obtain ⟨M, h⟩ := triangle_matrix_exists p q hp hq
  have L := sphere_root_tendsto_rate M.toCoxeterSystem hp hq h.1 h.2.1 h.2.2
  refine existsUnique_of_exists_of_unique ?_ fun τ τ' h h' => tendsto_nhds_unique (L τ h.1 h.2) (L τ' h'.1 h'.2)
  obtain ⟨x, hx, h⟩ : ∃ x ∈ Set.Ioo (0 : ℝ) 1, 𝒮 p x * 𝒮 q x = 1 := intermediate_value_Ioo zero_le_one (by fun_prop) ⟨by simp, by simp; norm_cast; apply Nat.one_lt_mul_iff.2; grind⟩
  use x⁻¹
  simp_all [one_lt_inv₀]
/-- **(9)** The plastic number exists and is unique. -/
theorem plastic_exists_unique : ∃! ρ : ℝ, 1 < ρ ∧ ρ ^ 3 = ρ + 1 :=
  (existsUnique_congr fun ρ => and_congr_right (conv ρ)).1 (rate_exists_unique le_rfl Nat.AtLeastTwo.prop nofun)
/-- **(20)** The rates tend to `2` as `p, q → ∞`. -/
theorem rate_tendsto_two (σ : ℝ) (hσ : σ < 2) : ∃ N, ∀ p q, N ≤ p → N ≤ q → ∀ τ, 1 < τ → ℰ p q τ → σ < τ := by
  wlog h : 1 < σ
  · use 0
    grind
  have h0 := one_pos.trans h
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hσ) (inv_lt_one_of_one_lt₀ h)
  have h3 : 1 < 𝒮 N.succ σ⁻¹ := by
    have := geom_sum_Ico_mul_neg σ⁻¹ N.succ_pos
    simp [pow_succ] at *
    nlinarith [mul_inv_cancel₀ h0.ne']
  use N.succ
  intro p q hp hq τ hτ he
  by_contra! h'
  apply (one_lt_mul_of_lt_of_le h3 h3.le).not_ge
  grw [← he, ← h', ← h']
  gcongr
include hp hq
include hpq h01 h02 h12 hρ hρ3 in
/-- **(14) The plastic number bounds the whole family from below**: for every hyperbolic
`(p, q, ∞)`, `2ρⁿ ≤ a(n)` for `n ≥ 2`. -/
theorem sphere_ge_plastic : 2 * ρ ^ (n + 2) ≤ 𝒩 (n + 2) := by
  obtain ⟨M₁, h₁⟩ := triangle_matrix_exists 2 3 Nat.AtLeastTwo.prop Nat.AtLeastTwo.prop
  obtain ⟨M₂, h₂⟩ := triangle_matrix_exists 3 2 Nat.AtLeastTwo.prop Nat.AtLeastTwo.prop
  apply (sphere23_growth_bounds M₁.toCoxeterSystem h₁.1 h₁.2.1 h₁.2.2 ρ hρ hρ3 n).1.trans
  norm_cast
  by_cases h : 3 ≤ q
  · exact sphere_mono _ cs le_rfl Nat.AtLeastTwo.prop hp h h₁.1 h₁.2.1 h₁.2.2 h01 h02 h12 _
  rw [sphere_symm _ M₂.toCoxeterSystem le_rfl Nat.AtLeastTwo.prop h₁.1 h₁.2.1 h₁.2.2 h₂.1 h₂.2.1 h₂.2.2]
  exact sphere_mono _ cs Nat.AtLeastTwo.prop le_rfl (by grind) hq h₂.1 h₂.2.1 h₂.2.2 h01 h02 h12 _
include hpp hqq in
/-- **(17) The rate is strictly increasing** in `(p, q)`. -/
theorem rate_lt_rate (hne : (p, q) ≠ (p', q')) (τ τ' : ℝ) (hτ : 1 < τ) (hτ' : 1 < τ')
    (hτeq : ℰ p q τ) (hτeq' : ℰ p' q' τ') : τ < τ' := by
  by_contra! h
  apply (hτeq'.trans_le hτeq.ge).not_gt
  grw [h, h]
  simp only [sum_mul_sum, ← sum_product']
  apply sum_lt_sum_of_subset (i := (p' - 1, q' - 1)) <;> first | bound | grind
include hτ hτeq
/-- **(19)** Every rate is below `2`. -/
theorem rate_lt_two : τ < 2 := by
  by_contra! h
  have H m (hm : 1 < m) : 𝒮 m τ⁻¹ < 1 := by nlinarith [geom_sum_Ico_mul_neg τ⁻¹ hm.le, pow_pos (inv_pos.2 (one_pos.trans hτ)) m, inv_anti₀ two_pos h]
  apply hτeq.ge.not_gt
  grw [H q hq]
  grind
include hρ hρ3
/-- **(18) The plastic number is the minimal rate**: `ρ ≤ τ`, with equality exactly for
`(p, q) = (2, 3)` and `(3, 2)`. -/
theorem plastic_le_rate : ρ ≤ τ ∧ (τ = ρ ↔ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2)) := by
  wlog h : p ≤ q generalizing p q
  · grind [this hq hp (by rwa [mul_comm])]
  by_cases h3 : q = 2
  · subst h3
    obtain rfl := hp.antisymm h
    simp at hτeq
    field_simp at hτeq
    nlinarith
  by_cases h2 : (2, 3) = (p, q)
  · cases h2
    simp [plastic_exists_unique.unique ⟨hτ, (conv τ hτ).1 hτeq⟩ ⟨hρ, hρ3⟩]
  have := rate_lt_rate le_rfl Nat.AtLeastTwo.prop hp (by grind) h2 ρ τ hρ hτ ((conv ρ hρ).2 hρ3) hτeq
  grind
end TriangleGrowth
