module

public import Erdos408.OneSided.Moment.Phased.Rows

/-!
# Ghost rows with prescribed births

PD `mem:ghost-atoms`: a ghost row with prescribed batch primes. If `s` ordered coordinates of
a batch are prescribed, the creation sum `∑_n ∏_x (|cre| ν v₀)^{n_x} / n_x!` only runs over
the batches containing each prescribed prime with its multiplicity, and each prescribed
coordinate costs one atom `|cre| ν v₀ ≤ c ν(p)`.

* `sum_binom_exp_req_le`, `ghost_row_req`: the row sums of the ghost operation of
  `Memory/Ghost.lean` restricted to `n ≥ m` are at most
  `∏_{x hit} (|cre x| ν x v₀)^{m x} exp(v₀ ∑_{hits} |cre| ν) v₀^{size}`, since
  `∑_{n ≥ m} e^n / n! ≤ e^m exp(e)`.
* `card_le_count_of_getElem`, `count_batchPrimes`: if a list takes the value `p` at the
  indices of `T`, then `p` occurs at least `|T|` times; the batch primes count the created
  particles of each prime.
* `sum_chainGhost_pres_le`: the weighted row sums of a chain ghost against the prescription
  indicators `∏_k [β_k = π_k]` of its batch indices are at most `∏_k atomCost(π_k)` times the
  row factor `exp(v₀ ∑_{hits} |cre| ν)`. A hitting particle is determined by its prime, so the
  required multiplicities live on the hitting particles.
-/

public section

namespace Erdos408.OneSided

open Finset

section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Required births in the ghost operation -/

omit [Fintype X] [DecidableEq X] in
/-- The per-particle sum with at least `m` births: the binomial theorem in the first variable
and the tail of the exponential series in the second. For a particle that cannot hit, only
`(0, 0)` survives. -/
theorem sum_binom_exp_req_le {B s m } {a b e : ℝ} (P) [Decidable P] (ha : 0 ≤ a)
    (hb : 0 ≤ b) (he : 0 ≤ e) (hab : a + b ≤ 1) (hs : s ≤ B) (hP : ¬P → s = 0) :
    ∑ d ∈ range (B + 1), ∑ n ∈ range (B + 1),
        (if d ≤ s ∧ (P ∨ n = 0) then
          s.choose d * a ^ d * b ^ (s - d) * (e ^ n / n.factorial) else 0) *
          (if m ≤ n then 1 else 0) ≤
      if P then e ^ m * Real.exp e else 1 := by
  by_cases hP' : P
  · simp only [hP', true_or, and_true, ite_true]
    rw [sum_congr rfl (show ∀ d ∈ range (B + 1), ∑ n ∈ range (B + 1), (if d ≤ s then s.choose d * a ^ d * b ^ (s - d) * (e ^ n / n.factorial) else 0) * (if m ≤ n then 1 else 0) = (if d ≤ s then s.choose d * a ^ d * b ^ (s - d) else 0) * ∑ n ∈ range (B + 1), e ^ n / n.factorial * if m ≤ n then 1 else 0 by
        intro d _
        rw [mul_sum]
        simp), ← sum_mul, show ∑ d ∈ range (B + 1), (if d ≤ s then s.choose d * a ^ d * b ^ (s - d) else 0) = (a + b) ^ s by
        rw [← sum_filter, add_pow]
        have : (range (B + 1)).filter (· ≤ s) = range (s + 1) := by
          grind
        grind]
    calc _
        ≤ _ :=
          mul_le_mul (pow_le_one₀ (add_nonneg ha hb) hab) (by
              set g : ℕ → ℝ := fun k => e ^ k / k.factorial with hg
              calc _
                  ≤ _ := sum_le_sum (by
                      intro n _
                      split_ifs with hmn
                      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
                        rw [Nat.add_sub_cancel_left, hg, mul_one, one_mul, pow_add, mul_div_assoc]
                        refine mul_le_mul_of_nonneg_left
                          (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) (by positivity)
                        exact_mod_cast Nat.factorial_le (Nat.le_add_left k m)
                      · simp)
                _ = e ^ m * ∑ n ∈ range (B + 1), (if m ≤ n then 1 else 0) * g (n - m) := (mul_sum _ _ _).symm
                _ ≤ _ := mul_le_mul_of_nonneg_left (show ∑ n ∈ range (B + 1), (if m ≤ n then 1 else 0) * g _ ≤ ∑ k ∈ range (B + 1), g k by
                    simp only [ite_mul, one_mul, zero_mul]
                    rw [← sum_filter, ← sum_image (g := fun n => n - m) (f := g) fun n hn n' hn' h => by
                      grind]
                    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => (fun k => by positivity) k
                    grind) (by positivity)
                _ ≤ _ :=
                    mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg he _) (by positivity))
            (sum_nonneg fun n _ => mul_nonneg (by positivity) (by positivity))
            zero_le_one
      _ = _ := one_mul _
  · -- the requirement only removes terms
    have h := sum_binom_exp_le (B := B) P ha hb he hab hs hP
    simp only [hP', ↓reduceIte] at h ⊢
    refine le_trans (sum_le_sum fun d _ => sum_le_sum fun n _ => ?_) h
    refine mul_le_of_le_one_right ?_ (by grind)
    positivity

variable {hit : X → Prop} [DecidablePred hit] {ν : X → ℝ} {del surv : ℝ} {cre : X → ℝ}

/-- **The ghost rows with required births**: restricted to the choices with at least `m x`
births of each particle `x`, the weighted row sums are at most
`∏_{x hit} (|cre x| ν x v₀)^{m x} exp(v₀ ∑_{hits} |cre| ν) v₀^{size(S)}`. -/
theorem ghost_row_req (hν : ∀ x, 0 ≤ ν x) (hsurv : 0 ≤ surv) {v₀ } (hv₀ : 0 < v₀)
    (hdel : surv + |del| / v₀ ≤ 1) (m : X → ℕ) {B } (S) :
    ∑ c ∈ multBox B ×ˢ multBox B,
        ‖ghostCoef hit ν del surv cre B S c‖ * (∏ x, if m x ≤ c.2 x then (1 : ℝ) else 0) *
          v₀ ^ memSize (ghostOut hit B S c).1 ≤
      (∏ x, if hit x then (|cre x| * ν x * v₀) ^ m x else 1) *
        (Real.exp (v₀ * ∑ x with hit x, |cre x| * ν x) * v₀ ^ memSize S.1) := by
  -- the per-particle bound `G`, with the requirement
  set G : X → ℕ → ℕ → ℝ := fun x d n =>
    (if d ≤ hitPart hit S.1 x ∧ (hit x ∨ n = 0) then
      (hitPart hit S.1 x).choose d * (|del| / v₀) ^ d * surv ^ (hitPart hit S.1 x - d) *
        ((|cre x| * ν x * v₀) ^ n / n.factorial)
    else 0) * if m x ≤ n then 1 else 0 with hG
  have hG0 : ∀ x d n, 0 ≤ G x d n := by
    intro x d n
    simp only [hG]
    refine mul_nonneg ?_ (by positivity)
    split_ifs
    · have := hν x
      positivity
    · exact le_rfl
  -- each choice is bounded by `v₀^{size(S)} ∏_x G`
  calc _
      ≤ _ :=
        sum_le_sum (show ∀ c ∈ multBox B ×ˢ multBox B, ‖ghostCoef hit ν del surv cre B S c‖ * (∏ x, if m x ≤ c.2 x then 1 else 0) * v₀ ^ memSize (ghostOut hit B S c).1 ≤ v₀ ^ memSize S.1 * ∏ x, G x _ (c.2 x) by
            intro c _
            by_cases hc : GhostValid hit B S.1 c
            · rw [norm_ghostCoef hν hsurv S hc, ghostOut, dite_eq_left hc]
              simp only [memSize]
              rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib,
                ← prod_mul_distrib, ← prod_mul_distrib]
              refine le_of_eq (prod_congr rfl fun x _ => ?_)
              have hd := hc.1 x
              have hn : hit x ∨ c.2 x = 0 := by
                by_cases hx : hit x
                · exact Or.inl hx
                · exact Or.inr (hc.2.1 x hx)
              have hhs : hitPart hit S.1 x ≤ S.1 x := by
                unfold hitPart; grind
              rw [hG]
              dsimp only
              rw [ite_eq_left (show c.1 x ≤ hitPart hit S.1 x ∧ (hit x ∨ c.2 x = 0) from ⟨hd, hn⟩)]
              obtain ⟨r, hr⟩ : ∃ r, S.1 x = r + c.1 x := ⟨S.1 x - c.1 x, by omega⟩
              rw [hr, show r + c.1 x - c.1 x + c.2 x = r + c.2 x by omega, pow_add, pow_add]
              have hv : v₀ ≠ 0 := hv₀.ne'
              simp only [div_pow, mul_pow]
              field_simp
            · rw [ghostCoef, ite_eq_right hc, norm_zero, zero_mul, zero_mul]
              exact mul_nonneg (pow_nonneg hv₀.le _) (prod_nonneg fun x _ => hG0 x _ _))
    _ = v₀ ^ memSize S.1 * ∏ x, ∑ d ∈ range (B + 1), ∑ n ∈ range (B + 1), G x d n := by
        rw [← mul_sum, sum_multBox_prod]
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀
          (fun x _ => sum_nonneg fun d _ => sum_nonneg fun n _ => hG0 x d n)
          (fun x _ => (show ∀ x, ∑ d ∈ range (B + 1), ∑ n ∈ range (B + 1), G x d n ≤ if hit x then (|cre x| * ν x * v₀) ^ m x * Real.exp (|cre x| * ν x * v₀) else 1 by
              intro x
              refine sum_binom_exp_req_le (hit x) (div_nonneg (abs_nonneg _) hv₀.le) hsurv
                (by have := hν x; positivity) (by linarith) (by
                    have := mem_memStates.1 S.2
                    have := le_memSize S.1 x
                    unfold hitPart
                    grind) fun hx => ?_
              simp [hitPart, hx]) x)) (pow_nonneg hv₀.le _)
    _ = _ := by
        simp only [show ∀ x, (if hit x then (|cre x| * ν x * v₀) ^ m x * Real.exp (|cre x| * ν x * v₀) else 1) = (if hit x then (|cre x| * ν x * v₀) ^ m x else 1) * if hit x then Real.exp (|cre x| * ν x * v₀) else 1 by grind, prod_mul_distrib]
        rw [prod_ite (fun x => Real.exp (|cre x| * ν x * v₀)), prod_const_one, mul_one,
          ← Real.exp_sum, mul_sum]
        grind

end

/-! ### Prescribed indices of a list -/

/-- If a list takes the value `p` at every index of `T`, then `p` occurs at least `|T|`
times. -/
theorem card_le_count_of_getElem {p : ℕ} :
    ∀ (l : List ℕ) (T : Finset ℕ), (∀ k ∈ T, l[k]? = some p) → T.card ≤ l.count p
  | [], T, hT => by
    have hT0 : T = ∅ := by grind
    grind
  | a :: l, T, hT => by
    -- the indices after the head shift down by one
    have hT' : ∀ k ∈ (T.erase 0).image (· - 1), l[k]? = some p := by
      grind
    have hinj : Set.InjOn (· - 1) ((T.erase 0 : Finset ℕ) : Set ℕ) := fun k hk k' hk' h => by
      grind
    have ih := card_le_count_of_getElem l _ hT'
    rw [card_image_of_injOn hinj] at ih
    rw [List.count_cons]
    by_cases h0 : 0 ∈ T
    · grind
    · rw [erase_eq_of_notMem h0] at ih
      omega

variable {K : ℕ}

section

variable {x : ℝ} {d : Data K} {B : ℕ}

/-- The batch primes count the created particles of each prime:
`#{p in the batch} = ∑_{x : x.prime = p} n(x)`. -/
theorem count_batchPrimes (n) (p) :
    (batchPrimes x d n).count p = ∑ xp : Particle x d, if xp.1.1 = p then n xp else 0 := by
  rw [batchPrimes, ← Multiset.coe_count, Multiset.sort_eq, Multiset.count_sum']
  exact sum_congr rfl fun xp _ => Multiset.count_replicate _ _ _

variable {z : ℤ × ℤ}

/-- Two particles hitting the same position with the same prime are equal: the line of a
hitting particle is `[z]_p`. -/
theorem hitsAt_eq_of_prime {xp yp } (hx : HitsAt x d z xp)
    (hy : HitsAt x d z yp) (h : xp.1.1 = yp.1.1) : xp = yp := by
  refine Subtype.ext (Prod.ext h ?_)
  rw [← hx, ← hy, h]

/-- For a valid ghost choice, the batch contains each prime with the multiplicity of the
hitting particle of that prime, or not at all. -/
theorem count_batchPrimes_of_valid {S }
    {c : GhostChoice x d} (hc : GhostValid (HitsAt x d z) B S c) (p) :
    (batchPrimes x d c.2).count p ≤ 0 ∨
      ∃ xp, HitsAt x d z xp ∧ xp.1.1 = p ∧ (batchPrimes x d c.2).count p = c.2 xp := by
  rw [count_batchPrimes]
  by_cases hex : ∃ xp, HitsAt x d z xp ∧ xp.1.1 = p
  · obtain ⟨xp, hxp, rfl⟩ := hex
    refine Or.inr ⟨xp, hxp, rfl, ?_⟩
    rw [sum_eq_single xp]
    · simp
    · intro yp _ hne
      refine ite_eq_right_iff.2 fun hp => ?_
      by_cases hyp : HitsAt x d z yp
      · exact absurd (hitsAt_eq_of_prime hyp hxp hp) hne
      · exact hc.2.1 yp hyp
    simp
  · refine Or.inl (le_of_eq (sum_eq_zero fun yp _ => ite_eq_right_iff.2 fun hp => ?_))
    by_contra hne
    exact hex ⟨yp, by_contra fun hyp => hne (hc.2.1 yp hyp), hp⟩
