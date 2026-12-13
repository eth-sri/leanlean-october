module

public import Erdos408.OneSided.Moment.Phased.Edge
public import Erdos408.OneSided.Moment.Phased.Rows

/-!
# Edge rows with prescribed births

PD `mem:edge-atoms`: an edge row with prescribed fresh labels. Fix all labels first; the
targets then contribute the kernel bound of `sum_crudeKernel_le` uniformly in the labels. A
group whose label is prescribed to be the fresh prime `p` contributes the atom `ν(p)`, and a
free group contributes `∑_p (2 S(p, ·) + ν(p)) ≤ 2B + 4`.

* `memSize_chainEdgeOut_le`: an edge stores at most `K` particles, so the memory grows by at
  most `K`.
* `sum_chainEdge_pres_le`: the weighted row sums of the edge against the prescription
  indicators `∏_i [β_i = π_i]` of its labels, with weight `v₀^{size}`, are at most
  `v₀^K 2^K (2B + 4)^K 16 (1 + 52 L^{3A₀}) ∏_i atomCost(π_i) v₀^{size}`.
-/

@[expose] public noncomputable section

namespace Erdos408.OneSided

section
open Finset
variable {K : ℕ}

section EdgeAtoms
variable {q A₀ x : ℝ} {d : Data K} {Y d₀ u v r : ℝ} {B N : ℕ}

/-- An edge stores at most `K` particles: the memory after the edge has size at most the size
before it plus `K`. -/
theorem memSize_chainEdgeOut_le (s : ChainState x d Y d₀ u v r B)
    (c : EdgeChoice x d Y d₀ u v r) :
    memSize (chainEdgeOut x d Y d₀ u v r B s c).2.2.1 ≤ memSize s.2.2.1 + K := by
  classical
  unfold chainEdgeOut
  split_ifs with hv
  · -- removals only decrease the size, and the stored particles number at most `|S| ≤ K`
    change memSize (edgeMem s c) ≤ _
    have hstored : ∑ xp : Particle x d, (c.2.1.filter fun i => edgeStored s c i = xp.1).card ≤
        K := by
      simp only [card_filter]
      rw [sum_comm]
      calc _
          ≤ ∑ _i ∈ c.2.1, 1 := sum_le_sum fun i _ => by
            rw [← card_filter]
            exact card_le_one.2 fun a ha b hb =>
              Subtype.ext <| mem_filter.1 ha |>.2.symm.trans (mem_filter.1 hb).2
        _ = c.2.1.card := by simp
        _ ≤ K := card_le_univ _ |>.trans_eq (Fintype.card_fin K)
    calc _
        ≤ ∑ xp : Particle x d,
            (s.2.2.1 xp + (c.2.1.filter fun i => edgeStored s c i = xp.1).card) :=
          sum_le_sum fun xp _ => by unfold edgeMem; omega
      _ ≤ _ := by
          rw [sum_add_distrib]
          exact Nat.add_le_add_left hstored _
  simp

/-- **The edge rows with prescribed labels** (PD `mem:edge-atoms`): with weight `v₀^{size}`,
the absolute edge coefficients against `∏_i [β_i = π_i]` sum to at most
`v₀^K 2^K (2B + 4)^K 16 (1 + 52 L^{3A₀}) ∏_i atomCost(π_i)` times the weight of the source. A
group prescribed to the prime `p` is a fresh draw of `p`, of weight `ν(p)`. -/
theorem sum_chainEdge_pres_le (hq : 0 < q) (hq₁ : q < 1) (hd₀ : 0 < d₀) (hY : 1 ≤ Y)
    (hU : 0 < d₀ * Y * d.Hm) (hL : 0 < Real.log x) (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (hνi : ∀ i, ∑ p ∈ band x <| d.a i, primeWeight q x d N p ≤ 4)
    (hV : ∀ i, ∀ p ∈ band x <| d.a i, 1 / 2 ≤ primeMass x d p) {v₀ c₀ : ℝ} (hv₀ : 1 ≤ v₀)
    (hc₀ : 1 ≤ c₀) (π : Fin K → Option ℕ) (s : ChainState x d Y d₀ u v r B) :
    ∑ c ∈ edgeChoices x d Y d₀ u v r, ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N s c‖ *
        (∏ i, presInd (π i) (if c.2.2.2.1 i |>.2 then none else some (c.2.2.2.1 i).1)) *
        v₀ ^ memSize (chainEdgeOut x d Y d₀ u v r B s c).2.2.1 ≤
      v₀ ^ K * 2 ^ K * (2 * B + 4) ^ K * (16 * (1 + 52 * Real.log x ^ (3 * A₀))) *
        (∏ i, atomCost c₀ (primeWeight q x d N) (π i)) * v₀ ^ memSize s.2.2.1 := by
  classical
  set M := padCount x with hM
  set r₀ := (((M + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 with hr₀
  set Kz := 16 * (1 + 52 * Real.log x ^ (3 * A₀)) with hKz
  set ω : ℕ × Bool → ℝ := fun pf =>
    if pf.2 then 2 * primeMult x d s.2.2.1 pf.1 else primeWeight q x d N pf.1 with hω
  set β : ℕ × Bool → Option ℕ := fun pf => if pf.2 then none else some pf.1 with hβ
  set Dσ : (Fin K → Equiv.Perm (Fin <| M + 1)) → ℕ :=
    fun σ => ∏ i, ∏ h : Fin M, s.2.1.1 i (σ i h.castSucc) with hDσ
  set bσ : (Fin K → Equiv.Perm (Fin <| M + 1)) → ℕ :=
    fun σ => ∏ i, s.2.1.1 i (σ i <| Fin.last M) with hbσ
  set F : (Fin K → Equiv.Perm (Fin <| M + 1)) → ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) →
      (Fin K → ℕ × Bool) → ℝ := fun σ z' lab =>
    r₀ * (∏ i, ω (lab i) * presInd (π i) (β <| lab i)) *
      crudeKernel A₀ x Y (Dσ σ) (bσ σ) (∏ i, (lab i).1)
        (s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1) with hF
  set W := v₀ ^ K * v₀ ^ memSize s.2.2.1 with hWdef
  have hv0 : 0 ≤ v₀ := by linarith
  have hW0 : 0 ≤ W := by positivity
  have hr0 : 0 ≤ r₀ := by positivity
  have hω0 : ∀ pf, 0 ≤ ω pf := fun pf => by
    simp only [hω]
    split_ifs
    exacts [mul_nonneg (by norm_num) (primeMult_nonneg _ _), hν _]
  have hD0 : ∀ σ, 0 < Dσ σ := fun σ =>
    prod_pos fun i _ => prod_pos fun h _ =>
      TypeII.band_prime (mem_band_of_mem_lists s.2.1.2 i _) |>.pos
  -- the pointwise bound
  have hpt : ∀ c ∈ edgeChoices x d Y d₀ u v r,
      ‖chainEdgeCoef q A₀ x d Y d₀ u v r B N s c‖ *
          (∏ i, presInd (π i) (β <| c.2.2.2.1 i)) *
          v₀ ^ memSize (chainEdgeOut x d Y d₀ u v r B s c).2.2.1 ≤
        W * F c.1 c.2.2.1 c.2.2.2.1 := by
    intro c hc
    have hpres0 : 0 ≤ ∏ i, presInd (π i) (β <| c.2.2.2.1 i) :=
      prod_nonneg fun i _ => presInd_nonneg _ _
    -- the crude weight is at most `∏_i ω`
    have hwt : crudeWeight q x d Y d₀ u v r B N s c ≤ ∏ i, ω (c.2.2.2.1 i) := by
      refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
      · split_ifs
        · exact div_nonneg (sum_nonneg fun xp _ => by split_ifs <;> positivity)
            (sum_nonneg fun i _ => by
              split_ifs
              · exact sum_nonneg fun p _ => by positivity
              · exact le_rfl)
        · exact hν _
      · have hVi := hV i _ <| mem_band_of_mem_edgeChoices hc i
        simp only [hω]
        split_ifs with hf
        · have hnum : (∑ xp : Particle x d,
              if xp.1 = edgePromoted c i then (s.2.2.1 xp : ℝ) else 0) ≤
                primeMult x d s.2.2.1 (c.2.2.2.1 i).1 := by
            refine sum_le_sum fun xp _ => ?_
            split_ifs with h₁ h₂ h₂
            · exact le_rfl
            · exact absurd (congrArg Prod.fst h₁) h₂
            · positivity
            · exact le_rfl
          rw [div_le_iff₀ <| by linarith]
          have hm0 := primeMult_nonneg s.2.2.1 (c.2.2.2.1 i).1
          exact le_trans hnum <| le_trans (by linarith) <| mul_le_mul_of_nonneg_left hVi <| by linarith
        · exact le_rfl
    have hcoef := norm_chainEdgeCoef_le_crude (A₀ := A₀) hq hq₁ hd₀ hν s c |>.trans
      <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwt hr0)
        <| crudeKernel_nonneg _ _ _ _ _ _ _
    have hsize : v₀ ^ memSize (chainEdgeOut x d Y d₀ u v r B s c).2.2.1 ≤ W := by
      rw [hWdef, ← pow_add, add_comm]
      exact pow_le_pow_right₀ hv₀ <| memSize_chainEdgeOut_le s c
    calc _
        ≤ _ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcoef hpres0) hsize (pow_nonneg hv0 _)
            <| mul_nonneg (mul_nonneg (mul_nonneg hr0 <| prod_nonneg fun i _ => hω0 _)
              <| crudeKernel_nonneg _ _ _ _ _ _ _) hpres0
      _ = _ := by
          have hD : edgePad s c = Dσ c.1 := rfl
          have hb : ∏ i, edgeSrc s c i (Fin.last _) = bσ c.1 := rfl
          have hdet : edgeDet s c = s.1.1.1 * c.2.2.1.1.2 - s.1.1.2 * c.2.2.1.1.1 := rfl
          rw [hD, hb, hdet]
          simp only [hF, prod_mul_distrib]
          ring
  -- each label sum is at most `(2B + 4) atomCost(π_i)`
  have hlab : ∀ i, ∑ pf ∈ band x (d.a i) ×ˢ (univ : Finset Bool),
      ω pf * presInd (π i) (β pf) ≤ (2 * B + 4) * atomCost c₀ (primeWeight q x d N) (π i) := by
    intro i
    cases hπ : π i with
    | none =>
      simp only [presInd_none, mul_one, atomCost, Option.elim]
      rw [sum_product]
      simp only [Fintype.sum_bool, hω, ite_true, Bool.false_eq_true, ite_false, sum_add_distrib,
        ← mul_sum]
      have h₁ := sum_primeMult_le s.2.2.1 <| band x <| d.a i
      have h₂ : (memSize s.2.2.1 : ℝ) ≤ B := by exact_mod_cast mem_memStates.1 s.2.2.2
      linarith [hνi i]
    | some p =>
      -- only the fresh draw of `p` survives
      simp only [presInd_some, atomCost, Option.elim]
      rw [sum_product]
      simp only [Fintype.sum_bool, hβ, ite_true, Bool.false_eq_true, ite_false,
        reduceCtorEq, mul_zero, Option.some.injEq, hω, zero_add, mul_ite, mul_one,
        sum_ite_eq']
      exact le_trans (by
            split_ifs
            exacts [le_rfl, hν p]) <| le_of_le_of_eq (le_mul_of_one_le_left (hν p) <| one_le_mul_of_one_le_of_one_le (by linarith [(B.cast_nonneg : (0 : ℝ) ≤ B)]) hc₀) <| mul_assoc _ _ _
  -- the inner sum over the target, the labels and `σ'`
  have hinner : ∀ σ, ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
      ∑ lab ∈ Fintype.piFinset fun i => band x (d.a i) ×ˢ (univ : Finset Bool),
        ∑ _σ' : Fin K → Equiv.Perm (Fin <| M + 1), F σ z' lab ≤
          (((M + 1).factorial ^ K : ℕ) : ℝ) * (r₀ * ((2 * B + 4) ^ K * Kz *
            ∏ i, atomCost c₀ (primeWeight q x d N) (π i))) := by
    intro σ
    simp only [sum_const, card_univ, nsmul_eq_mul, show (Fintype.card (Fin K → Equiv.Perm (Fin <| M + 1)) : ℝ) =
        (((M + 1).factorial ^ K : ℕ) : ℝ) by
      simp [Fintype.card_perm]]
    rw [sum_comm]
    simp only [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ <| by positivity
    calc _
        ≤ ∑ lab ∈ Fintype.piFinset fun i => band x (d.a i) ×ˢ (univ : Finset Bool),
            r₀ * (∏ i, ω (lab i) * presInd (π i) (β <| lab i)) * Kz := by
          refine sum_le_sum fun lab _ => ?_
          simp only [hF, ← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (sum_crudeKernel_le A₀ hL hY hU s.1.2 (hD0 σ) _ _)
            <| mul_nonneg hr0 <| prod_nonneg fun i _ =>
              mul_nonneg (hω0 _) <| presInd_nonneg _ _
      _ ≤ r₀ * Kz * ∏ i, ((2 * (B : ℝ) + 4) * atomCost c₀ (primeWeight q x d N) (π i)) :=
        le_of_eq_of_le (by
          rw [prod_univ_sum, mul_sum]
          exact sum_congr rfl fun lab _ => by ring) <| mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => sum_nonneg fun pf _ =>
            mul_nonneg (hω0 pf) <| presInd_nonneg _ _) fun i _ => hlab i)
            <| mul_nonneg hr0 <| by positivity
      _ = _ := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
          ring
  calc _
      ≤ _ := sum_le_sum hpt
    _ ≤ W * ∑ _σ : Fin K → Equiv.Perm (Fin <| M + 1), ∑ _st : Finset (Fin K),
          (((M + 1).factorial ^ K : ℕ) : ℝ) * (r₀ * ((2 * B + 4) ^ K * Kz *
            ∏ i, atomCost c₀ (primeWeight q x d N) (π i))) :=
      le_of_eq_of_le (by
        rw [← mul_sum]
        simp only [edgeChoices, sum_product]
        rfl) <| mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => sum_le_sum fun _ _ => hinner σ) hW0
    _ = _ := by
        have hf : (((M + 1).factorial ^ K : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_finset, Fintype.card_fin,
          hr₀, hWdef]
        rw [show (Fintype.card (Fin K → Equiv.Perm (Fin <| M + 1)) : ℝ) =
          (((M + 1).factorial ^ K : ℕ) : ℝ) by simp [Fintype.card_perm]]
        field_simp
        push_cast
        ring

end EdgeAtoms

end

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

/-! ### Required births in the ghost operation -/

open Finset

section Generic
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The tail of the exponential series: `∑_{n ≤ B, n ≥ m} e^n / n! ≤ e^m exp(e)`. -/
theorem sum_exp_tail_le {B m : ℕ} {e : ℝ} (he : 0 ≤ e) :
    ∑ n ∈ range <| B + 1, e ^ n / n.factorial * (if m ≤ n then 1 else 0) ≤ e ^ m * Real.exp e := by
  set g : ℕ → ℝ := fun k => e ^ k / k.factorial with hg
  -- each term is at most `e^m g(n - m)`
  have hpt : ∀ n ∈ range <| B + 1, e ^ n / n.factorial * (if m ≤ n then 1 else 0) ≤
      e ^ m * ((if m ≤ n then 1 else 0) * g (n - m)) := by
    intro n _
    split_ifs with hmn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [Nat.add_sub_cancel_left, hg, mul_one, one_mul, pow_add, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) <| by positivity
      exact_mod_cast Nat.factorial_le <| Nat.le_add_left k m
    · simp
  -- the shifted terms are a part of the exponential series
  have hshift : ∑ n ∈ range <| B + 1, (if m ≤ n then 1 else 0) * g (n - m) ≤
      ∑ k ∈ range <| B + 1, g k := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter, ← sum_image (g := fun n => n - m) (f := g) fun n hn n' hn' h => by
      grind]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => (fun k => by positivity) k
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hk
    simp only [mem_filter, mem_range] at hn ⊢
    omega
  exact le_trans
    (le_of_le_of_eq (sum_le_sum hpt) (mul_sum _ _ _).symm)
    <| le_trans (mul_le_mul_of_nonneg_left hshift <| by positivity) <| mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg he _) <| by positivity

omit [Fintype X] [DecidableEq X] in
/-- The per-particle sum with at least `m` births: the binomial theorem in the first variable
and the tail of the exponential series in the second. For a particle that cannot hit, only
`(0, 0)` survives. -/
theorem sum_binom_exp_req_le {B s m : ℕ} {a b e : ℝ} (P : Prop) [Decidable P] (ha : 0 ≤ a)
    (hb : 0 ≤ b) (he : 0 ≤ e) (hab : a + b ≤ 1) (hs : s ≤ B) (hP : ¬P → s = 0) :
    ∑ d ∈ range <| B + 1, ∑ n ∈ range <| B + 1,
        (if d ≤ s ∧ (P ∨ n = 0) then
          s.choose d * a ^ d * b ^ (s - d) * (e ^ n / n.factorial) else 0) *
          (if m ≤ n then 1 else 0) ≤
      if P then e ^ m * Real.exp e else 1 := by
  by_cases hP' : P
  · simp only [hP', true_or, and_true, ite_true]
    have h₁ : ∀ d ∈ range <| B + 1, ∑ n ∈ range <| B + 1,
        (if d ≤ s then s.choose d * a ^ d * b ^ (s - d) * (e ^ n / n.factorial) else 0) *
          (if m ≤ n then 1 else 0) =
        (if d ≤ s then s.choose d * a ^ d * b ^ (s - d) else 0) *
          ∑ n ∈ range <| B + 1, e ^ n / n.factorial * (if m ≤ n then 1 else 0) := by
      intro d _
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    rw [sum_congr rfl h₁, ← sum_mul]
    -- the binomial theorem
    have h₂ : ∑ d ∈ range <| B + 1, (if d ≤ s then s.choose d * a ^ d * b ^ (s - d) else 0) =
        (a + b) ^ s := by
      rw [← sum_filter, add_pow]
      rw [show (range <| B + 1).filter (· ≤ s) = range (s + 1) by
        ext d; simp only [mem_filter, mem_range]; omega]
      exact sum_congr rfl fun d _ => by ring
    rw [h₂]
    exact le_of_le_of_eq (mul_le_mul (pow_le_one₀ (add_nonneg ha hb) hab) (sum_exp_tail_le he)
            (sum_nonneg fun n _ => mul_nonneg (by positivity) <| by split_ifs <;> norm_num)
            zero_le_one)
      <| one_mul _
  · -- the requirement only removes terms
    have h := sum_binom_exp_le (B := B) P ha hb he hab hs hP
    simp only [hP', ↓reduceIte] at h ⊢
    refine le_trans (sum_le_sum fun d _ => sum_le_sum fun n _ => ?_) h
    refine mul_le_of_le_one_right ?_ <| by split_ifs <;> norm_num
    split_ifs
    · positivity
    · exact le_rfl

variable {hit : X → Prop} [DecidablePred hit] {ν : X → ℝ} {del surv : ℝ} {cre : X → ℝ}

/-- **The ghost rows with required births**: restricted to the choices with at least `m x`
births of each particle `x`, the weighted row sums are at most
`∏_{x hit} (|cre x| ν x v₀)^{m x} exp(v₀ ∑_{hits} |cre| ν) v₀^{size(S)}`. -/
theorem ghost_row_req (hν : ∀ x, 0 ≤ ν x) (hsurv : 0 ≤ surv) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (hdel : surv + |del| / v₀ ≤ 1) (m : X → ℕ) {B : ℕ} (S : MemState X B) :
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
    else 0) * (if m x ≤ n then 1 else 0) with hG
  have hG0 : ∀ x d n, 0 ≤ G x d n := by
    intro x d n
    simp only [hG]
    refine mul_nonneg ?_ <| by split_ifs <;> norm_num
    split_ifs
    · have := hν x
      positivity
    · exact le_rfl
  -- each choice is bounded by `v₀^{size(S)} ∏_x G`
  have hterm : ∀ c ∈ multBox B ×ˢ multBox B,
      ‖ghostCoef hit ν del surv cre B S c‖ * (∏ x, if m x ≤ c.2 x then (1 : ℝ) else 0) *
          v₀ ^ memSize (ghostOut hit B S c).1 ≤
        v₀ ^ memSize S.1 * ∏ x, G x (c.1 x) (c.2 x) := by
    intro c _
    by_cases hc : GhostValid hit B S.1 c
    · rw [norm_ghostCoef hν hsurv S hc, ghostOut, dite_eq_left hc]
      simp only [memSize]
      rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib,
        ← prod_mul_distrib, ← prod_mul_distrib]
      refine le_of_eq <| prod_congr rfl fun x _ => ?_
      have hd := hc.1 x
      have hn : hit x ∨ c.2 x = 0 := by
        by_cases hx : hit x
        · exact Or.inl hx
        · exact Or.inr <| hc.2.1 x hx
      have hhs : hitPart hit S.1 x ≤ S.1 x := by
        unfold hitPart; split_ifs <;> omega
      rw [hG]
      dsimp only
      rw [ite_eq_left <| show c.1 x ≤ hitPart hit S.1 x ∧ (hit x ∨ c.2 x = 0) from ⟨hd, hn⟩]
      obtain ⟨r, hr⟩ : ∃ r, S.1 x = r + c.1 x := ⟨S.1 x - c.1 x, by omega⟩
      rw [hr, show r + c.1 x - c.1 x + c.2 x = r + c.2 x by omega, pow_add, pow_add]
      simp only [div_pow, mul_pow]
      field_simp
    · rw [ghostCoef, ite_eq_right hc, norm_zero, zero_mul, zero_mul]
      exact mul_nonneg (pow_nonneg hv₀.le _) <| prod_nonneg fun x _ => hG0 x _ _
  -- sum over the box, factor over particles, and bound each factor
  have hfac : ∀ x, ∑ d ∈ range <| B + 1, ∑ n ∈ range <| B + 1, G x d n ≤
      if hit x then (|cre x| * ν x * v₀) ^ m x * Real.exp (|cre x| * ν x * v₀) else 1 := by
    intro x
    have hhB : hitPart hit S.1 x ≤ B := by
      have := mem_memStates.1 S.2
      have := le_memSize S.1 x
      unfold hitPart; split_ifs <;> omega
    refine sum_binom_exp_req_le (hit x) (div_nonneg (abs_nonneg _) hv₀.le) hsurv
      (by have := hν x; positivity) (by linarith) hhB fun hx => ?_
    simp [hitPart, hx]
  calc _ ≤ v₀ ^ memSize S.1 * ∏ x, ∑ d ∈ range <| B + 1, ∑ n ∈ range <| B + 1, G x d n :=
      le_of_le_of_eq (sum_le_sum hterm) <| by
        rw [← mul_sum, sum_multBox_prod]
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀
          (fun x _ => sum_nonneg fun d _ => sum_nonneg fun n _ => hG0 x d n)
          fun x _ => hfac x) <| pow_nonneg hv₀.le _
    _ = _ := by
        have hsplit : ∀ x, (if hit x then
            (|cre x| * ν x * v₀) ^ m x * Real.exp (|cre x| * ν x * v₀) else 1) =
            (if hit x then (|cre x| * ν x * v₀) ^ m x else 1) *
              (if hit x then Real.exp <| |cre x| * ν x * v₀ else 1) := fun x => by
          split_ifs <;> ring
        simp only [hsplit, prod_mul_distrib]
        rw [prod_ite fun x => Real.exp <| |cre x| * ν x * v₀, prod_const_one, mul_one,
          ← Real.exp_sum, mul_sum]
        ring

end Generic

/-! ### Prescribed indices of a list -/

/-- If a list takes the value `p` at every index of `T`, then `p` occurs at least `|T|`
times. -/
theorem card_le_count_of_getElem {p : ℕ} :
    ∀ (l : List ℕ) (T : Finset ℕ), (∀ k ∈ T, l[k]? = some p) → T.card ≤ l.count p
  | [], T, hT => by
    simp [eq_empty_of_forall_notMem fun k hk => by simpa using hT k hk]
  | a :: l, T, hT => by
    -- the indices after the head shift down by one
    have hT' : ∀ k ∈ T.erase 0 |>.image (· - 1), l[k]? = some p := by
      intro k hk
      obtain ⟨k₀, hk₀, rfl⟩ := mem_image.1 hk
      obtain ⟨hk₀0, hk₀T⟩ := mem_erase.1 hk₀
      have := hT k₀ hk₀T
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀0
      simpa using this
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

section Chain
variable {q x : ℝ} {d : Data K} {Y d₀ u v r : ℝ} {B : ℕ}

/-- The batch primes count the created particles of each prime:
`#{p in the batch} = ∑_{x : x.prime = p} n(x)`. -/
theorem count_batchPrimes (n : Particle x d → ℕ) (p : ℕ) :
    (batchPrimes x d n).count p = ∑ xp : Particle x d, if xp.1.1 = p then n xp else 0 := by
  rw [batchPrimes, ← Multiset.coe_count, Multiset.sort_eq, Multiset.count_sum']
  exact sum_congr rfl fun xp _ => Multiset.count_replicate _ _ _

section
variable {z : ℤ × ℤ}

/-- Two particles hitting the same position with the same prime are equal: the line of a
hitting particle is `[z]_p`. -/
theorem hitsAt_eq_of_prime {xp yp : Particle x d} (hx : HitsAt x d z xp)
    (hy : HitsAt x d z yp) (h : xp.1.1 = yp.1.1) : xp = yp := by
  refine Subtype.ext <| Prod.ext h ?_
  rw [← hx, ← hy, h]

/-- For a valid ghost choice, the batch contains each prime with the multiplicity of the
hitting particle of that prime, or not at all. -/
theorem count_batchPrimes_of_valid {S : Particle x d → ℕ}
    {c : GhostChoice x d} (hc : GhostValid (HitsAt x d z) B S c) (p : ℕ) :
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
    · simp
  · refine Or.inl <| le_of_eq <| sum_eq_zero fun yp _ => ite_eq_right_iff.2 fun hp => ?_
    by_contra hne
    exact hex ⟨yp, by_contra fun hyp => hne <| hc.2.1 yp hyp, hp⟩

end

/-- **The ghost rows with prescribed batch primes** (PD `mem:ghost-atoms`): the weighted row
sums of a chain ghost against `∏_k [β_k = π_k]`, over the batch indices `k`, are at most
`∏_k atomCost(π_k)` times the row factor `exp(v₀ ∑_{hits} |cre| ν) v₀^{size}`, once each
creation atom `|cre| ν v₀` is at most `c₀ ν`. -/
theorem sum_chainGhost_pres_le {N j : ℕ} (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (hsurv : 0 ≤ (1 - dampDefect q N j) / pendingWeight q ^ 2) {v₀ c₀ : ℝ} (hv₀ : 0 < v₀)
    (hc₀0 : 0 ≤ c₀)
    (hdel : (1 - dampDefect q N j) / pendingWeight q ^ 2 +
      |-dampDefect q N j / pendingWeight q| / v₀ ≤ 1)
    (hc₀ : ∀ xp : Particle x d, |-dampDefect q N j * primeMass x d xp.1.1 / pendingWeight q| *
      primeWeight q x d N xp.1.1 * v₀ ≤ c₀ * primeWeight q x d N xp.1.1)
    (π : Fin B → Option ℕ) (t : ChainState x d Y d₀ u v r B) :
    ∑ c ∈ multBox B ×ˢ multBox B, ‖chainGhostCoef q x d Y d₀ u v r B N j t c‖ *
        (∏ k : Fin B, presInd (π k) (batchPrimes x d c.2)[k.1]?) *
        v₀ ^ memSize (chainGhostOut x d Y d₀ u v r B t c).2.2.1 ≤
      (∏ k, atomCost c₀ (primeWeight q x d N) (π k)) *
        (Real.exp (v₀ * ∑ xp with HitsAt x d t.1.1 xp,
          |-dampDefect q N j * primeMass x d xp.1.1 / pendingWeight q| *
            primeWeight q x d N xp.1.1) * v₀ ^ memSize t.2.2.1) := by
  classical
  set z := t.1.1 with hz
  set ν : ℕ → ℝ := primeWeight q x d N with hνdef
  set cre : Particle x d → ℝ :=
    fun xp => -dampDefect q N j * primeMass x d xp.1.1 / pendingWeight q with hcre
  have hRHS0 : 0 ≤ (∏ k, atomCost c₀ ν (π k)) *
      (Real.exp (v₀ * ∑ xp with HitsAt x d z xp, |cre xp| * ν xp.1.1) * v₀ ^ memSize t.2.2.1) :=
    mul_nonneg (prod_nonneg fun k _ => atomCost_nonneg hc₀0 hν _)
      <| mul_nonneg (Real.exp_pos _).le <| pow_nonneg hv₀.le _
  -- the prescriptions met by a valid choice: each prescribed prime occurs with multiplicity
  have hmet : ∀ c : GhostChoice x d, GhostValid (HitsAt x d z) B t.2.2.1 c →
      (∏ k : Fin B, presInd (π k) (batchPrimes x d c.2)[k.1]?) ≠ 0 →
      ∀ p, (univ.filter fun k : Fin B => π k = some p).card ≤ (batchPrimes x d c.2).count p := by
    intro c _ hW p
    rw [← card_image_of_injective _ Fin.val_injective]
    refine card_le_count_of_getElem _ _ fun k hk => ?_
    obtain ⟨k', hk', rfl⟩ := mem_image.1 hk
    have hkp := (mem_filter.1 hk').2
    have hne := (prod_ne_zero_iff.1 hW) k' <| mem_univ _
    unfold presInd at hne
    rw [hkp] at hne
    by_contra h
    exact hne <| ite_eq_right <| by simp [h]
  by_cases hall : ∀ k p, π k = some p → ∃ xp, HitsAt x d z xp ∧ xp.1.1 = p
  · -- the required multiplicities on the hitting particles
    set m : Particle x d → ℕ := fun xp =>
      if HitsAt x d z xp then (univ.filter fun k : Fin B => π k = some xp.1.1).card else 0
      with hm
    have hle : ∀ c ∈ multBox B ×ˢ multBox B, ‖chainGhostCoef q x d Y d₀ u v r B N j t c‖ *
        (∏ k : Fin B, presInd (π k) (batchPrimes x d c.2)[k.1]?) *
        v₀ ^ memSize (chainGhostOut x d Y d₀ u v r B t c).2.2.1 ≤
        ‖ghostCoef (HitsAt x d z) (ν ·.1.1)
            (-dampDefect q N j / pendingWeight q) ((1 - dampDefect q N j) / pendingWeight q ^ 2)
            cre B t.2.2 c‖ * (∏ xp, if m xp ≤ c.2 xp then (1 : ℝ) else 0) *
          v₀ ^ memSize (ghostOut (HitsAt x d z) B t.2.2 c).1 := by
      intro c _
      refine mul_le_mul_of_nonneg_right ?_ <| pow_nonneg hv₀.le _
      by_cases hc : GhostValid (HitsAt x d z) B t.2.2.1 c
      · by_cases hW : (∏ k : Fin B, presInd (π k) (batchPrimes x d c.2)[k.1]?) = 0
        · rw [hW, mul_zero]
          exact mul_nonneg (norm_nonneg _) <| prod_nonneg fun xp _ => by split_ifs <;> norm_num
        · -- every requirement holds, and the prescriptions are at most one
          have hreq : ∀ xp, m xp ≤ c.2 xp := by
            intro xp
            simp only [hm]
            split_ifs with hxp
            · have h₁ := hmet c hc hW xp.1.1
              rcases count_batchPrimes_of_valid hc xp.1.1 with h₂ | ⟨yp, hyp, hp, h₂⟩
              · omega
              · have hxy := hitsAt_eq_of_prime hxp hyp hp.symm
                subst hxy
                omega
            · exact Nat.zero_le _
          rw [prod_eq_one fun xp _ => ite_eq_left <| hreq xp, mul_one]
          exact mul_le_of_le_one_right (norm_nonneg _)
            <| prod_le_one₀ (fun k _ => presInd_nonneg _ _) fun k _ => presInd_le_one _ _
      · change ‖ghostCoef (HitsAt x d z) _ _ _ _ B t.2.2 c‖ * _ ≤ _
        rw [ghostCoef, ite_eq_right hc, norm_zero, zero_mul, zero_mul]
    -- convert the hitting atoms into the atoms of the prescriptions
    have hconv : (∏ xp : Particle x d, if HitsAt x d z xp then
        (|cre xp| * ν xp.1.1 * v₀) ^ m xp else 1) ≤ ∏ k, atomCost c₀ ν (π k) := by
      have hk : ∀ k, atomCost c₀ ν (π k) = ∏ xp : Particle x d,
          if HitsAt x d z xp ∧ π k = some xp.1.1 then c₀ * ν xp.1.1 else 1 := by
        intro k
        cases hπ : π k with
        | none => simp [atomCost]
        | some p =>
          obtain ⟨x₀, hx₀, rfl⟩ := hall k _ hπ
          rw [prod_eq_single x₀]
          · simp [atomCost, hx₀]
          · intro xp _ hne
            refine ite_eq_right fun h => absurd (hitsAt_eq_of_prime h.1 hx₀ ?_) hne
            exact (Option.some_injective _ h.2).symm
          simp
      simp only [hk]
      rw [prod_comm]
      have he0 : ∀ xp : Particle x d, 0 ≤ |cre xp| * ν xp.1.1 * v₀ := fun xp =>
        mul_nonneg (mul_nonneg (abs_nonneg _) <| hν _) hv₀.le
      refine prod_le_prod₀ (fun xp _ => by
        split_ifs
        exacts [pow_nonneg (he0 xp) _, zero_le_one]) fun xp _ => ?_
      by_cases hxp : HitsAt x d z xp
      · simp only [hxp, true_and, ite_true, hm]
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        exact pow_le_pow_left₀ (he0 xp) (hc₀ xp) _
      · simp [hxp]
    exact le_trans
      (sum_le_sum hle)
      <| le_trans
        (ghost_row_req (fun xp => hν _) hsurv hv₀ hdel m t.2.2)
        <| mul_le_mul_of_nonneg_right hconv
          <| mul_nonneg (Real.exp_pos _).le <| pow_nonneg hv₀.le _
  · -- some prescribed prime has no hitting particle, so every valid choice misses it
    push Not at hall
    obtain ⟨k₀, p, hk₀, hp⟩ := hall
    refine le_trans (le_of_eq <| sum_eq_zero fun c _ => ?_) hRHS0
    by_cases hc : GhostValid (HitsAt x d z) B t.2.2.1 c
    · by_cases hW : (∏ k : Fin B, presInd (π k) (batchPrimes x d c.2)[k.1]?) = 0
      · rw [hW, mul_zero, zero_mul]
      · have h₁ := hmet c hc hW p
        have h₀ : 1 ≤ (univ.filter fun k : Fin B => π k = some p).card :=
          card_pos.2 ⟨k₀, mem_filter.2 ⟨mem_univ _, hk₀⟩⟩
        rcases count_batchPrimes_of_valid hc p with h₂ | ⟨yp, hyp, hyp', -⟩
        · omega
        · exact absurd hyp' <| hp yp hyp
    · change ‖ghostCoef (HitsAt x d z) _ _ _ _ B t.2.2 c‖ * _ * _ = 0
      rw [ghostCoef, ite_eq_right hc, norm_zero, zero_mul, zero_mul]

end Chain

end Erdos408.OneSided
