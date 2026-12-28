module

public import Erdos408.TwoSided.Endpoint.DivisorModel.Truncation

/-!
# The marked weights in list form

Step 1 of Lemma E1 (`blueprint/two_sided_correlation.md` §6.1): both marked weights are list
forms in the sense of `DivModel.listForm`.

* `DivModel.markedWeight_eq_listForm`: for pairwise disjoint groups `G i`,
  `𝒲(n) = ∑_{β, β_i ∈ G i} [β ⊆ D(n)] ∏_i V_i⁻¹ · q^{|D(n) \ β|}`, one prime per group.
* `DivModel.markedListWeight_eq_listForm`: `W_S^b(n)` over the lists `groupLists P S` of
  distinct primes in the slots `S g`, damped by `q₀` off the represented primes.

With the weight sums `∑_j [R_j ⊆ D(n)] |c_j|` (the normalized list counts of step 5) and the
masses `∑_j |c_j| / ∏ R_j` (the brackets of step 4) of both forms.
-/

@[expose] public section

namespace Erdos408.TwoSided.DivModel

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### One prime per group -/

/-- The coefficient `∏_i V_i⁻¹` of a list of `𝒲`. -/
noncomputable def bandCoeff (G : ι → Finset ℕ)  :=
  ∏ i, ((harmonicMass (G i))⁻¹ : ℂ)

/-- A list with one prime from each of pairwise disjoint groups is injective. -/
theorem injective_of_mem_piFinset {G : ι → Finset ℕ}
    (hG : ∀ i j, i ≠ j → Disjoint (G i) (G j)) {β }
    (hβ : β ∈ Fintype.piFinset G) : Function.Injective β := by
  intro i j h
  by_contra hij
  exact disjoint_left.1 (hG i j hij) (Fintype.mem_piFinset.1 hβ i)
    (h ▸ Fintype.mem_piFinset.1 hβ j)

/-- The lists represented at `n` are those of the primes dividing `n`. -/
theorem filter_piFinset_eq (G : ι → Finset ℕ) (n) :
    (Fintype.piFinset G).filter (fun β => univ.image β ⊆ divs (univ.biUnion G) n) =
      Fintype.piFinset fun i => (G i).filter (· ∣ n) := by
  ext β
  simp only [mem_filter, Fintype.mem_piFinset, divs, image_subset_iff, mem_univ, true_imp_iff,
    mem_biUnion, true_and]
  grind

section
variable {G : ι → Finset ℕ} (hG : ∀ i j, i ≠ j → Disjoint (G i) (G j))
include hG

omit [DecidableEq ι] in
/-- `|D(n)| = ∑_i ω_i(n)` for pairwise disjoint groups. -/
theorem card_divs_biUnion
    (n) : #(divs (univ.biUnion G) n) = ∑ i, primeCount (G i) n := by
  rw [divs, filter_biUnion, card_biUnion]
  · rfl
  · intro i _ j _ hij
    exact disjoint_filter_filter (hG i j hij)

/-- **Step 1 for the bands.** For pairwise disjoint groups and `w = q` on their union,
`𝒲(n)` is the list form with one prime per group. -/
theorem markedWeight_eq_listForm (q : ℝ) {w : ℕ → ℂ}
    (hw : ∀ p ∈ univ.biUnion G, w p = q) (n) :
    (markedWeight univ q G n : ℂ) =
      listForm (univ.biUnion G) (Fintype.piFinset G) (fun β => univ.image β)
        (fun _ => bandCoeff G) w n := by
  set D := divs (univ.biUnion G) n
  -- each represented list contributes `c q^{|D| - |ι|}`
  unfold listForm
  rw [← sum_filter, filter_piFinset_eq, sum_congr rfl (by
      intro β hβ
      have hβG : β ∈ Fintype.piFinset G :=
        by grind
      have hsub : univ.image β ⊆ D := by
        have := (filter_piFinset_eq G n).symm ▸ hβ
        grind
      rw [prod_congr rfl fun p hp => hw p (divs_subset _ n (sdiff_subset hp)), prod_const,
        card_sdiff_of_subset hsub, card_image_of_injective _ (injective_of_mem_piFinset hG hβG),
        card_univ]), sum_const, Fintype.card_piFinset,
    nsmul_eq_mul]
  simp only [show ∀ i, #((G i).filter (· ∣ n)) = primeCount (G i) n from fun i => rfl]
  unfold markedWeight bandCoeff
  rw [card_divs_biUnion hG, card_univ]
  by_cases h0 : ∀ i, 1 ≤ primeCount (G i) n
  · rw [← Nat.cast_sub (by
        rw [Fintype.card_eq_sum_ones]
        exact sum_le_sum fun i _ => h0 i), zpow_natCast]
    push_cast
    rw [prod_div_distrib, div_eq_mul_inv, ← prod_inv_distrib]
    ring
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    have hi0 : primeCount (G i) n = 0 := by omega
    rw [show ∏ j, primeCount (G j) n = 0 from prod_eq_zero (mem_univ i) hi0, prod_eq_zero (mem_univ i) (by rw [hi0, Nat.cast_zero, zero_div])]
    simp

/-- The weight sum of the band lists at `n` is `∏_i ω_i(n)/V_i ≤ 2^{|ι|} 2^{|D(n)|}`, for
`V_i ≥ 1/2`. -/
theorem sum_norm_bandCoeff_le
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (G i)) (n) :
    (∑ β ∈ Fintype.piFinset G,
        if univ.image β ⊆ divs (univ.biUnion G) n then ‖bandCoeff G‖ else 0) ≤
      2 ^ Fintype.card ι * 2 ^ #(divs (univ.biUnion G) n) := by
  rw [← sum_filter, filter_piFinset_eq, sum_const, Fintype.card_piFinset, nsmul_eq_mul,
    card_divs_biUnion hG, ← prod_pow_eq_pow_sum, Fintype.card_eq_sum_ones,
    ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  unfold bandCoeff
  rw [norm_prod, Nat.cast_prod, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  have hV0 : 0 < harmonicMass (G i) := by grind
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hV0.le]
  have h1 : (harmonicMass (G i))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hV0 (by norm_num)]
    grind
  have h2 : (#((G i).filter (· ∣ n)) : ℝ) ≤ 2 ^ primeCount (G i) n := by
    exact_mod_cast Nat.lt_two_pow_self.le
  nlinarith

/-- The mass of the band lists: `∑_β |c| / ∏_i β_i = ∏_i V_i⁻¹ V_i ≤ 1`. -/
theorem sum_norm_bandCoeff_div_le :
    ∑ β ∈ Fintype.piFinset G, ‖bandCoeff G‖ / ∏ p ∈ univ.image β, (p : ℝ) ≤ 1 := by
  have hV0 : ∀ i, 0 ≤ harmonicMass (G i) := fun i =>
    sum_nonneg fun p _ => by positivity
  have hpu := (prod_univ_sum G fun i y => (harmonicMass (G i))⁻¹ * (1 / y)).symm
  beta_reduce at hpu
  rw [sum_congr rfl (show ∀ β ∈ Fintype.piFinset G, ‖bandCoeff G‖ / ∏ p ∈ univ.image β, (p : ℝ) = ∏ i, (harmonicMass (G i))⁻¹ * (1 / β i) by
      intro β hβ
      rw [prod_image fun i _ j _ h => injective_of_mem_piFinset hG hβ h, bandCoeff, norm_prod,
        prod_mul_distrib, div_eq_mul_inv, ← prod_inv_distrib]
      congr 1
      · refine prod_congr rfl fun i _ => ?_
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hV0 i)]
      · simp), hpu]
  refine prod_le_one₀ (fun i _ => sum_nonneg fun p _ =>
    mul_nonneg (inv_nonneg.2 (hV0 i)) (by positivity)) fun i _ => ?_
  rw [← mul_sum]
  exact inv_mul_le_one_of_le₀ le_rfl (hV0 i)

end

/-! ### Lists in the slots -/

/-- The lists of `W_S^b`: in each slot of `S g` a prime of `P g`, distinct within the group,
and `1` in every other slot. -/
noncomputable def groupLists (P : ι → Finset ℕ) {M } (S : ι → Finset (Fin M))  :=
  (Fintype.piFinset fun g => Fintype.piFinset fun i => if i ∈ S g then P g else {1}).filter
    fun p => ∀ g, Set.InjOn (p g) (S g)

/-- The represented primes `⋃_g p_g(S g)` of a list. -/
def groupRep {M } (S : ι → Finset (Fin M)) (p : ι → Fin M → ℕ)  :=
  univ.biUnion fun g => (S g).image (p g)

/-- The coefficient `∏_g V_g^{-|S g|} b(p)` of a list of `W_S^b`. -/
noncomputable def groupCoeff (P : ι → Finset ℕ) {M } (S : ι → Finset (Fin M))
    (b : (ι → Fin M → ℕ) → ℂ) (p)  :=
  (∏ g, ((harmonicMass (P g))⁻¹ : ℂ) ^ #(S g)) * b p

section
variable {P : ι → Finset ℕ}

section
variable {M : ℕ} {S : ι → Finset (Fin M)} {p : ι → Fin M → ℕ} (hp : p ∈ groupLists P S)
include hp

/-- A slot of a list holds a prime of its group. -/
theorem mem_of_mem_groupLists {g } {i } (hi : i ∈ S g) :
    p g i ∈ P g := by
  have := Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 (mem_filter.1 hp).1 g) i
  grind

/-- The represented primes lie in the union of the groups. -/
theorem groupRep_subset : groupRep S p ⊆ univ.biUnion P := by
  intro x hx
  obtain ⟨g, -, hx⟩ := mem_biUnion.1 hx
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  exact mem_biUnion.2 ⟨g, mem_univ g, mem_of_mem_groupLists hp hi⟩

end

/-- The represented primes of a list number `∑_g |S g|`. -/
theorem card_groupRep (hP : ∀ g h, g ≠ h → Disjoint (P g) (P h)) {M : ℕ}
    {S : ι → Finset (Fin M)} {p : ι → Fin M → ℕ} (hp : p ∈ groupLists P S) :
    #(groupRep S p) = ∑ g, #(S g) := by
  rw [groupRep, card_biUnion]
  · exact sum_congr rfl fun g _ => card_image_of_injOn ((mem_filter.1 hp).2 g)
  · intro g _ h _ hgh
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨j, hj, hj'⟩ := mem_image.1 hx'
    exact disjoint_left.1 (hP g h hgh) (mem_of_mem_groupLists hp hi)
      (hj' ▸ mem_of_mem_groupLists hp hj)

end

/-- The lists represented at `n` are `slotLists P S n`. -/
theorem filter_groupLists_eq (P) {M } (S : ι → Finset (Fin M)) (n) :
    (groupLists P S).filter (fun p => groupRep S p ⊆ divs (univ.biUnion P) n) =
      slotLists P S n := by
  ext p
  simp only [groupLists, slotLists, mem_filter]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    refine ⟨h₁, fun g => ⟨h₂ g, fun i hi => ?_⟩⟩
    exact (mem_filter.1 (h₃ (mem_biUnion.2 ⟨g, mem_univ g, mem_image_of_mem _ hi⟩))).2
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨h₁, fun g => (h₂ g).1⟩, fun x hx => ?_⟩
    obtain ⟨g, -, hx⟩ := mem_biUnion.1 hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact mem_filter.2 ⟨groupRep_subset  (mem_filter.2 ⟨h₁, fun g => (h₂ g).1⟩)
      (mem_biUnion.2 ⟨g, mem_univ g, mem_image_of_mem _ hi⟩), (h₂ g).2 i hi⟩

/-- **Step 1 for the groups.** For pairwise disjoint groups and `w = q₀` on their union,
`W_S^b(n)` is the list form over `groupLists P S`. -/
theorem markedListWeight_eq_listForm {P }
    (hP : ∀ g h, g ≠ h → Disjoint (P g) (P h)) (q₀ : ℝ) {M } (S : ι → Finset (Fin M))
    (b) {w : ℕ → ℂ} (hw : ∀ p ∈ univ.biUnion P, w p = q₀) (n) :
    markedListWeight P q₀ S b n =
      listForm (univ.biUnion P) (groupLists P S) (groupRep S) (groupCoeff P S b) w n := by
  set D := divs (univ.biUnion P) n
  unfold listForm
  rw [← sum_filter, filter_groupLists_eq, sum_congr rfl (show ∀ p ∈ slotLists P S n, groupCoeff P S b p * ∏ x ∈ D \ groupRep S p, w x = groupCoeff P S b p * (q₀ : ℂ) ^ (#D - ∑ g, #(S g)) by
      intro p hp
      rw [← filter_groupLists_eq] at hp
      obtain ⟨hp₁, hp₂⟩ := mem_filter.1 hp
      rw [prod_congr rfl fun x hx => hw x (divs_subset _ n (sdiff_subset hx)), prod_const,
        card_sdiff_of_subset hp₂, card_groupRep hP hp₁]), ← sum_mul]
  unfold markedListWeight groupCoeff
  rw [← mul_sum]
  rcases (slotLists P S n).eq_empty_or_nonempty with he | ⟨p₀, hp₀⟩
  · grind
  · have hp₀' := hp₀
    rw [← filter_groupLists_eq] at hp₀'
    obtain ⟨hp₁, hp₂⟩ := mem_filter.1 hp₀'
    have hle : ∑ g, #(S g) ≤ #D := by
      rw [← card_groupRep hP hp₁]
      exact card_le_card hp₂
    rw [show #D = groupPrimeCount P n from card_divs_biUnion hP n] at hle ⊢
    rw [show groupPrimeCount P n - ∑ g, ((S g).card : ℤ) = ((groupPrimeCount P n - ∑ g, #(S g) : ℕ) : ℤ) by rw [Nat.cast_sub hle, Nat.cast_sum], zpow_natCast]
    push_cast
    ring
