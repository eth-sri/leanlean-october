module

public import Erdos408.OneSided.Goodness.BadMass

/-!
# Slot symmetry of the lift

The slot symmetrization `𝒮` of `Lift.lean` averages over the orders of the lists. It fixes
every vector that does not see that order (`blueprint/one_sided_type_ii.md` §14).

* `permuteLists p σ` reorders the list of each group `i` by `σ i`. The list product is
  unchanged, and the omission products are permuted as a family over the omissions, so
  `endVec` and `IsGood` do not see the order.
* The reorderings of a state are states, and they are `((J + 1)!)^K` distinct states,
  because the lists have distinct entries. So each row of `𝒮` sums to one, and `𝒮` is
  symmetric.
* `sum_symOp_mul`, `sum_mul_symOp_mulVec`: `𝒮` fixes a `SlotInvariant` vector, acting from
  either side.
-/

/-! ### Reordered lists -/

@[expose] public noncomputable section

namespace Erdos408.OneSided

section
open Finset
open scoped Matrix
variable {K : ℕ}

section
variable {J : ℕ} (p : Lists K J) (σ : Fin K → Equiv.Perm (Fin <| J + 1))

/-- The lists `p` with the list of each group `i` reordered by `σ i`. -/
def permuteLists :
    Lists K J :=
  fun i => p i ∘ σ i

/-- Reordering by `σ` and then by `σ⁻¹` gives back the lists. -/
theorem permuteLists_inv :
    permuteLists (permuteLists p σ) σ⁻¹ = p := by
  funext i h
  simp [permuteLists]

/-- The list product does not see the order. -/
theorem listProd_permuteLists : listProd (permuteLists p σ) = listProd p :=
  prod_congr rfl fun i _ => Equiv.prod_comp (σ i) <| p i

/-- Omitting the slots `o` of the reordered lists omits the slots `σ ∘ o` of `p`. -/
theorem omitProd_permuteLists (o : Fin K → Fin (J + 1)) :
    omitProd (permuteLists p σ) o = omitProd p fun i => σ i <| o i :=
  prod_congr rfl fun i _ =>
    prod_equiv (σ i) (by simp) fun _ _ => rfl

end

/-! ### Goodness does not see the order -/

section
variable {Y d₀ r : ℝ} {J : ℕ}

/-- Test (i) survives a reordering: the omission `o` of the reordered lists is the omission
`σ ∘ o` of `p`. -/
theorem GoodFirst.permuteLists {p : Lists K J}
    (h : GoodFirst Y d₀ r p) (σ : Fin K → Equiv.Perm (Fin <| J + 1)) :
    GoodFirst Y d₀ r <| permuteLists p σ := by
  intro o h₁ h₂ l hl₁ hl₂
  rw [omitProd_permuteLists] at h₁ h₂ ⊢
  apply h <;> assumption

/-- Test (i) does not see the order. -/
theorem goodFirst_permuteLists_iff (p : Lists K J)
    (σ : Fin K → Equiv.Perm (Fin <| J + 1)) :
    GoodFirst Y d₀ r (permuteLists p σ) ↔ GoodFirst Y d₀ r p :=
  ⟨fun h => permuteLists_inv p σ ▸ h.permuteLists σ⁻¹, fun h => h.permuteLists σ⟩

end

section
variable {x : ℝ} {d : Data K}

section
variable {d₀ : ℝ} {I : Finset <| Fin K} {i : Fin K} {J : ℕ} {r : ℝ}

/-- The separation survives a reordering, as test (i) does. -/
theorem Separated.permuteLists {p : Lists K J} {T : Fin K → ℕ} (h : Separated x d d₀ I i r p T)
    (σ : Fin K → Equiv.Perm (Fin <| J + 1)) : Separated x d d₀ I i r (permuteLists p σ) T := by
  intro o o' Z hZ Z' hZ' h₁ h₂ h₁' h₂' hne
  simp only [omitProd_permuteLists] at h₁ h₂ h₁' h₂' hne ⊢
  apply h <;> assumption

/-- The separation does not see the order. -/
theorem separated_permuteLists_iff (p : Lists K J) (σ : Fin K → Equiv.Perm (Fin <| J + 1))
    (T : Fin K → ℕ) :
    Separated x d d₀ I i r (permuteLists p σ) T ↔ Separated x d d₀ I i r p T :=
  ⟨fun h => permuteLists_inv p σ ▸ h.permuteLists σ⁻¹, fun h => h.permuteLists σ⟩

end

/-- Goodness does not see the order. -/
theorem isGood_permuteLists_iff {Y d₀ : ℝ} {J : ℕ} (P : ℕ × ℕ)
    (p : Lists K J) (σ : Fin K → Equiv.Perm (Fin <| J + 1)) :
    IsGood x d Y d₀ P (permuteLists p σ) ↔ IsGood x d Y d₀ P p := by
  classical
  unfold IsGood GoodSecond
  rw [goodFirst_permuteLists_iff]
  refine and_congr Iff.rfl <| forall_congr' fun I => forall_congr' fun hI => ?_
  rw [filter_congr (p := fun T => ¬Separated x d d₀ I (I.max' hI) (rootRatio P)
    (permuteLists p σ) T) (q := fun T => ¬Separated x d d₀ I (I.max' hI) (rootRatio P) p T)
    fun T _ => not_congr <| separated_permuteLists_iff p σ T]

end

/-! ### Reordered states -/

variable {x : ℝ} {d : Data K} {Y d₀ : ℝ}

section
variable (s : State x d Y d₀)

/-- A state's lists have distinct entries in each group. -/
theorem injective_state_lists (i : Fin K) : Function.Injective <| s.1.2 i :=
  mem_filter.1 (mem_product.1 (mem_filter.1 s.2).1).2 |>.2 i

/-- Reordering the lists of a state gives a state. -/
theorem mem_states_permuteLists
    (σ : Fin K → Equiv.Perm (Fin <| padCount x + 1)) :
    (s.1.1, permuteLists s.1.2 σ) ∈ states x d Y d₀ := by
  obtain ⟨hs, hdiv⟩ := mem_filter.1 s.2
  obtain ⟨hP, hl⟩ := mem_product.1 hs
  obtain ⟨hband, hinj⟩ := mem_filter.1 hl
  refine mem_filter.2 ⟨mem_product.2 ⟨hP, mem_filter.2 ⟨?_, fun i =>
    hinj i |>.comp (σ i).injective⟩⟩, fun i h => hdiv i <| σ i h⟩
  simp only [Fintype.mem_piFinset] at hband ⊢
  exact fun i h => hband i <| σ i h

/-- The reorderings of `s` are the `((J + 1)!)^K` states `s ∘ σ`: they are distinct, since
the lists have distinct entries. -/
theorem card_filter_reorders
    [DecidablePred fun s' : State x d Y d₀ => s.1.1 = s'.1.1 ∧
      ∃ σ : Fin K → Equiv.Perm (Fin <| padCount x + 1), ∀ i, s'.1.2 i = s.1.2 i ∘ σ i] :
    (univ.filter fun s' : State x d Y d₀ => s.1.1 = s'.1.1 ∧
      ∃ σ : Fin K → Equiv.Perm (Fin <| padCount x + 1), ∀ i, s'.1.2 i = s.1.2 i ∘ σ i).card =
      (padCount x + 1).factorial ^ K := by
  classical
  -- the reorderings are the injective image of the tuples of permutations
  set φ : (Fin K → Equiv.Perm (Fin <| padCount x + 1)) → State x d Y d₀ :=
    fun σ => ⟨(s.1.1, permuteLists s.1.2 σ), mem_states_permuteLists s σ⟩ with hφ
  have hinj : Function.Injective φ := by
    intro σ τ h
    funext i
    refine Equiv.ext fun h' => ?_
    have hh := congrArg (·.1.2 i h') h
    exact injective_state_lists s i hh
  have himage : (univ.filter fun s' : State x d Y d₀ => s.1.1 = s'.1.1 ∧
      ∃ σ : Fin K → Equiv.Perm (Fin <| padCount x + 1), ∀ i, s'.1.2 i = s.1.2 i ∘ σ i) =
      univ.image φ := by
    ext s'
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨h₁, σ, hσ⟩
      exact ⟨σ, Subtype.ext <| Prod.ext h₁ <| funext fun i => (hσ i).symm⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨rfl, σ, fun _ => rfl⟩
  rw [himage, card_image_of_injective _ hinj, card_univ]
  simp [Fintype.card_perm]

end

/-! ### The symmetrization -/

/-- Each row of `𝒮` sums to one. -/
theorem sum_symOp (s : State x d Y d₀) : ∑ s', symOp x d Y d₀ s s' = 1 := by
  unfold symOp
  rw [sum_ite, sum_const_zero, add_zero, sum_const, card_filter_reorders, nsmul_eq_mul]
  exact mul_inv_cancel₀ <| Nat.cast_ne_zero.2 <| pow_ne_zero _ <| Nat.factorial_ne_zero _

/-- `𝒮` is symmetric: reordering by `σ` is undone by `σ⁻¹`. -/
theorem symOp_comm (s s' : State x d Y d₀) : symOp x d Y d₀ s s' = symOp x d Y d₀ s' s := by
  -- `s'` reorders `s` exactly when `s` reorders `s'`
  have hsymm : ∀ s s' : State x d Y d₀, (s.1.1 = s'.1.1 ∧
      ∃ σ : Fin K → Equiv.Perm (Fin <| padCount x + 1), ∀ i, s'.1.2 i = s.1.2 i ∘ σ i) →
      s'.1.1 = s.1.1 ∧
        ∃ σ : Fin K → Equiv.Perm (Fin <| padCount x + 1), ∀ i, s.1.2 i = s'.1.2 i ∘ σ i := by
    rintro s s' ⟨h₁, σ, hσ⟩
    refine ⟨h₁.symm, σ⁻¹, fun i => ?_⟩
    rw [hσ i]
    funext h
    simp
  unfold symOp
  split_ifs with h h' h''
  · rfl
  · exact absurd (hsymm s s' h) h'
  · exact absurd (hsymm s' s h'') h
  · rfl

/-- A vector on states is slot invariant when it does not see the order of the lists. -/
def SlotInvariant (v : State x d Y d₀ → ℂ) : Prop :=
  ∀ (s s' : State x d Y d₀) (σ : Fin K → Equiv.Perm (Fin <| padCount x + 1)),
    s.1.1 = s'.1.1 → (∀ i, s'.1.2 i = s.1.2 i ∘ σ i) → v s' = v s

/-- The endpoint vector is slot invariant, because the list product is. -/
theorem slotInvariant_endVec : SlotInvariant <| endVec x d Y d₀ := by
  intro s s' σ h₁ hσ
  have hp : s'.1.2 = permuteLists s.1.2 σ := funext hσ
  rw [endVec, endVec, hp, listProd_permuteLists, ← h₁]

/-- `𝒮` fixes a slot-invariant vector: `𝒮 v = v`. -/
theorem sum_symOp_mul {v : State x d Y d₀ → ℂ} (hv : SlotInvariant v) (s : State x d Y d₀) :
    ∑ s', symOp x d Y d₀ s s' * v s' = v s := by
  calc _ = ∑ s', symOp x d Y d₀ s s' * v s := by
        refine sum_congr rfl fun s' _ => ?_
        unfold symOp
        split_ifs with h
        · obtain ⟨h₁, σ, hσ⟩ := h
          rw [hv s s' σ h₁ hσ]
        ring
    _ = _ := by rw [← sum_mul, sum_symOp, one_mul]

/-- `𝒮` fixes a slot-invariant vector acting from the left: `⟨u, 𝒮 w⟩ = ⟨u, w⟩` without the
conjugation, by the symmetry of `𝒮`. -/
theorem sum_mul_symOp_mulVec {u : State x d Y d₀ → ℂ} (hu : SlotInvariant u)
    (w : State x d Y d₀ → ℂ) :
    ∑ s, u s * (symOp x d Y d₀ *ᵥ w) s = ∑ s, u s * w s := by
  simp only [Matrix.mulVec, dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s' _ => ?_
  calc _
      = (∑ s, symOp x d Y d₀ s' s * u s) * w s' := by
        rw [sum_mul]
        refine sum_congr rfl fun s _ => ?_
        rw [symOp_comm]
        ring
    _ = _ := by rw [sum_symOp_mul hu]

end

/-!
# Removing the good-state projections

Leaf B of interface 2 (`blueprint/one_sided_type_ii.md` §5.6 and §14, PD §4.9). The pairing
`⟨f, 𝒜 f⟩` with `𝒜 = 𝒢 𝒮 𝒯 𝒮 𝒢` differs from the raw pairing `⟨f, 𝒯 f⟩` only through the
bad states.

* `norm_rowPairing_sub_pairing_le`: since `f` and goodness are invariant under list
  permutations (`Symmetry.lean`), `𝒮 𝒢 f = 𝒢 f`, and `𝒮` is real and symmetric, so
  `⟨f, 𝒜 f⟩ = ⟨𝒢 f, 𝒯 𝒢 f⟩`. The difference is `∑ f̄(s) 𝒯(s, s') f(s') (1 - g(s) g(s'))`, so
  it is at most `L^{4C}` times the absolute row mass of `𝒯` on pairs with a bad source or a
  bad target.
* `eventually_badMass_le`: that mass is at most `C₀ UV L^{3A₀} exp(-L^{α₋}/8)`. For fixed
  lists, the targets of a source number `O(1)` in the raw part and `O(L^{3A₀})` after
  weighting in the comparison part (PD `mem:neighbor`, `mem:major-absolute`). The bad
  sources are counted by the root residues (`RootResidue.lean`) on the intervals where
  test (i) fails, and by Markov's inequality on those where test (ii) fails, as in
  Lemma 3.2. The lists then carry total mass at most one (PD `mem:one-edge-label-mass`).
-/

open Filter Finset
open scoped Matrix
variable {K : ℕ}

open scoped Classical in
/-- The absolute row mass of `𝒯` on the pairs whose source or target is bad. -/
noncomputable def badMass (q A₀ x : ℝ) (d : Data K) (Y d₀ : ℝ) : ℝ :=
  ∑ s : State x d Y d₀, ∑ s' : State x d Y d₀,
    ((if IsGood x d Y d₀ s.1.1 s.1.2 then 0 else 1) +
        (if IsGood x d Y d₀ s'.1.1 s'.1.2 then 0 else 1)) * ‖rowOp q A₀ x d Y d₀ s s'‖

open scoped Classical in
/-- The good indicator, the diagonal of `𝒢`. -/
private noncomputable def goodVec (x : ℝ) (d : Data K) (Y d₀ : ℝ) (s : State x d Y d₀) : ℂ :=
  if IsGood x d Y d₀ s.1.1 s.1.2 then 1 else 0

/-- The good indicator is real. -/
private theorem star_goodVec {x : ℝ} {d : Data K} {Y d₀ : ℝ} (s : State x d Y d₀) :
    star (goodVec x d Y d₀ s) = goodVec x d Y d₀ s := by
  unfold goodVec
  split_ifs <;> simp

open scoped Classical in
/-- The good indicator is slot invariant, because goodness is. -/
private theorem slotInvariant_goodVec {x : ℝ} {d : Data K} {Y d₀ : ℝ} :
    SlotInvariant <| goodVec x d Y d₀ := by
  intro s s' σ h₁ hσ
  have hp : s'.1.2 = permuteLists s.1.2 σ := funext hσ
  have hgood : IsGood x d Y d₀ s'.1.1 s'.1.2 ↔ IsGood x d Y d₀ s.1.1 s.1.2 := by
    rw [hp, ← h₁, isGood_permuteLists_iff]
  exact if_congr hgood rfl rfl

open scoped Classical in
/-- `1 - g g'` is at most the number of bad states among the two. -/
private theorem norm_one_sub_goodVec_le {x : ℝ} {d : Data K} {Y d₀ : ℝ}
    (s s' : State x d Y d₀) :
    ‖1 - goodVec x d Y d₀ s * goodVec x d Y d₀ s'‖ ≤
      (if IsGood x d Y d₀ s.1.1 s.1.2 then 0 else 1) +
        (if IsGood x d Y d₀ s'.1.1 s'.1.2 then 0 else 1) := by
  unfold goodVec
  split_ifs <;> norm_num

/-- `|f| ≤ L^{2C}`, from the bounds on `α` and `β`. -/
private theorem norm_endVec_le {C CX alo ahi g x : ℝ} {d : Data K}
    (hd : Admissible C CX alo ahi g x d) (hL : 0 ≤ Real.log x) {Y d₀ : ℝ}
    (s : State x d Y d₀) : ‖endVec x d Y d₀ s‖ ≤ (Real.log x ^ C) ^ 2 := by
  have hB := Real.rpow_nonneg hL C
  have hα : ‖d.α <| s.1.1.1 / listProd s.1.2‖ ≤ Real.log x ^ C := by
    by_cases h : d.α (s.1.1.1 / listProd s.1.2) = 0
    · rw [h, norm_zero]
      exact hB
    · exact hd.α_supp _ h |>.2.2.2
  have hβ : ‖d.β s.1.1.2‖ ≤ Real.log x ^ C := by
    by_cases h : d.β s.1.1.2 = 0
    · rw [h, norm_zero]
      exact hB
    · exact hd.β_supp _ h |>.2.2.2
  rw [endVec, norm_mul, norm_star, sq]
  gcongr

section
variable (q A₀ x : ℝ) (d : Data K) (Y d₀ : ℝ)

/-- `⟨f, 𝒯 f⟩` as a double sum. -/
private theorem rowPairing_eq_sum :
    rowPairing q A₀ x d Y d₀ = stateMass x d * ∑ s, ∑ s',
      star (endVec x d Y d₀ s) * (rowOp q A₀ x d Y d₀ s s' * endVec x d Y d₀ s') := by
  simp only [rowPairing, stateInner, Matrix.mulVec, dotProduct, mul_sum]

/-- `⟨f, 𝒜 f⟩ = ⟨𝒢 f, 𝒯 𝒢 f⟩`: since `𝒢 f` is slot invariant, `𝒮` fixes it on both sides. -/
private theorem pairing_eq :
    pairing q A₀ x d Y d₀ = stateMass x d * ∑ s, ∑ s',
      star (goodVec x d Y d₀ s * endVec x d Y d₀ s) *
        (rowOp q A₀ x d Y d₀ s s' * (goodVec x d Y d₀ s' * endVec x d Y d₀ s')) := by
  -- `𝒢 v` multiplies `v` by the good indicator
  have hG : ∀ v : State x d Y d₀ → ℂ,
      goodOp x d Y d₀ *ᵥ v = fun s => goodVec x d Y d₀ s * v s := fun v => by
    funext s
    rw [goodOp, Matrix.mulVec_diagonal]
    rfl
  -- `𝒢 f` is slot invariant, so `𝒮 𝒢 f = 𝒢 f`
  have hGf : SlotInvariant fun s => goodVec x d Y d₀ s * endVec x d Y d₀ s :=
    fun s s' σ h₁ hσ => by
      simp only [slotInvariant_goodVec s s' σ h₁ hσ, slotInvariant_endVec s s' σ h₁ hσ]
  have hu : SlotInvariant fun s => star <| goodVec x d Y d₀ s * endVec x d Y d₀ s :=
    fun s s' σ h₁ hσ => congrArg star <| hGf s s' σ h₁ hσ
  have hSGf : symOp x d Y d₀ *ᵥ (fun s => goodVec x d Y d₀ s * endVec x d Y d₀ s) =
      fun s => goodVec x d Y d₀ s * endVec x d Y d₀ s :=
    funext <| sum_symOp_mul hGf
  rw [pairing, stateInner, edgeOp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hG <| endVec x d Y d₀, hSGf, hG]
  congr 1
  calc ∑ s, star (endVec x d Y d₀ s) * (goodVec x d Y d₀ s *
        (symOp x d Y d₀ *ᵥ (rowOp q A₀ x d Y d₀ *ᵥ
          fun s => goodVec x d Y d₀ s * endVec x d Y d₀ s)) s)
      = ∑ s, star (goodVec x d Y d₀ s * endVec x d Y d₀ s) *
          (symOp x d Y d₀ *ᵥ (rowOp q A₀ x d Y d₀ *ᵥ
            fun s => goodVec x d Y d₀ s * endVec x d Y d₀ s)) s := by
        refine sum_congr rfl fun s _ => ?_
        rw [star_mul', star_goodVec]
        ring
    _ = ∑ s, star (goodVec x d Y d₀ s * endVec x d Y d₀ s) *
          (rowOp q A₀ x d Y d₀ *ᵥ fun s => goodVec x d Y d₀ s * endVec x d Y d₀ s) s :=
        sum_mul_symOp_mulVec hu _
    _ = _ := by simp only [Matrix.mulVec, dotProduct, mul_sum]

end

/-- Removing the projections costs at most `L^{4C}` times the bad mass: `|f| ≤ L^{2C}` at both
ends. -/
theorem norm_rowPairing_sub_pairing_le {q C CX alo ahi g x : ℝ} {d : Data K}
    (hd : Admissible C CX alo ahi g x d) (hx : 1 ≤ x) (A₀ Y d₀ : ℝ) :
    ‖rowPairing q A₀ x d Y d₀ - pairing q A₀ x d Y d₀‖ ≤
      stateMass x d * Real.log x ^ (4 * C) * badMass q A₀ x d Y d₀ := by
  classical
  have hL := Real.log_nonneg hx
  have hm := stateMass_nonneg x d
  have hL4 : Real.log x ^ (4 * C) = (Real.log x ^ C) ^ 4 := by
    rw [mul_comm, Real.rpow_mul hL, ← Real.rpow_natCast]
    norm_num
  -- the difference is `∑ f̄ 𝒯 f (1 - g g')`
  rw [rowPairing_eq_sum, pairing_eq, ← mul_sub, ← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm, mul_assoc, hL4, badMass, mul_sum]
  refine mul_le_mul_of_nonneg_left (norm_sum_le _ _ |>.trans <| sum_le_sum fun s _ => ?_) hm
  rw [mul_sum]
  refine norm_sum_le _ _ |>.trans <| sum_le_sum fun s' _ => ?_
  have hdiff : star (endVec x d Y d₀ s) * (rowOp q A₀ x d Y d₀ s s' * endVec x d Y d₀ s') -
      star (goodVec x d Y d₀ s * endVec x d Y d₀ s) *
        (rowOp q A₀ x d Y d₀ s s' * (goodVec x d Y d₀ s' * endVec x d Y d₀ s')) =
      star (endVec x d Y d₀ s) * rowOp q A₀ x d Y d₀ s s' * endVec x d Y d₀ s' *
        (1 - goodVec x d Y d₀ s * goodVec x d Y d₀ s') := by
    rw [star_mul', star_goodVec]
    ring
  -- each factor `f` costs `L^{2C}`, and `1 - g g'` is at most the bad count
  rw [hdiff, norm_mul, norm_mul, norm_mul, norm_star]
  calc _
      ≤ (Real.log x ^ C) ^ 2 * ‖rowOp q A₀ x d Y d₀ s s'‖ * (Real.log x ^ C) ^ 2 *
          ((if IsGood x d Y d₀ s.1.1 s.1.2 then 0 else 1) +
            (if IsGood x d Y d₀ s'.1.1 s'.1.2 then 0 else 1)) := by
        gcongr
        · exact norm_endVec_le hd hL s
        · exact norm_endVec_le hd hL s'
        · exact norm_one_sub_goodVec_le s s'
    _ = _ := by ring

/-- The bad mass is at most `C₀ UV L^{3A₀} exp(-L^{α₋}/8)`, where `UV = d₀ Y X`. -/
theorem eventually_badMass_le {q C CX alo ahi g : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hCX : 1 ≤ CX) (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5) (hg : 0 < g) (A₀ : ℝ) :
    ∃ C₀ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      stateMass x d * badMass q A₀ x d (2 ^ j) (2 ^ k) ≤
        C₀ * (2 ^ k * 2 ^ j * d.X) * Real.log x ^ (3 * A₀) *
          Real.exp (-Real.log x ^ alo / 8) :=
  eventually_stateMass_mul_sum_le hq hq₁ hCX halo hahi hg A₀

end Erdos408.OneSided
