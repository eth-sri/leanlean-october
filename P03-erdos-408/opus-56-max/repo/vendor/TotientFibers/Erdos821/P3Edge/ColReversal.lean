module

public import Erdos821.P3Edge.BigFibres
public import Erdos821.P3Edge.MultisetSum

/-! ### Particle and memory translation lemmas -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

lemma translateParticle_add (d₁ d₂ : ℤ) {g : P.Group} (z : P.Particle g) :
    translateParticle d₁ (translateParticle d₂ z) = translateParticle (d₁ + d₂) z := by
  cases z with
  | mk p r =>
    unfold translateParticle
    congr 1
    push_cast
    ring

lemma translateParticle_zero {g : P.Group} (z : P.Particle g) :
    translateParticle 0 z = z := by
  cases z with
  | mk p r =>
    unfold translateParticle
    simp

section
variable (d : ℤ) {g : P.Group}

lemma translateParticle_neg_cancel (z : P.Particle g) :
    translateParticle (-d) (translateParticle d z) = z := by
  rw [translateParticle_add, neg_add_cancel, translateParticle_zero]

def translateParticle_equiv :
    P.Particle g ≃ P.Particle g where
  toFun := translateParticle d
  invFun := translateParticle (-d)
  left_inv := translateParticle_neg_cancel d
  right_inv := (by
      intro z
      rw [translateParticle_add, add_neg_cancel, translateParticle_zero])

lemma translateMemory_neg_cancel (z : P.Memory g) :
    translateMemory (-d) (translateMemory d z) = z := by
  unfold translateMemory
  rw [Multiset.map_map, show translateParticle (-d) ∘ translateParticle d = id by
      funext x
      exact translateParticle_neg_cancel d x, Multiset.map_id]

lemma translateMemory_add (z₁ z₂ : P.Memory g) :
    translateMemory d (z₁ + z₂) = translateMemory d z₁ + translateMemory d z₂ := by
  unfold translateMemory
  simp

lemma translateMemory_count (z : P.Memory g) (v : P.Particle g) :
    (translateMemory d z).count (translateParticle d v) = z.count v := by
  unfold translateMemory
  exact Multiset.count_map_eq_count' (translateParticle d) z ((translateParticle_equiv d).injective) v

end

lemma multFact_eq_prod_univ {α } [Fintype α] [DecidableEq α] (z) :
    multFact z = ∏ u : α, ((z.count u).factorial : ℝ) := by
  unfold multFact
  apply Finset.prod_subset (Finset.subset_univ z.toFinset)
  intro u _ hu
  simp [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hu)]

lemma multFact_translateMemory (d : ℤ) {g : P.Group} (z : P.Memory g) :
    multFact (translateMemory d z) = multFact z := by
  rw [multFact_eq_prod_univ, multFact_eq_prod_univ, ← Equiv.prod_comp (translateParticle_equiv (P := P) (g := g) d)]
  apply Finset.prod_congr rfl
  intro v _
  change (((translateMemory d z).count (translateParticle d v)).factorial : ℝ) = _
  rw [translateMemory_count]

section
variable (F : FixedData) (n : ℕ)

lemma groupMemoryMass_eq_div_multFact (g) (z) :
    P.groupMemoryMass F n g z =
      (z.map (fun u => tiltedMu F P n g u.1)).prod / multFact z := rfl

lemma groupMemoryMass_translateMemory (d) (g)
    (z) :
    P.groupMemoryMass F n g (translateMemory d z) = P.groupMemoryMass F n g z := by
  rw [groupMemoryMass_eq_div_multFact, groupMemoryMass_eq_div_multFact,
    multFact_translateMemory]
  congr 1
  unfold translateMemory
  rw [Multiset.map_map]
  rfl

end

/-! ### Multiset factorial under cons -/

lemma multFact_cons {α } [Fintype α] [DecidableEq α] (a) (u : Multiset α) :
    multFact (a ::ₘ u) = ((u.count a + 1 : ℕ) : ℝ) * multFact u := by
  rw [multFact_eq_prod_univ, multFact_eq_prod_univ, ← Finset.mul_prod_erase Finset.univ
        (fun x => (((a ::ₘ u).count x).factorial : ℝ)) (Finset.mem_univ a), ← Finset.mul_prod_erase Finset.univ
              (fun x => ((u.count x).factorial : ℝ)) (Finset.mem_univ a)]
  have hca : ((a ::ₘ u).count a).factorial =
      (u.count a + 1 : ℕ) * ((u.count a).factorial : ℝ) := by
    rw [Multiset.count_cons_self, Nat.factorial_succ, Nat.cast_mul]
  have hrest : ∏ x ∈ Finset.univ.erase a, (((a ::ₘ u).count x).factorial : ℝ) =
      ∏ x ∈ Finset.univ.erase a, ((u.count x).factorial : ℝ) := by
    apply Finset.prod_congr rfl
    intro x hx
    rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
  grind

section
variable {M : ℕ} {g : P.Group}

section
variable (z : P.Memory g)

/-! ### Index filter count and retrieval fibres -/

/-- Injective index selections matching prescribed particles on `S`. -/
def retrievalFibre
    (S : Finset (Fin M)) (w : Fin M → P.Particle g)  :=
  Finset.univ.filter (fun f =>
    Function.Injective f ∧ ∀ idx : {idx : Fin M // idx ∈ S}, memoryEntry z (f idx) = w idx.val)

lemma retrievalFibre_empty_card
    (w : Fin M → P.Particle g) :
    (retrievalFibre z (∅ : Finset (Fin M)) w).card = 1 := by
  rw [show retrievalFibre z (∅ : Finset (Fin M)) w = Finset.univ by
      ext f
      simp only [retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun idx _ _ => False.elim (Finset.notMem_empty idx.1 idx.2),
        fun idx => False.elim (Finset.notMem_empty idx.1 idx.2)⟩, Finset.card_univ, Fintype.card_fun, show Fintype.card {idx : Fin M // idx ∈ ∅ } = 0 by simp, Nat.pow_zero]

lemma retrievalFibre_insert_card
    (S : Finset (Fin M)) (a : Fin M) (ha : a ∉ S) (w : Fin M → P.Particle g) :
    (retrievalFibre z (insert a S) w).card =
      (retrievalFibre z S w).card * (z.count (w a) - (S.val.map w).count (w a)) := by
  classical
  let restrict (f : {idx : Fin M // idx ∈ insert a S} → Fin z.card) :
      {idx : Fin M // idx ∈ S} → Fin z.card :=
    fun idx => f ⟨idx.1, Finset.mem_insert_of_mem idx.2⟩
  let extFibre (f' : {idx : Fin M // idx ∈ S} → Fin z.card) :
      Finset ({idx : Fin M // idx ∈ insert a S} → Fin z.card) :=
    (retrievalFibre z (insert a S) w).filter (fun f => restrict f = f')
  have hrestrict_mem : ∀ f ∈ retrievalFibre z (insert a S) w,
      restrict f ∈ retrievalFibre z S w := by
    intro f hf
    simp only [retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    refine ⟨fun i₁ i₂ heq => ?_, fun idx => hf.2 ⟨idx.1, Finset.mem_insert_of_mem idx.2⟩⟩
    grind
  rw [show retrievalFibre z (insert a S) w = (retrievalFibre z S w).biUnion extFibre by grind, Finset.card_biUnion (by
      intro f₁ _ f₂ _ hne
      apply Finset.disjoint_filter.mpr
      grind)]
  let Z_a : Finset (Fin z.card) := Finset.univ.filter (fun j => memoryEntry z j = w a)
  have hZa_card : Z_a.card = z.count (w a) := (show z.count (w a) = (Finset.univ.filter (fun i : Fin z.card => memoryEntry z i = w a)).card by
      conv_lhs => rw [← memoryEntry_enumeration z]
      rw [Multiset.count_map, show Finset.univ.val.filter (fun i => w a = memoryEntry z i) = (Finset.univ.filter (fun i => memoryEntry z i = w a)).val by
          rw [Finset.filter_val]
          apply Multiset.filter_congr
          grind, Finset.card_def]).symm
  rw [Finset.sum_congr rfl (show ∀ f' ∈ retrievalFibre z S w, (extFibre f').card = z.count (w a) - (S.val.map w).count (w a) by
      intro f' hf'
      have hf'_prop : Function.Injective f' ∧
          ∀ idx : {idx : Fin M // idx ∈ S}, memoryEntry z (f' idx) = w idx.val := by
        simpa only [retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and] using hf'
      let I_f' : Finset (Fin z.card) := Finset.univ.image f'
      let avail : Finset (Fin z.card) := Z_a \ I_f'
      have hbij : (extFibre f').card = avail.card := by
        apply Finset.card_bij (fun f _ => f ⟨a, Finset.mem_insert_self a S⟩)
        · intro f hf
          simp only [extFibre, retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          obtain ⟨⟨hfinj, hfval⟩, hres⟩ := hf
          simp only [avail, Z_a, I_f', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_image, not_exists]
          refine ⟨hfval ⟨a, Finset.mem_insert_self a S⟩, fun idx hcon => ?_⟩
          grind
        · intro f₁ hf₁ f₂ hf₂ heq_a
          simp only [extFibre, Finset.mem_filter] at hf₁ hf₂
          funext idx
          by_cases hia : idx.1 = a
          · grind
          · have his := Finset.mem_of_mem_insert_of_ne idx.2 hia
            rw [show idx = ⟨idx.1, Finset.mem_insert_of_mem his⟩ from Subtype.ext rfl]
            have h1 : restrict f₁ ⟨idx.1, his⟩ = f' ⟨idx.1, his⟩ := by grind
            grind
        · intro j₀ hj₀
          simp only [avail, Z_a, I_f', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_image, not_exists] at hj₀
          let f : {idx : Fin M // idx ∈ insert a S} → Fin z.card :=
            fun idx => if h : idx.1 = a then j₀
              else f' ⟨idx.1, Finset.mem_of_mem_insert_of_ne idx.2 h⟩
          have hfa : f ⟨a, Finset.mem_insert_self a S⟩ = j₀ := dite_eq_left rfl
          have hres : restrict f = f' := by
            grind
          have hfval : ∀ idx : {idx : Fin M // idx ∈ insert a S},
              memoryEntry z (f idx) = w idx.val := by
            intro idx
            by_cases h : idx.1 = a
            · grind
            · dsimp [f]
              rw [dite_eq_right h]
              exact hf'_prop.2 ⟨idx.1, Finset.mem_of_mem_insert_of_ne idx.2 h⟩
          have hfinj : Function.Injective f := by
            intro i₁ i₂ heq
            dsimp [f] at heq
            by_cases h₁ : i₁.1 = a <;> by_cases h₂ : i₂.1 = a
            · grind
            · rw [dite_eq_left h₁, dite_eq_right h₂] at heq
              exact False.elim (hj₀.2 _ heq.symm)
            · rw [dite_eq_right h₁, dite_eq_left h₂] at heq
              exact False.elim (hj₀.2 _ heq)
            grind
          refine ⟨f, ?_, hfa⟩
          simp only [extFibre, retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and]
          grind
      rw [hbij]
      have hinter_card : (I_f' ∩ Z_a).card = (S.val.map w).count (w a) := by
        rw [show I_f' ∩ Z_a = (Finset.univ.filter (fun idx : {idx : Fin M // idx ∈ S} => w idx.val = w a)).image f' by
            ext j
            simp only [I_f', Z_a, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · grind
            grind, Finset.card_image_of_injective _ hf'_prop.1]
        rw [Multiset.count_map, show (S.val.filter (fun idx => w a = w idx)).card = (S.filter (fun idx => w idx = w a)).card by
            rw [Finset.card_def, Finset.filter_val]
            congr 1
            apply Multiset.filter_congr
            grind]
        apply Finset.card_bij (fun idx _ => idx.val)
        · simp
        · simp
        · intro idx hidx
          simp only [Finset.mem_filter] at hidx
          exact ⟨⟨idx, hidx.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx.2⟩, rfl⟩
      grind), Finset.sum_const, smul_eq_mul]

end

/-- Fundamental factorial identity for `retrievalFibre`:
`card (retrievalFibre (u + S.map w) S w) * multFact u = multFact (u + S.map w)`. -/
lemma retrievalFibre_card_mul_multFact
    (u : P.Memory g) (S : Finset (Fin M)) (w : Fin M → P.Particle g) :
    ((retrievalFibre (u + S.val.map w) S w).card : ℝ) * multFact u =
      multFact (u + S.val.map w) := by
  classical
  induction S using Finset.induction_on generalizing u with
  | empty =>
    rw [retrievalFibre_empty_card _ w, show (∅ : Finset (Fin M)).val.map w = 0 from rfl, add_zero, Nat.cast_one, one_mul]
  | @insert a S ha ih =>
    set z := u + (insert a S).val.map w
    have hcard := retrievalFibre_insert_card z S a ha w
    have hz_eq : z = w a ::ₘ u + S.val.map w := by
      change u + (insert a S).val.map w = w a ::ₘ u + S.val.map w
      rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, add_comm u _,
        Multiset.cons_add, add_comm (S.val.map w) u, ← Multiset.cons_add]
    rw [show z.count (w a) - (S.val.map w).count (w a) = u.count (w a) + 1 by rw [hz_eq, Multiset.count_add, Multiset.count_cons_self, Nat.add_sub_cancel], show (retrievalFibre z S w).card = (retrievalFibre (w a ::ₘ u + S.val.map w) S w).card by grind] at hcard
    have hcast : (retrievalFibre z (insert a S) w).card =
        (retrievalFibre (w a ::ₘ u + S.val.map w) S w).card *
          ((u.count (w a) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    grind [multFact_cons]

end

/-- Weighted factorial identity: multiplying `retrievalFibre.card` by `groupMemoryMass`
extracts the product of `tiltedMu` over `S` and leaves `groupMemoryMass u`. -/
lemma retrievalFibre_card_mul_groupMemoryMass (F) (n)
    {M : ℕ} {g : P.Group} (u : P.Memory g)
    (S : Finset (Fin M)) (w : Fin M → P.Particle g) :
    ((retrievalFibre (u + S.val.map w) S w).card : ℝ) *
      P.groupMemoryMass F n g (u + S.val.map w) =
    P.groupMemoryMass F n g u *
      ∏ idx ∈ S, tiltedMu F P n g (w idx).1 := by
  set z := u + S.val.map w
  rw [groupMemoryMass_eq_div_multFact, groupMemoryMass_eq_div_multFact]
  have hprod := show ((u + S.val.map w).map (fun p => tiltedMu F P n g p.1)).prod = (u.map (fun p => tiltedMu F P n g p.1)).prod * ∏ idx ∈ S, tiltedMu F P n g (w idx).1 by simp
  have hfact := retrievalFibre_card_mul_multFact u S w
  have hfu : multFact u ≠ 0 := ne_of_gt (multFact_pos u)
  have hfz : multFact z ≠ 0 := ne_of_gt (multFact_pos z)
  grind

/-! ### Per-big-group reversal and active-label swap -/

lemma storedMemory_eq_val_map {M : ℕ} {g : P.Group} (a : Fin M → P.Prime g)
    (B : Finset (Fin M)) :
    storedMemory a B = B.val.map (fun i => (⟨a i, 0⟩ : P.Particle g)) := by
  unfold storedMemory
  rw [← Multiset.map_coe, Finset.coe_toList]

lemma translateMemory_storedMemory (delta) {M : ℕ} {g : P.Group}
    (a : Fin M → P.Prime g) (B : Finset (Fin M)) :
    translateMemory delta (storedMemory a B) =
      B.val.map (fun i => (⟨a i, delta⟩ : P.Particle g)) := by
  rw [storedMemory_eq_val_map]
  unfold translateMemory
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  dsimp [translateParticle]
  simp

lemma subtype_univ_map_eq {M } {α } (S : Finset (Fin M)) (w : Fin M → α) :
    (Finset.univ : Finset {idx : Fin M // idx ∈ S}).val.map (fun idx => w idx.val) =
      S.val.map w := by
  simpa [Finset.map_val, Multiset.map_map] using congrArg (fun t => t.val.map w) (Finset.attach_map_val (s := S))

lemma sdiff_val_add_val {α } [Fintype α] [DecidableEq α] (B) :
    (Finset.univ \ B).val + B.val = (Finset.univ : Finset α).val := by
  ext x
  rw [Multiset.count_add,
    Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ x)]
  by_cases hx : x ∈ B
  · rw [Multiset.count_eq_zero.mpr (by grind), Multiset.count_eq_one_of_mem B.nodup hx]
  · rw [Multiset.count_eq_one_of_mem (Finset.univ \ B).nodup (by grind),
      Multiset.count_eq_zero.mpr hx]

lemma deleteMemoryIndices_add_selected {M : ℕ} {g : P.Group} (z : P.Memory g)
    (S : Finset (Fin M)) (f : {idx : Fin M // idx ∈ S} → Fin z.card)
    (hf : Function.Injective f) :
    deleteMemoryIndices z (Finset.univ.image f) +
      (Finset.univ : Finset {idx : Fin M // idx ∈ S}).val.map
        (fun idx => memoryEntry z (f idx)) = z := by
  rw [deleteMemoryIndices_eq_map, show Finset.univ.val.map (fun idx => memoryEntry z (f idx)) = (Finset.univ.image f).val.map (memoryEntry z) by
      rw [← show Finset.univ.val.map f = (Finset.univ.image f).val by
          symm
          exact Finset.image_val_of_injOn hf.injOn, Multiset.map_map]
      rfl, ← Multiset.map_add, sdiff_val_add_val, memoryEntry_enumeration]

/-- If a valid retrieval map `f_g` exists for `(s_g, t_g)`, then `s_g` and `t_g` decompose
over the surviving multiset `u_g = deleteMemoryIndices s_g (image f_g)` and `s_g` is
uniquely determined by `(t_g, delta, a_g, b_g, B_g, A_g)`. -/
lemma valid_bigGroup_decomp (delta : ℤ) (g : P.BigGroup)
    (a_g b_g : Fin (J + F.ell) → P.Prime g.val)
    (s_g t_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin s_g.card)
    (hinj : Function.Injective f_g)
    (hret : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g},
      (memoryEntry s_g (f_g idx)).1 = b_g idx.val ∧
      (memoryEntry s_g (f_g idx)).2 + (delta : ZMod (memoryEntry s_g (f_g idx)).1.val) = 0)
    (ht_eq : t_g = translateMemory delta
      (deleteMemoryIndices s_g (Finset.univ.image f_g) + storedMemory a_g B_g)) :
    let u_g := deleteMemoryIndices s_g (Finset.univ.image f_g)
    let w_A : Fin (J + F.ell) → P.Particle g.val :=
      fun idx => ⟨b_g idx, -(delta : ZMod (b_g idx).val)⟩
    let w_B : Fin (J + F.ell) → P.Particle g.val :=
      fun idx => ⟨a_g idx, (delta : ZMod (a_g idx).val)⟩
    f_g ∈ retrievalFibre s_g A_g w_A ∧
    s_g = u_g + A_g.val.map w_A ∧
    t_g = translateMemory delta u_g + B_g.val.map w_B ∧
    u_g = translateMemory (-delta) t_g - storedMemory a_g B_g ∧
    s_g = (translateMemory (-delta) t_g - storedMemory a_g B_g) + A_g.val.map w_A := by
  intro u_g w_A w_B
  have hentry : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g},
      memoryEntry s_g (f_g idx) = w_A idx.val := by
    intro idx
    rcases hret idx with ⟨h1, h2⟩
    rcases hp : memoryEntry s_g (f_g idx) with ⟨p, r⟩
    rw [hp] at h1 h2
    subst h1
    have hr : r = -delta := eq_neg_of_add_eq_zero_left h2
    subst hr
    rfl
  have hf_mem : f_g ∈ retrievalFibre s_g A_g w_A := by
    simp only [retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and]
    grind
  have hs_eq : s_g = u_g + A_g.val.map w_A := by
    have hdel := deleteMemoryIndices_add_selected s_g A_g f_g hinj
    have hmap : Finset.univ.val.map
        (fun idx => memoryEntry s_g (f_g idx)) = A_g.val.map w_A := by
      rw [Multiset.map_congr rfl (fun idx _ => hentry idx)]
      exact subtype_univ_map_eq A_g w_A
    grind
  have ht_decomp : t_g = translateMemory delta u_g + B_g.val.map w_B := by
    rw [ht_eq, translateMemory_add, translateMemory_storedMemory]
  have hu_eq : u_g = translateMemory (-delta) t_g - storedMemory a_g B_g := by
    have h1 := congrArg (translateMemory (-delta)) ht_eq
    rw [translateMemory_neg_cancel] at h1
    rw [h1, Multiset.add_sub_cancel_right]
  grind

variable (F : FixedData)

section
variable (m : ℕ)

/-- Ratio bound between `(P.V g.val) ^ (-(A_g.card : ℤ))` and `(P.V g.val) ^ (-(B_g.card : ℤ))`. -/
def colRevConst  :=
  max 1 (F.vMin⁻¹ ^ (F.ell + m)) * max 1 (F.vMax ^ (F.ell + m))

lemma colRevConst_ge_one : 1 ≤ colRevConst F m := by
  unfold colRevConst
  have h1 : 1 ≤ max 1 (F.vMin⁻¹ ^ (F.ell + m)) := le_max_left _ _
  have h2 : 1 ≤ max 1 (F.vMax ^ (F.ell + m)) := le_max_left _ _
  nlinarith

lemma colRevConst_pos : 0 < colRevConst F m :=
  lt_of_lt_of_le zero_lt_one (colRevConst_ge_one F m)

end

lemma groupMemoryMass_nonneg (n) {g }
    (htilted : ∀ p, 0 ≤ tiltedMu F P n g p) (z) :
    0 ≤ P.groupMemoryMass F n g z := by
  rw [groupMemoryMass_eq_div_multFact]
  apply div_nonneg _ (multFact_pos z).le
  refine Multiset.prod_nonneg ?_
  intro r hr
  rcases Multiset.mem_map.mp hr with ⟨p, _, rfl⟩
  exact htilted p.1

/-- Per-big-group factorial reversal inequality:
when a valid retrieval map `f₀` exists for `(s_g, t_g)`, multiplying `(retrievalFibre s_g A_g w_A).card`
by the source big-group mass and forward big-group edge weight is bounded by `colRevConst F m`
times the target big-group mass times the sum over reversed retrieval maps `f'_g` of
`bigGroupWeight F r n ν (-delta) g b_g t_g A_g B_g f'_g a_g`. -/
lemma col_bigGroup_reversal_le (r : MemoryParameters F) (n : ℕ)
    (ν : Pattern P J F.ell m) (delta : ℤ) (g : P.BigGroup)
    (hVlo : F.vMin ≤ P.V g.val) (hVhi : P.V g.val ≤ F.vMax)
    (htilted_nn : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (a_g b_g : Fin (J + F.ell) → P.Prime g.val)
    (s_g t_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (f₀ : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin s_g.card)
    (hB : ∀ idx ∈ B_g, ¬ ν.shared g.val idx)
    (hA : ∀ idx ∈ A_g, ¬ ν.shared g.val idx)
    (hsh : ∀ idx : Fin (J + F.ell), ν.shared g.val idx → a_g idx = b_g idx)
    (hinj : Function.Injective f₀)
    (hret : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g},
      (memoryEntry s_g (f₀ idx)).1 = b_g idx.val ∧
      (memoryEntry s_g (f₀ idx)).2 + (delta : ZMod (memoryEntry s_g (f₀ idx)).1.val) = 0)
    (ht_eq : t_g = translateMemory delta
      (deleteMemoryIndices s_g (Finset.univ.image f₀) + storedMemory a_g B_g)) :
    let w_A : Fin (J + F.ell) → P.Particle g.val :=
      fun idx => ⟨b_g idx, -(delta : ZMod (b_g idx).val)⟩
    ((retrievalFibre s_g A_g w_A).card : ℝ) *
      (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
      P.groupMemoryMass F n g.val s_g *
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)) *
      (P.V g.val) ^ (-(A_g.card : ℤ)) *
      r.rho ^ (zeroMemoryIndices s_g).card *
      (r.v ^ A_g.card / r.v ^ B_g.card) ≤
    colRevConst F m *
      (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
      P.groupMemoryMass F n g.val t_g *
      ∑ f'_g : {idx : Fin (J + F.ell) // idx ∈ B_g} → Fin t_g.card,
        if bigGroupValid ν (-delta) g b_g t_g A_g B_g f'_g a_g then
          bigGroupWeight F r n ν (-delta) g b_g t_g A_g B_g f'_g a_g
        else 0 := by
  intro w_A
  set u_g := deleteMemoryIndices s_g (Finset.univ.image f₀)
  let w_B : Fin (J + F.ell) → P.Particle g.val :=
    fun idx => ⟨a_g idx, (delta : ZMod (a_g idx).val)⟩
  obtain ⟨_, hs_eq, ht_decomp, _, _⟩ :=
    valid_bigGroup_decomp delta g a_g b_g s_g t_g B_g A_g f₀ hinj hret ht_eq
  have hVpos : 0 < P.V g.val := lt_of_lt_of_le F.vMin_pos hVlo
  have hrev_s : ((retrievalFibre s_g A_g w_A).card : ℝ) * P.groupMemoryMass F n g.val s_g =
      P.groupMemoryMass F n g.val u_g * ∏ idx ∈ A_g, tiltedMu F P n g.val (b_g idx) := by
    grind [retrievalFibre_card_mul_groupMemoryMass]
  have hrev_t : ((retrievalFibre t_g B_g w_B).card : ℝ) * P.groupMemoryMass F n g.val t_g =
      P.groupMemoryMass F n g.val u_g * ∏ idx ∈ B_g, tiltedMu F P n g.val (a_g idx) := by
    grind [retrievalFibre_card_mul_groupMemoryMass, groupMemoryMass_translateMemory]
  have hswap := show (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) * (∏ idx ∈ A_g, tiltedMu F P n g.val (b_g idx)) * (∏ idx : Fin (J + F.ell), if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)) = (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) * (∏ idx ∈ B_g, tiltedMu F P n g.val (a_g idx)) * (∏ idx : Fin (J + F.ell), if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) by
      have hcombine : ∀ (c_g : Fin (J + F.ell) → P.Prime g.val) (S_g : Finset (Fin (J + F.ell))),
          (∀ idx ∈ S_g, ¬ ν.shared g.val idx) →
          (∏ idx ∈ S_g, tiltedMu F P n g.val (c_g idx)) *
            (∏ idx : Fin (J + F.ell),
              if ν.shared g.val idx ∨ idx ∈ S_g then 1 else tiltedMu F P n g.val (c_g idx)) =
          ∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx then 1 else tiltedMu F P n g.val (c_g idx) := by
        intro c_g S_g hS
        rw [show (∏ idx ∈ S_g, tiltedMu F P n g.val (c_g idx)) = ∏ idx : Fin (J + F.ell), if idx ∈ S_g then tiltedMu F P n g.val (c_g idx) else 1 by simp, ← Finset.prod_mul_distrib]
        grind
      rw [mul_assoc, hcombine b_g A_g hA, mul_assoc, hcombine a_g B_g hB,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      grind
  have hmass_eq : ((retrievalFibre s_g A_g w_A).card : ℝ) *
      (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
      P.groupMemoryMass F n g.val s_g *
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)) =
      (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
      P.groupMemoryMass F n g.val t_g *
      ((retrievalFibre t_g B_g w_B).card : ℝ) *
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) := by
    calc ((retrievalFibre s_g A_g w_A).card : ℝ) *
          (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
          P.groupMemoryMass F n g.val s_g *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))
        = (((retrievalFibre s_g A_g w_A).card : ℝ) * P.groupMemoryMass F n g.val s_g) *
          (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)) := by ring
      _ = P.groupMemoryMass F n g.val u_g *
          ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
            (∏ idx ∈ A_g, tiltedMu F P n g.val (b_g idx)) *
            (∏ idx : Fin (J + F.ell),
              if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))) := by
        grind
      _ = (P.groupMemoryMass F n g.val u_g * ∏ idx ∈ B_g, tiltedMu F P n g.val (a_g idx)) *
          (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) := by
        grind
      _ = (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
          P.groupMemoryMass F n g.val t_g *
          ((retrievalFibre t_g B_g w_B).card : ℝ) *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) := by
        grind
  have hV_swap := show (P.V g.val) ^ (-(A_g.card : ℤ)) ≤ colRevConst F m * (P.V g.val) ^ (-(B_g.card : ℤ)) by
      have hVpos := lt_of_lt_of_le F.vMin_pos hVlo
      have hB_pos : 0 < (P.V g.val) ^ (-(B_g.card : ℤ)) := zpow_pos hVpos _
      have hB_cancel : (P.V g.val) ^ (B_g.card : ℤ) * (P.V g.val) ^ (-(B_g.card : ℤ)) = 1 := by
        rw [← zpow_add₀ (ne_of_gt hVpos), add_neg_cancel, zpow_zero]
      calc _
          = (P.V g.val) ^ (-(A_g.card : ℤ)) *
              ((P.V g.val) ^ (B_g.card : ℤ) * (P.V g.val) ^ (-(B_g.card : ℤ))) := by
            grind
        _ = ((P.V g.val) ^ (-(A_g.card : ℤ)) * (P.V g.val) ^ (B_g.card : ℤ)) *
              (P.V g.val) ^ (-(B_g.card : ℤ)) := by ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ hB_pos.le
            unfold colRevConst
            exact mul_le_mul (by
                calc _
                    ≤ ((P.V g.val)⁻¹) ^ A_g.card := by simp
                  _ ≤ _ :=
                      pow_le_pow_left₀ (inv_nonneg.mpr hVpos.le) (inv_anti₀ F.vMin_pos hVlo) _
                  _ ≤ _ := by
                      rcases le_or_gt (F.vMin⁻¹) 1 with hle1 | hgt1
                      · exact le_trans (pow_le_one₀ (inv_nonneg.mpr F.vMin_pos.le) hle1) (le_max_left _ _)
                      · exact le_trans (pow_le_pow_right₀ hgt1.le (prom_card_le ν g A_g hA)) (le_max_right _ _)) (by
                rw [zpow_natCast]
                calc _
                    ≤ _ := pow_le_pow_left₀ hVpos.le hVhi _
                  _ ≤ _ := by
                      rcases le_or_gt F.vMax 1 with hle1 | hgt1
                      · exact le_trans (pow_le_one₀ (le_trans hVpos.le hVhi) hle1) (le_max_left _ _)
                      · exact le_trans (pow_le_pow_right₀ hgt1.le (prom_card_le ν g B_g hB)) (le_max_right _ _)) (zpow_nonneg hVpos.le _)
              (le_trans zero_le_one (le_max_left _ _))
  have hfibre_term : ∀ f'_g ∈ retrievalFibre t_g B_g w_B,
      bigGroupValid ν (-delta) g b_g t_g A_g B_g f'_g a_g ∧
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
      (P.V g.val) ^ (-(B_g.card : ℤ)) *
      r.rho ^ (zeroMemoryIndices s_g).card *
      (r.v ^ A_g.card / r.v ^ B_g.card) =
      bigGroupWeight F r n ν (-delta) g b_g t_g A_g B_g f'_g a_g := by
    intro f'_g hf'_g
    simp only [retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hf'_g
    obtain ⟨hf'_inj, hf'_val⟩ := hf'_g
    have hdel_t : deleteMemoryIndices t_g (Finset.univ.image f'_g) =
        translateMemory delta u_g := by
      have h1 := deleteMemoryIndices_add_selected t_g B_g f'_g hf'_inj
      rw [show Finset.univ.val.map (fun idx => memoryEntry t_g (f'_g idx)) = B_g.val.map w_B by
          rw [Multiset.map_congr rfl (fun idx _ => hf'_val idx)]
          exact subtype_univ_map_eq B_g w_B] at h1
      exact add_right_cancel (h1.trans ht_decomp)
    have hmem_s : translateMemory (-delta)
        (deleteMemoryIndices t_g (Finset.univ.image f'_g) + storedMemory b_g A_g) = s_g := by
      rw [hdel_t, translateMemory_add, translateMemory_neg_cancel,
        translateMemory_storedMemory]
      simp only [Int.cast_neg]
      exact hs_eq.symm
    refine ⟨by
        refine ⟨hA, hB, fun j hj => hsh (ν.slot j) ⟨j, rfl, hj⟩, fun idx => ?_⟩
        have he := hf'_val idx
        rw [he]
        dsimp [w_B]
        simp, ?_⟩
    unfold bigGroupWeight
    grind
  have hvpos : 0 < r.v := lt_trans zero_lt_one r.v_gt
  have hP_t_nn : 0 ≤ (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
      P.groupMemoryMass F n g.val t_g :=
    mul_nonneg (Finset.prod_nonneg (fun idx _ => htilted_nn _))
      (groupMemoryMass_nonneg F n htilted_nn t_g)
  have hrest_nn : 0 ≤ ((retrievalFibre t_g B_g w_B).card : ℝ) *
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
      r.rho ^ (zeroMemoryIndices s_g).card *
      (r.v ^ A_g.card / r.v ^ B_g.card) := by
    apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg (Nat.cast_nonneg _)
        apply Finset.prod_nonneg (fun idx _ => ?_)
        grind
      · exact pow_nonneg r.rho_pos.le _
    positivity
  calc _
      = ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
          P.groupMemoryMass F n g.val t_g) *
        ((((retrievalFibre t_g B_g w_B).card : ℝ) *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
          r.rho ^ (zeroMemoryIndices s_g).card *
          (r.v ^ A_g.card / r.v ^ B_g.card)) *
          (P.V g.val) ^ (-(A_g.card : ℤ))) := by
        grind
    _ ≤ ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
          P.groupMemoryMass F n g.val t_g) *
        ((((retrievalFibre t_g B_g w_B).card : ℝ) *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
          r.rho ^ (zeroMemoryIndices s_g).card *
          (r.v ^ A_g.card / r.v ^ B_g.card)) *
          (colRevConst F m * (P.V g.val) ^ (-(B_g.card : ℤ)))) := by
        apply mul_le_mul_of_nonneg_left _ hP_t_nn
        exact mul_le_mul_of_nonneg_left hV_swap hrest_nn
    _ = colRevConst F m *
          (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
          P.groupMemoryMass F n g.val t_g *
          (((retrievalFibre t_g B_g w_B).card : ℝ) *
            ((∏ idx : Fin (J + F.ell),
              if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
            (P.V g.val) ^ (-(B_g.card : ℤ)) *
            r.rho ^ (zeroMemoryIndices s_g).card *
            (r.v ^ A_g.card / r.v ^ B_g.card))) := by ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (by
            rw [← nsmul_eq_mul, ← Finset.sum_const, show (∑ f'_g ∈ retrievalFibre t_g B_g w_B, ((∏ idx : Fin (J + F.ell), if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) * (P.V g.val) ^ (-(B_g.card : ℤ)) * r.rho ^ (zeroMemoryIndices s_g).card * (r.v ^ A_g.card / r.v ^ B_g.card))) = ∑ f'_g ∈ retrievalFibre t_g B_g w_B, if bigGroupValid ν (-delta) g b_g t_g A_g B_g f'_g a_g then bigGroupWeight F r n ν (-delta) g b_g t_g A_g B_g f'_g a_g else 0 by
                apply Finset.sum_congr rfl
                grind]
            apply Finset.sum_le_univ_sum_of_nonneg
            intro f'_g
            split_ifs
            · exact bigGroupWeight_nonneg F r n ν (-delta) g hVpos htilted_nn _ _ _ _ _ _
            positivity)
        rw [show colRevConst F m * (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) * P.groupMemoryMass F n g.val t_g = colRevConst F m * ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) * P.groupMemoryMass F n g.val t_g) by ring]
        exact mul_nonneg (colRevConst_pos F m).le hP_t_nn

