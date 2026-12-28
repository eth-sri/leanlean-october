module
public import InfinitaryLogic.Scott.BackAndForth
public import InfinitaryLogic.Descriptive.StructureIsoSetoid
public import InfinitaryLogic.Descriptive.Topology
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Topology.Constructions
@[expose] public section
/-!
# Back-and-forth equivalent codes in a closed set

A closed set of codes which contains, for every countable level, two distinct codes that are
back-and-forth equivalent at this level contains two distinct codes of isomorphic structures.
-/
universe u v
namespace FirstOrder.Language
open Cardinal Fin Filter
variable {L : Language.{u, v}} [L.IsRelational]

/-- An option which works at every countable level can be chosen among countably many. -/
theorem exists_forall_lt_of_countable {K : Type*} [Countable K] {Φ : K → Ordinal.{0} → Prop}
    (hm : ∀ k η β, β ≤ η → Φ k η → Φ k β) (h : ∀ η < (aleph 1).ord, ∃ k, Φ k η) :
    ∃ k, ∀ η < (aleph 1).ord, Φ k η := by
  by_contra! hc
  choose f hf hf' using hc
  have : Nonempty K := (h 0 (isSuccLimit_ord (aleph0_le_aleph 1)).pos).nonempty
  obtain ⟨e, he⟩ := exists_surjective_nat K
  obtain ⟨k, hk⟩ := h (⨆ i, f (e i)) (by
    rw [ord_aleph] at hf ⊢
    exact Ordinal.iSup_lt_omega_one fun i => hf (e i))
  obtain ⟨i, rfl⟩ := he k
  exact hf' _ (hm _ _ _ (Ordinal.le_iSup (fun i => f (e i)) i) hk)

/-- Back-and-forth equivalence of two coded structures at tuples. -/
abbrev CodesMatch (p : L.StructureSpace × L.StructureSpace) (η : Ordinal.{0}) {n : ℕ}
    (a b : Fin n → ℕ) : Prop := @BFEquiv L ℕ p.1.toStructure ℕ p.2.toStructure η n a b

theorem CodesMatch.mono {p : L.StructureSpace × L.StructureSpace} {η β n} {a b : Fin n → ℕ}
    (hβ : β ≤ η) (h : CodesMatch p η a b) : CodesMatch p β a b :=
  @BFEquiv.monotone L ℕ p.1.toStructure ℕ p.2.toStructure n _ _ hβ _ _ h

/-- Two tuples are matched at every countable level by a pair of codes in `W`. -/
def Matched (W : Set (L.StructureSpace × L.StructureSpace)) {n : ℕ} (a b : Fin n → ℕ) : Prop :=
  ∀ η : Ordinal.{0}, η < (aleph 1).ord → ∃ p ∈ W, CodesMatch p η a b

/-- Matched tuples extend by a given number on both sides, deciding a given query. -/
theorem Matched.step [Encodable (L.RelQueryOn ℕ)] {W : Set (L.StructureSpace × L.StructureSpace)}
    {n : ℕ} {a b : Fin n → ℕ} (h : Matched W a b) (i : ℕ) :
    ∃ W' ⊆ W, ∃ (n' : ℕ) (a' b' : Fin n' → ℕ), Matched W' a' b' ∧
      (∀ j, ∃ j', a' j' = a j ∧ b' j' = b j) ∧ (∃ j, a' j = i) ∧ (∃ j, b' j = i) ∧
        ∀ q, Encodable.encode q = i → ∃ z, ∀ p ∈ W', (p.1 q, p.2 q) = z := by
  have hs {η : Ordinal.{0}} (hη : η < (aleph 1).ord) : Order.succ η < (aleph 1).ord :=
    (isSuccLimit_ord (aleph0_le_aleph 1)).succ_lt hη
  obtain ⟨m', h₁⟩ : ∃ m', Matched W (snoc a i : Fin (n + 1) → ℕ) (snoc b m') :=
    exists_forall_lt_of_countable (fun _ _ _ hβ ⟨p, hp, h⟩ => ⟨p, hp, h.mono hβ⟩) fun η hη => by
      obtain ⟨p, hp, h⟩ := h _ (hs hη)
      exact (@BFEquiv.forth L ℕ p.1.toStructure ℕ p.2.toStructure _ _ _ _ h i).imp fun _ h => ⟨p, hp, h⟩
  obtain ⟨m, h₂⟩ : ∃ m, Matched W (snoc (snoc a i : Fin (n + 1) → ℕ) m : Fin (n + 1 + 1) → ℕ)
      (snoc (snoc b m' : Fin (n + 1) → ℕ) i) :=
    exists_forall_lt_of_countable (fun _ _ _ hβ ⟨p, hp, h⟩ => ⟨p, hp, h.mono hβ⟩) fun η hη => by
      obtain ⟨p, hp, h⟩ := h₁ _ (hs hη)
      exact (@BFEquiv.back L ℕ p.1.toStructure ℕ p.2.toStructure _ _ _ _ h i).imp fun _ h => ⟨p, hp, h⟩
  obtain ⟨z, h₃⟩ : ∃ z, Matched (W ∩ {p | ∀ q, Encodable.encode q = i → (p.1 q, p.2 q) = z})
      (snoc (snoc a i : Fin (n + 1) → ℕ) m : Fin (n + 1 + 1) → ℕ)
      (snoc (snoc b m' : Fin (n + 1) → ℕ) i) :=
    exists_forall_lt_of_countable (fun _ _ _ hβ ⟨p, hp, h⟩ => ⟨p, hp, h.mono hβ⟩) fun η hη => by
      obtain ⟨p, hp, h⟩ := h₂ η hη
      by_cases hq : ∃ q : L.RelQueryOn ℕ, Encodable.encode q = i
      · obtain ⟨q, rfl⟩ := hq
        exact ⟨(p.1 q, p.2 q), p, ⟨hp, fun q' h => by rw [Encodable.encode_injective h]⟩, h⟩
      · exact ⟨(true, true), p, ⟨hp, fun q h => (hq ⟨q, h⟩).elim⟩, h⟩
  exact ⟨_, Set.inter_subset_left, _, _, _, h₃, fun j => ⟨j.castSucc.castSucc, by simp, by simp⟩,
    ⟨(last n).castSucc, by simp⟩, ⟨last _, by simp⟩, fun q hq => ⟨z, fun p hp => hp.2 q hq⟩⟩

theorem exists_iso_of_bfEquiv [Countable (Σ l, L.Relations l)] {P : Set L.StructureSpace}
    (hP : IsClosed P) (h : ∀ η : Ordinal.{0}, η < (aleph 1).ord → ∃ c ∈ P, ∃ d ∈ P,
      c ≠ d ∧ CodesMatch (c, d) η Fin.elim0 Fin.elim0) :
    ∃ c ∈ P, ∃ d ∈ P, c ≠ d ∧ (structureIsoSetoid L).r c d := by
  have := Encodable.ofCountable (L.RelQueryOn ℕ)
  obtain ⟨q₀, h₀⟩ : ∃ q, Matched {p : L.StructureSpace × L.StructureSpace |
      p.1 ∈ P ∧ p.2 ∈ P ∧ p.1 q ≠ p.2 q} Fin.elim0 Fin.elim0 :=
    exists_forall_lt_of_countable (fun _ _ _ hβ ⟨p, hp, h⟩ => ⟨p, hp, h.mono hβ⟩) fun η hη => by
      obtain ⟨c, hc, d, hd, hne, h⟩ := h η hη
      exact (Function.ne_iff.mp hne).imp fun q hq => ⟨(c, d), ⟨hc, hd, hq⟩, h⟩
  let Node := {t : Set (L.StructureSpace × L.StructureSpace) × Σ n, (Fin n → ℕ) × (Fin n → ℕ) //
    Matched t.1 t.2.2.1 t.2.2.2}
  have step (t : Node) (i : ℕ) : ∃ t' : Node, t'.1.1 ⊆ t.1.1 ∧
      (∀ j, ∃ j', t'.1.2.2.1 j' = t.1.2.2.1 j ∧ t'.1.2.2.2 j' = t.1.2.2.2 j) ∧
        (∃ j, t'.1.2.2.1 j = i) ∧ (∃ j, t'.1.2.2.2 j = i) ∧
          ∀ q, Encodable.encode q = i → ∃ z, ∀ p ∈ t'.1.1, (p.1 q, p.2 q) = z := by
    obtain ⟨W, hW, n, a, b, hm, h⟩ := t.2.step i
    exact ⟨⟨(W, ⟨n, a, b⟩), hm⟩, hW, h⟩
  choose f hf using step
  let t (i : ℕ) : Node := Nat.rec ⟨(_, ⟨0, _, _⟩), h₀⟩ (fun i t => f t i) i
  have hsub {i j} (hij : i ≤ j) : (t j).1.1 ⊆ (t i).1.1 := by
    induction hij with
    | refl => rfl
    | step _ ih => exact (hf _ _).1.trans ih
  have hext {i j} (hij : i ≤ j) (k) : ∃ k', (t j).1.2.2.1 k' = (t i).1.2.2.1 k ∧
      (t j).1.2.2.2 k' = (t i).1.2.2.2 k := by
    induction hij with
    | refl => exact ⟨k, rfl, rfl⟩
    | step _ ih =>
      obtain ⟨k', h₁, h₂⟩ := ih
      obtain ⟨k'', h₃, h₄⟩ := (hf _ _).2.1 k'
      exact ⟨k'', h₃.trans h₁, h₄.trans h₂⟩
  have hpos : (0 : Ordinal.{0}) < (aleph 1).ord := (isSuccLimit_ord (aleph0_le_aleph 1)).pos
  choose p hp hbf using fun i => (t i).2 0 hpos
  have hbit {q : L.RelQueryOn ℕ} {i j} (hi : Encodable.encode q < i) (hj : Encodable.encode q < j) :
      ((p i).1 q, (p i).2 q) = ((p j).1 q, (p j).2 q) := by
    obtain ⟨z, hz⟩ := (hf (t (Encodable.encode q)) _).2.2.2.2 q rfl
    exact (hz _ (hsub hi (hp i))).trans (hz _ (hsub hj (hp j))).symm
  let c : L.StructureSpace := fun q => (p (Encodable.encode q + 1)).1 q
  let d : L.StructureSpace := fun q => (p (Encodable.encode q + 1)).2 q
  have hc {q i} (hi : Encodable.encode q < i) : (p i).1 q = c q :=
    congrArg Prod.fst (hbit hi (Nat.lt_succ_self _))
  have hd {q i} (hi : Encodable.encode q < i) : (p i).2 q = d q :=
    congrArg Prod.snd (hbit hi (Nat.lt_succ_self _))
  have h0 (i) := hsub i.zero_le (hp i)
  -- Finitely many matched pairs are matched at a late stage.
  let E (x y : ℕ) : Prop := ∃ i k, (t i).1.2.2.1 k = x ∧ (t i).1.2.2.2 k = y
  have late {l : ℕ} {xs ys : Fin l → ℕ} (hE : ∀ k, E (xs k) (ys k)) (I : ℕ) : ∃ i, I ≤ i ∧
      ∃ f : Fin l → Fin (t i).1.2.1, (t i).1.2.2.1 ∘ f = xs ∧ (t i).1.2.2.2 ∘ f = ys := by
    choose i k h₁ h₂ using hE
    choose k' h₃ h₄ using fun j => hext ((Finset.le_sup (f := i) (Finset.mem_univ j)).trans
      (le_max_right I _)) (k j)
    exact ⟨_, le_max_left _ _, k', funext fun j => (h₃ j).trans (h₁ j),
      funext fun j => (h₄ j).trans (h₂ j)⟩
  have hinj {x x' y y'} (h : E x y) (h' : E x' y') : x = x' ↔ y = y' := by
    obtain ⟨i, -, f, h₁, h₂⟩ := late (xs := ![x, x']) (ys := ![y, y']) (by
      simp [Fin.forall_fin_two, h, h']) 0
    have := (@BFEquiv.zero L ℕ (p i).1.toStructure ℕ (p i).2.toStructure _ _ _).mp (hbf i) (.eq (f 0) (f 1))
    have e₁ := congrFun h₁ 0; have e₂ := congrFun h₁ 1
    have e₃ := congrFun h₂ 0; have e₄ := congrFun h₂ 1
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e₁ e₂ e₃ e₄
    simpa only [AtomicIdx.holds, e₁, e₂, e₃, e₄] using this
  choose g hg using fun x => (hf (t x) x).2.2.1.imp fun k (h : _ = x) => h
  let e (x : ℕ) : ℕ := (t (x + 1)).1.2.2.2 (g x)
  have he (x) : E x (e x) := ⟨x + 1, g x, hg x, rfl⟩
  refine ⟨c, hP.mem_of_tendsto (b := atTop) (tendsto_pi_nhds.mpr fun q => tendsto_const_nhds.congr'
      ((eventually_gt_atTop (Encodable.encode q)).mono fun i hi => (hc hi).symm))
      (Eventually.of_forall fun i => (h0 i).1),
    d, hP.mem_of_tendsto (b := atTop) (tendsto_pi_nhds.mpr fun q => tendsto_const_nhds.congr'
      ((eventually_gt_atTop (Encodable.encode q)).mono fun i hi => (hd hi).symm))
      (Eventually.of_forall fun i => (h0 i).2.1),
    fun h => (h0 _).2.2 (congrFun h q₀), ⟨?_⟩⟩
  refine @Language.Equiv.mk L ℕ ℕ c.toStructure d.toStructure (Equiv.ofBijective e
    ⟨fun x x' h => (hinj (he x) (he x')).mpr h, fun y => ?_⟩) (fun f => isEmptyElim f)
      fun {l} r xs => ?_
  · obtain ⟨k, hk⟩ := (hf (t y) y).2.2.2.1
    exact ⟨_, (hinj (he _) ⟨y + 1, k, rfl, hk⟩).mp rfl⟩
  · obtain ⟨i, hi, f, h₁, h₂⟩ := late (xs := xs) (ys := e ∘ xs) (fun k => he _)
      (max (Encodable.encode (α := L.RelQueryOn ℕ) ⟨⟨l, r⟩, xs⟩)
        (Encodable.encode (α := L.RelQueryOn ℕ) ⟨⟨l, r⟩, e ∘ xs⟩) + 1)
    have := (@BFEquiv.zero L ℕ (p i).1.toStructure ℕ (p i).2.toStructure _ _ _).mp (hbf i) (.rel r f)
    simp only [AtomicIdx.holds, h₁, h₂] at this
    exact (Bool.eq_iff_iff.mp (hd ((Nat.lt_succ_of_le (le_max_right _ _)).trans_le hi)).symm).trans
      (this.symm.trans (Bool.eq_iff_iff.mp (hc ((Nat.lt_succ_of_le (le_max_left _ _)).trans_le hi))))
end FirstOrder.Language
