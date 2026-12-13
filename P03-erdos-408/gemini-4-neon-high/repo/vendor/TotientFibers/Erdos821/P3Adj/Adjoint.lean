module

public import Erdos821.P3Adj.Weight
public import Erdos821.S2.MemoryGhost
public import Erdos821.S2.GhostTasks
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public section

noncomputable section
open scoped BigOperators
open Erdos821.Blueprint.Graph Erdos821.S2Core
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Adj

private def singleWeight {P : PrimeGroups} (F : FixedData) (n : ℕ) (rho : ℝ) (i : Fin (n + 1))
    (g : P.BigGroup) (s0 t0 : P.Memory g.val) (A : Finset (Fin s0.card)) (b : Fin (t0.card + 1))
    (p : Fin b.val → P.Prime g.val) : ℝ :=
  (-eta F n i / rho) ^ A.card * (visitQ F.q n i / rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices s0).card - A.card) *
    ((b.val.factorial : ℝ)⁻¹) * (-eta F n i * P.V g.val / rho) ^ b.val * ∏ h : Fin b.val, tiltedMu F P n g.val (p h)

private def singleValid {P : PrimeGroups} (g : P.BigGroup) (s0 t0 : P.Memory g.val)
    (A : Finset (Fin s0.card)) (b : Fin (t0.card + 1)) (p : Fin b.val → P.Prime g.val) : Prop :=
  A ⊆ zeroMemoryIndices s0 ∧ deleteMemoryIndices s0 A + zeroBirthBatch p = t0

private def singleKernel {P : PrimeGroups} (F : FixedData) (n : ℕ) (rho d : ℝ) (i : Fin (n + 1))
    (g : P.BigGroup) (s0 t0 : P.Memory g.val) : ℝ :=
  ∑ A : Finset (Fin s0.card), ∑ b : Fin (t0.card + 1), ∑ p : Fin b.val → P.Prime g.val,
    if singleValid g s0 t0 A b p then |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val else 0

private def singleReversal (P : PrimeGroups) (d : ℝ) (g : P.BigGroup) (s0 t0 : P.Memory g.val) : ℝ :=
  (d * P.V g.val) ^ ((t0.card : ℤ) - (s0.card : ℤ))

private def Sv {P : PrimeGroups} {g : P.BigGroup} (s : P.Memory g.val) (v : P.Particle g.val) : Finset (Fin s.card) :=
  Finset.univ.filter fun i => memoryEntry s i = v

private def fiberA {P : PrimeGroups} {g : P.BigGroup} (s u : P.Memory g.val) : Finset (Finset (Fin s.card)) :=
  Finset.univ.filter fun A => A ⊆ zeroMemoryIndices s ∧ deleteMemoryIndices s A = u

private def fiberP {P : PrimeGroups} {g : P.BigGroup} (m : P.Memory g.val) (b : ℕ) : Finset (Fin b → P.Prime g.val) :=
  Finset.univ.filter fun p => zeroBirthBatch (P := P) (g := g.val) p = m

private def birthValid {P : PrimeGroups} {g : P.BigGroup} (m : P.Memory g.val) (b : ℕ) : Prop :=
  m.card = b ∧ ∀ v : P.Particle g.val, v.2 ≠ 0 → m.count v = 0

private lemma globalKernel_eq_prod {P : PrimeGroups} (F : FixedData) (J n : ℕ) (rho d : ℝ) (i : Fin (n + 1))
    (s t : P.MemoryState (J + F.ell)) (hcoord : s.1 = t.1 ∧ s.2.1 = t.2.1) :
    absoluteScaledMemoryGhostKernel F J n rho d i s t =
      ∏ g : P.BigGroup, singleKernel F n rho d i g (s.2.2 g) (t.2.2 g) := by
  have hterm (c : GhostChoice s t) :
      (if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| * d ^ ghostBirthCount c else 0) =
        ∏ g : P.BigGroup, if singleValid g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) (c.2.2 g) then
          |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) (c.2.2 g)| * d ^ (c.2.1 g).val else 0 := by
    by_cases hv : ghostChoiceValid c
    · have hsg : ∀ g, singleValid g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) (c.2.2 g) := hv
      rw [ite_eq_left hv, Finset.prod_congr rfl fun g _ => ite_eq_left (hsg g)]
      change |∏ g, singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (c.1 g) (c.2.1 g) (c.2.2 g)| *
        d ^ (∑ g, (c.2.1 g).val) = _
      rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib]
    · rw [ite_eq_right hv]
      have ⟨g0, hg0⟩ : ∃ g0, ¬ singleValid g0 (s.2.2 g0) (t.2.2 g0) (c.1 g0) (c.2.1 g0) (c.2.2 g0) := by
        by_contra h; push Not at h; exact hv h
      exact (Finset.prod_eq_zero (Finset.mem_univ g0) (ite_eq_right hg0)).symm
  unfold absoluteScaledMemoryGhostKernel singleKernel
  rw [ite_eq_left hcoord]
  have hsplit : (∑ c : GhostChoice s t, if ghostChoiceValid c then |ghostChoiceWeight F n rho i c| * d ^ ghostBirthCount c else 0) =
      ∑ A : ((g : P.BigGroup) → Finset (Fin (s.2.2 g).card)),
      ∑ b : ((g : P.BigGroup) → Fin ((t.2.2 g).card + 1)),
      ∑ p : ((g : P.BigGroup) → Fin (b g).val → P.Prime g.val),
        ∏ g : P.BigGroup, if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) (p g) then
          |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) (p g)| * d ^ (b g).val else 0 := by
    change (∑ c : _ × (Σ _, _), _) = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p _ => hterm (A, ⟨b, p⟩)
  rw [hsplit]
  have hp (A : (g : P.BigGroup) → Finset (Fin (s.2.2 g).card)) (b : (g : P.BigGroup) → Fin ((t.2.2 g).card + 1)) :
      (∑ p : ((g : P.BigGroup) → Fin (b g).val → P.Prime g.val), ∏ g : P.BigGroup,
        if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) (p g) then
          |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) (p g)| * d ^ (b g).val else 0) =
      ∏ g : P.BigGroup, ∑ p_g : Fin (b g).val → P.Prime g.val,
        if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g then
          |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g| * d ^ (b g).val else 0 := by
    simpa [Fintype.piFinset_univ] using (Finset.prod_univ_sum
      (t := fun g : P.BigGroup => (Finset.univ : Finset (Fin (b g).val → P.Prime g.val)))
      (fun g p_g => if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g then
        |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g| * d ^ (b g).val else 0)).symm
  simp_rw [hp]
  have hb (A : (g : P.BigGroup) → Finset (Fin (s.2.2 g).card)) :
      (∑ b : ((g : P.BigGroup) → Fin ((t.2.2 g).card + 1)), ∏ g : P.BigGroup,
        ∑ p_g : Fin (b g).val → P.Prime g.val, if singleValid g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g then
          |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) (b g) p_g| * d ^ (b g).val else 0) =
      ∏ g : P.BigGroup, ∑ b_g : Fin ((t.2.2 g).card + 1), ∑ p_g : Fin b_g.val → P.Prime g.val,
        if singleValid g (s.2.2 g) (t.2.2 g) (A g) b_g p_g then
          |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) b_g p_g| * d ^ b_g.val else 0 := by
    simpa [Fintype.piFinset_univ] using (Finset.prod_univ_sum
      (t := fun g : P.BigGroup => (Finset.univ : Finset (Fin ((t.2.2 g).card + 1))))
      (fun g b_g => ∑ p_g : Fin b_g.val → P.Prime g.val, if singleValid g (s.2.2 g) (t.2.2 g) (A g) b_g p_g then
        |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) (A g) b_g p_g| * d ^ b_g.val else 0)).symm
  simp_rw [hb]
  simpa [Fintype.piFinset_univ] using (Finset.prod_univ_sum
    (t := fun g : P.BigGroup => (Finset.univ : Finset (Finset (Fin (s.2.2 g).card))))
    (fun g A_g => ∑ b_g : Fin ((t.2.2 g).card + 1), ∑ p_g : Fin b_g.val → P.Prime g.val,
      if singleValid g (s.2.2 g) (t.2.2 g) A_g b_g p_g then
        |singleWeight F n rho i g (s.2.2 g) (t.2.2 g) A_g b_g p_g| * d ^ b_g.val else 0)).symm

private lemma Sv_card {P : PrimeGroups} {g : P.BigGroup} (s : P.Memory g.val) (v : P.Particle g.val) :
    (Sv (P := P) (g := g) s v).card = s.count v := by
  have hc : s.count v = s.toList.count v := by conv_lhs => rw [← Multiset.coe_toList s]; rw [Multiset.coe_count]
  let vec : List.Vector (P.Particle g.val) s.card := ⟨s.toList, Multiset.length_toList s⟩
  have hvec : s.toList = vec.toList := rfl
  rw [hc, hvec, ← Fin.card_filter_univ_eq_vector_get_eq_count v vec]; rfl

private lemma delete_count_Sv {P : PrimeGroups} {g : P.BigGroup} (s : P.Memory g.val)
    (A : Finset (Fin s.card)) (v : P.Particle g.val) :
    (deleteMemoryIndices s A).count v = ((Sv (P := P) (g := g) s v) \ A).card := by
  unfold deleteMemoryIndices
  rw [show ((((Finset.univ \ A).toList.map (memoryEntry s) : List (P.Particle g.val)) : P.Memory g.val)) =
      ((Finset.univ \ A).val).map (memoryEntry s) by rw [← Finset.coe_toList, Multiset.map_coe],
    Multiset.count_map, Multiset.filter_congr fun _ _ => eq_comm]
  change ((Finset.univ \ A).filter fun i => memoryEntry s i = v).card = _
  congr 1; ext i; simp [Sv]; tauto

private lemma fiberA_card {P : PrimeGroups} {g : P.BigGroup} (s u : P.Memory g.val) :
    (fiberA (P := P) (g := g) s u).card =
      if (∀ v : P.Particle g.val, v.2 ≠ 0 → u.count v = s.count v) ∧ u ≤ s then
        ∏ v : P.Particle g.val, Nat.choose (s.count v) (u.count v)
      else 0 := by
  have hdisj (v w : P.Particle g.val) (hvw : v ≠ w) : Disjoint (Sv (P := P) (g := g) s v) (Sv (P := P) (g := g) s w) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => hvw (h1.symm.trans h2)
  have hinter_card (A : Finset (Fin s.card)) (hA : A ∈ fiberA (P := P) (g := g) s u) (v : P.Particle g.val) :
      ((Sv (P := P) (g := g) s v) ∩ A).card = s.count v - u.count v := by
    have h1 := (Finset.mem_filter.mp hA).2.2
    have h2 : ((Sv (P := P) (g := g) s v) \ A).card = u.count v := h1 ▸ (delete_count_Sv s A v).symm
    have h3 := Finset.card_sdiff (s := A) (t := Sv (P := P) (g := g) s v)
    rw [Finset.inter_comm, Sv_card] at h3
    have h4 : ((Sv (P := P) (g := g) s v) ∩ A).card ≤ s.count v := (Finset.card_le_card Finset.inter_subset_left).trans_eq (Sv_card s v)
    omega
  by_cases hvalid : (∀ v : P.Particle g.val, v.2 ≠ 0 → u.count v = s.count v) ∧ u ≤ s
  · rw [ite_eq_left hvalid]
    obtain ⟨hpres, hle⟩ := hvalid
    have hcle (v : P.Particle g.val) : u.count v ≤ s.count v := Multiset.le_iff_count.mp hle v
    let k (v : P.Particle g.val) := s.count v - u.count v
    let Pf := Fintype.piFinset fun v : P.Particle g.val => (Sv (P := P) (g := g) s v).powersetCard (k v)
    have hbij : (fiberA (P := P) (g := g) s u).card = Pf.card :=
      Finset.card_bij (fun A _ => fun v => (Sv (P := P) (g := g) s v) ∩ A)
        (fun A hA => Fintype.mem_piFinset.mpr fun v => Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hinter_card A hA v⟩)
        (fun A1 _ A2 _ heq => Finset.ext fun i => by
          have := congrFun heq (memoryEntry s i)
          simpa [Sv] using congrArg (i ∈ ·) this)
        (fun D hD => by
          have hDm (v : P.Particle g.val) := Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hD v)
          let A0 : Finset (Fin s.card) := Finset.univ.biUnion D
          have hinter (v : P.Particle g.val) : (Sv (P := P) (g := g) s v) ∩ A0 = D v := Finset.ext fun x => by
            simp only [A0, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
            refine ⟨fun ⟨hxS, w, hxw⟩ => ?_, fun hx => ⟨(hDm v).1 hx, v, hx⟩⟩
            by_cases hvw : v = w
            · exact hvw ▸ hxw
            · exact (Finset.disjoint_left.mp (hdisj v w hvw) hxS ((hDm w).1 hxw)).elim
          refine ⟨A0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.biUnion_subset.mpr fun v _ => ?_, Multiset.ext.mpr fun v => ?_⟩,
            funext hinter⟩
          · by_cases hv : v.2 = 0
            · exact (hDm v).1.trans fun i hi => by simp [Sv, zeroMemoryIndices] at hi ⊢; rw [hi, hv]
            · have : D v = ∅ := Finset.card_eq_zero.mp (by rw [(hDm v).2]; dsimp [k]; have := hpres v hv; omega)
              rw [this]; exact Finset.empty_subset _
          · rw [delete_count_Sv, Finset.card_sdiff, Finset.inter_comm, hinter, (hDm v).2, Sv_card]
            dsimp [k]; have := hcle v; omega)
    rw [hbij, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun v _ => by rw [Finset.card_powersetCard, Sv_card, Nat.choose_symm (hcle v)]
  · rw [ite_eq_right hvalid, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro A hA
    obtain ⟨hsub, hdel⟩ := (Finset.mem_filter.mp hA).2
    refine hvalid ⟨fun v hv => ?_, hdel ▸ Multiset.le_iff_count.mpr fun v => by
      rw [delete_count_Sv]; exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (Sv_card s v)⟩
    have h0 : ((Sv (P := P) (g := g) s v) ∩ A).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
      have ⟨h1, h2⟩ := Finset.mem_inter.mp hi
      have h1' : memoryEntry s i = v := (Finset.mem_filter.mp h1).2
      have h2' : (memoryEntry s i).2 = 0 := (Finset.mem_filter.mp (hsub h2)).2
      exact hv (h1' ▸ h2'))
    have hle : u.count v ≤ s.count v := by
      rw [← hdel, delete_count_Sv]; exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (Sv_card s v)
    have := hinter_card A hA v; omega

private lemma fiberP_card {P : PrimeGroups} {g : P.BigGroup} (b : ℕ) (m : P.Memory g.val) :
    (fiberP (P := P) (g := g) m b).card =
      if birthValid (P := P) (g := g) m b then b.factorial / ∏ v : P.Particle g.val, (m.count v).factorial else 0 := by
  have hbc {k : ℕ} (p : Fin k → P.Prime g.val) : (zeroBirthBatch (P := P) (g := g.val) p).card = k := by
    simp [zeroBirthBatch]
  have hbz {k : ℕ} (p : Fin k → P.Prime g.val) (v : P.Particle g.val) (hv : v.2 ≠ 0) :
      (zeroBirthBatch (P := P) (g := g.val) p).count v = 0 := Multiset.count_eq_zero_of_notMem fun hm => by
    unfold zeroBirthBatch at hm; rw [Multiset.mem_coe, List.mem_ofFn'] at hm
    obtain ⟨i, hi⟩ := hm
    cases v with | mk q r =>
      have h1 : p i = q := congrArg Sigma.fst hi; subst h1
      exact hv (eq_of_heq (Sigma.mk.inj_iff.mp hi).2).symm
  induction b generalizing m with
  | zero =>
    by_cases h : birthValid (P := P) (g := g) m 0
    · rw [ite_eq_left h]; obtain rfl : m = 0 := Multiset.card_eq_zero.mp h.1
      have : fiberP (P := P) (g := g) 0 0 = Finset.univ := Finset.eq_univ_of_forall fun p =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [zeroBirthBatch]⟩
      simp [this]
    · rw [ite_eq_right h, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp; exact h ⟨(Finset.mem_filter.mp hp).2 ▸ hbc p, fun v hv => (Finset.mem_filter.mp hp).2 ▸ hbz p v hv⟩
  | succ b ih =>
    by_cases h : birthValid (P := P) (g := g) m (b + 1)
    · rw [ite_eq_left h]; obtain ⟨hcard, hzero⟩ := h
      have hcons (p : Fin (b + 1) → P.Prime g.val) :
          zeroBirthBatch (P := P) (g := g.val) p = (⟨p 0, 0⟩ : P.Particle g.val) ::ₘ zeroBirthBatch (fun i : Fin b => p i.succ) := by
        unfold zeroBirthBatch; rw [List.ofFn_succ, Multiset.cons_coe]
      have hsplit : fiberP (P := P) (g := g) m (b + 1) = m.toFinset.biUnion fun v =>
          Finset.univ.filter fun p : Fin (b + 1) → P.Prime g.val =>
            (⟨p 0, 0⟩ : P.Particle g.val) = v ∧ zeroBirthBatch (fun i : Fin b => p i.succ) = m.erase v := by
        ext p; simp only [fiberP, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Multiset.mem_toFinset]
        refine ⟨fun hp => ?_, fun ⟨v, hv, h0, ht⟩ => by rw [hcons, h0, ht, Multiset.cons_erase hv]⟩
        have hm0 : (⟨p 0, 0⟩ : P.Particle g.val) ∈ m := hp ▸ hcons p ▸ Multiset.mem_cons_self _ _
        refine ⟨⟨p 0, 0⟩, hm0, rfl, (Multiset.cons_inj_right _).mp ((hcons p ▸ hp).trans (Multiset.cons_erase hm0).symm)⟩
      rw [hsplit, Finset.card_biUnion fun v _ w _ hvw => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hvw (h1.1.symm.trans h2.1)]
      have hbij (v : P.Particle g.val) (hv : v ∈ m.toFinset) :
          (Finset.univ.filter fun p : Fin (b + 1) → P.Prime g.val =>
            (⟨p 0, 0⟩ : P.Particle g.val) = v ∧ zeroBirthBatch (fun i : Fin b => p i.succ) = m.erase v).card =
          (fiberP (P := P) (g := g) (m.erase v) b).card :=
        Finset.card_bij (fun p _ => fun i : Fin b => p i.succ)
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩)
          (fun p1 h1 p2 h2 ht => by
            have h0 : p1 0 = p2 0 := congrArg Sigma.fst ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm)
            have ht' : Fin.tail p1 = Fin.tail p2 := ht
            rw [← Fin.cons_self_tail p1, ← Fin.cons_self_tail p2, h0, ht'])
          (fun p' hp' => by
            have hv0 : v.2 = 0 := by by_contra hne; have := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hv); have := hzero v hne; omega
            have hmk : (⟨v.1, 0⟩ : P.Particle g.val) = v := Sigma.ext rfl (heq_of_eq hv0.symm)
            have hfun : (fun i : Fin b => (Fin.cons (α := fun _ => P.Prime g.val) v.1 p') i.succ) = p' :=
              funext fun i => Fin.cons_succ (α := fun _ => P.Prime g.val) v.1 p' i
            refine ⟨Fin.cons (α := fun _ => P.Prime g.val) v.1 p', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [Fin.cons_zero (α := fun _ => P.Prime g.val) v.1 p']; exact hmk,
              by rw [hfun]; exact (Finset.mem_filter.mp hp').2⟩, hfun⟩)
      have hvalid_e (v : P.Particle g.val) (hv : v ∈ m.toFinset) : birthValid (P := P) (g := g) (m.erase v) b :=
        ⟨by have := Multiset.card_erase_add_one (Multiset.mem_toFinset.mp hv); omega,
         fun w hw => by have := Multiset.count_le_of_le w (Multiset.erase_le v m); have := hzero w hw; omega⟩
      rw [Finset.sum_congr rfl fun v hv => (hbij v hv).trans (by rw [ih, ite_eq_left (hvalid_e v hv)])]
      have hDpos : 0 < ∏ w : P.Particle g.val, (m.count w).factorial := Finset.prod_pos fun _ _ => Nat.factorial_pos _
      have hDvd : (∏ w : P.Particle g.val, (m.count w).factorial) ∣ (b + 1).factorial := by
        simpa [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a), hcard] using
          Nat.prod_factorial_dvd_factorial_sum (Finset.univ : Finset (P.Particle g.val)) (fun w => m.count w)
      refine mul_left_cancel₀ hDpos.ne' ?_
      rw [Finset.mul_sum, Nat.mul_div_cancel' hDvd]
      have hterm (v : P.Particle g.val) (hv : v ∈ m.toFinset) :
          (∏ w : P.Particle g.val, (m.count w).factorial) * (b.factorial / ∏ w : P.Particle g.val, ((m.erase v).count w).factorial) =
          m.count v * b.factorial := by
        have hvm := Multiset.mem_toFinset.mp hv
        have hDvd_v : (∏ w : P.Particle g.val, ((m.erase v).count w).factorial) ∣ b.factorial := by
          simpa [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a), (hvalid_e v hv).1] using
            Nat.prod_factorial_dvd_factorial_sum (Finset.univ : Finset (P.Particle g.val)) (fun w => (m.erase v).count w)
        have hDeq : (∏ w : P.Particle g.val, (m.count w).factorial) =
            m.count v * ∏ w : P.Particle g.val, ((m.erase v).count w).factorial := by
          have hprod : (∏ w ∈ Finset.univ.erase v, (m.count w).factorial) =
              ∏ w ∈ Finset.univ.erase v, ((m.erase v).count w).factorial :=
            Finset.prod_congr rfl fun w hw => by rw [Multiset.count_erase_of_ne (Finset.ne_of_mem_erase hw)]
          rw [← Finset.mul_prod_erase Finset.univ (fun w => (m.count w).factorial) (Finset.mem_univ v),
            ← Finset.mul_prod_erase Finset.univ (fun w => ((m.erase v).count w).factorial) (Finset.mem_univ v),
            hprod, show (m.count v).factorial = m.count v * ((m.erase v).count v).factorial by
              have h1 := Multiset.count_pos.mpr hvm; have h2 := Multiset.count_erase_self v m
              have h3 : (m.erase v).count v + 1 = m.count v := by omega
              rw [← h3, Nat.factorial_succ]]
          ring
        rw [hDeq, mul_assoc, Nat.mul_div_cancel' hDvd_v]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Multiset.toFinset_sum_count_eq, hcard, Nat.factorial_succ]
    · rw [ite_eq_right h, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp; exact h ⟨(Finset.mem_filter.mp hp).2 ▸ hbc p, fun v hv => (Finset.mem_filter.mp hp).2 ▸ hbz p v hv⟩

private lemma single_mass_kernel_eq {P : PrimeGroups} (F : FixedData) (n : ℕ) (rho d : ℝ) (i : Fin (n + 1))
    (g : P.BigGroup) (s0 t0 : P.Memory g.val) (hrho : 0 < rho) (hV : 0 < P.V g.val)
    (hbase : ∀ q : P.Prime g.val, 0 < baselinePrime F n q.val) (hd : 0 < d) :
    P.groupMemoryMass F n g.val s0 * singleKernel F n rho d i g s0 t0 =
      singleReversal P d g s0 t0 * (P.groupMemoryMass F n g.val t0 * singleKernel F n rho d i g t0 s0) := by
  -- Express singleKernel as a sum over surviving submultisets u
  let perU (s t u : P.Memory g.val) : ℝ :=
    if u ≤ t ∧ birthValid (P := P) (g := g) (t - u) (t - u).card then
      (eta F n i / rho) ^ (s.card - u.card) *
      (visitQ F.q n i / rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices s).card - (s.card - u.card)) *
      ((eta F n i * P.V g.val / rho) ^ (t - u).card * d ^ (t - u).card) *
      (((t - u).map fun w => tiltedMu F P n g.val w.1).prod * (∏ v : P.Particle g.val, (((t - u).count v).factorial : ℝ))⁻¹)
    else 0
  have hker_sum (s t : P.Memory g.val) :
      singleKernel F n rho d i g s t =
        ∑ u ∈ (Finset.univ.filter fun A : Finset (Fin s.card) => A ⊆ zeroMemoryIndices s).image (deleteMemoryIndices s),
          ((fiberA (P := P) (g := g) s u).card : ℝ) * perU s t u := by
    have habs (A : Finset (Fin s.card)) (b : Fin (t.card + 1)) (p : Fin b.val → P.Prime g.val) :
        |singleWeight F n rho i g s t A b p| =
          (eta F n i / rho) ^ A.card * (visitQ F.q n i / rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices s).card - A.card) *
          ((b.val.factorial : ℝ)⁻¹) * (eta F n i * P.V g.val / rho) ^ b.val * ∏ h : Fin b.val, tiltedMu F P n g.val (p h) := by
      have heta : 0 < eta F n i := eta_pos F n i
      have hQ : 0 < visitQ F.q n i := by unfold visitQ; split_ifs; exact Real.sqrt_pos.mpr F.q_pos; exact F.q_pos
      have hmu : 0 < ∏ h : Fin b.val, tiltedMu F P n g.val (p h) := Finset.prod_pos fun h _ =>
        inv_pos.mpr (mul_pos (mul_pos hV (Nat.cast_pos.mpr (P.prime g.val (p h).val (p h).property).pos)) (hbase _))
      unfold singleWeight
      rw [show -eta F n i / rho = -(eta F n i / rho) by ring, show -eta F n i * P.V g.val / rho = -(eta F n i * P.V g.val / rho) by ring]
      simp only [abs_mul, abs_pow, abs_neg, abs_of_pos (div_pos heta hrho), abs_of_pos (div_pos (mul_pos heta hV) hrho),
        abs_of_pos (div_pos hQ (pow_pos hrho 2)),
        abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos b.val) : (0 : ℝ) < (b.val.factorial : ℝ))), abs_of_pos hmu]
    have hinner (A : Finset (Fin s.card)) (hA : A ⊆ zeroMemoryIndices s) :
        (∑ b : Fin (t.card + 1), ∑ p : Fin b.val → P.Prime g.val,
          if singleValid g s t A b p then |singleWeight F n rho i g s t A b p| * d ^ b.val else 0) =
        perU s t (deleteMemoryIndices s A) := by
      let u := deleteMemoryIndices s A
      have hcardA : A.card = s.card - u.card := by
        have hdel : u.card = s.card - A.card := by
          dsimp [u, deleteMemoryIndices]; rw [List.length_map, Finset.length_toList, Finset.card_sdiff]
          simp [Finset.card_univ]
        have hle : A.card ≤ s.card := (Finset.card_le_card (Finset.subset_univ A)).trans_eq (by simp)
        omega
      by_cases hle : u ≤ t
      · have hv_iff (b : Fin (t.card + 1)) (p : Fin b.val → P.Prime g.val) :
            singleValid g s t A b p ↔ zeroBirthBatch p = t - u := by
          refine ⟨fun h => ?_, fun h => ⟨hA, by rw [h, add_comm, Multiset.add_sub_cancel hle]⟩⟩
          have h1 : u + zeroBirthBatch p = u + (t - u) := h.2.trans (by rw [add_comm, Multiset.add_sub_cancel hle])
          exact Multiset.ext.mpr fun v => by have := congrArg (Multiset.count v) h1; simp only [Multiset.count_add] at this; omega
        have hp_sum (b : Fin (t.card + 1)) :
            (∑ p : Fin b.val → P.Prime g.val, if singleValid g s t A b p then |singleWeight F n rho i g s t A b p| * d ^ b.val else 0) =
            (eta F n i / rho) ^ A.card * (visitQ F.q n i / rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices s).card - A.card) *
            (((t - u).map fun w => tiltedMu F P n g.val w.1).prod) *
            (((b.val.factorial : ℝ)⁻¹ * ((fiberP (P := P) (g := g) (t - u) b.val).card : ℝ)) *
              ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val)) := by
          have hprod (p : Fin b.val → P.Prime g.val) (hp : zeroBirthBatch p = t - u) :
              (∏ h : Fin b.val, tiltedMu F P n g.val (p h)) = ((t - u).map fun w => tiltedMu F P n g.val w.1).prod := by
            rw [← hp]; unfold zeroBirthBatch; rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn]; exact (Fin.prod_ofFn _).symm
          have hcongr : (∑ p : Fin b.val → P.Prime g.val, if singleValid g s t A b p then |singleWeight F n rho i g s t A b p| * d ^ b.val else 0) =
              ∑ p ∈ fiberP (P := P) (g := g) (t - u) b.val,
                (eta F n i / rho) ^ A.card * (visitQ F.q n i / rho ^ (2 : ℕ)) ^ ((zeroMemoryIndices s).card - A.card) *
                ((b.val.factorial : ℝ)⁻¹) * (eta F n i * P.V g.val / rho) ^ b.val *
                (((t - u).map fun w => tiltedMu F P n g.val w.1).prod) * d ^ b.val := by
            rw [fiberP, Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : zeroBirthBatch p = t - u
            · rw [ite_eq_left ((hv_iff b p).mpr hp), ite_eq_left hp, habs, hprod p hp]
            · rw [ite_eq_right fun hv => hp ((hv_iff b p).mp hv), ite_eq_right hp]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]; ring
        have hfib_real (b : Fin (t.card + 1)) (hbv : birthValid (P := P) (g := g) (t - u) b.val) :
            (b.val.factorial : ℝ)⁻¹ * ((fiberP (P := P) (g := g) (t - u) b.val).card : ℝ) =
            (∏ v : P.Particle g.val, (((t - u).count v).factorial : ℝ))⁻¹ := by
          rw [fiberP_card, ite_eq_left hbv]
          have hdvd : (∏ v : P.Particle g.val, ((t - u).count v).factorial) ∣ b.val.factorial := by
            have h1 := Nat.prod_factorial_dvd_factorial_sum (Finset.univ : Finset (P.Particle g.val)) (fun v => (t - u).count v)
            rwa [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a), hbv.1] at h1
          have hDpos : 0 < ∏ v : P.Particle g.val, ((t - u).count v).factorial := Finset.prod_pos fun _ _ => Nat.factorial_pos _
          rw [Nat.cast_div hdvd (by exact_mod_cast hDpos.ne')]; push_cast
          have hbn : (b.val.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hDn : (∏ v : P.Particle g.val, (((t - u).count v).factorial : ℝ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hbn, hDn]
        by_cases hbv : birthValid (P := P) (g := g) (t - u) (t - u).card
        · let b0 : Fin (t.card + 1) := ⟨(t - u).card, Nat.lt_succ_of_le (Multiset.card_le_card (Multiset.sub_le_self t u))⟩
          rw [Finset.sum_eq_single b0 (fun b _ hne => by
            rw [hp_sum b, fiberP_card, ite_eq_right (fun hv => hne (Fin.ext hv.1.symm))]; simp) (by simp),
            hp_sum b0, hfib_real b0 hbv]
          dsimp [perU, b0]; rw [ite_eq_left ⟨hle, hbv⟩, hcardA]; ring
        · rw [Finset.sum_eq_zero fun b _ => by
            rw [hp_sum b, fiberP_card, ite_eq_right (fun hv => hbv ⟨rfl, hv.2⟩)]; simp]
          dsimp [perU]; rw [ite_eq_right fun h => hbv h.2]
      · rw [Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun p _ => ite_eq_right fun hv : singleValid g s t A b p =>
          hle (hv.2 ▸ Multiset.le_add_right _ _)]
        dsimp [perU]; rw [ite_eq_right fun h => hle h.1]
    unfold singleKernel
    rw [← Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun A _ hnot => by
      have hns : ¬ A ⊆ zeroMemoryIndices s := by simpa using hnot
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ite_eq_right fun hv => hns hv.1]
    rw [Finset.sum_congr rfl fun A hA => hinner A (Finset.mem_filter.mp hA).2,
      ← Finset.sum_fiberwise_of_maps_to' (fun A hA => Finset.mem_image_of_mem _ hA) (perU s t)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  -- Extend both image sums to their union S and compare term-by-term
  let Ss := (Finset.univ.filter fun A : Finset (Fin s0.card) => A ⊆ zeroMemoryIndices s0).image (deleteMemoryIndices s0)
  let St := (Finset.univ.filter fun A : Finset (Fin t0.card) => A ⊆ zeroMemoryIndices t0).image (deleteMemoryIndices t0)
  have hfib0 (s u : P.Memory g.val) (hnot : u ∉ (Finset.univ.filter fun A : Finset (Fin s.card) => A ⊆ zeroMemoryIndices s).image (deleteMemoryIndices s)) :
      (fiberA (P := P) (g := g) s u).card = 0 := by
    by_contra hne; obtain ⟨A, hA⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hA).2
    exact hnot (h2 ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
  have hSs : (∑ u ∈ Ss, ((fiberA (P := P) (g := g) s0 u).card : ℝ) * perU s0 t0 u) =
      ∑ u ∈ Ss ∪ St, ((fiberA (P := P) (g := g) s0 u).card : ℝ) * perU s0 t0 u :=
    Finset.sum_subset Finset.subset_union_left fun u _ h => by simp [hfib0 s0 u h]
  have hSt : (∑ u ∈ St, ((fiberA (P := P) (g := g) t0 u).card : ℝ) * perU t0 s0 u) =
      ∑ u ∈ Ss ∪ St, ((fiberA (P := P) (g := g) t0 u).card : ℝ) * perU t0 s0 u :=
    Finset.sum_subset Finset.subset_union_right fun u _ h => by simp [hfib0 t0 u h]
  rw [hker_sum s0 t0, hker_sum t0 s0, hSs, hSt, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  -- Per-survivor detailed balance identity
  by_cases hok : (∀ v : P.Particle g.val, v.2 ≠ 0 → u.count v = s0.count v) ∧
      (∀ v : P.Particle g.val, v.2 ≠ 0 → u.count v = t0.count v) ∧ u ≤ s0 ∧ u ≤ t0
  · obtain ⟨hpu_s, hpu_t, hus, hut⟩ := hok
    have hmass (s : P.Memory g.val) : P.groupMemoryMass F n g.val s =
        (s.map fun w => tiltedMu F P n g.val w.1).prod / ∏ v : P.Particle g.val, ((s.count v).factorial : ℝ) := by
      unfold PrimeGroups.groupMemoryMass; congr 1
      exact Finset.prod_subset (Finset.subset_univ _) fun v _ hv => by
        simp [Multiset.count_eq_zero_of_notMem (fun h => hv (Multiset.mem_toFinset.mpr h))]
    have hfibR (s : P.Memory g.val) (hp : ∀ v : P.Particle g.val, v.2 ≠ 0 → u.count v = s.count v) (hle : u ≤ s) :
        ((fiberA (P := P) (g := g) s u).card : ℝ) =
        (∏ v : P.Particle g.val, ((s.count v).factorial : ℝ)) /
          ((∏ v : P.Particle g.val, ((u.count v).factorial : ℝ)) * ∏ v : P.Particle g.val, (((s - u).count v).factorial : ℝ)) := by
      rw [fiberA_card, ite_eq_left ⟨hp, hle⟩]; push_cast
      rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hcv : u.count v ≤ s.count v := Multiset.le_iff_count.mp hle v
      have hch : ((Nat.choose (s.count v) (u.count v) : ℕ) : ℝ) * (((u.count v).factorial : ℝ) * (((s.count v - u.count v).factorial : ℝ))) =
          ((s.count v).factorial : ℝ) := by exact_mod_cast (by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hcv)
      rw [Multiset.count_sub]
      have hne : ((u.count v).factorial : ℝ) * (((s.count v - u.count v).factorial : ℝ)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      exact eq_div_of_mul_eq hne hch
    have hbv (s : P.Memory g.val) (hp : ∀ v : P.Particle g.val, v.2 ≠ 0 → u.count v = s.count v) :
        birthValid (P := P) (g := g) (s - u) (s - u).card :=
      ⟨rfl, fun v hv => by rw [Multiset.count_sub, hp v hv, Nat.sub_self]⟩
    have hZ_eq (s : P.Memory g.val) (hp : ∀ v : P.Particle g.val, v.2 ≠ 0 → u.count v = s.count v) (hle : u ≤ s) :
        (zeroMemoryIndices s).card - (s.card - u.card) = (zeroMemoryIndices u).card := by
      have hZsum (m : P.Memory g.val) : (zeroMemoryIndices m).card = ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0), m.count v := by
        rw [show zeroMemoryIndices m = (Finset.univ.filter fun v : P.Particle g.val => v.2 = 0).biUnion (Sv (P := P) (g := g) m) by
          ext k; simp only [zeroMemoryIndices, Sv, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨memoryEntry m k, h, rfl⟩, fun ⟨_, hv, hk⟩ => hk ▸ hv⟩,
          Finset.card_biUnion fun v _ w _ hvw => Finset.disjoint_left.mpr fun k hk1 hk2 =>
            hvw ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)]
        exact Finset.sum_congr rfl fun v _ => Sv_card m v
      have hsplit (m : P.Memory g.val) : m.card = (zeroMemoryIndices m).card + ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0), m.count v := by
        rw [hZsum, ← Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _), Finset.filter_union_filter_not_eq]
        exact (Multiset.sum_count_eq_card fun a _ => Finset.mem_univ a).symm
      have hnz : (∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0), u.count v) =
          ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0), s.count v :=
        Finset.sum_congr rfl fun v hv => hp v (Finset.mem_filter.mp hv).2
      have h1 := hsplit s; have h2 := hsplit u
      have h3 : (zeroMemoryIndices u).card ≤ (zeroMemoryIndices s).card := by
        rw [hZsum, hZsum]; exact Finset.sum_le_sum fun v _ => Multiset.le_iff_count.mp hle v
      omega
    have hsub_card (s : P.Memory g.val) (hle : u ≤ s) : (s - u).card = s.card - u.card := by
      have := congrArg Multiset.card (show u + (s - u) = s by rw [add_comm]; exact Multiset.add_sub_cancel hle)
      rw [Multiset.card_add] at this; omega
    have hnum : (s0.map fun w => tiltedMu F P n g.val w.1).prod * ((t0 - u).map fun w => tiltedMu F P n g.val w.1).prod =
        (t0.map fun w => tiltedMu F P n g.val w.1).prod * ((s0 - u).map fun w => tiltedMu F P n g.val w.1).prod := by
      have hm : s0 + (t0 - u) = t0 + (s0 - u) := Multiset.ext.mpr fun v => by
        have := Multiset.le_iff_count.mp hus v; have := Multiset.le_iff_count.mp hut v
        simp only [Multiset.count_add, Multiset.count_sub]; omega
      simpa only [Multiset.map_add, Multiset.prod_add] using congrArg (fun m : P.Memory g.val => (m.map fun w => tiltedMu F P n g.val w.1).prod) hm
    have hDV : (d * P.V g.val) ≠ 0 := (mul_pos hd hV).ne'
    have hne_f (m : P.Memory g.val) : (∏ v : P.Particle g.val, ((m.count v).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow_bal : (eta F n i / rho) ^ (s0.card - u.card) *
        ((eta F n i * P.V g.val / rho) ^ (t0.card - u.card) * d ^ (t0.card - u.card)) * (P.V g.val * d) ^ s0.card =
        (P.V g.val * d) ^ t0.card *
        ((eta F n i / rho) ^ (t0.card - u.card) * ((eta F n i * P.V g.val / rho) ^ (s0.card - u.card) * d ^ (s0.card - u.card))) := by
      have hs := Nat.add_sub_cancel' (Multiset.card_le_card hus)
      have ht := Nat.add_sub_cancel' (Multiset.card_le_card hut)
      have hC : (eta F n i * P.V g.val / rho) * d = (eta F n i / rho) * (P.V g.val * d) := by ring
      rw [← mul_pow, ← mul_pow, hC, mul_pow, mul_pow,
        show (P.V g.val * d) ^ t0.card = (P.V g.val * d) ^ u.card * (P.V g.val * d) ^ (t0.card - u.card) by rw [← pow_add, ht],
        show (P.V g.val * d) ^ s0.card = (P.V g.val * d) ^ u.card * (P.V g.val * d) ^ (s0.card - u.card) by rw [← pow_add, hs]]
      ring
    dsimp only [perU]
    rw [ite_eq_left ⟨hut, hbv t0 hpu_t⟩, ite_eq_left ⟨hus, hbv s0 hpu_s⟩,
      hmass s0, hmass t0, hfibR s0 hpu_s hus, hfibR t0 hpu_t hut,
      hZ_eq s0 hpu_s hus, hZ_eq t0 hpu_t hut, hsub_card s0 hus, hsub_card t0 hut,
      singleReversal, zpow_sub₀ hDV, zpow_natCast, zpow_natCast]
    have hfac_ne1 := hne_f s0; have hfac_ne2 := hne_f t0; have hfac_ne3 := hne_f u
    have hfac_ne4 := hne_f (s0 - u); have hfac_ne5 := hne_f (t0 - u)
    have hpow_ne := pow_ne_zero s0.card hDV
    field_simp [hfac_ne1, hfac_ne2, hfac_ne3, hfac_ne4, hfac_ne5, hpow_ne]
    calc _ = ((s0.map fun w => tiltedMu F P n g.val w.1).prod * ((t0 - u).map fun w => tiltedMu F P n g.val w.1).prod) *
          (visitQ F.q n i / rho ^ (2 : ℕ)) ^ (zeroMemoryIndices u).card *
          ((eta F n i / rho) ^ (s0.card - u.card) * ((eta F n i * P.V g.val / rho) ^ (t0.card - u.card) * d ^ (t0.card - u.card)) *
            (P.V g.val * d) ^ s0.card) := by ring
      _ = ((t0.map fun w => tiltedMu F P n g.val w.1).prod * ((s0 - u).map fun w => tiltedMu F P n g.val w.1).prod) *
          (visitQ F.q n i / rho ^ (2 : ℕ)) ^ (zeroMemoryIndices u).card *
          ((P.V g.val * d) ^ t0.card *
            ((eta F n i / rho) ^ (t0.card - u.card) * ((eta F n i * P.V g.val / rho) ^ (s0.card - u.card) * d ^ (s0.card - u.card)))) := by
            rw [hnum, hpow_bal]
      _ = _ := by ring
  · -- At least one of the 4 conditions fails → both sides vanish!
    have hzero_side (s t : P.Memory g.val) (hfail : ¬ ((∀ v : P.Particle g.val, v.2 ≠ 0 → u.count v = s.count v) ∧
        (∀ v : P.Particle g.val, v.2 ≠ 0 → u.count v = t.count v) ∧ u ≤ s ∧ u ≤ t)) :
        ((fiberA (P := P) (g := g) s u).card : ℝ) * perU s t u = 0 := by
      by_cases h1 : (∀ v : P.Particle g.val, v.2 ≠ 0 → u.count v = s.count v) ∧ u ≤ s
      · by_cases h2 : u ≤ t
        · have h3 : ¬ (∀ v : P.Particle g.val, v.2 ≠ 0 → u.count v = t.count v) := fun ht => hfail ⟨h1.1, ht, h1.2, h2⟩
          have hnb : ¬ birthValid (P := P) (g := g) (t - u) (t - u).card := fun hb => h3 fun v hv => by
            have := hb.2 v hv; rw [Multiset.count_sub] at this; have := Multiset.le_iff_count.mp h2 v; omega
          dsimp only [perU]; rw [ite_eq_right fun h => hnb h.2, mul_zero]
        · dsimp only [perU]; rw [ite_eq_right fun h => h2 h.1, mul_zero]
      · rw [fiberA_card, ite_eq_right h1]; simp
    have hok' : ¬ ((∀ v : P.Particle g.val, v.2 ≠ 0 → u.count v = t0.count v) ∧
        (∀ v : P.Particle g.val, v.2 ≠ 0 → u.count v = s0.count v) ∧ u ≤ t0 ∧ u ≤ s0) :=
      fun ⟨a, b, c, d⟩ => hok ⟨b, a, d, c⟩
    rw [hzero_side s0 t0 hok, hzero_side t0 s0 hok']; simp

theorem GhostAdjointTask_proof : Erdos821.S2Core.GhostAdjointTask := by
  intro F P J n r hV hbase d hd i s t
  have hd_pos : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  by_cases hcoord : s.1 = t.1 ∧ s.2.1 = t.2.1
  · have hcs : t.1 = s.1 ∧ t.2.1 = s.2.1 := ⟨hcoord.1.symm, hcoord.2.symm⟩
    rw [globalKernel_eq_prod F J n r.rho d i s t hcoord, globalKernel_eq_prod F J n r.rho d i t s hcs]
    by_cases hsm : P.smallPhysical s.1 s.2.1
    · have hsm' : P.smallPhysical t.1 t.2.1 := hcoord.1 ▸ hcoord.2 ▸ hsm
      have hprod : (∏ g : P.BigGroup, P.groupMemoryMass F n g.val (s.2.2 g)) *
          (∏ g : P.BigGroup, singleKernel F n r.rho d i g (s.2.2 g) (t.2.2 g)) =
          ghostReversalFactor d t s * ((∏ g : P.BigGroup, P.groupMemoryMass F n g.val (t.2.2 g)) *
            (∏ g : P.BigGroup, singleKernel F n r.rho d i g (t.2.2 g) (s.2.2 g))) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        change _ = (∏ g : P.BigGroup, singleReversal P d g (s.2.2 g) (t.2.2 g)) * _
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun g _ => single_mass_kernel_eq F n r.rho d i g (s.2.2 g) (t.2.2 g) r.rho_pos (hV g.val) (hbase g) hd_pos
      unfold PrimeGroups.memoryMass
      rw [ite_eq_left hsm, ite_eq_left hsm', ← hcoord.2]
      linear_combination ((Fintype.card P.SmallResidues : ℝ)⁻¹ *
        (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
        (∏ g : P.BigGroup, ∏ k, tiltedMu F P n g.val (s.2.1 g.val k))) * hprod
    · have hsm' : ¬ P.smallPhysical t.1 t.2.1 := hcoord.1 ▸ hcoord.2 ▸ hsm
      unfold PrimeGroups.memoryMass; rw [ite_eq_right hsm, ite_eq_right hsm']; simp
  · have hcs : ¬ (t.1 = s.1 ∧ t.2.1 = s.2.1) := fun ⟨h1, h2⟩ => hcoord ⟨h1.symm, h2.symm⟩
    unfold absoluteScaledMemoryGhostKernel; rw [ite_eq_right hcoord, ite_eq_right hcs]; simp

end Erdos821.P3Adj

theorem Erdos821.S2Core.GhostAdjointTask_proof : Erdos821.S2Core.GhostAdjointTask :=
  Erdos821.P3Adj.GhostAdjointTask_proof
