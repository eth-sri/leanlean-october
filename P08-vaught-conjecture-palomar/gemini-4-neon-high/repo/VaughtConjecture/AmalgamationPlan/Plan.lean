module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace VaughtConjecture.AmalgamationPlan.Plan

variable {α : Type*} [DecidableEq α]

inductive IsPlan : Finset α → Finset (Finset α) → Prop
  | empty : IsPlan (∅ : Finset α) {∅}
  | singleton (a : α) : IsPlan ({a} : Finset α) {∅, {a}}
  | step {A : Finset α} {a b : α} {Q R P : Finset (Finset α)}
      (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
      (hQ : IsPlan (A.erase a) Q) (hR : IsPlan (A.erase b) R)
      (h_inter_mem : ((A.erase a).erase b) ∈ Q ∧ ((A.erase a).erase b) ∈ R)
      (h_restr_eq : Q ∩ (((A.erase a).erase b).powerset) =
                    R ∩ (((A.erase a).erase b).powerset))
      (hP : P = Q ∪ R ∪ {A}) : IsPlan A P

def restrictPlan (P : Finset (Finset α)) (B : Finset α) : Finset (Finset α) :=
  P ∩ B.powerset

def gradedPlan (P : Finset (Finset α)) : Finset (Finset α × ℕ) :=
  P.biUnion fun B => (Finset.Ioc 0 B.card).image fun j => (B, j)

def MemGraded (P : Finset (Finset α)) (BJ : Finset α × ℕ) : Prop :=
  BJ.1 ∈ P ∧ 0 < BJ.2 ∧ BJ.2 ≤ BJ.1.card

theorem mem_gradedPlan {P : Finset (Finset α)} {BJ : Finset α × ℕ} :
    BJ ∈ gradedPlan P ↔ MemGraded P BJ := by
  rcases BJ with ⟨B, j⟩; simp [gradedPlan, MemGraded]

theorem IsPlan.subset_of_mem {A : Finset α} {P : Finset (Finset α)}
    (hP : IsPlan A P) {S : Finset α} (hS : S ∈ P) : S ⊆ A := by
  induction hP with
  | empty => simp_all
  | singleton a =>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl <;> simp
  | step _ _ _ _ _ _ _ hP ihQ ihR =>
    subst hP; simp only [Finset.mem_union, Finset.mem_singleton] at hS
    rcases hS with (h | h) | rfl
    · exact (ihQ h).trans (Finset.erase_subset _ _)
    · exact (ihR h).trans (Finset.erase_subset _ _)
    · rfl

theorem IsPlan.domain_mem {A : Finset α} {P : Finset (Finset α)} (hP : IsPlan A P) : A ∈ P := by
  cases hP <;> simp_all

theorem IsPlan.empty_mem {A : Finset α} {P : Finset (Finset α)} (hP : IsPlan A P) : ∅ ∈ P := by
  induction hP <;> simp_all

theorem IsPlan.pivot_pair {A : Finset α} {P : Finset (Finset α)}
    (hP : IsPlan A P) (hA : 2 ≤ A.card) :
    ∃ a b, a ∈ A ∧ b ∈ A ∧ a ≠ b ∧
      (∀ z ∈ A, A.erase z ∈ P ↔ (z = a ∨ z = b)) ∧
      (A.erase a).erase b ∈ P ∧
      ∀ M ∈ P, a ∈ M → b ∈ M → M = A := by
  match hP with
  | .empty | .singleton _ => simp at hA
  | .step (a := a) (b := b) ha hb hab hQ hR hmem _ rfl =>
    refine ⟨a, b, ha, hb, hab, fun z hz => ⟨fun hzP => ?_, ?_⟩,
      by simp [hmem.1], fun M hM haM hbM => ?_⟩
    · simp only [Finset.mem_union, Finset.mem_singleton] at hzP
      rcases hzP with (h | h) | h
      · left; by_contra hne
        exact Finset.notMem_erase a A (hQ.subset_of_mem h (Finset.mem_erase.mpr ⟨Ne.symm hne, ha⟩))
      · right; by_contra hne
        exact Finset.notMem_erase b A (hR.subset_of_mem h (Finset.mem_erase.mpr ⟨Ne.symm hne, hb⟩))
      · exact absurd hz (h ▸ Finset.notMem_erase z A)
    · rintro (rfl | rfl) <;> simp [hQ.domain_mem, hR.domain_mem]
    · simp only [Finset.mem_union, Finset.mem_singleton] at hM
      rcases hM with (h | h) | h
      · exact absurd (hQ.subset_of_mem h haM) (Finset.notMem_erase a A)
      · exact absurd (hR.subset_of_mem h hbM) (Finset.notMem_erase b A)
      · exact h

private theorem restrict_self {A : Finset α} {P : Finset (Finset α)} (hP : IsPlan A P) :
    restrictPlan P A = P := by
  ext S; simp only [restrictPlan, Finset.mem_inter, Finset.mem_powerset]
  exact ⟨And.left, fun h => ⟨h, hP.subset_of_mem h⟩⟩

private theorem restrict_restrict {P : Finset (Finset α)} {A B : Finset α} (hBA : B ⊆ A) :
    restrictPlan (restrictPlan P A) B = restrictPlan P B := by
  ext S; simp only [restrictPlan, Finset.mem_inter, Finset.mem_powerset]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hBA⟩, h.2⟩⟩

private theorem mem_of_inter_eq {A B : Finset α} {P Q : Finset (Finset α)}
    (hQ : IsPlan B Q) (heq : restrictPlan P (A ∩ B) = restrictPlan Q (A ∩ B))
    {S : Finset α} (hS : S ∈ Q) (hSA : S ⊆ A) : S ∈ P := by
  have hm : S ∈ restrictPlan Q (A ∩ B) :=
    Finset.mem_inter.mpr ⟨hS, Finset.mem_powerset.mpr (Finset.subset_inter hSA (hQ.subset_of_mem hS))⟩
  rw [← heq] at hm; exact (Finset.mem_inter.mp hm).1

private theorem restrict_glue {A B : Finset α} {P Q : Finset (Finset α)}
    (hQ : IsPlan B Q) (heq : restrictPlan P (A ∩ B) = restrictPlan Q (A ∩ B))
    {C : Finset α} (hCA : C ⊆ A) {x : α} (hxB : x ∈ B) (hxA : x ∉ A) :
    restrictPlan (P ∪ Q ∪ {A ∪ B}) C = restrictPlan P C := by
  ext S; simp only [restrictPlan, Finset.mem_inter, Finset.mem_union, Finset.mem_singleton, Finset.mem_powerset]
  refine ⟨?_, fun ⟨hS, hSC⟩ => ⟨Or.inl (Or.inl hS), hSC⟩⟩
  rintro ⟨(hS | hS) | rfl, hSC⟩
  · exact ⟨hS, hSC⟩
  · exact ⟨mem_of_inter_eq hQ heq hS (hSC.trans hCA), hSC⟩
  · exact (hxA (hCA (hSC (Finset.mem_union_right _ hxB)))).elim

private theorem erase_inter_erase (A : Finset α) (a b : α) :
    A.erase a ∩ A.erase b = (A.erase a).erase b := by
  ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto

private theorem erase_union_erase {A : Finset α} {a b : α} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    A.erase a ∪ A.erase b = A := by
  ext x; simp only [Finset.mem_union, Finset.mem_erase]; grind

theorem restrict_isPlan {A B : Finset α} {P : Finset (Finset α)}
    (hP : IsPlan A P) (hB : B ∈ P) : IsPlan B (restrictPlan P B) := by
  induction hP with
  | empty =>
    rw [Finset.mem_singleton.mp hB, restrict_self IsPlan.empty]; exact IsPlan.empty
  | singleton a =>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · have : restrictPlan ({∅, {a}} : Finset (Finset α)) ∅ = {∅} := by
        ext S; simp only [restrictPlan, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.powerset_empty]
        exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
      rw [this]; exact IsPlan.empty
    · rw [restrict_self (IsPlan.singleton a)]; exact IsPlan.singleton a
  | @step A a b Q R P' ha hb hab hQ hR h_inter_mem h_restr_eq hP' ihQ ihR =>
    subst hP'
    have heq : restrictPlan Q (A.erase a ∩ A.erase b) = restrictPlan R (A.erase a ∩ A.erase b) := by
      rw [erase_inter_erase]; exact h_restr_eq
    have hun := erase_union_erase ha hb hab
    simp only [Finset.mem_union, Finset.mem_singleton] at hB
    rcases hB with (hBQ | hBR) | rfl
    · rw [← hun, restrict_glue hR heq (hQ.subset_of_mem hBQ) (Finset.mem_erase.mpr ⟨hab, ha⟩) (Finset.notMem_erase a A)]
      exact ihQ hBQ
    · rw [Finset.union_comm Q R, ← hun, Finset.union_comm (A.erase a),
        restrict_glue hQ (by rw [Finset.inter_comm]; exact heq.symm)
          (hR.subset_of_mem hBR) (Finset.mem_erase.mpr ⟨hab.symm, hb⟩) (Finset.notMem_erase b A)]
      exact ihR hBR
    · rw [restrict_self (IsPlan.step ha hb hab hQ hR h_inter_mem h_restr_eq rfl)]
      exact IsPlan.step ha hb hab hQ hR h_inter_mem h_restr_eq rfl

private theorem isPlan_comap {β : Type*} [DecidableEq β]
    {B : Finset β} {Q : Finset (Finset β)}
    (hQ : IsPlan B Q) (f : α ↪ β) {A : Finset α} (hAB : A.image f = B) :
    IsPlan A (A.powerset.filter fun C => C.image f ∈ Q) := by
  induction hQ generalizing A with
  | empty =>
    rw [Finset.image_eq_empty] at hAB; subst hAB
    simp only [Finset.powerset_empty, Finset.filter_singleton, Finset.image_empty, Finset.mem_singleton, ite_true]
    exact IsPlan.empty
  | singleton b =>
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by
      rw [← Finset.card_image_of_injective A f.injective, hAB, Finset.card_singleton])
    have hfa : f a = b := Finset.singleton_injective (by simpa using hAB)
    subst hfa
    have : ({a} : Finset α).powerset.filter (fun C => C.image f ∈ ({∅, {f a}} : Finset (Finset β))) = {∅, {a}} := by
      ext C; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hC, _⟩ => Finset.subset_singleton_iff.mp hC, by rintro (rfl | rfl) <;> simp⟩
    rw [this]; exact IsPlan.singleton a
  | @step B' a b Qa Qb _ ha hb hab hQa hQb h_inter_mem h_restr_eq hP ihQa ihQb =>
    subst hP; rw [← hAB] at ha hb
    obtain ⟨a', ha', hfa'⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', hfb'⟩ := Finset.mem_image.mp hb
    have hab' : a' ≠ b' := fun h => hab (by rw [← hfa', h, hfb'])
    have hea : (A.erase a').image f = B'.erase a := by rw [Finset.image_erase f.injective, hAB, hfa']
    have heb : (A.erase b').image f = B'.erase b := by rw [Finset.image_erase f.injective, hAB, hfb']
    have heab : ((A.erase a').erase b').image f = (B'.erase a).erase b := by rw [Finset.image_erase f.injective, hea, hfb']
    have hcomm : (A.erase a').erase b' = (A.erase b').erase a' := Finset.erase_right_comm
    have hrestr : (A.erase a').powerset.filter (fun C => C.image f ∈ Qa) ∩ ((A.erase a').erase b').powerset =
        (A.erase b').powerset.filter (fun C => C.image f ∈ Qb) ∩ ((A.erase a').erase b').powerset := by
      ext C; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_powerset]
      have swap {X Y : Finset (Finset β)} (he : X ∩ ((B'.erase a).erase b).powerset = Y ∩ ((B'.erase a).erase b).powerset)
          (hCX : C.image f ∈ X) (hCab : C ⊆ (A.erase a').erase b') : C.image f ∈ Y :=
        (Finset.mem_inter.mp (he ▸ Finset.mem_inter.mpr
          ⟨hCX, Finset.mem_powerset.mpr (heab ▸ Finset.image_subset_image hCab)⟩)).1
      exact ⟨fun ⟨⟨_, hC⟩, hCab⟩ => ⟨⟨(hcomm ▸ hCab).trans (Finset.erase_subset _ _), swap h_restr_eq hC hCab⟩, hCab⟩,
        fun ⟨⟨_, hC⟩, hCab⟩ => ⟨⟨hCab.trans (Finset.erase_subset _ _), swap h_restr_eq.symm hC hCab⟩, hCab⟩⟩
    have hunion : A.powerset.filter (fun C => C.image f ∈ Qa ∪ Qb ∪ {B'}) =
        (A.erase a').powerset.filter (fun C => C.image f ∈ Qa) ∪
        (A.erase b').powerset.filter (fun C => C.image f ∈ Qb) ∪ {A} := by
      ext C; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨_, (hC | hC) | hC⟩
        · exact Or.inl (Or.inl ⟨(Finset.image_subset_image_iff f.injective).mp (hea ▸ hQa.subset_of_mem hC), hC⟩)
        · exact Or.inl (Or.inr ⟨(Finset.image_subset_image_iff f.injective).mp (heb ▸ hQb.subset_of_mem hC), hC⟩)
        · exact Or.inr ((Finset.image_injective f.injective).eq_iff.mp (hAB ▸ hC))
      · rintro ((⟨hCa, hC⟩ | ⟨hCb, hC⟩) | rfl)
        · exact ⟨hCa.trans (Finset.erase_subset _ _), Or.inl (Or.inl hC)⟩
        · exact ⟨hCb.trans (Finset.erase_subset _ _), Or.inl (Or.inr hC)⟩
        · exact ⟨Finset.Subset.refl _, Or.inr hAB⟩
    rw [hunion]
    exact IsPlan.step ha' hb' hab' (ihQa hea) (ihQb heb)
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.erase_subset _ _), heab ▸ h_inter_mem.1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hcomm ▸ Finset.erase_subset _ _), heab ▸ h_inter_mem.2⟩⟩
      hrestr rfl

theorem isPlan_image {β : Type*} [DecidableEq β]
    {A : Finset α} {P : Finset (Finset α)} (f : α ↪ β) (hP : IsPlan A P) :
    IsPlan (A.image f) (P.image (Finset.image f)) := by
  induction hP with
  | empty => simp only [Finset.image_empty, Finset.image_singleton]; exact IsPlan.empty
  | singleton a => simp only [Finset.image_singleton, Finset.image_insert, Finset.image_empty]; exact IsPlan.singleton (f a)
  | @step A a b Q R P' ha hb hab hQ hR h_inter_mem h_restr_eq hP' ihQ ihR =>
    subst hP'
    have hea : (A.erase a).image f = (A.image f).erase (f a) := Finset.image_erase f.injective A a
    have heb : (A.erase b).image f = (A.image f).erase (f b) := Finset.image_erase f.injective A b
    have heab : ((A.erase a).erase b).image f = ((A.image f).erase (f a)).erase (f b) := by
      rw [Finset.image_erase f.injective, hea]
    have hrestr : Q.image (Finset.image f) ∩ (((A.image f).erase (f a)).erase (f b)).powerset =
        R.image (Finset.image f) ∩ (((A.image f).erase (f a)).erase (f b)).powerset := by
      rw [← heab]; ext S; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_powerset]
      have swap {X Y : Finset (Finset α)} (he : X ∩ ((A.erase a).erase b).powerset = Y ∩ ((A.erase a).erase b).powerset)
          {T : Finset α} (hT : T ∈ X) (hsub : T.image f ⊆ ((A.erase a).erase b).image f) : T ∈ Y :=
        (Finset.mem_inter.mp (he ▸ Finset.mem_inter.mpr
          ⟨hT, Finset.mem_powerset.mpr ((Finset.image_subset_image_iff f.injective).mp hsub)⟩)).1
      exact ⟨fun ⟨⟨T, hT, hTS⟩, hsub⟩ => ⟨⟨T, swap h_restr_eq hT (hTS ▸ hsub), hTS⟩, hsub⟩,
        fun ⟨⟨T, hT, hTS⟩, hsub⟩ => ⟨⟨T, swap h_restr_eq.symm hT (hTS ▸ hsub), hTS⟩, hsub⟩⟩
    rw [hea] at ihQ; rw [heb] at ihR
    simp only [Finset.image_union, Finset.image_singleton]
    exact IsPlan.step (Finset.mem_image_of_mem f ha) (Finset.mem_image_of_mem f hb)
      (fun h => hab (f.injective h)) ihQ ihR
      ⟨heab ▸ Finset.mem_image_of_mem _ h_inter_mem.1, heab ▸ Finset.mem_image_of_mem _ h_inter_mem.2⟩
      hrestr rfl

theorem pullback_isPlan_fin {n m : ℕ} (f : Fin m ↪ Fin n)
    {P : Finset (Finset (Fin n))} (hP : IsPlan Finset.univ P)
    (hr : Finset.univ.image f ∈ P) :
    IsPlan (Finset.univ : Finset (Fin m))
      ((Finset.univ : Finset (Fin m)).powerset.filter fun C => C.image f ∈ P) := by
  have heq : (Finset.univ : Finset (Fin m)).powerset.filter (fun C => C.image f ∈ P) =
      (Finset.univ : Finset (Fin m)).powerset.filter
        (fun C => C.image f ∈ restrictPlan P (Finset.univ.image f)) := by
    ext C; simp only [Finset.mem_filter, Finset.mem_powerset, restrictPlan, Finset.mem_inter]
    exact ⟨fun ⟨hC, hCf⟩ => ⟨hC, hCf, Finset.image_subset_image hC⟩, fun ⟨hC, hCf, _⟩ => ⟨hC, hCf⟩⟩
  rw [heq]; exact isPlan_comap (restrict_isPlan hP hr) f rfl

def pullbackPlan {n m : ℕ} (f : Fin n ↪ Fin m) (P : Finset (Finset (Fin m))) :
    Option (Finset (Finset (Fin n))) :=
  if _ : Finset.univ.image f ∈ P then
    some ((Finset.univ : Finset (Fin n)).powerset.filter fun C => C.image f ∈ P)
  else none

theorem pullbackPlan_eq_some {n m : ℕ} (f : Fin n ↪ Fin m) {P : Finset (Finset (Fin m))}
    (hr : Finset.univ.image f ∈ P) :
    pullbackPlan f P = some ((Finset.univ : Finset (Fin n)).powerset.filter fun C => C.image f ∈ P) :=
  dite_eq_left hr

theorem pullbackPlan_eq_none {n m : ℕ} (f : Fin n ↪ Fin m) {P : Finset (Finset (Fin m))}
    (hr : Finset.univ.image f ∉ P) : pullbackPlan f P = none :=
  dite_eq_right hr

theorem pullbackPlan_refl {n : ℕ} {P : Finset (Finset (Fin n))} (hP : IsPlan Finset.univ P) :
    pullbackPlan (Function.Embedding.refl (Fin n)) P = some P := by
  rw [pullbackPlan_eq_some _ (by simpa [Function.Embedding.coe_refl] using hP.domain_mem)]
  congr 1; ext C; simp [Function.Embedding.coe_refl]

theorem pullbackPlan_trans {ℓ m n : ℕ} (f : Fin ℓ ↪ Fin m) (g : Fin m ↪ Fin n)
    {P : Finset (Finset (Fin n))} {Q : Finset (Finset (Fin m))}
    (hQ : pullbackPlan g P = some Q) :
    pullbackPlan f Q = pullbackPlan (f.trans g) P := by
  by_cases hg : Finset.univ.image g ∈ P
  · rw [pullbackPlan_eq_some g hg, Option.some.injEq] at hQ; subst hQ
    have key (C : Finset (Fin ℓ)) :
        C.image f ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun D => D.image g ∈ P) ↔
          C.image (f.trans g) ∈ P := by
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, Finset.image_image]; rfl
    by_cases hf : Finset.univ.image f ∈ (Finset.univ : Finset (Fin m)).powerset.filter (fun D => D.image g ∈ P)
    · rw [pullbackPlan_eq_some f hf, pullbackPlan_eq_some (f.trans g) ((key _).1 hf)]
      congr 1; ext C; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, key]
    · rw [pullbackPlan_eq_none f hf, pullbackPlan_eq_none (f.trans g) (mt (key _).2 hf)]
  · rw [pullbackPlan_eq_none g hg] at hQ; exact absurd hQ (by simp)

theorem IsPlan.inter_mem {A : Finset α} {P : Finset (Finset α)}
    (hP : IsPlan A P) {X Y : Finset α} (hX : X ∈ P) (hY : Y ∈ P) : X ∩ Y ∈ P := by
  induction hP generalizing X Y with
  | empty => simp_all
  | singleton a =>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY ⊢
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> simp
  | @step A a b Q R P ha hb hab hQ hR hm he hP ihQ ihR =>
    subst P
    have cross {U V : Finset α} (hU : U ∈ Q) (hV : V ∈ R) : U ∩ V ∈ R := by
      have hcutR : U ∩ (A.erase a).erase b ∈ R :=
        (Finset.mem_inter.mp (he ▸ Finset.mem_inter.mpr
          ⟨ihQ hU hm.1, Finset.mem_powerset.mpr Finset.inter_subset_right⟩)).1
      have eqn : U ∩ (A.erase a).erase b ∩ V = U ∩ V := by
        ext x; simp only [Finset.mem_inter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp (hR.subset_of_mem hV h.2)).1, hQ.subset_of_mem hU h.1⟩⟩, h.2⟩⟩
      exact eqn ▸ ihR hcutR hV
    simp only [Finset.mem_union, Finset.mem_singleton] at hX hY ⊢
    rcases hX with (hX | hX) | rfl <;> rcases hY with (hY | hY) | rfl
    · exact Or.inl (Or.inl (ihQ hX hY))
    · exact Or.inl (Or.inr (cross hX hY))
    · rw [Finset.inter_eq_left.mpr ((hQ.subset_of_mem hX).trans (Finset.erase_subset _ _))]; exact Or.inl (Or.inl hX)
    · rw [Finset.inter_comm]; exact Or.inl (Or.inr (cross hY hX))
    · exact Or.inl (Or.inr (ihR hX hY))
    · rw [Finset.inter_eq_left.mpr ((hR.subset_of_mem hX).trans (Finset.erase_subset _ _))]; exact Or.inl (Or.inr hX)
    · rw [Finset.inter_eq_right.mpr ((hQ.subset_of_mem hY).trans (Finset.erase_subset _ _))]; exact Or.inl (Or.inl hY)
    · rw [Finset.inter_eq_right.mpr ((hR.subset_of_mem hY).trans (Finset.erase_subset _ _))]; exact Or.inl (Or.inr hY)
    · simp

private theorem coatom_over_face {A B : Finset α} {P : Finset (Finset α)}
    (hP : IsPlan A P) (hB : B ∈ P) (hne : B ≠ A) :
    ∃ a ∈ A, A.erase a ∈ P ∧ B ⊆ A.erase a := by
  cases hP with
  | empty => exact (hne (Finset.mem_singleton.mp hB)).elim
  | singleton a =>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | hB
    · exact ⟨a, by simp, by simp, Finset.empty_subset _⟩
    · exact (hne hB).elim
  | @step A a b Q R P ha hb hab hQ hR _ _ hPeq =>
    subst P; simp only [Finset.mem_union, Finset.mem_singleton] at hB
    rcases hB with (hB | hB) | hB
    · exact ⟨a, ha, by simp [hQ.domain_mem], hQ.subset_of_mem hB⟩
    · exact ⟨b, hb, by simp [hR.domain_mem], hR.subset_of_mem hB⟩
    · exact (hne hB).elim

private theorem attach_coatom {A : Finset α} {P Q : Finset (Finset α)}
    {a x : α} (hP : IsPlan A P) (ha : a ∈ A) (hx : x ∉ A)
    (hface : A.erase a ∈ P) (hQ : IsPlan (A.erase a ∪ {x}) Q)
    (hfaceQ : A.erase a ∈ Q) (hres : restrictPlan Q (A.erase a) = restrictPlan P (A.erase a)) :
    ∃ R, IsPlan (A ∪ {x}) R ∧ A ∈ R ∧ restrictPlan R A = P ∧
      A.erase a ∪ {x} ∈ R ∧ restrictPlan R (A.erase a ∪ {x}) = Q := by
  have hax : a ≠ x := fun h => hx (h ▸ ha)
  have hex : (A ∪ {x}).erase x = A := by rw [Finset.union_singleton, Finset.erase_insert hx]
  have hea : (A ∪ {x}).erase a = A.erase a ∪ {x} := by
    rw [Finset.union_singleton, Finset.erase_insert_of_ne hax.symm, Finset.union_singleton]
  have hi : A ∩ (A.erase a ∪ {x}) = A.erase a := by ext y; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]; grind
  have hu : A ∪ (A.erase a ∪ {x}) = A ∪ {x} := by ext y; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]; tauto
  have hover : restrictPlan P (A ∩ (A.erase a ∪ {x})) = restrictPlan Q (A ∩ (A.erase a ∪ {x})) := by rw [hi, hres]
  refine ⟨P ∪ Q ∪ {A ∪ {x}}, ?_, by simp [hP.domain_mem], ?_,
    Finset.mem_union_left _ (Finset.mem_union_right _ hQ.domain_mem), ?_⟩
  · exact IsPlan.step (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      (Finset.mem_union_left _ ha) hax.symm (hex.symm ▸ hP) (hea.symm ▸ hQ)
      (hex.symm ▸ ⟨hface, hfaceQ⟩) (by rw [hex]; exact hres.symm) rfl
  · rw [← hu, restrict_glue hQ hover le_rfl (by simp) hx, restrict_self hP]
  · rw [Finset.union_comm P Q, ← hu, Finset.union_comm A,
      restrict_glue hP (by rw [Finset.inter_comm]; exact hover.symm) le_rfl ha (by simp [hax]), restrict_self hQ]

theorem IsPlan.attach_one_over_face {A B : Finset α} {P Q : Finset (Finset α)}
    {x : α} (hP : IsPlan A P) (hB : B ∈ P) (hx : x ∉ A)
    (hQ : IsPlan (B ∪ {x}) Q) (hBQ : B ∈ Q) (hres : restrictPlan Q B = restrictPlan P B) :
    ∃ R, IsPlan (A ∪ {x}) R ∧ A ∈ R ∧ restrictPlan R A = P ∧
      B ∪ {x} ∈ R ∧ restrictPlan R (B ∪ {x}) = Q := by
  induction A using Finset.strongInductionOn generalizing B P Q with
  | _ A ih =>
    by_cases hBA : B = A
    · subst B; exact ⟨Q, hQ, hBQ, hres.trans (restrict_self hP), hQ.domain_mem, restrict_self hQ⟩
    · obtain ⟨a, ha, hface, hBsub⟩ := coatom_over_face hP hB hBA
      obtain ⟨E, hE, hAE, hEA, hBE, hEB⟩ := ih (A.erase a) (Finset.erase_ssubset ha)
        (restrict_isPlan hP hface) (Finset.mem_inter.mpr ⟨hB, Finset.mem_powerset.mpr hBsub⟩)
        (fun h => hx (Finset.mem_of_mem_erase h)) hQ hBQ (by rw [restrict_restrict hBsub, hres])
      obtain ⟨R, hR, hAR, hRA, _, hRE⟩ := attach_coatom hP ha hx hface hE hAE hEA
      have hBEx : B ∪ {x} ⊆ A.erase a ∪ {x} := Finset.union_subset_union hBsub le_rfl
      exact ⟨R, hR, hAR, hRA, (Finset.mem_inter.mp (hRE.symm ▸ hBE)).1,
        (restrict_restrict hBEx).symm.trans (by rw [hRE, hEB])⟩

theorem isPlan_extend_one {A : Finset α} {P : Finset (Finset α)} {x : α}
    (hx : x ∉ A) (hP : IsPlan A P) :
    ∃ Q : Finset (Finset α), IsPlan (A ∪ {x}) Q ∧ A ∈ Q ∧ restrictPlan Q A = P := by
  have hres : restrictPlan ({∅, {x}} : Finset (Finset α)) ∅ = restrictPlan P ∅ := by
    ext S; simp [restrictPlan, hP.empty_mem]
  obtain ⟨R, hR, hAR, hRA, _, _⟩ := hP.attach_one_over_face hP.empty_mem hx
    (by rw [Finset.empty_union]; exact IsPlan.singleton x) (by simp) hres
  exact ⟨R, hR, hAR, hRA⟩

end VaughtConjecture.AmalgamationPlan.Plan
