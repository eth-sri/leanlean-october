module
public import Averaged.Scale
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval

/-! Finite counting and pigeonholing along a sequence. -/
@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged
variable {α β : Type} {X : Scale} {a b c : ℝ}

lemma pick [Nonempty α] {p : ℕ → α → Prop} (h : ∀ᶠ i in 𝓤, ∃ x, p i x) :
    ∃ x : ℕ → α, ∀ᶠ i in 𝓤, p i (x i) := by
  classical
  choose! x hx using show ∀ i, (∃ x, p i x) → ∃ x, p i x from fun _ => id
  exact ⟨x,h.mono hx⟩

lemma lift_all [Nonempty α] {p : ℕ → α → Prop}
    (h : ∀ x : ℕ → α, ∀ᶠ i in 𝓤, p i (x i)) : ∀ᶠ i in 𝓤, ∀ x, p i x := by
  by_contra hh
  rw [← Ultrafilter.eventually_not] at hh
  push Not at hh
  obtain ⟨x,hx⟩ := pick hh
  exact Ultrafilter.eventually_not.mp hx (h x)

abbrev Fam (α : Type) := ℕ → Finset α
abbrev Mem (x : ℕ → α) (s : Fam α) := ∀ᶠ i in 𝓤, x i ∈ s i
abbrev Sub (s t : Fam α) := ∀ᶠ i in 𝓤, s i ⊆ t i
scoped infix:50 " ∈ᵤ " => Mem
scoped infix:50 " ⊆ᵤ " => Sub

def num (s : Fam α) : ℝ* := ⟪i ↦ (s i).card⟫

def img [DecidableEq β] (s : Fam α) (f : ℕ → α → β) : Fam β := fun i => (s i).image (f i)

def seq (f : ℕ → α → β) (x : ℕ → α) := fun i => f i (x i)

variable {s t : Fam α} {x y : ℕ → α}

lemma mem_of (h : x ∈ᵤ t) (ht : t ⊆ᵤ s) : x ∈ᵤ s := (h.and ht).mono fun _ e => e.2 e.1
lemma sub_refl (s : Fam α) : s ⊆ᵤ s := .of_forall fun _ => Subset.rfl
lemma sub_tr {u : Fam α} (h : u ⊆ᵤ t) (h' : t ⊆ᵤ s) : u ⊆ᵤ s :=
  (h.and h').mono fun _ e => Subset.trans e.1 e.2
lemma num_nn (s : Fam α) : 0 ≤ num s :=
  (ofSeq_le_ofSeq (f := fun _ => 0)).mpr (.of_forall fun _ => Nat.cast_nonneg _)
lemma num_le (h : t ⊆ᵤ s) : num t ≤ num s := ofSeq_le_ofSeq.mpr <| h.mono fun _ hi =>
  Nat.cast_le.mpr (card_le_card hi)
lemma num_eq (h : ∀ᶠ i in 𝓤, t i = s i) : num t = num s := seq_eq.mpr <| h.mono fun _ e => by rw [e]
lemma num_empty (h : ∀ᶠ i in 𝓤, ¬(s i).Nonempty) (a : ℝ) : Up X (num s) a := by
  have he : num s = 0 := (seq_eq (g := fun _ => 0)).mpr <| h.mono fun _ e => by simp [not_nonempty_iff_eq_empty.mp e]
  rw [he]; exact Up.zero0 X a
lemma nonempty_of {r : ℝ} (h : Low X (num s) r) : ∀ᶠ i in 𝓤, (s i).Nonempty := by
  by_contra hh
  exact (h.le (num_empty (Ultrafilter.eventually_not.mpr hh) (r-1))).not_gt (by linarith)

lemma forall_mem [Nonempty α] {p : ℕ → α → Prop}
    (h : ∀ x, x ∈ᵤ s → ∀ᶠ i in 𝓤, p i (x i)) : ∀ᶠ i in 𝓤, ∀ x ∈ s i, p i x := by
  apply lift_all; intro x
  by_cases hx : x ∈ᵤ s
  · exact (h x hx).mono fun _ h _ => h
  · exact (Ultrafilter.eventually_not.mpr hx).mono fun _ h hx => (h hx).elim

lemma mem_img [DecidableEq β] [Nonempty α] {f : ℕ → α → β} {z : ℕ → β}
    (h : z ∈ᵤ img s f) : ∃ x, x ∈ᵤ s ∧ ∀ᶠ i in 𝓤, f i (x i) = z i := by
  obtain ⟨x,hx⟩ := pick (h.mono fun _ hi => mem_image.mp hi)
  exact ⟨x,hx.mono fun _ h => h.1,hx.mono fun _ h => h.2⟩

lemma in_img [DecidableEq β] (f : ℕ → α → β) (hx : x ∈ᵤ s) : seq f x ∈ᵤ img s f :=
  hx.mono fun _ h => mem_image_of_mem _ h

lemma sum_est [Nonempty α] (f : ℕ → α → ℝ) (hs : Up X (num s) a)
    (hf : ∀ x, x ∈ᵤ s → Up X ⟪i ↦ f i (x i)⟫ b) :
    Up X ⟪i ↦ ∑ x ∈ s i, f i x⟫ (a+b) := by
  intro r hr
  obtain ⟨d,hd,hd'⟩ := exists_between (show b < r-a by linarith)
  have h := forall_mem (s := s) (p := fun i x => |f i x| ≤ X.t i ^ d) fun x hx => by
    have ht := hf x hx hd
    rw [seq_abs] at ht
    exact ofSeq_le_ofSeq.mp ht
  refine le_trans ?_ ((hs.mul (X.order d).up) (show a+d < r by linarith))
  rw [seq_abs,abs_of_nonneg (mul_nonneg (num_nn _) (X.pos _).le)]
  apply ofSeq_le_ofSeq.mpr
  filter_upwards [h] with i hi
  exact (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum hi).trans_eq (by simp)

def total (w : ℕ → α → ℝ) (s : Fam α) := ⟪i ↦ ∑ x ∈ s i, w i x⟫

@[simp] lemma total_unit (s : Fam α) : total (fun _ _ => 1) s = num s := by simp [total,num]

variable {w : ℕ → α → ℝ}
lemma total_cases [Nonempty α] (h : ∀ x, x ∈ᵤ s → Up X (total w s) c) : Up X (total w s) c := by
  by_cases he : ∀ᶠ i in 𝓤, (s i).Nonempty
  · obtain ⟨x,hx⟩ := pick he
    exact h x hx
  have he' : total w s = 0 := (seq_eq (g := fun _ => 0)).mpr <|
    (Ultrafilter.eventually_not.mpr he).mono fun _ hi => by simp [not_nonempty_iff_eq_empty.mp hi]
  rw [he'];exact Up.zero0 ..

lemma total_fibres [DecidableEq β] [Nonempty β] (g : ℕ → α → β)
    (hi : Up X (num (img s g)) a)
    (hf : ∀ t, t ⊆ᵤ s → (∀ x, x ∈ᵤ t → ∀ y, y ∈ᵤ t → ∀ᶠ i in 𝓤, g i (x i) = g i (y i)) →
      Up X (total w t) b) : Up X (total w s) (a+b) := by
  let S := fun i y => {x ∈ s i | g i x = y}
  have he : total w s = ⟪i ↦ ∑ y ∈ img s g i, ∑ x ∈ S i y, w i x⟫ := seq_eq.mpr
    (.of_forall fun i => (sum_fiberwise_of_maps_to (s := s i) (fun _ h => mem_image_of_mem (g i) h) (w i)).symm)
  rw [he]; refine sum_est _ hi ?_
  intro z _
  refine hf (fun i => S i (z i)) (.of_forall fun _ => filter_subset _ _) ?_
  intro x hx y hy
  exact (hx.and hy).mono fun _ e => (mem_filter.mp e.1).2.trans (mem_filter.mp e.2).2.symm

lemma cases_mem [Nonempty α] (h : ∀ x, x ∈ᵤ s → Up X (num s) a) : Up X (num s) a := by
  simpa only [total_unit] using total_cases (X := X) (w := fun _ _ => 1) (s := s) (c := a) (by simpa only [total_unit] using h)

lemma fibres [DecidableEq β] [Nonempty β] (f : ℕ → α → β)
    (hi : Up X (num (img s f)) a)
    (hf : ∀ t, t ⊆ᵤ s → (∀ x, x ∈ᵤ t → ∀ y, y ∈ᵤ t → ∀ᶠ i in 𝓤, f i (x i) = f i (y i)) →
      Up X (num t) b) : Up X (num s) (a+b) := by
  simpa only [total_unit] using total_fibres (w := fun _ _ => 1) (b := b) f hi (by simpa only [total_unit] using hf)

lemma bound_union (_ht : t ⊆ᵤ s) {u : Fam α} (h : ∀ᶠ i in 𝓤, ∀ x ∈ s i, x ∈ t i ∨ x ∈ u i)
    (h1 : Up X (num t) a) (h2 : Up X (num u) a) : Up X (num s) a := by
  classical
  apply (h1.add h2).pos (num_nn _)
  apply ofSeq_le_ofSeq.mpr
  filter_upwards [h] with i hi
  have hsub : s i ⊆ t i ∪ u i := fun x hx => mem_union.mpr (hi x hx)
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

lemma split [Nonempty α] (p : ℕ → α → Prop)
    (hyes : ∀ t, t ⊆ᵤ s → (∀ x, x ∈ᵤ t → ∀ᶠ i in 𝓤, p i (x i)) → Up X (num t) a)
    (hno : ∀ t, t ⊆ᵤ s → (∀ x, x ∈ᵤ t → ∀ᶠ i in 𝓤, ¬p i (x i)) → Up X (num t) a) :
    Up X (num s) a := by
  classical
  refine bound_union (t := fun i => (s i).filter (p i)) (.of_forall fun _ => filter_subset _ _)
    (u := fun i => (s i).filter fun x => ¬p i x) (.of_forall fun i x hx => ?_)
    (hyes _ (.of_forall fun _ => filter_subset _ _) fun _ hx => hx.mono fun _ h => (mem_filter.mp h).2)
    (hno _ (.of_forall fun _ => filter_subset _ _) fun _ hx => hx.mono fun _ h => (mem_filter.mp h).2)
  simp [hx,em]

private lemma int_card (s : Finset ℤ) (h : s.Nonempty) :
    (s.card : ℝ) ≤ |(s.max' h:ℝ) - s.min' h| + 1 := by
  have he : s ⊆ Icc (s.min' h) (s.max' h) :=
    fun _ hm => mem_Icc.mpr ⟨min'_le _ _ hm,le_max' _ _ hm⟩
  have hl := min'_le s _ (max'_mem s h)
  have hh := card_le_card he
  rw [Int.card_Icc] at hh
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hl))]
  have h : (s.card:ℤ) ≤ s.max' h + 1 - s.min' h := by omega
  exact_mod_cast h.trans_eq (by ring)

lemma int_count {s : Fam ℤ} (ha : 0 ≤ a)
    (hd : ∀ x, x ∈ᵤ s → ∀ y, y ∈ᵤ s → Up X (⟪i ↦ (x i:ℝ)⟫ - ⟪i ↦ (y i:ℝ)⟫) a) :
    Up X (num s) a := by
  refine cases_mem fun z hz => ?_
  obtain ⟨x,hx⟩ := pick (p := fun i u => u ∈ s i ∧ ∀ w ∈ s i, (w:ℤ) ≤ u) (hz.mono fun i hi =>
      ⟨_,max'_mem (s i) ⟨_,hi⟩,fun _ hw => le_max' _ _ hw⟩)
  obtain ⟨y,hy⟩ := pick (p := fun i v => v ∈ s i ∧
    ((s i).card:ℝ) ≤ |(x i:ℝ)-(v:ℝ)|+1) (hx.mono fun i hi => by
      have h : (s i).Nonempty := ⟨_,hi.1⟩
      have he : x i = (s i).max' h := le_antisymm (le_max' _ _ hi.1) (hi.2 _ (max'_mem _ h))
      exact ⟨_,min'_mem _ h,by rw [he]; exact int_card _ h⟩)
  have h := (hd x (hx.mono fun _ h => h.1) y (hy.mono fun _ h => h.1)).abs
  apply (h.add ((Ord.one X).up.mono ha)).pos (num_nn _)
  change num s ≤ |⟪i ↦ (x i:ℝ)-(y i:ℝ)⟫| + 1
  rw [seq_abs]
  exact ofSeq_le_ofSeq.mpr (hy.mono fun _ h => h.2)

lemma int_img [Nonempty α] (f : ℕ → α → ℤ) (ha : 0 ≤ a)
    (hd : ∀ x, x ∈ᵤ s → ∀ y, y ∈ᵤ s →
      Up X (⟪i ↦ (f i (x i):ℝ)⟫ - ⟪i ↦ (f i (y i):ℝ)⟫) a) :
    Up X (num (img s f)) a := by
  refine int_count ha ?_
  intro x hx y hy
  obtain ⟨r,hr,hx⟩ := mem_img hx
  obtain ⟨u,hu,hy⟩ := mem_img hy
  rw [← seq_eq.mpr (hx.mono fun i hi => congrArg Int.cast hi),
    ← seq_eq.mpr (hy.mono fun i hi => congrArg Int.cast hi)]
  exact hd r hr u hu

lemma int_bound [Nonempty α] (f : ℕ → α → ℤ) (ha : 0 ≤ a)
    (hd : ∀ x, x ∈ᵤ s → Up X ⟪i ↦ (f i (x i):ℝ)⟫ a) :
    Up X (num (img s f)) a :=
  int_img _ ha fun x hx y hy => (hd x hx).sub (hd y hy)

lemma single [Nonempty α] (h : ∀ x, x ∈ᵤ s → ∀ y, y ∈ᵤ s → ∀ᶠ i in 𝓤, x i = y i) : Up X (num s) 0 := by
  refine cases_mem fun x hx => (Ord.one X).up.pos (num_nn _) ?_
  apply (ofSeq_le_ofSeq (g := fun _ => 1)).mpr
  filter_upwards [forall_mem (p := fun i y => x i = y) (h x hx)] with i hi
  have h : (s i).card ≤ 1 := card_le_one.mpr fun y hy z hz => (hi y hy).symm.trans (hi z hz)
  exact_mod_cast h

end Averaged
