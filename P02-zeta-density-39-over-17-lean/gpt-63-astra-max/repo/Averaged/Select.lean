module
public import Averaged.Counting

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged
variable {α β : Type} {X : Scale} {a b c : ℝ} {s : Fam α}

lemma floor_est (x : ℕ → ℝ) : Up X (⟪i ↦ (⌊x i⌋:ℝ)⟫ - ofSeq x) 0 := by
  refine (Ord.one X).up.le ?_
  change |⟪i ↦ (⌊x i⌋:ℝ) - x i⟫| ≤ 1
  rw [seq_abs]
  exact (ofSeq_le_ofSeq (g := fun _ => 1)).mpr <| .of_forall fun i =>
    abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (x i)],by linarith [Int.floor_le (x i)]⟩

lemma floor_sub {x y : ℕ → ℝ} (h : ∀ᶠ i in 𝓤, ⌊x i⌋ = ⌊y i⌋) :
    Up X (ofSeq x - ofSeq y) 0 := by
  have he := (floor_est (X := X) y).sub (floor_est x)
  rw [seq_eq.mpr (h.mono fun _ e => congrArg Int.cast e), sub_sub_sub_cancel_left] at he
  exact he

lemma floor_img [Nonempty α] (f : ℕ → α → ℝ) (ha : 0 ≤ a)
    (h : ∀ x, x ∈ᵤ s → Up X ⟪i ↦ f i (x i)⟫ a) :
    Up X (num (img s fun i x => ⌊f i x⌋)) a := by
  refine int_bound _ ha ?_
  intro x hx
  simpa [seq] using ((floor_est (X := X) (fun i => f i (x i))).mono ha).add (h x hx)

lemma Scale.base (X : Scale) : Ord X (ofSeq X.t) 1 := by
  have he : X.p 1 = ofSeq X.t := seq_eq.mpr <| .of_forall fun _ => Real.rpow_one _
  exact he ▸ X.order 1

lemma log_bound {x : ℕ → ℝ} (h : Ord X (ofSeq x) a) : Up X ⟪i ↦ Real.log |x i|⟫ 0 := by
  have he := h.abs
  rw [seq_abs] at he
  rcases le_total 1 |ofSeq x| with h1|h1 <;> rw [seq_abs] at h1
  · exact he.up.log h1
  let y := fun i => |x i|⁻¹
  have hy : Up X (ofSeq y) (0-a) := by
    simpa only [one_div] using! (Ord.one X).up.div he.lo
  have h2 : 1 ≤ ofSeq y := one_le_inv₀ ((abs_pos.mpr h.ne).trans_eq (seq_abs x)) |>.mpr h1
  have hf : ⟪i ↦ Real.log |x i|⟫ = -⟪i ↦ Real.log (y i)⟫ :=
    seq_eq.mpr (.of_forall fun _ => by simp [y])
  rw [hf]; exact (hy.log h2).neg

lemma compare_bins {x y : ℕ → ℝ} (hx : ofSeq x ≠ 0) (hy : ofSeq y ≠ 0)
    (h : ∀ᶠ i in 𝓤, ⌊Real.log |x i|⌋ = ⌊Real.log |y i|⌋) :
    |ofSeq x| ≤ (Real.exp 1 : ℝ*) * |ofSeq y| := by
  rw [seq_abs,seq_abs]
  apply ofSeq_le_ofSeq.mpr
  filter_upwards [h, Ultrafilter.eventually_not.mpr (mt (seq_eq (g := fun _ => 0)).mpr hx),
    Ultrafilter.eventually_not.mpr (mt (seq_eq (g := fun _ => 0)).mpr hy)] with i hi h1 h2
  change |x i| ≤ Real.exp 1 * |y i|
  have h' : Real.log |x i| ≤ 1 + Real.log |y i| := by
    have := Int.lt_floor_add_one (Real.log |x i|)
    rw [hi] at this; linarith [Int.floor_le (Real.log |y i|)]
  simpa only [Real.exp_add,Real.exp_log (abs_pos.mpr h1),Real.exp_log (abs_pos.mpr h2)] using Real.exp_le_exp.mpr h'

variable {w : ℕ → α → ℝ}

/-- Pigeonhole the size of any power-bounded quantity. -/
lemma select_sum [Nonempty α] (f : ℕ → α → ℝ)
    (hl : ∀ x, x ∈ᵤ s → Low X ⟪i ↦ f i (x i)⟫ a)
    (hu : ∀ x, x ∈ᵤ s → Up X ⟪i ↦ f i (x i)⟫ b)
    (h : ∀ t, t ⊆ᵤ s → ∀ d : ℝ, a ≤ d → d ≤ b →
      (∀ x, x ∈ᵤ t → Ord X ⟪i ↦ f i (x i)⟫ d) → Up X (total w t) c) :
    Up X (total w s) c := by
  let g := fun i x => Real.log |f i x|
  have hg : Up X (num (img s fun i x => ⌊g i x⌋)) 0 := by
    apply floor_img _ le_rfl
    intro x hx
    obtain ⟨_,_,_,h⟩ := Ord.exists_between (hl x hx) (hu x hx)
    exact log_bound h
  rw [← zero_add c]
  refine total_fibres _ hg ?_
  intro t ht he
  refine total_cases fun x hx => ?_
  obtain ⟨d,hd,hd',ho⟩ := Ord.exists_between (hl x (mem_of hx ht)) (hu x (mem_of hx ht))
  refine h t ht d hd hd' ?_
  intro y hy
  obtain ⟨e,_,_,hy'⟩ := Ord.exists_between (hl y (mem_of hy ht)) (hu y (mem_of hy ht))
  have hle : e ≤ d := hy'.lo.le <| ((X.const (Real.exp 1)).mul ho.up.abs).le
    (compare_bins hy'.ne ho.ne (he y hy x hx)) |>.mono (by simp)
  have hge : d ≤ e := ho.lo.le <| ((X.const (Real.exp 1)).mul hy'.up.abs).le
    (compare_bins ho.ne hy'.ne (he x hx y hy)) |>.mono (by simp)
  exact (le_antisymm hle hge) ▸ hy'

lemma select_top [Nonempty α] (f : ℕ → α → ℝ) (ha : a ≤ b)
    (hu : ∀ x, x ∈ᵤ s → Up X ⟪i ↦ f i (x i)⟫ b)
    (h : ∀ t, t ⊆ᵤ s → ∀ d : ℝ, a ≤ d → d ≤ b →
      (∀ x, x ∈ᵤ t → Up X ⟪i ↦ f i (x i)⟫ d) →
      (a < d → ∀ x, x ∈ᵤ t → Low X ⟪i ↦ f i (x i)⟫ d) → Up X (total w t) c) :
    Up X (total w s) c := by
  let g := fun i x => max (X.t i ^ a) |f i x|
  have hp (x : ℕ → α) : X.p a ≤ ⟪i ↦ g i (x i)⟫ := ofSeq_le_ofSeq.mpr <| .of_forall fun _ => le_max_left _ _
  have hl (x : ℕ → α) : |⟪i ↦ f i (x i)⟫| ≤ ⟪i ↦ g i (x i)⟫ := by
    rw [seq_abs]; exact ofSeq_le_ofSeq.mpr <| .of_forall fun _ => le_max_right _ _
  refine select_sum (a := a) (b := b) g (fun x _ => (X.order a).lo.trans ?_) ?_ ?_
  · rw [abs_of_pos (X.pos _)]; exact (hp x).trans (le_abs_self _)
  · intro x hx r hr
    rw [abs_of_pos ((X.pos a).trans_le (hp x))]
    have hf := hu x hx hr
    rw [seq_abs] at hf
    apply ofSeq_le_ofSeq.mpr
    exact ((ofSeq_le_ofSeq.mp (X.lt (ha.trans_lt hr)).le).and (ofSeq_le_ofSeq.mp hf)).mono
      fun _ h => max_le h.1 h.2
  · intro t ht d hd hd' he
    refine h t ht d hd hd' (fun x hx => (he x hx).up.le (hl x)) ?_
    intro hdd x hx
    have hj : X.p a < ⟪i ↦ g i (x i)⟫ := by
      simpa only [abs_of_pos (X.pos _),abs_of_pos ((X.pos a).trans_le (hp x))]
        using (X.order a).up.lt (he x hx).lo hdd
    have hh : ⟪i ↦ g i (x i)⟫ = |⟪i ↦ f i (x i)⟫| := by
      rw [seq_abs]
      exact seq_eq.mpr <| (ofSeq_lt_ofSeq.mp hj).mono fun i hi =>
        max_eq_right (le_of_lt (lt_max_iff.mp hi |>.resolve_left (lt_irrefl _)))
    have h0 := (he x hx).lo
    rw [hh] at h0
    exact h0.trans (abs_abs _).le

lemma select [Nonempty α] (f : ℕ → α → ℝ)
    (hl : ∀ x, x ∈ᵤ s → Low X ⟪i ↦ f i (x i)⟫ a)
    (hu : ∀ x, x ∈ᵤ s → Up X ⟪i ↦ f i (x i)⟫ b)
    (h : ∀ t, t ⊆ᵤ s → ∀ d : ℝ, a ≤ d → d ≤ b →
      (∀ x, x ∈ᵤ t → Ord X ⟪i ↦ f i (x i)⟫ d) → Up X (num t) c) :
    Up X (num s) c  := by
  simpa only [total_unit] using select_sum (w := fun _ _ => 1) (s := s) f hl hu (c := c) (by simpa only [total_unit] using h)

lemma selectMax [Nonempty α] (f : ℕ → α → ℝ) (ha : a ≤ b)
    (hu : ∀ x, x ∈ᵤ s → Up X ⟪i ↦ f i (x i)⟫ b)
    (h : ∀ t, t ⊆ᵤ s → ∀ d : ℝ, a ≤ d → d ≤ b →
      (∀ x, x ∈ᵤ t → Up X ⟪i ↦ f i (x i)⟫ d) →
      (a < d → ∀ x, x ∈ᵤ t → Low X ⟪i ↦ f i (x i)⟫ d) → Up X (num t) c) :
    Up X (num s) c  := by
  simpa only [total_unit] using select_top (w := fun _ _ => 1) (s := s) f ha hu (c := c) (by simpa only [total_unit] using h)

end Averaged
