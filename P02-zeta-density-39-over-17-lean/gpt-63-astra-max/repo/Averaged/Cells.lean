module
public import Averaged.Select

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged

def Z (j : ℕ → ℤ) := ⟪i ↦ (j i:ℝ)⟫
variable {α : Type} {X : Scale} {s : Fam α} {a b c d l K : ℝ}

lemma Z_sub (j k : ℕ → ℤ) : Z (fun i => j i - k i) = Z j - Z k :=
  seq_eq.mpr (.of_forall fun _ => Int.cast_sub _ _)
lemma Z_eq {j k : ℕ → ℤ} : Z j = Z k ↔ ∀ᶠ i in 𝓤, j i = k i := by
  unfold Z; rw [seq_eq]; simp
lemma Z_zero {j : ℕ → ℤ} : Z j = 0 ↔ ∀ᶠ i in 𝓤, j i = 0 := by
  change ofSeq _ = ofSeq (fun _ => 0) ↔ _
  rw [seq_eq]; simp
lemma Z_low {j : ℕ → ℤ} (hj : Z j ≠ 0) : Low X (Z j) 0 := by
  refine (Ord.one X).lo.trans ?_
  rw [abs_one,Z,seq_abs]
  apply (ofSeq_le_ofSeq (f := fun _ => 1)).mpr
  filter_upwards [Ultrafilter.eventually_not.mpr (mt Z_zero.mpr hj)] with i hi
  exact_mod_cast Int.one_le_abs hi
lemma Z_small {j : ℕ → ℤ} (h : Up X (Z j) a) (ha : a < 0) : Z j = 0 :=
  by_contra fun hn => (Z_low hn |>.le h).not_gt ha
lemma Z_same {j k : ℕ → ℤ} (h : Up X (Z j - Z k) a) (ha : a < 0) : Z j = Z k := by
  rw [← Z_sub] at h
  exact sub_eq_zero.mp ((Z_sub j k).symm.trans (Z_small h ha))

lemma Up.flip {x y : ℝ*} (h : Up X (x-y) a) : Up X (y-x) a := by simpa using h.neg
lemma Up.of_mul {x y : ℝ*} (h : Up X (x*y) a) (hy : Low X y b) : Up X x (a-b) := by
  simpa only [mul_div_cancel_right₀ _ hy.ne] using h.div hy
lemma Up.of_div {x y : ℝ*} (h : Up X (x/y) a) (hy : Ord X y b) : Up X x (a+b) := by
  simpa only [div_mul_cancel₀ _ hy.ne] using h.mul hy.up
lemma Up.sub_iff {x y : ℝ*} (h : Up X (x-y) a) (ha : a < b) (hy : Ord X y b) : Ord X x b := by
  simpa using hy.add h ha

/-- The coordinate within cells of length `X^l`. -/
def cell (X : Scale) (l : ℝ) (n : ℕ → α → ℝ) := fun i x => ⌊n i x / X.t i ^ l⌋

lemma cells_count [Nonempty α] (n : ℕ → α → ℝ) (hl : 0 ≤ a)
    (h : ∀ x, x ∈ᵤ s → ∀ y, y ∈ᵤ s → Up X (ofSeq (seq n x)-ofSeq (seq n y)) (a+l)) :
    Up X (num (img s (cell X l n))) a := by
  refine int_img _ hl ?_
  intro x hx y hy
  let f (x : ℕ → α) := fun i => n i (x i)/ X.t i ^ l
  have hd : Up X (ofSeq (f x)-ofSeq (f y)) a := by
    have := (h x hx y hy).div (X.order l).lo
    rw [sub_div,add_sub_cancel_right] at this
    exact this
  have he := ((floor_est (X := X) (f x)).sub (floor_est (f y))).mono hl |>.add hd
  rw [show ∀ u v b c : ℝ*, (u-b-(v-c))+(b-c)=u-v from fun _ _ _ _ => by ring] at he
  exact he

lemma same_cell {n : ℕ → α → ℝ} {x y : ℕ → α}
    (h : ∀ᶠ i in 𝓤, cell X l n i (x i) = cell X l n i (y i)) :
    Up X (ofSeq (seq n x)-ofSeq (seq n y)) l := by
  have ht : Up X (ofSeq (seq n x)/X.p l - ofSeq (seq n y)/X.p l) 0 := floor_sub h
  rw [← sub_div] at ht
  simpa using ht.of_div (X.order l)

private lemma references [Nonempty α] (s : Fam α) (c : ℕ → α → ℤ) :
    ∃ r : ℕ → α → α, (∀ i x, x ∈ s i → r i x ∈ s i ∧ c i (r i x) = c i x) ∧
      ∀ i x y, c i x = c i y → r i x = r i y := by
  choose! p hp using show ∀ (i : ℕ) (k : ℤ), k ∈ (s i).image (c i) →
    ∃ x ∈ s i, c i x = k from fun _ _ => mem_image.mp
  exact ⟨fun i x => p i (c i x),fun i x hx => hp i _ (mem_image_of_mem _ hx),
    fun i _ _ h => congrArg (p i) h⟩

/-- Count the cells on which a nonzero rational approximates the slope.
Fix the order `d` of the denominator, then the denominator and numerator.
The remaining cell count follows just from separation of the slopes. -/
private lemma rational_cells [Nonempty α] (n : ℕ → α → ℝ) (h k : ℕ → α → ℤ)
    (v : (ℕ → α) → ℝ*) (hl : l ≤ 1) (hk : 2*K < 1) (hb' : 2*b+l ≤ 3*K) (hK : b ≤ K)
    (hn : ∀ x, x ∈ᵤ s → Up X (ofSeq (seq n x)) 1)
    (hv : ∀ x, x ∈ᵤ s → Ord X (v x) (1-3*K))
    (hinv : ∀ x, x ∈ᵤ s → ∀ y, y ∈ᵤ s → ∀ d : ℝ, Up X (v x - v y) d →
      Up X (ofSeq (seq n x)-ofSeq (seq n y)) (d+3*K))
    (hr : ∀ x, x ∈ᵤ s → Up X (Z (seq h x)) b)
    (he : ∀ x, x ∈ᵤ s → Up X (Z (seq k x) - v x * Z (seq h x)) (-K))
    (hf : ∀ t, t ⊆ᵤ s → (∀ x, x ∈ᵤ t → ∀ y, y ∈ᵤ t →
      (∀ᶠ i in 𝓤, cell X l n i (x i) = cell X l n i (y i)) ∧ Z (seq h x) = Z (seq h y)) → Up X (num t) c) :
    Up X (num s) (1-l+c) := by
  refine Averaged.split (s := s) (fun i x => h i x = 0) ?_ ?_
  · intro t ht h0
    have hi := cells_count (X := X) (l := l) (a := 1-l) n (s := t) (by linarith)
      (fun x hx y hy => ((hn x (mem_of hx ht)).sub (hn y (mem_of hy ht))).mono (by linarith))
    refine fibres _ hi (fun u hu hcell => hf u (sub_tr hu ht) ?_)
    exact fun x hx y hy => ⟨hcell x hx y hy,
      (Z_zero.mpr (h0 x (mem_of hx hu))).trans (Z_zero.mpr (h0 y (mem_of hy hu))).symm⟩
  intro t ht h0
  refine select (a := 0) (b := b) (fun i x => (h i x:ℝ)) ?_
    (fun x hx => hr x (mem_of hx ht)) ?_
  · intro x hx
    exact Z_low (j := seq h x) (mt Z_zero.mp (Ultrafilter.eventually_not.mp (h0 x hx)))
  intro u hu d hd hd' hden
  have us := sub_tr hu ht
  have hnum (x) (hx : x ∈ᵤ u) : Ord X (Z (seq k x)) (1-3*K+d) :=
    (he x (mem_of hx us)).sub_iff (by linarith) ((hv x (mem_of hx us)).mul (hden x hx))
  refine cases_mem (s := u) fun x hx => ?_
  have hs : 0 ≤ 1-3*K+d := (Z_low (hnum x hx).ne).le (hnum x hx).up
  let a := max 0 (2*K-d-l)
  refine Up.mono (a := d + ((1-3*K+d)+(a+c))) ?_ ?_
  swap; · unfold a; rcases max_choice (0:ℝ) (2*K-d-l) with e|e <;> rw [e] <;> linarith
  refine fibres h (int_bound _ hd fun x hx => (hden x hx).up) ?_
  intro u₁ hu₁ den
  refine fibres k (int_bound _ hs fun x hx => (hnum x (mem_of hx hu₁)).up) ?_
  intro u₂ hu₂ numerator
  have u₂s := sub_tr hu₂ (sub_tr hu₁ us)
  refine fibres (cell X l n) (cells_count n (le_max_left _ _) ?_) ?_
  · intro x hx y hy
    have e := (he x (mem_of hx u₂s)).sub (he y (mem_of hy u₂s))
    have hxy := Z_eq.mpr (show ∀ᶠ i in 𝓤, seq h x i = seq h y i from
      den x (mem_of hx hu₂) y (mem_of hy hu₂))
    rw [Z_eq.mpr (show ∀ᶠ i in 𝓤, seq k x i = seq k y i from numerator x hx y hy),hxy,
      sub_sub_sub_cancel_left,← sub_mul] at e
    have h1 := e.of_mul (hden y (mem_of (mem_of hy hu₂) hu₁)).lo
    exact (hinv x (mem_of hx u₂s) y (mem_of hy u₂s) _ h1.flip).mono (by
      unfold a; linarith [le_max_right (0:ℝ) (2*K-d-l)])
  · intro w hw hc
    exact hf w (sub_tr hw u₂s) fun x hx y hy =>
      ⟨hc x hx y hy,Z_eq.mpr (den x (mem_of (mem_of hx hw) hu₂) y (mem_of (mem_of hy hw) hu₂))⟩

/-- Take a reference point in each cell and subtract its coordinates.
The two hypotheses say that the integer graph in a cell has short
horizontal span and is close to a line of the indicated slope. -/
lemma cell_bound [Nonempty α] (n : ℕ → α → ℝ) (h k : ℕ → α → ℤ)
    (v : (ℕ → α) → ℝ*) (hl : l ≤ 1) (hk : 2*K < 1) (hb : 2*b+l ≤ 3*K) (hK : b ≤ K)
    (hn : ∀ x, x ∈ᵤ s → Up X (ofSeq (seq n x)) 1)
    (hv : ∀ x, x ∈ᵤ s → Ord X (v x) (1-3*K))
    (hinv : ∀ x, x ∈ᵤ s → ∀ y, y ∈ᵤ s → ∀ d : ℝ, Up X (v x - v y) d →
      Up X (ofSeq (seq n x)-ofSeq (seq n y)) (d+3*K))
    (he : ∀ x, x ∈ᵤ s → ∀ y, y ∈ᵤ s → Up X (ofSeq (seq n x)-ofSeq (seq n y)) l →
      Up X (Z (seq h x)-Z (seq h y)) b ∧
      Up X (Z (seq k x)-Z (seq k y)-v x*(Z (seq h x)-Z (seq h y))) (-K))
    (hf : ∀ t, t ⊆ᵤ s → (∀ x, x ∈ᵤ t → ∀ y, y ∈ᵤ t →
      Up X (ofSeq (seq n x)-ofSeq (seq n y)) l ∧ Z (seq h x) = Z (seq h y)) → Up X (num t) c) :
    Up X (num s) (1-l+c) := by
  obtain ⟨r,hr,hc⟩ := references s (cell X l n)
  let sub := fun f : ℕ → α → ℤ => fun i x => f i x - f i (r i x)
  have hsub (f) (x) : Z (seq (sub f) x) = Z (seq f x) - Z (seq f (seq r x)) := Z_sub _ _
  have h0 (x) (hx : x ∈ᵤ s) := he x hx (seq r x) (hx.mono fun i hi => (hr _ _ hi).1)
    (same_cell (hx.mono fun i hi => (hr i _ hi).2.symm))
  refine rational_cells n (sub h) (sub k) v hl hk hb hK hn hv hinv ?_ ?_ ?_
  · intro x hx; rw [hsub]; exact (h0 x hx).1
  · intro x hx; rw [hsub,hsub]; exact (h0 x hx).2
  · intro t ht hst
    refine hf t ht ?_
    intro x hx y hy
    obtain ⟨hn,he⟩ := hst x hx y hy
    rw [hsub,hsub,Z_eq.mpr (show ∀ᶠ i in 𝓤, seq h (seq r x) i = seq h (seq r y) i from
      hn.mono fun i h' => congrArg (h i) (hc i _ _ h'))] at he
    exact ⟨same_cell hn,sub_left_inj.mp he⟩

end Averaged
