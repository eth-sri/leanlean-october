module
public import Averaged.Transform

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged
variable {X : Scale} {a b c r : ℝ} {α : Type} {s t : Fam α} {v : ℕ → α → ℝ}

lemma Low.cclose {f g : ℕ → ℂ} (hf : Low X (size f) a)
    (hg : Up X (size fun i => f i-g i) b) (h : b < a) : Low X (size g) a := by
  refine (low_close hf (hg.le (y := size g-size f) ?_) h).1
  change |⟪i ↦ ‖g i‖-‖f i‖⟫| ≤ _
  rw [seq_abs]
  exact ofSeq_le_ofSeq.mpr (.of_forall fun i => by rw [norm_sub_rev];exact abs_norm_sub_norm_le ..)

lemma total_lo [Nonempty α] (f : ℕ → α → ℝ) (hs : Low X (num s) a)
    (hf : ∀ x, x ∈ᵤ s → Low X (ofSeq (seq f x)) b ∧ 0 ≤ ofSeq (seq f x)) :
    Low X (total f s) (a+b) := by
  intro r hr
  obtain ⟨d,hd,hd'⟩ := exists_between (show r-a < b by linarith)
  have h := forall_mem (s := s) (p := fun i x => X.t i ^ d ≤ f i x) fun x hx => by
    have ht := (hf x hx).1 hd'
    rw [abs_of_nonneg (hf x hx).2] at ht
    exact ofSeq_le_ofSeq.mp ht
  refine le_trans ((hs.mul (X.order d).lo) (show r < a+d by linarith)) ?_
  rw [abs_of_nonneg (mul_nonneg (num_nn _) (X.pos _).le)]
  refine le_trans ?_ (le_abs_self _)
  apply ofSeq_le_ofSeq.mpr
  filter_upwards [h] with i hi
  exact le_trans (by simp) (sum_le_sum hi)

lemma num_low [Nonempty α] {x : ℕ → α} (hx : x ∈ᵤ s) : Low X (num s) 0 := by
  refine (Ord.one X).lo.trans ?_
  rw [abs_of_nonneg (num_nn s),abs_one]
  exact (ofSeq_le_ofSeq (f := fun _ => 1)).mpr (hx.mono fun _ h => by
    exact_mod_cast card_pos.mpr (show Finset.Nonempty _ from ⟨_,h⟩))

/-- Uniform separation of the values on distinct points. -/
def Sep (X : Scale) (s : Fam α) (v : ℕ → α → ℝ) (c : ℝ) :=
  ∀ x, x ∈ᵤ s → ∀ y, y ∈ᵤ s → (∀ᶠ i in 𝓤, x i ≠ y i) →
    Low X (ofSeq (seq v x)-ofSeq (seq v y)) c

lemma Sep.sub (hs : Sep X s v c) (ht : t ⊆ᵤ s) : Sep X t v c :=
  fun _ hx _ hy => hs _ (mem_of hx ht) _ (mem_of hy ht)

lemma Sep.count [Nonempty α] (hs : Sep X s v c) (ha : c ≤ a)
    (hu : ∀ x, x ∈ᵤ s → ∀ y, y ∈ᵤ s → Up X (ofSeq (seq v x)-ofSeq (seq v y)) a) :
    Up X (num s) (a-c) := by
  intro r hr
  obtain ⟨d,hd,hd'⟩ := exists_between (show a-r < c by linarith)
  have hi := cells_count (X := X) (s := s) (l := d) (a := a-d) v (by linarith) fun x hx y hy =>
    (hu x hx y hy).mono (by linarith)
  refine (fibres (b := 0) _ hi ?_) (by linarith)
  intro t ht he
  refine single fun x hx y hy => ?_
  by_contra hn
  have h' := hs x (mem_of hx ht) y (mem_of hy ht) (Ultrafilter.eventually_not.mpr hn)
  exact (h'.le (same_cell (he x hx y hy))).not_gt hd'

lemma Sep.around [Nonempty α] {w : ℝ*} (hs : Sep X s v c) (ha : c ≤ a)
    (hu : ∀ x, x ∈ᵤ s → Up X (ofSeq (seq v x)-w) a) : Up X (num s) (a-c) := by
  refine hs.count ha fun x hx y hy => ?_
  simpa using (hu x hx).sub (hu y hy)

lemma kusmin_abs {z : ℕ → ℝ} {s : Fam ℕ} (hz : Ord X (ofSeq z) a) (ha : a < 2)
    (hs : ∀ᶠ i in 𝓤, Seg (s i)) (hp : Range X s 1) :
    Up X (size fun i => ∑ p ∈ s i, wave (z i / (p:ℝ))) (2-a) := by
  rcases hz.ne.lt_or_gt with h|h
  · apply (kusmin_group (z := fun i => -z i) ⟨hz.neg,neg_pos.mpr h⟩ ha hs hp).congr_c
    exact .of_forall fun _ => by simp
  apply (kusmin_group (z := z) ⟨hz,h⟩ ha hs hp).congr_size
  filter_upwards with i
  simp only [neg_div,wave_neg,←map_sum,Complex.norm_conj]

open ComplexConjugate MathCollab.Density.Stronger.Atkinson

def vec (v : ℝ) (J : Finset ℕ) (p : ℕ) := if p ∈ J then wave (v/p) else 0
lemma vec_gram (v w : ℝ) {P I J : Finset ℕ} (hi : I ⊆ P) :
    ∑ p ∈ P, conj (vec v I p) * vec w J p = ∑ p ∈ I ∩ J, wave ((w-v)/p) := by
  rw [←sum_subset (show I ∩ J ⊆ P from Subset.trans inter_subset_left hi) (f := fun p => conj (vec v I p) * vec w J p) ?_]
  · exact sum_congr rfl fun p h => by
      simp [vec,(mem_inter.mp h).1,(mem_inter.mp h).2,sub_div,wave_sub,mul_comm]
  intro p _ h
  simp only [mem_inter,not_and] at h
  by_cases hu : p ∈ I
  · simp [vec,h hu]
  simp [vec,hu]

variable {W : Fam ℝ} {P : Fam ℕ} {J : ℕ → ℝ → Finset ℕ} {v : ℕ → ℝ → ℝ}

lemma gram_row {x : ℕ → ℝ} (hx : x ∈ᵤ W) (hc : c ≤ 1) (hb : b < 2)
    (hsep : Sep X W v c)
    (hnear : ∀ y, y ∈ᵤ W → Up X (ofSeq (seq v x)-ofSeq (seq v y)) b)
    (hp : Range X P 1)
    (hj : ∀ x, x ∈ᵤ W → ∀ᶠ i in 𝓤, Seg (J i (x i)) ∧ J i (x i) ⊆ P i) :
    Up X ⟪i ↦ ∑ y ∈ W i, ‖∑ p ∈ P i,
      conj (vec (v i (x i)) (J i (x i)) p) * vec (v i y) (J i y) p‖⟫ (2-c) := by
  let g := fun i y => v i y - v i (x i)
  let w := fun i y => ‖∑ p ∈ P i, conj (vec (v i (x i)) (J i (x i)) p) * vec (v i y) (J i y) p‖
  change Up X (total w W) _
  refine select_top (a := c) (b := max c b) g (le_max_left _ _) (fun y hy =>
    (hnear y hy).flip.mono (le_max_right _ _)) ?_
  intro t ht d hd hd' hu hl
  have hn := (hsep.sub ht).around (w := ofSeq (seq v x)) hd hu
  refine (sum_est w hn (b := 2-d) ?_).mono (by linarith)
  intro y hy
  let I := fun i => J i (x i) ∩ J i (y i)
  have hJ := hj y (mem_of hy ht)
  have hI : I ⊆ᵤ P := (hj x hx).mono fun _ h => Subset.trans inter_subset_left h.2
  have hr : Range X I 1 := fun _ h => hp _ (mem_of h hI)
  change Up X (size fun i => ∑ p ∈ P i, conj (vec (v i (x i)) (J i (x i)) p) * vec (v i (y i)) (J i (y i)) p) _
  suffices h : Up X (size fun i => ∑ p ∈ I i, wave (g i (y i)/p)) (2-d) from
    h.congr_c ((hj x hx).mono fun _ h => vec_gram _ _ h.2)
  rcases hd.eq_or_lt with rfl|hh
  · exact (csum_wave (fun i (p : ℕ) => g i (y i)/p) (hr.count zero_le_one)).mono (by linarith)
  exact kusmin_abs (z := seq g y) ⟨hu y hy,hl hh y hy⟩
    (hd'.trans_lt (max_lt (by linarith) hb)) (((hj x hx).and hJ).mono fun _ h => h.1.1.inter h.2.1) hr

lemma dual_eq {P J : Finset ℕ} (v : ℝ) (A : ℕ → ℂ) (h : J ⊆ P) :
    dual J v A = ∑ n ∈ P, A n * vec v J n := by
  unfold dual
  refine (sum_congr rfl (g := fun n => A n * vec v J n) (fun n hn => by simp [vec,hn])).trans
    (sum_subset h fun n _ hn => by simp [vec,hn])

theorem dual_count {δ u : ℝ} (hc : c ≤ 1) (hb : b < 2)
    (hsep : Sep X W v c)
    (hnear : ∀ x, x ∈ᵤ W → ∀ y, y ∈ᵤ W → Up X (ofSeq (seq v x)-ofSeq (seq v y)) b)
    (hp : Range X P 1)
    (hj : ∀ x, x ∈ᵤ W → ∀ᶠ i in 𝓤, Seg (J i (x i)) ∧ J i (x i) ⊆ P i)
    {A : ℕ → ℕ → ℂ} (ha : ∀ n, n ∈ᵤ P → Up X (size (seq A n)) u)
    (hl : ∀ x, x ∈ᵤ W → Low X (size fun i => dual (J i (x i)) (v i (x i)) (A i)) (1+u-δ)) :
    Up X (num W) (2*δ+1-c) := by
  refine cases_mem fun x hx => ?_
  have hu := hsep.around (w := ofSeq (seq v x)) (show c ≤ 2 by linarith)
    fun y hy => (hnear y hy x hx).mono hb.le
  obtain ⟨r,_,_,ho⟩ := Ord.exists_between (num_low hx) hu
  let e := fun i y => vec (v i y) (J i y)
  have hr := sum_est (fun i x => ∑ y ∈ W i, ‖∑ p ∈ P i, conj (e i x p) * e i y p‖) ho.up
    fun x h => gram_row h hc hb hsep (hnear x h) hp hj
  have hD := sum_est (fun i n => ‖A i n‖^2) (hp.count zero_le_one) fun n h => (ha n h).pow 2
  have hlow := total_lo (fun i x => ‖∑ p ∈ P i, A i p * e i x p‖) (b := 1+u-δ) ho.lo (by
    intro x hx
    refine ⟨?_,size_nn _⟩
    have he : size (fun i => dual (J i (x i)) (v i (x i)) (A i)) = size (fun i => ∑ p ∈ P i, A i p * e i (x i) p) :=
      seq_eq.mpr ((hj x hx).mono fun _ h => congrArg norm (dual_eq _ _ h.2))
    have h := hl x hx; rw [he] at h; exact h)
  have h := (hlow.pow 2).le ((hD.mul hr).pos (sq_nonneg _) (ofSeq_le_ofSeq.mpr
    (.of_forall fun i => sum_norm_coefficient_vector_sq_le_gram (P i) (W i) (A i) (e i))))
  push_cast at h
  exact ho.up.mono (by linarith)

lemma dual_perturb {u : ℝ} {J : Fam ℕ} {v : ℕ → ℝ} {A D : ℕ → ℕ → ℂ}
    (hj : Range X J 1) (ha : ∀ n, n ∈ᵤ J → Up X (size fun i => A i (n i)-D i (n i)) u) :
    Up X (size fun i => dual (J i) (v i) (A i) - dual (J i) (v i) (D i)) (1+u) := by
  simp only [dual,←sum_sub_distrib,←sub_mul]
  refine csum _ (hj.count zero_le_one) fun n hn => ?_
  exact ((ha n hn).cmul (wave0 X _)).mono (by linarith)

variable {A : ℕ → ℝ → ℕ → ℂ} {u δ : ℝ}

lemma cluster_dual (hb : b < 2) (hc : c ≤ 1) (hd : δ < 0.1)
    (hsep : Sep X W v c) (hp : Range X P 1)
    (hj : ∀ x, x ∈ᵤ W → ∀ᶠ i in 𝓤, Seg (J i (x i)) ∧ J i (x i) ⊆ P i)
    (ha : ∀ x, x ∈ᵤ W → ∀ n, n ∈ᵤ P → Up X (size fun i => A i (x i) (n i)) u)
    (he : ∀ x, x ∈ᵤ W → ∀ y, y ∈ᵤ W → Up X (ofSeq (seq v x)-ofSeq (seq v y)) 2 →
      ∀ n, n ∈ᵤ P → Up X (size fun i => A i (x i) (n i)-A i (y i) (n i)) (u-0.1))
    (hl : ∀ x, x ∈ᵤ W → Low X (size fun i => dual (J i (x i)) (v i (x i)) (A i (x i))) (1+u-δ)) :
    Cluster X W v b (2*δ+1-c) := by
  intro x hx t ht hv
  refine dual_count (δ := δ) hc hb (hsep.sub ht) ?_ hp (fun y hy => hj _ (mem_of hy ht))
    (A := seq A x) (ha x hx) ?_
  · intro y hy z hz
    simpa using (hv y hy).flip.sub (hv z hz).flip
  intro y hy
  have hw := mem_of hy ht
  have hs : seq J y ⊆ᵤ P := (hj y hw).mono fun _ h => h.2
  exact (hl y hw).cclose (dual_perturb (v := seq v y) (J := seq J y) (A := seq A y) (D := seq A x)
    (fun _ hn => hp _ (mem_of hn hs)) fun n hn => he y hw x hx ((hv y hy).flip.mono hb.le) n (mem_of hn hs))
    (by linarith)

end Averaged
