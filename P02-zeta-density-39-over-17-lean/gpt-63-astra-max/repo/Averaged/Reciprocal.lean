module
public import Averaged.Jets

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged

open GafniTao
variable {X : Scale} {a b h r K c : ℝ} {W : Fam ℝ} {P : Fam ℕ}
  {v : ℕ → ℝ → ℝ} {d : ℕ} {H : ℕ → ℕ}

def Freq (X : Scale) (W : Fam ℝ) (v : ℕ → ℝ → ℝ) (a : ℝ) :=
  ∀ x, x ∈ᵤ W → Sz X (ofSeq (seq v x)) a

def Cluster (X : Scale) (W : Fam ℝ) (v : ℕ → ℝ → ℝ) (a b : ℝ) :=
  ∀ x, x ∈ᵤ W → ∀ t, t ⊆ᵤ W →
    (∀ y, y ∈ᵤ t → Up X (ofSeq (seq v x)-ofSeq (seq v y)) a) → Up X (num t) b

lemma rows {α β : Type} [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    {W : Fam α} {s : Fam (α × β)} (hw : Up X (num W) r)
    (hs : ∀ᶠ i in 𝓤, ∀ p ∈ s i, p.1 ∈ W i)
    (ht : ∀ x, x ∈ᵤ W → ∀ t : Fam β, (∀ᶠ i in 𝓤, ∀ y ∈ t i, (x i,y) ∈ s i) → Up X (num t) b) :
    Up X (num s) (r+b) := by
  let t (i : ℕ) (u : α) := {p ∈ s i | p.1 = u}
  have he : num s = ⟪i ↦ ∑ u ∈ W i, ((t i u).card:ℝ)⟫ := by
    apply seq_eq.mpr
    filter_upwards [hs] with i hi
    exact_mod_cast card_eq_sum_card_fiberwise (f := Prod.fst) (s := s i) (t := W i) hi
  rw [he]
  refine sum_est _ hw fun x hx => ?_
  let T (i : ℕ) := t i (x i)
  change Up X (num T) b
  have h (i) (y) (hy : y ∈ T i) := (mem_filter.mp hy).2
  rw [← img_eq (f := fun _ => Prod.snd) (.of_forall fun i y hy z hz e =>
    Prod.ext ((h i y hy).trans (h i z hz).symm) e)]
  refine ht x hx _ (.of_forall fun i y hy => ?_)
  obtain ⟨⟨u,z⟩,h,rfl⟩ := mem_image.mp hy
  obtain ⟨h,h'⟩ := mem_filter.mp h
  simpa only [← h'] using h

lemma agree_up (sc : Scheme d K h a) (hh : Sz X (N H) h)
    (hw : Up X (num W) r) (hp : Range X P 1) (hv : Freq X W v (d+2-3*K))
    (hc : Cluster X W v (2-h/2) b) :
    Up X (num fun i => agree (W i) (P i) d (H i) (v i)) (2*r+max a (1+b-r)) := by
  classical
  let A := fun i => agree (W i) (P i) d (H i) (v i)
  have hA (i) (p) (h : p ∈ A i) := mem_product.mp (mem_filter.mp h).1
  have fil (x : ℕ → ℝ × ℝ) (hx : x ∈ᵤ fun i => W i ×ˢ W i) {t : Fam Point}
      (ht : ∀ᶠ i in 𝓤, ∀ y ∈ t i, (x i,y) ∈ A i) {c : ℝ} (ha : a ≤ c)
      (hc : 1 ≤ c ∨ Low X (ofSeq (seq v (fun i => (x i).1))-ofSeq (seq v (fun i => (x i).2))) (2-h/2)) :
      Up X (num t) c := by
    refine fixed_count sc (hv _ (hx.mono fun _ h => (mem_product.mp h).1))
      (hv _ (hx.mono fun _ h => (mem_product.mp h).2)) hh ?_ ?_ ha hc
    · intro z hz
      have hl := (ht.and hz).mono fun i h => mem_product.mp (hA _ _ (h.1 _ h.2)).2
      exact ⟨hp (fun i => (z i).1) (hl.mono fun _ h => h.1),hp (fun i => (z i).2) (hl.mono fun _ h => h.2)⟩
    exact ht.mono fun _ hi p h => (mem_filter.mp (hi p h)).2
  have hw' := hw.mul hw
  rw [← prod_size] at hw'
  by_cases h1 : 1 ≤ a
  · refine (rows hw' (s := A) (.of_forall fun _ _ h => (hA _ _ h).1)
      (fun x hx _ ht => fil x hx ht le_rfl (.inl h1))).mono ?_
    linarith [le_max_left a (1+b-r)]
  let B i := {z ∈ W i ×ˢ W i | |v i z.1-v i z.2| ≤ X.t i ^ (2-h/2)}
  refine Averaged.split (fun i p => p.1 ∈ B i) ?_ ?_
  · intro s hs he
    have hu : Up X (num B) (r+b) := by
      refine rows hw (.of_forall fun _ _ h => (mem_product.mp (mem_filter.mp h).1).1) ?_
      intro x hx t ht
      refine hc x hx t (ht.mono fun _ h _ hy => (mem_product.mp (mem_filter.mp (h _ hy)).1).2) ?_
      intro y hy
      apply (X.order (2-h/2)).up.le
      change |⟪i ↦ v i (x i)-v i (y i)⟫| ≤ _
      rw [seq_abs]; exact ofSeq_le_ofSeq.mpr ((ht.and hy).mono fun _ h => (mem_filter.mp (h.1 _ h.2)).2)
    have hsub : B ⊆ᵤ fun i => W i ×ˢ W i := .of_forall fun _ => filter_subset _ _
    refine (rows (s := s) (b := 1) hu (forall_mem he) ?_).mono (by linarith [le_max_right a (1+b-r)])
    intro x hx t ht
    exact fil x (mem_of hx hsub) (t := t) ((ht.and hs).mono fun _ h _ hy => h.2 (h.1 _ hy))
      (le_of_not_ge h1) (.inl le_rfl)
  intro s hs he
  refine (rows (s := s) (b := a) hw' (hs.mono fun _ h _ hm => (hA _ _ (h hm)).1) ?_).mono
    (by linarith [le_max_left a (1+b-r)])
  intro x hx t ht
  refine cases_mem fun y hy => fil x hx (t := t) ((ht.and hs).mono fun _ h _ hy => h.2 (h.1 _ hy)) le_rfl
    (.inr ((X.order (2-h/2)).lo.trans ?_))
  rw [abs_of_pos (X.pos _)]
  change _ ≤ |⟪i ↦ v i (x i).1-v i (x i).2⟫|
  rw [seq_abs]
  apply ofSeq_le_ofSeq.mpr
  have hx' := he _ ((ht.and hy).mono fun _ h => h.1 _ h.2)
  filter_upwards [hx,hx'] with i hi hn
  exact le_of_not_ge fun h => hn (mem_filter.mpr ⟨hi,h⟩)

abbrev wave (x : ℝ) := heathBrownPhase x

def Block (H : ℕ) (v : ℝ) (p : ℕ) :=
   ‖∑ h ∈ Icc 1 H, wave (v/((p:ℝ)+h))‖

def errScale (d H : ℕ) (v : ℝ) (p : ℕ) :=
  2 * Real.pi * ((d+1).factorial * (v / (p:ℝ)^(d+2)) * (H:ℝ)^d)

lemma block_ctr {d H p : ℕ} {v : ℝ} (hd : 2 ≤ d) (hH : 1 ≤ H) (hp : 0 < p) (hv : 0 < v) :
    Block H v p ≤ Ctr d H (recp v) p + errScale d H v p * ∑ j ∈ Ico 1 H, Ctr d j (recp v) p := by
  have hcd (n : ℕ) {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ n (recp v) t := by
    unfold recp; fun_prop (disch := positivity)
  simp only [Ctr,norm_heathBrownWeylSum_center_eq_TaylorPolynomialSum (show 1 ≤ d+1 by omega)]
  unfold errScale
  refine heathBrown_shifted_source_sum_norm_le_partial (n := (p:ℝ)) (k := d+1) (f := recp v)
    (A := ((d+1).factorial:ℝ)) (lambda := v / (p:ℝ)^(d+2)) (by omega) hH ?_ ?_ ?_ ?_
  · exact (hcd (d+1-2+1) (t := (p:ℝ)) (by positivity)).derivWithin (by simp)
  · intro x hx
    exact ((hcd 1 (by linarith [hx.1,show 0 ≤ (p:ℝ) by positivity])).differentiableAt one_ne_zero).hasDerivAt
  · intro x hx t ht
    exact ((hcd (d+1) (t := t) (by linarith [ht.1,show 0 < (p:ℝ) by positivity])).derivWithin (m := (d+1-1:ℕ)) (by simp)).contDiffWithinAt
  intro x hx t ht
  have ht' : 0 < t := lt_trans (by positivity) ht.1
  rw [deriv_recp _ _ ht', Real.norm_eq_abs,abs_mul,abs_mul,abs_pow]
  simp only [abs_neg,abs_one,one_pow,one_mul,abs_of_pos (by positivity : 0 < v/t^(d+2)),
    abs_of_pos (by positivity : 0 < ((d+1).factorial:ℝ))]
  gcongr
  exact ht.1.le

lemma majorize {α : Type} [Nonempty α] {s : Fam α} (f : ℕ → α → ℝ)
    (hf : ∀ x, x ∈ᵤ s → Up X (ofSeq (seq f x)) a) :
    ∃ M : ℕ → ℝ, Up X (ofSeq M) a ∧ ∀ i x, x ∈ s i → |f i x| ≤ M i := by
  let S := fun i => insert 0 ((s i).image fun x => |f i x|)
  have he (i) : (S i).Nonempty := insert_nonempty ..
  refine ⟨fun i => (S i).max' (he i),?_,fun i x hx => le_max' (S i) _ (mem_insert_of_mem (mem_image_of_mem (fun x => |f i x|) hx))⟩
  intro r hr
  rw [seq_abs]
  apply ofSeq_le_ofSeq.mpr
  have hu := forall_mem (s := s) (p := fun i x => |f i x| ≤ X.t i ^ r) fun x hx => by
    have hx' := hf x hx hr
    rw [seq_abs] at hx'
    exact ofSeq_le_ofSeq.mp hx'
  filter_upwards [X.large,hu] with i hi h
  rw [abs_of_nonneg (show 0 ≤ (S i).max' _ from le_max' _ _ (mem_insert_self ..))]
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact Real.rpow_nonneg (by linarith) _
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact h x hx

lemma err_scale {u : ℕ → ℝ} {p : ℕ → ℕ} (sc : Scheme d K h a)
    (hh : Sz X (N H) h) (hv : Sz X (ofSeq u) (d+2-3*K)) (hp : Sz X (N p) 1) :
    Up X ⟪i ↦ errScale d (H i) (u i) (p i)⟫ (-h) := by
  refine (((hv.up.div (hp.pow (d+2)).lo).const_mul (d+1).factorial |>.mul (hh.pow d).up).const_mul
    (2 * Real.pi)).mono ?_
  push_cast; linarith [sc.eqn]

lemma block_sum {b : ℝ} (sc : Scheme d K h a) (hh : Sz X (N H) h)
    (hp : Range X P 1) (hv : Freq X W v (d+2-3*K))
    (hu : ∀ Q, Q ∈ᵤ (fun i => Icc 1 (H i)) → Up X
      ⟪i ↦ ∑ u ∈ W i, ∑ p ∈ P i, Ctr d (Q i) (recp (v i u)) p⟫ b) :
    Up X ⟪i ↦ ∑ u ∈ W i, ∑ p ∈ P i, Block (H i) (v i u) p⟫ b := by
  obtain ⟨M,hm,he⟩ := majorize (s := fun i => W i ×ˢ P i) (X := X) (a := -h)
    (fun i x => errScale d (H i) (v i x.1) x.2) fun x hx => err_scale sc hh
      (hv (fun i => (x i).1) (hx.mono fun _ h => (mem_product.mp h).1))
      (hp (fun i => (x i).2) (hx.mono fun _ h => (mem_product.mp h).2))
  have hpos := hh.large sc.h0 1
  have hq : Up X (num fun i => Ico 1 (H i)) h := by
    refine hh.up.pos (num_nn _) (ofSeq_le_ofSeq.mpr (.of_forall fun i => ?_))
    exact Nat.cast_le.mpr (card_Ico_one_le _)
  have ht := sum_est (fun i j => ∑ u ∈ W i, ∑ p ∈ P i, Ctr d j (recp (v i u)) p)
    hq fun j hj => hu j (hj.mono fun _ h => Ico_subset_Icc_self h)
  have hw := forall_mem (s := W) (p := fun i x => 0 < v i x) fun x hx =>
    (ofSeq_lt_ofSeq (f := fun _ => 0)).mp (hv x hx).pos
  refine ((hu H (hpos.mono fun _ h => mem_Icc.mpr ⟨h,le_rfl⟩)).add
    (hm.mul_mono ht (by linarith))).pos ?_ ?_
  · exact (ofSeq_le_ofSeq (f := fun _ => 0)).mpr (.of_forall fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
  apply ofSeq_le_ofSeq.mpr
  filter_upwards [hp.positive,hpos,hw] with i hi hH hv
  rw [sum_comm (s := Ico 1 (H i)),mul_sum,← sum_add_distrib]
  refine sum_le_sum fun u hu => ?_
  rw [sum_comm (s := Ico 1 (H i)),mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p h => (block_ctr sc.degree hH (hi _ h) (hv _ hu)).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => norm_nonneg _))
  exact (le_abs_self _).trans (he i (u,p) (mem_product.mpr ⟨hu,h⟩))

/-- A power saving on the average of short sums, with arbitrary
frequencies of the same order subject to a local multiplicity bound. -/
theorem reciprocal {δ : ℝ} (sc : Scheme d K h a) (hh : Sz X (N H) h)
    (hw : Up X (num W) r) (hp : Range X P 1) (hv : Freq X W v (d+2-3*K))
    (hc : Cluster X W v (2-h/2) b) (h0 : h < r+1-δ)
    (ha : max a (1+b-r) < 2-((d:ℝ)+1)*d*δ) :
    ∃ e < r+1+h-δ, Up X ⟪i ↦ ∑ u ∈ W i, ∑ p ∈ P i, Block (H i) (v i u) p⟫ e := by
  have hu := agree_up sc hh hw hp hv hc
  have he : (2:ℝ)*crit d = ((d:ℝ)+1)*d := by exact_mod_cast crit_eq d
  refine ⟨max (r+1+h + (2*r+max a (1+b-r)-2*(r+1))/(2*crit d)) (2*h),max_lt ?_ (by linarith),
    block_sum sc hh hp hv fun Q hQ => stitched sc.degree sc.h0 hh hQ hw hp hu (le_max_left _ _) (le_max_right _ _)⟩
  have hs := crit_pos sc.degree
  have h : (2*r+max a (1+b-r)-2*(r+1))/(2*crit d) < -δ := by
    rw [div_lt_iff₀ (by positivity),he]; linarith
  linarith

end Averaged
