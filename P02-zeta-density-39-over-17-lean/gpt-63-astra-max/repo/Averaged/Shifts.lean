module
public import Averaged.Packing

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged


lemma telescoping {s : Finset ℕ} {L R : ℕ} (he : s = Icc L (L+R)) (f : ℕ → ℂ) (j : ℕ) :
    (∑ p ∈ s, f p) - ∑ p ∈ s, f (p+j) =
      (∑ p ∈ range j, f (L+p)) - ∑ p ∈ range j, f (L+R+1+p) := by
  let g := fun n => f (L+n)
  have h : (∑ n ∈ range (R+1), g n) + ∑ n ∈ range j, g (R+1+n) =
      (∑ n ∈ range j, g n) + ∑ n ∈ range (R+1), g (j+n) := by
    rw [←sum_range_add,←sum_range_add,Nat.add_comm]
  simp only [g,← Nat.add_assoc,show ∀ n, L+j+n = L+n+j from fun _ => by omega] at h
  rw [he,sum_seg,sum_seg]
  exact sub_eq_sub_iff_add_eq_add.mpr h

variable {X : Scale} {u h δ : ℝ} {J P : Fam ℕ} {j H : ℕ → ℕ} {v : ℕ → ℝ} {A : ℕ → ℕ → ℂ}

lemma add_small {x p : ℕ → ℕ} (hx : Up X (N x) h) (hp : Sz X (N p) 1) (h1 : h < 1) :
    Sz X (N fun i => p i+x i) 1 := by
  rw [N_add]
  exact hp.close (by simpa using hx : Up X (N p+N x-N p) h) h1

lemma range_size (f : ℕ → ℕ) : num (fun i => range (f i)) = N f := by simp [num,N]
lemma mem_range_up {p : ℕ → ℕ} (hj : Up X (N j) h) (hp : p ∈ᵤ fun i => range (j i)) :
    Up X (N p) h := hj.pos (N_nn _) (N_order.mpr (hp.mono fun _ h => (mem_range.mp h).le))

lemma shift_cost (hs : ∀ᶠ i in 𝓤, Seg (J i) ∧ (J i).Nonempty) (hp : Range X J 1)
    (hj : Up X (N j) h) (h1 : h < 1) (f : ℕ → ℕ → ℂ)
    (hf : ∀ p, Sz X (N p) 1 → Up X (size (seq f p)) u) :
    Up X (size fun i => (∑ p ∈ J i, f i p) - ∑ p ∈ J i, f i (p+j i)) (h+u) := by
  obtain ⟨L,hL⟩ := pick (hs.mono fun _ h => h.1.interval h.2)
  obtain ⟨R,hR⟩ := pick hL
  have hleft : Sz X (N L) 1 := hp L (hR.mono fun _ h => by rw [h];simp)
  have hright : Sz X (N fun i => L i + R i + 1) 1 :=
    (hp (fun i => L i + R i) (hR.mono fun _ h => by rw [h];simp)).nat_add zero_lt_one
  have ht (q : ℕ → ℕ) (hq : Sz X (N q) 1) :
      Up X (size fun i => ∑ p ∈ range (j i), f i (q i+p)) (h+u) := by
    refine csum (fun i p => f i (q i+p)) (s := fun i => range (j i)) (by rwa [range_size]) ?_
    exact fun p hp => hf _ (add_small (mem_range_up hj hp) hq h1)
  exact ((ht _ hleft).csub (ht _ hright)).congr_c (hR.mono fun _ h => telescoping h _ _)

lemma nonempty_dual (hl : Low X (size fun i => dual (J i) (v i) (A i)) u) : ∀ᶠ i in 𝓤, (J i).Nonempty := by
  by_contra hn; apply hl.ne
  exact (seq_eq (g := fun _ => 0)).mpr ((Ultrafilter.eventually_not.mpr hn).mono fun _ h => by
    simp [dual,not_nonempty_iff_eq_empty.mp h])

lemma shift_small (hs : ∀ᶠ i in 𝓤, Seg (J i) ∧ (J i).Nonempty) (hp : Range X J 1)
    (h1 : h ≤ 0.4) (hj : Up X (N j) h) (v : ℕ → ℝ)
    (ha : ∀ p, Sz X (N p) 1 → Up X (size (seq A p)) u)
    (hd : ∀ p, Sz X (N p) 1 → ∀ q, Sz X (N q) 1 → Up X (N q-N p) 0.4 →
      Up X (size fun i => A i (q i) - A i (p i)) (u-0.1)) :
    Up X (size fun i => dual (J i) (v i) (A i) -
      ∑ p ∈ J i, A i p * wave (v i / (p+j i:ℝ))) (1+u-0.1) := by
  let f := fun i (p : ℕ) => A i p * wave (v i / p)
  have hb := shift_cost (u := u) hs hp hj (by linarith) f (fun p h =>
    ((ha p h).cmul (wave0 X _)).mono (by simp))
  have hu := csum (fun i p => (A i (p+j i) - A i p)*wave (v i / (p+j i:ℝ))) (hp.count zero_le_one)
    (b := u-0.1) (fun p h => by
      have hh := hp p h
      have he := hd p hh _ (add_small hj hh (by linarith)) (by rw [N_add,add_sub_cancel_left]; exact hj.mono h1)
      exact (he.cmul (wave0 X _)).mono (by linarith))
  refine ((hb.mono (b := 1+u-0.1) (by linarith)).cadd (hu.mono (by linarith))).congr_c ?_
  filter_upwards with i
  simp only [dual,f,sub_mul,sum_sub_distrib,Nat.cast_add];abel

lemma low_div {x y : ℝ*} {a b : ℝ} (h : Low X (x*y) a) (hx : Up X x b) :
    Low X y (a-b) := by
  have hn := (mul_ne_zero_iff.mp h.ne).1
  simpa only [mul_div_cancel_left₀ _ hn] using h.div hx hn

lemma block_nn (P : Fam ℕ) (H : ℕ → ℕ) (v : ℕ → ℝ) :
    0 ≤ ⟪i ↦ ∑ p ∈ P i, Block (H i) (v i) p⟫ :=
  (ofSeq_le_ofSeq (f := fun _ => 0)).mpr (.of_forall fun _ => sum_nonneg fun _ _ => norm_nonneg _)

lemma block_lo (hh : Sz X (N H) h) (h1 : h ≤ 0.4) (hδ : δ < 0.1)
    (hp : Range X P 1) (hs : ∀ᶠ i in 𝓤, Seg (J i) ∧ J i ⊆ P i)
    (ha : ∀ p, Sz X (N p) 1 → Up X (size (seq A p)) u)
    (hd : ∀ p, Sz X (N p) 1 → ∀ q, Sz X (N q) 1 → Up X (N q-N p) 0.4 →
      Up X (size fun i => A i (q i) - A i (p i)) (u-0.1))
    (hl : Low X (size fun i => dual (J i) (v i) (A i)) (1+u-δ)) :
    Low X ⟪i ↦ ∑ p ∈ P i, Block (H i) (v i) p⟫ (1+h-δ) := by
  have hJ : Range X J 1 := fun _ h => hp _ (mem_of h (hs.mono fun _ h => h.2))
  let S := fun i => Icc 1 (H i)
  have hS : Up X (num S) h := by rw [show num S = N H by simp [num,S,N]]; exact hh.up
  have hshift := csum (fun i (j : ℕ) => dual (J i) (v i) (A i) -
      ∑ p ∈ J i, A i p * wave (v i / (p+j:ℝ))) hS (b := 1+u-0.1) (by
    intro j hj
    exact shift_small ((hs.mono fun _ h => h.1).and (nonempty_dual hl)) hJ h1
      (hh.up.pos (N_nn _) (N_order.mpr (hj.mono fun _ h => (mem_Icc.mp h).2))) v ha hd)
  let D := fun i => ∑ p ∈ J i, A i p * ∑ j ∈ S i, wave (v i/(p+j:ℝ))
  have hlow := hh.lo.mul hl
  rw [show N H * size (fun i => dual (J i) (v i) (A i)) =
      size (fun i => (H i:ℂ) * dual (J i) (v i) (A i)) from seq_eq.mpr (.of_forall fun _ => by simp)] at hlow
  have hD : Low X (size D) (h+(1+u-δ)) := by
    refine hlow.cclose (b := h+(1+u-0.1)) (hshift.congr_c ?_) (by linarith)
    filter_upwards with i
    simp only [D,mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,S,Nat.card_Icc,Nat.add_sub_cancel]
    rw [sum_comm]
  obtain ⟨K,hK,hk⟩ := majorize (s := J) (X := X) (a := u) (fun i p => ‖A i p‖) fun p h => ha p (hJ p h)
  have hL : Low X ⟪i ↦ ∑ p ∈ J i, Block (H i) (v i) p⟫ (1+h-δ) := by
    refine (low_div (x := ofSeq K) (a := h+(1+u-δ)) (hD.trans ?_) hK).mono (by linarith)
    rw [abs_of_nonneg (size_nn _)]
    refine le_trans ?_ (le_abs_self _)
    apply ofSeq_le_ofSeq.mpr
    filter_upwards with i
    rw [mul_sum]
    refine (norm_sum_le _ _).trans <| sum_le_sum fun p h => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hk _ _ h)) (norm_nonneg _)
  apply hL.trans
  rw [abs_of_nonneg (block_nn ..),abs_of_nonneg (block_nn ..)]
  exact ofSeq_le_ofSeq.mpr (hs.mono fun _ h => sum_le_sum_of_subset_of_nonneg h.2 fun _ _ _ => norm_nonneg _)

variable {W : Fam ℝ} {J : ℕ → ℝ → Finset ℕ} {A : ℕ → ℝ → ℕ → ℂ} {v : ℕ → ℝ → ℝ}

lemma dual_absurd {r c K a : ℝ} {d : ℕ} (sc : Scheme d K h a) (h1 : h ≤ 0.4)
    (hδ : δ < 0.1) (hc : c ≤ 1) (hgap : max a (1+(2*δ+1-c)-r) < 2-((d:ℝ)+1)*d*δ)
    (hw : Ord X (num W) r) (hp : Range X P 1) (hsep : Sep X W v c) (hv : Freq X W v (d+2-3*K))
    (hj : ∀ x, x ∈ᵤ W → ∀ᶠ i in 𝓤, Seg (J i (x i)) ∧ J i (x i) ⊆ P i)
    (ha : ∀ x, x ∈ᵤ W → ∀ n, Sz X (N n) 1 → Up X (size fun i => A i (x i) (n i)) u)
    (he : ∀ x, x ∈ᵤ W → ∀ y, y ∈ᵤ W → Up X (ofSeq (seq v x)-ofSeq (seq v y)) 2 →
      ∀ n, Sz X (N n) 1 → ∀ m, Sz X (N m) 1 → Up X (N n-N m) 0.4 →
        Up X (size fun i => A i (x i) (n i)-A i (y i) (m i)) (u-0.1))
    (hl : ∀ x, x ∈ᵤ W → Low X (size fun i => dual (J i (x i)) (v i (x i)) (A i (x i))) (1+u-δ)) :
    False := by
  obtain ⟨H,hh⟩ := pick_N X sc.h0
  have hcluster := cluster_dual (b := 2-h/2) (A := A) (by linarith [sc.h0]) hc hδ hsep hp hj
    (fun x h n hn => ha x h n (hp n hn)) (fun x hx y hy h n hn => he x hx y hy h n (hp n hn) n
      (hp n hn) (by rw [sub_self]; exact Up.zero0 ..)) hl
  have hr : 0 ≤ r := by
    obtain ⟨x,hx⟩ := pick (nonempty_of hw.lo)
    exact (num_low hx).le hw.up
  obtain ⟨e,he',hu⟩ := reciprocal sc hh hw.up hp hv hcluster (by linarith) hgap
  have hlo := total_lo (fun i x => ∑ p ∈ P i, Block (H i) (v i x) p) (b := 1+h-δ) hw.lo (by
    intro x hx
    exact ⟨block_lo (J := seq J x) (A := seq A x) (v := seq v x) hh h1 hδ hp (hj x hx)
      (ha x hx) (fun p hp q hq => he x hx x hx (by rw [sub_self]; exact Up.zero0 ..) q hq p hp) (hl x hx),
      block_nn P H (seq v x)⟩)
  exact (hlo.le hu).not_gt (by linarith)

end Averaged
