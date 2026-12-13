module
public import Averaged.Vinogradov

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged

open GafniTao Topology
/-! Concatenate the reciprocal phase germs in a single application
of the mean-value theorem. There is no regularity requirement away
from the integers in the coefficient-cell estimate. -/
variable {α : Type} [Nonempty α]

lemma enumerate (S : Finset α) : ∃ e : ℕ → α, Set.BijOn e ↑(Icc 1 S.card) (S : Set α) := by
  let e := Finset.equivOfCardEq (s := Icc 1 S.card) (t := S) (by simp)
  let f := fun i => if h : i ∈ Icc 1 S.card then (e ⟨i,h⟩).1 else Classical.arbitrary α
  have hf (i) (h : i ∈ Icc 1 S.card) : f i = (e ⟨i,h⟩).1 := dite_eq_left h
  refine ⟨f,fun i h => by rw [hf i h]; exact (e _).2,?_,?_⟩
  · intro i hi j hj he
    rw [hf i hi,hf j hj] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  · intro y hy
    obtain ⟨⟨x,hx⟩,he⟩ := e.surjective ⟨y,hy⟩
    exact ⟨x,hx,(hf x hx).trans (congrArg Subtype.val he)⟩

def recp (v : ℝ) := fun x : ℝ => v/x
lemma deriv_recp (j : ℕ) (v : ℝ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv j (recp v) t = j.factorial * ((-1)^j * (v / t^(j+1))) := by
  have hd : ContDiffAt ℝ (↑j) (fun x : ℝ => 1 / x) t := by fun_prop (disch := positivity)
  have he := iteratedDerivWithin_one_div j (isOpen_univ (X := ℝ)) (Set.mem_univ t)
  simp only [iteratedDerivWithin_univ] at he
  rw [show recp v = (fun x : ℝ => v*(1/x)) by ext; simp [recp,div_eq_mul_inv],iteratedDeriv_const_mul v hd,he,
    show -1-(j:ℤ) = -(↑(j+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]
  ring

def stitch (v : ℕ → ℝ) (p : ℕ → ℕ) (x : ℝ) : ℝ :=
  let k := (round x).toNat
  recp (v k) (x + (p k - (k:ℝ)))

lemma deriv_stitch (v : ℕ → ℝ) (p : ℕ → ℕ) (i j : ℕ) :
    iteratedDeriv j (stitch v p) i = iteratedDeriv j (recp (v i)) (p i) := by
  have h : stitch v p =ᶠ[𝓝 (i:ℝ)] (fun x => recp (v i) (x + (p i - (i:ℝ)))) := by
    filter_upwards [Ioo_mem_nhds (show (i:ℝ)-1/2 < i by linarith) (show (i:ℝ) < i+1/2 by linarith)] with x hx
    have e : round x = i := round_eq_iff.mpr (by simpa using Set.Ioo_subset_Ico_self hx)
    simp only [stitch,e,Int.toNat_natCast]
  simp only [h.iteratedDeriv_eq,iteratedDeriv_comp_add_const,add_sub_cancel]

lemma ctr_stitch (v : ℕ → ℝ) (p : ℕ → ℕ) (i d Q : ℕ) :
    Ctr d Q (stitch v p) i = Ctr d Q (recp (v i)) (p i) := by
  unfold Ctr; congr 2
  ext1 j; unfold heathBrownCoefficientCenter
  rw [deriv_stitch]

lemma collision_stitch {v : ℕ → ℝ} {p : ℕ → ℕ} {H d L i j : ℕ}
    (hi : 0 < p i) (hj : 0 < p j)
    (h : (i,j) ∈ heathBrownPairCount L (d+1) H (stitch v p)) :
    Collide d H (v i) (v j) (p i) (p j) := by
  intro k hk hk'
  simp only [heathBrownPairCount, mem_filter] at h
  have hm := h.2 k (mem_Icc.mpr ⟨hk,by omega⟩)
  have he (i : ℕ) (h : 0 < p i) : heathBrownDerivativeCoordinate (stitch v p) k i =
      (-1)^k * (v i / (p i:ℝ)^(k+1)) := by
    rw [heathBrownDerivativeCoordinate,deriv_stitch,deriv_recp _ _ (by positivity),
      mul_div_cancel_left₀ _ (by positivity)]
  rw [he i hi,he j hj,← mul_sub,heathBrownDistanceToInteger] at hm
  let x := v i / (p i:ℝ)^(k+1) - v j / (p j:ℝ)^(k+1)
  refine ⟨(-1)^k * round ((-1)^k*x),?_⟩
  push_cast
  have hh : |(-1:ℝ)^k| = 1 := by simp [abs_pow]
  rw [← one_mul |x - _|,← hh,← abs_mul,mul_sub,← mul_assoc,← mul_pow]
  simpa using hm

def agree (W : Finset α) (P : Finset ℕ) (d H : ℕ) (v : α → ℝ) :
    Finset ((α × α) × (ℕ × ℕ)) := by
  classical
  exact ((W ×ˢ W) ×ˢ (P ×ˢ P)).filter fun xy => Collide d H (v xy.1.1) (v xy.1.2) xy.2.1 xy.2.2

lemma concatenate (W : Finset α) (P : Finset ℕ) (d H : ℕ) (v : α → ℝ)
    (hp : ∀ p ∈ P, 0 < p) :
    ∃ f : ℝ → ℝ, (heathBrownPairCount (W ×ˢ P).card (d+1) H f).card ≤ (agree W P d H v).card ∧
      ∀ Q, ∑ i ∈ Icc 1 (W ×ˢ P).card, Ctr d Q f i =
        ∑ u ∈ W, ∑ p ∈ P, Ctr d Q (recp (v u)) p := by
  classical
  obtain ⟨e,hm,hi,hs⟩ := enumerate (W ×ˢ P)
  let f := stitch (fun i => v (e i).1) (fun i => (e i).2)
  refine ⟨f,?_,fun Q => ?_⟩
  · have h (ij) (hij : ij ∈ heathBrownPairCount (W ×ˢ P).card (d+1) H f) :
        ij.1 ∈ Icc 1 (W ×ˢ P).card ∧ ij.2 ∈ Icc 1 (W ×ˢ P).card := by
      simp only [heathBrownPairCount,mem_filter] at hij; exact mem_product.mp hij.1
    refine card_le_card_of_injOn (fun ij => (((e ij.1).1,(e ij.2).1),(e ij.1).2,(e ij.2).2)) ?_ ?_
    · rintro ⟨i,j⟩ hij
      have hu := mem_product.mp (hm (h _ hij).1)
      have hv := mem_product.mp (hm (h _ hij).2)
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hu.1,hv.1⟩,mem_product.mpr ⟨hu.2,hv.2⟩⟩,?_⟩
      exact collision_stitch (v := fun i => v (e i).1) (p := fun i => (e i).2) (hp _ hu.2) (hp _ hv.2) hij
    · intro x hx y hy he
      simp only [Prod.mk.injEq] at he
      exact Prod.ext (hi (h _ hx).1 (h _ hy).1 (Prod.ext he.1.1 he.2.1))
        (hi (h _ hx).2 (h _ hy).2 (Prod.ext he.1.2 he.2.2))
  rw [← sum_product']
  exact sum_nbij e hm hi hs fun _ _ => ctr_stitch _ _ _ _ _

variable {W : Fam α} {P : Fam ℕ} {d : ℕ} {v : ℕ → α → ℝ} {X : Scale} {r h b c : ℝ}

def Range (X : Scale) (P : Fam ℕ) (a : ℝ) := ∀ p, p ∈ᵤ P → Sz X (N p) a

omit [Nonempty α] in
lemma prod_size {β : Type} (W : Fam α) (P : Fam β) :
    num (fun i => W i ×ˢ P i) = num W * num P :=
  seq_eq.mpr (.of_forall fun i => by change ((W i ×ˢ P i).card:ℝ) = (W i).card*((P i).card:ℝ); simp)

omit [Nonempty α] in
lemma img_eq {β : Type} [DecidableEq β] {s : Fam α} {f : ℕ → α → β}
    (hi : ∀ᶠ i in 𝓤, Set.InjOn (f i) ↑(s i)) : num (img s f) = num s :=
  seq_eq.mpr (hi.mono fun _ h => congrArg Nat.cast (card_image_of_injOn h))

lemma nat_count (hb : 0 ≤ b) (hp : ∀ p, p ∈ᵤ P → ∀ q, q ∈ᵤ P → Up X (N p-N q) b) :
    Up X (num P) b := by
  let f := fun (_ : ℕ) (p : ℕ) => (p:ℤ)
  rw [←img_eq (f := f) (.of_forall fun _ => Nat.cast_injective.injOn)]
  refine int_img _ hb fun p h q h' => ?_
  simpa [f] using hp p h q h'

lemma Range.count (hp : Range X P b) (hb : 0 ≤ b) : Up X (num P) b :=
  nat_count hb fun p h q h' => (hp p h).up.sub (hp q h').up

lemma Range.positive (hp : Range X P b) : ∀ᶠ i in 𝓤, ∀ p ∈ P i, 0 < p :=
  forall_mem fun p h => N_pos.mp (hp p h).pos

lemma stitched {Q H : ℕ → ℕ} (hd : 2 ≤ d) (h0 : 0 < h) (hh : Sz X (N H) h)
    (hq : ∀ᶠ i in 𝓤, Q i ∈ Icc 1 (H i)) (hw : Up X (num W) r) (hp : Range X P 1)
    (hc : Up X (num fun i => agree (W i) (P i) d (H i) (v i)) c)
    (ha : r+1+h+(c-2*(r+1))/(2*crit d) ≤ b) (hb : 2*h ≤ b) :
    Up X ⟪i ↦ ∑ u ∈ W i, ∑ p ∈ P i, Ctr d (Q i) (recp (v i u)) p⟫ b := by
  obtain ⟨f,hf⟩ := pick (hp.positive.mono fun i h => concatenate (W i) _ d (H i) (v i) h)
  have hl := hw.mul (hp.count zero_le_one)
  rw [←prod_size] at hl
  refine (center_up (f := f) (c := c) hd h0 hh hq hl ?_ ha hb).trans ?_
  · exact hc.pos (num_nn _) (ofSeq_le_ofSeq.mpr <| hf.mono fun _ h => Nat.cast_le.mpr h.1)
  · exact le_of_eq (congrArg abs (seq_eq.mpr (hf.mono fun i h => (h.2 (Q i)).symm)))
end Averaged
