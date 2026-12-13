module
public import Averaged.Amplitude
public import MathCollab.Density.Stronger.Atkinson.FiniteWeightedGram

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged
/-! An elementary discrete transformation for the original short sum.
The costs at the two ends are exceptional, not per stationary point. -/

def sector (t s : ℝ) (M L p : ℕ) := {n ∈ Icc M L | key t s n = p}
def arc (t s : ℝ) (M L : ℕ) := Icc (key t s L) (key t s M)
def source (t s : ℝ) (M L : ℕ) := ∑ n ∈ Icc M L, atom t s M n
def dual (J : Finset ℕ) (v : ℝ) (A : ℕ → ℂ) := ∑ p ∈ J, A p * wave (v / p)

def rest (t s : ℝ) (M L B p : ℕ) :=
  (∑ n ∈ sector t s M L p, atom t s M n) - amp t s M B p * wave (freq t s / p)

lemma partition {t s : ℝ} {M : ℕ} (L B : ℕ) (ht : 0 < step t s) (hm : 0 < M) :
    ∑ p ∈ arc t s M L, rest t s M L B p =
      source t s M L - dual (arc t s M L) (freq t s) (amp t s M B) := by
  unfold rest; rw [sum_sub_distrib]
  unfold source dual sector
  have h (n) (hn : n ∈ Icc M L) : key t s n ∈ arc t s M L := by
    obtain ⟨h,h'⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨key_anti ht (hm.trans_le h) h',key_anti ht hm h⟩
  rw [sum_fiberwise_of_maps_to h]

lemma seg_sector {t s : ℝ} {M : ℕ} (L p : ℕ) (ht : 0 < step t s) (hm : 0 < M) :
    Seg (sector t s M L p) := by
  refine (seg_Icc M L).filter ?_
  intro x y z hx hy hxz hzy h1 h2
  have h := hm.trans_le (mem_Icc.mp hx).1
  exact le_antisymm ((key_anti ht h hxz).trans_eq h1) (h2.symm.trans_le (key_anti ht (h.trans_le hxz) hzy))

variable {X : Scale} {u y a : ℝ} {t s : ℕ → ℝ} {M L p B : ℕ → ℕ}

lemma interval_range (hx : Sz X (N M) a) (hy : Sz X (N L) a) : Range X (fun i => Icc (M i) (L i)) a :=
  fun _ h => hx.between hy (N_order.mpr (h.mono fun _ h => (mem_Icc.mp h).1))
    (N_order.mpr (h.mono fun _ h => (mem_Icc.mp h).2))

lemma Scene.arc_range (S : Scene X y u t s) (hm : Sz X (N M) (2*u+1)) (hl : Sz X (N L) (2*u+1)) :
    Range X (fun i => arc (t i) (s i) (M i) (L i)) 1 := interval_range (S.idx_size hl) (S.idx_size hm)

lemma Scene.rest_up (S : Scene X y u t s) (hM : Sz X (N M) (2*u+1)) (hL : Sz X (N L) (2*u+1))
    (hb : Sz X (N B) (u+0.11)) (hp : Sz X (N p) 1) :
    Up X (size fun i => rest (t i) (s i) (M i) (L i) (B i) (p i)) u ∧
    ((∀ᶠ i in 𝓤, key (t i) (s i) (L i) < p i ∧ p i < key (t i) (s i) (M i)) →
      Up X (size fun i => rest (t i) (s i) (M i) (L i) (B i) (p i)) (u-0.11)) := by
  let J := fun i => sector (t i) (s i) (M i) (L i) (p i)
  have hs : ∀ᶠ i in 𝓤, Seg (J i) := (S.gap.evt.and (N_pos.mp hM.pos)).mono fun i h => seg_sector _ _ h.1 h.2
  have hj : Range X J (2*u+1) := fun n hn => interval_range hM hL _ (hn.mono fun _ h => (mem_filter.mp h).1)
  have he : ∀ᶠ i in 𝓤, ∀ n ∈ J i, key (t i) (s i) n = p i := .of_forall fun _ _ h => (mem_filter.mp h).2
  let m := fun i => (M i:ℝ)
  constructor
  · exact (S.cell_bound hp m hs hj he).csub
      (((S.amp_up hp m hb).cmul (wave0 X _)).mono (by linarith))
  intro hint
  have h0 : 0 < u+0.11 := by linarith [S.u0]
  have h1 : u+0.11 < 2*u := by linarith [S.u0]
  have hi := S.outside hp m hb h0 h1 hs hj he
  have hout := forall_mem (s := band B (ctrSeq t s p)) (p := fun i n => key (t i) (s i) n = p i)
    fun _ hn => S.in_band hp hb h0 h1 hn
  have hr := band_range (S.center hp) hb h0 (by linarith)
  have hsub : band B (ctrSeq t s p) ⊆ᵤ J := by
    filter_upwards [hr.positive,hout,hint,S.gap.evt,N_pos.mp hL.pos] with i h hi' hlt hg hl
    intro n hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,hi' n hn⟩
    · exact le_of_not_gt fun h' => hlt.2.not_ge ((key_anti hg (h n hn) h'.le).trans_eq (hi' n hn))
    exact le_of_not_gt fun h' => hlt.1.not_ge ((hi' n hn).symm.trans_le (key_anti hg hl h'.le))
  apply (hi.mono (by linarith : 2*u-(u+0.11) ≤ u-0.11)).congr_c
  filter_upwards [hsub,S.gap.evt,N_pos.mp hp.pos] with i h hg hp
  rw [rest,amp_mul _ _ hg hp,sub_eq_iff_eq_add]; exact (sum_sdiff h).symm

lemma Scene.transform (S : Scene X y u t s) (hm : Sz X (N M) (2*u+1)) (hl : Sz X (N L) (2*u+1))
    (hb : Sz X (N B) (u+0.11)) :
    Up X (size fun i => source (t i) (s i) (M i) (L i) -
      dual (arc (t i) (s i) (M i) (L i)) (freq (t i) (s i)) (amp (t i) (s i) (M i) (B i))) (1+u-0.1) := by
  let f := fun i => rest (t i) (s i) (M i) (L i) (B i)
  let J := fun i => arc (t i) (s i) (M i) (L i)
  have hr : Range X J 1 := S.arc_range hm hl
  have ht : Up X (size fun i => ∑ p ∈ J i, f i p) (1+u-0.1) := by
    let q := fun i p => p = key (t i) (s i) (L i) ∨ p = key (t i) (s i) (M i)
    refine csplit f q ?_ ?_
    · have h : Up X (num fun i => (J i).filter (q i)) 0 := by
        refine (X.const 2).pos (num_nn _) ?_
        apply (ofSeq_le_ofSeq (g := fun _ => (2:ℝ))).mpr
        filter_upwards with i
        have h : (J i).filter (q i) ⊆ {key (t i) (s i) (L i),key (t i) (s i) (M i)} := by simp [subset_iff,q]
        exact_mod_cast (card_le_card h).trans (card_le_two ..)
      refine (csum f h (b := u) fun p hp => (S.rest_up hm hl hb (hr p ?_)).1).mono (by linarith)
      exact hp.mono fun _ h => (mem_filter.mp h).1
    let I := fun i => (J i).filter fun p => ¬ q i p
    have hI : I ⊆ᵤ J := .of_forall fun _ => filter_subset ..
    refine (csum f ((hr.count zero_le_one).pos (num_nn I) (num_le hI)) (b := u-0.11) ?_).mono (by linarith)
    intro p hp
    refine (S.rest_up hm hl hb (hr p (mem_of hp hI))).2 (hp.mono fun i h => ?_)
    simp only [I,J,arc,mem_filter,mem_Icc,q] at h;omega
  exact ht.congr_c ((S.gap.evt.and (N_pos.mp hm.pos)).mono fun i h => (partition _ _ h.1 h.2).symm)

end Averaged
