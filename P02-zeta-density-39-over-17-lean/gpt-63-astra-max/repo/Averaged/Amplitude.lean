module
public import Averaged.Window

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged

open Real

/-! The short stationary sums are the amplitudes of a discrete B transform.
Translate their integer windows to match the indices. The large linear
terms cancel *before* we estimate the variation. -/

def quad (p c x : ℝ) := p/(√x+√c)^2 * (x-c)^2
def twist (t s M : ℝ) (p n : ℕ) := corr t s M n - quad p (cen t s p) n
def amp (t s M : ℝ) (B p : ℕ) := ∑ n ∈ win B (cen t s p), wave (twist t s M p n)

lemma twist_eq {t s : ℝ} (M : ℝ) {p n : ℕ} (h : 0 < step t s) (hp : 0 < p) :
    twist t s M p n = phase t s M n - freq t s / (p:ℝ) - p*n := by
  have hp' : 0 < (p:ℝ) := by positivity
  have hc : 0 < cen t s p := by unfold cen freq;positivity
  have he : quad p (cen t s p) n =
      p*(√(n:ℝ)-√(cen t s p))^2 := by
    unfold quad
    have eq : (n:ℝ)-cen t s p = (√(n:ℝ)+√(cen t s p))*(√(n:ℝ)-√(cen t s p)) := by
      rw [←sq_sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt hc.le]
    rw [eq,mul_pow];field_simp
  have he' : √(cen t s p) = step t s / p := by
    rw [cen,freq,Real.sqrt_div (by positivity),Real.sqrt_sq h.le,Real.sqrt_sq hp'.le]
  rw [twist,he,he']
  unfold corr phase remT freq
  field_simp
  nlinarith [congrArg (fun z : ℝ => z*(p:ℝ)^2) (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n))]

lemma amp_mul {t s : ℝ} (M : ℝ) {p : ℕ} (B : ℕ) (h : 0 < step t s) (hp : 0 < p) :
    amp t s M B p * wave (freq t s / p) = ∑ n ∈ win B (cen t s p), atom t s M n := by
  unfold amp;rw [sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [twist_eq M h hp,←show (↑((p:ℤ)*(n:ℤ)):ℝ) = (p:ℝ)*n by push_cast;rfl,wave_int,← wave_add,sub_add_cancel]
  rfl

variable {X : Scale} {u y a b : ℝ} {t s t' s' M x z c d : ℕ → ℝ} {p q j B : ℕ → ℕ}

lemma Scene.amp_up (S : Scene X y u t s) (hp : Sz X (N p) 1) (M : ℕ → ℝ)
    (hb : Sz X (N B) (u+0.11)) : Up X (size fun i => amp (t i) (s i) (M i) (B i) (p i)) u := by
  have h0 : 0 < u+0.11 := by linarith [S.u0]
  have h1 : u+0.11 < 2*u := by linarith [S.u0]
  have hu := S.cell_bound hp M (J := band B (ctrSeq t s p)) (.of_forall fun _ => seg_Icc ..)
    (band_range (S.center hp) hb h0 (by linarith)) (forall_mem fun _ hn => S.in_band hp hb h0 h1 hn)
  apply hu.congr_size
  filter_upwards [S.gap.evt,N_pos.mp hp.pos] with i hi hp
  unfold band ctrSeq
  rw [← amp_mul (M i) _ hi hp,norm_mul,norm_wave,mul_one]

lemma div_change {v w x z : ℝ*} {a b l m r : ℝ}
    (hv : Up X v a) (hx : Sz X x b) (hz : Sz X z b)
    (h : Up X (v-w) l) (h' : Up X (x-z) m)
    (h1 : a+m-(b+b) ≤ r) (h2 : b+l-(b+b) ≤ r) :
    Up X (v/x-w/z) r := by
  rw [div_sub_div _ _ hx.ne hz.ne,show v*z-x*w = v*(z-x)+x*(v-w) by ring,add_div]
  exact ((hv.mul h'.flip).div_mono (hx.mul hz).lo h1).add ((hx.up.mul h).div_mono (hx.mul hz).lo h2)
lemma square_change {x z : ℝ*} (hx : Up X x a) (hz : Up X z a) (hd : Up X (x-z) b) :
    Up X (x^2-z^2) (a+b) := by rw [sq_sub_sq]; exact (hx.add hz).mul hd

lemma Scene.center_change (S : Scene X y u t s) (_T : Scene X y u t' s')
    (hd : Up X (⟪i ↦ freq (t i) (s i)⟫-⟪i ↦ freq (t' i) (s' i)⟫) 2)
    (hp : Sz X (N p) 1) (hq : Sz X (N q) 1) (hpq : Up X (N p-N q) 0.4) :
    Up X (ofSeq (ctrSeq t s p)-ofSeq (ctrSeq t' s' q)) (2*u+0.4) :=
  div_change S.vscale.up (hp.pow 2) (hq.pow 2) hd (square_change hp.up hq.up hpq)
    (by push_cast;linarith) (by push_cast;linarith [S.u0])

lemma quad_change (hu : 0.4 < u) (hp : Sz X (N p) 1) (hq : Sz X (N q) 1) (hpq : Up X (N p-N q) 0.4)
    (hc : Sz X (ofSeq c) (2*u+1)) (hd : Sz X (ofSeq d) (2*u+1))
    (hcd : Up X (ofSeq c-ofSeq d) (2*u+0.4))
    (hx : Up X (ofSeq x-ofSeq c) (u+0.11)) (hz : Up X (ofSeq z-ofSeq d) (u+0.11))
    (h : Up X (ofSeq x-ofSeq c-(ofSeq z-ofSeq d)) 0) :
    Up X (⟪i ↦ quad (p i) (c i) (x i)⟫ - ⟪i ↦ quad (q i) (d i) (z i)⟫) (-0.25) := by
  have h1 := hc.close hx (by linarith)
  have h2 := hd.close hz (by linarith)
  have he : Up X (ofSeq x-ofSeq z) (2*u+0.4) := by
    have hh := (h.mono (by linarith : 0 ≤ 2*u+0.4)).add hcd
    convert hh using 1;ring
  have hA := (h1.sqrt.sum hc.sqrt)
  have hB := (h2.sqrt.sum hd.sqrt)
  have hd' := (he.sqrt h1 h2).add (hcd.sqrt hc hd)
  rw [show ∀ a b c d : ℝ*, a-b+(c-d) = a+c-(b+d) from fun _ _ _ _ => by ring] at hd'
  have hj := square_change hA.up hB.up hd'
  have h3 := div_change (r := -2*u-0.6) hp.up (hA.pow 2) (hB.pow 2) hpq hj
    (by push_cast;linarith) (by push_cast;linarith)
  have h4 := ((hq.div (hB.pow 2)).up.mul (square_change hx hz h)).mono (b := -0.25)
    (by push_cast;linarith)
  have h5 := (h3.mul (hx.pow 2)).mono (b := -0.25) (by push_cast;linarith)
  refine (h5.add h4).trans (le_of_eq (congrArg abs ?_))
  exact seq_eq.mpr (.of_forall fun i => by
    change quad _ _ _ - quad _ _ _ =
      (p i / (√(x i)+√(c i))^2 - q i / (√(z i)+√(d i))^2)*(x i-c i)^2 +
      q i / (√(z i)+√(d i))^2 * ((x i-c i)^2-(z i-d i)^2)
    unfold quad;ring)

abbrev Slide (B : ℕ) := range (2*B+1)
def shift (c : ℝ) (B j : ℕ) := ⌊c⌋₊-B+j
lemma shift_mem {c : ℝ} {B j : ℕ} (hc : B ≤ ⌊c⌋₊) (hj : j ∈ Slide B) :
    shift c B j ∈ win B c := by rw [mem_range] at hj;rw [win,mem_Icc,shift];omega
lemma slide {c : ℝ} {B : ℕ} (hc : B ≤ ⌊c⌋₊) (f : ℕ → ℂ) :
    ∑ n ∈ win B c, f n = ∑ j ∈ Slide B, f (shift c B j) := by
  rw [win,show ⌊c⌋₊+B = (⌊c⌋₊-B)+2*B by omega,sum_seg];rfl

lemma Sz.enough (hc : Sz X (ofSeq c) (2*u+1)) (hb : Sz X (N B) (u+0.11)) (hu : 0.4 < u) :
    ∀ᶠ i in 𝓤, B i ≤ ⌊c i⌋₊ := N_order.mp (hb.lt (hc.floor (by linarith)) (by linarith)).le

lemma shift_near (hc : Sz X (ofSeq c) (2*u+1)) (hb : Sz X (N B) (u+0.11)) (hu : 0.4 < u)
    (hj : j ∈ᵤ fun i => Slide (B i)) :
    Up X (N (fun i => shift (c i) (B i) (j i)) - ofSeq c) (u+0.11) :=
  band_near hc hb (by linarith) (((hc.enough hb hu).and hj).mono fun _ h => shift_mem h.1 h.2)

lemma shift_diff (hc : Sz X (ofSeq c) (2*u+1)) (hd : Sz X (ofSeq d) (2*u+1))
    (hb : Sz X (N B) (u+0.11)) (hu : 0.4 < u) (j : ℕ → ℕ) :
    Up X (N (fun i => shift (c i) (B i) (j i)) - ofSeq c -
      (N (fun i => shift (d i) (B i) (j i)) - ofSeq d)) 0 := by
  refine ((nat_floor_est hc.pos).sub (nat_floor_est hd.pos)).trans (le_of_eq (congrArg abs ?_))
  apply seq_eq.mpr
  filter_upwards [hc.enough hb hu,hd.enough hb hu] with i hi hi'
  change (shift (c i) (B i) (j i):ℝ) - c i - ((shift (d i) (B i) (j i):ℝ) - d i) =
    (⌊c i⌋₊:ℝ) - c i - ((⌊d i⌋₊:ℝ) - d i)
  simp only [shift,Nat.cast_add,Nat.cast_sub hi,Nat.cast_sub hi']; ring

lemma Scene.amp_slow (S : Scene X y u t s) (T : Scene X y u t' s')
    (h : t = t' ∨ s = s') (hd : Up X (⟪i ↦ freq (t i) (s i)⟫-⟪i ↦ freq (t' i) (s' i)⟫) 2)
    (hM : Sz X (ofSeq M) (2*u+1)) (hp : Sz X (N p) 1) (hq : Sz X (N q) 1)
    (hpq : Up X (N p-N q) 0.4) (hb : Sz X (N B) (u+0.11)) :
    Up X (size fun i => amp (t i) (s i) (M i) (B i) (p i) - amp (t' i) (s' i) (M i) (B i) (q i)) (u-0.1) := by
  have hc := S.center hp
  have hd' := T.center hq
  have hcd := S.center_change T hd hp hq hpq
  have hl : Up X (num fun i => Slide (B i)) (u+0.11) := by
    have hh := (hb.up.const_mul 2).add ((Ord.one X).up.mono (by linarith [S.u0] : 0 ≤ u+0.11))
    apply hh.pos (num_nn _)
    refine ofSeq_le_ofSeq.mpr (.of_forall fun i => ?_)
    change ((Slide (B i)).card:ℝ) ≤ 2*(B i:ℝ)+1
    simp [Slide]
  let term (t s : ℕ → ℝ) (p : ℕ → ℕ) (i j : ℕ) :=
    twist (t i) (s i) (M i) (p i) (shift (ctrSeq t s p i) (B i) j)
  have ht (j) (hj : j ∈ᵤ fun i => Slide (B i)) :
      Up X (ofSeq (seq (term t s p) j)-ofSeq (seq (term t' s' q) j)) (-0.25) := by
    have hx := shift_near hc hb S.u0 hj
    have hz := shift_near hd' hb S.u0 hj
    have hh := shift_diff hc hd' hb S.u0 j
    have hn := S.corr_close T h hd hM (hc.close hx (by linarith [S.u0]))
      (hd'.close hz (by linarith [S.u0])) (by
        have e := (hh.mono (by linarith [S.u0] : 0 ≤ 2*u+0.4)).add hcd
        convert e using 1;ring)
    have hq' := quad_change S.u0 hp hq hpq hc hd' hcd hx hz hh
    refine ((hn.mono (by norm_num : (-0.4:ℝ) ≤ -0.25)).sub hq').trans (le_of_eq (congrArg abs ?_))
    apply seq_eq.mpr
    filter_upwards with i
    exact sub_sub_sub_comm ..
  have hu := csum (fun i j => wave (term t s p i j)-wave (term t' s' q i j)) hl fun j hj => (ht j hj).wave
  apply (hu.mono (by linarith : u+0.11+-0.25 ≤ u-0.1)).congr_c
  filter_upwards [hc.enough hb S.u0, hd'.enough hb S.u0] with i hi hi'
  unfold ctrSeq at hi hi'; unfold amp;rw [slide hi,slide hi',sum_sub_distrib];rfl

end Averaged
