module
public import Averaged.Regular

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged

/-! For equal slopes, dilating the second coordinate brings the two
reciprocal phases into exact agreement. This avoids a loss from nearly
parallel curves, even if the two height parameters coincide. -/
variable {X : Scale} {d : ℕ} {K h c e l : ℝ} {z w j u : ℝ*} {x y : Track} {f : Label} {s : Fam Point}

lemma root_ratio {a : ℝ} (hz : Sz X z a) (hw : Sz X w a) (hd : 0 < d) :
    ∃ u : ℝ*, Sz X u 0 ∧ u^d*z = w := by
  obtain ⟨u,hu,he⟩ := ((hw.div hz).eq (sub_self _)).root hd
  exact ⟨u,hu,(congrArg (· * z) he).trans (div_mul_cancel₀ _ hz.ne)⟩
lemma Sz.unit (hu : Sz X u 0) {a : ℝ} {x : ℝ*} (hx : Sz X x a) : Sz X (u*x) a :=
  (hu.mul hx).eq (zero_add _)

lemma R_dilate {x : ℝ*} (he : u^d*z = w) (hu : u ≠ 0) : R d w (u*x) = R d z x := by
  rw [← he,R,R,mul_pow]; exact mul_div_mul_left _ _ (pow_ne_zero _ hu)
lemma R_dilate' {x : ℝ*} (he : u^(d+1)*z = w) (hu : u ≠ 0) :
    R d w (u*x) = u*R d z x := by
  have h : u^d*(u*z) = w := by rw [← he,pow_succ,mul_assoc]
  rw [R_dilate h hu,R,R,mul_div_assoc]
lemma D_dilate {x : ℝ*} (he : u^(d+1)*z = w) (hu : u ≠ 0) : D d w (u*x) = D d z x := by
  unfold D; rw [R_dilate he hu]

def dr (u : ℝ*) (x : Track) := m x-u*n x
lemma dr_seq (u : ℝ*) : ∃ g : ℕ → Point → ℝ, ∀ x, dr u x = ofSeq (seq g x) := by
  obtain ⟨u,rfl⟩ := ofSeq_surjective u
  exact ⟨fun i p => (p.2:ℝ)-u i*p.1,fun _ => rfl⟩
lemma gap_dr (u : ℝ*) (x : Track) : val gap x = (1-u)*n x-dr u x := by
  rw [gap_eq]; unfold dr; ring

lemma Hit.dr_bound (hx : Hit X d K h z w 0 f x) (hs : Source X d K h z w)
    (hu : Sz X u 0) (he : u^(d+1)*z = w) : Up X (dr u x) h := by
  have hr : Up X (D d w (u*n x) - D d w (m x)) (h-3*K) := by
    rw [D_dilate he hu.ne]; simpa [E] using hx.near
  exact (invD hs.w0 (hu.unit hx.hn) hx.hm hr.flip hs.d0).mono (by linarith)

private lemma expansion (hs : Source X d K h z w) (hl : h ≤ 1)
    (hu : Sz X u 0) (he : u^(d+1)*z = w) (hx : Hit X d K h z w 0 f x) :
    Up X (F d z w 0 x-((1-u)*R d z (n x)-D d z (n x)*dr u x)) (2*h-3*K) := by
  have ht := (taylor2 hs.w0 (hu.unit hx.hn) hx.hm (hx.dr_bound hs hu he) hl hs.d0).mono
    (show d+2-3*K-d-2+2*h ≤ 2*h-3*K by linarith)
  rw [R_dilate' he hu.ne,D_dilate he hu.ne] at ht
  convert ht.neg using 1; unfold F dr; ring

private lemma parallel_close (hs : Source X d K h z w) (hu : Sz X u 0) (he : u^(d+1)*z = w)
    (hx : Hit X d K h z w 0 f x) (hy : Hit X d K h z w 0 f y)
    (hl : l ≤ 1) (hh : h ≤ 1) (hl2 : c+2*l ≤ 2*K) (hl3 : e+l ≤ 2*K)
    (hc : Up X (1-u) c) (ex : Up X (dr u x) e) (ey : Up X (dr u y) e)
    (hn : Up X (n y-n x) l) : Up X (val gap y-val gap x) (max e (c+l)) ∧
      Up X (chord d z w 0 x y) (-K) := by
  constructor
  · convert ((ey.sub ex).neg.plus (hc.mul hn)) using 1
    rw [gap_dr u,gap_dr u]; ring
  have h1 := hc.mul_mono (taylor2 hs.z0 hx.hn hy.hn hn hl hs.d0)
    (show c+(d+2-3*K-d-2+2*l) ≤ -K by linarith)
  have h2 := ey.mul_mono (diffD hs.z0 hx.hn hy.hn hn hs.d0)
    (show e+(d+2-3*K-d-2+l) ≤ -K by linarith)
  have h3 := ((expansion hs hh hu he hy).sub (expansion hs hh hu he hx)).mono
    (show 2*h-3*K ≤ -K by linarith [hs.hK])
  convert (h1.sub h2).add h3 using 1; unfold chord; rw [gap_dr u,gap_dr u]; ring

private lemma parallel_tight (hs : Source X d K h z w) (hu : Sz X u 0) (he : u^(d+1)*z = w)
    (hx : Hit X d K h z w 0 f x) (hy : Hit X d K h z w 0 f y)
    (hl : l < 1) (hh : h < 1/2) (hc : -1 ≤ c) (hu' : Up X (1-u) c)
    (hu0 : -1 < c → Low X (1-u) c)
    (ex : Up X (dr u x) e) (ey : Up X (dr u y) e) (ex' : h+c/2 < e → Low X (dr u x) e)
    (sg : |dr u x| ≤ |dr u x + dr u y|)
    (hn : Up X (n y-n x) l) (hg : val gap y = val gap x) (hi : val f y = val f x) :
    Up X (n y-n x) (2*h-e) := by
  have hΔ : (1-u)*(n y-n x) = dr u y-dr u x := by
    rw [gap_dr u,gap_dr u] at hg
    linear_combination hg
  have hΔ' : Up X ((n y-n x)*(1-u)) e := by rw [mul_comm,hΔ]; exact ey.sub ex
  rcases le_or_gt e (h+c/2) with h₀|h₀
  · have hlow : Low X (1-u) c := by
      rcases hc.eq_or_lt with rfl|hc'
      · have ht := (hu'.mul hx.hn.up).sub (ex.mono (by linarith : e ≤ -1+1))
        rw [← gap_dr,gap_eq] at ht
        have hg : Ord X (n x-m x) 0 := ⟨ht.mono (by norm_num),hx.sep⟩
        have h := hg.add ex (by linarith)
        rw [show n x-m x+dr u x = (1-u)*n x by unfold dr; ring] at h
        have h' := h.div hx.hn.toOrd
        rw [mul_div_cancel_right₀ _ hx.hn.ne] at h'
        exact h'.lo.mono (by norm_num)
      exact hu0 hc'
    exact (hΔ'.of_mul hlow).mono (by linarith)
  by_contra hf
  obtain ⟨a,ha,hn₀⟩ := not_up hf
  obtain ⟨r,hr,hr',hn'⟩ := Ord.exists_between hn₀ hn
  have hd := hΔ'
  rw [mul_comm] at hd
  have hu'' := hd.of_mul hn'.lo
  have ht := hu''.mul (trapezoid hs.z0 hx.hn hy.hn hn'.up (by linarith) hs.d0)
  have h1 := (expansion hs (by linarith) hu he hy).sub (expansion hs (by linarith) hu he hx)
  have hv : Up X ((D d z (n y)-D d z (n x))*(dr u x+dr u y)/2)
      (max (2*h-3*K) (e-r+(d+2-3*K-d-3+3*r))) := by
    convert (h1.sub (hx.diff hy hi.symm)).plus ht using 1
    rw [show dr u y = dr u x+(1-u)*(n y-n x) by rw [hΔ]; ring]; ring
  have hv' := (hv.of_div (X.k (show (2:ℝ) ≠ 0 by norm_num))).of_mul ((ex' h₀).trans sg)
  have hbd := hn'.lo.le (invD hs.z0 hx.hn hy.hn hv' hs.d0)
  exact hbd.not_gt (by rcases max_choice (2*h-3*K) (e-r+(d+2-3*K-d-3+3*r)) with h|h <;> rw [h] <;> linarith)

lemma parallel (hs : Source X d K h z w) (hk : 2*K < 1)
    (hit : ∀ x, x ∈ᵤ s → Hit X d K h z w 0 f x) : Up X (num s) (1+h-K) := by
  obtain ⟨u,hu,he⟩ := root_ratio hs.z0 hs.w0 (Nat.succ_pos d)
  have hs0 : ∃ c, -1 ≤ c ∧ c ≤ 0 ∧ Up X (1-u) c ∧ (-1 < c → Low X (1-u) c) := by
    by_cases h : Up X (1-u) (-1)
    · exact ⟨_,le_rfl,by norm_num,h,fun he => (lt_irrefl _ he).elim⟩
    obtain ⟨r,hr,hl⟩ := not_up h
    obtain ⟨c,hc,hc',ho⟩ := Ord.exists_between hl ((Ord.one X).up.sub hu.up)
    exact ⟨_,hr.le.trans hc,hc',ho.up,fun _ => ho.lo⟩
  obtain ⟨c,hc,hc',hcu,hcl⟩ := hs0
  obtain ⟨g,hg⟩ := dr_seq u
  have hK := hs.hK
  have hp := hs.h0
  refine selectMax (a := h+c/2) (b := h) g (by linarith)
    (fun x hx => by rw [← show dr u x = ⟪i ↦ g i (x i)⟫ from hg _]; exact (hit x hx).dr_bound hs hu he) ?_
  intro t ht e ha ha' h1 h2
  let l := K+h-e
  have hl : l < 1 := by dsimp [l]; linarith
  have h1' (x) (hx : x ∈ᵤ t) : Up X (dr u x) e := by rw [hg]; exact h1 x hx
  have h2' (x) (hx : x ∈ᵤ t) (h : h+c/2 < e) : Low X (dr u x) e := by rw [hg]; exact h2 h x hx
  refine sign_cases g _ hg ?_
  intro t' ht' hsg
  have hu' := sub_tr ht' ht
  rw [show 1+h-K = 1-l+(2*h-e) by unfold l; ring]
  refine cells (l := l) (b := max e (c+l)) (e := e) hs hk hl.le ?_ ?_ (by linarith)
    (fun x hx => hit x (mem_of hx hu')) ?_ ?_
  · rcases max_choice e (c+l) with h|h <;> rw [h] <;> unfold l <;> linarith
  · apply max_le <;> linarith [show l = K+h-e from rfl]
  · intro x hx y hy
    exact parallel_close hs hu he (hit x (mem_of hx hu')) (hit y (mem_of hy hu')) hl.le (by linarith)
      (by dsimp [l]; linarith) (by dsimp [l]; linarith) hcu (h1' x (mem_of hx ht')) (h1' y (mem_of hy ht'))
  · intro x hx y hy
    exact parallel_tight hs hu he (hit x (mem_of hx hu')) (hit y (mem_of hy hu')) hl (by linarith)
      hc hcu hcl (h1' x (mem_of hx ht')) (h1' y (mem_of hy ht'))
      (h2' x (mem_of hx ht')) (hsg x hx y hy)

end Averaged
