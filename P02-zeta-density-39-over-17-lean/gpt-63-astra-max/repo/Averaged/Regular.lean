module
public import Averaged.Paired

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged

/-! Spacing on charts with non-vanishing curvature difference. -/
variable {X : Scale} {d : ℕ} {K h c e l : ℝ} {z w j : ℝ*} {x y : Track} {f : Label} {s : Fam Point}

lemma gap_diff (x y : Track) : val gap y-val gap x = n y-n x-(m y-m x) := by rw [gap_eq,gap_eq]; ring
lemma same_gap (h : val gap y = val gap x) : m y-m x = n y-n x :=
  (sub_eq_zero.mp ((gap_diff x y).symm.trans (sub_eq_zero.mpr h))).symm

private lemma move (hs : Source X d K h z w) (hx : Hit X d K h z w j f x)
    (hy : Hit X d K h z w j f y) (hl : e ≤ l) (hl' : 2*l ≤ 1) (he : 0 ≤ e)
    (ex : Up X (E d z w j x) (e-3*K)) (ey : Up X (E d z w j y) (e-3*K))
    (hn : Up X (n y-n x) l) : Up X (m y-m x) l ∧
      Up X (C d z w x*(n y-n x)+B d w (m x)*(val gap y-val gap x)) (e-3*K) := by
  have ht := (diffD hs.z0 hx.hn hy.hn hn hs.d0).mono (show d+2-3*K-d-2+l ≤ l-3*K by linarith)
  have ht' : Up X (D d w (m y)-D d w (m x)) (l-3*K) := by
    convert ht.sub ((ey.sub ex).mono (by linarith)) using 1
    unfold E; ring
  have hm := (invD hs.w0 hx.hm hy.hm ht' hs.d0).mono (show l-3*K-(d+2-3*K-d-2) ≤ l by linarith)
  refine ⟨hm,?_⟩
  have hr := ((taylorD hs.z0 hx.hn hy.hn hn (by linarith) hs.d0).sub
    (taylorD hs.w0 hx.hm hy.hm hm (by linarith) hs.d0)).mono
    (show d+2-3*K-d-3+2*l ≤ e-3*K by linarith)
  convert ((ey.sub ex).sub hr).half using 1
  rw [gap_diff]; unfold E C; ring

private lemma regular_close (hs : Source X d K h z w) (hx : Hit X d K h z w j f x)
    (hy : Hit X d K h z w j f y) (hl : e ≤ l) (hl' : 2*l ≤ 1) (he : 0 ≤ e)
    (hl2 : c+2*l ≤ 2*K) (hl3 : e+l ≤ 2*K)
    (cv : Up X (C d z w x) (c-3*K))
    (ex : Up X (E d z w j x) (e-3*K)) (ey : Up X (E d z w j y) (e-3*K))
    (hn : Up X (n y-n x) l) : Up X (val gap y-val gap x) (max e (c+l)) ∧
      Up X (chord d z w j x y) (-K) := by
  obtain ⟨hm,ht⟩ := move hs hx hy hl hl' he ex ey hn
  have ht' := ht.minus (cv.mul hn)
  rw [add_sub_cancel_left,mul_comm] at ht'
  have hB := hs.w0.B hx.hm hs.d0
  have hg := (ht'.of_mul hB.lo).mono
    (show max (e-3*K) (c-3*K+l) - (d+2-3*K-d-2) ≤ max e (c+l) by
      rw [sub_le_iff_le_add]; apply max_le <;> linarith [le_max_left e (c+l),le_max_right e (c+l)])
  refine ⟨hg,?_⟩
  have hr := ((taylor3 hs.z0 hx.hn hy.hn hn d).sub (taylor3 hs.w0 hx.hm hy.hm hm d)).mono
    (show d+2-3*K-d-3+3*l ≤ -K by linarith)
  have hm' := (hB.up.mul hg).mul_mono (hn.add hm)
    (show d+2-3*K-d-2+max e (c+l)+l ≤ -K by
      rcases max_choice e (c+l) with h|h <;> rw [h] <;> linarith)
  have he' := ex.mul_mono hm (show e-3*K+l ≤ -K by linarith)
  have hc := cv.mul_mono (hn.pow 2) (show c-3*K+↑(2:ℕ)*l ≤ -K by push_cast; linarith)
  convert (((hr.add he').add hm').add hc) using 1
  unfold chord F E C; rw [gap_diff]; ring

private lemma regular_tight (hs : Source X d K h z w) (hx : Hit X d K h z w j f x)
    (hy : Hit X d K h z w j f y) (hl : e ≤ l) (hl' : 2*l ≤ 1) (he : 0 < e)
    (cv : Low X (C d z w x) (c-3*K))
    (ex : Up X (E d z w j x) (e-3*K)) (ey : Up X (E d z w j y) (e-3*K))
    (ex' : h+c/2 < e → Low X (E d z w j x) (e-3*K))
    (sg : |E d z w j x| ≤ |E d z w j x + E d z w j y|)
    (hn : Up X (n y-n x) l) (hg : val gap y = val gap x) (hi : val f y = val f x) :
    Up X (n y-n x) (2*h-e) := by
  rcases le_or_gt e (h+c/2) with h₀|h₀
  · have hu := (move hs hx hy hl hl' he.le ex ey hn).2
    rw [hg,sub_self,mul_zero,add_zero,mul_comm] at hu
    exact (hu.of_mul cv).mono (by linarith)
  by_contra hh
  obtain ⟨a,ha,hlow⟩ := not_up hh
  obtain ⟨r,hr,hr',hn'⟩ := Ord.exists_between hlow hn
  have hm := hn'.up
  rw [← same_gap hg] at hm
  have hr₁ : r ≤ 1 := by linarith
  have ht := (trapezoid hs.z0 hx.hn hy.hn hn'.up hr₁ hs.d0).sub
    (trapezoid hs.w0 hx.hm hy.hm hm hr₁ hs.d0)
  have hu : Up X ((E d z w j x+E d z w j y)*(n y-n x)/2)
      (max (2*h-3*K) (d+2-3*K-d-3+3*r)) := by
    convert (hx.diff hy hi.symm).minus ht using 1
    unfold E F; rw [show m y = m x + (n y-n x) by linear_combination same_gap hg]; ring
  have hm := (((ex' h₀).trans sg).mul hn'.lo).le
    ((hu.of_div (X.k (show (2:ℝ) ≠ 0 by norm_num))))
  exact hm.not_gt (by rcases max_choice (2*h-3*K) (d+2-3*K-d-3+3*r) with h|h <;> rw [h] <;> linarith)

lemma E_seq (d : ℕ) (z w j : ℝ*) : ∃ g : ℕ → Point → ℝ, ∀ x, E d z w j x = ofSeq (seq g x) := by
  obtain ⟨z,rfl⟩ := ofSeq_surjective z
  obtain ⟨w,rfl⟩ := ofSeq_surjective w
  obtain ⟨j,rfl⟩ := ofSeq_surjective j
  obtain ⟨d',hd⟩ := ofSeq_surjective (d:ℝ*)
  refine ⟨fun i x => -d' i*(z i/(x.1:ℝ)^(d+1)) - -d' i*(w i/(x.2:ℝ)^(d+1))-j i,?_⟩
  intro x; unfold E D R; rw [← hd]; rfl

lemma C_seq (d : ℕ) (z w : ℝ*) : ∃ g : ℕ → Point → ℝ, ∀ x, C d z w x = ofSeq (seq g x) := by
  obtain ⟨z,rfl⟩ := ofSeq_surjective z
  obtain ⟨w,rfl⟩ := ofSeq_surjective w
  obtain ⟨d',hd⟩ := ofSeq_surjective (d:ℝ*)
  refine ⟨fun i x => d' i*(d' i+1)*(z i/(x.1:ℝ)^(d+2))/2 -
    d' i*(d' i+1)*(w i/(x.2:ℝ)^(d+2))/2,?_⟩
  intro x; unfold C B R; rw [← hd]; rfl

lemma regular (hs : Source X d K h z w) (hk : 3*K ≤ 1) (hh : K < 2*h)
    (hit : ∀ x, x ∈ᵤ s → Hit X d K h z w j f x) (hc : -K ≤ c) (hc' : c ≤ 0)
    (cv : ∀ x, x ∈ᵤ s → Ord X (C d z w x) (c-3*K)) : Up X (num s) (1+h-K) := by
  obtain ⟨g,hg⟩ := E_seq d z w j
  have hK := hs.hK
  have hp := hs.h0
  refine selectMax (a := h+c/2-3*K) (b := h-3*K) g (by linarith)
    (fun x hx => by rw [← show E d z w j x = ⟪i ↦ g i (x i)⟫ from hg _]; exact (hit x hx).near) ?_
  intro t ht a ha ha' h1 h2
  let e := a+3*K
  let l := K+h-e
  have hl : e ≤ l := by dsimp [l,e]; linarith
  have hl' : 2*l ≤ 1 := by dsimp [l,e]; linarith
  have he : 0 < e := by dsimp [e]; linarith
  have h1' (x) (hx : x ∈ᵤ t) : Up X (E d z w j x) (e-3*K) := by
    rw [hg]; exact (h1 x hx).mono (by dsimp [e]; linarith)
  have h2' (x) (hx : x ∈ᵤ t) (h : h+c/2 < e) : Low X (E d z w j x) (e-3*K) := by
    rw [hg]; dsimp [e] at h ⊢; exact (h2 (by linarith) x hx).mono (by linarith)
  refine sign_cases g _ hg ?_
  intro u hu hsg
  have hu' := sub_tr hu ht
  rw [show 1+h-K = 1-l+(2*h-e) by unfold l; ring]
  refine cells (l := l) (b := max e (c+l)) (e := e) hs (by linarith) (by linarith) ?_ ?_
    (by unfold e; linarith) (fun x hx => hit x (mem_of hx hu')) ?_ ?_
  · rcases max_choice e (c+l) with h|h <;> rw [h] <;> dsimp [l,e] <;> linarith
  · apply max_le <;> dsimp [l,e] <;> linarith
  · intro x hx y hy
    exact regular_close hs (hit x (mem_of hx hu')) (hit y (mem_of hy hu')) hl hl' he.le
      (by dsimp [l,e]; linarith) (by dsimp [l]; linarith) (cv x (mem_of hx hu')).up
      (h1' x (mem_of hx hu)) (h1' y (mem_of hy hu))
  · intro x hx y hy
    exact regular_tight hs (hit x (mem_of hx hu')) (hit y (mem_of hy hu')) hl hl' he
      (cv x (mem_of hx hu')).lo (h1' x (mem_of hx hu)) (h1' y (mem_of hy hu))
      (h2' x (mem_of hx hu)) (hsg x hx y hy)

end Averaged
