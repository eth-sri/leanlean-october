module
public import Averaged.Parallel

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged

variable {X : Scale} {d : ℕ} {K h a b r : ℝ} {z w j u : ℝ*} {x y : Track} {f g : Label} {s : Fam Point}

lemma point_count (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : ∀ x, x ∈ᵤ s → ∀ y, y ∈ᵤ s → Up X (n y-n x) a)
    (hm : ∀ x, x ∈ᵤ s → ∀ y, y ∈ᵤ s → n x = n y → Up X (m y-m x) b) : Up X (num s) (a+b) := by
  let p : Label := fun _ x => x.1
  let q : Label := fun _ x => x.2
  have he (x : Track) : Z (seq p x) = n x := seq_eq.mpr (.of_forall fun _ => by simp [seq,p])
  have he' (x : Track) : Z (seq q x) = m x := seq_eq.mpr (.of_forall fun _ => by simp [seq,q])
  refine fibres p (int_img p ha ?_) ?_
  · intro x hx y hy
    change Up X (Z (seq p x) - Z (seq p y)) _
    rw [he,he]; exact hn y hy x hx
  intro t ht hp
  rw [← add_zero b]
  refine fibres q (int_img q hb ?_) ?_
  · intro x hx y hy
    change Up X (Z (seq q x) - Z (seq q y)) _
    rw [he',he']
    exact hm y (mem_of hy ht) x (mem_of hx ht) ((he y).symm.trans ((Z_eq.mpr (hp y hy x hx)).trans (he x)))
  intro v hv hq
  refine single ?_
  intro x hx y hy
  filter_upwards [hp x (mem_of hx hv) y (mem_of hy hv),hq x hx y hy] with i hi hi'
  exact Prod.ext (by simpa [p] using hi) (by simpa [q] using hi')

lemma m_bound (hs : Source X d K h z w) (hx : Hit X d K h z w j f x)
    (hy : Hit X d K h z w j f y) (hn : n x = n y) : Up X (m y-m x) h := by
  have he := hx.near.sub hy.near
  unfold E at he
  rw [hn,sub_sub_sub_cancel_right,sub_sub_sub_cancel_left] at he
  exact (invD hs.w0 hx.hm hy.hm he hs.d0).mono (by linarith)

/-- If the curvatures are almost equal, the slope difference is almost a
constant multiple of the slope itself. -/
private lemma inflection (hs : Source X d K h z w) (hk : 3*K ≤ 1)
    (hu : Sz X u 0) (he : u^(d+2)*z = w)
    (hx : Hit X d K h z w j f x) (hc : Up X (C d z w x) (-4*K)) :
    Up X ((1-u)*D d z (n x)-j) (1-4*K) := by
  have hk' : Sz X ((d:ℝ*)*(d+1)/2) 0 := by
    have h := ((Sz.nat X hs.d0).mul (Sz.nat X (Nat.succ_pos d))).div (Sz.nat X (by decide : 0 < 2))
    simpa using h
  have h1 : Up X (R (d+2) w (m x)-R (d+2) w (u*n x)) (-4*K) := by
    rw [R_dilate he hu.ne]
    have h' : Up X ((R (d+2) z (n x)-R (d+2) w (m x))*((d:ℝ*)*(d+1)/2)) (-4*K) := by
      convert hc using 1; unfold C B; ring
    simpa using (h'.of_mul hk'.lo).flip
  have h2 := (invR hs.w0 (hu.unit hx.hn) hx.hm h1 (Nat.succ_pos (d+1))).mono
    (show -4*K - (↑d+2-3*K-↑(d+2:ℕ)-1) ≤ 1-K by push_cast; linarith)
  have hd : D d w (u*n x) = u*D d z (n x) := by
    unfold D; rw [R_dilate' (d := d+1) he hu.ne]; ring
  have h3 := diffD hs.w0 (hu.unit hx.hn) hx.hm h2 hs.d0
  rw [hd] at h3
  have h4 := hx.near.mono (show h-3*K ≤ 1-4*K by linarith [hs.hK, hs.h0])
  convert h4.add (h3.mono (by linarith)) using 1; unfold E; ring

lemma exceptional (hs : Source X d K h z w) (hk : 3*K ≤ 1) (hj : Ord X j r)
    (hr : r ≤ 1-3*K) (hit : ∀ x, x ∈ᵤ s → Hit X d K h z w j f x)
    (hc : ∀ x, x ∈ᵤ s → Up X (C d z w x) (-4*K)) :
    Up X (num s) (2-4*K-r+h) := by
  obtain ⟨u,hu,he⟩ := root_ratio hs.z0 hs.w0 (Nat.succ_pos (d+1))
  have hK := hs.hK
  have hp := hs.h0
  refine point_count (by linarith) hp.le ?_ (fun x hx y hy => m_bound hs (hit x hx) (hit y hy))
  intro x hx y hy
  have hi := hit x hx
  have hi' := hit y hy
  rcases le_or_gt r (1-4*K) with h|h
  · exact (hi'.hn.up.sub hi.hn.up).mono (by linarith)
  have h1 := inflection hs hk hu he hi (hc x hx)
  have h2 := inflection hs hk hu he hi' (hc y hy)
  have h3 := (h1.sub_iff h hj).div (hs.z0.D hi.hn hs.d0)
  rw [mul_div_cancel_right₀ _ (hs.z0.D hi.hn hs.d0).ne] at h3
  have h4 := h2.sub h1
  rw [sub_sub_sub_cancel_right,← mul_sub,mul_comm] at h4
  exact (invD hs.z0 hi.hn hi'.hn (h4.of_mul h3.lo) hs.d0).mono (by linarith)

lemma Hit.wrap (hx : Hit X d K h z w j f x) (hs : Source X d K h z w) (hh : h ≤ 1) :
    Up X j (1-3*K) := by
  have ht := (hs.z0.D hx.hn hs.d0).up.sub (hs.w0.D hx.hm hs.d0).up
  have ht' := (ht.mono (by linarith : d+2-3*K-d-1 ≤ 1-3*K)).sub
    (hx.near.mono (by linarith : h-3*K ≤ 1-3*K))
  unfold E at ht'; simpa using ht'

private lemma nonzero_wrap (hs : Source X d K h z w) (hh : K < 2*h)
    (hj : Ord X j r) (hr₀ : 0 ≤ r) (hr : r ≤ 1-3*K)
    (hit : ∀ x, x ∈ᵤ s → Hit X d K h z w j f x) :
    Up X (num s) (2-4*K-r+h) := by
  obtain ⟨g,hg⟩ := C_seq d z w
  have hK := hs.hK
  have hp := hs.h0
  refine selectMax (a := -4*K) (b := -3*K) g (by linarith) ?_ ?_
  · intro x hx
    rw [← show C d z w x = ⟪i ↦ g i (x i)⟫ from hg _]
    exact (((hs.z0.B (hit x hx).hn hs.d0).up.sub (hs.w0.B (hit x hx).hm hs.d0).up)).mono
      (by linarith)
  intro t ht c hc hc' h1 h2
  have hit' (x) (hx : x ∈ᵤ t) := hit x (mem_of hx ht)
  rcases hc.eq_or_lt with hc|hc
  · subst c
    exact exceptional hs (by linarith) hj hr hit' fun x hx => by rw [hg]; exact h1 x hx
  refine (regular (c := c+3*K) hs (by linarith) hh hit' (by linarith) (by linarith) ?_).mono
    (by linarith)
  intro x hx; rw [add_sub_cancel_right,hg]; exact ⟨h1 x hx,h2 hc x hx⟩

/-- Spacing from the last two coordinates, including all integer translates
of the top coordinate. -/
theorem stationary (hs : Source X d K h z w) (hk : 2*K < 1) (hh : K < 2*h)
    (hit : ∀ x, x ∈ᵤ s → Hit X d K h z w (val g x) f x) :
    Up X (num s) (1+h-K+max 0 (1-3*K)) := by
  have hK := hs.hK
  have hp := hs.h0
  refine Averaged.split (s := s) (fun i p => g i p = 0) ?_ ?_
  · intro t ht h0
    refine (parallel (s := t) (f := f) hs hk ?_).mono (le_add_of_nonneg_right (le_max_left _ _))
    intro x hx
    exact (show val g x = 0 from Z_zero.mpr (h0 x hx)) ▸ hit x (mem_of hx ht)
  intro t ht hne
  refine select (a := 0) (b := 1-3*K) (fun i p => (g i p:ℝ)) ?_ ?_ ?_
  · exact fun x hx => Z_low (j := seq g x) (mt Z_zero.mp (Ultrafilter.eventually_not.mp (hne x hx)))
  · exact fun x hx => (hit x (mem_of hx ht)).wrap hs (by linarith)
  intro u hu r hr₀ hr hden
  refine Up.mono (a := r+(2-4*K-r+h)) (fibres g (int_bound g hr₀ fun x hx => (hden x hx).up) ?_)
    (by linarith [le_max_right (0:ℝ) (1-3*K)])
  intro p hsub he
  refine cases_mem fun x hx => nonzero_wrap (j := val g x) (f := f) hs hh
    (hden x (mem_of hx hsub)) hr₀ hr ?_
  intro y hy
  have e : val g y = val g x := Z_eq.mpr (he y hy x hx)
  exact e ▸ hit y (mem_of (mem_of (mem_of hy hsub) hu) ht)

end Averaged
