module
public import Averaged.Stationary

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged

/-! At the lower frequencies the top coordinate cannot wrap. In the
near-zero vertical fibre we can interchange the roles of the two
coordinates and count by the displacement instead. -/
variable {X : Scale} {d : ℕ} {K h a b : ℝ} {z w j u : ℝ*} {x y : Track} {f g : Label} {s : Fam Point}

private lemma labels (g : Label)
    (hy : ∀ x, x ∈ᵤ s → Low X (val g x) 0) (hu : ∀ x, x ∈ᵤ s → Up X (val g x) (1+a))
    (hn : ∀ x, x ∈ᵤ s → ∀ y, y ∈ᵤ s → val g x = val g y → ∀ r ≥ 0,
      Ord X (val g x) r → Up X (n y-n x) (1+a-r))
    (hm : ∀ x, x ∈ᵤ s → ∀ y, y ∈ᵤ s → val g x = val g y → n x = n y → Up X (m y-m x) 0) :
    Up X (num s) (1+a) := by
  refine select (a := 0) (b := 1+a) (fun i p => (g i p:ℝ)) hy hu ?_
  intro t ht r hr hr' ho
  rw [show 1+a = r+(1+a-r+0) by ring]
  refine fibres g (int_bound _ hr fun x hx => (ho x hx).up) ?_
  intro v hv he
  have vs := sub_tr hv ht
  exact point_count (by linarith) le_rfl
    (fun x hx y hy => hn x (mem_of hx vs) y (mem_of hy vs) (Z_eq.mpr (he x hx y hy)) r hr (ho x (mem_of hx hv)))
    (fun x hx y hy => hm x (mem_of hx vs) y (mem_of hy vs) (Z_eq.mpr (he x hx y hy)))

private lemma compressed (hs : Source X d K h z w) (hh : h ≤ 1) (hu : Sz X u 0)
    (he : u^(d+1)*z = w) (hx : Hit X d K h z w 0 f x) :
    Up X ((1-u)*R d z (n x)-val f x) (1-3*K+h) := by
  have h1 := diffR hs.w0 (hu.unit hx.hn) hx.hm (hx.dr_bound hs hu he) hs.d0
  rw [R_dilate' he hu.ne] at h1
  have h2 := h1.mono (show d+2-3*K-d-1+h ≤ 1-3*K+h by linarith)
  convert h2.add (hx.pos.mono (by linarith)) using 1; unfold F; ring

private lemma flat_nonzero (hs : Source X d K h z w) (hh : 2*h ≤ 1) (hk : 1+h < 3*K)
    (hit : ∀ x, x ∈ᵤ s → Hit X d K h z w 0 f x) (nz : ∀ x, x ∈ᵤ s → val f x ≠ 0) :
    Up X (num s) (1+(1-3*K+h)) := by
  obtain ⟨u,hu,he⟩ := root_ratio hs.z0 hs.w0 (Nat.succ_pos d)
  have hb := (Ord.one X).up.sub hu.up
  have ht (x) (hx : x ∈ᵤ s) := compressed hs (by linarith) hu he (hit x hx)
  refine labels f (fun x hx => Z_low (nz x hx)) ?_ ?_ ?_
  · intro x hx
    have h1 := hb.mul_mono (hs.z0.R (hit x hx).hn d).up
      (show 0+(d+2-3*K-d) ≤ 1+(1-3*K+h) by linarith [hs.h0])
    simpa using h1.sub ((ht x hx).mono (by linarith))
  · intro x hx y hy hxy r hr ho
    have hc := ((ht x hx).sub_iff (by linarith) ho).div (hs.z0.R (hit x hx).hn d).toOrd
    rw [mul_div_cancel_right₀ _ (hs.z0.R (hit x hx).hn d).ne] at hc
    have hd := (ht y hy).sub (ht x hx)
    rw [hxy,sub_sub_sub_cancel_right,← mul_sub,mul_comm] at hd
    exact (invR hs.z0 (hit x hx).hn (hit y hy).hn (hd.of_mul hc.lo) hs.d0).mono (by linarith)
  intro x hx y hy hxy hn
  have h := (hit y hy).diff (hit x hx) hxy.symm
  simp only [F,hn,zero_mul,sub_zero,sub_sub_sub_cancel_left] at h
  exact (invR hs.w0 (hit x hx).hm (hit y hy).hm h hs.d0).mono (by linarith)

private lemma flat_zero (hs : Source X d K h z w) (hh : 2*h < 1)
    (hit : ∀ x, x ∈ᵤ s → Hit X d K h z w 0 f x) (zero : ∀ x, x ∈ᵤ s → val f x = 0) :
    Up X (num s) (2*h) := by
  obtain ⟨v,hv,he⟩ := root_ratio hs.z0 hs.w0 hs.d0
  have ht (x) (hx : x ∈ᵤ s) : Up X ((1-v)*n x-val gap x) (2*h-1) := by
    have h1 := (hit x hx).pos
    rw [zero x hx,F,zero_mul,sub_zero,sub_zero,← R_dilate he hv.ne] at h1
    rw [gap_dr v,sub_sub_cancel]
    exact (invR hs.w0 (hv.unit (hit x hx).hn) (hit x hx).hm h1.flip hs.d0).mono (by linarith)
  rw [show 2*h = 1+(2*h-1) by ring]
  refine labels gap ?_ ?_ ?_ ?_
  · intro x hx; rw [gap_eq]; exact (hit x hx).sep
  · obtain ⟨u,hu,he⟩ := root_ratio hs.z0 hs.w0 (Nat.succ_pos d)
    intro x hx
    have ht' := compressed hs (by linarith) hu he (hit x hx)
    rw [zero x hx,sub_zero] at ht'
    rw [gap_dr u]
    have hc := ht'.of_mul (hs.z0.R (hit x hx).hn d).lo
    exact ((hc.mul_mono (hit x hx).hn.up (by linarith : 1-3*K+h-(d+2-3*K-d)+1 ≤ h)).sub
      ((hit x hx).dr_bound hs hu he)).mono (by linarith [hs.h0])
  · intro x hx y hy hxy r hr ho
    have hc := ((ht x hx).sub_iff (by linarith) ho).div (hit x hx).hn.toOrd
    rw [mul_div_cancel_right₀ _ (hit x hx).hn.ne] at hc
    have hd := (ht y hy).sub (ht x hx)
    rw [hxy,sub_sub_sub_cancel_right,← mul_sub,mul_comm] at hd
    exact (hd.of_mul hc.lo).mono (by linarith)
  intro x _ y _ hxy hn
  rw [same_gap hxy.symm,hn,sub_self]; exact Up.zero0 _ _

lemma flat (hs : Source X d K h z w) (hh : 2*h < 1) (hk : 1+h < 3*K)
    (hit : ∀ x, x ∈ᵤ s → Hit X d K h z w (val g x) f x) :
    Up X (num s) (max (2*h) (2-3*K+h)) := by
  have h0 (x) (hx : x ∈ᵤ s) : Hit X d K h z w 0 f x := by
    have hh' := hit x hx
    have he : val g x = 0 := Z_small (hh'.wrap hs (by linarith)) (by linarith [hs.h0])
    rwa [he] at hh'
  refine Averaged.split (s := s) (fun i p => f i p = 0) ?_ ?_
  · intro t ht h
    exact (flat_zero hs hh (fun x hx => h0 x (mem_of hx ht))
      (fun x hx => Z_zero.mpr (h x hx))).mono (le_max_left _ _)
  intro t ht h
  exact (flat_nonzero hs hh.le hk (fun x hx => h0 x (mem_of hx ht))
    (fun x hx => mt Z_zero.mp (Ultrafilter.eventually_not.mp (h x hx)))).mono
    (le_trans (by linarith) (le_max_right _ _))
end Averaged
