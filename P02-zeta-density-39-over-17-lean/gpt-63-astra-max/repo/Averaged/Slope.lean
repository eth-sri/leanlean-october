module
public import Averaged.Analysis

@[expose] public section
noncomputable section
open Filter Hyperreal Finset
namespace Averaged

open Real MathCollab.Density.Stronger.Atkinson

/-! Differentiating only in the summation variable suffices. The
correction to the square-root phase is slowly varying, and its difference
for two heights satisfies the very same estimate. -/
def rootT (t : ℝ) := √(t/(2*π))
def step (t s : ℝ) := rootT t - rootT s
def freq (t s : ℝ) := step t s ^ 2
def β (t x : ℝ) := √(rootT t ^ 2 + x/4)
def slope (t s x : ℝ) := (β t x - β s x)/√x
def principal (t s x : ℝ) := step t s / √x
def diff (t s x : ℝ) := atkinsonIndexPhaseDifference t s x / (2*π)
def remT (t s x : ℝ) := diff t s x - 2*step t s*√x

def corr (t s M x : ℝ) := remT t s x - remT t s M
def phase (t s M x : ℝ) := diff t s x - remT t s M

lemma has_slope {t s x : ℝ} (ht : 0 < t) (hs : 0 < s) (hx : 0 < x) :
    HasDerivAt (diff t s) (slope t s x) x := by
  apply ((hasDerivAt_atkinsonIndexPhaseDifference ht hs hx).div_const (2*π)).congr_deriv
  have he (t) (ht : 0 < t) : atkinsonIndexRealSlope t x = 2*π*β t x / √x := by
    have h : (atkinsonIndexRealSlope t x)^2 = (2*π*β t x / √x)^2 := by
      unfold β rootT atkinsonIndexRealSlope
      rw [Real.sq_sqrt (by positivity),div_pow,mul_pow,Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity),Real.sq_sqrt hx.le]
      field_simp; ring
    exact (sq_eq_sq₀ (atkinsonIndexRealSlope_pos ht hx).le (by unfold β; positivity)).mp h
  rw [he t ht,he s hs, slope]; field_simp

lemma rem_deriv {t s x : ℝ} (ht : 0 < t) (hs : 0 < s) (hx : 0 < x) :
    HasDerivAt (remT t s) (slope t s x-principal t s x) x := by
  apply ((has_slope ht hs hx).sub ((Real.hasDerivAt_sqrt hx.ne').const_mul (2*step t s))).congr_deriv
  unfold principal; field_simp

lemma pos_rootT {t : ℝ} (ht : 0 < t) : 0 < rootT t := by unfold rootT; positivity
lemma step_pos {t s : ℝ} (hs : 0 < s) (h : s < t) : 0 < step t s :=
  sub_pos.mpr <| Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right h (by positivity))
lemma slope_id {t s x : ℝ} (hx : 0 < x) : slope t s x =
    step t s * (rootT t+rootT s) / ((β t x+β s x)*√x) := by
  have he (t) : β t x ^ 2 = rootT t ^ 2 + x/4 := Real.sq_sqrt (by positivity)
  have hp (t) : 0 < β t x := by unfold β; positivity
  unfold step slope
  rw [div_mul_eq_div_div,div_left_inj' (Real.sqrt_pos.mpr hx).ne',eq_div_iff (add_pos (hp t) (hp s)).ne']
  nlinarith [he t,he s]

lemma slope_anti {t s : ℝ} (hs : 0 < s) (h : s < t) : AntitoneOn (slope t s) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx : 0 < x := hx
  have hy : 0 < y := hy
  have hst := step_pos hs h
  have ht := hs.trans h
  rw [slope_id hx,slope_id hy]
  unfold β; gcongr; unfold rootT; positivity

variable {X : Scale} {u y a b : ℝ} {t s x z : ℕ → ℝ}

lemma Sz.rt (ht : Sz X (ofSeq t) y) : Sz X ⟪i ↦ rootT (t i)⟫ (y/2) :=
  ((ht.div (Sz.std X (by positivity : 0 < 2*π))).sqrt).eq (by ring)

lemma step_eq (ht : Sz X (ofSeq t) y) (hs : Sz X (ofSeq s) y) :
    ⟪i ↦ step (t i) (s i)⟫ = (ofSeq t-ofSeq s)/(↑(2*π:ℝ):ℝ*) /
      (⟪i ↦ rootT (t i)⟫ + ⟪i ↦ rootT (s i)⟫) := by
  have hd := Sz.std X (by positivity : 0 < 2*π)
  rw [sub_div]; exact sqrt_diff (ht.div hd) (hs.div hd)

lemma step_size (ht : Sz X (ofSeq t) y) (hs : Sz X (ofSeq s) y)
    (h : Ord X (ofSeq t-ofSeq s) a) : Ord X ⟪i ↦ step (t i) (s i)⟫ (a-y/2) := by
  rw [step_eq ht hs]
  exact ((h.div (Sz.std X (by positivity : 0 < 2*π)).toOrd).div (ht.rt.sum hs.rt).toOrd).eq (by ring)

lemma beta_est (ht : Sz X (ofSeq t) y) (hx : Sz X (ofSeq x) a) (ha : a < y) :
    Sz X ⟪i ↦ β (t i) (x i)⟫ (y/2) ∧
    Up X (⟪i ↦ β (t i) (x i)⟫ - ⟪i ↦ rootT (t i)⟫) (a-y/2) := by
  have he : ⟪i ↦ rootT (t i) ^ 2⟫ = ofSeq t / (↑(2*π:ℝ):ℝ*) :=
    seq_eq.mpr (ht.evt.mono fun _ hp => Real.sq_sqrt (by positivity))
  have hk := (ht.div (Sz.std X (by positivity : 0 < 2*π))).eq (sub_zero y)
  rw [← he] at hk
  have hl : Up X (⟪i ↦ rootT (t i)^2 + x i/4⟫ - ⟪i ↦ rootT (t i)^2⟫) a := by
    change Up X (⟪i ↦ rootT (t i)^2⟫ + ofSeq x/(↑(4:ℝ):ℝ*) - ⟪i ↦ rootT (t i)^2⟫) a
    rw [add_sub_cancel_left]; simpa only [sub_zero] using hx.up.div (X.k (by norm_num : (4:ℝ) ≠ 0)).lo
  have hu := hk.close hl ha
  refine ⟨hu.sqrt,?_⟩
  have h := hl.sqrt hu hk
  have h' : ⟪i ↦ √(rootT (t i)^2)⟫ = ⟪i ↦ rootT (t i)⟫ :=
    seq_eq.mpr (ht.rt.evt.mono fun _ hi => Real.sqrt_sq hi.le)
  rwa [h'] at h

lemma slope_err (ht : Sz X (ofSeq t) y) (hs : Sz X (ofSeq s) y) (hx : Sz X (ofSeq x) a)
    (ha : a < y) (hb : Up X ⟪i ↦ step (t i) (s i)⟫ b) :
    Up X (⟪i ↦ slope (t i) (s i) (x i)⟫ - ⟪i ↦ principal (t i) (s i) (x i)⟫) (b+a/2-y) := by
  obtain ⟨h1,h2⟩ := beta_est ht hx ha
  obtain ⟨h3,h4⟩ := beta_est hs hx ha
  have he : ⟪i ↦ slope (t i) (s i) (x i)⟫ =
      ⟪i ↦ step (t i) (s i)⟫ * (⟪i ↦ rootT (t i)⟫ + ⟪i ↦ rootT (s i)⟫) /
        ((⟪i ↦ β (t i) (x i)⟫ + ⟪i ↦ β (s i) (x i)⟫)*⟪i ↦ √(x i)⟫) :=
    seq_eq.mpr (hx.evt.mono fun _ h => slope_id h)
  rw [he]
  have hu := (hb.mul (h2.flip.add h4.flip)).div ((h1.sum h3).mul hx.sqrt).lo
  refine Up.trans (hu.mono (by linarith : b+(a-y/2)-(y/2+a/2) ≤ b+a/2-y)) (le_of_eq ?_)
  congr 1
  unfold principal
  change _ - ⟪i ↦ step (t i) (s i)⟫ / ⟪i ↦ √(x i)⟫ = _
  field_simp [(h1.sum h3).ne,hx.sqrt.ne]; ring

lemma mvt_up {f F : ℕ → ℝ → ℝ}
    (hd : ∀ᶠ i in 𝓤, ∀ u : ℝ, 0 < u → HasDerivAt (f i) (F i u) u)
    (hf : ∀ w, Sz X (ofSeq w) a → Up X (ofSeq (seq F w)) b)
    (hx : Sz X (ofSeq x) a) (hz : Sz X (ofSeq z) a)
    {c : ℝ} (h : Up X (ofSeq z-ofSeq x) c) :
    Up X (ofSeq (seq f z)-ofSeq (seq f x)) (b+c) := by
  have hu {x z : ℕ → ℝ} (hx : Sz X (ofSeq x) a) (hz : Sz X (ofSeq z) a)
      (h : Up X (ofSeq z-ofSeq x) c) (hle : ofSeq x < ofSeq z) :
      Up X (ofSeq (seq f z)-ofSeq (seq f x)) (b+c) := by
    obtain ⟨w,hw⟩ := pick (p := fun i w => w ∈ Set.Ioo (x i) (z i) ∧
      F i w * (z i-x i) = f i (z i)-f i (x i)) (by
        filter_upwards [hd,hx.evt,ofSeq_lt_ofSeq.mp hle] with i hi hx h
        obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope (f i) (F i) h
          (fun t ht => (hi _ (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
          (fun t ht => hi _ (hx.trans ht.1))
        exact ⟨w,hw,(eq_div_iff (sub_pos.mpr h).ne').mp he⟩)
    have hw' : Sz X (ofSeq w) a := hx.between hz (ofSeq_le_ofSeq.mpr (hw.mono fun _ h => h.1.1.le))
      (ofSeq_le_ofSeq.mpr (hw.mono fun _ h => h.1.2.le))
    rw [← show ofSeq (seq F w)*(ofSeq z-ofSeq x) = ofSeq (seq f z)-ofSeq (seq f x) from
      seq_eq.mpr (hw.mono fun _ h => h.2)]
    exact (hf _ hw').mul h
  rcases lt_trichotomy (ofSeq x) (ofSeq z) with he|he|he
  · exact hu hx hz h he
  · rw [show ofSeq (seq f z) = ofSeq (seq f x) from seq_eq.mpr
      ((seq_eq.mp he.symm).mono fun i h => congrArg (f i) h),sub_self]; exact Up.zero0 ..
  exact (hu hz hx h.flip he).flip

lemma rem_lip {c : ℝ} (ht : Sz X (ofSeq t) y) (hs : Sz X (ofSeq s) y)
    (ha : a < y) (hb : Up X ⟪i ↦ step (t i) (s i)⟫ b)
    (hx : Sz X (ofSeq x) a) (hz : Sz X (ofSeq z) a) (h : Up X (ofSeq z-ofSeq x) c) :
    Up X ⟪i ↦ corr (t i) (s i) (x i) (z i)⟫ (b+a/2-y+c) :=
  mvt_up (f := fun i => remT (t i) (s i)) (F := fun i x => slope (t i) (s i) x-principal (t i) (s i) x)
    ((ht.evt.and hs.evt).mono fun _ h _ hx => rem_deriv h.1 h.2 hx)
    (fun _ hx => slope_err ht hs hx ha hb) hx hz h

structure Scene (X : Scale) (y u : ℝ) (t s : ℕ → ℝ) : Prop where
  u0 : 0.4 < u
  space : 4*u+2.8 ≤ y
  ht : Sz X (ofSeq t) y
  hs : Sz X (ofSeq s) y
  gap : Sz X ⟪i ↦ step (t i) (s i)⟫ (u+1.5)

lemma Scene.order (S : Scene X y u t s) : ∀ᶠ i in 𝓤, s i < t i := by
  filter_upwards [S.gap.evt] with i h
  by_contra! hn
  have h' : rootT (t i) ≤ rootT (s i) := Real.sqrt_le_sqrt <| div_le_div_of_nonneg_right hn (by positivity)
  exact (not_lt_of_ge h') (sub_pos.mp h)
lemma Scene.vscale (S : Scene X y u t s) : Sz X ⟪i ↦ freq (t i) (s i)⟫ (2*u+3) :=
  (S.gap.pow 2).eq (by push_cast;ring)

variable {t' s' : ℕ → ℝ}
lemma Scene.step_diff (S : Scene X y u t s) (T : Scene X y u t' s')
    (hd : Up X (⟪i ↦ freq (t i) (s i)⟫-⟪i ↦ freq (t' i) (s' i)⟫) 2) :
    Up X (⟪i ↦ step (t i) (s i)⟫-⟪i ↦ step (t' i) (s' i)⟫) (0.5-u) := by
  apply Up.of_mul (b := u+1.5) (a := 2) _ (S.gap.sum T.gap).lo |>.mono (by linarith)
  rw [mul_comm,←sq_sub_sq]; exact hd

lemma Scene.corr_close {M : ℕ → ℝ} (S : Scene X y u t s) (T : Scene X y u t' s')
    (h : t = t' ∨ s = s') (hd : Up X (⟪i ↦ freq (t i) (s i)⟫-⟪i ↦ freq (t' i) (s' i)⟫) 2)
    (hM : Sz X (ofSeq M) (2*u+1)) (hx : Sz X (ofSeq x) (2*u+1)) (hz : Sz X (ofSeq z) (2*u+1))
    (hdx : Up X (ofSeq x-ofSeq z) (2*u+0.4)) :
    Up X (⟪i ↦ corr (t i) (s i) (M i) (x i)⟫-⟪i ↦ corr (t' i) (s' i) (M i) (z i)⟫) (-0.4) := by
  have ha : 2*u+1 < y := by linarith [S.u0,S.space]
  have hu : Up X (⟪i ↦ corr (t i) (s i) (M i) (x i)⟫-⟪i ↦ corr (t i) (s i) (M i) (z i)⟫) (-0.4) := by
    have hm := rem_lip S.ht S.hs ha S.gap.up hz hx hdx
    unfold corr
    change Up X ((⟪i ↦ remT (t i) (s i) (x i)⟫ - ⟪i ↦ remT (t i) (s i) (M i)⟫) - (⟪i ↦ remT (t i) (s i) (z i)⟫ - ⟪i ↦ remT (t i) (s i) (M i)⟫)) _
    rw [sub_sub_sub_cancel_right]; exact hm.mono (by linarith [S.space])
  rw [← sub_add_sub_cancel _ ⟪i ↦ corr (t i) (s i) (M i) (z i)⟫]
  refine hu.add ?_
  have hs := S.step_diff T hd
  have hr {a b : ℕ → ℝ} (h1 : Sz X (ofSeq a) y) (h2 : Sz X (ofSeq b) y)
      (h3 : Up X ⟪i ↦ step (a i) (b i)⟫ (0.5-u)) : Up X ⟪i ↦ corr (a i) (b i) (M i) (z i)⟫ (-0.4) :=
    (rem_lip h1 h2 ha h3 hM hz (hz.up.sub hM.up)).mono (by linarith [S.u0,S.space])
  rcases h with rfl|rfl
  · have h : ⟪i ↦ step (t i) (s i)⟫-⟪i ↦ step (t i) (s' i)⟫ = ⟪i ↦ step (s' i) (s i)⟫ :=
      seq_eq.mpr (.of_forall fun i => show step (t i) (s i)-step (t i) (s' i) = _ by unfold step;ring)
    rw [h] at hs
    refine (hr T.hs S.hs hs).trans (le_of_eq (congrArg abs (seq_eq.mpr (.of_forall fun i => ?_))))
    change corr _ _ _ _ - corr _ _ _ _ = _
    unfold corr remT diff step atkinsonIndexPhaseDifference; ring
  · have h : ⟪i ↦ step (t i) (s i)⟫-⟪i ↦ step (t' i) (s i)⟫ = ⟪i ↦ step (t i) (t' i)⟫ :=
      seq_eq.mpr (.of_forall fun i => show step (t i) (s i)-step (t' i) (s i) = _ by unfold step;ring)
    rw [h] at hs
    refine (hr S.ht T.ht hs).trans (le_of_eq (congrArg abs (seq_eq.mpr (.of_forall fun i => ?_))))
    change corr _ _ _ _ - corr _ _ _ _ = _
    unfold corr remT diff step atkinsonIndexPhaseDifference; ring

def inc (t s M : ℝ) (n : ℕ) := phase t s M (n+1) - phase t s M n

lemma inc_slope {t s M : ℝ} {n : ℕ} (hs : 0 < s) (h : s < t) (hn : 0 < n) :
    ∃ x ∈ Set.Ioo (n:ℝ) (n+1), slope t s x = inc t s M n := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (diff t s) (slope t s)
    (show (n:ℝ) < n+1 by linarith)
    (fun u hu => (has_slope (hs.trans h) hs ((show 0 < (n:ℝ) by positivity).trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => has_slope (hs.trans h) hs ((show 0 < (n:ℝ) by positivity).trans hu.1))
  exact ⟨x,hx,by simpa [inc,phase] using he⟩
lemma inc_anti {t s M : ℝ} {n : ℕ} (hs : 0 < s) (h : s < t) (hn : 0 < n) :
    inc t s M (n+1) ≤ inc t s M n := by
  obtain ⟨x,hx,h1⟩ := inc_slope (M := M) hs h hn
  obtain ⟨y,hy,h2⟩ := inc_slope (M := M) hs h (Nat.succ_pos n)
  rw [←h1,←h2]
  have hn : 0 < (n:ℝ) := by positivity
  push_cast at hy
  exact slope_anti hs h (hn.trans hx.1) (by linarith [hy.1] : (0:ℝ) < y) (hx.2.trans hy.1).le

lemma Scene.inc_est {p : ℕ → ℕ} (S : Scene X y u t s) (M : ℕ → ℝ) (hp : Sz X (N p) (2*u+1)) :
    Up X (⟪i ↦ inc (t i) (s i) (M i) (p i)⟫ - ⟪i ↦ principal (t i) (s i) (p i)⟫) (-2*u) := by
  obtain ⟨x,hx⟩ := pick ((S.hs.evt.and (S.order.and (N_pos.mp hp.pos))).mono fun i h =>
    inc_slope (M := M i) h.1 h.2.1 h.2.2)
  have hd : Up X (ofSeq x-N p) 0 := by
    apply (Ord.one X).up.pos
    · exact sub_nonneg.mpr (ofSeq_le_ofSeq.mpr (hx.mono fun _ h => h.1.1.le))
    · exact (sub_le_iff_le_add').mpr <| ofSeq_le_ofSeq.mpr (hx.mono fun _ h => h.1.2.le)
  have h := hp.close hd (by linarith [S.u0])
  rw [← show ⟪i ↦ slope (t i) (s i) (x i)⟫ = ⟪i ↦ Averaged.inc (t i) (s i) (M i) (p i)⟫ from
    seq_eq.mpr (hx.mono fun _ h => h.2),←sub_add_sub_cancel _ ⟪i ↦ principal (t i) (s i) (x i)⟫]
  refine ((slope_err S.ht S.hs h (by linarith [S.u0,S.space]) S.gap.up).mono (by linarith [S.space])).add ?_
  change Up X (⟪i ↦ step (t i) (s i)⟫ / ⟪i ↦ √(x i)⟫ - ⟪i ↦ step (t i) (s i)⟫ / ⟪i ↦ √(p i:ℝ)⟫) _
  rw [div_sub_div _ _ h.sqrt.ne hp.sqrt.ne,mul_comm ⟪i ↦ √(x i)⟫,← mul_sub]
  exact (S.gap.up.mul (hd.sqrt h hp).flip).div_mono (h.sqrt.mul hp.sqrt).lo (by linarith)

end Averaged
