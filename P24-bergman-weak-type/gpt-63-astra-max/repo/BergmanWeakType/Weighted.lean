/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/
module

public import BergmanWeakType.Measure

/-! # Circular means of the weighted kernels and their truncations -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Metric Filter
open scoped Topology
namespace BergmanWeakType.Weighted

abbrev strip := V ×ˢ (univ : Set ℝ)
abbrev Field := ℝ × ℝ → ℝ

theorem ae_angle : ∀ᵐ θ ∂angle, θ ∈ Icc (-π) π :=
  Measure.ae_smul_measure_le _
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ h ↦ Ioo_subset_Icc_self h)

def avg (F : Field) r := ∫ θ, F (r,θ) ∂angle

variable {F G : Field} {r : ℝ}

theorem cont_slice (h : ContinuousOn F strip) (hr : r ∈ V) : Continuous (fun θ ↦ F (r,θ)) :=
  h.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hr,trivial⟩

theorem angle_int {f : ℝ → ℝ} (h : Continuous f) : Integrable f angle := by
  rw [← Measure.restrict_eq_self_of_ae_mem ae_angle]
  exact h.continuousOn.integrableOn_compact isCompact_Icc

@[fun_prop] theorem cont_avg (h : ContinuousOn F strip) : ContinuousOn (avg F) V :=
  cont_int isCompact_Icc ae_angle isLocallyClosed_Ico (h.mono (prod_mono Subset.rfl (subset_univ _)))

theorem diff_avg (hf : ContinuousOn F strip) (hg : ContinuousOn G strip)
    (hd : ∀ r ∈ U, ∀ θ, HasDerivAt (fun x ↦ F (x,θ)) (G (r,θ)) r) (hr : r ∈ U) :
    HasDerivAt (avg F) (avg G r) r :=
  let hs := prod_mono subV (subset_univ (Icc (-π) π))
  diff_int isCompact_Icc ae_angle continuous_id (isOpen_Ioo.mem_nhds hr)
    (hf.mono hs) (hg.mono hs) fun u hu θ _ ↦ hd u hu θ

theorem angular_zero {f g : ℝ → ℝ} (hd : ∀ θ, HasDerivAt f (g θ) θ)
    (hc : Continuous g) (he : f π = f (-π)) : (∫ θ, g θ ∂angle) = 0 := by
  rw [angle, integral_smul_measure, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ) (hc.intervalIntegrable ..),
    he, sub_self, smul_zero]

/-! ## The polar kernel and its differential operator

Here `k = α + 2`. We keep the dependence on `k` free: the same calculation at
`2 - k` will also evaluate the boundary normalizer.
-/

abbrev P := (ℝ × ℝ) × ℂ
abbrev sources := closedBall (0 : ℂ) 1
abbrev box := strip ×ˢ sources

variable (w : ℂ) (θ k : ℝ) (p : P)

abbrev X := w.re * cos θ + w.im * sin θ
abbrev Y := w.im * cos θ - w.re * sin θ

abbrev d := 1 + p.1.1 ^ 2 * ‖p.2‖ ^ 2 - 2 * p.1.1 * X p.2 p.1.2
abbrev b := X p.2 p.1.2 - p.1.1 * ‖p.2‖ ^ 2

def K := d p ^ (-k / 2)
abbrev R := k * (b p * K (k+2) p)
def RR := k * (-(‖p.2‖ ^ 2) * K (k+2) p + b p * R (k+2) p)
abbrev T := k * p.1.1 * (Y p.2 p.1.2 * K (k+2) p)
def TT := k * p.1.1 *
  (-X p.2 p.1.2 * K (k+2) p + Y p.2 p.1.2 * T (k+2) p)

variable {w : ℂ}

theorem d_eq w r t : d ((r,t),w) = ‖1 - circleMap 0 r t * star w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul]
  simp [Complex.normSq_eq_norm_sq, circleMap_zero_re, circleMap_zero_im]
  ring

theorem K_eq r t w :
    K k ((r,t),w) = ‖1 - circleMap 0 r t * star w‖ ^ (-k) := by
  rw [K, d_eq, ← rpow_natCast_mul (norm_nonneg _)]; ring_nf

theorem d_pos (hw : w ∈ sources) (hr : r ∈ V) t : 0 < d ((r,t),w) := by
  simpa [d_eq,sq_pos_iff] using Complex.slitPlane_ne_zero (denom_slit (by simp; grind) hw)

@[fun_prop] theorem cK : ContinuousOn (K k) box :=
  ContinuousOn.rpow_const (by fun_prop) fun _ h ↦ .inl (d_pos h.2 h.1.1 _).ne'

theorem cR : ContinuousOn (R k) box := by fun_prop
@[fun_prop] theorem cRR : ContinuousOn (RR k) box := by unfold RR; fun_prop
theorem cT : ContinuousOn (T k) box := by fun_prop
@[fun_prop] theorem cTT : ContinuousOn (TT k) box := by unfold TT; fun_prop

variable (hw : w ∈ sources) (hr : r ∈ V) (t : ℝ)

/-- Unfold the polar fields before applying the ordinary scalar rules. -/
local macro "polar_deriv" : tactic => `(tactic|
  (dsimp only [K,d,b,X,Y,R,RR,T,TT] at *
   differentiate; ring_nf))

include hw hr
theorem dR : HasDerivAt (fun x ↦ K k ((x,t),w)) (R k ((r,t),w)) r := by
  have := (d_pos hw hr t).ne'
  polar_deriv

theorem dT : HasDerivAt (fun x ↦ K k ((r,x),w)) (T k ((r,t),w)) t := by
  have := (d_pos hw hr t).ne'
  polar_deriv

theorem dRR : HasDerivAt (fun x ↦ R k ((x,t),w)) (RR k ((r,t),w)) r := by
  have := dR (k+2) hw hr t
  polar_deriv

theorem dTT : HasDerivAt (fun x ↦ T k ((r,x),w)) (TT k ((r,t),w)) t := by
  have := dT (k+2) hw hr t
  polar_deriv

omit hw hr

def A r := 1/r - 2*k*r/(1-r^2)
def B r := k^2/(1-r^2)

theorem equation (hw : w ∈ sources) (hr : r ∈ U) :
    let p := ((r,t),w)
    RR k p + A k r * R k p + TT k p / r^2 - B k r * K k p =
      -(B k r * (1 - ‖w‖^2) * K (k+2) p) := by
  intro p
  have hd := d_pos hw (subV hr) t
  have e l : K l p = d p * K (l+2) p := by
    rw [K, K, show -(l+2)/2 = -l/2-1 by ring, rpow_sub_one hd.ne', mul_div_cancel₀ _ hd.ne']
  have eu : Y w t ^ 2 = ‖w‖^2 - X w t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    linear_combination (w.re ^ 2 + w.im ^ 2) * sin_sq_add_cos_sq t
  unfold RR TT R T A B b
  field_simp [hr.1.ne', (unit_sq (subV hr)).ne']
  grind

/-! ## Boundary means and the radial equation

The polar operator commutes with integration. On the unit circle the source term
vanishes; consequently `J` obeys a scalar ODE. A Wronskian gives the transformation
between complementary exponents without changing angular variables.
-/

/-- Put the terms of a differential inequality under one integral. -/
local macro "combine_integrals " hs:term,+ : tactic => `(tactic|
  simp (disch := solve_by_elim (maxDepth := 16) only
    [$[$hs:term],*, Integrable.const_mul, Integrable.fun_add, Integrable.div_const]) only
    [← integral_const_mul, ← integral_div, ← integral_add, ← integral_sub])

def mix (μ : Measure ℂ) (f : P → ℝ) p := ∫ w, f (p,w) ∂μ

theorem mix_le {μ : Measure ℂ} [IsFiniteMeasure μ] (hμ : ∀ᵐ w ∂μ, w ∈ sources)
    (hr : r ∈ U) t :
    mix μ (RR k) (r,t) + A k r * mix μ (R k) (r,t) + mix μ (TT k) (r,t) / r^2 -
      B k r * mix μ (K k) (r,t) ≤ 0 := by
  have hi {f : P → ℝ} (hf : ContinuousOn f box) :=
    slice_int (isCompact_closedBall _ _) hμ hf (show (r,t) ∈ strip from ⟨subV hr,trivial⟩)
  unfold mix
  combine_integrals hi, cK, cR, cTT, cRR
  apply integral_nonpos_of_ae
  filter_upwards [hμ] with w hw
  rw [equation k t hw hr,K_eq,B,Pi.zero_apply,neg_nonpos]
  have hp := unit_sq (subV hr)
  have hn : 0 ≤ 1 - ‖w‖^2 := by simp_all
  positivity

def atOne (f : P → ℝ) p := f (p,1)

def J := avg (atOne (K k))
abbrev J' := avg (atOne (R k))

theorem mem_one : 1 ∈ sources := by simp

@[fun_prop] theorem cOne {f} (hc : ContinuousOn f box) : ContinuousOn (atOne f) strip :=
  hc.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hp ↦ ⟨hp,mem_one⟩

@[fun_prop] theorem cJ : ContinuousOn (J k) V := cont_avg (cOne (cK k))

@[simp] theorem J_zero : J k 0 = 1 := by simp [J, avg, atOne, K, d]

theorem J_eq r : J k r = circleAverage (fun z ↦ ‖1-z‖ ^ (-k)) 0 r := by
  simp [J, avg,atOne,K_eq, ← angular]

theorem dJ (hr : r ∈ U) : HasDerivAt (J k) (J' k r) r :=
  diff_avg (cOne (cK k)) (cOne (cR k)) (fun _ h ↦ dR k mem_one (subV h)) hr

abbrev J'' := avg (atOne (RR k))

theorem dJ' (hr : r ∈ U) : HasDerivAt (J' k) (J'' k r) r :=
  diff_avg (cOne (cR k)) (cOne (cRR k)) (fun _ h ↦ dRR k mem_one (subV h)) hr

theorem ode_eq (hr : r ∈ U) : J'' k r = B k r * J k r - A k r * J' k r := by
  have hv := subV hr
  have hi {f} (hf : ContinuousOn f box) := angle_int (cont_slice (cOne hf) hv)
  have hz := angular_zero (dTT k mem_one hv) (cont_slice (cOne (cTT k)) hv) (by simp [Y])
  rw [eq_sub_iff_add_eq]
  unfold J J' J'' avg
  rw [← add_zero (_ + _), ← zero_div (r^2), ← hz, ← sub_eq_zero]
  unfold atOne at hi ⊢
  combine_integrals hi, cK, cR, cTT, cRR
  simp [fun t ↦ equation k t mem_one hr]

theorem decreasing {f : ℝ → ℝ} (hc : ContinuousOn f V)
    (hd : ∀ r ∈ U, ∃ g, HasDerivAt f g r ∧ g ≤ 0) : AntitoneOn f V := by
  choose! g hg hs using hd
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico ..) hc
  · rw [interior_Ico]; exact fun r hr ↦ (hg r hr).hasDerivWithinAt
  · rwa [interior_Ico]

@[fun_prop] theorem cFactor : ContinuousOn (fun r : ℝ ↦ (1 - r^2)^k) V :=
  ContinuousOn.rpow_const (by fun_prop) fun _ h ↦ .inl (unit_sq h).ne'

/-- The integrating factor is `r (1-r²)^k`, zero at the origin. -/
theorem flux {f : ℝ → ℝ} (hc : ContinuousOn f V)
    (hd : ∀ r ∈ U, ∃ g, HasDerivAt f g r ∧ g + A k r * f r ≤ 0)
    (hr : r ∈ U) : f r ≤ 0 := by
  let p (r : ℝ) := r * (1 - r^2)^k
  have hp {x} hx : 0 < p x := mul_pos hx.1 (rpow_pos_of_pos (unit_sq (subV hx)) _)
  have h : AntitoneOn (fun x ↦ p x * f x) V := by
    apply decreasing (by fun_prop)
    intro x hx
    have ht := (unit_sq (subV hx)).ne'
    have dp : HasDerivAt p (p x * A k x) x := by
      differentiate
      norm_num [A, rpow_sub_one ht]
      grind
    obtain ⟨g,dg,hg⟩ := hd x hx
    exact ⟨_, dp.fun_mul dg, by nlinarith [mul_nonpos_of_nonneg_of_nonpos (hp hx).le hg]⟩
  exact nonpos_of_mul_nonpos_right (by simpa [p] using h (by simp) (subV hr) hr.1.le) (hp hr)

theorem J_mono : MonotoneOn (J k) V := by
  suffices AntitoneOn (fun x ↦ -J k x) V by simpa using this.neg
  apply decreasing (by fun_prop)
  intro r hr
  refine ⟨_,(dJ k hr).neg,flux (f := -J' k) k (by fun_prop) ?_ hr⟩
  intro x hx
  refine ⟨_,(dJ' k hx).neg,?_⟩
  have h := unit_sq (subV hx)
  have : 0 ≤ B k x * J k x := by
    simp [B,J,avg,atOne,K_eq]; positivity
  simp_all [ode_eq k hx]

theorem J_pos (hr : r ∈ V) : 0 < J k r :=
  lt_of_lt_of_le (by simp) (J_mono k (by simp) hr hr.1)

theorem equal_zero {f : ℝ → ℝ} (hc : ContinuousOn f V)
    (hd : ∀ x ∈ U, HasDerivAt f 0 x) (hr : r ∈ U) : f r = f 0 := by
  obtain ⟨x,_,hx⟩ := exists_hasDerivAt_eq_slope f 0 hr.1
    (hc.mono (Icc_subset_Ico_right hr.2)) (fun _ h ↦ hd _ (Ioo_subset_Ioo_right hr.2.le h))
  simpa [sub_eq_zero,hr.1.ne'] using hx.symm

theorem complement α (hr : r ∈ U) :
    tail α r * J (α+2) r = J (-α) r := by
  let k := α+2
  let l := -α
  let W x := (1 - x^2) * (J' k x * J l x - J k x * J' l x) -
    2*(α+1)*x * (J k x * J l x)
  have hw {r} (hr : r ∈ U) : W r = 0 := by
    have h := equal_zero (f := fun x ↦ x * W x) (by fun_prop) ?_ hr
    · grind
    intro x hx
    have := unit_sq (subV hx)
    differentiate dJ dJ'
    norm_num [fun m ↦ ode_eq m hx,A,B]
    grind
  have hn x (hx : x ∈ V) := (J_pos l hx).ne'
  have hc := ((cFactor (α+1)).mul (cJ k)).div (cJ l) hn
  have he := equal_zero hc ?_ hr
  · simpa [tail] using (div_eq_iff (hn r (subV hr))).mp he
  intro x hx
  have ht := (unit_sq (subV hx)).ne'
  have := hn x (subV hx)
  differentiate dJ
  norm_num [rpow_add_one ht]
  grind

/-! ## Monotonicity of truncated circular means

For a mixture `F` put `u = F/J` and `W = Fᵣ J - F Jᵣ`. Rather than compute the
second derivatives of the quotient, integrate the radial current `φ'(u) W` for
a smooth increasing concave `φ`. Its divergence has a good sign, and its angular
part integrates to zero. Finally pass to the upper truncation by continuity.
-/

variable (ε c x : ℝ)

abbrev cap := (x + c - √((x-c)^2 + ε^2))/2
def slope := (1 - (x-c) / √((x-c)^2 + ε^2))/2
def curve := -(ε^2)/(2 * √((x-c)^2 + ε^2)^3)

variable {ε : ℝ} (he : 0 < ε)
include he
theorem dcap : HasDerivAt (cap ε c) (slope ε c x) x := by
  unfold slope; differentiate; ring

theorem dslope : HasDerivAt (slope ε c) (curve ε c x) x := by
  unfold curve; differentiate
  grind

theorem slope_pos : 0 ≤ slope ε c x := by
  unfold slope; field_simp; rw [zero_mul, zero_mul]
  exact sub_nonneg.mpr (le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))

omit he

@[simp] theorem cap_zero : cap 0 c x = min x c := by
  simp [cap, sqrt_sq_eq_abs, abs_sub_comm x c, ← two_nsmul_inf_eq_add_sub_abs_sub]

variable {μ : Measure ℂ} [IsFiniteMeasure μ] (hm : ∀ᵐ w ∂μ, w ∈ sources)

def ratio (μ : Measure ℂ) k p := mix μ (K k) p / J k p.1

include hm

@[fun_prop] theorem cMix {f} (h : ContinuousOn f box) : ContinuousOn (mix μ f) strip :=
  cont_int (isCompact_closedBall ..) hm (by rw [strip, prod_univ]; exact isLocallyClosed_Ico.preimage continuous_fst) h

@[fun_prop] theorem cRatio : ContinuousOn (ratio μ k) strip :=
  (cMix hm (cK k)).div₀ ((cJ k).comp continuous_fst.continuousOn fun _ hp ↦ hp.1)
    fun _ hp ↦ (J_pos k hp.1).ne'

include he in
set_option maxHeartbeats 1400000 in
theorem smooth_mean : AntitoneOn (avg fun p ↦ cap ε c (ratio μ k p)) V := by
  let f := mix μ (K k)
  let fr := mix μ (R k)
  let ft := mix μ (T k)
  let u := ratio μ k
  let W p := fr p * J k p.1 - f p * J' k p.1
  let G p := slope ε c (u p) * W p
  let H p := curve ε c (u p) * (W p / J k p.1^2) * W p +
    slope ε c (u p) * (mix μ (RR k) p * J k p.1 - f p * J'' k p.1)
  have mp : MapsTo Prod.fst strip V := by simp [MapsTo]
  have cn : ∀ p ∈ strip, J k p.1 ^ 2 ≠ 0 := fun _ h ↦ pow_ne_zero _ (J_pos k h.1).ne'
  have cs := continuous_iff_continuousAt.mpr fun x ↦ (dslope c x he).continuousAt
  have cc : Continuous (curve ε c) := by unfold curve; fun_prop (disch := intro; positivity)
  have cg : ContinuousOn G strip := by fun_prop
  have ch : ContinuousOn H strip := by fun_prop
  have cu : ContinuousOn (fun p ↦ cap ε c (u p)) strip := by fun_prop
  have nh {r} (hr : r ∈ U) t : strip ∈ 𝓝 (r,t) := prod_mem_nhds (Ico_mem_nhds hr.1 hr.2) univ_mem
  have radial {r} (hr : r ∈ U) t :=
    let dr := diff_int (isCompact_closedBall ..) hm (continuous_id.prodMk continuous_const) (nh hr t)
    let df := dr (cK k) (cR k) fun _ h _ hw ↦ dR k hw h.1 t
    let dfr := dr (cR k) (cRR k) fun _ h _ hw ↦ dRR k hw h.1 t
    And.intro (df.fun_div (dJ k hr) (J_pos k (subV hr)).ne') (And.intro df dfr)
  apply decreasing (cont_avg cu)
  intro r hr
  refine ⟨_,diff_avg cu (G := fun p ↦ G p / J k p.1^2) (by fun_prop)
    (fun _ h t ↦ ((dcap c _ he).comp _ (radial h t).1).congr_deriv (by ring!)) hr,?_⟩
  simp [avg, integral_div]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  apply flux k (cont_avg cg) _ hr
  intro r hr
  refine ⟨_, diff_avg cg ch ?_ hr, ?_⟩
  · intro r h t
    obtain ⟨du,df,dfr⟩ := radial h t
    exact (((dslope c _ he).comp _ du).fun_mul
      ((dfr.fun_mul (dJ k h)).fun_sub (df.fun_mul (dJ' k h)))).congr_deriv
      (by ring!)
  have h := subV hr
  have hp := J_pos k h
  let Z p := curve ε c (u p) * (ft p / J k p.1) * ft p +
    slope ε c (u p) * mix μ (TT k) p
  have cz := cont_slice (F := Z) (by fun_prop (disch := grind)) h
  have hz : (∫ t, Z (r,t) ∂angle) = 0 := by
    apply angular_zero (f := fun t ↦ slope ε c (u (r,t)) * ft (r,t)) _ cz
    · simp [u,ft,ratio,mix,T,K,d,X,Y]
    intro t
    have da := diff_int (isCompact_closedBall ..) hm (continuous_const.prodMk continuous_id) (nh hr t)
    have dt := da (cK k) (cT k) fun _ _ _ hw ↦ dT k hw h _
    have dtt := da (cT k) (cTT k) fun _ _ _ hw ↦ dTT k hw h _
    exact ((dslope c _ he).comp _ (dt.div_const (J k r))).fun_mul dtt
  unfold avg
  conv_lhs => rw [← add_zero (_+_), ← mul_zero (J k r / r^2), ← hz]
  combine_integrals angle_int, cz, cont_slice, ch, cg, h
  apply integral_nonpos
  intro t
  have h1 := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (slope_pos c (u (r,t)) he) hp.le) (mix_le k hm hr t)
  have h2 : curve ε c (u (r,t)) * (W (r,t)^2 / J k r^2 + ft (r,t)^2 / r^2) ≤ 0 := by
    unfold curve; rw [neg_div, neg_mul, neg_nonpos]; positivity
  refine le_trans (le_of_eq ?_) (add_nonpos h2 h1)
  grind [ode_eq]

theorem cap_mean : AntitoneOn (avg fun p ↦ min (ratio μ k p) c) V := by
  intro r hr R hR hle
  have hc {r} (h : r ∈ V) :
      Continuous (fun e ↦ avg (fun p ↦ cap e c (ratio μ k p)) r) := by
    have cu := cont_slice (cRatio k hm) h
    apply continuousOn_univ.mp
    apply cont_int isCompact_Icc ae_angle isOpen_univ.isLocallyClosed
      (F := fun p ↦ cap p.1 c (ratio μ k (r,p.2)))
    have := cu.comp continuous_snd (X := ℝ × ℝ)
    fun_prop
  simpa using le_on_closure (s := Ioi (0 : ℝ)) (fun e he ↦ smooth_mean k c he hm hr hR hle)
    (hc hR).continuousOn (hc hr).continuousOn (x := 0) (by simp)

end BergmanWeakType.Weighted
