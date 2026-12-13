module
public import Mathlib

@[expose] public section
noncomputable section
namespace PottsDiscontinuity.Bethe

open Real Finset Filter Topology Set
open MeasureTheory (volume)
open scoped Classical
open intervalIntegral

abbrev band := Set.Icc (-π) π

structure Smooth (f : ℝ → ℝ) (M : ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ f band
  fst : ∀ x ∈ band, |deriv f x| ≤ M
  snd : ∀ x ∈ band, |deriv (deriv f) x| ≤ M

variable {f g D : ℝ → ℝ} {M C δ : ℝ}

lemma Smooth.nonneg (h : Smooth f M) : 0 ≤ M :=
  (abs_nonneg _).trans (h.fst π ⟨by linarith [pi_pos],le_rfl⟩)

lemma Smooth.bound {M : ℝ} (hf : ∀ x ∈ band, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ band, |deriv f x| ≤ M) {a b} (ha : a ∈ band) (hb : b ∈ band) :
    |f b - f a| ≤ M * |b - a| := by
  simpa using (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le hf (by simpa using hf') ha hb

lemma Smooth.taylor (h : Smooth f M) {a b} (ha : a ∈ band) (hb : b ∈ band) :
    |f b - f a - deriv f a * (b-a)| ≤ M * (b-a)^2 := by
  let g := fun t => f t - f a - deriv f a * (t-a)
  have sub := Set.uIcc_subset_Icc ha hb
  have hD (x) (hx : x ∈ Set.uIcc a b) : HasDerivAt g (deriv f x - deriv f a) x := by
    simpa [g] using! (((h.analytic x (sub hx)).differentiableAt.hasDerivAt.sub_const (f a)).sub
      (((hasDerivAt_id' x).sub_const a).const_mul (deriv f a)))
  have h' (x) (hx : x ∈ Set.uIcc a b) : ‖deriv f x - deriv f a‖ ≤ M * |b-a| := by
    rw [norm_eq_abs]
    apply le_trans (Smooth.bound (f := deriv f) (fun t ht => (h.analytic t ht).deriv.differentiableAt)
      h.snd ha (sub hx))
    exact mul_le_mul_of_nonneg_left (by grind [Set.mem_uIcc]) h.nonneg
  have := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hD x hx).hasDerivWithinAt) h' Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [g,abs_mul_abs_self, mul_assoc,sq] using this

structure CircleMap (D : ℝ → ℝ) (δ C : ℝ) : Prop extends Smooth D C where
  pos : 0 < δ
  lower : ∀ x ∈ band, δ ≤ deriv D x
  left : D (-π) = -π
  right : D π = π

lemma CircleMap.growth (h : CircleMap D δ C) {a b} (ha : a ∈ band) (hb : b ∈ band) :
    δ * |b - a| ≤ |D b - D a| := by
  wlog hab : a < b generalizing a b
  · rcases lt_or_eq_of_le (le_of_not_gt hab) with h'|h'
    · simpa [abs_sub_comm] using this hb ha h'
    simp [h']
  have h' (x) (hx : x ∈ Set.Icc a b) :=
    (h.analytic x (Set.Icc_subset_Icc ha.1 hb.2 hx)).differentiableAt
  obtain ⟨x,hx,hx'⟩ := exists_deriv_eq_slope D hab (fun t ht => (h' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h' t (Set.Ioo_subset_Icc_self ht)).differentiableWithinAt)
  rw [abs_of_pos (sub_pos.mpr hab)]
  have := h.lower x (Set.Icc_subset_Icc ha.1 hb.2 (Set.Ioo_subset_Icc_self hx))
  exact ((le_div_iff₀ (sub_pos.mpr hab)).mp (this.trans_eq hx')).trans (le_abs_self _)

lemma CircleMap.strict (h : CircleMap D δ C) : StrictMonoOn D band := by
  exact strictMonoOn_of_deriv_pos (convex_Icc _ _) h.analytic.continuousOn
    fun x hx => h.pos.trans_le (h.lower x (interior_subset hx))

lemma CircleMap.hit (h : CircleMap D δ C) {y} (hy : y ∈ band) : ∃ x ∈ band, D x = y := by
  apply intermediate_value_Icc (by linarith [pi_pos]) h.analytic.continuousOn
  rwa [h.left,h.right]

lemma CircleMap.approx (h : CircleMap D δ C) (hf : Smooth f M) {a b} (ha : a ∈ band) (hb : b ∈ band) :
    |f b - f a - deriv f a / deriv D a * (D b-D a)| ≤
      (M + M / δ * C) / δ^2 * (D b-D a)^2 := by
  have hp := h.pos
  have hd := h.lower a ha
  have hd' : 0 < deriv D a := by linarith
  have hm := hf.nonneg
  have hc := h.nonneg
  let d := deriv f a / deriv D a
  have hd₀ : |d| ≤ M / δ := by
    unfold d
    rw [abs_div,abs_of_pos hd']
    gcongr
    exact hf.fst a ha
  have h1 := hf.taylor ha hb
  have h2 := h.taylor ha hb
  have h3 := mul_le_mul hd₀ h2 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h3
  have h4 := (abs_sub _ _).trans (add_le_add h1 h3)
  rw [show d * (D b - D a - deriv D a * (b-a)) =
      deriv f a / deriv D a * (D b - D a) - deriv f a * (b-a) by unfold d; field_simp] at h4
  rw [show f b - f a - deriv f a * (b-a) -
      (deriv f a / deriv D a * (D b - D a) - deriv f a * (b-a)) = _ from sub_sub_sub_cancel_right ..] at h4
  apply h4.trans
  have h5 := pow_le_pow_left₀ (by positivity) (h.growth ha hb) 2
  rw [mul_pow,sq_abs,sq_abs] at h5
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h5 (show 0 ≤ M*δ + M*C by positivity)]

/-- Midpoint rule in nonuniform coordinates. -/
private lemma cell (h : CircleMap D δ C) (hf : Smooth f M) {a b x y v : ℝ}
    (ha : a ∈ band) (hb : b ∈ band) (hx : x ∈ band) (h₁ : D a = y - v)
    (h₂ : D b = y + v) (h₃ : D x = y) (hv : 0 < v) :
    |(∫ z in a..b, f z * deriv D z) - 2*v*f x| ≤
      (M + M / δ * C) / δ^2 * v^2 * (2*v) := by
  have hab : a ≤ b := (h.strict.le_iff_le ha hb).mp (by linarith)
  let p := deriv f x / deriv D x
  let l t := f x + p * (t-y)
  have hL : Continuous l := by unfold l; fun_prop
  have sub : Set.Icc a b ⊆ band := Set.Icc_subset_Icc ha.1 hb.2
  have hd : ContinuousOn (deriv D) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact fun z hz => (h.analytic z (sub hz)).deriv.continuousAt.continuousWithinAt
  have ha' : ∀ z ∈ Set.uIcc a b, HasDerivAt D (deriv D z) z := by
    rw [Set.uIcc_of_le hab]
    exact fun z hz => (h.analytic z (sub hz)).differentiableAt.hasDerivAt
  have hint : (∫ z in a..b, (l ∘ D) z * deriv D z) = 2*v*f x := by
    rw [intervalIntegral.integral_comp_mul_deriv ha' hd hL,h₁,h₂]
    unfold l
    rw [integral_add intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop),
      integral_const,integral_const_mul,intervalIntegral.integral_sub
        ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _) intervalIntegrable_const,integral_const, integral_id]
    simp; ring
  have hfc := hf.analytic.continuousOn.mono sub
  have hlc := hL.comp_continuousOn (h.analytic.continuousOn.mono sub)
  have hdc := hd
  rw [Set.uIcc_of_le hab] at hdc
  have hf'  : IntervalIntegrable (fun x => f x * deriv D x) volume a b := (hfc.mul hdc).intervalIntegrable_of_Icc hab
  have hl'  : IntervalIntegrable (fun x => (l ∘ D) x * deriv D x) volume a b := (hlc.mul hdc).intervalIntegrable_of_Icc hab
  rw [← hint,← intervalIntegral.integral_sub hf' hl']
  let B := (M + M / δ * C) / δ^2
  have hR := intervalIntegral.integral_eq_sub_of_hasDerivAt ha' hd.intervalIntegrable
  rw [h₁,h₂,show y+v-(y-v)=2*v by ring] at hR
  rw [← hR, ← integral_const_mul]
  refine (abs_integral_le_integral_abs hab).trans (integral_mono_on hab
    (hf'.sub hl').abs (hd.intervalIntegrable.const_mul _) ?_)
  intro z hz
  have hd' := h.pos.le.trans (h.lower z (sub hz))
  have hbound : |D z - D x| ≤ v := by
    rw [abs_le]; constructor <;> linarith [h.strict.monotoneOn ha (sub hz) hz.1, h.strict.monotoneOn (sub hz) hb hz.2]
  simp only [Function.comp_apply,← sub_mul,abs_mul,abs_of_nonneg hd']
  apply mul_le_mul_of_nonneg_right _ hd'
  have e : f z - l (D z) = f z - f x - p * (D z - D x) := by unfold l; rw [h₃];ring
  rw [e]
  refine (h.approx hf hx (sub hz)).trans ?_
  have := h.pos
  have := hf.nonneg
  have := h.nonneg
  rw [← sq_abs (D z - D x)]
  gcongr

def grid (m j : ℕ) := (2*(j:ℝ)+1)* (π / m) - π

lemma grid_mem {j m : ℕ} (hj : j < m) : grid m j ∈ Set.Ioo (-π) π := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hj
  have hj' : (j:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hj
  unfold grid
  constructor <;> field_simp <;> linarith [pi_pos,mul_pos pi_pos (show 0 < (j:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left hj' pi_pos.le]

lemma CircleMap.pre (h : CircleMap D δ C) : ∃ G : ℝ → ℝ,
    (∀ y ∈ band, G y ∈ band ∧ D (G y) = y) ∧ ∀ x ∈ band, G (D x) = x := by
  choose! G hG hg using fun y hy => h.hit (y := y) hy
  refine ⟨G,fun y hy => ⟨hG y hy,hg y hy⟩,?_⟩
  intro x hx
  have hDx : D x ∈ band := by
    have hm := h.strict.monotoneOn
    exact ⟨h.left ▸ hm ⟨le_rfl,hx.1.trans hx.2⟩ hx hx.1,h.right ▸ hm hx ⟨hx.1.trans hx.2,le_rfl⟩ hx.2⟩
  exact h.strict.injOn (hG _ hDx) hx (hg _ hDx)

noncomputable def quadErr (δ C M : ℝ) := (M + M / δ * C) / δ^2 * π^2

theorem CircleMap.quad (h : CircleMap D δ C) (hf : Smooth f M) {m : ℕ} (hm : 0 < m)
    {G : ℝ → ℝ} (hG : ∀ y ∈ band, G y ∈ band ∧ D (G y) = y) :
    |(m:ℝ) / (2*π) * (∫ x in (-π)..π, f x * deriv D x) -
      ∑ j ∈ Finset.range m, f (G (grid m j))| ≤ quadErr δ C M / m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let v := π / m
  have hv : 0 < v := by unfold v; positivity
  let e (j : ℕ) := G (2*j*v-π)
  have he j (hj : j ≤ m) : e j ∈ band ∧ D (e j) = 2*j*v-π := by
    apply hG
    have ht : 2*(j:ℝ)*v ≤ 2*π := by
      calc _ ≤ 2*(m:ℝ)*v := by gcongr
           _ = 2*π := by dsimp [v];field_simp
    constructor <;> linarith [show 0 ≤ 2*(j:ℝ)*v by positivity]
  have he₀ : e 0 = -π := h.strict.injOn (he 0 (by omega)).1 (by simp [band,pi_pos.le])
    (by rw [(he 0 (by omega)).2,h.left]; simp)
  have hem : e m = π := h.strict.injOn (he m le_rfl).1 (by simp [band,pi_pos.le])
    (by rw [(he m le_rfl).2,h.right]; dsimp [v]; field_simp;ring)
  let F x := f x * deriv D x
  have hsum : (∑ j ∈ Finset.range m, ∫ x in e j..e (j+1), F x) = ∫ x in (-π)..π, F x := by
    suffices ∀ i < m, IntervalIntegrable F volume (e i) (e (i+1)) by
      rw [sum_integral_adjacent_intervals this,he₀,hem]
    intro i hi
    apply ContinuousOn.intervalIntegrable
    have hu := Set.uIcc_subset_Icc (he i hi.le).1 (he _ hi).1
    exact fun x hx => ((hf.analytic x (hu hx)).continuousAt.mul
      (h.analytic x (hu hx)).deriv.continuousAt).continuousWithinAt
  have hmid i (hi : i ∈ Finset.range m) :
      |(∫ z in e i..e (i+1), F z) - 2*v*f (G (grid m i))| ≤
        (M + M / δ * C) / δ^2 * v^2 * (2*v) := by
    have hl := mem_range.mp hi
    have hg := hG _ (Set.Ioo_subset_Icc_self (grid_mem hl))
    exact cell h hf (he i hl.le).1 (he _ hl).1 hg.1
      (by rw [(he i hl.le).2]; unfold grid v;ring)
      (by rw [(he _ hl).2]; unfold grid v;push_cast;ring) hg.2 hv
  have H := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hmid)
  rw [sum_sub_distrib,hsum,← mul_sum,sum_const,card_range,nsmul_eq_mul] at H
  have hk := mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (m:ℝ)/(2*π))
  rw [← abs_of_pos (show 0 < (m:ℝ)/(2*π) by positivity), ← abs_mul] at hk
  convert hk using 1
  · congr 1
    dsimp [v,F];field_simp
  · dsimp [quadErr,v];rw [abs_of_pos (by positivity)]
    field_simp

lemma Smooth.exists (h : AnalyticOnNhd ℝ f band) : ∃ M, Smooth f M := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (deriv f) band from fun x hx => (h x hx).deriv.continuousAt.continuousWithinAt)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (deriv (deriv f)) band from fun x hx => (h x hx).deriv.deriv.continuousAt.continuousWithinAt)
  exact ⟨max A B,h,fun x hx => (hA _ hx).trans (le_max_left ..),fun x hx => (hB _ hx).trans (le_max_right ..)⟩

lemma Smooth.add (hf : Smooth f M) (hg : Smooth g C) : Smooth (fun x => f x + g x) (M + C) := by
  have hd (x) (hx : x ∈ band) : deriv (fun x => f x + g x) =ᶠ[𝓝 x] fun z => deriv f z + deriv g z := by
    filter_upwards [(hf.analytic x hx).eventually_analyticAt,(hg.analytic x hx).eventually_analyticAt]
      with z hf hg using deriv_add hf.differentiableAt hg.differentiableAt
  refine ⟨fun x hx => (hf.analytic x hx).add (hg.analytic x hx),?_,?_⟩
  · intro x hx
    rw [(hd x hx).eq_of_nhds]
    exact (abs_add_le _ _).trans (add_le_add (hf.fst x hx) (hg.fst x hx))
  · intro x hx
    rw [(hd x hx).deriv_eq,deriv_fun_add (hf.analytic x hx).deriv.differentiableAt (hg.analytic x hx).deriv.differentiableAt]
    exact (abs_add_le _ _).trans (add_le_add (hf.snd x hx) (hg.snd x hx))

lemma Smooth.comp (hf : Smooth f M) (hg : Smooth g C) (h : MapsTo g band band) :
    Smooth (fun x => f (g x)) (M*C + M*C^2) := by
  have hm := hf.nonneg
  have hc := hg.nonneg
  refine ⟨fun x hx => (hf.analytic _ (h hx)).comp (hg.analytic _ hx),?_,?_⟩
  · intro x hx
    erw [deriv_comp _ (hf.analytic _ (h hx)).differentiableAt (hg.analytic _ hx).differentiableAt,abs_mul]
    exact (mul_le_mul (hf.fst _ (h hx)) (hg.fst _ hx) (abs_nonneg _) hm).trans
      (le_add_of_nonneg_right (by positivity))
  · intro x hx
    have ha := hf.analytic _ (h hx)
    have hb := hg.analytic _ hx
    have hd : deriv (fun z => f (g z)) =ᶠ[𝓝 x] fun z => deriv f (g z) * deriv g z := by
      filter_upwards [hb.continuousAt.eventually ha.eventually_analyticAt,hb.eventually_analyticAt]
        with z hf hg using deriv_comp _ hf.differentiableAt hg.differentiableAt
    erw [hd.deriv_eq,deriv_fun_mul (c := fun z => deriv f (g z)) (ha.deriv.differentiableAt.comp _ hb.differentiableAt)
      hb.deriv.differentiableAt,deriv_comp _ ha.deriv.differentiableAt hb.differentiableAt,add_comm]
    apply (abs_add_le ..).trans
    simp only [abs_mul,sq]
    rw [mul_assoc _ (|deriv g x|)]
    gcongr
    all_goals first |exact hf.fst _ (h hx)|exact hg.fst _ hx|exact hf.snd _ (h hx)|exact hg.snd _ hx

lemma Smooth.log (hf : Smooth f M) (hd : 0 < δ) (h : ∀ x ∈ band, δ ≤ f x) :
    Smooth (fun x => log (f x)) (M/δ + (M/δ)^2) := by
  have hm := hf.nonneg
  have h1 (x) (hx : x ∈ band) : |deriv f x / f x| ≤ M/δ := by
    rw [abs_div,abs_of_pos (hd.trans_le (h _ hx))]; gcongr
    · exact hf.fst _ hx
    · exact h x hx
  refine ⟨fun x hx => (hf.analytic x hx).log (hd.trans_le (h x hx)),?_,?_⟩
  · intro x hx
    rw [deriv.log (hf.analytic _ hx).differentiableAt (hd.trans_le (h x hx)).ne']
    exact (h1 _ hx).trans (le_add_of_nonneg_right (by positivity))
  · intro x hx
    have hne := (hd.trans_le (h x hx)).ne'
    have ha := hf.analytic x hx
    have hder : deriv (fun x => Real.log (f x)) =ᶠ[𝓝 x] fun x => deriv f x / f x := by
      filter_upwards [ha.eventually_analyticAt,ha.continuousAt.eventually_ne hne]
        with z hf hz using deriv.log hf.differentiableAt hz
    rw [hder.deriv_eq,deriv_fun_div ha.deriv.differentiableAt ha.differentiableAt hne,
      show (_ * f x - _ * _) / f x ^ 2 = deriv (deriv f) x / f x - (deriv f x / f x)^2 by
        field_simp]
    apply (abs_sub ..).trans
    rw [abs_pow,abs_div,abs_of_pos (hd.trans_le (h x hx))]
    gcongr
    · exact hf.snd _ hx
    · exact h _ hx
    · exact h1 _ hx

lemma slopeAnalytic {x : ℝ} (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (dslope f 0) x := by
  by_cases hx : x = 0
  · subst x
    obtain ⟨p,h⟩ := hf
    exact ⟨_,h.has_fpower_series_dslope_fslope⟩
  refine ((hf.sub (analyticAt_const (v := f 0))).div analyticAt_id hx).congr ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  rw [dslope_of_ne _ hy,slope_def_field,sub_zero]
  rfl

private lemma slope_deriv {x : ℝ} (hf : AnalyticAt ℝ f x) :
    deriv f x = dslope f 0 x + x * deriv (dslope f 0) x := by
  have he : f = fun t => f 0 + t * dslope f 0 t := by
    funext y
    have := sub_smul_dslope f 0 y
    simp only [smul_eq_mul,sub_zero] at this
    linarith
  conv_lhs => rw [he,deriv_const_add,deriv_fun_mul ((hasDerivAt_id' x).differentiableAt) (slopeAnalytic hf).differentiableAt]
  simp

private lemma slope_second {x : ℝ} (hf : AnalyticAt ℝ f x) :
    deriv (deriv f) x = 2 * deriv (dslope f 0) x + x * deriv (deriv (dslope f 0)) x := by
  have he : deriv f =ᶠ[𝓝 x] fun z => dslope f 0 z + z * deriv (dslope f 0) z :=
    hf.eventually_analyticAt.mono fun _ h => slope_deriv h
  have h := slopeAnalytic hf
  erw [he.deriv_eq,deriv_fun_add h.differentiableAt
    (((hasDerivAt_id' x).differentiableAt).mul h.deriv.differentiableAt),deriv_fun_mul ((hasDerivAt_id' x).differentiableAt) h.deriv.differentiableAt]
  simp; ring

private lemma slope_third {x : ℝ} (hf : AnalyticAt ℝ f x) :
    deriv (deriv (deriv f)) x = 3 * deriv (deriv (dslope f 0)) x + x * deriv (deriv (deriv (dslope f 0))) x := by
  have he : deriv (deriv f) =ᶠ[𝓝 x] fun z => 2 * deriv (dslope f 0) z + z * deriv (deriv (dslope f 0)) z :=
    hf.eventually_analyticAt.mono fun _ h => slope_second h
  have h := (slopeAnalytic hf).deriv
  erw [he.deriv_eq,deriv_fun_add (h.differentiableAt.const_mul 2)
    (((hasDerivAt_id' x).differentiableAt).mul h.deriv.differentiableAt),deriv_const_mul _ h.differentiableAt,
    deriv_fun_mul ((hasDerivAt_id' x).differentiableAt) h.deriv.differentiableAt]
  simp; ring

lemma zero_band : (0:ℝ) ∈ band := ⟨by linarith [pi_pos],pi_pos.le⟩

private lemma bound_by_euler {n : ℕ} (h : ∀ x ∈ band, DifferentiableAt ℝ f x)
    (hd : ∀ x ∈ band, |((n:ℝ)+1) * f x + x * deriv f x| ≤ M) (x) (hx : x ∈ band) :
    |f x| ≤ M := by
  by_cases he : x = 0
  · subst x
    have := hd 0 zero_band
    rw [zero_mul,add_zero,abs_mul,abs_of_pos (by positivity)] at this
    nlinarith [abs_nonneg (f 0),Nat.cast_nonneg (α := ℝ) n]
  have hm := (abs_nonneg _).trans (hd _ hx)
  let F y := y^(n+1) * f y
  have hF y (hy : y ∈ band) : HasDerivAt F
      (y^n * (((n:ℝ)+1) * f y + y * deriv f y)) y := by
    convert ((hasDerivAt_id' y).pow (n+1)).mul (h y hy).hasDerivAt using 1
    push_cast; simp; ring
  have hsub := Set.uIcc_subset_Icc zero_band hx
  have h1 := (convex_uIcc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hF y (hsub hy)).hasDerivWithinAt) (C := |x|^n * M)
    (by intro y hy
        rw [norm_eq_abs,abs_mul,abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (by grind [Set.mem_uIcc]) _)
          (hd y (hsub hy)) (abs_nonneg _) (by positivity))
    Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [F,norm_eq_abs,zero_pow (by omega : n+1 ≠ 0),zero_mul,sub_zero,abs_mul,abs_pow] at h1
  exact le_of_mul_le_mul_left (h1.trans_eq (by rw [pow_succ];ring)) (by positivity)

lemma Smooth.dslope (hf : Smooth f M) (hf' : Smooth (deriv f) C) : Smooth (dslope f 0) C := by
  have ha := fun x hx => slopeAnalytic (hf.analytic x hx)
  refine ⟨ha,bound_by_euler (n := 1) (fun x hx => (ha x hx).deriv.differentiableAt) ?_,
    bound_by_euler (n := 2) (fun x hx => (ha x hx).deriv.deriv.differentiableAt) ?_⟩
  · intro x hx
    simpa [slope_second (hf.analytic x hx), show (1:ℝ)+1=2 by norm_num] using hf'.fst x hx
  · intro x hx
    simpa [slope_third (hf.analytic x hx), show (2:ℝ)+1=3 by norm_num] using hf'.snd x hx

open Complex (I)

def phase (x : ℝ) := Complex.exp (x * I)
def logChord (x : ℝ) := Real.log ‖phase x - 1‖

lemma phase_inj : Set.InjOn phase (Set.Ioo (-π) π) := by
  intro x hx y hy h
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have ht := congrArg Complex.im hn
  simp at ht
  obtain ⟨a,b⟩ := hx
  obtain ⟨c,d⟩ := hy
  rcases lt_trichotomy n 0 with hn|rfl|hn
  · linarith [mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ -1 by exact_mod_cast (show n ≤ -1 by omega)) pi_pos.le]
  · simpa using ht
  · linarith [mul_le_mul_of_nonneg_right (show 1 ≤ (n:ℝ) by exact_mod_cast hn) pi_pos.le]

private lemma phase_grid_pow {m : ℕ} (hm : 0 < m) (j : ℕ) :
    phase (grid m j) ^ m = if Even m then -1 else 1 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [phase, ← Complex.exp_nat_mul]
  have eq : (m:ℂ) * (↑(grid m j) * I) =
      j * (2*π*I) + π*I + m * (-(π*I)) := by
    unfold grid; push_cast; field_simp;ring
  rw [eq,Complex.exp_add,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_nat_mul,
    Complex.exp_neg,Complex.exp_pi_mul_I,Complex.exp_two_pi_mul_I]
  split
  next he => simp [he.neg_one_pow]
  next ho => simp [(Nat.not_even_iff_odd.mp ho).neg_one_pow]

open Polynomial in
private lemma gridFactor {s : Finset ℂ} {m : ℕ} (hm : 0 < m) (hc : s.card = m)
    {c : ℂ} (h : ∀ z ∈ s, z^m = c) : (∏ z ∈ s, (X - Polynomial.C z)) = X^m-Polynomial.C c := by
  let p := X^m - Polynomial.C c
  have hmon : p.Monic := monic_X_pow_sub_C _ hm.ne'
  have hd : p.natDegree = m := natDegree_X_pow_sub_C ..
  have hsub : s.val ≤ p.roots := by
    apply (Multiset.le_iff_subset s.nodup).mpr
    intro z hz
    apply (mem_roots hmon.ne_zero).mpr
    simp [IsRoot,p,h z hz]
  have hr : s.val = p.roots := Multiset.eq_of_le_of_card_le hsub
    ((card_roots' _).trans (by simp [hd,hc]))
  have he := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by rw [← hr,hd];exact hc)
  rw [← hr] at he
  exact he

open Polynomial in
theorem grid_product {m : ℕ} (hm : 0 < m) :
    (∑ i ∈ Finset.range m, logChord (grid m i)) = Real.log (if Even m then 2 else m) := by
  let u i := phase (grid m i)
  have hu : Set.InjOn u (Finset.range m) := by
    intro i hi j hj he
    have h := phase_inj (grid_mem (mem_range.mp hi)) (grid_mem (mem_range.mp hj)) he
    unfold grid at h
    have hp : 0 < π / m := by positivity
    have he := mul_right_cancel₀ hp.ne' (sub_left_injective h)
    exact_mod_cast (show (i:ℝ)=j by linarith)
  let s := (Finset.range m).image u
  have hf := gridFactor (s := s) (c := if Even m then -1 else 1) hm
    (by rw [show s = (Finset.range m).image u from rfl,card_image_of_injOn hu,card_range]) (by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact phase_grid_pow hm i)
  have hprod : (∏ z ∈ s.erase 1, (1 - z)) = if Even m then (2:ℂ) else m := by
    split
    next he =>
      rw [ite_eq_left he] at hf
      have hn : 1 ∉ s := by
        intro h
        obtain ⟨i,_,hi⟩ := mem_image.mp h
        have := phase_grid_pow hm i
        change u i ^ m = _ at this
        norm_num [hi,he] at this
      rw [erase_eq_of_notMem hn]
      have := congrArg (eval 1) hf
      norm_num [eval_prod] at this ⊢;exact this
    next ho =>
      rw [ite_eq_right ho] at hf
      have hs : 1 ∈ s.val := by
        rw [← roots_prod_X_sub_C,hf,mem_roots (monic_X_pow_sub_C _ hm.ne').ne_zero]
        simp [IsRoot]
      have t := eval_multiset_prod_X_sub_C_derivative hs
      change eval 1 (derivative (∏ z ∈ s, (X - Polynomial.C z))) = ∏ z ∈ s.erase 1, (1 - z) at t
      rw [hf] at t
      simpa [derivative_X_pow] using t.symm
  have hlog := Real.log_prod (f := fun z : ℂ => ‖(1 : ℂ) - z‖) (s := s.erase 1)
    (fun z hz => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (mem_erase.mp hz).1.symm))
  rw [← norm_prod,hprod] at hlog
  have herase := Finset.sum_subset (f := fun z : ℂ => Real.log ‖(1 : ℂ) - z‖)
    (erase_subset (1:ℂ) s) (by
      intros z hz hn
      have : z=1 := by grind
      simp [this])
  rw [herase,show s = (Finset.range m).image u from rfl,sum_image hu] at hlog
  simp only [logChord,norm_sub_rev _ (1:ℂ)]
  change (∑ i ∈ Finset.range m, log ‖(1:ℂ) - u i‖) = _
  rw [← hlog]
  split <;> simp

lemma phase_periodic : Function.Periodic phase (2*π) := by
  intro x
  unfold phase
  push_cast
  rw [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

lemma circle_eq_band (f : ℂ → ℝ) :
    circleAverage f 0 1 = (2*π)⁻¹ * ∫ x in (-π)..π, f (phase x) := by
  have hp : Function.Periodic (fun x => f (phase x)) (2*π) := phase_periodic.comp f
  have he := hp.intervalIntegral_add_eq 0 (-π)
  rw [zero_add,show -π+2*π=π by ring] at he
  rw [← he]
  simp [circleAverage_def,circleMap,phase]

lemma integral_logChord : (∫ x in (-π)..π, logChord x) = 0 := by
  have he := circleAverage_log_norm_sub_const₁ (a := 1) norm_one
  rw [circle_eq_band] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

lemma logChord_ii : IntervalIntegrable logChord volume (-π) π := by
  have hp : Function.Periodic logChord (2*π) := phase_periodic.comp fun x => Real.log ‖x-1‖
  have he := hp.intervalIntegrable_iff (t₁ := 0) (t₂ := -π)
  rw [zero_add,show -π+2*π=π by ring] at he
  apply he.mp
  simpa [CircleIntegrable,logChord,phase,circleMap] using!
    (circleIntegrable_log_norm_sub_const (c := 0) (a := 1) 1)

def chordSlope := dslope (fun x => 2 * Real.sin (x/2)) 0

lemma chordSlope_zero : chordSlope 0 = 1 := by
  unfold chordSlope
  rw [dslope_same]
  simpa using (show HasDerivAt (fun x : ℝ => 2 * sin (x/2)) (2*(cos (0/2) * (1/2))) 0 from
    ((hasDerivAt_id' (0:ℝ)).div_const 2).sin.const_mul 2).deriv

lemma chordSlope_pos {x : ℝ} (h : x ∈ band) : 0 < chordSlope x := by
  obtain ⟨ha,hb⟩ := h
  by_cases hx : x = 0
  · rw [hx,chordSlope_zero]; norm_num
  simp only [chordSlope,dslope_of_ne _ hx,slope_def_field,zero_div,Real.sin_zero,mul_zero,sub_zero]
  rcases lt_or_gt_of_ne hx with hx|hx
  · have := Real.sin_neg_of_neg_of_neg_pi_lt (show x/2 < 0 by linarith) (by linarith [pi_pos])
    exact div_pos_of_neg_of_neg (by linarith) hx
  have := Real.sin_pos_of_pos_of_lt_pi (show 0 < x/2 by linarith) (by linarith [pi_pos])
  exact div_pos (by linarith) hx

def logSlope (x : ℝ) := Real.log (chordSlope x)

lemma logSlope_analytic : AnalyticOnNhd ℝ logSlope band := by
  intro x hx
  exact AnalyticAt.log (slopeAnalytic (analyticAt_const.mul (Real.analyticAt_sin.comp
    (analyticAt_id.div (analyticAt_const (v := (2:ℝ))) (by norm_num))))) (chordSlope_pos hx)

lemma logChord_eq {x : ℝ} (h : x ∈ band) : logChord x = Real.log x + logSlope x := by
  have h1 : ‖phase x - 1‖ = |2 * sin (x/2)| := by
    rw [← sq_eq_sq₀ (by positivity) (abs_nonneg _),sq_abs,Complex.sq_norm,phase]
    simp [Complex.normSq_apply,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
    nlinarith [Real.sin_sq_add_cos_sq x,Real.sin_sq_add_cos_sq (x/2),
      show cos x = 2*cos (x/2)^2 - 1 by rw [← Real.cos_two_mul];ring_nf]
  rw [logChord,h1, Real.log_abs,logSlope]
  by_cases hx : x = 0
  · simp [hx,chordSlope_zero]
  rw [← Real.log_mul hx (chordSlope_pos h).ne']
  have he := sub_smul_dslope (fun t => 2 * sin (t/2)) 0 x
  simp only [smul_eq_mul,zero_div,sin_zero,mul_zero,sub_zero] at he
  rw [chordSlope,he]

lemma CircleMap.maps (h : CircleMap D δ C) : MapsTo D band band := by
  intro x hx
  have hm := h.strict.monotoneOn
  exact ⟨h.left ▸ hm ⟨le_rfl,hx.1.trans hx.2⟩ hx hx.1,h.right ▸ hm hx ⟨hx.1.trans hx.2,le_rfl⟩ hx.2⟩

lemma CircleMap.slope_lower (h : CircleMap D δ C) (hD : D 0 = 0) {x : ℝ} (hx : x ∈ band) :
    δ ≤ dslope D 0 x := by
  by_cases hx' : x = 0
  · rw [hx',dslope_same]; exact h.lower _ zero_band
  rw [dslope_of_ne _ hx',slope_def_field,hD,sub_zero,sub_zero]
  have ha := h.growth zero_band hx
  rw [hD,sub_zero,sub_zero] at ha
  rcases lt_or_gt_of_ne hx' with h'|h'
  · have : D x < 0 := (h.strict hx zero_band h').trans_eq hD
    rw [abs_of_neg h',abs_of_neg this] at ha
    exact (le_div_iff_of_neg h').mpr (by linarith)
  · have : 0 < D x := hD ▸ (h.strict zero_band hx h')
    rw [abs_of_pos h',abs_of_pos this] at ha
    exact (le_div_iff₀ h').mpr ha

def regularized (f D : ℝ → ℝ) (x : ℝ) :=
  f x - logSlope x + (logSlope (D x) + log (dslope D 0 x)) - logChord (D x)

lemma regularized_eq (h : CircleMap D δ C) (hD : D 0 = 0) {x : ℝ} (hx : x ∈ band)
    (hne : x ≠ 0) : regularized f D x = f x - logChord x := by
  have hd := sub_smul_dslope D 0 x
  simp only [sub_zero,hD,smul_eq_mul] at hd
  rw [regularized, logChord_eq hx, logChord_eq (h.maps hx),← hd,
    Real.log_mul hne (h.pos.trans_le (h.slope_lower hD hx)).ne']
  rw [hd];ring

lemma regularized_zero (hD : D 0 = 0) : regularized f D 0 = f 0 + log (deriv D 0) := by
  simp [regularized,hD,dslope_same,logChord,phase];ring

lemma Icc_band : Set.uIcc (-π) π = band := uIcc_of_le (by linarith [pi_pos])
lemma CircleMap.dc (h : CircleMap D δ C) : ContinuousOn (deriv D) (Set.uIcc (-π) π) := by
  rw [Icc_band]; exact fun x hx => (h.analytic x hx).deriv.continuousAt.continuousWithinAt

/-- The pullback of the logarithmic singularity has exactly zero mean.
Its values on the grid sum to the finite-size correction, including the middle root. -/
theorem regularized_quadrature (hf : AnalyticOnNhd ℝ f band) (δ C : ℝ) :
    ∃ K : ℝ, ∀ {D}, CircleMap D δ C → D 0 = 0 → Smooth (deriv D) C →
    ∀ {m : ℕ}, 0 < m → ∀ G : ℝ → ℝ, (∀ y ∈ band, G y ∈ band ∧ D (G y) = y) →
    |(m:ℝ)/(2*π) * (∫ x in (-π)..π, (f x - logChord x) * deriv D x) -
      (∑ j ∈ Finset.range m, regularized f D (G (grid m j))) -
      log (if Even m then 2 else m)| ≤ K/m := by
  obtain ⟨A,hA⟩ := Smooth.exists (show AnalyticOnNhd ℝ (fun x => f x - logSlope x) band from
    fun x hx => (hf x hx).sub (logSlope_analytic x hx))
  obtain ⟨B,hB⟩ := Smooth.exists logSlope_analytic
  refine ⟨quadErr δ C (A + ((B*C+B*C^2)+(C/δ+(C/δ)^2))), ?_⟩
  intro D h hD h' m hm G hG
  let R x := f x - logSlope x + (logSlope (D x) + log (dslope D 0 x))
  have hr : Smooth R _ := hA.add ((hB.comp h.toSmooth h.maps).add
    ((h.toSmooth.dslope h').log h.pos (fun _ hx => h.slope_lower hD hx)))
  have hzero : (∫ x in (-π)..π, (logChord ∘ D) x * deriv D x) = 0 := by
    have le : -π ≤ π := by linarith [pi_pos]
    rw [integral_comp_mul_deriv_of_deriv_nonneg, h.left,h.right,integral_logChord]
    · rw [Icc_band]; exact h.analytic.continuousOn
    · rw [min_eq_left le,max_eq_right le]
      exact fun x hx => (h.analytic x (Set.Ioo_subset_Icc_self hx)).differentiableAt.hasDerivAt
    · rw [min_eq_left le,max_eq_right le]
      exact fun x hx => h.pos.le.trans (h.lower _ (Set.Ioo_subset_Icc_self hx))
  have hi : (∫ x in (-π)..π, R x * deriv D x) = ∫ x in (-π)..π, (f x - logChord x) * deriv D x := by
    apply sub_eq_zero.mp
    rw [← integral_sub]
    · refine Eq.trans (integral_congr_ae ?_) hzero
      filter_upwards [MeasureTheory.Measure.ae_ne volume (0:ℝ)] with x hx hx'
      have hb := Set.uIoc_subset_uIcc hx'
      rw [Icc_band] at hb
      have e : R x - logChord (D x) = f x - logChord x := regularized_eq h hD hb hx
      rw [← e];simp;ring
    · exact (hr.analytic.continuousOn.mono Icc_band.subset).intervalIntegrable.mul_continuousOn h.dc
    · exact ((hf.continuousOn.mono Icc_band.subset).intervalIntegrable.sub logChord_ii).mul_continuousOn h.dc
  have hh := h.quad hr hm hG
  rw [hi] at hh
  change |(_ : ℝ) - (∑ j ∈ Finset.range m, (R (G (grid m j)) - logChord (D (G (grid m j))))) - _| ≤ _
  rw [sum_sub_distrib,sum_congr rfl (s₁ := Finset.range m) (f := fun j => logChord (D (G (grid m j))))
    (g := fun j => logChord (grid m j)) (by intro i hi;rw [(hG _ (Set.Ioo_subset_Icc_self
      (grid_mem (mem_range.mp hi)))).2]),grid_product hm]
  convert hh using 2
  ring
