module

public import AnalyticESC.Defs

@[expose] public section

namespace AnalyticESC

open Set Metric Filter Topology

instance : Nonempty I := ⟨⟨0, le_rfl, zero_le_one⟩⟩

theorem isCompact_image_I : IsCompact (((↑) : ℝ → ℂ) '' I) :=
  isCompact_Icc.image Complex.continuous_ofReal

theorem nbhd_eq_thickening (δ : ℝ) : nbhd δ = thickening δ (((↑) : ℝ → ℂ) '' I) := by
  ext z; simp [nbhd, Challenge.nbhd, mem_thickening_iff, dist_eq_norm]

theorem isOpen_nbhd (δ : ℝ) : IsOpen (nbhd δ) := by rw [nbhd_eq_thickening]; exact isOpen_thickening

theorem convex_nbhd (δ : ℝ) : Convex ℝ (nbhd δ) := by
  rw [nbhd_eq_thickening]; exact ((convex_Icc (0 : ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap).thickening δ

theorem isPreconnected_nbhd (δ : ℝ) : IsPreconnected (nbhd δ) := (convex_nbhd δ).isPreconnected

theorem isCompact_closure_nbhd (δ : ℝ) : IsCompact (closure (nbhd δ)) := by
  rw [nbhd_eq_thickening]; exact isCompact_image_I.isBounded.thickening.isCompact_closure

theorem ofReal_mem_nbhd {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : x ∈ I) : (x : ℂ) ∈ nbhd δ :=
  ⟨x, hx, by simpa⟩

theorem ball_subset_nbhd {δ x : ℝ} (hx : x ∈ I) : ball (x : ℂ) δ ⊆ nbhd δ := fun _ hz =>
  ⟨x, hx, by simpa [mem_ball, dist_eq_norm] using hz⟩

theorem nbhd_mono {δ δ' : ℝ} (h : δ ≤ δ') : nbhd δ ⊆ nbhd δ' := fun _ ⟨x, hx, hzx⟩ =>
  ⟨x, hx, hzx.trans_le h⟩

theorem zero_mem_closure_nbhd {δ : ℝ} (hδ : 0 < δ) : (0 : ℂ) ∈ closure (nbhd δ) :=
  subset_closure (by simpa using ofReal_mem_nbhd hδ (x := 0) ⟨le_rfl, zero_le_one⟩)

theorem closure_nbhd_subset {δ δ' : ℝ} (h : δ < δ') : closure (nbhd δ) ⊆ nbhd δ' := by
  rw [nbhd_eq_thickening, nbhd_eq_thickening]
  rcases le_or_gt δ' 0 with h' | h'
  · simp [thickening_of_nonpos (h.le.trans h')]
  · exact (closure_thickening_subset_cthickening δ _).trans (cthickening_subset_thickening' h' h _)

theorem exists_mem_I_norm_sub_le_of_mem_closure_nbhd {δ : ℝ} (hδ : 0 ≤ δ) {z : ℂ}
    (hz : z ∈ closure (nbhd δ)) : ∃ x ∈ I, ‖z - x‖ ≤ δ := by
  rw [nbhd_eq_thickening] at hz
  have h := closure_thickening_subset_cthickening δ _ hz
  rw [isCompact_image_I.cthickening_eq_biUnion_closedBall hδ] at h
  obtain ⟨_, ⟨x, hx, rfl⟩, hzx⟩ := mem_iUnion₂.1 h
  exact ⟨x, hx, mem_closedBall_iff_norm.1 hzx⟩

theorem InClass.of_deriv {ε : ℝ} (hε : 0 < ε) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (nbhd (2 * ε)))
    (him : ∀ x : ℝ, (x : ℂ) ∈ nbhd (2 * ε) → (f x).im = 0)
    (hI : ∀ x ∈ I, (f x).re ∈ I)
    (hne : ∀ z ∈ closure (nbhd ε), deriv f z ≠ 0)
    (hlt : ∀ z ∈ closure (nbhd ε), ‖deriv f z‖ < 1) : InClass ε f := by
  refine ⟨hd, him, hI, fun z hz => ?_, hne, hlt⟩
  have hsub : closure (nbhd ε) ⊆ nbhd (2 * ε) := closure_nbhd_subset (by linarith)
  obtain ⟨w, hw, hmax⟩ := (isCompact_closure_nbhd ε).exists_isMaxOn ⟨0, zero_mem_closure_nbhd hε⟩
    (((hd.deriv (isOpen_nbhd _)).continuousOn.mono hsub).norm)
  obtain ⟨x, hx, hzx⟩ := exists_mem_I_norm_sub_le_of_mem_closure_nbhd hε.le hz
  have hmv := (convex_nbhd ε).closure.norm_image_sub_le_of_norm_deriv_le
    (fun _ hy => hd.differentiableAt ((isOpen_nbhd _).mem_nhds (hsub hy)))
    (fun _ hy => hmax hy) (subset_closure (ofReal_mem_nbhd hε hx)) hz
  refine ball_subset_nbhd (hI x hx) (mem_ball_iff_norm.2 ?_)
  rw [← (Complex.ext rfl (by simp [him x (ofReal_mem_nbhd (by linarith) hx)]) : f x = ((f x).re : ℂ))]
  exact hmv.trans_lt ((mul_le_mul_of_nonneg_left hzx (norm_nonneg _)).trans_lt (by simpa using mul_lt_mul_of_pos_right (hlt w hw) hε))

theorem hasDerivAt_re_ofReal {g : ℂ → ℂ} {x : ℝ} (hg : DifferentiableAt ℂ g x) :
    HasDerivAt (fun t : ℝ => (g t).re) (deriv g x).re x := hg.hasDerivAt.real_of_complex

theorem isOpen_setOf_ofReal_mem {U : Set ℂ} (hU : IsOpen U) : IsOpen {t : ℝ | (t : ℂ) ∈ U} :=
  hU.preimage Complex.continuous_ofReal

theorem im_deriv_eq_zero {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ U → (g t).im = 0) {x : ℝ} (hx : (x : ℂ) ∈ U) :
    (deriv g x).im = 0 :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hg.differentiableAt (hU.mem_nhds hx)).hasDerivAt.comp_ofReal).unique
    ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono ((isOpen_setOf_ofReal_mem hU).mem_nhds hx) fun t ht => hreal t ht))

namespace IFS

variable {N : ℕ} {ε : ℝ} (Φ : IFS N ε)

theorem mem (Φ : IFS N ε) {x : ℝ} (hx : x ∈ I) : (x : ℂ) ∈ nbhd ε := ofReal_mem_nbhd Φ.ε_pos hx

theorem cl (Φ : IFS N ε) {x : ℝ} (hx : x ∈ I) : (x : ℂ) ∈ closure (nbhd ε) := subset_closure (Φ.mem hx)

theorem nbhd_subset_two (Φ : IFS N ε) : nbhd ε ⊆ nbhd (2 * ε) := nbhd_mono (by linarith [Φ.ε_pos])

theorem closure_nbhd_subset_two (Φ : IFS N ε) : closure (nbhd ε) ⊆ nbhd (2 * ε) := closure_nbhd_subset (by linarith [Φ.ε_pos])

theorem differentiableOn_f (i : Fin N) : DifferentiableOn ℂ (Φ.f i) (nbhd (2 * ε)) :=
  (Φ.inClass i).differentiableOn

theorem differentiableAt_f (i : Fin N) {z : ℂ} (hz : z ∈ closure (nbhd ε)) :
    DifferentiableAt ℂ (Φ.f i) z :=
  (Φ.differentiableOn_f i).differentiableAt ((isOpen_nbhd _).mem_nhds (Φ.closure_nbhd_subset_two hz))

theorem im_f_ofReal (i : Fin N) {t : ℝ} (ht : (t : ℂ) ∈ nbhd (2 * ε)) : (Φ.f i t).im = 0 :=
  (Φ.inClass i).im_eq_zero t ht

private theorem continuousOn_norm_deriv_f (i : Fin N) :
    ContinuousOn (fun z => ‖deriv (Φ.f i) z‖) (closure (nbhd ε)) :=
  (((Φ.differentiableOn_f i).deriv (isOpen_nbhd _)).continuousOn.mono Φ.closure_nbhd_subset_two).norm

theorem cmax_nonneg : 0 ≤ Φ.cmax :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _

theorem cmax_lt_one : Φ.cmax < 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Challenge.cmax]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nonempty (closure (nbhd ε)) := ⟨⟨0, zero_mem_closure_nbhd Φ.ε_pos⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin N => ⨆ z : closure (nbhd ε), ‖deriv (Φ.f i) z‖)
  obtain ⟨z, hz, hm⟩ := (isCompact_closure_nbhd ε).exists_isMaxOn ⟨0, zero_mem_closure_nbhd Φ.ε_pos⟩ (Φ.continuousOn_norm_deriv_f i)
  change (⨆ i, ⨆ z : closure (nbhd ε), ‖deriv (Φ.f i) z‖) < 1
  rw [← hi]; exact (ciSup_le fun w => hm w.2).trans_lt ((Φ.inClass i).norm_deriv_lt_one z hz)

theorem norm_deriv_le_cmax (i : Fin N) {z : ℂ} (hz : z ∈ closure (nbhd ε)) :
    ‖deriv (Φ.f i) z‖ ≤ Φ.cmax :=
  (le_ciSup (by rw [← image_eq_range (fun z => ‖deriv (Φ.f i) z‖)]; exact (isCompact_closure_nbhd ε).bddAbove_image (Φ.continuousOn_norm_deriv_f i)) ⟨z, hz⟩).trans
    (le_ciSup (f := fun i => ⨆ z : closure (nbhd ε), ‖deriv (Φ.f i) z‖) (finite_range _).bddAbove i)

theorem cmin_pos (hN : 0 < N) : 0 < Φ.cmin := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nonempty (closure (nbhd ε)) := ⟨⟨0, zero_mem_closure_nbhd Φ.ε_pos⟩⟩
  obtain ⟨i, hi⟩ := (range_nonempty (fun i : Fin N => ⨅ z : closure (nbhd ε), ‖deriv (Φ.f i) z‖)).csInf_mem (finite_range _)
  obtain ⟨z, hz, hm⟩ := (isCompact_closure_nbhd ε).exists_isMinOn ⟨0, zero_mem_closure_nbhd Φ.ε_pos⟩ (Φ.continuousOn_norm_deriv_f i)
  rw [cmin, iInf, ← hi]
  exact (norm_pos_iff.2 ((Φ.inClass i).deriv_ne_zero z hz)).trans_le (le_ciInf fun w => hm w.2)

theorem cmin_le_norm_deriv (i : Fin N) {z : ℂ} (hz : z ∈ closure (nbhd ε)) :
    Φ.cmin ≤ ‖deriv (Φ.f i) z‖ :=
  (ciInf_le (f := fun i => ⨅ z : closure (nbhd ε), ‖deriv (Φ.f i) z‖) (finite_range _).bddBelow i).trans
    (ciInf_le (f := fun z : closure (nbhd ε) => ‖deriv (Φ.f i) z‖) ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨z, hz⟩)

theorem cmin_le_cmax (hN : 0 < N) : Φ.cmin ≤ Φ.cmax :=
  (Φ.cmin_le_norm_deriv ⟨0, hN⟩ (zero_mem_closure_nbhd Φ.ε_pos)).trans
    (Φ.norm_deriv_le_cmax ⟨0, hN⟩ (zero_mem_closure_nbhd Φ.ε_pos))

theorem exists_differentiableOn_nonlin (i : Fin N) :
    ∃ U : Set ℂ, IsOpen U ∧ closure (nbhd ε) ⊆ U ∧ U ⊆ nbhd (2 * ε) ∧
      DifferentiableOn ℂ (Φ.nonlin i) U :=
  have h1 := (Φ.differentiableOn_f i).deriv (isOpen_nbhd _)
  ⟨nbhd (2 * ε) ∩ deriv (Φ.f i) ⁻¹' {0}ᶜ,
    h1.continuousOn.isOpen_inter_preimage (isOpen_nbhd _) isOpen_compl_singleton,
    fun z hz => ⟨Φ.closure_nbhd_subset_two hz, (Φ.inClass i).deriv_ne_zero z hz⟩,
    inter_subset_left,
    ((h1.deriv (isOpen_nbhd _)).mono inter_subset_left).div (h1.mono inter_subset_left) fun _ hz => hz.2⟩

theorem exists_nonlin_bound :
    ∃ M, 0 ≤ M ∧ ∀ i, ∀ z ∈ closure (nbhd ε), ‖Φ.nonlin i z‖ ≤ M := by
  have h : ∀ i, ∃ C, ∀ z ∈ closure (nbhd ε), ‖Φ.nonlin i z‖ ≤ C := fun i => by
    obtain ⟨_, -, hU, -, hd⟩ := Φ.exists_differentiableOn_nonlin i
    exact (isCompact_closure_nbhd ε).exists_bound_of_continuousOn (hd.continuousOn.mono hU)
  choose C hC using h
  exact ⟨∑ i, |C i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i z hz =>
    (hC i z hz).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))⟩

theorem im_nonlin_ofReal (i : Fin N) {t : ℝ} (ht : (t : ℂ) ∈ nbhd ε) :
    (Φ.nonlin i t).im = 0 := by
  have hd1 : ∀ s : ℝ, (s : ℂ) ∈ nbhd (2 * ε) → (deriv (Φ.f i) s).im = 0 := fun _ hs =>
    im_deriv_eq_zero (isOpen_nbhd _) (Φ.differentiableOn_f i) (fun _ => Φ.im_f_ofReal i) hs
  have ht2 := Φ.nbhd_subset_two ht
  have hdd := im_deriv_eq_zero (isOpen_nbhd _) ((Φ.differentiableOn_f i).deriv (isOpen_nbhd _)) hd1 ht2
  simp [nonlin, Complex.div_im, hd1 t ht2, hdd]

@[simp] theorem comp_nil : Φ.comp [] = id := rfl

@[simp] theorem comp_cons (i : Fin N) (w : List (Fin N)) : Φ.comp (i :: w) = Φ.f i ∘ Φ.comp w := rfl

theorem comp_append (u v : List (Fin N)) : Φ.comp (u ++ v) = Φ.comp u ∘ Φ.comp v := by
  induction u with | nil => rfl | cons i u ih => rw [List.cons_append, comp_cons, ih, comp_cons]; rfl

theorem mapsTo_comp (w : List (Fin N)) : MapsTo (Φ.comp w) (nbhd ε) (nbhd ε) := by
  induction w with | nil => exact mapsTo_id _ | cons i w ih => exact fun _ hz => (Φ.inClass i).mapsTo _ (subset_closure (ih hz))

theorem mapsTo_comp_closure (w : List (Fin N)) :
    MapsTo (Φ.comp w) (closure (nbhd ε)) (closure (nbhd ε)) := by
  induction w with
  | nil => exact mapsTo_id _
  | cons i w ih => exact fun _ hz => subset_closure ((Φ.inClass i).mapsTo _ (ih hz))

theorem exists_differentiableOn_comp (w : List (Fin N)) :
    ∃ U : Set ℂ, IsOpen U ∧ closure (nbhd ε) ⊆ U ∧ DifferentiableOn ℂ (Φ.comp w) U := by
  induction w with
  | nil => exact ⟨univ, isOpen_univ, subset_univ _, differentiableOn_id⟩
  | cons i w ih =>
    obtain ⟨U, hU, hcl, hd⟩ := ih
    exact ⟨U ∩ Φ.comp w ⁻¹' nbhd (2 * ε), hd.continuousOn.isOpen_inter_preimage hU (isOpen_nbhd _),
      fun z hz => ⟨hcl hz, Φ.closure_nbhd_subset_two (Φ.mapsTo_comp_closure w hz)⟩,
      (Φ.differentiableOn_f i).comp (hd.mono inter_subset_left) fun _ hz => hz.2⟩

theorem differentiableAt_comp (w : List (Fin N)) {z : ℂ} (hz : z ∈ closure (nbhd ε)) :
    DifferentiableAt ℂ (Φ.comp w) z :=
  let ⟨_, hU, hcl, hd⟩ := Φ.exists_differentiableOn_comp w; hd.differentiableAt (hU.mem_nhds (hcl hz))

theorem differentiableOn_comp (w : List (Fin N)) : DifferentiableOn ℂ (Φ.comp w) (nbhd ε) :=
  fun _ hz => (Φ.differentiableAt_comp w (subset_closure hz)).differentiableWithinAt

theorem deriv_comp_cons (i : Fin N) (w : List (Fin N)) {z : ℂ} (hz : z ∈ closure (nbhd ε)) :
    deriv (Φ.comp (i :: w)) z = deriv (Φ.f i) (Φ.comp w z) * deriv (Φ.comp w) z :=
  deriv_comp z (Φ.differentiableAt_f i (Φ.mapsTo_comp_closure w hz)) (Φ.differentiableAt_comp w hz)

theorem deriv_comp_append (u v : List (Fin N)) {z : ℂ} (hz : z ∈ closure (nbhd ε)) :
    deriv (Φ.comp (u ++ v)) z = deriv (Φ.comp u) (Φ.comp v z) * deriv (Φ.comp v) z := by
  rw [comp_append]
  exact deriv_comp z (Φ.differentiableAt_comp u (Φ.mapsTo_comp_closure v hz)) (Φ.differentiableAt_comp v hz)

theorem norm_deriv_comp_le (w : List (Fin N)) {z : ℂ} (hz : z ∈ closure (nbhd ε)) :
    ‖deriv (Φ.comp w) z‖ ≤ Φ.cmax ^ w.length := by
  induction w with
  | nil => simp [deriv_id]
  | cons i w ih =>
    rw [Φ.deriv_comp_cons i w hz, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (Φ.norm_deriv_le_cmax i (Φ.mapsTo_comp_closure w hz)) ih (norm_nonneg _) Φ.cmax_nonneg

theorem cmin_pow_le_norm_deriv_comp (w : List (Fin N)) {z : ℂ} (hz : z ∈ closure (nbhd ε)) :
    Φ.cmin ^ w.length ≤ ‖deriv (Φ.comp w) z‖ := by
  induction w with
  | nil => simp [deriv_id]
  | cons i w ih =>
    rw [Φ.deriv_comp_cons i w hz, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (Φ.cmin_le_norm_deriv i (Φ.mapsTo_comp_closure w hz)) ih (pow_nonneg (Real.iInf_nonneg fun _ => Real.iInf_nonneg fun _ => norm_nonneg _) _) (norm_nonneg _)

theorem deriv_comp_ne_zero (w : List (Fin N)) {z : ℂ} (hz : z ∈ closure (nbhd ε)) :
    deriv (Φ.comp w) z ≠ 0 := by
  induction w with
  | nil => simp [deriv_id]
  | cons i w ih =>
    rw [Φ.deriv_comp_cons i w hz]
    exact mul_ne_zero ((Φ.inClass i).deriv_ne_zero _ (Φ.mapsTo_comp_closure w hz)) ih

theorem norm_comp_sub_le (w : List (Fin N)) {z z' : ℂ} (hz : z ∈ nbhd ε) (hz' : z' ∈ nbhd ε) :
    ‖Φ.comp w z - Φ.comp w z'‖ ≤ Φ.cmax ^ w.length * ‖z - z'‖ :=
  (convex_nbhd ε).norm_image_sub_le_of_norm_deriv_le
    (fun _ hx => Φ.differentiableAt_comp w (subset_closure hx))
    (fun _ hx => Φ.norm_deriv_comp_le w (subset_closure hx)) hz' hz

theorem abs_re_comp_sub_le (w : List (Fin N)) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |(Φ.comp w x).re - (Φ.comp w y).re| ≤ Φ.cmax ^ w.length * |x - y| := by
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans ((Φ.norm_comp_sub_le w (Φ.mem hx) (Φ.mem hy)).trans_eq (by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]))

theorem abs_re_comp_sub_le_pow (w : List (Fin N)) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    |(Φ.comp w x).re - (Φ.comp w y).re| ≤ Φ.cmax ^ w.length :=
  (Φ.abs_re_comp_sub_le w hx hy).trans (mul_le_of_le_one_right (pow_nonneg Φ.cmax_nonneg _)
    (abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩))

theorem im_comp_ofReal (w : List (Fin N)) {t : ℝ} (ht : (t : ℂ) ∈ nbhd ε) : (Φ.comp w t).im = 0 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have h1 : Φ.comp w t = ((Φ.comp w t).re : ℂ) := Complex.ext rfl (by simp [ih])
    rw [comp_cons, Function.comp_apply, h1]
    exact Φ.im_f_ofReal i (h1 ▸ Φ.nbhd_subset_two (Φ.mapsTo_comp w ht))

theorem comp_ofReal (w : List (Fin N)) {x : ℝ} (hx : x ∈ I) :
    Φ.comp w x = ((Φ.comp w x).re : ℂ) :=
  Complex.ext rfl (by simp [Φ.im_comp_ofReal w (Φ.mem hx)])

theorem re_comp_mem_I (w : List (Fin N)) {x : ℝ} (hx : x ∈ I) : (Φ.comp w x).re ∈ I := by
  induction w with
  | nil => simpa using hx
  | cons i w ih => rw [comp_cons, Function.comp_apply, Φ.comp_ofReal w hx]; exact (Φ.inClass i).re_mem_I _ ih

theorem im_deriv_comp_ofReal (w : List (Fin N)) {t : ℝ} (ht : (t : ℂ) ∈ nbhd ε) :
    (deriv (Φ.comp w) t).im = 0 :=
  im_deriv_eq_zero (isOpen_nbhd ε) (Φ.differentiableOn_comp w) (fun _ hs => Φ.im_comp_ofReal w hs) ht

theorem injOn_re_comp (w : List (Fin N)) : InjOn (fun t : ℝ => (Φ.comp w t).re) I := fun a ha b hb hab => by
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this b hb a ha hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hsub : Icc a b ⊆ I := Icc_subset_Icc ha.1 hb.2
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero (f' := fun t => (deriv (Φ.comp w) t).re) hlt
    (fun t ht => (hasDerivAt_re_ofReal (Φ.differentiableAt_comp w (Φ.cl (hsub ht)))).continuousAt.continuousWithinAt)
    hab fun t ht => hasDerivAt_re_ofReal (Φ.differentiableAt_comp w (Φ.cl (hsub (Ioo_subset_Icc_self ht))))
  have hcI := hsub (Ioo_subset_Icc_self hc)
  exact Φ.deriv_comp_ne_zero w (Φ.cl hcI) (Complex.ext hc0 (Φ.im_deriv_comp_ofReal w (Φ.mem hcI)))

theorem exists_image_comp_eq_Icc (w : List (Fin N)) :
    ∃ p q : ℝ, 0 ≤ p ∧ p ≤ q ∧ q ≤ 1 ∧ Φ.cmin ^ w.length ≤ q - p ∧
      (fun x : ℝ => (Φ.comp w x).re) '' I = Icc p q := by
  set h : ℝ → ℝ := fun x => (Φ.comp w x).re
  have hderiv : ∀ x ∈ I, HasDerivAt h (deriv (Φ.comp w) x).re x := fun x hx =>
    hasDerivAt_re_ofReal (Φ.differentiableAt_comp w (Φ.cl hx))
  have hcont : ContinuousOn h I := fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have himage : h '' I = Icc (sInf (h '' I)) (sSup (h '' I)) := hcont.image_Icc zero_le_one
  set p := sInf (h '' I); set q := sSup (h '' I)
  have h0 : h 0 ∈ Icc p q := himage ▸ mem_image_of_mem h (left_mem_Icc.2 zero_le_one)
  have h1 : h 1 ∈ Icc p q := himage ▸ mem_image_of_mem h (right_mem_Icc.2 zero_le_one)
  have hpq : p ≤ q := h0.1.trans h0.2
  obtain ⟨a, ha, hpa⟩ : p ∈ h '' I := himage ▸ left_mem_Icc.2 hpq
  obtain ⟨b, hb, hqb⟩ : q ∈ h '' I := himage ▸ right_mem_Icc.2 hpq
  refine ⟨p, q, hpa ▸ (Φ.re_comp_mem_I w ha).1, hpq, hqb ▸ (Φ.re_comp_mem_I w hb).2, ?_, himage⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun x => (deriv (Φ.comp w) x).re)
    zero_lt_one hcont (fun x hx => hderiv x (Ioo_subset_Icc_self hx))
  have hcI := Ioo_subset_Icc_self hc
  have hlow := Φ.cmin_pow_le_norm_deriv_comp w (Φ.cl hcI)
  rw [← Complex.abs_re_eq_norm.2 (Φ.im_deriv_comp_ofReal w (Φ.mem hcI)), hslope] at hlow
  have : |h 1 - h 0| ≤ q - p := abs_sub_le_iff.2 ⟨by linarith [h0.1, h1.2], by linarith [h0.2, h1.1]⟩
  simp only [sub_zero, div_one] at hlow; linarith

theorem tendsto_natProj (w : ℕ → Fin N) :
    Tendsto (fun n => (Φ.comp (List.ofFn fun k : Fin n => w k) 0).re) atTop (𝓝 (Φ.natProj w)) := by
  have hu : ∀ n, dist (Φ.comp (List.ofFn fun k : Fin n => w k) 0).re
      (Φ.comp (List.ofFn fun k : Fin (n + 1) => w k) 0).re ≤ 1 * Φ.cmax ^ n := fun n => by
    have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    have h1 := Φ.re_comp_mem_I [w n] h0
    rw [show (List.ofFn fun k : Fin (n + 1) => w k) = (List.ofFn fun k : Fin n => w k) ++ [w n] by
        rw [List.ofFn_succ', List.concat_eq_append]; simp,
      Φ.comp_append, Function.comp_apply, Real.dist_eq, one_mul, ← Complex.ofReal_zero, Φ.comp_ofReal [w n] h0]
    exact (Φ.abs_re_comp_sub_le_pow _ h0 h1).trans_eq (by rw [List.length_ofFn])
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric Φ.cmax 1 Φ.cmax_lt_one hu))

theorem attractor_subset_I : Φ.attractor ⊆ I := by
  rintro _ ⟨w, rfl⟩
  exact isClosed_Icc.mem_of_tendsto (Φ.tendsto_natProj w)
    (Eventually.of_forall fun _ => by simpa using Φ.re_comp_mem_I _ (left_mem_Icc.2 zero_le_one))

theorem natProj_eq_comp_prefix (ω : ℕ → Fin N) (k : ℕ) :
    Φ.natProj ω = (Φ.comp (List.ofFn fun j : Fin k => ω j) (Φ.natProj fun j => ω (j + k))).re := by
  let v : ℕ → Fin N := fun j => ω (j + k)
  let a := List.ofFn fun j : Fin k => ω j
  have hlist : ∀ n, (List.ofFn fun j : Fin (n + k) => ω j) = a ++ List.ofFn fun j : Fin n => v j := fun n =>
    List.ext_getElem (by simp [a, Nat.add_comm]) fun l _ _ => by
      rw [List.getElem_append]; split_ifs with h
      · simp [a]
      · simp only [a, List.length_ofFn] at h; simp only [List.getElem_ofFn, v, a, List.length_ofFn]; congr; omega
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat k).2 (Φ.tendsto_natProj ω))
    (((Complex.continuous_re.continuousAt.comp ((Φ.differentiableAt_comp a
      (Φ.cl (Φ.attractor_subset_I ⟨v, rfl⟩))).continuousAt.comp
      Complex.continuous_ofReal.continuousAt)).tendsto.comp (Φ.tendsto_natProj v)).congr fun n => by
      simp only [Function.comp_apply]
      rw [hlist n, Φ.comp_append, Function.comp_apply, ← Complex.ofReal_zero, ← Φ.comp_ofReal _ (left_mem_Icc.2 zero_le_one)])

theorem abs_natProj_sub_le {x y : ℕ → Fin N} {m : ℕ} (hxy : ∀ i < m, x i = y i) :
    |Φ.natProj x - Φ.natProj y| ≤ Φ.cmax ^ m := by
  have h := Φ.abs_re_comp_sub_le_pow (List.ofFn fun j : Fin m => x j)
    (Φ.attractor_subset_I ⟨fun j => x (j + m), rfl⟩) (Φ.attractor_subset_I ⟨fun j => y (j + m), rfl⟩)
  rwa [List.length_ofFn, ← Φ.natProj_eq_comp_prefix x m,
    show (List.ofFn fun j : Fin m => x j) = List.ofFn fun j : Fin m => y j from congrArg List.ofFn (funext fun j => hxy j j.2),
    ← Φ.natProj_eq_comp_prefix y m] at h

theorem continuous_natProj : Continuous Φ.natProj := TendstoUniformly.continuous
  (F := fun n ω => (Φ.comp (List.ofFn fun k : Fin n => ω k) 0).re) (p := atTop)
  (Metric.tendstoUniformly_iff.2 fun δ hδ => ((tendsto_pow_atTop_nhds_zero_of_lt_one Φ.cmax_nonneg Φ.cmax_lt_one).eventually (gt_mem_nhds hδ)).mono fun n hn ω => by
    rw [Real.dist_eq]
    have h := Φ.abs_re_comp_sub_le_pow (List.ofFn fun k : Fin n => ω k) (Φ.attractor_subset_I ⟨fun j => ω (j + n), rfl⟩) (left_mem_Icc.2 zero_le_one)
    rw [List.length_ofFn, Complex.ofReal_zero, ← Φ.natProj_eq_comp_prefix] at h
    exact h.trans_lt hn)
  (Frequently.of_forall fun n => (continuous_of_discreteTopology (f := fun v : Fin n → Fin N => (Φ.comp (List.ofFn v) 0).re)).comp
    (continuous_pi fun k => continuous_apply (k : ℕ)))

theorem exists_attractor_eq_singleton_iff (hN : 0 < N) :
    (∃ x, Φ.attractor = {x}) ↔ ∃ x ∈ I, ∀ i, Φ.realMap i x = x := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, Φ.attractor_subset_I (hx ▸ mem_singleton x), fun i => ?_⟩
    have h1 : Φ.natProj (fun _ => i) = x := by have h : Φ.natProj (fun _ => i) ∈ Φ.attractor := ⟨_, rfl⟩; rwa [hx] at h
    have h2 := Φ.natProj_eq_comp_prefix (fun _ => i) 1; simp [h1] at h2; exact h2.symm
  · rintro ⟨p, hp, hfix⟩
    have hf : ∀ i, Φ.f i p = p := fun i =>
      Complex.ext (hfix i) (by simpa using Φ.im_f_ofReal i (Φ.nbhd_subset_two (Φ.mem hp)))
    have hc : ∀ w, Φ.comp w p = p := fun w => by
      induction w with | nil => rfl | cons i w ih => rw [comp_cons, Function.comp_apply, ih, hf]
    have hπ : ∀ ω, Φ.natProj ω = p := fun ω => sub_eq_zero.1 <| abs_nonpos_iff.1 <|
      ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one Φ.cmax_nonneg Φ.cmax_lt_one) fun n => by
        have h := Φ.abs_re_comp_sub_le_pow (List.ofFn fun k : Fin n => ω k) (Φ.attractor_subset_I ⟨fun j => ω (j + n), rfl⟩) hp
        rwa [List.length_ofFn, hc, Complex.ofReal_re, ← Φ.natProj_eq_comp_prefix] at h
    exact ⟨p, Set.ext fun x => ⟨fun ⟨ω, h⟩ => h ▸ hπ ω, fun h => ⟨fun _ => ⟨0, hN⟩, h ▸ hπ _⟩⟩⟩

end IFS

private theorem tendsto_ofReal_nhdsNE (c : ℝ) : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] c) (𝓝[≠] (c : ℂ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Eventually.mono self_mem_nhdsWithin fun _ hx => by simpa using hx)

theorem eqOn_nbhd_of_eqOn_Icc {ε : ℝ} (hε : 0 < ε) {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (nbhd ε)) (hh : DifferentiableOn ℂ h (nbhd ε)) {a b : ℝ}
    (hab : a < b) (hI : Icc a b ⊆ I) (heq : ∀ x ∈ Icc a b, g x = h x) : EqOn g h (nbhd ε) :=
  (hg.analyticOnNhd (isOpen_nbhd ε)).eqOn_of_preconnected_of_frequently_eq (hh.analyticOnNhd (isOpen_nbhd ε))
    (isPreconnected_nbhd ε) (ofReal_mem_nbhd hε (hI ⟨by linarith, by linarith⟩))
    ((tendsto_ofReal_nhdsNE ((a + b) / 2)).frequently
      (((eventually_nhdsWithin_of_eventually_nhds (Icc_mem_nhds (by linarith) (by linarith))).frequently).mono fun x hx => heq x hx))

theorem finite_zeros {ε : ℝ} (hε : 0 < ε) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (nbhd ε))
    (hne : ∃ x ∈ I, g x ≠ 0) : {x : ℝ | x ∈ I ∧ g x = 0}.Finite := by_contra fun hinf => by
  obtain ⟨c, hcI, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc fun _ hx => hx.1
  obtain ⟨x, hx, hgx⟩ := hne
  exact hgx ((hg.analyticOnNhd (isOpen_nbhd ε)).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (isPreconnected_nbhd ε) (ofReal_mem_nbhd hε hcI)
    ((tendsto_ofReal_nhdsNE c).frequently ((accPt_iff_frequently_nhdsNE.1 hacc).mono fun _ hx => hx.2))
    (ofReal_mem_nbhd hε hx))

end AnalyticESC
