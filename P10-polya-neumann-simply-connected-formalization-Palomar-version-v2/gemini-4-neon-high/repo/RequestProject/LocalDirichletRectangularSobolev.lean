module

public import RequestProject.LocalDirichletFlattenedEquation
public import Mathlib.Topology.UniformSpace.UniformEmbedding

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open Set MeasureTheory Filter
open scoped Topology

local notation "HB" => smoothDirichletHalfBox
local notation "CHB" => smoothDirichletClosedHalfBox

private theorem norm_add_sq_le (z w : ℂ) : ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖z‖ + ‖w‖)).mpr (norm_add_le z w)
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

private theorem interval_sub_sq_le {a b : ℝ} {v dv : ℝ → ℂ} (hv : ContinuousOn v (Ioo a b))
    (hdv : ContinuousOn dv (Ioo a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt v (dv t) t)
    (hm : IntegrableOn (fun t => ‖dv t‖ ^ 2) (Ioo a b)) {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    ‖v t - v s‖ ^ 2 ≤ |t - s| * ∫ r in Ioo a b, ‖dv r‖ ^ 2 := by
  have hord {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
      ‖v t - v s‖ ^ 2 ≤ (t - s) * ∫ r in Ioo a b, ‖dv r‖ ^ 2 := by
    let μ := volume.restrict (Ioc s t)
    have hsub : Ioc s t ⊆ Ioo a b := fun _ hr => ⟨hs.1.trans hr.1, hr.2.trans_lt ht.2⟩
    have hcc : Icc s t ⊆ Ioo a b := fun _ hr => ⟨hs.1.trans_le hr.1, hr.2.trans_lt ht.2⟩
    have hdL : MemLp dv 2 μ := (memLp_two_iff_integrable_sq_norm ((hdv.mono hsub).aestronglyMeasurable measurableSet_Ioc)).mpr (hm.mono_set hsub)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst (hv.mono hcc)
      (fun r hr => hd r (hcc ⟨hr.1.le, hr.2.le⟩)) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (hdL.integrable (by norm_num)))
    have h1 : MemLp (fun _ : ℝ => (1 : ℂ)) 2 μ := memLp_const 1
    have hinner : (∫ r in s..t, dv r) = inner ℂ (h1.toLp _) (hdL.toLp _) := by
      rw [intervalIntegral.integral_of_le hst, L2.inner_def]
      exact integral_congr_ae (by filter_upwards [h1.coeFn_toLp, hdL.coeFn_toLp] with r h₁ h₂; simp only [h₁, h₂, RCLike.inner_apply, map_one, mul_one])
    have hn₂ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (hinner ▸ norm_inner_le_norm (h1.toLp _) (hdL.toLp _))
    rw [mul_pow, norm_sq_toLp_eq_integral, norm_sq_toLp_eq_integral, hFTC] at hn₂
    simp only [norm_one, one_pow, integral_const, smul_eq_mul, mul_one, μ, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)] at hn₂
    exact hn₂.trans (mul_le_mul_of_nonneg_left (integral_mono_measure (Measure.restrict_mono_set volume hsub) (Eventually.of_forall fun _ => sq_nonneg _) hm) (sub_nonneg.mpr hst))
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using hord hs ht hst
  · have h := hord ht hs hts; rw [norm_sub_rev] at h; simpa only [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub] using h

private theorem interval_pt_sq_le {a b : ℝ} (hab : a < b) {v dv : ℝ → ℂ} (hv : ContinuousOn v (Ioo a b))
    (hdv : ContinuousOn dv (Ioo a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt v (dv t) t)
    (hmv : IntegrableOn (fun t => ‖v t‖ ^ 2) (Ioo a b)) (hmd : IntegrableOn (fun t => ‖dv t‖ ^ 2) (Ioo a b))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    ‖v t‖ ^ 2 ≤ (2 / (b - a)) * (∫ s in Ioo a b, ‖v s‖ ^ 2) + 2 * (b - a) * (∫ s in Ioo a b, ‖dv s‖ ^ 2) := by
  have hE : 0 ≤ ∫ s in Ioo a b, ‖dv s‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hmean := integral_mono_ae (integrable_const (‖v t‖ ^ 2))
    ((hmv.const_mul 2).add (integrable_const (2 * (b - a) * ∫ s in Ioo a b, ‖dv s‖ ^ 2)))
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => by
      have hdiff := (interval_sub_sq_le hv hdv hd hmd hs ht).trans
        (mul_le_mul_of_nonneg_right (show |t - s| ≤ b - a from abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩) hE)
      have hsum := norm_add_sq_le (v s) (v t - v s); rw [show v s + (v t - v s) = v t by abel] at hsum; dsimp only [Pi.add_apply]; nlinarith)
  simp only [Pi.add_apply] at hmean
  rw [integral_add (hmv.const_mul 2) (integrable_const _), integral_const_mul] at hmean
  simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at hmean
  rw [← mul_le_mul_iff_of_pos_right (sub_pos.mpr hab), add_mul, mul_right_comm, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']; linarith

private theorem vslice_energy {a b c d : ℝ} (hab : a < b) {f g : ℝ × ℝ → ℂ}
    (hf : ContinuousOn f (Ioo a b ×ˢ Ioo c d)) (hg : ContinuousOn g (Ioo a b ×ˢ Ioo c d))
    (hd : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, HasDerivAt (fun s => f (s, y)) (g (x, y)) x)
    (hfm : Integrable (fun p => ‖f p‖ ^ 2) ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))))
    (hgm : Integrable (fun p => ‖g p‖ ^ 2) ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))))
    {x : ℝ} (hx : x ∈ Ioo a b) :
    IntegrableOn (fun y => ‖f (x, y)‖ ^ 2) (Ioo c d) ∧
      (∫ y in Ioo c d, ‖f (x, y)‖ ^ 2) ≤
        (2 / (b - a)) * (∫ p, ‖f p‖ ^ 2 ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) +
          2 * (b - a) * (∫ p, ‖g p‖ ^ 2 ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
  have hR := (hfm.integral_prod_right.const_mul (2 / (b - a))).add (hgm.integral_prod_right.const_mul (2 * (b - a)))
  have hbound : ∀ᵐ y ∂volume.restrict (Ioo c d), ‖f (x, y)‖ ^ 2 ≤ (2 / (b - a)) * (∫ s in Ioo a b, ‖f (s, y)‖ ^ 2) + 2 * (b - a) * (∫ s in Ioo a b, ‖g (s, y)‖ ^ 2) := by
    filter_upwards [hfm.prod_left_ae, hgm.prod_left_ae, ae_restrict_mem measurableSet_Ioo] with y hyf hyg hy
    exact interval_pt_sq_le hab (hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs => ⟨hs, hy⟩)
      (hg.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs => ⟨hs, hy⟩) (fun s hs => hd s hs y hy) hyf hyg hx
  have hslice : IntegrableOn (fun y => ‖f (x, y)‖ ^ 2) (Ioo c d) :=
    hR.mono' (((hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨hx, hy⟩).norm.pow 2).aestronglyMeasurable measurableSet_Ioo)
      (hbound.mono fun y hy => by change |‖f (x, y)‖ ^ 2| ≤ _; rw [abs_of_nonneg (sq_nonneg _)]; exact hy)
  refine ⟨hslice, ?_⟩
  have hi := integral_mono_ae hslice hR hbound
  simp only [Pi.add_apply] at hi
  rw [integral_add (hfm.integral_prod_right.const_mul _) (hgm.integral_prod_right.const_mul _), integral_const_mul, integral_const_mul] at hi
  simpa only [← integral_prod_symm _ hfm, ← integral_prod_symm _ hgm] using hi

def rectangularComplexCoord (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

theorem continuous_rectangularComplexCoord : Continuous rectangularComplexCoord :=
  (Complex.ofRealCLM.continuous.comp continuous_fst).add ((Complex.ofRealCLM.continuous.comp continuous_snd).mul continuous_const)

theorem rectangularComplexCoord_mem_halfBox {a b : ℝ} {p : ℝ × ℝ} (hp : p ∈ Ioo (-a) a ×ˢ Ioo (0 : ℝ) b) :
    rectangularComplexCoord p ∈ HB a b := by simpa [smoothDirichletHalfBox, rectangularComplexCoord, abs_lt] using hp

theorem rectangular_halfBox_horizontal_hasDerivAt {a b : ℝ} {u : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (HB a b))
    {x y : ℝ} (hx : x ∈ Ioo (-a) a) (hy : y ∈ Ioo (0 : ℝ) b) :
    HasDerivAt (fun s : ℝ => u (rectangularComplexCoord (s, y))) (dirD u 1 (rectangularComplexCoord (x, y))) x :=
  ((hu.differentiableOn (by simp)).differentiableAt ((isOpen_smoothDirichletHalfBox a b).mem_nhds
    (rectangularComplexCoord_mem_halfBox ⟨hx, hy⟩))).hasFDerivAt.comp_hasDerivAt x
    (by simpa only [rectangularComplexCoord, Complex.ofReal_one, id] using ((hasDerivAt_id x).ofReal_comp).add_const ((y : ℂ) * Complex.I))

theorem dirichlet_halfBox_exists_continuous_extension {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {u : ℂ → ℂ} (hs : ContDiffOn ℝ (⊤ : ℕ∞) u (HB a b))
    (hm : MemLp u 2 (volume.restrict (HB a b))) (hx : MemLp (dirD u 1) 2 (volume.restrict (HB a b)))
    (hy : MemLp (dirD u Complex.I) 2 (volume.restrict (HB a b)))
    (hxy : MemLp (dirD (dirD u 1) Complex.I) 2 (volume.restrict (HB a b))) :
    ∃ v : ℂ → ℂ, ContinuousOn v (CHB a b) ∧ EqOn v u (HB a b) := by
  classical
  let R := Ioo (-a) a ×ˢ Ioo (0 : ℝ) b
  let μ := (volume.restrict (Ioo (-a) a)).prod (volume.restrict (Ioo (0 : ℝ) b))
  let U := u ∘ rectangularComplexCoord; let Ux := dirD u 1 ∘ rectangularComplexCoord
  let Uy := dirD u Complex.I ∘ rectangularComplexCoord; let Uxy := dirD (dirD u 1) Complex.I ∘ rectangularComplexCoord
  have hU := isOpen_smoothDirichletHalfBox a b
  have hxs := dirichlet_contDiffOn_dirD hU hs 1; have hys := dirichlet_contDiffOn_dirD hU hs Complex.I
  have hxys := dirichlet_contDiffOn_dirD hU hxs Complex.I
  have hmapR : MapsTo rectangularComplexCoord R (HB a b) := fun _ hp => rectangularComplexCoord_mem_halfBox hp
  have hcU := hs.continuousOn.comp continuous_rectangularComplexCoord.continuousOn hmapR
  have hcUx := hxs.continuousOn.comp continuous_rectangularComplexCoord.continuousOn hmapR
  have hcUy := hys.continuousOn.comp continuous_rectangularComplexCoord.continuousOn hmapR
  have hcUxy := hxys.continuousOn.comp continuous_rectangularComplexCoord.continuousOn hmapR
  have hix := dirichlet_halfBox_sq_integrable_real_prod hx
  have hiy := dirichlet_halfBox_sq_integrable_real_prod hy
  have hixy := dirichlet_halfBox_sq_integrable_real_prod hxy
  have huc : UniformContinuousOn U R := by
    let Bx := (2 / (b - 0)) * (∫ p, ‖Ux p‖ ^ 2 ∂μ) + 2 * (b - 0) * (∫ p, ‖Uxy p‖ ^ 2 ∂μ)
    let By := (2 / (a - -a)) * (∫ p, ‖Uy p‖ ^ 2 ∂μ) + 2 * (a - -a) * (∫ p, ‖Uxy p‖ ^ 2 ∂μ)
    have hBx : 0 ≤ Bx := add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)) (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
    have hBy : 0 ≤ By := add_nonneg (mul_nonneg (div_nonneg (by norm_num) (by linarith)) (integral_nonneg fun _ => sq_nonneg _)) (mul_nonneg (by linarith) (integral_nonneg fun _ => sq_nonneg _))
    let C := 2 * Bx + 2 * By
    rw [Metric.uniformContinuousOn_iff]; intro ε hε
    refine ⟨ε ^ 2 / (C + 1), div_pos (sq_pos_of_pos hε) (by positivity), fun p hp q hq hpq => ?_⟩
    obtain ⟨hxh, hbx⟩ := vslice_energy hb (hcUx.comp continuous_swap.continuousOn fun _ h' => ⟨h'.2, h'.1⟩)
      (hcUxy.comp continuous_swap.continuousOn fun _ h' => ⟨h'.2, h'.1⟩)
      (fun t ht s hs' => dirichlet_halfBox_vertical_hasDerivAt hxs (abs_lt.mpr hs') ht) hix.swap hixy.swap hp.2
    rw [show (∫ p, ‖(Ux ∘ Prod.swap) p‖ ^ 2 ∂(volume.restrict (Ioo 0 b)).prod (volume.restrict (Ioo (-a) a))) = ∫ p, ‖Ux p‖ ^ 2 ∂μ from
      integral_prod_swap (fun p => ‖Ux p‖ ^ 2), show (∫ p, ‖(Uxy ∘ Prod.swap) p‖ ^ 2 ∂(volume.restrict (Ioo 0 b)).prod (volume.restrict (Ioo (-a) a))) =
      ∫ p, ‖Uxy p‖ ^ 2 ∂μ from integral_prod_swap (fun p => ‖Uxy p‖ ^ 2)] at hbx
    obtain ⟨hyv, hby⟩ := vslice_energy (show -a < a by linarith) hcUy hcUxy
      (fun s hs' t ht => by
        have hd := rectangular_halfBox_horizontal_hasDerivAt hys hs' ht
        rwa [dirichlet_dirD_comm hU hs (rectangularComplexCoord_mem_halfBox ⟨hs', ht⟩) Complex.I 1] at hd) hiy hixy hq.1
    have hxsub : ‖U p - U (q.1, p.2)‖ ^ 2 ≤ |p.1 - q.1| * Bx :=
      (interval_sub_sq_le (hcU.comp (continuous_id.prodMk continuous_const).continuousOn fun _ h' => ⟨h', hp.2⟩)
        (hcUx.comp (continuous_id.prodMk continuous_const).continuousOn fun _ h' => ⟨h', hp.2⟩)
        (fun s hs' => rectangular_halfBox_horizontal_hasDerivAt hs hs' hp.2) hxh hq.1 hp.1).trans (mul_le_mul_of_nonneg_left hbx (abs_nonneg _))
    have hysub : ‖U (q.1, p.2) - U q‖ ^ 2 ≤ |p.2 - q.2| * By :=
      (interval_sub_sq_le (hcU.comp (continuous_const.prodMk continuous_id).continuousOn fun _ h' => ⟨hq.1, h'⟩)
        (hcUy.comp (continuous_const.prodMk continuous_id).continuousOn fun _ h' => ⟨hq.1, h'⟩)
        (fun t ht => dirichlet_halfBox_vertical_hasDerivAt hs (abs_lt.mpr hq.1) ht) hyv hq.2 hp.2).trans (mul_le_mul_of_nonneg_left hby (abs_nonneg _))
    have hsum := norm_add_sq_le (U p - U (q.1, p.2)) (U (q.1, p.2) - U q)
    rw [show U p - U (q.1, p.2) + (U (q.1, p.2) - U q) = U p - U q by abel] at hsum
    have hfst : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have hsnd : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    have hsmall : dist p q * (C + 1) < ε ^ 2 := (lt_div_iff₀ (by positivity)).mp hpq
    rw [dist_eq_norm]
    nlinarith [mul_le_mul_of_nonneg_right hfst hBx, mul_le_mul_of_nonneg_right hsnd hBy, (dist_nonneg : 0 ≤ dist p q), norm_nonneg (U p - U q)]
  let e : R → closure R := inclusion subset_closure
  have he : IsUniformInducing e := (isUniformEmbedding_set_inclusion subset_closure).isUniformInducing
  have hdense : DenseRange e := (denseRange_inclusion_iff subset_closure).mpr subset_rfl
  let V : closure R → ℂ := (he.isDenseInducing hdense).extend (fun p : R => U p)
  have hV : Continuous V := (uniformContinuous_uniformly_extend he hdense (uniformContinuousOn_iff_restrict.mp huc)).continuous
  have hVe (p : R) : V (e p) = U p := uniformly_extend_of_ind he hdense (uniformContinuousOn_iff_restrict.mp huc) p
  have hclosed : closure R = Icc (-a) a ×ˢ Icc (0 : ℝ) b := by rw [closure_prod_eq, closure_Ioo (by linarith), closure_Ioo hb.ne]
  let W : ℝ × ℝ → ℂ := fun p => if hp : p ∈ closure R then V ⟨p, hp⟩ else 0
  have hWc : ContinuousOn W (Icc (-a) a ×ˢ Icc (0 : ℝ) b) := hclosed ▸ continuousOn_iff_continuous_domRestrict.mpr
    (by convert hV using 1; ext p; exact dif_pos p.property)
  refine ⟨fun z => W (z.re, z.im), hWc.comp (Complex.continuous_re.prodMk Complex.continuous_im).continuousOn fun _ hz => ⟨abs_le.mp hz.1, hz.2⟩, fun z hz => ?_⟩
  have hzP : (z.re, z.im) ∈ R := ⟨abs_lt.mp hz.1, hz.2⟩
  have hzcoord : rectangularComplexCoord (z.re, z.im) = z := by apply Complex.ext <;> simp [rectangularComplexCoord]
  simpa only [W, dif_pos (subset_closure hzP), U, Function.comp_apply, hzcoord] using hVe ⟨(z.re, z.im), hzP⟩

end PolyaNeumann
