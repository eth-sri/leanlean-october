module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Complex.Basic
public import DOZZ.FourPoint.BPZ.WardTilt
public import DOZZ.FourPoint.BPZ.Rooting
public import DOZZ.GMC.Construction.RootedAllRootFinite
import DOZZ.FourPoint.RetainedAnnuliJoint
import DOZZ.GMC.Construction.GMCVertexTiltInputs
import DOZZ.GMC.SharpMoments.PaleyZygmund
import DOZZ.GMC.SharpMoments.TiltCutoff
public import DOZZ.GMC.Construction.RootedIdentity
public import DOZZ.GMC.SharpMoments.SeibergPieces
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord

@[expose] public noncomputable section

section

open MeasureTheory Filter Topology

open scoped ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- Continuous mapping theorem for convergence in measure of two real sequences. -/
theorem bpz_tendstoInMeasure_map₂ {f g : ℕ → Ω → ℝ} {f₀ g₀ : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hg : ∀ n, AEStronglyMeasurable (g n) P)
    (hfc : TendstoInMeasure P f atTop f₀) (hgc : TendstoInMeasure P g atTop g₀)
    (Φ : ℝ → ℝ → ℝ) (hΦm : Measurable (Function.uncurry Φ))
    (hΦ : ∀ᵐ ω ∂P, ContinuousAt (Function.uncurry Φ) (f₀ ω, g₀ ω)) :
    TendstoInMeasure P (fun n ω => Φ (f n ω) (g n ω)) atTop (fun ω => Φ (f₀ ω) (g₀ ω)) := by
  have hmeas n : AEStronglyMeasurable (fun ω => Φ (f ..) (g ..)) P := (hΦm.comp_aemeasurable ((hf n).aemeasurable.prodMk (hg n).aemeasurable)).aestronglyMeasurable
  rw [exists_seq_tendstoInMeasure_atTop_iff hmeas]
  intro ns hns
  obtain ⟨ns', hns', hfae⟩ := (exists_seq_tendstoInMeasure_atTop_iff hf).1 hfc ns hns
  obtain ⟨ns'', hns'', hgae⟩ :=
    (exists_seq_tendstoInMeasure_atTop_iff hg).1 hgc _ (hns.comp hns')
  refine ⟨ns' ∘ ns'', hns'.comp hns'', ?_⟩
  filter_upwards [hfae, hgae, hΦ] with ω hfω hgω hΦω
  exact hΦω.tendsto.comp ((hfω.comp hns''.tendsto_atTop).prodMk_nhds hgω)

theorem bpz_tendstoInMeasure_add {f g : ℕ → Ω → ℝ} {f₀ g₀ : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hg : ∀ n, AEStronglyMeasurable (g n) P)
    (hfc : TendstoInMeasure P f atTop f₀) (hgc : TendstoInMeasure P g atTop g₀) :
    TendstoInMeasure P (fun n ω => f n ω + g n ω) atTop (fun ω => f₀ ω + g₀ ω) :=
  bpz_tendstoInMeasure_map₂ hf hg hfc hgc _ measurable_add
    (Eventually.of_forall fun _ => continuous_add.continuousAt)

theorem bpz_tendstoInMeasure_mul {f g : ℕ → Ω → ℝ} {f₀ g₀ : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hg : ∀ n, AEStronglyMeasurable (g n) P)
    (hfc : TendstoInMeasure P f atTop f₀) (hgc : TendstoInMeasure P g atTop g₀) :
    TendstoInMeasure P (fun n ω => f n ω * g n ω) atTop (fun ω => f₀ ω * g₀ ω) :=
  bpz_tendstoInMeasure_map₂ hf hg hfc hgc _ measurable_mul
    (Eventually.of_forall fun _ => continuous_mul.continuousAt)

/-- A deterministic convergent scalar sequence times a sequence converging in measure. -/
theorem bpz_tendstoInMeasure_const_mul_of_tendsto {c : ℕ → ℝ} {c₀ : ℝ}
    (hc : Tendsto c atTop (𝓝 c₀)) {f : ℕ → Ω → ℝ} {f₀ : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hfc : TendstoInMeasure P f atTop f₀) :
    TendstoInMeasure P (fun n ω => c n * f n ω) atTop (fun ω => c₀ * f₀ ω) := by
  have hcm : ∀ n, AEStronglyMeasurable (fun _  => c n) P := fun _ => aestronglyMeasurable_const
  exact bpz_tendstoInMeasure_mul hcm hf
    (tendstoInMeasure_of_tendsto_ae hcm (Eventually.of_forall fun _ => hc)) hfc

theorem bpz_tendstoInMeasure_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → Ω → ℝ}
    {f₀ : ι → Ω → ℝ} (hf : ∀ i n, AEStronglyMeasurable (f i n) P)
    (hc : ∀ i ∈ s, TendstoInMeasure P (f i) atTop (f₀ i)) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ s, f i n ω) atTop (fun ω => ∑ i ∈ s, f₀ i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (by simp)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact bpz_tendstoInMeasure_add (hf a)
      (fun n => Finset.aestronglyMeasurable_fun_sum s fun i _ => hf ..)
      (hc a (by simp))
      (ih fun i hi => hc i (Finset.mem_insert_of_mem hi))

omit [IsFiniteMeasure P]

/-- Approximation lemma: uniform-in-probability approximation by convergent sequences. -/
theorem bpz_tendstoInMeasure_of_approx {Z : ℕ → Ω → ℝ} {Z₀ : Ω → ℝ}
    (h : ∀ ε , 0 < ε → ∃ (A : ℕ → Ω → ℝ) (A₀ : Ω → ℝ), TendstoInMeasure P A atTop A₀ ∧
      (∀ᶠ n in atTop, P {ω | ε ≤ |Z n ω - A n ω|} ≤ ENNReal.ofReal ε) ∧
      P {ω | ε ≤ |Z₀ ω - A₀ ω|} ≤ ENNReal.ofReal ε) :
    TendstoInMeasure P Z atTop Z₀ := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨r, -, hr0, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
  have hr  := ENNReal.ofReal_pos.1 hr0
  have hε' : 0 < min (ε / 3) (r / 3) := lt_min (by positivity) (by positivity)
  obtain ⟨A, A₀, hA, hZA, hZA₀⟩ := h _ hε'
  filter_upwards [hZA,  ENNReal.tendsto_nhds_zero.1 ((tendstoInMeasure_iff_norm.1 hA) _ hε') _
              (ENNReal.ofReal_pos.2 hε') ] with n hn1 hn2
  have hsub : {ω | ε ≤ ‖Z n ω - Z₀ ω‖} ⊆
       {ω | min (ε / 3) (r / 3) ≤ |Z n ω - A n ω|} ∪
        {ω | min (ε / 3) (r / 3) ≤ ‖A n ω - A₀ ω‖}  ∪
        {ω | min (ε / 3) (r / 3) ≤ |Z₀ ω - A₀ ω|} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hcon hω
    grind
  have hm : min (ε / 3) (r / 3) + min (ε / 3) (r / 3) + min (ε / 3) (r / 3) ≤ r := by
    grind
  calc _ ≤  ENNReal.ofReal (min (ε / 3) (r / 3)) + ENNReal.ofReal (min (ε / 3) (r / 3))  +
          ENNReal.ofReal (min (ε / 3) (r / 3)) := (measure_mono hsub).trans (((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)).trans (by gcongr))
    _ ≤ δ := (Eq.trans_le (by
grind [ENNReal.ofReal_add]) (ENNReal.ofReal_le_ofReal hm)).trans hrδ.le

/-- An error dominated by a sequence converging in measure is eventually small in probability
when the limit is small in probability. -/
theorem bpz_eventually_measure_le_of_le_tendstoInMeasure {E B : ℕ → Ω → ℝ} {B₀ : Ω → ℝ}
    (hB : TendstoInMeasure P B atTop B₀) (hEB : ∀ n, ∀ᵐ ω ∂P, |E n ω| ≤ B n ω) {ε : ℝ}
    (hε : 0 < ε) (hB₀ : P {ω | ε / 2 ≤ B₀ ω} < ENNReal.ofReal ε) :
    ∀ᶠ n in atTop, P {ω | ε ≤ |E n ω|} ≤ ENNReal.ofReal ε := by
  have hg  := tsub_pos_of_lt hB₀
  have hBc := ENNReal.tendsto_nhds_zero.1 ((tendstoInMeasure_iff_norm.1 hB) (ε / 2) (half_pos hε))
    _ hg
  filter_upwards [hBc] with n hn
  have hsub : {ω | ε ≤ |E n ω|} ≤ᵐ[P]
       {ω | ε / 2 ≤ B₀ ω} ∪ {ω | ε / 2 ≤ ‖B n ω - B₀ ω‖}  := by
    filter_upwards [hEB n] with ω hω hεω
    by_contra hcon
    simp at hcon
    grind
  exact ((measure_mono_ae hsub).trans (measure_union_le ..)).trans (LE.le.trans_eq (by gcongr) (add_tsub_cancel_of_le hB₀.le))

/-- Dominated convergence for convergence in measure. -/
theorem bpz_tendsto_integral_of_tendstoInMeasure {Z : ℕ → Ω → ℝ} {Z₀ : Ω → ℝ} {W : Ω → ℝ}
    (hZm : ∀ n, AEStronglyMeasurable (Z n) P) (hc : TendstoInMeasure P Z atTop Z₀)
    (hW : Integrable W P) (hb : ∀ n, ∀ᵐ ω ∂P, |Z n ω| ≤ W ω) :
    Tendsto (fun n => ∫ ω, Z n ω ∂P) atTop (𝓝 (∫ ω, Z₀ ω ∂P)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, -, hae⟩ := (hc.comp hns).exists_seq_tendsto_ae
  exact ⟨ms, tendsto_integral_of_dominated_convergence W (fun k => hZm _) hW
    (fun k => by simp_all) hae⟩

end DOZZ.Proofs

end

open MeasureTheory Filter Topology ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The index of the half-open grid square of side `h` containing `x`. -/
def bpzGridIdx (h : ℝ) (x : ℂ) : ℤ × ℤ := (⌊x.re / h⌋, ⌊x.im / h⌋)

/-- The lower-left corner of the grid square of side `h` with index `i`. -/
def bpzGridCorner (h : ℝ) (i : ℤ × ℤ) : ℂ := ⟨i.1 * h, i.2 * h⟩

/-- The index box `[-N, N]²`. -/
def bpzGridBox (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

variable {Ω : Type*} {a h : ℝ} [MeasurableSpace Ω] {ε : ℝ} {P : Measure Ω} {X : Ω → Distr} {r : ℝ}
  (hX : IsEquatorGFF P X) (ha : 0 < a) {R γ : ℝ} (hh : 0 < h) (ha1 : a ≤ 1) (s : Finset (ℤ × ℤ))
  {t : ℝ} {N : ℕ} {x : ℂ} (hr : 0 < r) (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} {z : ℂ}
  (G : ℤ × ℤ → ℝ) (hM : IsGMCOf P X γ M) (hxz : x ≠ z)

theorem measurable_bpzGridIdx : Measurable (bpzGridIdx h) :=
  (Int.measurable_floor.comp (Complex.measurable_re.div_const h)).prodMk
    (by fun_prop)

theorem measurableSet_bpzGridCell (h : ℝ) (i : ℤ × ℤ) :
    MeasurableSet (bpzGridIdx h ⁻¹' {i}) :=
  measurable_bpzGridIdx  (measurableSet_singleton i)

include hh

theorem bpzGrid_floor_bounds :
     ⌊t / h⌋  * h ≤ t ∧ t <  ⌊t / h⌋  * h + h := ⟨(mul_le_mul_of_nonneg_right (Int.floor_le _) hh.le).trans_eq (div_mul_cancel₀ t hh.ne'), (div_mul_cancel₀ t hh.ne').symm.trans_lt ((mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hh).trans_eq (by ring))⟩

theorem abs_sub_bpzGrid_floor_le :
    |t -  ⌊t / h⌋  * h| ≤ h := by
  obtain ⟨h1, h2⟩ := bpzGrid_floor_bounds (t := t) hh
  grind

/-- A point is within `2h` of the corner of its grid square. -/
theorem norm_sub_bpzGridCorner_le :
    ‖x - bpzGridCorner h (bpzGridIdx h x)‖ ≤ 2 * h := by
  calc _ ≤ h + h := (Complex.norm_le_abs_re_add_abs_im _).trans (by
          rw [show (x - bpzGridCorner h _).re = x.re -  ⌊x.re / h⌋  * h by rfl, show (x - bpzGridCorner h _).im = x.im -  ⌊x.im / h⌋  * h by rfl]
          grind [abs_sub_bpzGrid_floor_le])
    _ = 2 * h := by ring

theorem bpzGrid_floor_mem_Icc (ht : |t| ≤ R) :
    ⌊t / h⌋ ∈ Finset.Icc (-(⌈R / h⌉₊ : ℤ)) ⌈R / h⌉₊ := by
  rw [Finset.mem_Icc]
  have hc : _ ≤ (⌈R / h⌉₊ : ℝ) := Nat.le_ceil _
  have hlo : -(R / h) ≤ t / h := by
    rw [neg_div', div_le_div_iff_of_pos_right hh]
    grind
  have hhi  := div_le_div_of_nonneg_right ((le_abs_self t).trans ht) hh.le
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith
  · have  := ((Int.floor_le _).trans hhi).trans hc
    exact_mod_cast this

/-- Points of a closed ball have grid indices in a fixed finite box. -/
theorem bpzGridIdx_mem_box (hx : ‖x‖ ≤ R) :
    bpzGridIdx h x ∈ bpzGridBox ⌈R / h⌉₊ := by
  unfold bpzGridIdx bpzGridBox
  rw [Finset.mem_product]
  exact ⟨bpzGrid_floor_mem_Icc hh ((Complex.abs_re_le_norm x).trans hx),
    bpzGrid_floor_mem_Icc hh ((Complex.abs_im_le_norm x).trans hx)⟩

theorem bpzGrid_abs_le_of_floor_mem (ht : ⌊t / h⌋ ∈ Finset.Icc (-(N : ℤ)) N) : |t| ≤ (N + 1) * h := by
  rw [Finset.mem_Icc] at ht
  obtain ⟨h1, h2⟩ := bpzGrid_floor_bounds  hh
  have hlo :  -N  ≤ (⌊t / h⌋ : ℝ) := by exact_mod_cast ht.1
  have hhi : (⌊t / h⌋ : ℝ) ≤ N := by exact_mod_cast ht.2
  rw [abs_le]
  constructor <;> nlinarith

/-- Points whose grid index lies in the box `[-N, N]²` lie in a ball. -/
theorem norm_le_of_bpzGridIdx_mem_box (hx : bpzGridIdx h x ∈ bpzGridBox N) : ‖x‖ ≤ 2 * ((N + 1) * h) := by
  unfold bpzGridIdx bpzGridBox at hx
  rw [Finset.mem_product] at hx
  exact (Complex.norm_le_abs_re_add_abs_im x).trans ((add_le_add (bpzGrid_abs_le_of_floor_mem hh hx.1) (bpzGrid_abs_le_of_floor_mem hh hx.2)).trans_eq (by ring))

omit hh

/-- The integral of a step function of the grid index against a finite measure. -/
theorem integral_bpzGrid_step {μ : Measure ℂ} [IsFiniteMeasure μ] :
    ∫ x,  if bpzGridIdx h x ∈ s then G (bpzGridIdx h x) else 0  ∂μ =
      ∑ i ∈ s, μ.real (bpzGridIdx h ⁻¹' {i}) * G i := by
  simp_rw [show ∀ (x : ℂ), (if bpzGridIdx h x ∈ s then G (bpzGridIdx h x) else 0) = ∑ i ∈ s, (bpzGridIdx h ⁻¹' {i}).indicator (fun _ => G i) x by
      intro x
      classical
      have hterm : ∀ i ∈ s, (bpzGridIdx h ⁻¹' {i}).indicator (fun _ => G i) x =
          if bpzGridIdx h x = i then G i else 0 := by
        intro i _
        by_cases hi : bpzGridIdx h x = i
        · simp_all
        simp_all
      simp_all]
  rw [integral_finsetSum _ fun i _ =>
    (integrable_const (G i)).indicator (measurableSet_bpzGridCell h i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ (measurableSet_bpzGridCell h i), smul_eq_mul]

theorem measurable_bpzGrid_step :
    Measurable fun x => if bpzGridIdx h x ∈ s then G (bpzGridIdx h x) else 0 := by
  classical
  have hm : Measurable fun i  => if i ∈ s then G i else 0 := measurable_of_countable _
  exact hm.comp  measurable_bpzGridIdx 

/-- The mass of the dyadic grid square of generation `k` containing `x`. -/
def bpzDyadicMass (k : ℕ) (m : Measure ℂ) (x : ℂ) : ℝ≥0∞ :=
  m (bpzGridIdx ((2 ^ k)⁻¹) ⁻¹' {bpzGridIdx ((2 ^ k)⁻¹) x})

theorem iInter_closedBall_four_mul_inv_pow :
    ⋂ k , Metric.closedBall x (4 * (2 ^ k)⁻¹) = {x} := by
  ext y
  simp
  constructor
  · intro hy
    by_contra hne
    have hpos : 0 < dist y x := dist_pos.mpr hne
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < dist .. / 4 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    grind [inv_pow]
  simp_all

/-- For a finite measure, the dyadic masses at a point decrease to the atom at the point. -/
theorem iInf_bpzDyadicMass_le {m : Measure ℂ} [IsFiniteMeasure m] :
    ⨅ k, bpzDyadicMass k m x ≤ m {x} := (iInf_mono fun k => measure_mono (show bpzGridIdx _ ⁻¹' {bpzGridIdx  (2 ^ k)⁻¹  x} ⊆ Metric.closedBall x (4 * (2 ^ k)⁻¹) by
      intro y hy
      set h : ℝ := (2 ^ k)⁻¹ with hhdef
      have hh : (0 : ℝ) < h := by positivity
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 := norm_sub_bpzGridCorner_le (x := y) hh
      rw [hy] at h1
      exact (Eq.trans_le (by ring_nf) (norm_sub_le _ _)).trans ((add_le_add h1 (norm_sub_bpzGridCorner_le (x := x) hh)).trans_eq (by ring)))).trans_eq (((show Antitone _ by
                                      intro i j hij
                                      apply Metric.closedBall_subset_closedBall
                                      bound).measure_iInter (fun _ => measurableSet_closedBall.nullMeasurableSet)
                                 (by simp)).symm.trans (by rw [iInter_closedBall_four_mul_inv_pow]))

/-- A measure for which almost every point is not an atom has no atoms. -/
theorem measure_singleton_eq_zero_of_ae {μ : Measure ℂ} (h : ∀ᵐ u ∂μ, μ {u} = 0) (x : ℂ) :
    μ {x} = 0 := by
  rw [ae_iff] at h
  by_contra hx
  exact hx (le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hx)).trans h.le)
    zero_le)

include hX hγ hγ2 hM in
/-- The chaos measure almost surely has no atoms. -/
theorem gmc_noAtoms_ae (hMm : Measurable M) :
    ∀ᵐ ω ∂P, ∀ x, M ω {x} = 0 := by
  set g : Measure ℂ → ℂ → ℝ≥0∞ := fun m u => ⨅ k, bpzDyadicMass k m u with hg
  have hgm : Measurable (Function.uncurry g) :=
    Measurable.iInf (by
      intro k
      set h : ℝ := (2 ^ k)⁻¹
      have hF : Measurable  fun q : _ × Measure ℂ => q.2 (_ ⁻¹' {q.1})  :=
        measurable_from_prod_countable_right fun i =>
          Measure.measurable_coe (measurableSet_bpzGridCell h i)
      exact hF.comp (((measurable_bpzGridIdx ).comp measurable_snd).prodMk measurable_fst))
  set H : ℂ → (TestFn → ℝ) → Measure ℂ → ℝ≥0∞ := fun u _ m => g m u with hH
  have hid := equatorGFF_rooted_GMC_identity (P := P) (X := X) (M := M) (H := H) hX γ hγ hγ2 hM (by fun_prop)
  have hzero u : ∫⁻ ω, H u (fun f => X ω f + γ * gffRootCovariance u f)
      (gmcRootedMeasure γ u (M ω)) ∂P = 0 := by
    rw [lintegral_eq_zero_iff' ?_]
    · filter_upwards [equatorGFF_rooted_measure_finite     hX hγ hγ2 u hM,
        gmc_singleton_mass_eq_zero_ae P X hX γ hγ hγ2 M hM u] with ω hfin h0
      exact le_antisymm ((iInf_bpzDyadicMass_le (x := u)).trans (withDensity_absolutelyContinuous _ _ h0).le) zero_le
    · exact (hgm.comp ((show Measurable fun ω => gmcRootedMeasure γ u (M ω) by
          refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
          rw [show (fun ω => gmcRootedMeasure γ u _ t) = (fun m  =>
              ∫⁻ y, t.indicator (fun x => ENNReal.ofReal (Real.exp (γ ^ 2 * gffKernel u x))) y
                ∂m) ∘ M by
              grind [gmcRootedMeasure, withDensity_apply, lintegral_indicator]]
          exact (Measure.measurable_lintegral ((measurable_gmcRootedDensity u).indicator ht)).comp
            hMm).prodMk measurable_const)).aemeasurable
  filter_upwards [(lintegral_eq_zero_iff ((show Measurable (fun p : Ω × (Measure ℂ) => ∫⁻ y, g p.2 y ∂M p.1) by
      have hfin := hM.1
      set c : Ω → ℝ≥0∞ := fun a => M a Set.univ + 1 with hc
      have hcm : Measurable c :=
        (Measure.measurable_coe MeasurableSet.univ |>.comp hMm).add measurable_const
      have hc0 a : c a ≠ 0 := by positivity
      have hctop : ∀ a, c a ≠ ⊤ := fun a => by
        simp_all
      let κ : ProbabilityTheory.Kernel (Ω × (Measure ℂ)) ℂ := ⟨fun p => (c p.1)⁻¹ • M p.1, by
          refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
          simp
          exact ((hcm.comp measurable_fst).inv).mul
            ((Measure.measurable_coe hs).comp (hMm.comp measurable_fst))⟩
      have hκfin : ProbabilityTheory.IsFiniteKernel κ := by
        refine ⟨⟨1, ENNReal.one_lt_top, fun p => ?_⟩⟩
        change ((c p.1)⁻¹ • M p.1) Set.univ ≤ 1
        rw [Measure.smul_apply, smul_eq_mul]
        exact LE.le.trans_eq (by
                gcongr
                simp [hc]) (ENNReal.inv_mul_cancel (hc0 _) (hctop _))
      rw [show (fun p  => ∫⁻ y, g p.2 y ∂M p.1) =
          fun p => c p.1 * ∫⁻ y, g p.2 y ∂κ p by
          funext p
          change _ = _ * ∫⁻ y, _ ∂ (c p.1)⁻¹ • _ 
          rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel (hc0 _) (hctop _), one_mul]]
      fun_prop).comp
                                            (measurable_id.prodMk hMm))).mp (by simp_all)] with ω hω
  refine measure_singleton_eq_zero_of_ae ?_
  filter_upwards [((lintegral_eq_zero_iff (by fun_prop)).mp hω)] with u hu
  exact le_antisymm ((le_iInf fun k => (measure_mono (by simp))).trans hu.le) zero_le

/-- The softened base `|x − z|² + ε²` dominates `‖x − z‖²`. -/
theorem bpzSoft_norm_sq_le_base :
    ‖x - z‖ ^ 2 ≤ Complex.normSq (x - z) + ε ^ 2 := by
  grind [Complex.normSq_eq_norm_sq, sq_nonneg]

include ha1 hxz

/-- For `a ≤ 1` and `x ≠ z` the power `N^{a-1}` of the softened base is bounded, uniformly in the
softening, by the unsoftened power `‖x − z‖^{2a−2}`. -/
theorem bpzSoft_rpow_pred_le_norm_rpow :
    (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1) ≤ ‖x - z‖ ^ (2 * a - 2) := by
  have hu  := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have h1 : (_ + ε ^ 2) ^ (a - 1) ≤ _ :=
    Real.rpow_le_rpow_of_nonpos (by positivity)  bpzSoft_norm_sq_le_base  (by linarith)
  have h2 : (‖x - z‖ ^ 2) ^ (a - 1) = ‖x - z‖ ^ (2 * a - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    ring_nf
  linarith

include ha

/-- The first derivative of the softened factor is bounded, uniformly in the softening, by
`2a ‖x − z‖^{2a−1}`. -/
theorem norm_bpzSoftDeriv_le_uniform :
    ‖bpzSoftDeriv a ε x z‖ ≤ 2 * a * ‖x - z‖ ^ (2 * a - 1) := by
  refine (norm_bpzSoftDeriv_le  (ε := ε) ..).trans ?_
  rw [abs_of_pos ha]
  have h := bpzSoft_rpow_pred_le_norm_rpow (ε := ε) ha1 hxz
  have hpow : ‖x - z‖ ^ (2 * a - 2) * ‖x - z‖ = ‖x - z‖ ^ (2 * a - 1) := by
    rw [← Real.rpow_add_one (norm_pos_iff.mpr (sub_ne_zero.mpr hxz)).ne']
    ring_nf
  calc _
      ≤ 2 * a * ‖x - z‖ ^ (2 * a - 2) * ‖x - z‖ := by gcongr
    _ = _ := by grind

/-- The second derivative of the softened factor is bounded, uniformly in the softening, by
`(4a(1−a) + 2a) ‖x − z‖^{2a−2}`. -/
theorem norm_bpzSoftDeriv2_le_uniform :
    ‖bpzSoftDeriv2 a ε x z‖ ≤ (4 * a * (1 - a) + 2 * a) * ‖x - z‖ ^ (2 * a - 2) := by
  have hu  := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  refine (norm_bpzSoftDeriv2_le  x z (lt_of_lt_of_le (by positivity) (bpzSoft_norm_sq_le_base   (z := z)))).trans ?_
  rw [show |a * (a - 1)| = a * (1 - a) by grind, abs_of_pos ha]
  have h := bpzSoft_rpow_pred_le_norm_rpow (ε := ε) ha1 hxz
  have hc : 0 ≤ 4 * (a * (1 - a)) + 2 * a := by
    positivity
  nlinarith

omit ha1 hxz

include hr

/-- Away from the root the first derivative is bounded by the softened weight itself. -/
theorem norm_bpzSoftDeriv_le_far (hxz : r ≤ ‖x - z‖) :
    ‖bpzSoftDeriv a ε x z‖ ≤ 2 * a / r * (Complex.normSq (x - z) + ε ^ 2) ^ a := by
  have hu0  := lt_of_lt_of_le hr hxz
  have hNu  := bpzSoft_norm_sq_le_base (ε := ε) (x := x) (z := z)
  have hN0  := lt_of_lt_of_le (by positivity) hNu
  refine (norm_bpzSoftDeriv_le (a := a)  ..).trans ?_
  rw [abs_of_pos ha, Real.rpow_sub_one hN0.ne']
  have key : ‖x - z‖ / (Complex.normSq (x - z) + ε ^ 2) ≤ 1 / r := by
    rw [div_le_div_iff₀ hN0 hr]
    nlinarith
  calc _
      = 2 * a * (Complex.normSq (x - z) + ε ^ 2) ^ a *
          (‖x - z‖ / (Complex.normSq (x - z) + ε ^ 2)) := by ring
    _ ≤ 2 * a * (Complex.normSq (x - z) + ε ^ 2) ^ a * (1 / r) := by gcongr
    _ = _ := by ring

include ha1

/-- Away from the root the second derivative is bounded by the softened weight itself. -/
theorem norm_bpzSoftDeriv2_le_far (hxz : r ≤ ‖x - z‖) :
    ‖bpzSoftDeriv2 a ε x z‖ ≤
      (4 * a * (1 - a) + 2 * a) / r ^ 2 * (Complex.normSq (x - z) + ε ^ 2) ^ a := by
  have hu0  := lt_of_lt_of_le hr hxz
  have hNu  := bpzSoft_norm_sq_le_base (ε := ε) (x := x) (z := z)
  have hN0  := lt_of_lt_of_le (by positivity) hNu
  refine (norm_bpzSoftDeriv2_le  x z hN0).trans ?_
  rw [show |a * (a - 1)| = a * (1 - a) by grind, abs_of_pos ha, Real.rpow_sub_one hN0.ne']
  have key  :=
    one_div_le_one_div_of_le (by positivity) (le_trans (pow_le_pow_left₀ hr.le hxz 2) hNu)
  calc _
      = (4 * (a * (1 - a)) + 2 * a) * (Complex.normSq (x - z) + ε ^ 2) ^ a *
          (1 / (Complex.normSq (x - z) + ε ^ 2)) := by ring
    _ ≤ (4 * (a * (1 - a)) + 2 * a) * (Complex.normSq (x - z) + ε ^ 2) ^ a * (1 / r ^ 2) := by
        gcongr
    _ = _ := by ring

omit ha1 ha hr

/-- For `p > −2`, `∫⁻_{B(c, R)} ‖x − c‖^p ≤ 2π R^{p+2}/(p+2)` (Lebesgue measure on `ℂ`). -/
theorem bpz_lintegral_ball_rpow_le {p : ℝ} (hp : -2 < p) (hR : 0 < R) (c : ℂ) :
    ∫⁻ x in Metric.ball c R, ENNReal.ofReal (‖x - c‖ ^ p) ≤
      ENNReal.ofReal (2 * Real.pi * R ^ (p + 2) / (p + 2)) :=
  (show ∫⁻ x in Metric.ball c R, ENNReal.ofReal (‖x - c‖ ^ p) = ENNReal.ofReal (2 * Real.pi * R ^ (p + 2) / (p + 2)) by
      set F : ℂ → ℝ≥0∞ := (Metric.ball (0 : ℂ) R).indicator fun y => ENNReal.ofReal (‖y‖ ^ p)
        with hF
      rw [show ∫⁻ x in Metric.ball c R, ENNReal.ofReal _ = ∫⁻ x, F (x - c) by
          rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ Metric.ball c R
          · simp_all [dist_eq_norm]
          simp_all [dist_eq_norm], lintegral_sub_right_eq_self F c]
      set F : ℂ → ℝ≥0∞ := (Metric.ball _ R).indicator _
        with hF
      set g : ℝ → ℝ≥0∞ := (Ioo 0 R).indicator  fun r => ENNReal.ofReal (r ^ (p + 1))  with hg
      have hgm : Measurable g :=
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator measurableSet_Ioo
      calc _ = ∫⁻ q in Complex.polarCoord.target, g q.1 := (Complex.lintegral_comp_polarCoord_symm F).symm.trans (setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet (by
          intro q hq
          have hq1  := hq.1
          have hnorm : ‖Complex.polarCoord.symm q‖ = q.1 := by
            simp [abs_of_pos hq1]
          by_cases hqR : q.1 < R
          · grind [indicator_of_mem, mem_ball_zero_iff, smul_eq_mul, ENNReal.ofReal_mul, mul_comm, Real.rpow_add_one]
          · have hmem : Complex.polarCoord.symm q ∉ Metric.ball (0 : ℂ) R := by
              grind [mem_ball_zero_iff]
            simp_all))
        _ = ∫⁻ q, g q.1 ∂ (volume.restrict _).prod
              (volume.restrict (Ioo (-Real.pi) Real.pi))  := by
            rw [Complex.polarCoord_target, Measure.volume_eq_prod, Measure.prod_restrict]
        _ = _ :=
            lintegral_prod _ (by fun_prop)
        _ = (∫⁻ r in Ioi (0 : ℝ), g r) * ENNReal.ofReal (2 * Real.pi) := by
            grind [setLIntegral_const, Real.volume_Ioo, lintegral_mul_const]
        _ = _ := by
            rw [show ∫⁻ r in Ioi _, g r = ENNReal.ofReal _ by
                rw [setLIntegral_eq_of_support_subset, hg, lintegral_indicator measurableSet_Ioo,
                  show ∫⁻ r in Ioo 0 R, ENNReal.ofReal _ = ENNReal.ofReal (R ^ (p + 2) / (p + 2)) by
                    rw [← ofReal_integral_eq_lintegral_ofReal (((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
                                                                  (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set Ioo_subset_Ioc_self) (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => Real.rpow_nonneg hr.1.le _)]
                    congr 1
                    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
                      integral_rpow (Or.inl (by linarith)), show p + 1 + 1 = p + 2 by ring,
                      Real.zero_rpow (by linarith : p + 2 ≠ 0), sub_zero]]
                intro r hr
                simp_all, ← ENNReal.ofReal_mul (div_nonneg (by positivity) (by linarith))]
            ring_nf).le

include hX hγ hγ2 hM

/-- The near-root rooted estimate, uniform in the root `‖z‖ ≤ R` and the softening
`0 ≤ ε ≤ 1`: for every nonnegative measurable `f`, `E[I_ε(z)^{-q} ∫ f dM]` is bounded by a
constant times the Lebesgue integral of `f`. -/
theorem bpz_near_root_bound {χ α₁ α₂ α₃ q : ℝ} (hR : 0 ≤ R) (hq : 0 ≤ q) :
    ∃ C , 0 ≤ C ∧ ∀ z , ‖z‖ ≤ R → ∀ ε , 0 ≤ ε → ε ≤ 1 →
      ∀ f , Measurable f →
        ∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ ε (M ω) z ^ (-q) * ∫⁻ x, f x ∂M ω ∂P ≤
          ENNReal.ofReal C * ∫⁻ x, f x ∂volume := by
  obtain ⟨B, hB, hBz⟩ := bpzMass_negMoment_uniform   (α₂ := α₂) (α₃ := α₃)
    P X hX hγ hγ2 M hM R hR q hq
  refine ⟨(2 : ℝ) ^ (γ ^ 2 * q) * B.toReal, by positivity, ?_⟩
  intro z hz ε hε0 hε1 f hf
  have h2 : ∫⁻ ω, bpzMass γ χ α₁ α₂ α₃ ε _ z ^ (-q) ∂P ≤ B := hBz z hz ε hε0 hε1
  have h3 : _ ≤ ∫⁻ x, f x ∂volume :=
    lintegral_mono' (show gmcReferenceMeasure ≤ (volume : Measure ℂ) by
      have h : gmcReferenceMeasure ≤ (volume : Measure ℂ).withDensity (1 : ℂ → ℝ≥0∞) := by
        refine withDensity_mono (Filter.Eventually.of_forall fun x => ?_)
        have h1 : 1 ≤ normPlus x := le_max_left ..
        have h2 : normPlus x ^ (-4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
        simp_all
      rwa [withDensity_one] at h) le_rfl
  calc _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (γ ^ 2 * q)) * B * ∫⁻ x, f x ∂volume := (bpz_rooted_bound     P X hX hγ hγ2 M hM ε q
                                                                     hq z f hf).trans (by gcongr)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (γ ^ 2 * q) * B.toReal) * ∫⁻ x, f x ∂volume := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB.ne]

end DOZZ.Proofs
