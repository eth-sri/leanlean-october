module

public import HypoellipticAleksandrov.Parabolic.LocalGluing
public import HypoellipticAleksandrov.Parabolic.ScalarClassical
public import HypoellipticAleksandrov.Parabolic.KrylovEstimate.ResidualNorm
public import HypoellipticAleksandrov.Parabolic.LocalClassical
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import HypoellipticAleksandrov.Measure.TimeVelocity
import HypoellipticAleksandrov.Parabolic.C2ToScalarC12
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.Parabolic.KrylovEstimate
open PDE Real Finset

variable {N : ℕ}

section
open Filter MeasureTheory Set
open scoped Topology Convolution ContDiff
private def mollBump (N n : ℕ) : ContDiffBump (0 : TimeVelocity N) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith⟩

private lemma conv_close (f : TimeVelocity N → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z,
      |(((mollBump N n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z - f z| ≤ ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp
    (hc.uniformContinuous_of_continuous hf) ε hε
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ))] with n hn z
  simpa only [dist_eq] using (mollBump N n).dist_normed_convolution_le
    hf.aestronglyMeasurable (μ := volume) (x₀ := z) (ε := ε) (fun x hx => (hd (lt_trans hx hn)).le)

private lemma hasDerivAt_conv_time (φ g : TimeVelocity N → ℝ)
    (hφc : Continuous φ) (hφk : HasCompactSupport φ)
    (hgc : Continuous g) (hgdt : Continuous (scalarTimeDerivative g))
    (hgdtk : HasCompactSupport (scalarTimeDerivative g))
    (hgd : ∀ z : TimeVelocity N, DifferentiableAt ℝ (fun r => g (r, z.2)) z.1) (z : TimeVelocity N) :
    scalarTimeDerivative (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) z =
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (scalarTimeDerivative g)) z := by
  obtain ⟨C, hC⟩ := hgdtk.exists_bound_of_continuous hgdt
  have hint (r : ℝ) : Integrable (fun y : TimeVelocity N => φ y * g (r - y.1, z.2 - y.2)) volume :=
    (hφc.mul (hgc.comp ((continuous_const.sub continuous_fst).prodMk
      (continuous_const.sub continuous_snd)))).integrable_of_hasCompactSupport hφk.mul_right
  have hd : HasDerivAt (fun r => ∫ y : TimeVelocity N, φ y * g (r - y.1, z.2 - y.2))
      (∫ y : TimeVelocity N, φ y * scalarTimeDerivative g (z.1 - y.1, z.2 - y.2)) z.1 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := z.1)
      (F := fun r (y : TimeVelocity N) => φ y * g (r - y.1, z.2 - y.2))
      (F' := fun r (y : TimeVelocity N) => φ y * scalarTimeDerivative g (r - y.1, z.2 - y.2))
      (bound := fun y => ‖φ y‖ * C) univ_mem
      (Eventually.of_forall fun r => (hint r).aestronglyMeasurable) (hint z.1)
      ((hφc.mul (hgdt.comp ((continuous_const.sub continuous_fst).prodMk
        (continuous_const.sub continuous_snd)))).aestronglyMeasurable)
      (Eventually.of_forall fun y r _ => ?_)
      ((hφc.norm.mul continuous_const).integrable_of_hasCompactSupport (hφk.norm.mul_right))
      (Eventually.of_forall fun y r _ => ?_)).2
    · simpa [norm_mul] using mul_le_mul_of_nonneg_left (hC (r - y.1, z.2 - y.2)) (norm_nonneg (φ y))
    · have h1 : HasDerivAt (fun r => g (r - y.1, z.2 - y.2))
          (scalarTimeDerivative g (r - y.1, z.2 - y.2)) r := by
        simpa only [Function.comp_def, id_eq, scalarTimeDerivative, mul_one] using
          ((hgd (r - y.1, z.2 - y.2)).hasDerivAt.comp r ((hasDerivAt_id r).sub_const y.1))
      simpa using h1.const_mul (φ y)
  simpa [scalarTimeDerivative, convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    Prod.sub_def] using hd.deriv

private lemma hasDerivAt_conv_vel (φ h : TimeVelocity N → ℝ)
    (hφs : ContDiff ℝ (⊤ : ℕ∞) φ) (hφk : HasCompactSupport φ)
    (hhc : Continuous h)
    (hhd : ∀ z : TimeVelocity N, DifferentiableAt ℝ (fun v => h (z.1, v)) z.2)
    (hhgc : Continuous (scalarSpatialGradient h))
    (hhgk : HasCompactSupport (scalarSpatialGradient h))
    (z : TimeVelocity N) (i : Fin N) :
    scalarSpatialGradient (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) z i =
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun u => scalarSpatialGradient h u i)) z := by
  have hφc := hφs.continuous
  obtain ⟨C, hC⟩ := hhgk.exists_bound_of_continuous hhgc
  have hhint (x : Vec N) :
      Integrable (fun y : TimeVelocity N => φ y * h (z.1 - y.1, x - y.2)) volume :=
    (hφc.mul (hhc.comp ((continuous_const.sub continuous_fst).prodMk
      (continuous_const.sub continuous_snd)))).integrable_of_hasCompactSupport hφk.mul_right
  have hd : HasDerivAt (fun s : ℝ => ∫ y : TimeVelocity N,
        φ y * h (z.1 - y.1, (z.2 + s • basisVec i) - y.2))
      (∫ y : TimeVelocity N, φ y * scalarSpatialGradient h (z.1 - y.1, z.2 - y.2) i) 0 := by
    have h0 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (x₀ := (0 : ℝ))
      (F := fun s (y : TimeVelocity N) => φ y * h (z.1 - y.1, (z.2 + s • basisVec i) - y.2))
      (F' := fun s (y : TimeVelocity N) => φ y * scalarSpatialGradient h (z.1 - y.1, (z.2 + s • basisVec i) - y.2) i)
      (bound := fun y => ‖φ y‖ * C) univ_mem
      (Eventually.of_forall fun s => (hhint (z.2 + s • basisVec i)).aestronglyMeasurable)
      (by simpa using hhint z.2)
      (by
        have hc : Continuous (fun y : TimeVelocity N =>
            φ y * scalarSpatialGradient h (z.1 - y.1, z.2 + (0 : ℝ) • basisVec i - y.2) i) :=
          hφc.mul (((continuous_apply i).comp hhgc).comp
            ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))
        exact hc.aestronglyMeasurable)
      (Eventually.of_forall fun y s _ => ?_)
      ((hφc.norm.mul continuous_const).integrable_of_hasCompactSupport (hφk.norm.mul_right))
      (Eventually.of_forall fun y s _ => ?_)).2
    · simpa using h0
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm _ i).trans (hC (z.1 - y.1, z.2 + s • basisVec i - y.2)))
        (norm_nonneg _)
    · have h1 : HasDerivAt (fun s : ℝ => z.2 + s • basisVec i - y.2) (basisVec i) s := by
        simpa using (((hasDerivAt_id s).smul_const (basisVec i)).const_add z.2).sub_const y.2
      have h2 := (hhd (z.1 - y.1, z.2 + s • basisVec i - y.2)).hasFDerivAt.comp_hasDerivAt s h1
      simpa only [Function.comp_def, scalarSpatialGradient, classicalGradient] using h2.const_mul (φ y)
  have hwdiff : DifferentiableAt ℝ
      (fun x => (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) (z.1, x)) z.2 :=
    (((hφk.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφs hhc.locallyIntegrable).differentiable
      (by simp)).comp (differentiable_const z.1 |>.prodMk differentiable_id)) z.2
  have hline : HasDerivAt (fun s : ℝ =>
        (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) (z.1, z.2 + s • basisVec i))
      (scalarSpatialGradient (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) z i) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => z.2 + s • basisVec i) (basisVec i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec i)).const_add z.2
    have h2 : HasFDerivAt (fun x => (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) (z.1, x))
        (fderiv ℝ (fun x => (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) (z.1, x)) z.2)
        (z.2 + (0 : ℝ) • basisVec i) := by simpa using hwdiff.hasFDerivAt
    simpa only [Function.comp_def, scalarSpatialGradient, classicalGradient] using h2.comp_hasDerivAt 0 h1
  have := hline.unique (by simpa [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Prod.sub_def] using hd)
  simpa [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Prod.sub_def] using this

private lemma hessian_eq_grad_of_grad (f : TimeVelocity N → ℝ) (z : TimeVelocity N)
    (hf : ContDiffAt ℝ 2 (fun v => f (z.1, v)) z.2) (i j : Fin N) :
    scalarSpatialHessian f z i j =
      scalarSpatialGradient (fun u => scalarSpatialGradient f u j) z i := by
  have hd : DifferentiableAt ℝ (fun y : Vec N =>
      classicalGradient (fun w => f (z.1, w)) y) z.2 := by
    rw [differentiableAt_pi]
    intro k
    exact (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _))
  have hproj : HasFDerivAt (fun y : Vec N =>
      (classicalGradient (fun w => f (z.1, w)) y) j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j).comp
        (fderiv ℝ (fun y => classicalGradient (fun w => f (z.1, w)) y) z.2)) z.2 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j).hasFDerivAt.comp z.2 hd.hasFDerivAt
  simpa [scalarSpatialHessian, scalarSpatialGradient, classicalGradient] using
    congrArg (fun L : Vec N →L[ℝ] ℝ => L (basisVec i)) hproj.fderiv.symm

section
variable {V K : Set (TimeVelocity N)} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) (q : TimeVelocity N → ℝ) (hq : IsScalarC12On q V)
include hV hK hKV hq

private lemma exists_compact_c12_cutoff :
    ∃ g : TimeVelocity N → ℝ,
      Continuous g ∧ HasCompactSupport g ∧
      (∀ z : TimeVelocity N, DifferentiableAt ℝ (fun r => g (r, z.2)) z.1) ∧
      (∀ z : TimeVelocity N, ContDiffAt ℝ 2 (fun v => g (z.1, v)) z.2) ∧
      Continuous (scalarTimeDerivative g) ∧ HasCompactSupport (scalarTimeDerivative g) ∧
      Continuous (scalarSpatialGradient g) ∧ HasCompactSupport (scalarSpatialGradient g) ∧
      (∀ i j, Continuous (fun z => scalarSpatialHessian g z i j)) ∧
      (∀ i j, HasCompactSupport (fun z => scalarSpatialHessian g z i j)) ∧
      (∀ j, HasCompactSupport (fun z => (fun i => scalarSpatialHessian g z i j : Vec N))) ∧
      g =ᶠ[𝓝ˢ K] q := by
  obtain ⟨U, hU, hKU, hUV, hcU⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨b, hb, hbOne, hbU⟩ := exists_smooth_cutoff_tsupport_subset hK hU hKU
  have hbV := hbU.trans (subset_closure.trans hUV)
  have hbc : HasCompactSupport b := hcU.of_isClosed_subset (isClosed_tsupport _) (hbU.trans subset_closure)
  let g : TimeVelocity N → ℝ := fun z => b z * q z
  have hgsupp : tsupport g ⊆ tsupport b := tsupport_mul_subset_left
  have hgc : Continuous g :=
    (hb.continuous.continuousOn.mul hq.continuousOn).continuous_of_tsupport_subset hV (hgsupp.trans hbV)
  have hgk := hbc.of_isClosed_subset (isClosed_tsupport _) hgsupp
  have hg_zero_nhds {z : TimeVelocity N} (hz : z ∉ tsupport b) : g =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hz] with y hy
    simp [g, image_eq_zero_of_notMem_tsupport hy]
  have hbt : ∀ z : TimeVelocity N, DifferentiableAt ℝ (fun r => b (r, z.2)) z.1 := fun z =>
    ((hb.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const z.2))) z.1
  have hbv : ∀ z : TimeVelocity N, ContDiffAt ℝ 2 (fun v => b (z.1, v)) z.2 := fun z =>
    ((hb.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hgt : ∀ z : TimeVelocity N, DifferentiableAt ℝ (fun r => g (r, z.2)) z.1 := fun z => by
    by_cases hz : z ∈ V
    · exact (hbt z).mul (hq.timeSlice_differentiableAt hz)
    · have h0 : (fun r => g (r, z.2)) =ᶠ[𝓝 z.1] 0 :=
        (continuous_id.prodMk continuous_const).continuousAt.eventually (hg_zero_nhds (fun h => hz (hbV h)))
      exact (differentiableAt_const 0).congr_of_eventuallyEq h0
  have hgv : ∀ z : TimeVelocity N, ContDiffAt ℝ 2 (fun v => g (z.1, v)) z.2 := fun z => by
    by_cases hz : z ∈ V
    · exact (hbv z).mul (hq.spatialSlice_contDiffAt hz)
    · have h0 : (fun v => g (z.1, v)) =ᶠ[𝓝 z.2] 0 :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually (hg_zero_nhds (fun h => hz (hbV h)))
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h0
  have hdt_zero {z : TimeVelocity N} (hz : z ∉ tsupport b) : scalarTimeDerivative g z = 0 := by
    have h0 : (fun r => g (r, z.2)) =ᶠ[𝓝 z.1] 0 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (hg_zero_nhds hz)
    simpa [scalarTimeDerivative] using h0.deriv_eq
  have hgrad_zero {z : TimeVelocity N} (hz : z ∉ tsupport b) : scalarSpatialGradient g z = 0 := by
    have h0 : (fun v => g (z.1, v)) =ᶠ[𝓝 z.2] 0 :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (hg_zero_nhds hz)
    ext i; simp only [scalarSpatialGradient, classicalGradient, h0.fderiv_eq, Pi.zero_apply]
    change fderiv ℝ (fun _ : Vec N => (0 : ℝ)) z.2 (basisVec i) = 0
    simp
  have hhess_zero {z : TimeVelocity N} (hz : z ∉ tsupport b) (i j : Fin N) :
      scalarSpatialHessian g z i j = 0 := by
    have h0 : (fun v => scalarSpatialGradient g (z.1, v)) =ᶠ[𝓝 z.2] 0 := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
        ((isClosed_tsupport b).isOpen_compl.mem_nhds hz)] with v hv
      exact hgrad_zero hv
    change (fderiv ℝ (fun v => scalarSpatialGradient g (z.1, v)) z.2 (basisVec i)) j = 0
    rw [h0.fderiv_eq]
    change (fderiv ℝ (fun _ : Vec N => (0 : Vec N)) z.2 (basisVec i)) j = 0
    simp
  have hdt_supp : tsupport (scalarTimeDerivative g) ⊆ tsupport b :=
    closure_minimal (fun z hz => by_contra fun h => hz (hdt_zero h)) (isClosed_tsupport b)
  have hgrad_supp : tsupport (scalarSpatialGradient g) ⊆ tsupport b :=
    closure_minimal (fun z hz => by_contra fun h => hz (hgrad_zero h)) (isClosed_tsupport b)
  have hb_c12 : IsScalarC12On b V := isScalarC12On_of_contDiff_two (hb.of_le (by simp)) V
  have hdt_eq : EqOn (scalarTimeDerivative g)
      (fun z => scalarTimeDerivative b z * q z + b z * scalarTimeDerivative q z) V := fun z hz => by
    simpa [scalarTimeDerivative, g] using ((hbt z).hasDerivAt.fun_mul (hq.timeSlice_differentiableAt hz).hasDerivAt).deriv
  have hgrad_eq : EqOn (scalarSpatialGradient g)
      (fun z => b z • scalarSpatialGradient q z + q z • scalarSpatialGradient b z) V := fun z hz => by
    ext i
    have h1 := ((hbv z).differentiableAt (by norm_num)).hasFDerivAt.fun_mul
      ((hq.spatialSlice_contDiffAt hz).differentiableAt (by norm_num)).hasFDerivAt
    simpa [scalarSpatialGradient, classicalGradient, g, add_comm] using
      congrArg (fun L : Vec N →L[ℝ] ℝ => L (basisVec i)) h1.fderiv
  have hhess_eq (i j : Fin N) : EqOn (fun z => scalarSpatialHessian g z i j) (fun z =>
      b z * scalarSpatialHessian q z i j + scalarSpatialGradient b z i * scalarSpatialGradient q z j +
      scalarSpatialGradient q z i * scalarSpatialGradient b z j + q z * scalarSpatialHessian b z i j) V := by
    intro z hz
    dsimp only
    rw [hessian_eq_grad_of_grad g z (hgv z) i j]
    have hloc : (fun v => scalarSpatialGradient g (z.1, v) j) =ᶠ[𝓝 z.2]
        (fun v => b (z.1, v) * scalarSpatialGradient q (z.1, v) j +
          q (z.1, v) * scalarSpatialGradient b (z.1, v) j) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually (hV.mem_nhds hz)] with v hv
      simpa using congrFun (hgrad_eq hv) j
    have hqj : DifferentiableAt ℝ (fun v => scalarSpatialGradient q (z.1, v) j) z.2 :=
      (((hq.spatialSlice_contDiffAt hz).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).clm_apply (differentiableAt_const _)
    have hbj : DifferentiableAt ℝ (fun v => scalarSpatialGradient b (z.1, v) j) z.2 :=
      (((hbv z).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).clm_apply (differentiableAt_const _)
    have hfd := ((((hbv z).differentiableAt (by norm_num)).hasFDerivAt.fun_mul hqj.hasFDerivAt).fun_add
      (((hq.spatialSlice_contDiffAt hz).differentiableAt (by norm_num)).hasFDerivAt.fun_mul hbj.hasFDerivAt))
    have hval := congrArg (fun L : Vec N →L[ℝ] ℝ => L (basisVec i))
      (hloc.fderiv_eq.trans hfd.fderiv)
    have hqi := hessian_eq_grad_of_grad q z (hq.spatialSlice_contDiffAt hz) i j
    have hbi := hessian_eq_grad_of_grad b z (hbv z) i j
    simp only [scalarSpatialGradient, classicalGradient, add_apply,
      smul_apply, smul_eq_mul] at hval hqi hbi ⊢
    rw [hval, ← hqi, ← hbi]; ring
  have hgdt_c :=
    (((hb_c12.continuousOn_scalarTimeDerivative.mul hq.continuousOn).add
      (hb.continuous.continuousOn.mul hq.continuousOn_scalarTimeDerivative)).congr hdt_eq).continuous_of_tsupport_subset
      hV (hdt_supp.trans hbV)
  have hgrad_c :=
    (((hb.continuous.continuousOn.smul hq.continuousOn_scalarSpatialGradient).add
      (hq.continuousOn.smul hb_c12.continuousOn_scalarSpatialGradient)).congr hgrad_eq).continuous_of_tsupport_subset
      hV (hgrad_supp.trans hbV)
  have hhess_ij_supp (i j : Fin N) : tsupport (fun z => scalarSpatialHessian g z i j) ⊆ tsupport b :=
    closure_minimal (fun z hz => by_contra fun h => hz (hhess_zero h i j)) (isClosed_tsupport b)
  have hhess_ij_c (i j : Fin N) : Continuous (fun z => scalarSpatialHessian g z i j) := by
    have hqij :=
      (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hq.continuousOn_scalarSpatialHessian)
    have hbij :=
      (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hb_c12.continuousOn_scalarSpatialHessian)
    have hqi :=
      (continuous_apply i).comp_continuousOn hq.continuousOn_scalarSpatialGradient
    have hqj :=
      (continuous_apply j).comp_continuousOn hq.continuousOn_scalarSpatialGradient
    have hbi :=
      (continuous_apply i).comp_continuousOn hb_c12.continuousOn_scalarSpatialGradient
    have hbj :=
      (continuous_apply j).comp_continuousOn hb_c12.continuousOn_scalarSpatialGradient
    exact (((((hb.continuous.continuousOn.mul hqij).add (hbi.mul hqj)).add (hqi.mul hbj)).add
      (hq.continuousOn.mul hbij)).congr (hhess_eq i j)).continuous_of_tsupport_subset
      hV ((hhess_ij_supp i j).trans hbV)
  refine ⟨g, hgc, hgk, hgt, hgv, hgdt_c, hbc.of_isClosed_subset (isClosed_tsupport _) hdt_supp,
    hgrad_c, hbc.of_isClosed_subset (isClosed_tsupport _) hgrad_supp, hhess_ij_c,
    fun i j => hbc.of_isClosed_subset (isClosed_tsupport _) (hhess_ij_supp i j),
    fun j => hbc.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun u hu => by_contra fun h => hu (funext fun k => hhess_zero h k j)) (isClosed_tsupport b)),
    by filter_upwards [hbOne] with z hz; simp [g, hz]⟩

/-- Smooth functions approximate all selected scalar derivatives on interior compact sets. -/
theorem exists_smooth_scalar_jet_close
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : TimeVelocity N → ℝ, ContDiff ℝ 2 w ∧
      ∀ z ∈ K,
        |w z - q z| ≤ ε ∧
        |scalarTimeDerivative w z - scalarTimeDerivative q z| ≤ ε ∧
        (∀ i : Fin N, |scalarSpatialGradient w z i -
          scalarSpatialGradient q z i| ≤ ε) ∧
        (∀ i j : Fin N, |scalarSpatialHessian w z i j -
          scalarSpatialHessian q z i j| ≤ ε) := by
  obtain ⟨g, hgc, hgk, hgt, hgv, hgdt_c, hdt_k, hgrad_c, hgrad_k, hhess_ij_c, hhess_ij_k, hhess_col_k, hgK⟩ :=
    exists_compact_c12_cutoff hV hK hKV q hq
  have hgrad_i_c (i : Fin N) :=
    (continuous_apply i).comp hgrad_c
  have hgrad_i_k (i : Fin N) :=
    hgrad_k.comp_left (g := fun v : Vec N => v i) rfl
  have av := conv_close g hgc hgk hε
  have atime := conv_close (scalarTimeDerivative g) hgdt_c hdt_k hε
  have ag :=
    eventually_all.mpr fun i => conv_close _ (hgrad_i_c i) (hgrad_i_k i) hε
  have ah :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => conv_close _ (hhess_ij_c i j) (hhess_ij_k i j) hε
  obtain ⟨n, hv, ht, hgr, hhe⟩ := (av.and (atime.and (ag.and ah))).exists
  have hφs : ContDiff ℝ (⊤ : ℕ∞) ((mollBump N n).normed (volume : Measure (TimeVelocity N))) :=
    (mollBump N n).contDiff_normed
  have hφk : HasCompactSupport ((mollBump N n).normed (volume : Measure (TimeVelocity N))) :=
    (mollBump N n).hasCompactSupport_normed
  generalize ((mollBump N n).normed (volume : Measure (TimeVelocity N))) = φ at hv ht hgr hhe hφs hφk
  have hws : ContDiff ℝ (⊤ : ℕ∞) (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    hφk.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφs hgc.locallyIntegrable
  have hw2 : ContDiff ℝ 2 (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) :=
    hws.of_le (by simp)
  obtain ⟨O, hOo, hKO, hgO⟩ := eventually_nhdsSet_iff_exists.mp hgK
  refine ⟨φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g, hw2, fun z hz => ?_⟩
  have hgz : g =ᶠ[𝓝 z] q := Eventually.mono (hOo.mem_nhds (hKO hz)) hgO
  have hgt_eq : scalarTimeDerivative g z = scalarTimeDerivative q z :=
    EventuallyEq.deriv_eq
      ((continuous_id.prodMk continuous_const).continuousAt.eventually hgz)
  have hgv_eq (i : Fin N) : scalarSpatialGradient g z i = scalarSpatialGradient q z i :=
    congrArg (fun L : Vec N →L[ℝ] ℝ => L (basisVec i))
      (EventuallyEq.fderiv_eq
        ((continuous_const.prodMk continuous_id).continuousAt.eventually hgz))
  have hgh_eq (i j : Fin N) : scalarSpatialHessian g z i j = scalarSpatialHessian q z i j := by
    have hgrad_loc : (fun v => scalarSpatialGradient g (z.1, v)) =ᶠ[𝓝 z.2]
        (fun v => scalarSpatialGradient q (z.1, v)) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually (hOo.mem_nhds (hKO hz))] with v hv
      have hgv' := Eventually.mono (hOo.mem_nhds hv) hgO
      ext k; exact congrArg (fun L : Vec N →L[ℝ] ℝ => L (basisVec k))
        (EventuallyEq.fderiv_eq
          ((continuous_const.prodMk continuous_id).continuousAt.eventually hgv'))
    change (fderiv ℝ (fun v => scalarSpatialGradient g (z.1, v)) z.2 (basisVec i)) j =
      (fderiv ℝ (fun v => scalarSpatialGradient q (z.1, v)) z.2 (basisVec i)) j
    rw [hgrad_loc.fderiv_eq]
  constructor
  · rw [← hgO z (hKO hz)]; exact hv z
  constructor
  · rw [hasDerivAt_conv_time φ g hφs.continuous hφk hgc hgdt_c hdt_k
      hgt z, ← hgt_eq]; exact ht z
  constructor
  · intro i
    rw [hasDerivAt_conv_vel φ g hφs hφk hgc
      (fun u => (hgv u).differentiableAt (by norm_num)) hgrad_c hgrad_k z i, ← hgv_eq i]; exact hgr i z
  · intro i j
    rw [hessian_eq_grad_of_grad (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) z
      ((hw2.comp (contDiff_const.prodMk contDiff_id)).contDiffAt) i j]
    have hgrad_fn :=
      funext fun u => hasDerivAt_conv_vel φ g hφs hφk hgc
        (fun p => (hgv p).differentiableAt (by norm_num)) hgrad_c hgrad_k u j
    rw [hgrad_fn]
    have hgrad_j_diff : ∀ u : TimeVelocity N, DifferentiableAt ℝ (fun v => scalarSpatialGradient g (u.1, v) j) u.2 := fun u =>
      (((hgv u).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
    have hgrad_j_grad_eq := funext fun u => funext fun k =>
      (hessian_eq_grad_of_grad g u (hgv u) k j).symm
    have hgrad_j_gc : Continuous (scalarSpatialGradient (fun p => scalarSpatialGradient g p j)) := by
      rw [hgrad_j_grad_eq]; exact continuous_pi fun k => hhess_ij_c k j
    have hgrad_j_gk : HasCompactSupport (scalarSpatialGradient (fun p => scalarSpatialGradient g p j)) := by
      rw [hgrad_j_grad_eq]; exact hhess_col_k j
    rw [hasDerivAt_conv_vel φ (fun u => scalarSpatialGradient g u j) hφs hφk (hgrad_i_c j)
      hgrad_j_diff hgrad_j_gc hgrad_j_gk z i]
    have hEq := funext fun u => (hessian_eq_grad_of_grad g u (hgv u) i j).symm
    rw [hEq, ← hgh_eq i j]; exact hhe i j z
end

end

section
open Filter
open scoped Topology
section
variable (w : TimeVelocity N → ℝ) (hw : ContDiff ℝ 2 w)
include hw

private theorem coordinate_single_smooth (c : TimeVelocityCoord N) (z : TimeVelocity N) :
    TimeVelocityMultiIndex.coordinateIteratedFDeriv (Pi.single c 1) w z =
      fderiv ℝ w z (timeVelocityBasis c) := by
  have hs := TimeVelocityMultiIndex.coordinateIteratedFDeriv_add_single_at
    (0 : TimeVelocityMultiIndex N) c w z (by
      simpa [TimeVelocityMultiIndex.order, VelocityMultiIndex.order,
        TimeVelocityMultiIndex.timeOrder, TimeVelocityMultiIndex.velocity, zero_add] using
        (hw.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt)
  have hzero : TimeVelocityMultiIndex.coordinateIteratedFDeriv
      (0 : TimeVelocityMultiIndex N) w = w := by
    funext y
    exact TimeVelocityMultiIndex.coordinateIteratedFDeriv_zero w y
  simpa only [zero_add, hzero] using hs

/-- The scalar time derivative equals the joint directional derivative. -/
theorem scalarTimeDerivative_eq_timeDerivative (z : TimeVelocity N) :
    scalarTimeDerivative w z = timeDerivative w z := by
  rw [scalarTimeDerivative_eq_coordinateIteratedFDeriv_of_contDiff_two hw z,
    coordinate_single_smooth w hw]
  rfl
/-- The scalar Hessian equals the joint velocity Hessian. -/
theorem scalarSpatialHessian_eq_velocityHessian (z : TimeVelocity N) :
    scalarSpatialHessian w z = velocityHessian w z := by
  ext i j
  rw [scalarSpatialHessian_apply_eq_coordinateIteratedFDeriv_of_contDiff_two hw z i j]
  have ho : TimeVelocityMultiIndex.order
      (Pi.single (velocityCoord j) 1 : TimeVelocityMultiIndex N) + 1 = 2 := by
    simp
  have hs := TimeVelocityMultiIndex.coordinateIteratedFDeriv_add_single_at
    (Pi.single (velocityCoord j) 1) (velocityCoord i) w z (by
      simpa using! hw.contDiffAt)
  have hf : TimeVelocityMultiIndex.coordinateIteratedFDeriv
      (Pi.single (velocityCoord j) 1) w =
      (fun y => fderiv ℝ w y (timeVelocityBasis (velocityCoord j))) := by
    funext y
    exact coordinate_single_smooth w hw _ y
  rw [hs, hf]
  have hd := ((hw.fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num)) z
  rw [fderiv_clm_apply hd (differentiableAt_const (c :=
    timeVelocityBasis (velocityCoord j)))]
  simp [timeVelocityBasis_velocity, velocityHessian, basisVec]
end

end

section
open Set MeasureTheory
/-- The scalar residual is continuous wherever the coefficient and selected jet are continuous. -/
theorem continuousOn_residual {V : Set (TimeVelocity N)}
    (a : TimeVelocity N → Mat N) (q : TimeVelocity N → ℝ)
    (ha : ContinuousOn a V) (hq : IsScalarC12On q V) :
    ContinuousOn (residual a q) V := by
  apply hq.continuousOn_scalarTimeDerivative.sub
  unfold matrixContraction
  apply continuousOn_finset_sum
  intro i _
  apply continuousOn_finset_sum
  intro j _
  exact (((continuous_apply j).comp_continuousOn
    ((continuous_apply i).comp_continuousOn ha)).mul
    ((continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hq.continuousOn_scalarSpatialHessian)))

/-- Smooth functions and continuous coefficients have a continuous scalar residual. -/
theorem continuous_residual (a : TimeVelocity N → Mat N)
    (q : TimeVelocity N → ℝ) (ha : Continuous a) (hq : ContDiff ℝ 2 q) :
    Continuous (residual a q) := by
  apply continuousOn_univ.mp
  exact continuousOn_residual a q ha.continuousOn (isScalarC12On_of_contDiff_two hq univ)

/-- A bounded coefficient contraction amplifies uniform selected-jet errors by a finite factor. -/
theorem residual_difference_le (a : Mat N)
    (q w : TimeVelocity N → ℝ) (z : TimeVelocity N) {δ M : ℝ}
    (hδ : 0 ≤ δ) (hM : (∑ i, ∑ j, |a i j|) ≤ M)
    (ht : |scalarTimeDerivative w z - scalarTimeDerivative q z| ≤ δ)
    (hh : ∀ i j, |scalarSpatialHessian w z i j - scalarSpatialHessian q z i j| ≤ δ) :
    |residual (fun _ => a) w z - residual (fun _ => a) q z| ≤ δ * (1 + M) := by
  have hmat : |matrixContraction a (scalarSpatialHessian w z) -
      matrixContraction a (scalarSpatialHessian q z)| ≤ δ * M := by
    simp only [matrixContraction, ← sum_sub_distrib, ← mul_sub]
    calc
      |∑ i, ∑ j, a i j * (scalarSpatialHessian w z i j -
          scalarSpatialHessian q z i j)| ≤
          ∑ i, ∑ j, |a i j * (scalarSpatialHessian w z i j -
            scalarSpatialHessian q z i j)| := by
        exact (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, |a i j| * δ := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hh i j) (abs_nonneg _)
      _ ≤ δ * M := by
        simp only [← sum_mul]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hM hδ
  have he : residual (fun _ => a) w z - residual (fun _ => a) q z =
      (scalarTimeDerivative w z - scalarTimeDerivative q z) -
      (matrixContraction a (scalarSpatialHessian w z) -
        matrixContraction a (scalarSpatialHessian q z)) := by unfold residual; ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add ht hmat).trans_eq (by ring))

/-- A nonnegative source plus a constant bounds the positive residual in the restricted norm. -/
theorem positive_norm_le_add_constant {Q : Set (TimeVelocity N)} (hQ : MeasurableSet Q)
    (hfinite : volume Q < ⊤) (F G : TimeVelocity N → ℝ)
    (hF : AEStronglyMeasurable F (volume.restrict Q))
    (hG : MemLp G (parabolicExponent N) (volume.restrict Q))
    (hG0 : ∀ z ∈ Q, 0 ≤ G z) {e : ℝ} (he : 0 ≤ e)
    (hbound : ∀ z ∈ Q, F z ≤ G z + e) :
    parabolicLpNormOn N (fun z => max (F z) 0) Q ≤
      parabolicLpNormOn N G Q + e * parabolicLpNormOn N (fun _ => (1 : ℝ)) Q := by
  letI : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
  have hc : MemLp (fun _ : TimeVelocity N => e) (parabolicExponent N)
      (volume.restrict Q) := memLp_const e
  have hsum := hG.add hc
  have hm : AEStronglyMeasurable (fun z => max (F z) 0) (volume.restrict Q) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable hF
  have hle : ∀ᵐ z ∂volume.restrict Q, ‖max (F z) 0‖ ≤ ‖G z + e‖ := by
    filter_upwards [ae_restrict_mem hQ] with z hz
    rw [norm_eq_abs, abs_of_nonneg (le_max_right _ _), norm_eq_abs,
      abs_of_nonneg (add_nonneg (hG0 z hz) he)]
    exact max_le (hbound z hz) (add_nonneg (hG0 z hz) he)
  have hmono := ENNReal.toReal_mono hsum.eLpNorm_ne_top (eLpNorm_mono_ae hm hle)
  have hadd := lpNorm_add_le hG (by simp [parabolicExponent]) (g := fun _ => e)
  have hconst : lpNorm (fun _ : TimeVelocity N => e) (parabolicExponent N)
      (volume.restrict Q) = e * parabolicLpNormOn N (fun _ => (1 : ℝ)) Q := by
    have h := lpNorm_const_smul e (fun _ : TimeVelocity N => (1 : ℝ))
      (volume.restrict Q) (p := parabolicExponent N)
    simpa only [Pi.smul_def, smul_eq_mul, mul_one, coe_nnnorm, norm_eq_abs, abs_of_nonneg he]
      using! h
  exact hmono.trans (hadd.trans_eq (by rw [hconst]; rfl))
end

end HypoellipticAleksandrov.Parabolic.KrylovEstimate
