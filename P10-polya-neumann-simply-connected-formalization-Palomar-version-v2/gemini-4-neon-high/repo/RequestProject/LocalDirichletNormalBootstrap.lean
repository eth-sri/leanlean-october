module

public import RequestProject.LocalDirichletNormalRecovery
public import RequestProject.LocalDirichletHigherDifferences
public import RequestProject.LocalDirichletTangentialBootstrap

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolyaNeumann

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff

local notation "HB" => smoothDirichletHalfBox

def dirichletCoordinateDerivative (w : ℂ) : ℕ → (ℂ → ℂ) → (ℂ → ℂ)
  | 0, u => u
  | k + 1, u => dirD (dirichletCoordinateDerivative w k u) w

local notation "DC" => dirichletCoordinateDerivative

private theorem dc_one (k : ℕ) (u : ℂ → ℂ) : DC 1 k u = dirichletTangentialDerivative k u := by
  induction k with | zero => rfl | succ k ih => simp [dirichletCoordinateDerivative, ih]

private theorem dc_iter (w : ℂ) (k l : ℕ) (u : ℂ → ℂ) : DC w k (DC w l u) = DC w (k + l) u := by
  induction k with | zero => simp [dirichletCoordinateDerivative] | succ k ih => simp [dirichletCoordinateDerivative, ih, Nat.succ_add]

private theorem dc_contDiffOn {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (w : ℂ) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (DC w k u) U := by
  induction k with | zero => exact hu | succ k ih => exact dirichlet_contDiffOn_dirD hU ih w

private theorem dc_contDiff {u : ℂ → ℂ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (w : ℂ) (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (DC w k u) := by
  induction k with | zero => exact hu | succ k ih => exact dirichlet_dirD_contDiff ih w

private theorem dc_eqOn {U : Set ℂ} (hU : IsOpen U) {u v : ℂ → ℂ} (heq : EqOn u v U) (w : ℂ) (k : ℕ) :
    EqOn (DC w k u) (DC w k v) U := fun z hz => by
  have hev : ∀ m, DC w m u =ᶠ[𝓝 z] DC w m v := fun m => by
    induction m with
    | zero => exact Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hz, heq⟩
    | succ m ih => exact (ih.fderiv (𝕜 := ℝ)).fun_comp (fun A : ℂ →L[ℝ] ℂ => A w)
  exact (hev k).self_of_nhds

theorem dirichlet_bootstrap_dirD_eqOn {U : Set ℂ} (hU : IsOpen U) {u v : ℂ → ℂ} (heq : EqOn u v U) (w : ℂ) :
    EqOn (dirD u w) (dirD v w) U := dc_eqOn hU heq w 1

private theorem diffAt {U : Set ℂ} (hU : IsOpen U) {v : ℂ → ℂ} (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) {z : ℂ} (hz : z ∈ U) :
    DifferentiableAt ℝ v z := (hv.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)

private theorem dc_add {U : Set ℂ} (hU : IsOpen U) {u v : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) (w : ℂ) (k : ℕ) :
    EqOn (DC w k (fun z => u z + v z)) (fun z => DC w k u z + DC w k v z) U := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro z hz; rw [dirichletCoordinateDerivative, dirichlet_bootstrap_dirD_eqOn hU ih w hz]
    exact dirichlet_normal_dirD_add (diffAt hU (dc_contDiffOn hU hu w k) hz) (diffAt hU (dc_contDiffOn hU hv w k) hz) w

private theorem dc_sub {U : Set ℂ} (hU : IsOpen U) {u v : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) (w : ℂ) (k : ℕ) :
    EqOn (DC w k (fun z => u z - v z)) (fun z => DC w k u z - DC w k v z) U := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro z hz; rw [dirichletCoordinateDerivative, dirichlet_bootstrap_dirD_eqOn hU ih w hz]
    exact dirichlet_normal_dirD_sub (diffAt hU (dc_contDiffOn hU hu w k) hz) (diffAt hU (dc_contDiffOn hU hv w k) hz) w

private theorem dc_const_mul {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (c w : ℂ) (k : ℕ) :
    EqOn (DC w k (fun z => c * u z)) (fun z => c * DC w k u z) U := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro z hz; rw [dirichletCoordinateDerivative, dirichlet_bootstrap_dirD_eqOn hU ih w hz]
    change fderiv ℝ (fun x => c * DC w k u x) z w = _; rw [fderiv_const_mul (diffAt hU (dc_contDiffOn hU hu w k) hz) c]; rfl

private theorem dc_mul_zero {U : Set ℂ} (hU : IsOpen U) {a u : ℂ → ℂ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (w : ℂ) (hzero : ∀ z ∈ U, dirD a w z = 0) (k : ℕ) :
    EqOn (DC w k (fun z => a z * u z)) (fun z => a z * DC w k u z) U := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro z hz; rw [dirichletCoordinateDerivative, dirichlet_bootstrap_dirD_eqOn hU ih w hz,
      dirichlet_normal_dirD_mul (diffAt hU ha hz) (diffAt hU (dc_contDiffOn hU hu w k) hz) w, hzero z hz]
    simp [dirichletCoordinateDerivative]

private theorem dc_dirD_comm {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (v w : ℂ) (k : ℕ) :
    EqOn (DC v k (dirD u w)) (dirD (DC v k u) w) U := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro z hz; rw [dirichletCoordinateDerivative, dirichlet_bootstrap_dirD_eqOn hU ih v hz]
    exact dirichlet_normal_dirD_comm hU (dc_contDiffOn hU hu v k) hz w v

private theorem dc_comm {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (v w : ℂ) (p q : ℕ) :
    EqOn (DC v p (DC w q u)) (DC w q (DC v p u)) U := by
  induction q with
  | zero => exact fun _ _ => rfl
  | succ q ih =>
    intro z hz; rw [dirichletCoordinateDerivative, dc_dirD_comm hU (dc_contDiffOn hU hu w q) v w p hz,
      dirichlet_bootstrap_dirD_eqOn hU ih w hz]; rfl

def dirichletNormalDerivative (q : ℕ) (u : ℂ → ℂ) : ℂ → ℂ := DC Complex.I q u

def dirichletMixedDerivative (p q : ℕ) (u : ℂ → ℂ) : ℂ → ℂ :=
  dirichletTangentialDerivative p (dirichletNormalDerivative q u)

theorem dirichletMixedDerivative_contDiffOn {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (p q : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (dirichletMixedDerivative p q u) U := by
  rw [dirichletMixedDerivative, ← dc_one]; exact dc_contDiffOn hU (dc_contDiffOn hU hu Complex.I q) 1 p

theorem dirD_dirichletMixedDerivative_one (p q : ℕ) (u : ℂ → ℂ) :
    dirD (dirichletMixedDerivative p q u) 1 = dirichletMixedDerivative (p + 1) q u := rfl

theorem dirD_dirichletMixedDerivative_I_eqOn {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (p q : ℕ) :
    EqOn (dirD (dirichletMixedDerivative p q u) Complex.I) (dirichletMixedDerivative p (q + 1) u) U := fun _ hz => by
  simpa only [dirichletMixedDerivative, dirichletNormalDerivative, dirichletCoordinateDerivative, dc_one] using
    (dc_dirD_comm hU (dc_contDiffOn hU hu Complex.I q) 1 Complex.I p hz).symm

private theorem tang_mul_memLp {a b : ℝ} {c v : ℂ → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (HB a b)) (p : ℕ)
    (hLp : ∀ j ≤ p, MemLp (dirichletTangentialDerivative j v) 2 (volume.restrict (HB a b))) :
    MemLp (dirichletTangentialDerivative p (fun z => c z * v z)) 2 (volume.restrict (HB a b)) := by
  induction p generalizing c v with
  | zero =>
    obtain ⟨M, hM⟩ := (isCompact_smoothDirichletClosedHalfBox a b).exists_bound_of_continuousOn hc.continuous.continuousOn
    refine (hLp 0 le_rfl).of_le_mul (c := M) (hc.continuous.aestronglyMeasurable.mul (hLp 0 le_rfl).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (isOpen_smoothDirichletHalfBox a b).measurableSet] with z hz
    change ‖c z * v z‖ ≤ M * ‖v z‖; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM z ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) (norm_nonneg _)
  | succ p ih =>
    have hU := isOpen_smoothDirichletHalfBox a b
    have hdv := dirichlet_contDiffOn_dirD hU hv 1; have hdc := dirichlet_dirD_contDiff hc 1
    have h0 := ih hdc hv fun j hj => hLp j (by omega)
    have h1 := ih hc hdv fun j hj => by rw [dirichletTangentialDerivative_succ_right]; exact hLp (j + 1) (by omega)
    have hsplit : EqOn (dirD (fun z => c z * v z) 1) (fun z => dirD c 1 z * v z + c z * dirD v 1 z) (HB a b) :=
      fun z hz => dirichlet_normal_dirD_mul (hc.differentiable (by simp) z) (diffAt hU hv hz) 1
    refine (h0.add h1).ae_eq ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    rw [← dirichletTangentialDerivative_succ_right]
    simpa only [dc_one, Pi.add_apply] using ((dc_eqOn hU hsplit 1 p hz).trans (dc_add hU (hdc.contDiffOn.mul hv) (hc.contDiffOn.mul hdv) 1 p hz)).symm

private theorem realCoeff_dirD_I {r : ℝ → ℝ} (hr : ContDiff ℝ (⊤ : ℕ∞) r) (z : ℂ) :
    dirD (fun w : ℂ => (r w.re : ℂ)) Complex.I z = 0 := by
  have hs := Complex.ofRealCLM.hasFDerivAt.comp z (((hr.differentiable (by simp)) z.re).hasDerivAt.comp_hasFDerivAt z Complex.reCLM.hasFDerivAt)
  change fderiv ℝ (Complex.ofRealCLM ∘ r ∘ Complex.re) z Complex.I = 0; rw [hs.fderiv]; simp

theorem exists_dirichlet_halfBox_mixed_derivative_memLp
    {A b : ℝ} (hA : 0 < A) (hb : 0 < b) {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {K : NNReal} (hLip : LipschitzWith K f)
    {u G : ℂ → ℂ} (hc : ContinuousOn u (smoothDirichletClosedHalfBox A b)) (hs : ContDiffOn ℝ (⊤ : ℕ∞) u (HB A b))
    (hz : ∀ x : ℝ, |x| < A → u (x : ℂ) = 0)
    (hm : MemLp u 2 (volume.restrict (HB A b))) (hg : ∀ i : Fin 2, MemLp (dirD u (coordDir i)) 2 (volume.restrict (HB A b)))
    (hstrong : ∀ z ∈ HB A b, dirichletFlattenedDivergence f u z = -G z) (hGs : ContDiff ℝ (⊤ : ℕ∞) G) (N : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < A / 2 ∧ ρ < b ∧
      ∀ p q : ℕ, p + q ≤ N → MemLp (dirichletMixedDerivative p q u) 2 (volume.restrict (HB ρ ρ)) := by
  obtain ⟨ρ, hρ, hρA, hρb, htangent⟩ := exists_dirichlet_halfBox_higher_tangential_memLp hA hb hf hLip hc hs hz hm hg hstrong hGs N
  let U := HB ρ ρ; have hU := isOpen_smoothDirichletHalfBox ρ ρ
  have hWU : U ⊆ HB A b := fun _ hz' => ⟨hz'.1.trans (by linarith), hz'.2.1, hz'.2.2.trans hρb⟩
  have hu := hs.mono hWU
  have hcurv : ContDiff ℝ (⊤ : ℕ∞) (dirichletGraphCurvature f) :=
    Complex.ofRealCLM.contDiff.comp (((contDiff_infty_iff_deriv.mp ((contDiff_infty_iff_deriv.mp hf).2)).2).comp Complex.reCLM.contDiff)
  have hinv_r : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (1 + (deriv f x) ^ 2)⁻¹) :=
    (contDiff_const.add ((contDiff_infty_iff_deriv.mp hf).2.pow 2)).inv fun _ => by positivity
  have hinv : ContDiff ℝ (⊤ : ℕ∞) (dirichletNormalCoefficientInverse f) :=
    Complex.ofRealCLM.contDiff.comp (hinv_r.comp Complex.reCLM.contDiff)
  have h2s : ContDiff ℝ (⊤ : ℕ∞) (fun w => (2 : ℂ) * dirichletGraphSlope f w) := contDiff_const.mul (dirichletGraphSlope_contDiff hf)
  let expr (q : ℕ) (z : ℂ) : ℂ := ((-1 : ℂ) * dirichletNormalDerivative q G z +
    dirichletGraphCurvature f z * dirichletNormalDerivative (q + 1) u z) +
    ((2 : ℂ) * dirichletGraphSlope f z) * dirichletMixedDerivative 1 (q + 1) u z - dirichletMixedDerivative 2 q u z
  have hexpr_s (q : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (expr q) U :=
    (((contDiffOn_const.mul (dc_contDiffOn hU hGs.contDiffOn Complex.I q)).add
      (hcurv.contDiffOn.mul (dc_contDiffOn hU hu Complex.I (q + 1)))).add
      (h2s.contDiffOn.mul (dirichletMixedDerivative_contDiffOn hU hu 1 (q + 1)))).sub (dirichletMixedDerivative_contDiffOn hU hu 2 q)
  have hrec (q : ℕ) : EqOn (dirichletNormalDerivative (q + 2) u) (fun z => dirichletNormalCoefficientInverse f z * expr q z) U := by
    have hbase : EqOn (dirichletNormalDerivative 2 u) (fun z => dirichletNormalCoefficientInverse f z * expr 0 z) U := fun z hz' => by
      have hr := dirichlet_normal_derivative_recovery hU hf hu (fun w hw => hstrong w (hWU hw)) hz'
      rw [dirichlet_normal_dirD_comm hU hu hz' 1 Complex.I] at hr
      simpa only [expr, dirichletMixedDerivative, dirichletNormalDerivative, dirichletCoordinateDerivative, dirichletTangentialDerivative, neg_one_mul, mul_assoc] using hr
    intro z hz'
    unfold dirichletNormalDerivative; rw [← dc_iter Complex.I q 2 u]
    refine (dc_eqOn hU hbase Complex.I q hz').trans ((dc_mul_zero hU hinv.contDiffOn (hexpr_s 0) Complex.I (fun w _ => realCoeff_dirD_I hinv_r w) q hz').trans (congrArg _ ?_))
    let t₀ : ℂ → ℂ := fun z => (-1 : ℂ) * G z
    let t₁ : ℂ → ℂ := fun z => dirichletGraphCurvature f z * dirichletNormalDerivative 1 u z
    let t₂ : ℂ → ℂ := fun z => ((2 : ℂ) * dirichletGraphSlope f z) * dirichletMixedDerivative 1 1 u z
    let t₃ := dirichletMixedDerivative 2 0 u
    have h₀ : ContDiffOn ℝ (⊤ : ℕ∞) t₀ U := contDiffOn_const.mul hGs.contDiffOn
    have h₁ : ContDiffOn ℝ (⊤ : ℕ∞) t₁ U := hcurv.contDiffOn.mul (dc_contDiffOn hU hu Complex.I 1)
    have h₂ : ContDiffOn ℝ (⊤ : ℕ∞) t₂ U := h2s.contDiffOn.mul (dirichletMixedDerivative_contDiffOn hU hu 1 1)
    have h₃ : ContDiffOn ℝ (⊤ : ℕ∞) t₃ U := dirichletMixedDerivative_contDiffOn hU hu 2 0
    have hmix (p r : ℕ) : DC Complex.I q (dirichletMixedDerivative p r u) z = dirichletMixedDerivative p (q + r) u z := by
      simpa only [dirichletMixedDerivative, dirichletNormalDerivative, dc_one, dc_iter] using
        (dc_comm hU (dc_contDiffOn hU hu Complex.I r) 1 Complex.I p q hz').symm
    have h2sI (w : ℂ) : dirD (fun x => (2 : ℂ) * dirichletGraphSlope f x) Complex.I w = 0 := by
      change fderiv ℝ (fun x => (2 : ℂ) * dirichletGraphSlope f x) w Complex.I = 0
      rw [fderiv_const_mul ((dirichletGraphSlope_contDiff hf).differentiable (by simp) w)]; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      change (2 : ℂ) * dirD (dirichletGraphSlope f) Complex.I w = 0; rw [dirD_dirichletGraphSlope_I hf w, mul_zero]
    change DC Complex.I q (fun w => (t₀ w + t₁ w) + t₂ w - t₃ w) z = _
    rw [dc_sub hU ((h₀.add h₁).add h₂) h₃ Complex.I q hz']
    change DC Complex.I q (fun w => (t₀ w + t₁ w) + t₂ w) z - DC Complex.I q t₃ z = _
    rw [dc_add hU (h₀.add h₁) h₂ Complex.I q hz']
    change (DC Complex.I q (fun w => t₀ w + t₁ w) z + DC Complex.I q t₂ z) - DC Complex.I q t₃ z = _
    rw [dc_add hU h₀ h₁ Complex.I q hz']
    have ht₀ := dc_const_mul hU hGs.contDiffOn (-1) Complex.I q hz'
    have ht₁ := dc_mul_zero hU hcurv.contDiffOn (dc_contDiffOn hU hu Complex.I 1) Complex.I (fun w _ => realCoeff_dirD_I ((contDiff_infty_iff_deriv.mp ((contDiff_infty_iff_deriv.mp hf).2)).2) w) q hz'
    have ht₂ := dc_mul_zero hU h2s.contDiffOn (dirichletMixedDerivative_contDiffOn hU hu 1 1) Complex.I (fun w _ => h2sI w) q hz'
    change (DC Complex.I q t₀ z + DC Complex.I q t₁ z) + DC Complex.I q t₂ z - DC Complex.I q t₃ z = _
    rw [show DC Complex.I q t₀ z = _ from ht₀, show DC Complex.I q t₁ z = _ from ht₁, show DC Complex.I q t₂ z = _ from ht₂]
    dsimp only [t₃]; rw [dc_iter Complex.I q 1 u, hmix 1 1, hmix 2 0]
    simp [expr, dirichletNormalDerivative]
  have htang_mix (j p q : ℕ) : dirichletTangentialDerivative j (dirichletMixedDerivative p q u) = dirichletMixedDerivative (j + p) q u := by
    simpa only [dc_one, dirichletMixedDerivative] using dc_iter 1 j p (dirichletNormalDerivative q u)
  have hnormal : ∀ q p : ℕ, p + q ≤ N → MemLp (dirichletMixedDerivative p q u) 2 (volume.restrict U) := fun q => by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro p hp
      match q with
      | 0 => exact (htangent p (by omega)).1
      | 1 =>
        refine (htangent p (by omega)).2.ae_eq ?_
        filter_upwards [ae_restrict_mem hU.measurableSet] with z hz'
        simpa only [dirichletMixedDerivative, dirichletNormalDerivative, dirichletCoordinateDerivative, dc_one] using (dc_comm hU hu 1 Complex.I p 1 hz').symm
      | q + 2 =>
        have hGe (j : ℕ) : MemLp (dirichletMixedDerivative j q G) 2 (volume.restrict U) := by
          have hcG := (by rw [dirichletMixedDerivative, ← dc_one]; exact dc_contDiff (dc_contDiff hGs Complex.I q) 1 j : ContDiff ℝ (⊤ : ℕ∞) (dirichletMixedDerivative j q G)).continuous
          obtain ⟨M, hM⟩ := (isCompact_smoothDirichletClosedHalfBox ρ ρ).exists_bound_of_continuousOn hcG.continuousOn
          letI : IsFiniteMeasure (volume.restrict U) := ⟨by simpa [Measure.restrict_apply_univ] using (dirichlet_halfBox_isBounded (a := ρ) (b := ρ)).measure_lt_top⟩
          exact MemLp.of_bound hcG.aestronglyMeasurable M (by filter_upwards [ae_restrict_mem hU.measurableSet] with z hz'; exact hM z ⟨hz'.1.le, hz'.2.1.le, hz'.2.2.le⟩)
        have hexpr_m (j : ℕ) (hj : j + q + 2 ≤ N) : MemLp (dirichletTangentialDerivative j (expr q)) 2 (volume.restrict U) := by
          let t₀ : ℂ → ℂ := fun z => (-1 : ℂ) * dirichletNormalDerivative q G z
          let t₁ : ℂ → ℂ := fun z => dirichletGraphCurvature f z * dirichletNormalDerivative (q + 1) u z
          let t₂ : ℂ → ℂ := fun z => ((2 : ℂ) * dirichletGraphSlope f z) * dirichletMixedDerivative 1 (q + 1) u z
          let t₃ := dirichletMixedDerivative 2 q u
          have ht₀ : ContDiffOn ℝ (⊤ : ℕ∞) t₀ U := contDiffOn_const.mul (dc_contDiffOn hU hGs.contDiffOn Complex.I q)
          have ht₁ : ContDiffOn ℝ (⊤ : ℕ∞) t₁ U := hcurv.contDiffOn.mul (dc_contDiffOn hU hu Complex.I (q + 1))
          have ht₂ : ContDiffOn ℝ (⊤ : ℕ∞) t₂ U := h2s.contDiffOn.mul (dirichletMixedDerivative_contDiffOn hU hu 1 (q + 1))
          have ht₃ : ContDiffOn ℝ (⊤ : ℕ∞) t₃ U := dirichletMixedDerivative_contDiffOn hU hu 2 q
          have hm₀ : MemLp (dirichletTangentialDerivative j t₀) 2 (volume.restrict U) :=
            ((hGe j).const_mul (-1)).ae_eq (by filter_upwards [ae_restrict_mem hU.measurableSet] with z hz'; simpa only [t₀, dirichletMixedDerivative, dirichletNormalDerivative, dc_one] using (dc_const_mul hU (dc_contDiffOn hU hGs.contDiffOn Complex.I q) (-1) 1 j hz').symm)
          have hm₁ : MemLp (dirichletTangentialDerivative j t₁) 2 (volume.restrict U) :=
            tang_mul_memLp hcurv (dc_contDiffOn hU hu Complex.I (q + 1)) j fun l hl => ih (q + 1) (by omega) l (by omega)
          have hm₂ : MemLp (dirichletTangentialDerivative j t₂) 2 (volume.restrict U) :=
            tang_mul_memLp h2s (dirichletMixedDerivative_contDiffOn hU hu 1 (q + 1)) j fun l hl => by rw [htang_mix]; exact ih (q + 1) (by omega) (l + 1) (by omega)
          have hm₃ : MemLp (dirichletTangentialDerivative j t₃) 2 (volume.restrict U) := by rw [htang_mix]; exact ih q (by omega) (j + 2) (by omega)
          have haddm {v w : ℂ → ℂ} (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) (hw : ContDiffOn ℝ (⊤ : ℕ∞) w U)
              (hvL : MemLp (dirichletTangentialDerivative j v) 2 (volume.restrict U)) (hwL : MemLp (dirichletTangentialDerivative j w) 2 (volume.restrict U)) :
              MemLp (dirichletTangentialDerivative j (fun z => v z + w z)) 2 (volume.restrict U) :=
            (hvL.add hwL).ae_eq (by filter_upwards [ae_restrict_mem hU.measurableSet] with z hz'; simpa only [dc_one, Pi.add_apply] using (dc_add hU hv hw 1 j hz').symm)
          exact ((haddm (ht₀.add ht₁) ht₂ (haddm ht₀ ht₁ hm₀ hm₁) hm₂).sub hm₃).ae_eq (by
            filter_upwards [ae_restrict_mem hU.measurableSet] with z hz'; simpa only [dc_one, Pi.sub_apply] using (dc_sub hU ((ht₀.add ht₁).add ht₂) ht₃ 1 j hz').symm)
        refine (tang_mul_memLp hinv (hexpr_s q) p fun j hj => hexpr_m j (by omega)).ae_eq ?_
        filter_upwards [ae_restrict_mem hU.measurableSet] with z hz'
        simpa only [dc_one, dirichletMixedDerivative] using (dc_eqOn hU (hrec q) 1 p hz').symm
  exact ⟨ρ, hρ, hρA, hρb, fun p q hpq => hnormal q p hpq⟩

end PolyaNeumann
end
