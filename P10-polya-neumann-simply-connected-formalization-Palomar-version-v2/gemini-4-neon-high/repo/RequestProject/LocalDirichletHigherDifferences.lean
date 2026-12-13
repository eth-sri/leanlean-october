module

public import RequestProject.LocalDirichletFlattenedEquation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Nat.Choose.Sum
public import RequestProject.SmoothCompactExtension

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open Set Metric MeasureTheory Filter
open scoped Topology

local notation "HB" => smoothDirichletHalfBox
local notation "CHB" => smoothDirichletClosedHalfBox

def dirichletTangentialDifferenceIter (h : ℝ) : ℕ → (ℂ → ℂ) → (ℂ → ℂ)
  | 0, u => u
  | k + 1, u => dirichletTangentialDifference h (dirichletTangentialDifferenceIter h k u)

local notation "DΔ" => dirichletTangentialDifferenceIter

@[simp] theorem dirichletTangentialDifferenceIter_zero (h : ℝ) (u : ℂ → ℂ) : DΔ h 0 u = u := rfl
@[simp] theorem dirichletTangentialDifferenceIter_succ (h : ℝ) (k : ℕ) (u : ℂ → ℂ) :
    DΔ h (k + 1) u = dirichletTangentialDifference h (DΔ h k u) := rfl

private theorem margin_step {A a h : ℝ} {k : ℕ} (hm : a + ((k + 1 : ℕ) : ℝ) * |h| ≤ A) :
    (a + |h|) + (k : ℝ) * |h| ≤ A := by push_cast at hm; linarith

theorem dirichletTangentialDifferenceIter_add (h : ℝ) (k : ℕ) (u v : ℂ → ℂ) :
    DΔ h k (fun z => u z + v z) = fun z => DΔ h k u z + DΔ h k v z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext z; simp only [dirichletTangentialDifferenceIter_succ, ih, dirichletTangentialDifference, div_eq_mul_inv]; ring

theorem dirichletTangentialDifferenceIter_const_mul (h : ℝ) (k : ℕ) (a : ℂ) (u : ℂ → ℂ) :
    DΔ h k (fun z => a * u z) = fun z => a * DΔ h k u z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext z; simp only [dirichletTangentialDifferenceIter_succ, ih, dirichletTangentialDifference, div_eq_mul_inv]; ring

def dirichletHigherCoefficientCommutator (h : ℝ) (k : ℕ) (a v : ℂ → ℂ) (z : ℂ) : ℂ :=
  DΔ h k (fun w => a w * v w) z - a (z + (((k : ℝ) * h : ℝ) : ℂ)) * DΔ h k v z

theorem dirichletTangentialDifferenceIter_contDiff {u : ℂ → ℂ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (h : ℝ) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (DΔ h k u) := by
  induction k with
  | zero => exact hu
  | succ k ih => exact ((ih.comp (contDiff_id.add contDiff_const)).sub ih).div_const (h : ℂ)

theorem dirichletTangentialDifferenceIter_continuousOn {A a b h : ℝ} (k : ℕ) (hm : a + (k : ℝ) * |h| ≤ A)
    {u : ℂ → ℂ} (hu : ContinuousOn u (CHB A b)) : ContinuousOn (DΔ h k u) (CHB a b) := by
  induction k generalizing a with
  | zero => exact hu.mono fun z hz => ⟨hz.1.trans (by simpa using hm), hz.2⟩
  | succ k ih => exact dirichletTangentialDifference_continuousOn le_rfl (ih (margin_step hm))

theorem dirichletTangentialDifferenceIter_contDiffOn {A a b h : ℝ} (k : ℕ) (hm : a + (k : ℝ) * |h| ≤ A)
    {u : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (HB A b)) : ContDiffOn ℝ (⊤ : ℕ∞) (DΔ h k u) (HB a b) := by
  induction k generalizing a with
  | zero => exact hu.mono fun z hz => ⟨hz.1.trans_le (by simpa using hm), hz.2⟩
  | succ k ih => exact dirichletTangentialDifference_contDiffOn le_rfl (ih (margin_step hm))

theorem dirichletTangentialDifferenceIter_zero_bottom {A a h : ℝ} (k : ℕ) (hm : a + (k : ℝ) * |h| ≤ A)
    {u : ℂ → ℂ} (hu : ∀ x : ℝ, |x| < A → u (x : ℂ) = 0) {x : ℝ} (hx : |x| < a) : DΔ h k u (x : ℂ) = 0 := by
  induction k generalizing a x with
  | zero => exact hu x (hx.trans_le (by simpa using hm))
  | succ k ih => exact dirichletTangentialDifference_zero_bottom le_rfl (fun y hy => ih (margin_step hm) hy) hx

theorem dirichletTangentialDifferenceIter_dirD {A a b h : ℝ} (k : ℕ) (hm : a + (k : ℝ) * |h| ≤ A)
    {u : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (HB A b)) {z : ℂ} (hz : z ∈ HB a b) (w : ℂ) :
    dirD (DΔ h k u) w z = DΔ h k (dirD u w) z := by
  induction k generalizing a z with
  | zero => rfl
  | succ k ih =>
    have hs := dirichletTangentialDifferenceIter_contDiffOn k (margin_step hm) hu
    have hz' : z ∈ HB (a + |h|) b := ⟨hz.1.trans_le (le_add_of_nonneg_right (abs_nonneg h)), hz.2⟩
    have hzh : z + (h : ℂ) ∈ HB (a + |h|) b := by
      simpa [smoothDirichletHalfBox] using (⟨(abs_add_le z.re h).trans_lt (add_lt_add_of_lt_of_le hz.1 le_rfl), hz.2⟩ : |z.re + h| < a + |h| ∧ 0 < z.im ∧ z.im < b)
    rw [dirichletTangentialDifferenceIter_succ, dirichletTangentialDifference_dirD
      ((hs.contDiffAt ((isOpen_smoothDirichletHalfBox _ _).mem_nhds hz')).differentiableAt (by simp))
      ((hs.contDiffAt ((isOpen_smoothDirichletHalfBox _ _).mem_nhds hzh)).differentiableAt (by simp)) w]
    change (dirD (DΔ h k u) w (z + (h : ℂ)) - dirD (DΔ h k u) w z) / (h : ℂ) = _
    rw [ih (margin_step hm) hzh, ih (margin_step hm) hz']; rfl

theorem dirichletTangentialDifferenceIter_memLp {A a b h : ℝ} (k : ℕ) (hm : a + (k : ℝ) * |h| ≤ A)
    {u : ℂ → ℂ} (hu : MemLp u 2 (volume.restrict (HB A b))) : MemLp (DΔ h k u) 2 (volume.restrict (HB a b)) := by
  induction k generalizing a with
  | zero => exact hu.mono_measure (Measure.restrict_mono_set volume
      (show HB a b ⊆ HB A b from fun _ hz => ⟨hz.1.trans_le (by simpa using hm), hz.2⟩))
  | succ k ih => exact dirichletTangentialDifference_memLp le_rfl (ih (margin_step hm))

theorem dirichletTangentialDifferenceIter_gradient_memLp {A a b h : ℝ} (k : ℕ) (hm : a + (k : ℝ) * |h| ≤ A)
    {u : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (HB A b)) {w : ℂ} (hg : MemLp (dirD u w) 2 (volume.restrict (HB A b))) :
    MemLp (dirD (DΔ h k u) w) 2 (volume.restrict (HB a b)) :=
  (dirichletTangentialDifferenceIter_memLp k hm hg).ae_eq (by
    filter_upwards [ae_restrict_mem (isOpen_smoothDirichletHalfBox a b).measurableSet] with z hz
    exact (dirichletTangentialDifferenceIter_dirD k hm hu hz w).symm)

private theorem diffIter_mul (h : ℝ) (k : ℕ) (a v : ℂ → ℂ) (z : ℂ) :
    DΔ h k (fun w => a w * v w) z =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) *
        (DΔ h (k - j) a (z + (((j : ℝ) * h : ℝ) : ℂ)) * DΔ h j v z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    let K : ℕ → ℕ → ℂ → ℂ := fun j l w => DΔ h l a (w + (((j : ℝ) * h : ℝ) : ℂ)) * DΔ h j v w
    have hK (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
        dirichletTangentialDifference h (K j (k - j)) z = K j (k + 1 - j) z + K (j + 1) (k - j) z := by
      have hjk := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have ha1 : z + (h : ℂ) + (((j : ℝ) * h : ℝ) : ℂ) = z + ((((j + 1 : ℕ) : ℝ) * h : ℝ) : ℂ) := by push_cast; ring
      have ha2 : z + ((((j + 1 : ℕ) : ℝ) * h : ℝ) : ℂ) = z + (((j : ℝ) * h : ℝ) : ℂ) + (h : ℂ) := by push_cast; ring
      simp only [K, dirichletTangentialDifference, show k + 1 - j = k - j + 1 by omega, dirichletTangentialDifferenceIter_succ,
        ha1, ha2, div_eq_mul_inv]; ring
    rw [dirichletTangentialDifferenceIter_succ, funext ih]
    change (∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * K j (k - j) (z + (h : ℂ)) -
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * K j (k - j) z) / (h : ℂ) = _
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    calc _ = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * dirichletTangentialDifference h (K j (k - j)) z :=
          Finset.sum_congr rfl fun j _ => by simp only [dirichletTangentialDifference, div_eq_mul_inv]; ring
      _ = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (K j (k + 1 - j) z + K (j + 1) (k - j) z) :=
          Finset.sum_congr rfl fun j hj => congrArg _ (hK j hj)
      _ = _ := by rw [Finset.sum_choose_succ_mul (fun j l => K j l z) k]; simp [mul_add, Finset.sum_add_distrib]

def dirichletHigherCoefficientDifferenceFlux (f : ℝ → ℝ) (h : ℝ) (k : ℕ) (u : ℂ → ℂ) (i : Fin 2) (z : ℂ) : ℂ :=
  ![-dirichletHigherCoefficientCommutator h k (dirichletGraphSlope f) (dirD u Complex.I) z,
    -dirichletHigherCoefficientCommutator h k (dirichletGraphSlope f) (dirD u 1) z +
      dirichletHigherCoefficientCommutator h k (fun w => 1 + dirichletGraphSlope f w ^ 2) (dirD u Complex.I) z] i

theorem dirichletTangentialDifferenceIter_flux_split {A a b h : ℝ} (k : ℕ) (hm : a + (k : ℝ) * |h| ≤ A)
    (f : ℝ → ℝ) {u : ℂ → ℂ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (HB A b)) {z : ℂ} (hz : z ∈ HB a b) (i : Fin 2) :
    DΔ h k (dirichletFlattenedFlux f u i) z =
      dirichletShiftedFlux f ((k : ℝ) * h) (DΔ h k u) i z + dirichletHigherCoefficientDifferenceFlux f h k u i z := by
  have hx := dirichletTangentialDifferenceIter_dirD k hm hu hz 1
  have hy := dirichletTangentialDifferenceIter_dirD k hm hu hz Complex.I
  have hsplit (a v : ℂ → ℂ) : DΔ h k (fun w => a w * v w) z =
      a (z + (((k : ℝ) * h : ℝ) : ℂ)) * DΔ h k v z + dirichletHigherCoefficientCommutator h k a v z := by
    unfold dirichletHigherCoefficientCommutator; ring
  have hsub (p q : ℂ → ℂ) : DΔ h k (fun w => p w - q w) z = DΔ h k p z - DΔ h k q z := by
    rw [show (fun w => p w - q w) = fun w => p w + (-1 : ℂ) * q w from funext fun _ => by ring]
    rw [dirichletTangentialDifferenceIter_add, dirichletTangentialDifferenceIter_const_mul]; ring
  fin_cases i
  · change DΔ h k (fun w => dirD u 1 w - dirichletGraphSlope f w * dirD u Complex.I w) z = _
    rw [hsub, hsplit, ← hx, ← hy]
    change _ = (dirD (DΔ h k u) 1 z - dirichletGraphSlope f (z + (((k : ℝ) * h : ℝ) : ℂ)) * dirD (DΔ h k u) Complex.I z) +
      -dirichletHigherCoefficientCommutator h k (dirichletGraphSlope f) (dirD u Complex.I) z; ring
  · change DΔ h k (fun w => -dirichletGraphSlope f w * dirD u 1 w + (1 + dirichletGraphSlope f w ^ 2) * dirD u Complex.I w) z = _
    rw [dirichletTangentialDifferenceIter_add,
      show (fun w => -dirichletGraphSlope f w * dirD u 1 w) = fun w => (-1 : ℂ) * (dirichletGraphSlope f w * dirD u 1 w) from funext fun _ => by ring,
      dirichletTangentialDifferenceIter_const_mul]
    change (-1 : ℂ) * DΔ h k (fun w => dirichletGraphSlope f w * dirD u 1 w) z +
      DΔ h k (fun w => (1 + dirichletGraphSlope f w ^ 2) * dirD u Complex.I w) z = _
    rw [hsplit, hsplit, ← hx, ← hy]
    change _ = (-dirichletGraphSlope f (z + (((k : ℝ) * h : ℝ) : ℂ)) * dirD (DΔ h k u) 1 z +
      (1 + dirichletGraphSlope f (z + (((k : ℝ) * h : ℝ) : ℂ)) ^ 2) * dirD (DΔ h k u) Complex.I z) +
      (-dirichletHigherCoefficientCommutator h k (dirichletGraphSlope f) (dirD u 1) z +
        dirichletHigherCoefficientCommutator h k (fun w => 1 + dirichletGraphSlope f w ^ 2) (dirD u Complex.I) z); ring

def dirichletTangentialDerivative : ℕ → (ℂ → ℂ) → (ℂ → ℂ)
  | 0, c => c
  | k + 1, c => dirD (dirichletTangentialDerivative k c) 1

local notation "D∂" => dirichletTangentialDerivative

@[simp] theorem dirichletTangentialDerivative_zero (c : ℂ → ℂ) : D∂ 0 c = c := rfl
@[simp] theorem dirichletTangentialDerivative_succ (k : ℕ) (c : ℂ → ℂ) : D∂ (k + 1) c = dirD (D∂ k c) 1 := rfl

theorem dirichlet_dirD_contDiff {c : ℂ → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (w : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (dirD c w) :=
  (hc.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const

private theorem tangDeriv_contDiff {c : ℂ → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (D∂ k c) := by
  induction k with
  | zero => exact hc
  | succ k ih => exact dirichlet_dirD_contDiff ih 1

theorem dirichletTangentialDerivative_succ_right (k : ℕ) (c : ℂ → ℂ) : D∂ k (dirD c 1) = D∂ (k + 1) c := by
  induction k with | zero => rfl | succ k ih => rw [dirichletTangentialDerivative_succ, ih]; rfl

theorem isCompact_smoothDirichletClosedHalfBox (A b : ℝ) : IsCompact (CHB A b) :=
  Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le Complex.continuous_re.abs continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const)))
    ((isBounded_closedBall (x := (0 : ℂ)) (r := A + b)).subset fun z hz => by
      rw [mem_closedBall, dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hz.1 (by rw [abs_of_nonneg hz.2.1]; exact hz.2.2)))

private theorem diffIter_dirD_global {c : ℂ → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (h : ℝ) (k : ℕ) :
    dirD (DΔ h k c) 1 = DΔ h k (dirD c 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext z; have hs := dirichletTangentialDifferenceIter_contDiff hc h k
    rw [dirichletTangentialDifferenceIter_succ, dirichletTangentialDifference_dirD (hs.differentiable (by simp) z)
      (hs.differentiable (by simp) (z + (h : ℂ))) 1, ih]; rfl

private theorem diffIter_centered_norm_le {c : ℂ → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (k : ℕ) {h M : ℝ} (hh : 0 < h)
    (z C : ℂ) (hM : ∀ t ∈ Icc (0 : ℝ) ((k : ℝ) * h), ‖D∂ k c (z + (t : ℂ)) - C‖ ≤ M) :
    ‖DΔ h k c z - C‖ ≤ M := by
  induction k generalizing c z with
  | zero => simpa using hM 0 ⟨le_rfl, by simp⟩
  | succ k ih =>
    let v : ℝ → ℂ := fun t => DΔ h k c (z + (t : ℂ)) - (t : ℂ) * C
    have hd (t : ℝ) : HasDerivAt v (DΔ h k (dirD c 1) (z + (t : ℂ)) - C) t := by
      have hs := dirichletTangentialDifferenceIter_contDiff hc h k
      have hg := ((hs.differentiable (by simp) (z + (t : ℂ))).hasFDerivAt.comp_hasDerivAt t
        ((Complex.ofRealCLM.hasDerivAt).const_add z)).sub ((Complex.ofRealCLM.hasDerivAt).mul_const C)
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at hg
      have hgrad := congrFun (diffIter_dirD_global hc h k) (z + (t : ℂ))
      exact hg.congr_deriv (by change dirD (DΔ h k c) 1 (z + ↑t) - C = _; rw [hgrad])
    have hp := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => (hd t).hasDerivWithinAt)
      (fun t ht => ih (dirichlet_dirD_contDiff hc 1) (z + (t : ℂ)) fun s hs => by
        rw [dirichletTangentialDerivative_succ_right, show z + (t : ℂ) + (s : ℂ) = z + ((t + s : ℝ) : ℂ) by push_cast; ring]
        exact hM (t + s) ⟨add_nonneg ht.1 hs.1, by push_cast; nlinarith [ht.2, hs.2]⟩)
      ⟨le_rfl, hh.le⟩ ⟨hh.le, le_rfl⟩
    have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    rw [show DΔ h (k + 1) c z - C = (v h - v 0) / (h : ℂ) by
      simp only [v, Complex.ofReal_zero, zero_mul, sub_zero, add_zero, dirichletTangentialDifferenceIter_succ, dirichletTangentialDifference]
      field_simp [hhC]; ring, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    exact (div_le_iff₀ hh).mpr (by simpa only [sub_zero, Real.norm_eq_abs, abs_of_pos hh] using hp)

private theorem diffIter_norm_le {A a b h M : ℝ} (k : ℕ) (hh : 0 < h) (hm : a + (k : ℝ) * h ≤ A) {c : ℂ → ℂ}
    (hc : ContDiff ℝ (⊤ : ℕ∞) c) (hM : ∀ w ∈ CHB A b, ‖D∂ k c w‖ ≤ M) {z : ℂ} (hz : z ∈ CHB a b) :
    ‖DΔ h k c z‖ ≤ M := by
  simpa only [sub_zero] using diffIter_centered_norm_le hc k hh z 0 fun t ht => by
    rw [sub_zero]
    refine hM _ (by simpa [smoothDirichletClosedHalfBox] using (⟨(abs_add_le z.re t).trans
      ((add_le_add hz.1 (by rw [abs_of_nonneg ht.1]; exact ht.2)).trans hm), hz.2⟩ : |z.re + t| ≤ A ∧ 0 ≤ z.im ∧ z.im ≤ b))

theorem exists_dirichletTangentialDifferenceIter_bound {c : ℂ → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) c) (A b : ℝ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a h : ℝ), 0 < h → a + (k : ℝ) * h ≤ A → ∀ z ∈ CHB a b, ‖DΔ h k c z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_smoothDirichletClosedHalfBox A b).exists_bound_of_continuousOn (tangDeriv_contDiff hc k).continuous.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun _ _ hh hm _ hz => diffIter_norm_le k hh hm hc (fun w hw => (hM w hw).trans (le_max_left _ _)) hz⟩

theorem exists_dirichletGraphHigherCommutator_bound {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (A b : ℝ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a h : ℝ), 0 < h → a + (k : ℝ) * h ≤ A → ∀ (v : ℂ → ℂ) (z : ℂ), z ∈ CHB a b →
      (‖dirichletHigherCoefficientCommutator h k (dirichletGraphSlope f) v z‖ ≤
        M * ∑ j ∈ Finset.range k, (k.choose j : ℝ) * ‖DΔ h j v z‖) ∧
      (‖dirichletHigherCoefficientCommutator h k (fun w => 1 + dirichletGraphSlope f w ^ 2) v z‖ ≤
        M * ∑ j ∈ Finset.range k, (k.choose j : ℝ) * ‖DΔ h j v z‖) := by
  have huB {c : ℂ → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) c) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ l ≤ k, ∀ w ∈ CHB A b, ‖D∂ l c w‖ ≤ M := by
    induction k with
    | zero =>
      obtain ⟨M, hM⟩ := (isCompact_smoothDirichletClosedHalfBox A b).exists_bound_of_continuousOn hc.continuous.continuousOn
      exact ⟨max M 0, le_max_right _ _, fun l hl w hw => by rw [Nat.eq_zero_of_le_zero hl]; exact (hM w hw).trans (le_max_left _ _)⟩
    | succ k ih =>
      obtain ⟨M₀, hM₀, h₀⟩ := ih
      obtain ⟨M₁, h₁⟩ := (isCompact_smoothDirichletClosedHalfBox A b).exists_bound_of_continuousOn (tangDeriv_contDiff hc (k + 1)).continuous.continuousOn
      exact ⟨max M₀ M₁, hM₀.trans (le_max_left _ _), fun l hl w hw => (Nat.eq_or_lt_of_le hl).elim
        (fun h => h ▸ (h₁ w hw).trans (le_max_right _ _)) (fun h => (h₀ l (Nat.le_of_lt_succ h) w hw).trans (le_max_left _ _))⟩
  have hcomm {c : ℂ → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) c) {a h M : ℝ} (hh : 0 < h) (hm : a + (k : ℝ) * h ≤ A)
      (hM : ∀ l ≤ k, ∀ w ∈ CHB A b, ‖D∂ l c w‖ ≤ M) (v : ℂ → ℂ) {z : ℂ} (hz : z ∈ CHB a b) :
      ‖dirichletHigherCoefficientCommutator h k c v z‖ ≤ M * ∑ j ∈ Finset.range k, (k.choose j : ℝ) * ‖DΔ h j v z‖ := by
    have hsum : dirichletHigherCoefficientCommutator h k c v z =
        ∑ j ∈ Finset.range k, (k.choose j : ℂ) * (DΔ h (k - j) c (z + (((j : ℝ) * h : ℝ) : ℂ)) * DΔ h j v z) := by
      unfold dirichletHigherCoefficientCommutator; rw [diffIter_mul, Finset.sum_range_succ]; simp
    rw [hsum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjk := (Finset.mem_range.mp hj).le
    have hshift : z + (((j : ℝ) * h : ℝ) : ℂ) ∈ CHB (a + (j : ℝ) * h) b := by
      simpa [smoothDirichletClosedHalfBox] using (⟨(abs_add_le z.re ((j : ℝ) * h)).trans
        (add_le_add hz.1 (le_of_eq (abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hh.le)))), hz.2⟩ :
        |z.re + (j : ℝ) * h| ≤ a + (j : ℝ) * h ∧ 0 ≤ z.im ∧ z.im ≤ b)
    have hcoef := diffIter_norm_le (k - j) hh (by rw [Nat.cast_sub hjk]; linarith) hc (hM (k - j) (Nat.sub_le _ _)) hshift
    simp only [norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)) (Nat.cast_nonneg _)).trans_eq (by ring)
  have hd := dirichletGraphSlope_contDiff hf
  obtain ⟨M₀, hM₀, h₀⟩ := huB hd; obtain ⟨M₁, _, h₁⟩ := huB (contDiff_const.add (hd.pow 2))
  exact ⟨max M₀ M₁, hM₀.trans (le_max_left _ _), fun _ _ hh hm v _ hz =>
    ⟨hcomm hd hh hm (fun l hl w hw => (h₀ l hl w hw).trans (le_max_left _ _)) v hz,
     hcomm (contDiff_const.add (hd.pow 2)) hh hm (fun l hl w hw => (h₁ l hl w hw).trans (le_max_right _ _)) v hz⟩⟩

theorem dirichletTangentialDifferenceIter_tendsto_of_contDiffOn {U : Set ℂ} (hU : IsOpen U) {c : ℂ → ℂ}
    (hc : ContDiffOn ℝ (⊤ : ℕ∞) c U) (k : ℕ) {z : ℂ} (hz : z ∈ U) :
    Tendsto (fun h : ℝ => DΔ h k c z) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (D∂ k c z)) := by
  obtain ⟨d, hd, hdc⟩ := exists_smooth_compact_extension (isCompact_singleton (x := z)) hU (singleton_subset_iff.mpr hz) hc
  have heq : d =ᶠ[𝓝 z] c := hdc z (mem_singleton z)
  have hst (h : ℝ) (k : ℕ) (a b : ℂ → ℂ) (w : ℂ) (he : ∀ j ≤ k, a (w + (((j : ℝ) * h : ℝ) : ℂ)) = b (w + (((j : ℝ) * h : ℝ) : ℂ))) :
      DΔ h k a w = DΔ h k b w := by
    induction k generalizing w with
    | zero => simpa using he 0 le_rfl
    | succ k ih =>
      change (DΔ h k a (w + (h : ℂ)) - DΔ h k a w) / (h : ℂ) = (DΔ h k b (w + (h : ℂ)) - DΔ h k b w) / (h : ℂ)
      rw [ih (w + (h : ℂ)) fun j hj => by rw [show w + (h : ℂ) + (((j : ℝ) * h : ℝ) : ℂ) = w + ((((j + 1 : ℕ) : ℝ) * h : ℝ) : ℂ) by push_cast; ring]; exact he (j + 1) (Nat.succ_le_succ hj),
        ih w fun j hj => he j (hj.trans (Nat.le_succ _))]
  have hlim_d : Tendsto (fun h : ℝ => DΔ h k d z) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (D∂ k d z)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (tangDeriv_contDiff hd.1 k).continuous.continuousAt (ε / 2) (by positivity)
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (div_pos hδ (by positivity : (0 : ℝ) < (k : ℝ) + 1))).filter_mono nhdsWithin_le_nhds] with h hh hs
    rw [dist_eq_norm]
    exact (diffIter_centered_norm_le hd.1 k hh z (D∂ k d z) fun t ht => by
      have hkh : ((k : ℝ) + 1) * h < δ := by simpa only [mul_comm] using (lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp hs
      have htd : dist (z + (t : ℂ)) z < δ := by
        simpa only [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] using (show t < δ by nlinarith [ht.2])
      exact (show ‖D∂ k d (z + (t : ℂ)) - D∂ k d z‖ < ε / 2 by simpa only [dist_eq_norm] using hclose htd).le).trans_lt (by linarith)
  have hall : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), ∀ j ∈ Finset.range (k + 1), d (z + (((j : ℝ) * h : ℝ) : ℂ)) = c (z + (((j : ℝ) * h : ℝ) : ℂ)) :=
    (Filter.eventually_all_finset _).mpr fun j _ =>
      (show Tendsto (fun h : ℝ => z + (((j : ℝ) * h : ℝ) : ℂ)) (𝓝 (0 : ℝ)) (𝓝 z) by
        simpa only [mul_zero, Complex.ofReal_zero, add_zero] using
          (show Continuous (fun h : ℝ => z + (((j : ℝ) * h : ℝ) : ℂ)) by fun_prop).tendsto (0 : ℝ)).eventually heq
  have hdeq : ∀ m, D∂ m d =ᶠ[𝓝 z] D∂ m c := fun m => by
    induction m with
    | zero => exact heq
    | succ m ih => exact (ih.fderiv (𝕜 := ℝ)).fun_comp (fun A : ℂ →L[ℝ] ℂ => A 1)
  rw [← (hdeq k).self_of_nhds]
  exact hlim_d.congr' ((hall.mono fun h hh => hst h k d c z fun j hj => hh j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).filter_mono nhdsWithin_le_nhds)

end PolyaNeumann

end
