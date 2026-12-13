module

public import HypoellipticAleksandrov.KineticAleksandrov.Counterexample.Setting
public import HypoellipticAleksandrov.KineticAleksandrov.Operator
public import HypoellipticAleksandrov.Geometry.KineticPointMeasure
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unified elementary counterexample below `4d`

Proves `kinetic_aleksandrov_autonomous_counterexample_aux` uniformly for all `d ≥ 1` and
`1 ≤ p < 4d`, without splitting `d = 1` vs `d ≥ 2`, without Kummer functions, without spectral
decompositions, and without weak derivatives or mollifiers.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.Elementwise

namespace HypoellipticAleksandrov.KineticAleksandrov.Counterexample
open PDE

open HypoellipticAleksandrov.Parabolic

variable (d : ℕ)

/-! ## Part 1: Smooth step function, rank-one matrices, and directional second derivatives -/

private def step01 (s : ℝ) : ℝ :=
  expNegInvGlue s / (expNegInvGlue s + expNegInvGlue (1 - s))

private theorem step01_denom_pos (s : ℝ) :
    0 < expNegInvGlue s + expNegInvGlue (1 - s) := by
  by_cases hs : 0 < s
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos hs) (expNegInvGlue.nonneg _)
  · exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
      (expNegInvGlue.pos_of_pos (by linarith))

private theorem contDiff_step01 : ContDiff ℝ (⊤ : ℕ∞) step01 :=
  expNegInvGlue.contDiff.div
    (expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)))
    fun s => (step01_denom_pos s).ne'

private theorem step01_eq_zero {s : ℝ} (hs : s ≤ 0) : step01 s = 0 := by
  simp [step01, expNegInvGlue.zero_of_nonpos hs]

private theorem step01_eq_one {s : ℝ} (hs : 1 ≤ s) : step01 s = 1 := by
  have h1 : expNegInvGlue (1 - s) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
  have h2 : expNegInvGlue s ≠ 0 := (expNegInvGlue.pos_of_pos (by linarith)).ne'
  simp [step01, h1, h2]

private theorem step01_nonneg (s : ℝ) : 0 ≤ step01 s :=
  div_nonneg (expNegInvGlue.nonneg s) (step01_denom_pos s).le

private theorem step01_le_one (s : ℝ) : step01 s ≤ 1 := by
  rw [step01, div_le_one (step01_denom_pos s)]
  linarith [expNegInvGlue.nonneg (1 - s)]

private def ramp (a b s : ℝ) : ℝ := step01 ((s - a) / (b - a))

private theorem contDiff_ramp (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ramp a b) :=
  contDiff_step01.comp ((contDiff_id.sub contDiff_const).div_const (b - a))

section
variable {a b s : ℝ} (hab : a < b)
include hab

private theorem ramp_eq_zero (hs : s ≤ a) : ramp a b s = 0 :=
  step01_eq_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem ramp_eq_one (hs : b ≤ s) : ramp a b s = 1 :=
  step01_eq_one (by rw [le_div_iff₀ (sub_pos.mpr hab)]; linarith)

end

private theorem ramp_nonneg (a b s : ℝ) : 0 ≤ ramp a b s := step01_nonneg _
private theorem ramp_le_one (a b s : ℝ) : ramp a b s ≤ 1 := step01_le_one _

section
variable {d : ℕ}

/-- Rank-one symmetric matrix `u ⊗ u`. -/
private def rankOneMat (u : Vec d) : Mat d := fun i j => u i * u j

private theorem rankOneMat_nonneg (u : Vec d) : (0 : Mat d) ≤ rankOneMat u := by
  rw [Matrix.le_iff, sub_zero, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [rankOneMat, mul_comm], fun ξ => ?_⟩
  have h : star ξ ⬝ᵥ (rankOneMat u).mulVec ξ = (∑ i : Fin d, u i * ξ i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, rankOneMat, Finset.mul_sum, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]; exact sq_nonneg _

private theorem rankOneMat_le_one {u : Vec d} (hu : vecNormSq u ≤ 1) :
    rankOneMat u ≤ (1 : Mat d) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [rankOneMat, Matrix.one_apply, eq_comm, mul_comm], fun ξ => ?_⟩
  have h1 : star ξ ⬝ᵥ ((1 : Mat d) - rankOneMat u).mulVec ξ =
      (∑ i : Fin d, ξ i ^ 2) - (∑ i : Fin d, u i * ξ i) ^ 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec]
    congr 1
    · simp only [dotProduct, star_trivial, sq]
    · simp only [dotProduct, Matrix.mulVec, star_trivial, rankOneMat, Finset.mul_sum, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) u ξ
  have hu' : ∑ i : Fin d, u i ^ 2 ≤ 1 := by simpa [vecNormSq, vecDot, sq] using hu
  have hξ : 0 ≤ ∑ i : Fin d, ξ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (ξ i)
  nlinarith

private theorem matrixContraction_one (M : Mat d) :
    matrixContraction (1 : Mat d) M = ∑ i : Fin d, M i i := by
  unfold matrixContraction
  refine Finset.sum_congr rfl fun i _ => by simp [Matrix.one_apply]

/-- For a `C²` function `f` on `ℝ^d`, contracting `u ⊗ u` with the classical Hessian equals the
second derivative of the 1D slice `t ↦ f (v + t • u)` at `t = 0`. -/
private theorem matrixContraction_rankOneMat_hessian {f : Vec d → ℝ} {v u : Vec d}
    (hf : ContDiffAt ℝ 2 f v) :
    matrixContraction (rankOneMat u)
        (fun i j => (fderiv ℝ (fun w => classicalGradient f w) v (basisVec i)) j) =
      deriv (fun t : ℝ => deriv (fun s : ℝ => f (v + s • u)) t) 0 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => v + s • u) u t := fun t => by
    have h1 := (hasDerivAt_const t v).fun_add ((hasDerivAt_id' t).smul_const u)
    simpa using h1
  have hgrad_at : ∀ w : Vec d, DifferentiableAt ℝ f w →
      fderiv ℝ f w u = ∑ j : Fin d, u j * classicalGradient f w j := fun w _ => by
    have hu_eq : u = ∑ j : Fin d, u j • basisVec j := by
      ext k; simp [basisVec, Pi.single_apply]
    conv_lhs => rw [hu_eq]
    simp
  have hderiv1 : (fun t : ℝ => deriv (fun s : ℝ => f (v + s • u)) t) =ᶠ[nhds (0 : ℝ)]
      fun t : ℝ => ∑ j : Fin d, u j * classicalGradient f (v + t • u) j := by
    have hcont_line : ContinuousAt (fun t : ℝ => v + t • u) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have h0 : v + (0 : ℝ) • u = v := by simp
    have hev_cd : ∀ᶠ w in nhds (v + (0 : ℝ) • u), ContDiffAt ℝ 2 f w := by
      rw [h0]; exact hf.eventually (by simp)
    filter_upwards [hcont_line.tendsto.eventually hev_cd] with t ht
    have hd := (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hline t)
    change deriv (f ∘ fun s => v + s • u) t = _
    rw [hd.deriv, hgrad_at _ (ht.differentiableAt (by simp))]
  rw [hderiv1.deriv_eq]
  have hcd1 : ∀ j : Fin d, DifferentiableAt ℝ (fun w => classicalGradient f w j) v := fun j =>
    ((hf.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hcd_all :=
    differentiableAt_pi.2 hcd1
  have hsum_d : HasDerivAt (fun t : ℝ => ∑ j : Fin d, u j * classicalGradient f (v + t • u) j)
      (∑ j : Fin d, u j * fderiv ℝ (fun w => classicalGradient f w j) v u) 0 := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hj0 : DifferentiableAt ℝ (fun w => classicalGradient f w j) (v + (0 : ℝ) • u) := by
      simpa using hcd1 j
    have hj := hj0.hasFDerivAt.comp_hasDerivAt 0 (hline 0)
    simp at hj
    simpa using (hasDerivAt_const (0 : ℝ) (u j)).fun_mul hj
  rw [hsum_d.deriv]
  unfold matrixContraction rankOneMat
  have hlin : ∀ j : Fin d, fderiv ℝ (fun w => classicalGradient f w j) v u =
      ∑ i : Fin d, u i * (fderiv ℝ (fun w => classicalGradient f w) v (basisVec i)) j := fun j => by
    have hproj : fderiv ℝ (fun w => classicalGradient f w j) v u =
        (fderiv ℝ (fun w => classicalGradient f w) v u) j := by
      have hp := (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp v hcd_all.hasFDerivAt
      exact congrArg (fun L => L u) hp.fderiv
    rw [hproj]
    have hu_eq : u = ∑ i : Fin d, u i • basisVec i := by
      ext k; simp [basisVec, Pi.single_apply]
    conv_lhs => rw [hu_eq]
    simp
  simp_rw [hlin, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `vecNormSq` is smooth and positive off `0`. -/
private theorem contDiff_vecNormSq : ContDiff ℝ (⊤ : ℕ∞) (vecNormSq (d := d)) := by
  unfold vecNormSq vecDot; fun_prop

private theorem vecNormSq_pos_iff {x : Vec d} : 0 < vecNormSq x ↔ x ≠ 0 := by
  constructor
  · intro h hx; subst hx; simp [vecNormSq, vecDot] at h
  · intro hx
    have hnn := vecNormSq_nonneg x
    refine lt_of_le_of_ne hnn fun h0 => hx ?_
    ext i
    have hsum : ∑ j : Fin d, x j * x j = 0 := h0.symm
    have hi :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (x j)).1 hsum i (Finset.mem_univ i)
    exact mul_self_eq_zero.1 hi

private theorem vecNormSq_smul (c : ℝ) (x : Vec d) :
    vecNormSq (c • x) = c ^ 2 * vecNormSq x := by
  simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

end

/-! ## Part 2: Homogeneous profile `H` and smooth-off-origin rank-one matrix field `B` -/

section
variable {d : ℕ}

private def rho6 (z : Vec d × Vec d) : ℝ :=
  vecNormSq z.1 + (vecNormSq z.2) ^ 3

private def rho (z : Vec d × Vec d) : ℝ :=
  (rho6 z) ^ (1 / 6 : ℝ)

private theorem rho6_nonneg (z : Vec d × Vec d) : 0 ≤ rho6 z :=
  add_nonneg (vecNormSq_nonneg _) (pow_nonneg (vecNormSq_nonneg _) 3)

private theorem rho6_pos_iff {z : Vec d × Vec d} : 0 < rho6 z ↔ z ≠ 0 := by
  constructor
  · intro h hz; subst hz; simp [rho6, vecNormSq, vecDot] at h
  · intro hz
    by_cases h1 : z.1 ≠ 0
    · exact add_pos_of_pos_of_nonneg (vecNormSq_pos_iff.2 h1) (pow_nonneg (vecNormSq_nonneg _) 3)
    · push Not at h1
      have h2 : z.2 ≠ 0 := fun h2 => hz (Prod.ext h1 h2)
      exact add_pos_of_nonneg_of_pos (vecNormSq_nonneg _) (pow_pos (vecNormSq_pos_iff.2 h2) 3)

private theorem rho6_scale {r : ℝ} (z : Vec d × Vec d) :
    rho6 (r ^ 3 • z.1, r • z.2) = r ^ 6 * rho6 z := by
  simp only [rho6, vecNormSq_smul]; ring

private theorem contDiff_rho6 : ContDiff ℝ (⊤ : ℕ∞) (rho6 (d := d)) :=
  (contDiff_vecNormSq.comp contDiff_fst).add ((contDiff_vecNormSq.comp contDiff_snd).pow 3)

private def yCoord (x v : Vec d) : Vec d :=
  (vecNormSq x) ^ (-(1 / 6 : ℝ)) • v

private def eCoord (x : Vec d) : Vec d :=
  (vecNormSq x) ^ (-(1 / 2 : ℝ)) • x

private theorem yCoord_scale {r : ℝ} (hr : 0 < r) (x v : Vec d) :
    yCoord (r ^ 3 • x) (r • v) = yCoord x v := by
  simp only [yCoord, vecNormSq_smul, Real.mul_rpow (pow_nonneg (pow_nonneg hr.le 3) 2) (vecNormSq_nonneg x),
    smul_smul]
  have h1 : ((r ^ 3) ^ 2) ^ (-(1 / 6 : ℝ)) * r = 1 := by
    rw [show (r ^ 3) ^ 2 = r ^ 6 by ring, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num; rw [Real.rpow_neg_one, inv_mul_cancel₀ hr.ne']
  rw [mul_assoc, mul_comm ((vecNormSq x) ^ (-(1 / 6 : ℝ))) r, ← mul_assoc, h1, one_mul]

private theorem eCoord_scale {r : ℝ} (hr : 0 < r) (x : Vec d) :
    eCoord (r ^ 3 • x) = eCoord x := by
  simp only [eCoord, vecNormSq_smul, Real.mul_rpow (pow_nonneg (pow_nonneg hr.le 3) 2) (vecNormSq_nonneg x),
    smul_smul]
  have h1 : ((r ^ 3) ^ 2) ^ (-(1 / 2 : ℝ)) * r ^ 3 = 1 := by
    rw [show (r ^ 3) ^ 2 = r ^ 6 by ring, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    have h6 : ((6 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -(3 : ℝ) := by norm_num
    rw [h6, Real.rpow_neg hr.le, Real.rpow_ofNat]
    exact inv_mul_cancel₀ (pow_pos hr 3).ne'
  rw [mul_assoc, mul_comm ((vecNormSq x) ^ (-(1 / 2 : ℝ))) (r ^ 3), ← mul_assoc, h1, one_mul]

private theorem vecNormSq_eCoord {x : Vec d} (hx : x ≠ 0) :
    vecNormSq (eCoord x) = 1 := by
  have hpos := vecNormSq_pos_iff.2 hx
  rw [eCoord, vecNormSq_smul, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  norm_num; rw [Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne']

private theorem vecNormSq_yCoord (x v : Vec d) :
    vecNormSq (yCoord x v) = vecNormSq v * (vecNormSq x) ^ (-(1 / 3 : ℝ)) := by
  rw [yCoord, vecNormSq_smul, ← Real.rpow_natCast, ← Real.rpow_mul (vecNormSq_nonneg x)]
  norm_num; ring

private def Hseed (α C₀ σ : ℝ) (x v : Vec d) : ℝ :=
  (vecNormSq x) ^ (α / 6) *
    (C₀ + (σ ^ 2 + vecNormSq (yCoord x v - eCoord x)) ^ (α / 2))

private def Hprof (α C₀ σ R₀ : ℝ) (z : Vec d × Vec d) : ℝ :=
  if z.1 = 0 then (vecNormSq z.2) ^ (α / 2)
  else
    let η := ramp (R₀ ^ 2) ((2 * R₀) ^ 2) (vecNormSq (yCoord z.1 z.2))
    (1 - η) * Hseed α C₀ σ z.1 z.2 + η * (vecNormSq z.2) ^ (α / 2)

private theorem Hseed_pos {α C₀ σ : ℝ} (hC₀ : 0 ≤ C₀) (hσ : 0 < σ)
    {x : Vec d} (hx : x ≠ 0) (v : Vec d) : 0 < Hseed α C₀ σ x v := by
  refine mul_pos (Real.rpow_pos_of_pos (vecNormSq_pos_iff.2 hx) _) ?_
  exact add_pos_of_nonneg_of_pos hC₀
    (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (vecNormSq_nonneg _)) _)

private theorem Hprof_pos {α C₀ σ R₀ : ℝ} (hC₀ : 0 ≤ C₀) (hσ : 0 < σ) (hR₀ : 0 < R₀)
    {z : Vec d × Vec d} (hz : z ≠ 0) : 0 < Hprof α C₀ σ R₀ z := by
  unfold Hprof
  split_ifs with hx
  · have hv : z.2 ≠ 0 := fun hv => hz (Prod.ext hx hv)
    exact Real.rpow_pos_of_pos (vecNormSq_pos_iff.2 hv) _
  · set η := ramp (R₀ ^ 2) ((2 * R₀) ^ 2) (vecNormSq (yCoord z.1 z.2))
    have hη0 : 0 ≤ η := ramp_nonneg _ _ _
    have hη1 : η ≤ 1 := ramp_le_one _ _ _
    by_cases h1 : η = 1
    · have hge : R₀ ^ 2 < vecNormSq (yCoord z.1 z.2) := by
        by_contra hle; push Not at hle
        have h0 := ramp_eq_zero (show R₀ ^ 2 < (2 * R₀) ^ 2 by nlinarith) hle
        linarith
      have hv : z.2 ≠ 0 := fun hv => by
        rw [hv, vecNormSq_yCoord] at hge
        simp [vecNormSq, vecDot] at hge; linarith [sq_pos_of_pos hR₀]
      rw [h1]; simp [Real.rpow_pos_of_pos (vecNormSq_pos_iff.2 hv) _]
    · have hlt : η < 1 := lt_of_le_of_ne hη1 h1
      exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr hlt) (Hseed_pos hC₀ hσ hx z.2))
        (mul_nonneg hη0 (Real.rpow_nonneg (vecNormSq_nonneg _) _))

private theorem Hprof_scale {α C₀ σ R₀ r : ℝ} (hr : 0 < r) (z : Vec d × Vec d) :
    Hprof α C₀ σ R₀ (r ^ 3 • z.1, r • z.2) = r ^ α * Hprof α C₀ σ R₀ z := by
  have hrpow_x : (vecNormSq (r ^ 3 • z.1)) ^ (α / 6) =
      r ^ α * (vecNormSq z.1) ^ (α / 6) := by
    rw [vecNormSq_smul, Real.mul_rpow (pow_nonneg (pow_nonneg hr.le 3) 2) (vecNormSq_nonneg _),
      show (r ^ 3) ^ 2 = r ^ 6 by ring, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    ring_nf
  have hrpow_v : (vecNormSq (r • z.2)) ^ (α / 2) =
      r ^ α * (vecNormSq z.2) ^ (α / 2) := by
    rw [vecNormSq_smul, Real.mul_rpow (sq_nonneg r) (vecNormSq_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    ring_nf
  unfold Hprof
  have hiff : r ^ 3 • z.1 = 0 ↔ z.1 = 0 := smul_eq_zero.trans (or_iff_right (pow_pos hr 3).ne')
  by_cases hx : z.1 = 0
  · simp [hx, hrpow_v]
  · have hx' : r ^ 3 • z.1 ≠ 0 := mt hiff.1 hx
    simp only [hx, hx', ↓reduceIte, yCoord_scale hr, eCoord_scale hr, Hseed, hrpow_x, hrpow_v]
    ring

private theorem contDiffOn_Hprof {α C₀ σ R₀ : ℝ} (hσ : 0 < σ) (hR₀ : 0 < R₀) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Hprof (d := d) α C₀ σ R₀) ({0}ᶜ) := by
  intro z hz
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
  have hRlt : R₀ ^ 2 < (2 * R₀) ^ 2 := by nlinarith
  have hcd_y : ∀ w : Vec d × Vec d, w.1 ≠ 0 →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Vec d × Vec d => yCoord q.1 q.2) w := fun w hw =>
    ((contDiff_vecNormSq.comp contDiff_fst).contDiffAt.rpow_const_of_ne
      (vecNormSq_pos_iff.2 hw).ne').smul contDiff_snd.contDiffAt
  have hcd_e : ∀ w : Vec d × Vec d, w.1 ≠ 0 →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Vec d × Vec d => eCoord q.1) w := fun w hw =>
    ((contDiff_vecNormSq.comp contDiff_fst).contDiffAt.rpow_const_of_ne
      (vecNormSq_pos_iff.2 hw).ne').smul contDiff_fst.contDiffAt
  have hcd_seed : ∀ w : Vec d × Vec d, w.1 ≠ 0 →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Vec d × Vec d => Hseed α C₀ σ q.1 q.2) w := fun w hw => by
    unfold Hseed
    refine ((contDiff_vecNormSq.comp contDiff_fst).contDiffAt.rpow_const_of_ne
      (vecNormSq_pos_iff.2 hw).ne').mul (contDiffAt_const.add ?_)
    have hbase : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Vec d × Vec d =>
        σ ^ 2 + vecNormSq (yCoord q.1 q.2 - eCoord q.1)) w :=
      contDiffAt_const.add (contDiff_vecNormSq.contDiffAt.comp w ((hcd_y w hw).sub (hcd_e w hw)))
    exact hbase.rpow_const_of_ne (add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ) (vecNormSq_nonneg _)).ne'
  by_cases hv : z.2 = 0
  · have hx : z.1 ≠ 0 := fun hx => hz (Prod.ext hx hv)
    have hev : Hprof α C₀ σ R₀ =ᶠ[nhds z] fun q => Hseed α C₀ σ q.1 q.2 := by
      have hopen1 : IsOpen {q : Vec d × Vec d | q.1 ≠ 0} := isOpen_ne.preimage continuous_fst
      have hcont_n : ContinuousAt (fun q : Vec d × Vec d => vecNormSq (yCoord q.1 q.2)) z :=
        (contDiff_vecNormSq.contDiffAt.comp z (hcd_y z hx)).continuousAt
      have hlt0 : vecNormSq (yCoord z.1 z.2) < R₀ ^ 2 := by
        rw [hv, vecNormSq_yCoord]; simp [vecNormSq, vecDot, sq_pos_of_pos hR₀]
      filter_upwards [hopen1.mem_nhds hx, hcont_n.eventually (Iio_mem_nhds hlt0)] with q hq1 hq2
      have hq1' : q.1 ≠ 0 := hq1
      simp [Hprof, hq1', ramp_eq_zero hRlt hq2.le]
    exact ((hcd_seed z hx).congr_of_eventuallyEq hev).contDiffWithinAt
  · by_cases hx : z.1 = 0
    · have hev : Hprof α C₀ σ R₀ =ᶠ[nhds z] fun q => (vecNormSq q.2) ^ (α / 2) := by
        have hopen_v : IsOpen {q : Vec d × Vec d | (2 * R₀) ^ 6 * vecNormSq q.1 < (vecNormSq q.2) ^ 3} :=
          isOpen_lt (continuous_const.mul (contDiff_vecNormSq.continuous.comp continuous_fst))
            ((contDiff_vecNormSq.continuous.comp continuous_snd).pow 3)
        have hmem : (2 * R₀) ^ 6 * vecNormSq z.1 < (vecNormSq z.2) ^ 3 := by
          have hvpos : 0 < (vecNormSq z.2) ^ 3 := pow_pos (vecNormSq_pos_iff.2 hv) 3
          have hx0 : vecNormSq z.1 = 0 := by rw [hx]; simp [vecNormSq, vecDot]
          rw [hx0, mul_zero]; exact hvpos
        filter_upwards [hopen_v.mem_nhds hmem] with q hq
        unfold Hprof
        split_ifs with hq1
        · rfl
        · have hyge : (2 * R₀) ^ 2 ≤ vecNormSq (yCoord q.1 q.2) := by
            rw [vecNormSq_yCoord]
            have hxp := vecNormSq_pos_iff.2 hq1
            have h1 : ((2 * R₀) ^ 2) ^ 3 ≤ (vecNormSq q.2 * (vecNormSq q.1) ^ (-(1 / 3 : ℝ))) ^ 3 := by
              rw [mul_pow (vecNormSq q.2), ← Real.rpow_natCast ((vecNormSq q.1) ^ (-(1 / 3 : ℝ))),
                ← Real.rpow_mul hxp.le]
              have hneg : (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 := by norm_num
              rw [hneg, Real.rpow_neg_one, le_mul_inv_iff₀ hxp]
              linarith [show ((2 * R₀) ^ 2) ^ 3 = (2 * R₀) ^ 6 by ring]
            exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (vecNormSq_nonneg _) (Real.rpow_nonneg hxp.le _)) h1
          simp [ramp_eq_one hRlt hyge]
      have hcd_out : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Vec d × Vec d => (vecNormSq q.2) ^ (α / 2)) z :=
        (contDiff_vecNormSq.comp contDiff_snd).contDiffAt.rpow_const_of_ne (vecNormSq_pos_iff.2 hv).ne'
      exact (hcd_out.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hev : Hprof α C₀ σ R₀ =ᶠ[nhds z] fun q =>
          let η := ramp (R₀ ^ 2) ((2 * R₀) ^ 2) (vecNormSq (yCoord q.1 q.2))
          (1 - η) * Hseed α C₀ σ q.1 q.2 + η * (vecNormSq q.2) ^ (α / 2) := by
        filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hx] with q hq
        have hq' : q.1 ≠ 0 := hq
        simp [Hprof, hq']
      have hcd_η : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Vec d × Vec d =>
          ramp (R₀ ^ 2) ((2 * R₀) ^ 2) (vecNormSq (yCoord q.1 q.2))) z :=
        (contDiff_ramp _ _).contDiffAt.comp z (contDiff_vecNormSq.contDiffAt.comp z (hcd_y z hx))
      have hcd_out : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Vec d × Vec d => (vecNormSq q.2) ^ (α / 2)) z :=
        (contDiff_vecNormSq.comp contDiff_snd).contDiffAt.rpow_const_of_ne (vecNormSq_pos_iff.2 hv).ne'
      exact (((contDiffAt_const.sub hcd_η).mul (hcd_seed z hx)).add (hcd_η.mul hcd_out)).congr_of_eventuallyEq
        hev |>.contDiffWithinAt

/-- Smooth-off-origin 0-homogeneous rank-one weight matrix `Bmat R₀` with `0 ≤ Bmat ≤ I`. -/
private def unitVec (w : Vec d) : Vec d :=
  (vecNormSq w) ^ (-(1 / 2 : ℝ)) • w

private theorem vecNormSq_unitVec_le_one (w : Vec d) : vecNormSq (unitVec w) ≤ 1 := by
  by_cases hw : w = 0
  · subst hw; simp [unitVec, vecNormSq, vecDot]
  · have hpos := vecNormSq_pos_iff.2 hw
    rw [unitVec, vecNormSq_smul, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num; rw [Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne']

private def Bmat (R₀ : ℝ) (z : Vec d × Vec d) : Mat d :=
  if z.1 = 0 then
    if z.2 = 0 then 0 else rankOneMat (unitVec z.2)
  else
    let y := yCoord z.1 z.2
    let e := eCoord z.1
    let θ₁ := ramp ((1 / 2 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ 2) (vecNormSq (y - e))
    let θ₂ := ramp (R₀ ^ 2) ((3 / 2 * R₀) ^ 2) (vecNormSq y)
    ((1 - θ₂) * θ₁) • rankOneMat (unitVec (y - e)) + θ₂ • rankOneMat (unitVec z.2)

private theorem Bmat_bounds (R₀ : ℝ) (z : Vec d × Vec d) :
    (0 : Mat d) ≤ Bmat R₀ z ∧ Bmat R₀ z ≤ (1 : Mat d) := by
  have hle : ∀ (c : ℝ) (w : Vec d), 0 ≤ c → (0 : Mat d) ≤ c • rankOneMat (unitVec w) ∧
      c • rankOneMat (unitVec w) ≤ c • (1 : Mat d) := fun c w hc =>
    ⟨smul_nonneg hc (rankOneMat_nonneg _), smul_le_smul_of_nonneg_left (rankOneMat_le_one (vecNormSq_unitVec_le_one w)) hc⟩
  unfold Bmat
  split_ifs with h1 h2
  · exact ⟨le_rfl, by rw [Matrix.le_iff, sub_zero]; exact Matrix.PosSemidef.one⟩
  · exact ⟨rankOneMat_nonneg _, rankOneMat_le_one (vecNormSq_unitVec_le_one _)⟩
  · set θ₁ := ramp ((1 / 2 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ 2) (vecNormSq (yCoord z.1 z.2 - eCoord z.1))
    set θ₂ := ramp (R₀ ^ 2) ((3 / 2 * R₀) ^ 2) (vecNormSq (yCoord z.1 z.2))
    have hθ₁0 : 0 ≤ θ₁ := ramp_nonneg _ _ _
    have hθ₁1 : θ₁ ≤ 1 := ramp_le_one _ _ _
    have hθ₂0 : 0 ≤ θ₂ := ramp_nonneg _ _ _
    have hθ₂1 : θ₂ ≤ 1 := ramp_le_one _ _ _
    have hc1 := mul_nonneg (sub_nonneg.2 hθ₂1) hθ₁0
    have hsum : (1 - θ₂) * θ₁ + θ₂ ≤ 1 := by nlinarith
    refine ⟨add_nonneg (hle _ _ hc1).1 (hle _ _ hθ₂0).1, ?_⟩
    calc ((1 - θ₂) * θ₁) • rankOneMat (unitVec (yCoord z.1 z.2 - eCoord z.1)) + θ₂ • rankOneMat (unitVec z.2)
        ≤ ((1 - θ₂) * θ₁) • (1 : Mat d) + θ₂ • (1 : Mat d) := add_le_add (hle _ _ hc1).2 (hle _ _ hθ₂0).2
      _ = ((1 - θ₂) * θ₁ + θ₂) • (1 : Mat d) := (add_smul _ _ _).symm
      _ ≤ (1 : ℝ) • (1 : Mat d) := by
          rw [Matrix.le_iff, ← sub_smul]; exact (Matrix.PosSemidef.one.smul (sub_nonneg.2 hsum))
      _ = (1 : Mat d) := one_smul _ _

private theorem Bmat_scale {R₀ r : ℝ} (hr : 0 < r) (z : Vec d × Vec d) :
    Bmat R₀ (r ^ 3 • z.1, r • z.2) = Bmat R₀ z := by
  have huv : unitVec (r • z.2) = unitVec z.2 := by
    simp only [unitVec, vecNormSq_smul, Real.mul_rpow (sq_nonneg r) (vecNormSq_nonneg _), smul_smul]
    have h1 : (r ^ 2) ^ (-(1 / 2 : ℝ)) * r = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num; rw [Real.rpow_neg_one, inv_mul_cancel₀ hr.ne']
    rw [mul_assoc, mul_comm ((vecNormSq z.2) ^ (-(1 / 2 : ℝ))) r, ← mul_assoc, h1, one_mul]
  have h1 : r ^ 3 • z.1 = 0 ↔ z.1 = 0 := smul_eq_zero.trans (or_iff_right (pow_pos hr 3).ne')
  have h2 : r • z.2 = 0 ↔ z.2 = 0 := smul_eq_zero.trans (or_iff_right hr.ne')
  unfold Bmat
  by_cases hx : z.1 = 0
  · by_cases hv : z.2 = 0 <;> simp [hx, hv, huv, h2]
  · have hx' : r ^ 3 • z.1 ≠ 0 := mt h1.1 hx
    simp [hx, hx', yCoord_scale hr, eCoord_scale hr, huv]

private theorem contDiffOn_Bmat {R₀ : ℝ} (hR₀ : 0 < R₀) (i j : Fin d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec d × Vec d => Bmat R₀ z i j) ({0}ᶜ) := by
  intro z hz
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
  have hRlt : R₀ ^ 2 < (3 / 2 * R₀) ^ 2 := by nlinarith
  have h12lt : ((1 / 2 : ℝ) ^ 2) < ((3 / 4 : ℝ) ^ 2) := by norm_num
  have hcd_unit : ∀ {f : Vec d × Vec d → Vec d} {w : Vec d × Vec d},
      ContDiffAt ℝ (⊤ : ℕ∞) f w → f w ≠ 0 →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun q => rankOneMat (unitVec (f q)) i j) w := fun {f w} hf hne => by
    have hu : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => unitVec (f q)) w :=
      ((contDiff_vecNormSq.contDiffAt.comp w hf).rpow_const_of_ne (vecNormSq_pos_iff.2 hne).ne').smul hf
    exact ((contDiff_apply ℝ ℝ i).contDiffAt.comp w hu).mul ((contDiff_apply ℝ ℝ j).contDiffAt.comp w hu)
  by_cases hx : z.1 = 0
  · have hv : z.2 ≠ 0 := fun hv => hz (Prod.ext hx hv)
    have hev : (fun q => Bmat R₀ q i j) =ᶠ[nhds z] fun q => rankOneMat (unitVec q.2) i j := by
      have hopen : IsOpen {q : Vec d × Vec d | q.2 ≠ 0 ∧ (3 / 2 * R₀) ^ 6 * vecNormSq q.1 < (vecNormSq q.2) ^ 3} :=
        (isOpen_ne.preimage continuous_snd).inter
          (isOpen_lt (continuous_const.mul (contDiff_vecNormSq.continuous.comp continuous_fst))
            ((contDiff_vecNormSq.continuous.comp continuous_snd).pow 3))
      have hmem : z.2 ≠ 0 ∧ (3 / 2 * R₀) ^ 6 * vecNormSq z.1 < (vecNormSq z.2) ^ 3 := by
        refine ⟨hv, ?_⟩
        have hvpos : 0 < (vecNormSq z.2) ^ 3 := pow_pos (vecNormSq_pos_iff.2 hv) 3
        have hx0 : vecNormSq z.1 = 0 := by rw [hx]; simp [vecNormSq, vecDot]
        rw [hx0, mul_zero]; exact hvpos
      filter_upwards [hopen.mem_nhds hmem] with q ⟨hq2, hqlt⟩
      unfold Bmat
      split_ifs with hq1
      · simp
      · have hyge : (3 / 2 * R₀) ^ 2 ≤ vecNormSq (yCoord q.1 q.2) := by
          rw [vecNormSq_yCoord]
          have hxp := vecNormSq_pos_iff.2 hq1
          have h1 : ((3 / 2 * R₀) ^ 2) ^ 3 ≤ (vecNormSq q.2 * (vecNormSq q.1) ^ (-(1 / 3 : ℝ))) ^ 3 := by
            rw [mul_pow (vecNormSq q.2), ← Real.rpow_natCast ((vecNormSq q.1) ^ (-(1 / 3 : ℝ))),
              ← Real.rpow_mul hxp.le]
            have hneg : (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 := by norm_num
            rw [hneg, Real.rpow_neg_one, le_mul_inv_iff₀ hxp]
            linarith [show ((3 / 2 * R₀) ^ 2) ^ 3 = (3 / 2 * R₀) ^ 6 by ring]
          exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (vecNormSq_nonneg _) (Real.rpow_nonneg hxp.le _)) h1
        dsimp only; rw [ramp_eq_one hRlt hyge]; simp
    exact (hcd_unit contDiff_snd.contDiffAt hv).congr_of_eventuallyEq hev |>.contDiffWithinAt
  · have hcd_y : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Vec d × Vec d => yCoord q.1 q.2) z :=
      ((contDiff_vecNormSq.comp contDiff_fst).contDiffAt.rpow_const_of_ne (vecNormSq_pos_iff.2 hx).ne').smul
        contDiff_snd.contDiffAt
    have hcd_e : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Vec d × Vec d => eCoord q.1) z :=
      ((contDiff_vecNormSq.comp contDiff_fst).contDiffAt.rpow_const_of_ne (vecNormSq_pos_iff.2 hx).ne').smul
        contDiff_fst.contDiffAt
    have hcd_θ₁ : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Vec d × Vec d =>
        ramp ((1 / 2 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ 2) (vecNormSq (yCoord q.1 q.2 - eCoord q.1))) z :=
      (contDiff_ramp _ _).contDiffAt.comp z (contDiff_vecNormSq.contDiffAt.comp z (hcd_y.sub hcd_e))
    have hcd_θ₂ : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Vec d × Vec d =>
        ramp (R₀ ^ 2) ((3 / 2 * R₀) ^ 2) (vecNormSq (yCoord q.1 q.2))) z :=
      (contDiff_ramp _ _).contDiffAt.comp z (contDiff_vecNormSq.contDiffAt.comp z hcd_y)
    have hterm1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Vec d × Vec d =>
        ((1 - ramp (R₀ ^ 2) ((3 / 2 * R₀) ^ 2) (vecNormSq (yCoord q.1 q.2))) *
          ramp ((1 / 2 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ 2) (vecNormSq (yCoord q.1 q.2 - eCoord q.1))) *
          rankOneMat (unitVec (yCoord q.1 q.2 - eCoord q.1)) i j) z := by
      by_cases hye : yCoord z.1 z.2 - eCoord z.1 = 0
      · have hev : (fun q : Vec d × Vec d =>
            ((1 - ramp (R₀ ^ 2) ((3 / 2 * R₀) ^ 2) (vecNormSq (yCoord q.1 q.2))) *
              ramp ((1 / 2 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ 2) (vecNormSq (yCoord q.1 q.2 - eCoord q.1))) *
              rankOneMat (unitVec (yCoord q.1 q.2 - eCoord q.1)) i j) =ᶠ[nhds z] 0 := by
          have hc : ContinuousAt (fun q : Vec d × Vec d => vecNormSq (yCoord q.1 q.2 - eCoord q.1)) z :=
            (contDiff_vecNormSq.contDiffAt.comp z (hcd_y.sub hcd_e)).continuousAt
          have hlt : vecNormSq (yCoord z.1 z.2 - eCoord z.1) < (1 / 2 : ℝ) ^ 2 := by
            rw [hye]; simp [vecNormSq, vecDot]
          filter_upwards [hc.eventually (Iio_mem_nhds hlt)] with q hq
          change _ = 0
          rw [ramp_eq_zero h12lt hq.le]; ring
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · exact ((contDiffAt_const.sub hcd_θ₂).mul hcd_θ₁).mul (hcd_unit (hcd_y.sub hcd_e) hye)
    have hterm2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Vec d × Vec d =>
        ramp (R₀ ^ 2) ((3 / 2 * R₀) ^ 2) (vecNormSq (yCoord q.1 q.2)) *
          rankOneMat (unitVec q.2) i j) z := by
      by_cases hv : z.2 = 0
      · have hev : (fun q : Vec d × Vec d =>
            ramp (R₀ ^ 2) ((3 / 2 * R₀) ^ 2) (vecNormSq (yCoord q.1 q.2)) *
              rankOneMat (unitVec q.2) i j) =ᶠ[nhds z] 0 := by
          have hc : ContinuousAt (fun q : Vec d × Vec d => vecNormSq (yCoord q.1 q.2)) z :=
            (contDiff_vecNormSq.contDiffAt.comp z hcd_y).continuousAt
          have hlt : vecNormSq (yCoord z.1 z.2) < R₀ ^ 2 := by
            rw [hv, vecNormSq_yCoord]; simp [vecNormSq, vecDot, sq_pos_of_pos hR₀]
          filter_upwards [hc.eventually (Iio_mem_nhds hlt)] with q hq
          change _ = 0
          rw [ramp_eq_zero hRlt hq.le]; ring
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · exact hcd_θ₂.mul (hcd_unit contDiff_snd.contDiffAt hv)
    have hev : (fun q => Bmat R₀ q i j) =ᶠ[nhds z] fun q =>
        ((1 - ramp (R₀ ^ 2) ((3 / 2 * R₀) ^ 2) (vecNormSq (yCoord q.1 q.2))) *
          ramp ((1 / 2 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ 2) (vecNormSq (yCoord q.1 q.2 - eCoord q.1))) *
          rankOneMat (unitVec (yCoord q.1 q.2 - eCoord q.1)) i j +
        ramp (R₀ ^ 2) ((3 / 2 * R₀) ^ 2) (vecNormSq (yCoord q.1 q.2)) *
          rankOneMat (unitVec q.2) i j := by
      filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hx] with q hq
      have hq' : q.1 ≠ 0 := hq
      simp [Bmat, hq']
    exact (hterm1.add hterm2).congr_of_eventuallyEq hev |>.contDiffWithinAt

end

/-! ## Part 3: Operator calculus, scaling, and compactness choice of `(C₀, σ, R₀, Lam, c_min, κ)` -/

section
variable {d : ℕ}

private def transportF (f : Vec d × Vec d → ℝ) (z : Vec d × Vec d) : ℝ :=
  vecDot z.2 (classicalGradient (fun x => f (x, z.2)) z.1)

private def velHessF (f : Vec d × Vec d → ℝ) (z : Vec d × Vec d) : Mat d :=
  fun i j => (fderiv ℝ (fun v => classicalGradient (fun w => f (z.1, w)) v) z.2 (basisVec i)) j

private def opF (A : Vec d × Vec d → Mat d)
    (f : Vec d × Vec d → ℝ) (z : Vec d × Vec d) : ℝ :=
  transportF f z - matrixContraction (A z) (velHessF f z)

private theorem transportF_eq_fderiv {f : Vec d × Vec d → ℝ}
    {z : Vec d × Vec d} (hf : DifferentiableAt ℝ f z) :
    transportF f z = fderiv ℝ f z (z.2, 0) := by
  have hcomp : ∀ j : Fin d, classicalGradient (fun x => f (x, z.2)) z.1 j =
      fderiv ℝ f z (basisVec j, 0) := fun j => by
    have hinj : HasFDerivAt (fun x : Vec d => (x, z.2))
        (ContinuousLinearMap.inl ℝ (Vec d) (Vec d)) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    have h := hf.hasFDerivAt.comp z.1 hinj
    exact congrArg (fun L => L (basisVec j)) h.fderiv
  have hv_eq : (z.2, (0 : Vec d)) = ∑ j : Fin d, z.2 j • (basisVec j, (0 : Vec d)) := by
    apply Prod.ext
    · rw [Prod.fst_sum]; ext i; simp [basisVec, Pi.single_apply]
    · rw [Prod.snd_sum]; ext i; simp
  unfold transportF vecDot
  conv_rhs => rw [hv_eq]
  simp only [map_sum, map_smul, smul_eq_mul, hcomp]

private theorem velHessF_eq_fderiv {f : Vec d × Vec d → ℝ}
    {z : Vec d × Vec d} (hf : ContDiffAt ℝ 2 f z) (i j : Fin d) :
    velHessF f z i j =
      fderiv ℝ (fun q : Vec d × Vec d => fderiv ℝ f q (0, basisVec j)) z (0, basisVec i) := by
  have hinj_at : ∀ w : Vec d, HasFDerivAt (fun v : Vec d => (z.1, v))
      (ContinuousLinearMap.inr ℝ (Vec d) (Vec d)) w := fun w =>
    (hasFDerivAt_const z.1 w).prodMk (hasFDerivAt_id w)
  have hcont_inj : ContinuousAt (fun v : Vec d => (z.1, v)) z.2 :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hgrad_ev : (fun v : Vec d => classicalGradient (fun w => f (z.1, w)) v j) =ᶠ[nhds z.2]
      fun v : Vec d => fderiv ℝ f (z.1, v) (0, basisVec j) := by
    filter_upwards [hcont_inj.tendsto.eventually (hf.eventually (by simp))] with v hv
    have h := (hv.differentiableAt (by simp)).hasFDerivAt.comp v (hinj_at v)
    exact congrArg (fun L => L (basisVec j)) h.fderiv
  have hcd_all : DifferentiableAt ℝ (fun v => classicalGradient (fun w => f (z.1, w)) v) z.2 := by
    refine differentiableAt_pi.2 fun k => ?_
    have hslice :=
      hf.comp z.2 (contDiffAt_const.prodMk contDiffAt_id)
    exact ((hslice.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hproj : velHessF f z i j =
      fderiv ℝ (fun v => classicalGradient (fun w => f (z.1, w)) v j) z.2 (basisVec i) := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp z.2 hcd_all.hasFDerivAt
    exact (congrArg (fun L => L (basisVec i)) hp.fderiv).symm
  rw [hproj, hgrad_ev.fderiv_eq]
  have hdiff_g : DifferentiableAt ℝ (fun q : Vec d × Vec d => fderiv ℝ f q (0, basisVec j)) z :=
    ((hf.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
  exact congrArg (fun L => L (basisVec i)) (hdiff_g.hasFDerivAt.comp z.2 (hinj_at z.2)).fderiv

private theorem continuousOn_transportF {f : Vec d × Vec d → ℝ}
    {U : Set (Vec d × Vec d)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    ContinuousOn (transportF f) U := by
  have hcd : ∀ z ∈ U, ContDiffAt ℝ 2 f z := fun z hz => hf.contDiffAt (hU.mem_nhds hz)
  have hcont : ContinuousOn (fun z : Vec d × Vec d => fderiv ℝ f z (z.2, 0)) U := by
    intro z hz
    have hfd : ContinuousAt (fderiv ℝ f) z :=
      ((hcd z hz).fderiv_right (m := (1 : ℕ∞)) (by norm_num)).continuousAt
    exact (hfd.clm_apply (continuous_snd.prodMk continuous_const).continuousAt).continuousWithinAt
  exact hcont.congr fun z hz => transportF_eq_fderiv ((hcd z hz).differentiableAt (by simp))

private theorem continuousOn_velHessF {f : Vec d × Vec d → ℝ}
    {U : Set (Vec d × Vec d)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (i j : Fin d) :
    ContinuousOn (fun z => velHessF f z i j) U := by
  have hcd : ∀ z ∈ U, ContDiffAt ℝ 2 f z := fun z hz => hf.contDiffAt (hU.mem_nhds hz)
  have hcont : ContinuousOn (fun z : Vec d × Vec d =>
      fderiv ℝ (fun q => fderiv ℝ f q (0, basisVec j)) z (0, basisVec i)) U := by
    intro z hz
    have hfd1 : ContDiffAt ℝ 1 (fun q => fderiv ℝ f q (0, basisVec j)) z :=
      ((hcd z hz).fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const
    have hfd2 : ContinuousAt (fderiv ℝ (fun q => fderiv ℝ f q (0, basisVec j))) z :=
      (hfd1.fderiv_right (m := (0 : ℕ∞)) (by norm_num)).continuousAt
    exact (hfd2.clm_apply continuousAt_const).continuousWithinAt
  exact hcont.congr fun z hz => velHessF_eq_fderiv (hcd z hz) i j

private theorem transportF_congr_of_eventuallyEq {f g : Vec d × Vec d → ℝ}
    {z : Vec d × Vec d} (hfg : f =ᶠ[nhds z] g) : transportF f z = transportF g z := by
  have hslice : (fun x => f (x, z.2)) =ᶠ[nhds z.1] fun x => g (x, z.2) :=
    ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hfg)
  unfold transportF classicalGradient
  congr 1; ext j; exact congrArg (fun L => L (basisVec j)) (hslice.fderiv_eq (𝕜 := ℝ))

private theorem velHessF_congr_of_eventuallyEq {f g : Vec d × Vec d → ℝ}
    {z : Vec d × Vec d} (hfg : f =ᶠ[nhds z] g) : velHessF f z = velHessF g z := by
  have hslice : (fun v => f (z.1, v)) =ᶠ[nhds z.2] fun v => g (z.1, v) :=
    ((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hfg)
  have hgrad : (fun v => classicalGradient (fun w => f (z.1, w)) v) =ᶠ[nhds z.2]
      fun v => classicalGradient (fun w => g (z.1, w)) v := by
    filter_upwards [hslice.eventuallyEq_nhds] with v hv
    ext k; exact congrArg (fun L => L (basisVec k)) (hv.fderiv_eq (𝕜 := ℝ))
  ext i j; unfold velHessF; rw [hgrad.fderiv_eq (𝕜 := ℝ)]

private theorem transportF_scale {f g : Vec d × Vec d → ℝ} {α r : ℝ}
    {z : Vec d × Vec d} (hr : 0 < r)
    (hf : DifferentiableAt ℝ f (r ^ 3 • z.1, r • z.2)) (hg : DifferentiableAt ℝ g z)
    (hscale : (fun q : Vec d × Vec d => f (r ^ 3 • q.1, r • q.2)) =ᶠ[nhds z]
      fun q => r ^ α * g q) :
    transportF f (r ^ 3 • z.1, r • z.2) = r ^ (α - 2) * transportF g z := by
  let T :=
    ((r ^ 3 • ContinuousLinearMap.id ℝ (Vec d)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((r • ContinuousLinearMap.id ℝ (Vec d)).comp (ContinuousLinearMap.snd ℝ _ _))
  have hT : ∀ q, T q = (r ^ 3 • q.1, r • q.2) := fun _ => rfl
  have hL := (hf.hasFDerivAt.comp z T.hasFDerivAt).fderiv
  have hR := (hg.hasFDerivAt.const_mul (r ^ α)).fderiv
  have hscale' := hscale
  have heq : fderiv ℝ (f ∘ T) z (z.2, 0) = fderiv ℝ (fun q => r ^ α * g q) z (z.2, 0) :=
    congrArg (fun L => L (z.2, 0)) (hscale'.fderiv_eq (𝕜 := ℝ))
  rw [hL, hR] at heq
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, hT,
    smul_zero] at heq
  have h1 : (r ^ 3 • z.2, (0 : Vec d)) = r ^ 2 • (r • z.2, (0 : Vec d)) := by
    apply Prod.ext
    · ext i; simp; ring
    · ext i; simp
  rw [h1, map_smul, smul_eq_mul, ← transportF_eq_fderiv hf, ← transportF_eq_fderiv hg] at heq
  have h2 : r ^ (α - 2) * r ^ 2 = r ^ α := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]; ring_nf
  have hr2 := (pow_pos hr 2).ne'
  apply mul_left_cancel₀ hr2
  calc r ^ 2 * transportF f (r ^ 3 • z.1, r • z.2) = r ^ α * transportF g z := heq
    _ = r ^ 2 * (r ^ (α - 2) * transportF g z) := by rw [← mul_assoc, mul_comm (r ^ 2), h2]

end

private theorem rpow_sub_one_mul {r a : ℝ} (hr : 0 < r) : r ^ (a - 1) * r = r ^ a := by
  calc r ^ (a - 1) * r = r ^ (a - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = r ^ ((a - 1) + 1) := (Real.rpow_add hr _ _).symm
    _ = r ^ a := by ring_nf

section
variable {d : ℕ}

private theorem velHessF_scale {f g : Vec d × Vec d → ℝ} {α r : ℝ}
    {z : Vec d × Vec d} (hr : 0 < r)
    (hf : ContDiffAt ℝ 2 f (r ^ 3 • z.1, r • z.2)) (hg : ContDiffAt ℝ 2 g z)
    (hscale : (fun q : Vec d × Vec d => f (r ^ 3 • q.1, r • q.2)) =ᶠ[nhds z]
      fun q => r ^ α * g q) :
    velHessF f (r ^ 3 • z.1, r • z.2) = r ^ (α - 2) • velHessF g z := by
  let T : (Vec d × Vec d) →L[ℝ] (Vec d × Vec d) :=
    ((r ^ 3 • ContinuousLinearMap.id ℝ (Vec d)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((r • ContinuousLinearMap.id ℝ (Vec d)).comp (ContinuousLinearMap.snd ℝ _ _))
  have hT : ∀ q, T q = (r ^ 3 • q.1, r • q.2) := fun _ => rfl
  ext i j
  rw [velHessF_eq_fderiv hf, Matrix.smul_apply, smul_eq_mul, velHessF_eq_fderiv hg]
  have hev1 : (fun q => fderiv ℝ f (T q) (0, basisVec j)) =ᶠ[nhds z]
      fun q => r ^ (α - 1) * fderiv ℝ g q (0, basisVec j) := by
    have hcontT : ContinuousAt T z := T.continuous.continuousAt
    filter_upwards [hscale.eventuallyEq_nhds, hcontT.tendsto.eventually (hf.eventually (by simp)),
      hg.eventually (by simp)] with q hq hfq hgq
    have hL := ((hfq.differentiableAt (by simp)).hasFDerivAt.comp q T.hasFDerivAt).fderiv
    have hR := ((hgq.differentiableAt (by simp)).hasFDerivAt.const_mul (r ^ α)).fderiv
    have hq' : (f ∘ T) =ᶠ[nhds q] fun q' => r ^ α * g q' := hq
    have heq := congrArg (fun L => L (0, basisVec j)) (hq'.fderiv_eq (𝕜 := ℝ))
    rw [hL, hR] at heq
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, hT,
      smul_zero] at heq
    have hv : ((0 : Vec d), r • basisVec j) = r • ((0 : Vec d), basisVec j) := by
      ext k <;> simp
    rw [hv, map_smul, smul_eq_mul] at heq
    have hpow : r ^ (α - 1) * r = r ^ α := rpow_sub_one_mul hr
    apply mul_left_cancel₀ hr.ne'
    calc r * fderiv ℝ f (T q) (0, basisVec j) = r ^ α * fderiv ℝ g q (0, basisVec j) := heq
      _ = r * (r ^ (α - 1) * fderiv ℝ g q (0, basisVec j)) := by
          rw [← mul_assoc, mul_comm r, hpow]
  have hdiff_f : DifferentiableAt ℝ (fun q => fderiv ℝ f q (0, basisVec j)) (T z) :=
    ((hf.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hdiff_g : DifferentiableAt ℝ (fun q => fderiv ℝ g q (0, basisVec j)) z :=
    ((hg.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hL := (hdiff_f.hasFDerivAt.comp z T.hasFDerivAt).fderiv
  have hR := (hdiff_g.hasFDerivAt.const_mul (r ^ (α - 1))).fderiv
  have hev1' : ((fun q => fderiv ℝ f q (0, basisVec j)) ∘ T) =ᶠ[nhds z]
      fun q => r ^ (α - 1) * fderiv ℝ g q (0, basisVec j) := hev1
  have heq := congrArg (fun L => L (0, basisVec i)) (hev1'.fderiv_eq (𝕜 := ℝ))
  rw [hL, hR] at heq
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, hT,
    smul_zero] at heq
  have hv : ((0 : Vec d), r • basisVec i) = r • ((0 : Vec d), basisVec i) := by
    ext k <;> simp
  rw [hv, map_smul, smul_eq_mul] at heq
  have hpow : r ^ (α - 2) * r = r ^ (α - 1) := by
    simpa [show α - 1 - 1 = α - 2 by ring] using rpow_sub_one_mul (a := α - 1) hr
  apply mul_left_cancel₀ hr.ne'
  calc r * fderiv ℝ (fun q => fderiv ℝ f q (0, basisVec j)) (T z) (0, basisVec i)
      = r ^ (α - 1) * fderiv ℝ (fun q => fderiv ℝ g q (0, basisVec j)) z (0, basisVec i) := heq
    _ = r * (r ^ (α - 2) * fderiv ℝ (fun q => fderiv ℝ g q (0, basisVec j)) z (0, basisVec i)) := by
        rw [← mul_assoc, mul_comm r, hpow]

private theorem matrixContraction_add_left (A B M : Mat d) :
    matrixContraction (A + B) M = matrixContraction A M + matrixContraction B M := by
  unfold matrixContraction; simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private theorem matrixContraction_smul_left (c : ℝ) (A M : Mat d) :
    matrixContraction (c • A) M = c * matrixContraction A M := by
  unfold matrixContraction
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem matrixContraction_smul_right (c : ℝ) (A M : Mat d) :
    matrixContraction A (c • M) = c * matrixContraction A M := by
  unfold matrixContraction
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem matrixContraction_add_right (A M N : Mat d) :
    matrixContraction A (M + N) = matrixContraction A M + matrixContraction A N := by
  unfold matrixContraction; simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private theorem transportF_vecNormSq_rpow {α : ℝ} {x : Vec d} (hx : x ≠ 0) (v : Vec d) :
    transportF (fun q : Vec d × Vec d => (vecNormSq q.1) ^ (α / 6)) (x, v) =
      (α / 3) * (vecNormSq x) ^ (α / 6 - 1) * vecDot v x := by
  have hpos := vecNormSq_pos_iff.2 hx
  have hf : DifferentiableAt ℝ (fun q : Vec d × Vec d => (vecNormSq q.1) ^ (α / 6)) (x, v) :=
    ((contDiff_vecNormSq.comp contDiff_fst).contDiffAt (x := (x, v)) |>.rpow_const_of_ne hpos.ne').differentiableAt (by simp)
  rw [transportF_eq_fderiv hf]
  have hline : HasDerivAt (fun t : ℝ => (x + t • v, v)) (v, (0 : Vec d)) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const v)
    simpa using h1.prodMk (hasDerivAt_const (0 : ℝ) v)
  have hf0 : DifferentiableAt ℝ (fun q : Vec d × Vec d => (vecNormSq q.1) ^ (α / 6)) (x + (0 : ℝ) • v, v) := by
    simpa using hf
  have hcomp := hf0.hasFDerivAt.comp_hasDerivAt 0 hline
  simp at hcomp
  have hquad : ∀ t : ℝ, vecNormSq (x + t • v) =
      vecNormSq x + 2 * vecDot v x * t + vecNormSq v * t ^ 2 := fun t => by
    simp only [vecNormSq, vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hd_quad : HasDerivAt (fun t : ℝ => vecNormSq (x + t • v)) (2 * vecDot v x) 0 := by
    simp_rw [hquad]
    have h1 := ((hasDerivAt_const (0 : ℝ) (vecNormSq x)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * vecDot v x))).fun_add
      (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul (vecNormSq v))
    simpa using h1
  have hd_rpow : HasDerivAt (fun t : ℝ => (vecNormSq (x + t • v)) ^ (α / 6))
      ((α / 6) * (vecNormSq x) ^ (α / 6 - 1) * (2 * vecDot v x)) 0 := by
    have h := hd_quad.rpow_const (p := α / 6) (Or.inl (by simpa using hpos.ne'))
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have heq := hcomp.unique hd_rpow
  linarith

end

private theorem deriv2_rpow_shift {α c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => (c + (r + s) ^ 2) ^ (α / 2)) t) 0 =
      α * (c + r ^ 2) ^ (α / 2 - 2) * (c - (1 - α) * r ^ 2) := by
  have hpos_at : ∀ t : ℝ, |t| < r / 2 → 0 < c + (r + t) ^ 2 := fun t ht => by
    have : r / 2 < r + t := by linarith [(abs_lt.1 ht).1]
    nlinarith
  have hd1 : ∀ t : ℝ, |t| < r / 2 →
      HasDerivAt (fun s : ℝ => (c + (r + s) ^ 2) ^ (α / 2))
        (α * (r + t) * (c + (r + t) ^ 2) ^ (α / 2 - 1)) t := fun t ht => by
    have h1 : HasDerivAt (fun s : ℝ => c + (r + s) ^ 2) (2 * (r + t)) t := by
      have h := ((hasDerivAt_const t r).fun_add (hasDerivAt_id' t)).pow 2
      simpa [mul_comm] using (hasDerivAt_const t c).fun_add h
    have h2 := h1.rpow_const (p := α / 2) (Or.inl (hpos_at t ht).ne')
    convert h2 using 1; ring
  have hev : (fun t : ℝ => deriv (fun s : ℝ => (c + (r + s) ^ 2) ^ (α / 2)) t) =ᶠ[nhds (0 : ℝ)]
      fun t : ℝ => α * (r + t) * (c + (r + t) ^ 2) ^ (α / 2 - 1) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hr)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact (hd1 t ht).deriv
  rw [hev.deriv_eq]
  have hpos0 := add_pos_of_nonneg_of_pos hc (sq_pos_of_pos hr)
  have hbase : HasDerivAt (fun t : ℝ => c + (r + t) ^ 2) (2 * r) 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) r).fun_add (hasDerivAt_id' (0 : ℝ))).pow 2
    simpa [mul_comm] using (hasDerivAt_const (0 : ℝ) c).fun_add h
  have hlin : HasDerivAt (fun t : ℝ => α * (r + t)) α 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) r).fun_add (hasDerivAt_id' (0 : ℝ))).const_mul α
  have hrp : HasDerivAt (fun t : ℝ => (c + (r + t) ^ 2) ^ (α / 2 - 1))
      ((α / 2 - 1) * (c + r ^ 2) ^ (α / 2 - 2) * (2 * r)) 0 := by
    have h := hbase.rpow_const (p := α / 2 - 1) (Or.inl (by simpa using hpos0.ne'))
    convert h using 1; simp only [add_zero, show α / 2 - 1 - 1 = α / 2 - 2 by ring]; ring
  have hprod := hlin.fun_mul hrp
  rw [hprod.deriv]
  have hsplit : (c + r ^ 2) ^ (α / 2 - 1) = (c + r ^ 2) ^ (α / 2 - 2) * (c + r ^ 2) := by
    calc (c + r ^ 2) ^ (α / 2 - 1) = (c + r ^ 2) ^ ((α / 2 - 2) + 1) := by ring_nf
      _ = (c + r ^ 2) ^ (α / 2 - 2) * (c + r ^ 2) ^ (1 : ℝ) := Real.rpow_add hpos0 _ _
      _ = (c + r ^ 2) ^ (α / 2 - 2) * (c + r ^ 2) := by rw [Real.rpow_one]
  simp only [add_zero, hsplit]; ring

section
variable {d : ℕ}

private theorem contraction_rankOneMat_rpow_shift {α c : ℝ} (hc : 0 ≤ c)
    (x v w₀ : Vec d) (hne : v - w₀ ≠ 0) :
    matrixContraction (rankOneMat (unitVec (v - w₀)))
        (velHessF (fun q : Vec d × Vec d => (c + vecNormSq (q.2 - w₀)) ^ (α / 2)) (x, v)) =
      α * (c + vecNormSq (v - w₀)) ^ (α / 2 - 2) * (c - (1 - α) * vecNormSq (v - w₀)) := by
  have hpos := vecNormSq_pos_iff.2 hne
  have hcpos := add_pos_of_nonneg_of_pos hc hpos
  have hf_cd : ContDiffAt ℝ 2 (fun w : Vec d => (c + vecNormSq (w - w₀)) ^ (α / 2)) v := by
    have hbase : ContDiffAt ℝ 2 (fun w : Vec d => c + vecNormSq (w - w₀)) v :=
      contDiffAt_const.add ((contDiff_vecNormSq.comp (contDiff_id.sub contDiff_const)).of_le (by simp)).contDiffAt
    exact hbase.rpow_const_of_ne hcpos.ne'
  change matrixContraction (rankOneMat (unitVec (v - w₀)))
    (fun i j => (fderiv ℝ (fun w => classicalGradient (fun w' => (c + vecNormSq (w' - w₀)) ^ (α / 2)) w) v
      (basisVec i)) j) = _
  rw [matrixContraction_rankOneMat_hessian hf_cd]
  set r := Real.sqrt (vecNormSq (v - w₀)) with hr_def
  have hr_pos := Real.sqrt_pos.2 hpos
  have hr_sq := Real.sq_sqrt hpos.le
  have hu_norm : vecNormSq (unitVec (v - w₀)) = 1 := by
    rw [unitVec, vecNormSq_smul, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num; rw [Real.rpow_neg_one, inv_mul_cancel₀ hpos.ne']
  have hvw : v - w₀ = r • unitVec (v - w₀) := by
    rw [unitVec, smul_smul, hr_def, Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
    norm_num
  have hslice : ∀ s : ℝ, vecNormSq (v + s • unitVec (v - w₀) - w₀) = (r + s) ^ 2 := fun s => by
    have h1 : v + s • unitVec (v - w₀) - w₀ = (r + s) • unitVec (v - w₀) := by
      calc v + s • unitVec (v - w₀) - w₀ = (v - w₀) + s • unitVec (v - w₀) := by abel
        _ = r • unitVec (v - w₀) + s • unitVec (v - w₀) := by congr 1
        _ = (r + s) • unitVec (v - w₀) := (add_smul r s _).symm
    rw [h1, vecNormSq_smul, hu_norm, mul_one]
  simp_rw [hslice]
  rw [deriv2_rpow_shift hc hr_pos, hr_sq]

private theorem isCompact_of_isClosed_vecNormSq_le {K : Set (Vec d × Vec d)}
    (hclosed : IsClosed K) {M : ℝ} (_hM : 0 ≤ M)
    (hbd : ∀ z ∈ K, vecNormSq z.1 ≤ M ∧ vecNormSq z.2 ≤ M) : IsCompact K := by
  refine (isCompact_closedBall (0 : Vec d × Vec d) (Real.sqrt M)).of_isClosed_subset hclosed ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  have hvec : ∀ w : Vec d, vecNormSq w ≤ M → ‖w‖ ≤ Real.sqrt M := fun w hw => by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg M)]
    intro i
    have hi : (w i) ^ 2 ≤ M := by
      calc (w i) ^ 2 = w i * w i := sq (w i)
        _ ≤ ∑ j : Fin d, w j * w j :=
            Finset.single_le_sum (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)
        _ ≤ M := hw
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hi
  exact ⟨hvec z.1 (hbd z hz).1, hvec z.2 (hbd z hz).2⟩

private theorem vecNormSq_sub_eq (a b : Vec d) :
    vecNormSq (a - b) = vecNormSq a - 2 * vecDot a b + vecNormSq b := by
  simp only [vecNormSq, vecDot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

end

private def K1Set : Set (Vec d × Vec d) :=
  {z | vecNormSq z.1 = 1 ∧ vecNormSq (z.2 - z.1) ≤ (3 / 4 : ℝ) ^ 2}

private def KxwSet : Set (Vec d × Vec d) :=
  {q | vecNormSq q.1 = 1 ∧ 1 ≤ vecNormSq q.2 ∧ vecNormSq q.2 ≤ 4}

section
variable {d : ℕ}

private theorem exists_C0_on_K1 (hd : 1 ≤ d) {α σ : ℝ} (hα0 : 0 < α)
    (hσ_pos : 0 < σ) (hσ_sq : σ ^ 2 = (1 - α) / 8) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {R₀ Lam : ℝ}, 4 ≤ R₀ → 1 ≤ Lam → ∀ z ∈ K1Set d,
      1 ≤ opF (fun q => 1 + (Lam - 1) • Bmat R₀ q) (Hprof α C₀ σ R₀) z := by
  let e₀ : Vec d := basisVec ⟨0, hd⟩
  have he₀_norm : vecNormSq e₀ = 1 := by
    simp [e₀, vecNormSq, vecDot, basisVec, Pi.single_apply]
  have hK₁_ne : (K1Set d).Nonempty := ⟨(e₀, e₀), he₀_norm, by simp [vecNormSq, vecDot]; positivity⟩
  have hK₁_bd : ∀ z ∈ K1Set d, vecNormSq z.1 ≤ 4 ∧ vecNormSq z.2 ≤ 4 := fun z ⟨h1, h2⟩ => by
    have htri : vecNormSq z.2 ≤ 2 * vecNormSq (z.2 - z.1) + 2 * vecNormSq z.1 := by
      have hsub := vecNormSq_sub_eq z.2 z.1
      have hpos := vecNormSq_nonneg (z.2 - 2 • z.1)
      have h4 : vecNormSq (z.2 - 2 • z.1) =
          vecNormSq z.2 - 4 * vecDot z.2 z.1 + 4 * vecNormSq z.1 := by
        simp only [vecNormSq, vecDot, Pi.sub_apply, Pi.smul_apply,
          Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    exact ⟨by linarith, by nlinarith⟩
  have hK₁_comp : IsCompact (K1Set d) := isCompact_of_isClosed_vecNormSq_le
    ((isClosed_eq (contDiff_vecNormSq.continuous.comp continuous_fst) continuous_const).inter
      (isClosed_le (contDiff_vecNormSq.continuous.comp (continuous_snd.sub continuous_fst)) continuous_const))
    (by norm_num) hK₁_bd
  let Hrem : Vec d × Vec d → ℝ := fun q =>
    (vecNormSq q.1) ^ (α / 6) * (σ ^ 2 + vecNormSq (yCoord q.1 q.2 - eCoord q.1)) ^ (α / 2)
  have hHrem_cd : ContDiffOn ℝ 2 Hrem {q | q.1 ≠ 0} := by
    intro q hq
    have hq' : q.1 ≠ 0 := hq
    have hcd_y : ContDiffAt ℝ 2 (fun w : Vec d × Vec d => yCoord w.1 w.2) q :=
      (((contDiff_vecNormSq.comp contDiff_fst).of_le (by simp)).contDiffAt.rpow_const_of_ne
        (vecNormSq_pos_iff.2 hq').ne').smul contDiffAt_snd
    have hcd_e : ContDiffAt ℝ 2 (fun w : Vec d × Vec d => eCoord w.1) q :=
      (((contDiff_vecNormSq.comp contDiff_fst).of_le (by simp)).contDiffAt.rpow_const_of_ne
        (vecNormSq_pos_iff.2 hq').ne').smul contDiffAt_fst
    have hbase : ContDiffAt ℝ 2 (fun w : Vec d × Vec d =>
        σ ^ 2 + vecNormSq (yCoord w.1 w.2 - eCoord w.1)) q :=
      contDiffAt_const.add ((contDiff_vecNormSq.of_le (by simp)).contDiffAt.comp q (hcd_y.sub hcd_e))
    exact ((((contDiff_vecNormSq.comp contDiff_fst).of_le (by simp)).contDiffAt.rpow_const_of_ne
      (vecNormSq_pos_iff.2 hq').ne').mul (hbase.rpow_const_of_ne
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ_pos) (vecNormSq_nonneg _)).ne')).contDiffWithinAt
  let g₁ : Vec d × Vec d → ℝ := fun z =>
    transportF Hrem z - matrixContraction (1 : Mat d) (velHessF Hrem z)
  have hK₁_sub : K1Set d ⊆ {q : Vec d × Vec d | q.1 ≠ 0} := fun z hz =>
    vecNormSq_pos_iff.1 (by linarith [hz.1])
  have hg₁_cont : ContinuousOn g₁ (K1Set d) := by
    have hopen : IsOpen {q : Vec d × Vec d | q.1 ≠ 0} := isOpen_ne.preimage continuous_fst
    refine ((continuousOn_transportF hopen hHrem_cd).sub ?_).mono hK₁_sub
    have hsum : ContinuousOn (fun z => ∑ i : Fin d, velHessF Hrem z i i) {q | q.1 ≠ 0} :=
      continuousOn_finsetSum _ fun i _ => continuousOn_velHessF hopen hHrem_cd i i
    exact hsum.congr fun z _ => matrixContraction_one (velHessF Hrem z)
  obtain ⟨z₁, _, hz₁_min⟩ := hK₁_comp.exists_isMinOn hK₁_ne hg₁_cont
  set M₁ : ℝ := max 0 (-g₁ z₁)
  set C₀ : ℝ := max 0 (96 * (M₁ + 1) / (7 * α))
  have hC₀_nn : 0 ≤ C₀ := le_max_left _ _
  refine ⟨C₀, hC₀_nn, ?_⟩
  intro R₀ Lam hR₀ hLam z hz
  have hx_ne : z.1 ≠ 0 := hK₁_sub hz
  have h12lt : ((1 / 2 : ℝ) ^ 2) < ((3 / 4 : ℝ) ^ 2) := by norm_num
  have hRlt1 : R₀ ^ 2 < (2 * R₀) ^ 2 := by nlinarith
  have hRlt2 : R₀ ^ 2 < (3 / 2 * R₀) ^ 2 := by nlinarith
  have hy_eq : yCoord z.1 z.2 = z.2 := by simp [yCoord, hz.1]
  have he_eq : eCoord z.1 = z.1 := by simp [eCoord, hz.1]
  have hy_lt : vecNormSq (yCoord z.1 z.2) < R₀ ^ 2 := by
    rw [hy_eq]; have := (hK₁_bd z hz).2; nlinarith
  have hH_ev : Hprof α C₀ σ R₀ =ᶠ[nhds z] fun q => Hseed α C₀ σ q.1 q.2 := by
    have hopen1 : IsOpen {q : Vec d × Vec d | q.1 ≠ 0} := isOpen_ne.preimage continuous_fst
    have hcont_y : ContinuousAt (fun q : Vec d × Vec d => vecNormSq (yCoord q.1 q.2)) z := by
      have hcd_y : ContDiffAt ℝ 1 (fun q : Vec d × Vec d => yCoord q.1 q.2) z :=
        (((contDiff_vecNormSq.comp contDiff_fst).of_le (by simp)).contDiffAt.rpow_const_of_ne
          (vecNormSq_pos_iff.2 hx_ne).ne').smul contDiffAt_snd
      exact ((contDiff_vecNormSq.of_le (by simp)).contDiffAt.comp z hcd_y).continuousAt
    filter_upwards [hopen1.mem_nhds hx_ne, hcont_y.eventually (Iio_mem_nhds hy_lt)] with q hq1 hq2
    have hq1' : q.1 ≠ 0 := hq1
    simp [Hprof, hq1', ramp_eq_zero hRlt1 hq2.le]
  let Hbase : Vec d × Vec d → ℝ := fun q => (vecNormSq q.1) ^ (α / 6)
  have hHbase_cd : ContDiffAt ℝ 2 Hbase z :=
    ((contDiff_vecNormSq.comp contDiff_fst).of_le (by simp)).contDiffAt.rpow_const_of_ne
      (vecNormSq_pos_iff.2 hx_ne).ne'
  have hHrem_at : ContDiffAt ℝ 2 Hrem z :=
    hHrem_cd.contDiffAt ((isOpen_ne.preimage continuous_fst).mem_nhds hx_ne)
  have hseed_eq : (fun q => Hseed α C₀ σ q.1 q.2) = fun q => C₀ * Hbase q + Hrem q := by
    ext q; simp only [Hseed, Hbase, Hrem]; ring
  have htr : transportF (Hprof α C₀ σ R₀) z = C₀ * transportF Hbase z + transportF Hrem z := by
    rw [transportF_congr_of_eventuallyEq hH_ev, hseed_eq]
    have hd1 := hHbase_cd.differentiableAt (by simp)
    have hd2 := hHrem_at.differentiableAt (by simp)
    rw [transportF_eq_fderiv ((hd1.const_mul C₀).fun_add hd2), transportF_eq_fderiv hd1,
      transportF_eq_fderiv hd2]
    have h := ((hd1.hasFDerivAt.const_mul C₀).fun_add hd2.hasFDerivAt).fderiv
    rw [h]; simp
  have hhess : velHessF (Hprof α C₀ σ R₀) z = velHessF Hrem z := by
    rw [velHessF_congr_of_eventuallyEq hH_ev, hseed_eq]
    have hbase_const : ∀ v, Hbase (z.1, v) = Hbase z := fun _ => rfl
    ext i j; unfold velHessF
    have hg_eq : (fun v => classicalGradient (fun w => C₀ * Hbase (z.1, w) + Hrem (z.1, w)) v) =
        fun v => classicalGradient (fun w => Hrem (z.1, w)) v := by
      ext v k; simp only [hbase_const, classicalGradient]
      have h1 : fderiv ℝ (fun w => C₀ * Hbase z + Hrem (z.1, w)) v =
          fderiv ℝ (fun w => Hrem (z.1, w)) v := by
        simp [fderiv_const_add]
      rw [h1]
    rw [hg_eq]
  have hdot : 7 / 32 ≤ vecDot z.2 z.1 := by
    have hsub := vecNormSq_sub_eq z.2 z.1
    have hnn := vecNormSq_nonneg z.2
    linarith [hz.1, hz.2]
  have htr_base : 7 * α / 96 ≤ transportF Hbase z := by
    have h1 := transportF_vecNormSq_rpow (α := α) hx_ne z.2
    change _ = _ at h1
    rw [h1, hz.1, Real.one_rpow, mul_one]; nlinarith
  have htr_lap : 1 ≤ transportF (Hprof α C₀ σ R₀) z -
      matrixContraction (1 : Mat d) (velHessF (Hprof α C₀ σ R₀) z) := by
    rw [htr, hhess]
    have hg_ge : -M₁ ≤ g₁ z := by
      have hmin : g₁ z₁ ≤ g₁ z := hz₁_min hz
      have hM : -g₁ z₁ ≤ M₁ := le_max_right _ _
      linarith
    have hC_ge : 96 * (M₁ + 1) / (7 * α) ≤ C₀ := le_max_right _ _
    have hmul : M₁ + 1 ≤ C₀ * (7 * α / 96) := by
      have h7 : 0 < 7 * α := by linarith
      have hstep : (96 * (M₁ + 1) / (7 * α)) * (7 * α / 96) ≤ C₀ * (7 * α / 96) :=
        mul_le_mul_of_nonneg_right hC_ge (by positivity)
      have hsimp : (96 * (M₁ + 1) / (7 * α)) * (7 * α / 96) = M₁ + 1 := by
        field_simp [h7.ne']
      linarith
    have hCmul : C₀ * (7 * α / 96) ≤ C₀ * transportF Hbase z :=
      mul_le_mul_of_nonneg_left htr_base hC₀_nn
    dsimp only [g₁] at hg_ge; linarith
  have hB_le : matrixContraction (Bmat R₀ z) (velHessF (Hprof α C₀ σ R₀) z) ≤ 0 := by
    have hθ₂ : ramp (R₀ ^ 2) ((3 / 2 * R₀) ^ 2) (vecNormSq z.2) = 0 := by
      rw [← hy_eq]; exact ramp_eq_zero hRlt2 hy_lt.le
    have hB_eq : Bmat R₀ z =
        ramp ((1 / 2 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ 2) (vecNormSq (z.2 - z.1)) •
          rankOneMat (unitVec (z.2 - z.1)) := by
      unfold Bmat; simp only [hx_ne, ↓reduceIte, hy_eq, he_eq, hθ₂, sub_zero, one_mul, zero_smul, add_zero]
    rw [hB_eq, matrixContraction_smul_left, hhess]
    by_cases hsmall : vecNormSq (z.2 - z.1) ≤ (1 / 2 : ℝ) ^ 2
    · rw [ramp_eq_zero h12lt hsmall, zero_mul]
    · push Not at hsmall
      have hne : z.2 - z.1 ≠ 0 := vecNormSq_pos_iff.1 (by linarith [sq_nonneg (1 / 2 : ℝ)])
      have hrem_v : (fun w : Vec d => Hrem (z.1, w)) =
          fun w : Vec d => (σ ^ 2 + vecNormSq (w - z.1)) ^ (α / 2) := by
        ext w; simp [Hrem, yCoord, eCoord, hz.1]
      have hv_eq : velHessF Hrem z =
          velHessF (fun q : Vec d × Vec d => (σ ^ 2 + vecNormSq (q.2 - z.1)) ^ (α / 2)) z := by
        unfold velHessF; simp_rw [hrem_v]; rfl
      rw [hv_eq, contraction_rankOneMat_rpow_shift (sq_nonneg σ) z.1 z.2 z.1 hne]
      have hneg : σ ^ 2 - (1 - α) * vecNormSq (z.2 - z.1) ≤ 0 := by
        rw [hσ_sq]; nlinarith
      have hfac : 0 ≤ α * (σ ^ 2 + vecNormSq (z.2 - z.1)) ^ (α / 2 - 2) :=
        mul_nonneg hα0.le (Real.rpow_nonneg (add_nonneg (sq_nonneg σ) (vecNormSq_nonneg _)) _)
      exact mul_nonpos_of_nonneg_of_nonpos (ramp_nonneg _ _ _) (mul_nonpos_of_nonneg_of_nonpos hfac hneg)
  unfold opF
  rw [matrixContraction_add_left, matrixContraction_smul_left]
  nlinarith

private theorem exists_R0_on_Kxw {α C₀ σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hσ_pos : 0 < σ) :
    ∃ R₀ : ℝ, 4 ≤ R₀ ∧ ∀ x w : Vec d, (x, w) ∈ KxwSet d →
      matrixContraction (rankOneMat (unitVec (R₀ • w - x))) (velHessF (Hprof α C₀ σ R₀) (x, R₀ • w)) < 0 ∧
      matrixContraction (rankOneMat (unitVec (R₀ • w))) (velHessF (Hprof α C₀ σ R₀) (x, R₀ • w)) < 0 := by
  have hKxw_comp : IsCompact (KxwSet d) := isCompact_of_isClosed_vecNormSq_le
    ((isClosed_eq (contDiff_vecNormSq.continuous.comp continuous_fst) continuous_const).inter
      ((isClosed_le continuous_const (contDiff_vecNormSq.continuous.comp continuous_snd)).inter
        (isClosed_le (contDiff_vecNormSq.continuous.comp continuous_snd) continuous_const)))
    (by norm_num) (fun z ⟨h1, _, h2⟩ => ⟨by linarith, h2⟩)
  let ηFun : Vec d → ℝ := fun w => 1 - ramp 1 4 (vecNormSq w)
  let Fmain : ℝ × (Vec d × Vec d) → ℝ := fun p =>
    (1 - ramp 1 4 (vecNormSq p.2.2)) * (p.1 ^ 2 * σ ^ 2 + vecNormSq (p.2.2 - p.1 • p.2.1)) ^ (α / 2) +
      ramp 1 4 (vecNormSq p.2.2) * (vecNormSq p.2.2) ^ (α / 2)
  let Uopen : Set (ℝ × (Vec d × Vec d)) :=
    {p | 0 < vecNormSq p.2.2 ∧ 0 < vecNormSq (p.2.2 - p.1 • p.2.1)}
  have hUopen : IsOpen Uopen :=
    (isOpen_lt continuous_const (contDiff_vecNormSq.continuous.comp (continuous_snd.comp continuous_snd))).inter
      (isOpen_lt continuous_const (contDiff_vecNormSq.continuous.comp
        ((continuous_snd.comp continuous_snd).sub (continuous_fst.smul (continuous_fst.comp continuous_snd)))))
  have hUopen_mem : ∀ p : ℝ × (Vec d × Vec d), |p.1| ≤ 1 / 4 → p.2 ∈ KxwSet d → p ∈ Uopen := by
    rintro ⟨s, x, w⟩ hs ⟨hx, hw1, _⟩
    refine ⟨by linarith, ?_⟩
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) w x
    have hdot_sq : (vecDot w x) ^ 2 ≤ vecNormSq w * vecNormSq x := by
      simpa [vecDot, vecNormSq, sq] using hcs
    have hsub := vecNormSq_sub_eq w (s • x)
    have hsmul_dot : vecDot w (s • x) = s * vecDot w x := by
      simp [vecDot, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsub, hsmul_dot, vecNormSq_smul, hx, mul_one]
    have hs_ge : -(1 / 4 : ℝ) ≤ s := (abs_le.1 hs).1
    have hs_le : s ≤ 1 / 4 := (abs_le.1 hs).2
    have hwx_le : (vecDot w x) ^ 2 ≤ vecNormSq w := by nlinarith
    have h4 : 0 ≤ vecNormSq w - 2 * s * vecDot w x + s ^ 2 - 1 / 4 := by
      nlinarith [sq_nonneg (s * vecDot w x - 1 / 4 * vecNormSq w)]
    linarith
  have hFmain_cd : ContDiffOn ℝ 2 Fmain Uopen := by
    intro p hp
    have hbase : ContDiffAt ℝ 2 (fun q : ℝ × (Vec d × Vec d) =>
        q.1 ^ 2 * σ ^ 2 + vecNormSq (q.2.2 - q.1 • q.2.1)) p :=
      ((contDiffAt_fst.pow 2).mul contDiffAt_const).add
        ((contDiff_vecNormSq.of_le (by simp)).contDiffAt.comp p
          ((contDiffAt_snd.comp p contDiffAt_snd).sub (contDiffAt_fst.smul (contDiffAt_fst.comp p contDiffAt_snd))))
    have hη : ContDiffAt ℝ 2 (fun q : ℝ × (Vec d × Vec d) =>
        ramp 1 4 (vecNormSq q.2.2)) p :=
      ((contDiff_ramp 1 4).of_le (by simp)).contDiffAt.comp p
        ((contDiff_vecNormSq.of_le (by simp)).contDiffAt.comp p (contDiffAt_snd.comp p contDiffAt_snd))
    have hpow1 : ContDiffAt ℝ 2 (fun q : ℝ × (Vec d × Vec d) =>
        (q.1 ^ 2 * σ ^ 2 + vecNormSq (q.2.2 - q.1 • q.2.1)) ^ (α / 2)) p :=
      hbase.rpow_const_of_ne (p := α / 2)
        (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hp.2).ne'
    have hpow2 : ContDiffAt ℝ 2 (fun q : ℝ × (Vec d × Vec d) => (vecNormSq q.2.2) ^ (α / 2)) p :=
      ((contDiff_vecNormSq.of_le (by simp)).contDiffAt.comp p
        (contDiffAt_snd.comp p contDiffAt_snd)).rpow_const_of_ne hp.1.ne'
    exact (((contDiffAt_const.sub hη).mul hpow1).add (hη.mul hpow2)).contDiffWithinAt
  let hessW : ℝ × (Vec d × Vec d) → Mat d := fun p i j =>
    (max 0 p.1) ^ α * C₀ *
      fderiv ℝ (fun w => fderiv ℝ ηFun w (basisVec j)) p.2.2 (basisVec i) +
    fderiv ℝ (fun q : ℝ × (Vec d × Vec d) =>
      fderiv ℝ Fmain q (0, (0, basisVec j))) p (0, (0, basisVec i))
  let ψ : ℝ × (Vec d × Vec d) → ℝ := fun p =>
    max (matrixContraction (rankOneMat (unitVec (p.2.2 - p.1 • p.2.1))) (hessW p))
        (matrixContraction (rankOneMat (unitVec p.2.2)) (hessW p))
  have hψ_cont : ContinuousOn ψ Uopen := by
    have hhess_cont : ∀ i j : Fin d, ContinuousOn (fun p => hessW p i j) Uopen := fun i j => by
      have h1 : ContinuousOn (fun p : ℝ × (Vec d × Vec d) =>
          (max 0 p.1) ^ α * C₀ * fderiv ℝ (fun w => fderiv ℝ ηFun w (basisVec j)) p.2.2 (basisVec i)) Uopen := by
        have hcd_η : ContDiff ℝ 2 ηFun :=
          contDiff_const.sub (((contDiff_ramp 1 4).of_le (by simp)).comp (contDiff_vecNormSq.of_le (by simp)))
        have hfd2 : Continuous (fun w => fderiv ℝ (fun w' => fderiv ℝ ηFun w' (basisVec j)) w (basisVec i)) :=
          (((hcd_η.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiff_const).fderiv_right
            (m := (0 : ℕ∞)) (by norm_num)).continuous.clm_apply continuous_const
        exact (((continuous_const.max continuous_fst).rpow_const fun _ => Or.inr hα0.le).mul
          continuous_const).mul (hfd2.comp (continuous_snd.comp continuous_snd)) |>.continuousOn
      have h2 : ContinuousOn (fun p : ℝ × (Vec d × Vec d) =>
          fderiv ℝ (fun q => fderiv ℝ Fmain q (0, (0, basisVec j))) p (0, (0, basisVec i))) Uopen := by
        intro p hp
        have hcd := hFmain_cd.contDiffAt (hUopen.mem_nhds hp)
        have hfd1 : ContDiffAt ℝ 1 (fun q => fderiv ℝ Fmain q (0, (0, basisVec j))) p :=
          ((hcd.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const)
        exact (((hfd1.fderiv_right (m := (0 : ℕ∞)) (by norm_num)).continuousAt).clm_apply
          continuousAt_const).continuousWithinAt
      exact h1.add h2
    have hunit_cont : ∀ {f : ℝ × (Vec d × Vec d) → Vec d},
        Continuous f → (∀ p ∈ Uopen, 0 < vecNormSq (f p)) →
        ∀ i j, ContinuousOn (fun p => rankOneMat (unitVec (f p)) i j) Uopen := fun {f} hf hpos i j => by
      have hu : ContinuousOn (fun p => unitVec (f p)) Uopen := by
        intro p hp
        exact ((((contDiff_vecNormSq.continuous.comp hf).continuousAt.rpow_const
          (Or.inl (hpos p hp).ne')).smul hf.continuousAt)).continuousWithinAt
      exact ((continuous_apply i).comp_continuousOn hu).mul ((continuous_apply j).comp_continuousOn hu)
    have hc1 : ContinuousOn (fun p => matrixContraction (rankOneMat (unitVec (p.2.2 - p.1 • p.2.1))) (hessW p)) Uopen := by
      unfold matrixContraction
      exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        (hunit_cont ((continuous_snd.comp continuous_snd).sub (continuous_fst.smul (continuous_fst.comp continuous_snd)))
          (fun _ hp => hp.2) i j).mul (hhess_cont i j)
    have hc2 : ContinuousOn (fun p => matrixContraction (rankOneMat (unitVec p.2.2)) (hessW p)) Uopen := by
      unfold matrixContraction
      exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        (hunit_cont (continuous_snd.comp continuous_snd) (fun _ hp => hp.1) i j).mul (hhess_cont i j)
    exact hc1.sup hc2
  have hinj_clm : (ContinuousLinearMap.inr ℝ ℝ (Vec d × Vec d)).comp
        (ContinuousLinearMap.inr ℝ (Vec d) (Vec d)) =
      ContinuousLinearMap.prod (0 : Vec d →L[ℝ] ℝ)
        (ContinuousLinearMap.prod (0 : Vec d →L[ℝ] Vec d) (ContinuousLinearMap.id ℝ (Vec d))) := by
    ext v <;> simp
  have hψ_neg0 : ∀ q ∈ KxwSet d, ψ (0, q) < 0 := by
    intro ⟨x, w⟩ hq
    have hp : ((0 : ℝ), (x, w)) ∈ Uopen := hUopen_mem (0, (x, w)) (by norm_num) hq
    have hw_ne : w ≠ 0 := vecNormSq_pos_iff.1 hp.1
    have h0_hess : hessW (0, (x, w)) =
        velHessF (fun z : Vec d × Vec d => (vecNormSq z.2) ^ (α / 2)) (x, w) := by
      ext i j
      dsimp only [hessW]
      rw [max_self, Real.zero_rpow hα0.ne', zero_mul, zero_mul, zero_add]
      have hcd := hFmain_cd.contDiffAt (hUopen.mem_nhds hp)
      have hinj : ∀ v : Vec d, HasFDerivAt (fun w' : Vec d => ((0 : ℝ), (x, w')))
          ((ContinuousLinearMap.inr ℝ ℝ (Vec d × Vec d)).comp
            (ContinuousLinearMap.inr ℝ (Vec d) (Vec d))) v := fun v => by
        rw [hinj_clm]; exact (hasFDerivAt_const (0 : ℝ) v).prodMk ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
      have hslice_eq : (fun v : Vec d => Fmain (0, (x, v))) = fun v => (vecNormSq v) ^ (α / 2) := by
        ext v; simp [Fmain]; ring
      have hcd_out : ContDiffAt ℝ 2 (fun v : Vec d => (vecNormSq v) ^ (α / 2)) w :=
        ((contDiff_vecNormSq.of_le (by simp)).contDiffAt.rpow_const_of_ne hp.1.ne')
      have hcont_inj : ContinuousAt (fun v : Vec d => ((0 : ℝ), (x, v))) w :=
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
      have hev1 : (fun v : Vec d => fderiv ℝ Fmain (0, (x, v)) (0, (0, basisVec j))) =ᶠ[nhds w]
          fun v : Vec d => classicalGradient (fun w' => (vecNormSq w') ^ (α / 2)) v j := by
        filter_upwards [hcont_inj.tendsto.eventually (hcd.eventually (by simp))] with v hv
        have h := ((hv.differentiableAt (by simp)).hasFDerivAt.comp v (hinj v)).fderiv
        have h' : fderiv ℝ (Fmain ∘ fun w' => ((0 : ℝ), (x, w'))) v =
            fderiv ℝ (fun w' => (vecNormSq w') ^ (α / 2)) v := congrArg (fderiv ℝ · v) hslice_eq
        have heq := congrArg (fun L => L (basisVec j)) (h'.symm.trans h)
        simpa [classicalGradient] using heq.symm
      have hdiff1 : DifferentiableAt ℝ (fun q => fderiv ℝ Fmain q (0, (0, basisVec j))) (0, (x, w)) :=
        ((hcd.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
      have hL := congrArg (fun L => L (basisVec i)) (hdiff1.hasFDerivAt.comp w (hinj w)).fderiv
      have hcd_all : DifferentiableAt ℝ (fun v => classicalGradient (fun w' => (vecNormSq w') ^ (α / 2)) v) w :=
        differentiableAt_pi.2 fun k =>
          ((hcd_out.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
      have hproj := congrArg (fun L => L (basisVec i))
        ((ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp w hcd_all.hasFDerivAt).fderiv
      have hL' : fderiv ℝ (fun q => fderiv ℝ Fmain q (0, (0, basisVec j))) (0, (x, w)) (0, (0, basisVec i)) =
          fderiv ℝ (fun v => fderiv ℝ Fmain (0, (x, v)) (0, (0, basisVec j))) w (basisVec i) := by
        simpa [Function.comp_def] using hL.symm
      rw [hL', hev1.fderiv_eq (𝕜 := ℝ)]
      change (fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) j) ∘
        fun v => classicalGradient (fun w' => (vecNormSq w') ^ (α / 2)) v) w) (basisVec i) = _
      rw [hproj]; rfl
    dsimp only [ψ]
    rw [zero_smul, sub_zero, max_self, h0_hess]
    have hrad := contraction_rankOneMat_rpow_shift (α := α) (c := 0) le_rfl x w 0 (by simpa using hw_ne)
    simp only [sub_zero, zero_add, zero_sub] at hrad
    rw [hrad]
    have hpos_rpow : 0 < (vecNormSq w) ^ (α / 2 - 2) := Real.rpow_pos_of_pos hp.1 _
    nlinarith [mul_pos hα0 hpos_rpow, mul_pos (show 0 < 1 - α by linarith) hp.1]
  have hV_open : IsOpen (Uopen ∩ ψ ⁻¹' Iio 0) :=
    hψ_cont.isOpen_inter_preimage hUopen isOpen_Iio
  have htube : ({(0 : ℝ)} : Set ℝ) ×ˢ KxwSet d ⊆ Uopen ∩ ψ ⁻¹' Iio 0 := by
    rintro ⟨s, q⟩ ⟨hs, hq⟩
    rw [Set.mem_singleton_iff] at hs; subst hs
    exact ⟨hUopen_mem (0, q) (by norm_num) hq, hψ_neg0 q hq⟩
  obtain ⟨U_s, _, hU_s_open, _, h0_mem, hKxw_sub, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hKxw_comp hV_open htube
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.1 hU_s_open 0 (h0_mem rfl)
  set s₀ : ℝ := min (1 / 4) (δ / 2)
  have hs₀_pos : 0 < s₀ := lt_min (by norm_num) (half_pos hδ_pos)
  have hs₀_le : s₀ ≤ 1 / 4 := min_le_left _ _
  have hs₀_mem : s₀ ∈ U_s := hball_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]
    linarith [min_le_right (1 / 4 : ℝ) (δ / 2)])
  set R₀ : ℝ := s₀⁻¹
  have hR₀_ge4 : 4 ≤ R₀ := by
    rw [show (4 : ℝ) = (1 / 4 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ hs₀_pos hs₀_le
  have hR₀_pos : 0 < R₀ := by linarith
  refine ⟨R₀, hR₀_ge4, ?_⟩
  intro x w hqw
  have hmem_V : (s₀, (x, w)) ∈ Uopen ∩ ψ ⁻¹' Iio 0 := hprod_sub ⟨hs₀_mem, hKxw_sub hqw⟩
  have hψ_lt : ψ (s₀, (x, w)) < 0 := hmem_V.2
  have hx_ne : x ≠ 0 := vecNormSq_pos_iff.1 (by linarith [hqw.1])
  have hrel : (fun v : Vec d => Hprof α C₀ σ R₀ (x, R₀ • v)) =
      fun v => R₀ ^ α * (s₀ ^ α * C₀ * ηFun v + Fmain (s₀, (x, v))) := by
    ext v
    have hy_eq : yCoord x (R₀ • v) = R₀ • v := by simp [yCoord, hqw.1]
    have he_eq : eCoord x = x := by simp [eCoord, hqw.1]
    have hramp_eq : ramp (R₀ ^ 2) ((2 * R₀) ^ 2) (vecNormSq (R₀ • v)) =
        ramp 1 4 (vecNormSq v) := by
      simp only [ramp, vecNormSq_smul]
      congr 1
      have hR2 : R₀ ^ 2 ≠ 0 := (pow_pos hR₀_pos 2).ne'
      field_simp [hR2]; ring
    have hRs : R₀ ^ α * s₀ ^ α = 1 := by
      rw [← Real.mul_rpow hR₀_pos.le hs₀_pos.le, inv_mul_cancel₀ hs₀_pos.ne', Real.one_rpow]
    have hnorm_v : (vecNormSq (R₀ • v)) ^ (α / 2) = R₀ ^ α * (vecNormSq v) ^ (α / 2) := by
      rw [vecNormSq_smul, Real.mul_rpow (sq_nonneg R₀) (vecNormSq_nonneg v),
        ← Real.rpow_natCast, ← Real.rpow_mul hR₀_pos.le]; ring_nf
    have hnorm_vx : (σ ^ 2 + vecNormSq (R₀ • v - x)) ^ (α / 2) =
        R₀ ^ α * (s₀ ^ 2 * σ ^ 2 + vecNormSq (v - s₀ • x)) ^ (α / 2) := by
      have h1 : σ ^ 2 + vecNormSq (R₀ • v - x) =
          R₀ ^ 2 * (s₀ ^ 2 * σ ^ 2 + vecNormSq (v - s₀ • x)) := by
        have h2 : R₀ • v - x = R₀ • (v - s₀ • x) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hs₀_pos.ne', one_smul]
        rw [h2, vecNormSq_smul, mul_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs₀_pos.ne', one_pow, one_mul]
      rw [h1, Real.mul_rpow (sq_nonneg R₀) (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (vecNormSq_nonneg _)),
        ← Real.rpow_natCast, ← Real.rpow_mul hR₀_pos.le]; ring_nf
    unfold Hprof
    simp only [hx_ne, ↓reduceIte, hy_eq, he_eq, hramp_eq, Hseed, hqw.1, Real.one_rpow, one_mul,
      hnorm_v, hnorm_vx, ηFun, Fmain]
    calc (1 - ramp 1 4 (vecNormSq v)) * (C₀ + R₀ ^ α * (s₀ ^ 2 * σ ^ 2 + vecNormSq (v - s₀ • x)) ^ (α / 2)) +
          ramp 1 4 (vecNormSq v) * (R₀ ^ α * vecNormSq v ^ (α / 2))
        = (1 - ramp 1 4 (vecNormSq v)) * (R₀ ^ α * s₀ ^ α * C₀ +
            R₀ ^ α * (s₀ ^ 2 * σ ^ 2 + vecNormSq (v - s₀ • x)) ^ (α / 2)) +
          ramp 1 4 (vecNormSq v) * (R₀ ^ α * vecNormSq v ^ (α / 2)) := by rw [hRs, one_mul]
      _ = _ := by ring
  have hhess_rel : velHessF (Hprof α C₀ σ R₀) (x, R₀ • w) = R₀ ^ (α - 2) • hessW (s₀, (x, w)) := by
    have hcd_H : ContDiffAt ℝ 2 (fun v : Vec d => Hprof α C₀ σ R₀ (x, v)) (R₀ • w) :=
      ((contDiffOn_Hprof hσ_pos hR₀_pos).of_le (by simp)).contDiffAt
        (isOpen_ne.mem_nhds (fun h => hx_ne (congrArg Prod.fst h))) |>.comp (R₀ • w)
        (contDiffAt_const.prodMk contDiffAt_id)
    have hcd_η : ContDiff ℝ 2 ηFun :=
      contDiff_const.sub (((contDiff_ramp 1 4).of_le (by simp)).comp (contDiff_vecNormSq.of_le (by simp)))
    have hcd_F : ContDiffAt ℝ 2 Fmain (s₀, (x, w)) :=
      hFmain_cd.contDiffAt (hUopen.mem_nhds hmem_V.1)
    have hinj : ∀ v : Vec d, HasFDerivAt (fun w' : Vec d => (s₀, (x, w')))
        ((ContinuousLinearMap.inr ℝ ℝ (Vec d × Vec d)).comp
          (ContinuousLinearMap.inr ℝ (Vec d) (Vec d))) v := fun v => by
      rw [hinj_clm]; exact (hasFDerivAt_const s₀ v).prodMk ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    let Slin : Vec d →L[ℝ] Vec d := R₀ • ContinuousLinearMap.id ℝ (Vec d)
    have hSlin : ∀ v, Slin v = R₀ • v := fun _ => rfl
    have hcd_all_H : DifferentiableAt ℝ (fun v => classicalGradient (fun w' => Hprof α C₀ σ R₀ (x, w')) v) (R₀ • w) :=
      differentiableAt_pi.2 fun k =>
        ((hcd_H.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have hproj_H : velHessF (Hprof α C₀ σ R₀) (x, R₀ • w) i j =
        fderiv ℝ (fun v => fderiv ℝ (fun w' => Hprof α C₀ σ R₀ (x, w')) v (basisVec j)) (R₀ • w) (basisVec i) := by
      have hp := (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp (R₀ • w) hcd_all_H.hasFDerivAt
      exact (congrArg (fun L => L (basisVec i)) hp.fderiv).symm
    rw [hproj_H]
    have h1 : ((fun v => fderiv ℝ (fun w' => Hprof α C₀ σ R₀ (x, w')) v (basisVec j)) ∘ Slin) =ᶠ[nhds w]
        fun v : Vec d => R₀ ^ (α - 1) *
          (s₀ ^ α * C₀ * fderiv ℝ ηFun v (basisVec j) +
           fderiv ℝ Fmain (s₀, (x, v)) (0, (0, basisVec j))) := by
      have hcontS : ContinuousAt Slin w := Slin.continuous.continuousAt
      have hcontI : ContinuousAt (fun v : Vec d => (s₀, (x, v))) w :=
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
      filter_upwards [hcontS.tendsto.eventually (hcd_H.eventually (by simp)),
        hcontI.tendsto.eventually (hcd_F.eventually (by simp))] with v hvH hvF
      have hL := ((hvH.differentiableAt (by simp)).hasFDerivAt.comp v Slin.hasFDerivAt).fderiv
      have hF_d := (hvF.differentiableAt (by simp)).hasFDerivAt.comp v (hinj v)
      have hR := (((hcd_η.differentiable (by norm_num) v).hasFDerivAt.const_mul (s₀ ^ α * C₀)).fun_add
        hF_d).const_mul (R₀ ^ α) |>.fderiv
      have heq := congrArg (fun L => L (basisVec j))
        (hL.symm.trans ((congrArg (fderiv ℝ · v) hrel).trans hR))
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul, hSlin, ContinuousLinearMap.inr_apply] at heq
      rw [map_smul, smul_eq_mul] at heq
      have hpow : R₀ ^ (α - 1) * R₀ = R₀ ^ α := rpow_sub_one_mul hR₀_pos
      apply mul_left_cancel₀ hR₀_pos.ne'
      calc R₀ * fderiv ℝ (fun w' => Hprof α C₀ σ R₀ (x, w')) (R₀ • v) (basisVec j)
          = R₀ ^ α * (s₀ ^ α * C₀ * fderiv ℝ ηFun v (basisVec j) +
              fderiv ℝ Fmain (s₀, (x, v)) (0, (0, basisVec j))) := heq
        _ = R₀ * (R₀ ^ (α - 1) * (s₀ ^ α * C₀ * fderiv ℝ ηFun v (basisVec j) +
              fderiv ℝ Fmain (s₀, (x, v)) (0, (0, basisVec j)))) := by
            rw [← mul_assoc, mul_comm R₀, hpow]
    have hdiff_H1 : DifferentiableAt ℝ (fun v => fderiv ℝ (fun w' => Hprof α C₀ σ R₀ (x, w')) v (basisVec j)) (Slin w) :=
      ((hcd_H.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have hdiff_η1 : DifferentiableAt ℝ (fun v => fderiv ℝ ηFun v (basisVec j)) w :=
      ((hcd_η.contDiffAt.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have hdiff_F1 : DifferentiableAt ℝ (fun q => fderiv ℝ Fmain q (0, (0, basisVec j))) (s₀, (x, w)) :=
      ((hcd_F.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have hL2 := (hdiff_H1.hasFDerivAt.comp w Slin.hasFDerivAt).fderiv
    have hR2 := (((hdiff_η1.hasFDerivAt.const_mul (s₀ ^ α * C₀)).fun_add
      (hdiff_F1.hasFDerivAt.comp w (hinj w))).const_mul (R₀ ^ (α - 1))).fderiv
    have heq2 := congrArg (fun L => L (basisVec i)) (hL2.symm.trans ((h1.fderiv_eq (𝕜 := ℝ)).trans hR2))
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul, hSlin,
      ContinuousLinearMap.inr_apply] at heq2
    rw [map_smul, smul_eq_mul] at heq2
    have hpow : R₀ ^ (α - 2) * R₀ = R₀ ^ (α - 1) := by
      simpa [show α - 1 - 1 = α - 2 by ring] using rpow_sub_one_mul (a := α - 1) hR₀_pos
    dsimp only [hessW]
    rw [max_eq_right hs₀_pos.le]
    apply mul_left_cancel₀ hR₀_pos.ne'
    calc R₀ * fderiv ℝ (fun v => fderiv ℝ (fun w' => Hprof α C₀ σ R₀ (x, w')) v (basisVec j)) (R₀ • w) (basisVec i)
        = R₀ ^ (α - 1) * (s₀ ^ α * C₀ * fderiv ℝ (fun v => fderiv ℝ ηFun v (basisVec j)) w (basisVec i) +
            fderiv ℝ (fun q => fderiv ℝ Fmain q (0, (0, basisVec j))) (s₀, (x, w)) (0, (0, basisVec i))) := heq2
      _ = R₀ * (R₀ ^ (α - 2) * _) := by rw [← mul_assoc, mul_comm R₀, hpow]
  have hu_scale : ∀ u : Vec d, unitVec (R₀ • u) = unitVec u := fun u => by
    simp only [unitVec, vecNormSq_smul, Real.mul_rpow (sq_nonneg R₀) (vecNormSq_nonneg _), smul_smul]
    have h1 : (R₀ ^ 2) ^ (-(1 / 2 : ℝ)) * R₀ = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR₀_pos.le]; norm_num; rw [Real.rpow_neg_one, inv_mul_cancel₀ hR₀_pos.ne']
    rw [mul_assoc, mul_comm ((vecNormSq u) ^ (-(1 / 2 : ℝ))) R₀, ← mul_assoc, h1, one_mul]
  have hu1 : unitVec (R₀ • w - x) = unitVec (w - s₀ • x) := by
    have h2 : R₀ • w - x = R₀ • (w - s₀ • x) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hs₀_pos.ne', one_smul]
    rw [h2, hu_scale]
  have hRpow : 0 < R₀ ^ (α - 2) := Real.rpow_pos_of_pos hR₀_pos _
  rw [hhess_rel, hu1, hu_scale, matrixContraction_smul_right, matrixContraction_smul_right]
  exact ⟨mul_neg_of_pos_of_neg hRpow (lt_of_le_of_lt (le_max_left _ _) hψ_lt),
    mul_neg_of_pos_of_neg hRpow (lt_of_le_of_lt (le_max_right _ _) hψ_lt)⟩

private theorem exists_profile_params (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C₀ σ R₀ Lam c_min κ : ℝ,
      0 ≤ C₀ ∧ 0 < σ ∧ 4 ≤ R₀ ∧ 1 ≤ Lam ∧ 0 < c_min ∧ 0 < κ ∧
      (∀ z : Vec d × Vec d, z ≠ 0 →
        c_min * (rho z) ^ α ≤ Hprof α C₀ σ R₀ z ∧
        κ * (rho z) ^ (α - 2) ≤ opF (fun q => 1 + (Lam - 1) • Bmat R₀ q) (Hprof α C₀ σ R₀) z) := by
  set σ : ℝ := Real.sqrt ((1 - α) / 8) with hσ_def
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 (by linarith)
  have hσ_sq : σ ^ 2 = (1 - α) / 8 := Real.sq_sqrt (by linarith)
  let e₀ : Vec d := basisVec ⟨0, hd⟩
  have he₀_norm : vecNormSq e₀ = 1 := by
    simp [e₀, vecNormSq, vecDot, basisVec, Pi.single_apply]
  obtain ⟨C₀, hC₀_nn, hStepA⟩ := exists_C0_on_K1 hd hα0 hσ_pos hσ_sq
  obtain ⟨R₀, hR₀_ge4, hStepB⟩ := exists_R0_on_Kxw (d := d) (C₀ := C₀) hα0 hα1 hσ_pos
  have hR₀_pos : 0 < R₀ := by linarith
  set s₀ : ℝ := R₀⁻¹
  have hs₀_pos : 0 < s₀ := inv_pos.2 hR₀_pos
  have hK₁_sub : K1Set d ⊆ {q : Vec d × Vec d | q.1 ≠ 0} := fun z hz =>
    vecNormSq_pos_iff.1 (by linarith [hz.1])
  -- Step C: Choose Lam ≥ 1 on compact S₂ ⊆ S = {rho6 z = 1}
  let S : Set (Vec d × Vec d) := {z | rho6 z = 1}
  have hS_ne : S.Nonempty := ⟨(e₀, 0), by
    show vecNormSq e₀ + (vecNormSq (0 : Vec d)) ^ 3 = 1
    rw [he₀_norm]; simp [vecNormSq, vecDot]⟩
  have hS_sub : S ⊆ ({0}ᶜ : Set (Vec d × Vec d)) := fun z hz => by
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact rho6_pos_iff.1 (by linarith [show rho6 z = 1 from hz])
  have hS_comp : IsCompact S := isCompact_of_isClosed_vecNormSq_le
    (isClosed_eq contDiff_rho6.continuous continuous_const) zero_le_one fun z hz => by
      have hz' : vecNormSq z.1 + (vecNormSq z.2) ^ 3 = 1 := hz
      have h1 : vecNormSq z.1 ≤ 1 := by
        have := pow_nonneg (vecNormSq_nonneg z.2) 3; linarith
      have h2 : (vecNormSq z.2) ^ 3 ≤ 1 := by
        have := vecNormSq_nonneg z.1; linarith
      have h2' : vecNormSq z.2 ≤ 1 := by
        by_contra hlt; push Not at hlt
        have : (1 : ℝ) ^ 3 < (vecNormSq z.2) ^ 3 := pow_lt_pow_left₀ hlt zero_le_one (by norm_num)
        linarith
      exact ⟨h1, h2'⟩
  let Usmall : Set (Vec d × Vec d) :=
    {z | z.1 ≠ 0 ∧ vecNormSq (yCoord z.1 z.2 - eCoord z.1) < (3 / 4 : ℝ) ^ 2}
  have hUsmall_open : IsOpen Usmall := by
    refine isOpen_iff_mem_nhds.2 fun z ⟨hx, hlt⟩ => ?_
    have hcd_y : ContDiffAt ℝ 1 (fun q : Vec d × Vec d => yCoord q.1 q.2) z :=
      (((contDiff_vecNormSq.comp contDiff_fst).of_le (by simp)).contDiffAt.rpow_const_of_ne
        (vecNormSq_pos_iff.2 hx).ne').smul contDiffAt_snd
    have hcd_e : ContDiffAt ℝ 1 (fun q : Vec d × Vec d => eCoord q.1) z :=
      (((contDiff_vecNormSq.comp contDiff_fst).of_le (by simp)).contDiffAt.rpow_const_of_ne
        (vecNormSq_pos_iff.2 hx).ne').smul contDiffAt_fst
    have hcont : ContinuousAt (fun q : Vec d × Vec d => vecNormSq (yCoord q.1 q.2 - eCoord q.1)) z :=
      ((contDiff_vecNormSq.of_le (by simp)).contDiffAt.comp z (hcd_y.sub hcd_e)).continuousAt
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hx, hcont.eventually (Iio_mem_nhds hlt)] with q hq1 hq2
    exact ⟨hq1, hq2⟩
  let S₂ : Set (Vec d × Vec d) := S \ Usmall
  have hS₂_comp : IsCompact S₂ := hS_comp.diff hUsmall_open
  have hS₂_ne : S₂.Nonempty := ⟨(0, e₀), by
    refine ⟨?_, fun h => h.1 rfl⟩
    show vecNormSq (0 : Vec d) + (vecNormSq e₀) ^ 3 = 1
    rw [he₀_norm]; simp [vecNormSq, vecDot]⟩
  -- For every z ∈ S₂, Bmat R₀ z : velHessF Hprof z < 0
  have hB_neg_S₂ : ∀ z ∈ S₂, matrixContraction (Bmat R₀ z) (velHessF (Hprof α C₀ σ R₀) z) < 0 := by
    intro z ⟨hzS, hzNot⟩
    have hz_ne : z ≠ 0 := hS_sub hzS
    have hRlt1 : R₀ ^ 2 < (2 * R₀) ^ 2 := by nlinarith
    have hRlt2 : R₀ ^ 2 < (3 / 2 * R₀) ^ 2 := by nlinarith
    have h12lt : ((1 / 2 : ℝ) ^ 2) < ((3 / 4 : ℝ) ^ 2) := by norm_num
    by_cases hx : z.1 = 0
    · have hv : z.2 ≠ 0 := fun hv => hz_ne (Prod.ext hx hv)
      have hev : Hprof α C₀ σ R₀ =ᶠ[nhds z] fun q => (vecNormSq q.2) ^ (α / 2) := by
        have hopen_v : IsOpen {q : Vec d × Vec d | (2 * R₀) ^ 6 * vecNormSq q.1 < (vecNormSq q.2) ^ 3} :=
          isOpen_lt (continuous_const.mul (contDiff_vecNormSq.continuous.comp continuous_fst))
            ((contDiff_vecNormSq.continuous.comp continuous_snd).pow 3)
        have hmem : (2 * R₀) ^ 6 * vecNormSq z.1 < (vecNormSq z.2) ^ 3 := by
          have hvpos : 0 < (vecNormSq z.2) ^ 3 := pow_pos (vecNormSq_pos_iff.2 hv) 3
          have hx0 : vecNormSq z.1 = 0 := by rw [hx]; simp [vecNormSq, vecDot]
          rw [hx0, mul_zero]; exact hvpos
        filter_upwards [hopen_v.mem_nhds hmem] with q hq
        unfold Hprof; split_ifs with hq1
        · rfl
        · have hyge : (2 * R₀) ^ 2 ≤ vecNormSq (yCoord q.1 q.2) := by
            rw [vecNormSq_yCoord]
            have hxp := vecNormSq_pos_iff.2 hq1
            have h1 : ((2 * R₀) ^ 2) ^ 3 ≤ (vecNormSq q.2 * (vecNormSq q.1) ^ (-(1 / 3 : ℝ))) ^ 3 := by
              rw [mul_pow (vecNormSq q.2), ← Real.rpow_natCast ((vecNormSq q.1) ^ (-(1 / 3 : ℝ))),
                ← Real.rpow_mul hxp.le]
              have hneg : (-(1 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -1 := by norm_num
              rw [hneg, Real.rpow_neg_one, le_mul_inv_iff₀ hxp]
              linarith [show ((2 * R₀) ^ 2) ^ 3 = (2 * R₀) ^ 6 by ring]
            exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (vecNormSq_nonneg _) (Real.rpow_nonneg hxp.le _)) h1
          simp [ramp_eq_one hRlt1 hyge]
      rw [velHessF_congr_of_eventuallyEq hev]
      have hBeq : Bmat R₀ z = rankOneMat (unitVec z.2) := by simp [Bmat, hx, hv]
      rw [hBeq]
      have hrad := contraction_rankOneMat_rpow_shift (α := α) (c := 0) le_rfl z.1 z.2 0 (by simpa using hv)
      simp only [sub_zero, zero_add, zero_sub] at hrad
      rw [hrad]
      have hvp := vecNormSq_pos_iff.2 hv
      have hpos_rpow : 0 < (vecNormSq z.2) ^ (α / 2 - 2) := Real.rpow_pos_of_pos hvp _
      nlinarith [mul_pos hα0 hpos_rpow, mul_pos (show 0 < 1 - α by linarith) hvp]
    · have hye_ge : (3 / 4 : ℝ) ^ 2 ≤ vecNormSq (yCoord z.1 z.2 - eCoord z.1) := by
        by_contra hlt; push Not at hlt; exact hzNot ⟨hx, hlt⟩
      -- Rescale z by r = (|z.1|²)^(-1/6) so z' = (eCoord z.1, yCoord z.1 z.2) has |z'.1|² = 1
      set r : ℝ := (vecNormSq z.1) ^ (1 / 6 : ℝ)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (vecNormSq_pos_iff.2 hx) _
      let z' : Vec d × Vec d := (eCoord z.1, yCoord z.1 z.2)
      have hz_eq : z = (r ^ 3 • z'.1, r • z'.2) := by
        have hxp := vecNormSq_pos_iff.2 hx
        ext i
        · simp only [z', eCoord, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
          have h1 : r ^ 3 * (vecNormSq z.1) ^ (-(1 / 2 : ℝ)) = 1 := by
            rw [← Real.rpow_natCast r 3, ← Real.rpow_mul hxp.le, ← Real.rpow_add hxp]; norm_num
          rw [h1, one_mul]
        · simp only [z', yCoord, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
          have h1 : r * (vecNormSq z.1) ^ (-(1 / 6 : ℝ)) = 1 := by
            rw [← Real.rpow_add hxp]; norm_num
          rw [h1, one_mul]
      have hz'_ne : z' ≠ 0 := fun h => hx (by
        have := congrArg Prod.fst hz_eq; rw [h] at this; simpa using this)
      have hcd_z : ContDiffAt ℝ 2 (Hprof α C₀ σ R₀) (r ^ 3 • z'.1, r • z'.2) := by
        rw [← hz_eq]; exact ((contDiffOn_Hprof hσ_pos hR₀_pos).of_le (by simp)).contDiffAt (isOpen_ne.mem_nhds hz_ne)
      have hcd_z' : ContDiffAt ℝ 2 (Hprof α C₀ σ R₀) z' :=
        ((contDiffOn_Hprof hσ_pos hR₀_pos).of_le (by simp)).contDiffAt (isOpen_ne.mem_nhds hz'_ne)
      have hsc_H : velHessF (Hprof α C₀ σ R₀) z = r ^ (α - 2) • velHessF (Hprof α C₀ σ R₀) z' := by
        conv_lhs => rw [hz_eq]
        exact velHessF_scale hr_pos hcd_z hcd_z' (Filter.Eventually.of_forall fun q => Hprof_scale hr_pos q)
      have hsc_B : Bmat R₀ z = Bmat R₀ z' := by conv_lhs => rw [hz_eq]; exact Bmat_scale hr_pos z'
      rw [hsc_B, hsc_H, matrixContraction_smul_right]
      refine mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hr_pos _) ?_
      have he_norm : vecNormSq z'.1 = 1 := vecNormSq_eCoord hx
      have hz'1_ne : z'.1 ≠ 0 := vecNormSq_pos_iff.1 (by linarith)
      have hyz' : yCoord z'.1 z'.2 = z'.2 := by simp [yCoord, he_norm]
      have hez' : eCoord z'.1 = z'.1 := by simp [eCoord, he_norm]
      have hθ₁_eq : ramp ((1 / 2 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ 2) (vecNormSq (z'.2 - z'.1)) = 1 :=
        ramp_eq_one h12lt hye_ge
      by_cases hbig : (2 * R₀) ^ 2 < vecNormSq z'.2
      · -- Case 2: |y|² > (2 R₀)²
        have hv' : z'.2 ≠ 0 := vecNormSq_pos_iff.1 (by nlinarith)
        have hcd_y : ContDiffAt ℝ 1 (fun q : Vec d × Vec d => yCoord q.1 q.2) z' :=
          (((contDiff_vecNormSq.comp contDiff_fst).of_le (by simp)).contDiffAt.rpow_const_of_ne
            (vecNormSq_pos_iff.2 hz'1_ne).ne').smul contDiffAt_snd
        have hcont_y : ContinuousAt (fun q : Vec d × Vec d => vecNormSq (yCoord q.1 q.2)) z' :=
          ((contDiff_vecNormSq.of_le (by simp)).contDiffAt.comp z' hcd_y).continuousAt
        have hev : Hprof α C₀ σ R₀ =ᶠ[nhds z'] fun q => (vecNormSq q.2) ^ (α / 2) := by
          filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hz'1_ne,
            hcont_y.eventually (Ioi_mem_nhds (by dsimp only; rwa [hyz']))] with q hq1 hq2
          have hq1' : q.1 ≠ 0 := hq1
          simp [Hprof, hq1', ramp_eq_one hRlt1 hq2.le]
        have hθ₂ : ramp (R₀ ^ 2) ((3 / 2 * R₀) ^ 2) (vecNormSq z'.2) = 1 :=
          ramp_eq_one hRlt2 (by nlinarith)
        have hBeq : Bmat R₀ z' = rankOneMat (unitVec z'.2) := by
          unfold Bmat; simp only [hz'1_ne, ↓reduceIte, hyz', hez', hθ₂, sub_self, zero_mul, zero_smul, zero_add, one_smul]
        rw [hBeq, velHessF_congr_of_eventuallyEq hev]
        have hrad := contraction_rankOneMat_rpow_shift (α := α) (c := 0) le_rfl z'.1 z'.2 0 (by simpa using hv')
        simp only [sub_zero, zero_add, zero_sub] at hrad
        rw [hrad]
        have hvp := vecNormSq_pos_iff.2 hv'
        have hpos_rpow : 0 < (vecNormSq z'.2) ^ (α / 2 - 2) := Real.rpow_pos_of_pos hvp _
        nlinarith [mul_pos hα0 hpos_rpow, mul_pos (show 0 < 1 - α by linarith) hvp]
      · push Not at hbig
        by_cases hmid : R₀ ^ 2 ≤ vecNormSq z'.2
        · -- Case 3: R₀² ≤ |y|² ≤ (2 R₀)² -> apply hStepB with w = s₀ • z'.2
          let w : Vec d := s₀ • z'.2
          have hRw : R₀ • w = z'.2 := by simp [w, s₀, smul_smul, mul_inv_cancel₀ hR₀_pos.ne']
          have hw_norm : vecNormSq w = s₀ ^ 2 * vecNormSq z'.2 := vecNormSq_smul s₀ z'.2
          have hmem_K : (z'.1, w) ∈ KxwSet d := by
            refine ⟨he_norm, ?_, ?_⟩
            · rw [hw_norm]
              have h1 : s₀ ^ 2 * R₀ ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hR₀_pos.ne', one_pow]
              nlinarith [sq_pos_of_pos hs₀_pos]
            · rw [hw_norm]
              have h1 : s₀ ^ 2 * (2 * R₀) ^ 2 = 4 := by
                calc s₀ ^ 2 * (2 * R₀) ^ 2 = 4 * (s₀ * R₀) ^ 2 := by ring
                  _ = 4 := by rw [inv_mul_cancel₀ hR₀_pos.ne']; ring
              nlinarith [sq_pos_of_pos hs₀_pos]
          have ⟨hB1, hB2⟩ := hStepB z'.1 w hmem_K
          rw [hRw] at hB1 hB2
          change matrixContraction (rankOneMat (unitVec (z'.2 - z'.1))) (velHessF (Hprof α C₀ σ R₀) z') < 0 at hB1
          change matrixContraction (rankOneMat (unitVec z'.2)) (velHessF (Hprof α C₀ σ R₀) z') < 0 at hB2
          set θ₂ := ramp (R₀ ^ 2) ((3 / 2 * R₀) ^ 2) (vecNormSq z'.2)
          have hθ₂0 : 0 ≤ θ₂ := ramp_nonneg _ _ _
          have hθ₂1 : θ₂ ≤ 1 := ramp_le_one _ _ _
          have hBeq : Bmat R₀ z' = (1 - θ₂) • rankOneMat (unitVec (z'.2 - z'.1)) + θ₂ • rankOneMat (unitVec z'.2) := by
            unfold Bmat; simp only [hz'1_ne, ↓reduceIte, hyz', hez', hθ₁_eq, mul_one]; rfl
          rw [hBeq, matrixContraction_add_left, matrixContraction_smul_left, matrixContraction_smul_left]
          by_cases hθ : θ₂ = 0
          · rw [hθ]; linarith
          · have hθpos : 0 < θ₂ := lt_of_le_of_ne hθ₂0 (Ne.symm hθ)
            linarith [mul_neg_of_pos_of_neg hθpos hB2, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hθ₂1) hB1.le]
        · -- Case 4: |y|² < R₀² -> Hprof = Hseed near z', Bmat = u₁ ⊗ u₁
          push Not at hmid
          have hcd_y : ContDiffAt ℝ 1 (fun q : Vec d × Vec d => yCoord q.1 q.2) z' :=
            (((contDiff_vecNormSq.comp contDiff_fst).of_le (by simp)).contDiffAt.rpow_const_of_ne
              (vecNormSq_pos_iff.2 hz'1_ne).ne').smul contDiffAt_snd
          have hcont_y : ContinuousAt (fun q : Vec d × Vec d => vecNormSq (yCoord q.1 q.2)) z' :=
            ((contDiff_vecNormSq.of_le (by simp)).contDiffAt.comp z' hcd_y).continuousAt
          have hev : Hprof α C₀ σ R₀ =ᶠ[nhds z'] fun q => Hseed α C₀ σ q.1 q.2 := by
            filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hz'1_ne,
              hcont_y.eventually (Iio_mem_nhds (by dsimp only; rwa [hyz']))] with q hq1 hq2
            have hq1' : q.1 ≠ 0 := hq1
            simp [Hprof, hq1', ramp_eq_zero hRlt1 hq2.le]
          have hθ₂ : ramp (R₀ ^ 2) ((3 / 2 * R₀) ^ 2) (vecNormSq z'.2) = 0 :=
            ramp_eq_zero hRlt2 hmid.le
          have hBeq : Bmat R₀ z' = rankOneMat (unitVec (z'.2 - z'.1)) := by
            unfold Bmat; simp only [hz'1_ne, ↓reduceIte, hyz', hez', hθ₁_eq, hθ₂, sub_zero, one_mul,
              one_smul, zero_smul, add_zero]
          have hseed_v : (fun w : Vec d => Hseed α C₀ σ z'.1 w) =
              fun w : Vec d => C₀ + (σ ^ 2 + vecNormSq (w - z'.1)) ^ (α / 2) := by
            ext w; simp [Hseed, yCoord, eCoord, he_norm]
          have hhess_eq : velHessF (Hprof α C₀ σ R₀) z' =
              velHessF (fun q : Vec d × Vec d => (σ ^ 2 + vecNormSq (q.2 - z'.1)) ^ (α / 2)) z' := by
            rw [velHessF_congr_of_eventuallyEq hev]
            ext i j; unfold velHessF
            have hg_eq : (fun v => classicalGradient (fun w => Hseed α C₀ σ z'.1 w) v) =
                fun v => classicalGradient (fun w => (σ ^ 2 + vecNormSq (w - z'.1)) ^ (α / 2)) v := by
              ext v k; simp only [hseed_v, classicalGradient]
              simp [fderiv_const_add]
            rw [hg_eq]
          have hne : z'.2 - z'.1 ≠ 0 := vecNormSq_pos_iff.1 (by nlinarith)
          rw [hBeq, hhess_eq, contraction_rankOneMat_rpow_shift (sq_nonneg σ) z'.1 z'.2 z'.1 hne]
          have hneg : σ ^ 2 - (1 - α) * vecNormSq (z'.2 - z'.1) < 0 := by rw [hσ_sq]; nlinarith
          have hfac : 0 < α * (σ ^ 2 + vecNormSq (z'.2 - z'.1)) ^ (α / 2 - 2) :=
            mul_pos hα0 (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hσ_pos) (vecNormSq_nonneg _)) _)
          exact mul_neg_of_pos_of_neg hfac hneg
  -- Extract c_B > 0 and M₂ ≥ 0 on compact S₂
  have hHprof_cd2 : ContDiffOn ℝ 2 (Hprof (d := d) α C₀ σ R₀) ({0}ᶜ) :=
    (contDiffOn_Hprof (d := d) hσ_pos hR₀_pos).of_le (by simp)
  have hB_cont : ContinuousOn (fun z : Vec d × Vec d =>
      matrixContraction (Bmat R₀ z) (velHessF (Hprof α C₀ σ R₀) z)) ({0}ᶜ) := by
    unfold matrixContraction
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((contDiffOn_Bmat hR₀_pos i j).continuousOn).mul (continuousOn_velHessF isOpen_ne hHprof_cd2 i j)
  have hLap_cont : ContinuousOn (fun z : Vec d × Vec d => transportF (Hprof α C₀ σ R₀) z -
      matrixContraction (1 : Mat d) (velHessF (Hprof α C₀ σ R₀) z)) ({0}ᶜ) := by
    refine (continuousOn_transportF isOpen_ne hHprof_cd2).sub ?_
    exact (continuousOn_finsetSum _ fun i _ => continuousOn_velHessF isOpen_ne hHprof_cd2 i i).congr
      fun z _ => matrixContraction_one (velHessF (Hprof α C₀ σ R₀) z)
  have hS₂_sub : S₂ ⊆ ({0}ᶜ : Set (Vec d × Vec d)) := fun z hz => hS_sub hz.1
  obtain ⟨z_B, hz_B_mem, hz_B_max⟩ := hS₂_comp.exists_isMaxOn hS₂_ne (hB_cont.mono hS₂_sub)
  obtain ⟨z_L, _, hz_L_min⟩ := hS₂_comp.exists_isMinOn hS₂_ne (hLap_cont.mono hS₂_sub)
  set c_B : ℝ := -(matrixContraction (Bmat R₀ z_B) (velHessF (Hprof α C₀ σ R₀) z_B))
  have hc_B_pos : 0 < c_B := neg_pos.2 (hB_neg_S₂ z_B hz_B_mem)
  set M₂ : ℝ := max 0 (-(transportF (Hprof α C₀ σ R₀) z_L -
    matrixContraction (1 : Mat d) (velHessF (Hprof α C₀ σ R₀) z_L)))
  set Lam : ℝ := max 1 (1 + (M₂ + 1) / c_B)
  have hLam_ge1 : 1 ≤ Lam := le_max_left _ _
  -- Step D: opF A Hprof > 0 and Hprof > 0 on ALL of compact S -> extract c_min, κ > 0
  let A : Vec d × Vec d → Mat d := fun q => 1 + (Lam - 1) • Bmat R₀ q
  have hop_pos_S : ∀ z ∈ S, 0 < opF A (Hprof α C₀ σ R₀) z := by
    intro z hzS
    by_cases hz2 : z ∈ S₂
    · have h1 : matrixContraction (Bmat R₀ z) (velHessF (Hprof α C₀ σ R₀) z) ≤ -c_B := by
        have hmax : matrixContraction (Bmat R₀ z) (velHessF (Hprof α C₀ σ R₀) z) ≤
            matrixContraction (Bmat R₀ z_B) (velHessF (Hprof α C₀ σ R₀) z_B) := hz_B_max hz2
        dsimp only [c_B]; linarith
      have h2 : -M₂ ≤ transportF (Hprof α C₀ σ R₀) z -
          matrixContraction (1 : Mat d) (velHessF (Hprof α C₀ σ R₀) z) := by
        have hmin : transportF (Hprof α C₀ σ R₀) z_L -
              matrixContraction (1 : Mat d) (velHessF (Hprof α C₀ σ R₀) z_L) ≤
            transportF (Hprof α C₀ σ R₀) z -
              matrixContraction (1 : Mat d) (velHessF (Hprof α C₀ σ R₀) z) := hz_L_min hz2
        have hM : -(transportF (Hprof α C₀ σ R₀) z_L -
            matrixContraction (1 : Mat d) (velHessF (Hprof α C₀ σ R₀) z_L)) ≤ M₂ := le_max_right _ _
        linarith
      have hLam_ge : 1 + (M₂ + 1) / c_B ≤ Lam := le_max_right _ _
      have hprod : M₂ + 1 ≤ (Lam - 1) * c_B := by
        have hstep : ((M₂ + 1) / c_B) * c_B ≤ (Lam - 1) * c_B :=
          mul_le_mul_of_nonneg_right (by linarith) hc_B_pos.le
        rwa [div_mul_cancel₀ _ hc_B_pos.ne'] at hstep
      dsimp only [opF, A]
      rw [matrixContraction_add_left, matrixContraction_smul_left]
      nlinarith
    · -- z ∈ S \ S₂ => z ∈ Usmall => z' = (e, y) ∈ K₁ => Step A + scaling
      have hzU : z ∈ Usmall := by
        by_contra hnu; exact hz2 ⟨hzS, hnu⟩
      have hx : z.1 ≠ 0 := hzU.1
      set r : ℝ := (vecNormSq z.1) ^ (1 / 6 : ℝ)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (vecNormSq_pos_iff.2 hx) _
      let z' : Vec d × Vec d := (eCoord z.1, yCoord z.1 z.2)
      have hz_eq : z = (r ^ 3 • z'.1, r • z'.2) := by
        have hxp := vecNormSq_pos_iff.2 hx
        ext i
        · simp only [z', eCoord, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
          have h1 : r ^ 3 * (vecNormSq z.1) ^ (-(1 / 2 : ℝ)) = 1 := by
            rw [← Real.rpow_natCast r 3, ← Real.rpow_mul hxp.le, ← Real.rpow_add hxp]; norm_num
          rw [h1, one_mul]
        · simp only [z', yCoord, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
          have h1 : r * (vecNormSq z.1) ^ (-(1 / 6 : ℝ)) = 1 := by
            rw [← Real.rpow_add hxp]; norm_num
          rw [h1, one_mul]
      have hz'_K₁ : z' ∈ K1Set d := ⟨vecNormSq_eCoord hx, hzU.2.le⟩
      have hcd_z : ContDiffAt ℝ 2 (Hprof α C₀ σ R₀) (r ^ 3 • z'.1, r • z'.2) := by
        rw [← hz_eq]; exact hHprof_cd2.contDiffAt (isOpen_ne.mem_nhds (hS_sub hzS))
      have hcd_z' : ContDiffAt ℝ 2 (Hprof α C₀ σ R₀) z' :=
        hHprof_cd2.contDiffAt (isOpen_ne.mem_nhds fun h => (hK₁_sub hz'_K₁) (congrArg Prod.fst h))
      have htr_sc : transportF (Hprof α C₀ σ R₀) z = r ^ (α - 2) * transportF (Hprof α C₀ σ R₀) z' := by
        conv_lhs => rw [hz_eq]
        exact transportF_scale hr_pos (hcd_z.differentiableAt (by simp)) (hcd_z'.differentiableAt (by simp))
          (Filter.Eventually.of_forall fun q => Hprof_scale hr_pos q)
      have hhs_sc : velHessF (Hprof α C₀ σ R₀) z = r ^ (α - 2) • velHessF (Hprof α C₀ σ R₀) z' := by
        conv_lhs => rw [hz_eq]
        exact velHessF_scale hr_pos hcd_z hcd_z' (Filter.Eventually.of_forall fun q => Hprof_scale hr_pos q)
      have hA_sc : A z = A z' := by
        dsimp only [A]; conv_lhs => rw [hz_eq, Bmat_scale hr_pos]
      have hop_eq : opF A (Hprof α C₀ σ R₀) z = r ^ (α - 2) * opF A (Hprof α C₀ σ R₀) z' := by
        unfold opF; rw [htr_sc, hA_sc, hhs_sc, matrixContraction_smul_right]; ring
      rw [hop_eq]
      exact mul_pos (Real.rpow_pos_of_pos hr_pos _) (lt_of_lt_of_le zero_lt_one (hStepA hR₀_ge4 hLam_ge1 z' hz'_K₁))
  have hop_cont : ContinuousOn (opF A (Hprof α C₀ σ R₀)) S := by
    have h1 : ContinuousOn (fun z => (transportF (Hprof α C₀ σ R₀) z -
        matrixContraction (1 : Mat d) (velHessF (Hprof α C₀ σ R₀) z)) -
        (Lam - 1) * matrixContraction (Bmat R₀ z) (velHessF (Hprof α C₀ σ R₀) z)) S :=
      (hLap_cont.mono hS_sub).sub (continuousOn_const.mul (hB_cont.mono hS_sub))
    exact h1.congr fun z _ => by
      dsimp only [opF, A]; rw [matrixContraction_add_left, matrixContraction_smul_left]; ring
  obtain ⟨z_H, hz_H_mem, hz_H_min⟩ := hS_comp.exists_isMinOn hS_ne (hHprof_cd2.continuousOn.mono hS_sub)
  obtain ⟨z_op, hz_op_mem, hz_op_min⟩ := hS_comp.exists_isMinOn hS_ne hop_cont
  refine ⟨C₀, σ, R₀, Lam, Hprof α C₀ σ R₀ z_H, opF A (Hprof α C₀ σ R₀) z_op,
    hC₀_nn, hσ_pos, hR₀_ge4, hLam_ge1, Hprof_pos hC₀_nn hσ_pos hR₀_pos (hS_sub hz_H_mem),
    hop_pos_S z_op hz_op_mem, ?_⟩
  intro z hz
  set r : ℝ := rho z
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (rho6_pos_iff.2 hz) _
  let z_S : Vec d × Vec d := (r⁻¹ ^ 3 • z.1, r⁻¹ • z.2)
  have hz_S_mem : z_S ∈ S := by
    show rho6 z_S = 1
    rw [show z_S = (r⁻¹ ^ 3 • z.1, r⁻¹ • z.2) from rfl, rho6_scale, inv_pow]
    have hr6 : r ^ 6 = rho6 z := by
      dsimp only [r, rho]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (rho6_nonneg z)]; norm_num
    rw [hr6, inv_mul_cancel₀ (rho6_pos_iff.2 hz).ne']
  have hz_eq : z = (r ^ 3 • z_S.1, r • z_S.2) := by
    apply Prod.ext
    · ext i; simp only [z_S, Pi.smul_apply, smul_eq_mul, inv_pow, ← mul_assoc,
        mul_inv_cancel₀ (pow_pos hr_pos 3).ne', one_mul]
    · ext i; simp only [z_S, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hr_pos.ne', one_mul]
  have hH_ge : Hprof α C₀ σ R₀ z_H * r ^ α ≤ Hprof α C₀ σ R₀ z := by
    conv_rhs => rw [hz_eq, Hprof_scale hr_pos]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hz_H_min hz_S_mem) (Real.rpow_nonneg hr_pos.le _)
  have hcd_z : ContDiffAt ℝ 2 (Hprof α C₀ σ R₀) (r ^ 3 • z_S.1, r • z_S.2) := by
    rw [← hz_eq]; exact hHprof_cd2.contDiffAt (isOpen_ne.mem_nhds hz)
  have hcd_zS : ContDiffAt ℝ 2 (Hprof α C₀ σ R₀) z_S :=
    hHprof_cd2.contDiffAt (isOpen_ne.mem_nhds (hS_sub hz_S_mem))
  have hop_eq : opF A (Hprof α C₀ σ R₀) z = r ^ (α - 2) * opF A (Hprof α C₀ σ R₀) z_S := by
    have htr : transportF (Hprof α C₀ σ R₀) z = r ^ (α - 2) * transportF (Hprof α C₀ σ R₀) z_S := by
      conv_lhs => rw [hz_eq]
      exact transportF_scale hr_pos (hcd_z.differentiableAt (by simp)) (hcd_zS.differentiableAt (by simp))
        (Filter.Eventually.of_forall fun q => Hprof_scale hr_pos q)
    have hhs : velHessF (Hprof α C₀ σ R₀) z = r ^ (α - 2) • velHessF (Hprof α C₀ σ R₀) z_S := by
      conv_lhs => rw [hz_eq]
      exact velHessF_scale hr_pos hcd_z hcd_zS (Filter.Eventually.of_forall fun q => Hprof_scale hr_pos q)
    have hA : A z = A z_S := by dsimp only [A]; conv_lhs => rw [hz_eq, Bmat_scale hr_pos]
    unfold opF; rw [htr, hA, hhs, matrixContraction_smul_right]; ring
  have hop_ge : opF A (Hprof α C₀ σ R₀) z_op * r ^ (α - 2) ≤ opF A (Hprof α C₀ σ R₀) z := by
    rw [hop_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left (hz_op_min hz_S_mem) (Real.rpow_nonneg hr_pos.le _)
  exact ⟨hH_ge, hop_ge⟩

end

/-! ## Part 4: Smooth test functions, smooth & measurable coefficients, and `L^p → 0` -/

private def originPoint : KineticPoint d := ⟨0, 0, 0⟩

private theorem deriv_expNegInvGlue_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv expNegInvGlue t = 0 := by
  have hcont : Continuous (deriv expNegInvGlue) :=
    (expNegInvGlue.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_deriv (by norm_num)
  have hcl : IsClosed {s : ℝ | deriv expNegInvGlue s = 0} := isClosed_eq hcont continuous_const
  have hsub : Iio (0 : ℝ) ⊆ {s : ℝ | deriv expNegInvGlue s = 0} := fun s hs => by
    show deriv expNegInvGlue s = 0
    have hev : expNegInvGlue =ᶠ[nhds s] 0 := by
      filter_upwards [Iio_mem_nhds hs] with u hu
      exact expNegInvGlue.zero_of_nonpos hu.le
    rw [hev.deriv_eq]; simp
  have hIic : Iic (0 : ℝ) ⊆ {s : ℝ | deriv expNegInvGlue s = 0} := by
    rw [← closure_Iio]; exact closure_minimal hsub hcl
  exact hIic ht

private theorem deriv_expNegInvGlue_nonneg (t : ℝ) : 0 ≤ deriv expNegInvGlue t := by
  by_cases ht : t ≤ 0
  · rw [deriv_expNegInvGlue_zero_of_nonpos ht]
  · push Not at ht
    have hev : expNegInvGlue =ᶠ[nhds t] fun s => Real.exp (-s⁻¹) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [expNegInvGlue, not_le.2 hs]
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ => Real.exp (-s⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
      simpa using (hasDerivAt_inv ht.ne').neg.exp
    rw [hd.deriv]; positivity

private theorem deriv2_expNegInvGlue_nonneg {t : ℝ} (ht : t ≤ 1 / 2) :
    0 ≤ deriv (deriv expNegInvGlue) t := by
  have hcont : Continuous (deriv (deriv expNegInvGlue)) := by
    have hcd2 : ContDiff ℝ 2 expNegInvGlue :=
      expNegInvGlue.contDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    have hcd1 : ContDiff ℝ 1 (deriv expNegInvGlue) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at hcd2
      exact (contDiff_succ_iff_deriv.1 hcd2).2.2
    exact hcd1.continuous_deriv (by norm_num)
  have hzero : ∀ s ≤ 0, deriv (deriv expNegInvGlue) s = 0 := by
    have hcl : IsClosed {s : ℝ | deriv (deriv expNegInvGlue) s = 0} := isClosed_eq hcont continuous_const
    have hsub : Iio (0 : ℝ) ⊆ {s : ℝ | deriv (deriv expNegInvGlue) s = 0} := fun s hs => by
      show deriv (deriv expNegInvGlue) s = 0
      have hev : deriv expNegInvGlue =ᶠ[nhds s] 0 := by
        filter_upwards [Iio_mem_nhds hs] with u hu
        exact deriv_expNegInvGlue_zero_of_nonpos hu.le
      rw [hev.deriv_eq]; simp
    have hIic : Iic (0 : ℝ) ⊆ {s : ℝ | deriv (deriv expNegInvGlue) s = 0} := by
      rw [← closure_Iio]; exact closure_minimal hsub hcl
    exact fun s hs => hIic hs
  by_cases ht0 : t ≤ 0
  · rw [hzero t ht0]
  · push Not at ht0
    have hev1 : deriv expNegInvGlue =ᶠ[nhds t] fun s => Real.exp (-s⁻¹) * (s ^ 2)⁻¹ := by
      filter_upwards [Ioi_mem_nhds ht0] with s hs
      have hev0 : expNegInvGlue =ᶠ[nhds s] fun u => Real.exp (-u⁻¹) := by
        filter_upwards [Ioi_mem_nhds hs] with u hu
        simp [expNegInvGlue, not_le.2 hu]
      rw [hev0.deriv_eq]
      have hd : HasDerivAt (fun u : ℝ => Real.exp (-u⁻¹)) (Real.exp (-s⁻¹) * (s ^ 2)⁻¹) s := by
        simpa using (hasDerivAt_inv hs.ne').neg.exp
      exact hd.deriv
    rw [hev1.deriv_eq]
    have hd_exp : HasDerivAt (fun s : ℝ => Real.exp (-s⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
      simpa using (hasDerivAt_inv ht0.ne').neg.exp
    have hd_inv2 : HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact hsq.inv (pow_pos ht0 2).ne'
    have hprod := hd_exp.fun_mul hd_inv2
    rw [hprod.deriv]
    have heq : Real.exp (-t⁻¹) * (t ^ 2)⁻¹ * (t ^ 2)⁻¹ + Real.exp (-t⁻¹) * (-(2 * t) / (t ^ 2) ^ 2) =
        Real.exp (-t⁻¹) * (1 - 2 * t) / t ^ 4 := by
      have htne := ht0.ne'
      field_simp [htne]; ring
    rw [heq]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) (pow_nonneg ht0.le 4)

section
variable {d : ℕ}

private theorem matrixContraction_nonneg_rankOneMat {A : Mat d} (hA : (0 : Mat d) ≤ A)
    (g : Vec d) : 0 ≤ matrixContraction A (rankOneMat g) := by
  rw [Matrix.le_iff, sub_zero, Matrix.posSemidef_iff_dotProduct_mulVec] at hA
  have h : matrixContraction A (rankOneMat g) = star g ⬝ᵥ A.mulVec g := by
    unfold matrixContraction rankOneMat
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]; exact hA.2 g

private theorem abs_entry_le_of_bounds {A : Mat d} {Lam : ℝ}
    (h0 : (0 : Mat d) ≤ A) (hL : A ≤ Lam • (1 : Mat d)) (i j : Fin d) :
    |A i j| ≤ Lam := by
  rw [Matrix.le_iff, sub_zero, Matrix.posSemidef_iff_dotProduct_mulVec] at h0
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hL
  have hsym : A j i = A i j := by
    have := congrArg (fun M : Mat d => M i j) h0.1
    simpa [Matrix.conjTranspose_apply] using this
  have hquad : ∀ v : Vec d, star v ⬝ᵥ A.mulVec v = ∑ a : Fin d, ∑ b : Fin d, v a * A a b * v b := fun v => by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hdiag : ∀ k : Fin d, A k k ≤ Lam := fun k => by
    have hk := hL.2 (basisVec k)
    have hval : star (basisVec k) ⬝ᵥ (Lam • (1 : Mat d) - A).mulVec (basisVec k) = Lam - A k k := by
      simp [dotProduct, Matrix.mulVec, basisVec, Pi.single_apply, Matrix.sub_apply, Matrix.one_apply]
    linarith
  have hpm : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 ≤ A i i + A j j + 2 * s * A i j := fun s hs => by
    have hq := h0.2 (basisVec i + s • basisVec j)
    rw [hquad] at hq
    have hval : ∑ a : Fin d, ∑ b : Fin d,
        (basisVec i + s • basisVec j) a * A a b * (basisVec i + s • basisVec j) b =
        A i i + s ^ 2 * A j j + 2 * s * A i j := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec, Pi.single_apply]
      have hlin : ∀ a b : Fin d,
          ((if a = i then (1 : ℝ) else 0) + s * (if a = j then 1 else 0)) * A a b *
          ((if b = i then 1 else 0) + s * (if b = j then 1 else 0)) =
          (if a = i then 1 else 0) * (if b = i then 1 else 0) * A a b +
          s * (if a = i then 1 else 0) * (if b = j then 1 else 0) * A a b +
          s * (if a = j then 1 else 0) * (if b = i then 1 else 0) * A a b +
          s ^ 2 * (if a = j then 1 else 0) * (if b = j then 1 else 0) * A a b := fun a b => by ring
      simp_rw [hlin, Finset.sum_add_distrib]
      simp [hsym]; ring
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [hval, hs2, one_mul] at hq; linarith
  have hp := hpm 1 (Or.inl rfl)
  have hm := hpm (-1) (Or.inr rfl)
  rw [abs_le]; constructor <;> linarith [hdiag i, hdiag j]

/-- Chain rule for `backwardOperator A' (fun P => φ (1 + P.time - c_H * H (P.position, P.velocity))) P`. -/
private theorem backwardOperator_comp_phi
    (A' : Vec d × Vec d → Mat d) {φ : ℝ → ℝ} {H : Vec d × Vec d → ℝ}
    (c_H : ℝ) (hφ : ContDiff ℝ 2 φ) (hH : ContDiff ℝ 2 H) (P : KineticPoint d) :
    let W := 1 + P.time - c_H * H (P.position, P.velocity)
    let g := classicalGradient (fun w => H (P.position, w)) P.velocity
    backwardOperator (fun _ x v => A' (x, v))
      (fun Q => φ (1 + Q.time - c_H * H (Q.position, Q.velocity))) P =
      deriv φ W * (1 - c_H * opF A' H (P.position, P.velocity)) -
        deriv (deriv φ) W * c_H ^ 2 * matrixContraction (A' (P.position, P.velocity)) (rankOneMat g) := by
  intro W g
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ2 : Differentiable ℝ (deriv φ) := by
    have hcd1 : ContDiff ℝ 1 (deriv φ) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at hφ
      exact (contDiff_succ_iff_deriv.1 hφ).2.2
    exact hcd1.differentiable (by norm_num)
  have ht : kineticTimeDerivative (fun Q => φ (1 + Q.time - c_H * H (Q.position, Q.velocity))) P = deriv φ W := by
    unfold kineticTimeDerivative
    have hw : HasDerivAt (fun r : ℝ => 1 + r - c_H * H (P.position, P.velocity)) 1 P.time := by
      simpa using ((hasDerivAt_const P.time (1 : ℝ)).fun_add (hasDerivAt_id' P.time)).sub_const
        (c_H * H (P.position, P.velocity))
    have h := (hφ1 W).hasDerivAt.comp P.time hw
    change deriv (φ ∘ fun r => 1 + r - c_H * H (P.position, P.velocity)) P.time = _
    simpa [W] using h.deriv
  have hx : vecDot P.velocity
      (kineticPositionGradient (fun Q => φ (1 + Q.time - c_H * H (Q.position, Q.velocity))) P) =
      deriv φ W * (-c_H * transportF H (P.position, P.velocity)) := by
    have hgrad : ∀ j : Fin d,
        kineticPositionGradient (fun Q => φ (1 + Q.time - c_H * H (Q.position, Q.velocity))) P j =
          deriv φ W * (-c_H * classicalGradient (fun x => H (x, P.velocity)) P.position j) := fun j => by
      have hHx : DifferentiableAt ℝ (fun x => H (x, P.velocity)) P.position :=
        (hH.differentiable (by norm_num) _).comp P.position (differentiableAt_id.prodMk (differentiableAt_const _))
      have hw : HasFDerivAt (fun x : Vec d => 1 + P.time - c_H * H (x, P.velocity))
          ((-c_H) • fderiv ℝ (fun x => H (x, P.velocity)) P.position) P.position := by
        have h1 := (hasFDerivAt_const (1 + P.time) P.position).fun_sub (hHx.hasFDerivAt.const_mul c_H)
        simpa [← neg_smul] using h1
      have h := (hφ1 W).hasDerivAt.comp_hasFDerivAt P.position hw
      change (fderiv ℝ (φ ∘ fun x => 1 + P.time - c_H * H (x, P.velocity)) P.position) (basisVec j) = _
      rw [h.fderiv]; simp [classicalGradient]
    unfold vecDot transportF
    simp_rw [hgrad]
    unfold vecDot
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hv : kineticVelocityHessian (fun Q => φ (1 + Q.time - c_H * H (Q.position, Q.velocity))) P =
      (deriv φ W * (-c_H)) • velHessF H (P.position, P.velocity) +
      (deriv (deriv φ) W * c_H ^ 2) • rankOneMat g := by
    have hHv_cd : ContDiff ℝ 2 (fun w : Vec d => H (P.position, w)) :=
      hH.comp (contDiff_const.prodMk contDiff_id)
    have hgrad_v : ∀ v : Vec d,
        classicalGradient (fun w => φ (1 + P.time - c_H * H (P.position, w))) v =
          fun j => deriv φ (1 + P.time - c_H * H (P.position, v)) *
            (-c_H * classicalGradient (fun w => H (P.position, w)) v j) := fun v => by
      ext j
      have hHv : DifferentiableAt ℝ (fun w => H (P.position, w)) v := hHv_cd.differentiable (by norm_num) v
      have hw : HasFDerivAt (fun w : Vec d => 1 + P.time - c_H * H (P.position, w))
          ((-c_H) • fderiv ℝ (fun w => H (P.position, w)) v) v := by
        have h1 := (hasFDerivAt_const (1 + P.time) v).fun_sub (hHv.hasFDerivAt.const_mul c_H)
        simpa [← neg_smul] using h1
      have h := (hφ1 _).hasDerivAt.comp_hasFDerivAt v hw
      change (fderiv ℝ (φ ∘ fun w => 1 + P.time - c_H * H (P.position, w)) v) (basisVec j) = _
      rw [h.fderiv]; simp [classicalGradient]
    have hcd_u : ContDiff ℝ 2 (fun w : Vec d => φ (1 + P.time - c_H * H (P.position, w))) :=
      hφ.comp (contDiff_const.sub (contDiff_const.mul hHv_cd))
    have hcd_all_u : DifferentiableAt ℝ (fun v => classicalGradient (fun w => φ (1 + P.time - c_H * H (P.position, w))) v) P.velocity :=
      differentiableAt_pi.2 fun k =>
        ((hcd_u.contDiffAt.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have hcd_all_H : DifferentiableAt ℝ (fun v => classicalGradient (fun w => H (P.position, w)) v) P.velocity :=
      differentiableAt_pi.2 fun k =>
        ((hHv_cd.contDiffAt.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
    ext i j
    have hproj_u : kineticVelocityHessian (fun Q => φ (1 + Q.time - c_H * H (Q.position, Q.velocity))) P i j =
        fderiv ℝ (fun v => classicalGradient (fun w => φ (1 + P.time - c_H * H (P.position, w))) v j) P.velocity (basisVec i) := by
      have hp := (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp P.velocity hcd_all_u.hasFDerivAt
      exact (congrArg (fun L => L (basisVec i)) hp.fderiv).symm
    have hproj_H : velHessF H (P.position, P.velocity) i j =
        fderiv ℝ (fun v => classicalGradient (fun w => H (P.position, w)) v j) P.velocity (basisVec i) := by
      have hp := (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp P.velocity hcd_all_H.hasFDerivAt
      exact (congrArg (fun L => L (basisVec i)) hp.fderiv).symm
    rw [hproj_u, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hproj_H]
    simp_rw [hgrad_v]
    have hHv : DifferentiableAt ℝ (fun w => H (P.position, w)) P.velocity := hHv_cd.differentiable (by norm_num) _
    have hw : HasFDerivAt (fun v : Vec d => 1 + P.time - c_H * H (P.position, v))
        ((-c_H) • fderiv ℝ (fun w => H (P.position, w)) P.velocity) P.velocity := by
      have h1 := (hasFDerivAt_const (1 + P.time) P.velocity).fun_sub (hHv.hasFDerivAt.const_mul c_H)
      simpa [← neg_smul] using h1
    have hd1 : HasFDerivAt (fun v : Vec d => deriv φ (1 + P.time - c_H * H (P.position, v)))
        ((deriv (deriv φ) W * (-c_H)) • fderiv ℝ (fun w => H (P.position, w)) P.velocity) P.velocity := by
      have h := (hφ2 W).hasDerivAt.comp_hasFDerivAt P.velocity hw
      rw [smul_smul] at h; exact h
    have hgj : DifferentiableAt ℝ (fun v => classicalGradient (fun w => H (P.position, w)) v j) P.velocity :=
      ((hHv_cd.contDiffAt.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have hd2 :=
      hgj.hasFDerivAt.const_mul (-c_H)
    have hprod := hd1.fun_mul hd2
    rw [hprod.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change deriv φ W * (-c_H * fderiv ℝ (fun v => classicalGradient (fun w => H (P.position, w)) v j) P.velocity (basisVec i)) +
        (-c_H * g j) * (deriv (deriv φ) W * -c_H * g i) =
      deriv φ W * -c_H * fderiv ℝ (fun v => classicalGradient (fun w => H (P.position, w)) v j) P.velocity (basisVec i) +
        deriv (deriv φ) W * c_H ^ 2 * (g i * g j)
    ring
  rw [backwardOperator_apply, fullKineticCoefficientAt_apply, ht, hx, hv,
    matrixContraction_add_right, matrixContraction_smul_right, matrixContraction_smul_right]
  unfold opF; ring

private theorem volume_sublevel_rho6_le {ε : ℝ} (hε : 0 < ε) :
    volume {P : KineticPoint d | P ∈ backwardCylinder (originPoint d) 1 ∧
      rho6 (P.position, P.velocity) ≤ ε ^ 6} ≤ ENNReal.ofReal (4 ^ d * ε ^ (4 * d)) := by
  let Bx : Set (Vec d) := Set.univ.pi fun _ : Fin d => Set.Icc (-(ε ^ 3)) (ε ^ 3)
  let Bv : Set (Vec d) := Set.univ.pi fun _ : Fin d => Set.Icc (-ε) ε
  let Box := Set.Ioo (-1 : ℝ) 0 ×ˢ (Bx ×ˢ Bv)
  have hsub : {P : KineticPoint d | P ∈ backwardCylinder (originPoint d) 1 ∧
      rho6 (P.position, P.velocity) ≤ ε ^ 6} ⊆ (KineticPoint.equivProd d) ⁻¹' Box := by
    intro P ⟨hP, hrho⟩
    have hpos_le : vecNormSq P.position ≤ (ε ^ 3) ^ 2 := by
      have := pow_nonneg (vecNormSq_nonneg P.velocity) 3
      dsimp only [rho6] at hrho; linarith [show (ε ^ 3) ^ 2 = ε ^ 6 by ring]
    have hvel_le : vecNormSq P.velocity ≤ ε ^ 2 := by
      have h3 : (vecNormSq P.velocity) ^ 3 ≤ (ε ^ 2) ^ 3 := by
        have := vecNormSq_nonneg P.position
        dsimp only [rho6] at hrho; linarith [show (ε ^ 2) ^ 3 = ε ^ 6 by ring]
      exact le_of_pow_le_pow_left₀ (by norm_num) (sq_nonneg ε) h3
    have hcoord : ∀ {w : Vec d} {r : ℝ}, 0 ≤ r → vecNormSq w ≤ r ^ 2 →
        ∀ i : Fin d, w i ∈ Set.Icc (-r) r := fun {w r} hr hw i => by
      have hi : (w i) ^ 2 ≤ r ^ 2 := by
        calc (w i) ^ 2 = w i * w i := sq _
          _ ≤ ∑ j : Fin d, w j * w j := Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
          _ ≤ r ^ 2 := hw
      have habs : |w i| ≤ r := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr]; exact Real.sqrt_le_sqrt hi
      exact abs_le.1 habs
    have ht1 : -1 < P.time := by simpa [originPoint] using hP.1
    have ht2 := hP.2.1
    exact ⟨⟨ht1, ht2⟩, fun i _ => hcoord (pow_nonneg hε.le 3) hpos_le i, fun i _ => hcoord hε.le hvel_le i⟩
  calc volume {P : KineticPoint d | P ∈ backwardCylinder (originPoint d) 1 ∧
          rho6 (P.position, P.velocity) ≤ ε ^ 6}
      ≤ volume ((KineticPoint.equivProd d) ⁻¹' Box) := measure_mono hsub
    _ = volume Box := (KineticPoint.measurePreserving_equivProd d).measure_preimage
          (MeasurableSet.prod measurableSet_Ioo
            (MeasurableSet.prod (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
              (MeasurableSet.univ_pi fun _ => measurableSet_Icc))).nullMeasurableSet
    _ = volume (Set.Ioo (-1 : ℝ) 0) * (volume Bx * volume Bv) := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
    _ = ENNReal.ofReal (4 ^ d * ε ^ (4 * d)) := by
          have hI : volume (Set.Ioo (-1 : ℝ) 0) = 1 := by simp [Real.volume_Ioo]
          have hBx : volume Bx = (ENNReal.ofReal (2 * ε ^ 3)) ^ d := by
            rw [show (volume : Measure (Vec d)) = Measure.pi (fun _ => volume) from rfl, Measure.pi_pi]
            simp [Real.volume_Icc, two_mul]
          have hBv : volume Bv = (ENNReal.ofReal (2 * ε)) ^ d := by
            rw [show (volume : Measure (Vec d)) = Measure.pi (fun _ => volume) from rfl, Measure.pi_pi]
            simp [Real.volume_Icc, two_mul]
          rw [hI, one_mul, hBx, hBv, ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          calc (2 * ε ^ 3) ^ d * (2 * ε) ^ d = ((2 * ε ^ 3) * (2 * ε)) ^ d := (mul_pow _ _ _).symm
            _ = (4 * ε ^ 4) ^ d := by ring
            _ = 4 ^ d * ε ^ (4 * d) := by rw [mul_pow, ← pow_mul]

end

private def phiGlue (s : ℝ) : ℝ := (expNegInvGlue (3 / 16))⁻¹ * expNegInvGlue (s / 4)

private theorem contDiff_phiGlue : ContDiff ℝ (⊤ : ℕ∞) phiGlue :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_id.div_const 4))

private theorem isOpen_backwardCylinder_origin :
    IsOpen (backwardCylinder (originPoint d) 1) := by
  have hcont_t :=
    continuous_fst.comp (KineticPoint.homeomorphProd d).continuous
  have hcont_x :=
    (continuous_fst.comp continuous_snd).comp (KineticPoint.homeomorphProd d).continuous
  have hcont_v :=
    (continuous_snd.comp continuous_snd).comp (KineticPoint.homeomorphProd d).continuous
  have heq : backwardCylinder (originPoint d) 1 =
      {Q | -1 < Q.time} ∩ ({Q | Q.time < 0} ∩
        ({Q | vecNormSq Q.velocity < 1} ∩ {Q | vecNormSq Q.position < 1})) := by
    ext Q; simp [backwardCylinder, originPoint, euclideanBall, euclideanSqDist, relativePosition]
  rw [heq]
  exact (isOpen_lt continuous_const hcont_t).inter
    ((isOpen_lt hcont_t continuous_const).inter
      ((isOpen_lt (contDiff_vecNormSq.continuous.comp hcont_v) continuous_const).inter
        (isOpen_lt (contDiff_vecNormSq.continuous.comp hcont_x) continuous_const)))

section
variable {d : ℕ}

private def counterU (α C₀ σ R₀ c_H : ℝ) (j : ℕ) (P : KineticPoint d) : ℝ :=
  phiGlue (1 + P.time - c_H * (ramp (1 / 2) 1 (rho6 (P.position, P.velocity) / (((j : ℝ) + 4)⁻¹) ^ 6) *
    Hprof α C₀ σ R₀ (P.position, P.velocity)))

private theorem eLpNorm_tendsto_zero_aux {p α C₀ σ R₀ Lam κ c_H M_φ M_op : ℝ}
    (hp_pos : 0 < p) (hα1 : α < 1) (hexp_pos : 0 < 4 * (d : ℝ) / p + α - 2)
    (hC₀_nn : 0 ≤ C₀) (hσ_pos : 0 < σ) (hR₀_pos : 0 < R₀) (hκ_pos : 0 < κ)
    (hc_H_pos : 0 < c_H) (hc_H_κ : 1 ≤ c_H * κ * (2 : ℝ) ^ (α - 2))
    (hM_φ_nn : 0 ≤ M_φ) (hM_op_nn : 0 ≤ M_op)
    (hφ_d1_nn : ∀ s, 0 ≤ deriv phiGlue s)
    (hφ_d2_nn : ∀ s ≤ 2, 0 ≤ deriv (deriv phiGlue) s) (hφ_d1_bd : ∀ s ≤ 1, deriv phiGlue s ≤ M_φ)
    (hprof_op : ∀ z : Vec d × Vec d, z ≠ 0 →
      κ * (rho z) ^ (α - 2) ≤ opF (fun q => 1 + (Lam - 1) • Bmat R₀ q) (Hprof α C₀ σ R₀) z)
    (hM_op : ∀ z : Vec d × Vec d, rho6 z ≤ 1 →
      |transportF (fun q => ramp (1 / 2) 1 (rho6 q) * Hprof α C₀ σ R₀ q) z| +
        Lam * ∑ i : Fin d, ∑ k : Fin d,
          |velHessF (fun q => ramp (1 / 2) 1 (rho6 q) * Hprof α C₀ σ R₀ q) z i k| ≤ M_op)
    (A' : ℕ → (Vec d × Vec d) → Mat d)
    (hA'_meas : ∀ j i k, Measurable (fun z => A' j z i k))
    (hA'_bd : ∀ j z, (1 : Mat d) ≤ A' j z ∧ A' j z ≤ Lam • (1 : Mat d))
    (hA'_eq : ∀ (j : ℕ) z, (((j : ℝ) + 4)⁻¹) ^ 6 ≤ rho6 z → A' j z = 1 + (Lam - 1) • Bmat R₀ z) :
    Tendsto (fun j => eLpNorm
      (fun P => max (backwardOperator (fun _t x v => A' j (x, v)) (counterU α C₀ σ R₀ c_H j) P) 0)
      (ENNReal.ofReal p) (volume.restrict (backwardCylinder (originPoint d) 1)))
      atTop (nhds 0) := by
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) phiGlue := contDiff_phiGlue
  let φ : ℝ → ℝ := phiGlue
  let ε : ℕ → ℝ := fun j => ((j : ℝ) + 4)⁻¹
  have hε_pos : ∀ j, 0 < ε j := fun j => inv_pos.2 (by positivity)
  have hε_le : ∀ j, ε j ≤ 1 / 4 := fun j => by
    dsimp only [ε]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) j]
  let Hε : ℝ → Vec d × Vec d → ℝ := fun r z =>
    ramp (1 / 2) 1 (rho6 z / r ^ 6) * Hprof α C₀ σ R₀ z
  have hHε_cd : ∀ {r : ℝ}, 0 < r → ContDiff ℝ (⊤ : ℕ∞) (Hε r) := fun {r} hr => by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      have hev : Hε r =ᶠ[nhds (0 : Vec d × Vec d)] 0 := by
        have hcont : ContinuousAt (fun q : Vec d × Vec d => rho6 q / r ^ 6) 0 :=
          (contDiff_rho6.continuous.div_const _).continuousAt
        have hlt : rho6 (0 : Vec d × Vec d) / r ^ 6 < 1 / 2 := by
          simp [rho6, vecNormSq, vecDot]
        filter_upwards [hcont.eventually (Iio_mem_nhds hlt)] with q hq
        change ramp (1 / 2) 1 (rho6 q / r ^ 6) * Hprof α C₀ σ R₀ q = 0
        rw [ramp_eq_zero (by norm_num) hq.le, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact ((contDiff_ramp (1 / 2) 1).comp (contDiff_rho6.div_const _)).contDiffAt.mul
        ((contDiffOn_Hprof hσ_pos hR₀_pos).contDiffAt (isOpen_ne.mem_nhds hz))
  have hHε_scale : ∀ {r : ℝ}, 0 < r → ∀ z : Vec d × Vec d,
      Hε r (r ^ 3 • z.1, r • z.2) = r ^ α * Hε 1 z := fun {r} hr z => by
    simp only [Hε, rho6_scale, Hprof_scale hr, one_pow, div_one]
    rw [mul_div_cancel_left₀ _ (pow_pos hr 6).ne']; ring
  have hHε_nn : ∀ {r : ℝ}, 0 < r → ∀ z : Vec d × Vec d, 0 ≤ Hε r z := fun {r} hr z => by
    by_cases hz : z = 0
    · subst hz; dsimp only [Hε]
      rw [show rho6 (0 : Vec d × Vec d) = 0 by simp [rho6, vecNormSq, vecDot],
        zero_div, ramp_eq_zero (by norm_num) (by norm_num), zero_mul]
    · exact mul_nonneg (ramp_nonneg _ _ _) (Hprof_pos hC₀_nn hσ_pos hR₀_pos hz).le
  have hH1_eq : Hε 1 = fun q => ramp (1 / 2) 1 (rho6 q) * Hprof α C₀ σ R₀ q := by
    ext q; simp [Hε]
  let C_op : ℝ := M_φ * (1 + c_H * M_op)
  have hC_op_nn : 0 ≤ C_op := by positivity
  let bound : ℕ → ℝ≥0∞ := fun j =>
    ENNReal.ofReal (C_op * (4 ^ d : ℝ) ^ (1 / p) * (ε j) ^ (4 * (d : ℝ) / p + α - 2))
  have hle : ∀ j, eLpNorm
      (fun P => max (backwardOperator (fun _t x v => A' j (x, v))
        (fun Q => φ (1 + Q.time - c_H * Hε (ε j) (Q.position, Q.velocity))) P) 0)
      (ENNReal.ofReal p) (volume.restrict (backwardCylinder (originPoint d) 1)) ≤ bound j := by
    intro j
    let E : Set (KineticPoint d) := {P | rho6 (P.position, P.velocity) ≤ (ε j) ^ 6}
    have hE_meas : MeasurableSet E := by
      have hcont : Continuous (fun P : KineticPoint d => rho6 (P.position, P.velocity)) :=
        contDiff_rho6.continuous.comp (continuous_snd.comp (KineticPoint.homeomorphProd d).continuous)
      exact (isClosed_le hcont continuous_const).measurableSet
    let Cj : ℝ := C_op * (ε j) ^ (α - 2)
    have hCj_nn : 0 ≤ Cj := mul_nonneg hC_op_nn (Real.rpow_nonneg (hε_pos j).le _)
    have hpw : ∀ P ∈ backwardCylinder (originPoint d) 1,
        ‖max (backwardOperator (fun _t x v => A' j (x, v))
          (fun Q => φ (1 + Q.time - c_H * Hε (ε j) (Q.position, Q.velocity))) P) 0‖ ≤
          ‖E.indicator (fun _ => Cj) P‖ := by
      intro P hP
      have hW_lt1 : 1 + P.time - c_H * Hε (ε j) (P.position, P.velocity) ≤ 1 := by
        have ht0 : P.time < 0 := hP.2.1
        linarith [mul_nonneg hc_H_pos.le (hHε_nn (hε_pos j) (P.position, P.velocity))]
      have hA0 : (0 : Mat d) ≤ A' j (P.position, P.velocity) :=
        le_trans (by rw [Matrix.le_iff, sub_zero]; exact Matrix.PosSemidef.one) (hA'_bd j _).1
      have hop_form := backwardOperator_comp_phi (A' j) c_H (hφ_cd.of_le (by simp))
        ((hHε_cd (hε_pos j)).of_le (by simp)) P
      have hterm2_nn : 0 ≤ deriv (deriv φ) (1 + P.time - c_H * Hε (ε j) (P.position, P.velocity)) *
          c_H ^ 2 * matrixContraction (A' j (P.position, P.velocity))
            (rankOneMat (classicalGradient (fun w => Hε (ε j) (P.position, w)) P.velocity)) :=
        mul_nonneg (mul_nonneg (hφ_d2_nn _ (by linarith)) (sq_nonneg c_H))
          (matrixContraction_nonneg_rankOneMat hA0 _)
      have hop_upper : backwardOperator (fun _t x v => A' j (x, v))
          (fun Q => φ (1 + Q.time - c_H * Hε (ε j) (Q.position, Q.velocity))) P ≤
          deriv φ (1 + P.time - c_H * Hε (ε j) (P.position, P.velocity)) *
            (1 - c_H * opF (A' j) (Hε (ε j)) (P.position, P.velocity)) := by
        rw [hop_form]; linarith
      by_cases hPE : P ∈ E
      · rw [Set.indicator_of_mem hPE, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (le_max_right _ _), abs_of_nonneg hCj_nn]
        refine max_le ?_ hCj_nn
        let z : Vec d × Vec d := (P.position, P.velocity)
        let z1 : Vec d × Vec d := ((ε j)⁻¹ ^ 3 • P.position, (ε j)⁻¹ • P.velocity)
        have hz_eq : z = ((ε j) ^ 3 • z1.1, (ε j) • z1.2) := by
          apply Prod.ext
          · ext i; simp only [z, z1, Pi.smul_apply, smul_eq_mul, inv_pow, ← mul_assoc,
              mul_inv_cancel₀ (pow_pos (hε_pos j) 3).ne', one_mul]
          · ext i; simp only [z, z1, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
              mul_inv_cancel₀ (hε_pos j).ne', one_mul]
        have hz1_le1 : rho6 z1 ≤ 1 := by
          rw [show z1 = ((ε j)⁻¹ ^ 3 • z.1, (ε j)⁻¹ • z.2) from rfl, rho6_scale, inv_pow]
          have h6 := pow_pos (hε_pos j) 6
          have h1 : ((ε j) ^ 6)⁻¹ * rho6 z ≤ ((ε j) ^ 6)⁻¹ * (ε j) ^ 6 :=
            mul_le_mul_of_nonneg_left hPE (inv_nonneg.2 h6.le)
          rwa [inv_mul_cancel₀ h6.ne'] at h1
        have hcd_ε : ContDiffAt ℝ 2 (Hε (ε j)) ((ε j) ^ 3 • z1.1, (ε j) • z1.2) :=
          ((hHε_cd (hε_pos j)).of_le (by simp)).contDiffAt
        have hcd_1 : ContDiffAt ℝ 2 (Hε 1) z1 := ((hHε_cd zero_lt_one).of_le (by simp)).contDiffAt
        have htr_sc : transportF (Hε (ε j)) z = (ε j) ^ (α - 2) * transportF (Hε 1) z1 := by
          conv_lhs => rw [hz_eq]
          exact transportF_scale (hε_pos j) (hcd_ε.differentiableAt (by simp)) (hcd_1.differentiableAt (by simp))
            (Filter.Eventually.of_forall fun q => hHε_scale (hε_pos j) q)
        have hhs_sc : velHessF (Hε (ε j)) z = (ε j) ^ (α - 2) • velHessF (Hε 1) z1 := by
          conv_lhs => rw [hz_eq]
          exact velHessF_scale (hε_pos j) hcd_ε hcd_1
            (Filter.Eventually.of_forall fun q => hHε_scale (hε_pos j) q)
        have habs_op : |opF (A' j) (Hε (ε j)) z| ≤ (ε j) ^ (α - 2) * M_op := by
          have htr_abs : |transportF (Hε (ε j)) z| = (ε j) ^ (α - 2) * |transportF (Hε 1) z1| := by
            rw [htr_sc, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hε_pos j) _)]
          have hmc_abs : |matrixContraction (A' j z) (velHessF (Hε (ε j)) z)| ≤
              (ε j) ^ (α - 2) * (Lam * ∑ i : Fin d, ∑ k : Fin d, |velHessF (Hε 1) z1 i k|) := by
            rw [hhs_sc, matrixContraction_smul_right, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hε_pos j) _)]
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hε_pos j).le _)
            unfold matrixContraction
            calc |∑ i : Fin d, ∑ k : Fin d, A' j z i k * velHessF (Hε 1) z1 i k|
                ≤ ∑ i : Fin d, |∑ k : Fin d, A' j z i k * velHessF (Hε 1) z1 i k| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i : Fin d, ∑ k : Fin d, |A' j z i k * velHessF (Hε 1) z1 i k| :=
                  Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i : Fin d, ∑ k : Fin d, Lam * |velHessF (Hε 1) z1 i k| := by
                  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_right (abs_entry_le_of_bounds hA0 (hA'_bd j z).2 i k) (abs_nonneg _)
              _ = Lam * ∑ i : Fin d, ∑ k : Fin d, |velHessF (Hε 1) z1 i k| := by simp_rw [← Finset.mul_sum]
          have hM_ge : |transportF (Hε 1) z1| + Lam * ∑ i : Fin d, ∑ k : Fin d, |velHessF (Hε 1) z1 i k| ≤ M_op := by
            rw [hH1_eq]; exact hM_op z1 hz1_le1
          unfold opF
          calc |transportF (Hε (ε j)) z - matrixContraction (A' j z) (velHessF (Hε (ε j)) z)|
              ≤ |transportF (Hε (ε j)) z| + |matrixContraction (A' j z) (velHessF (Hε (ε j)) z)| := abs_sub _ _
            _ ≤ (ε j) ^ (α - 2) * (|transportF (Hε 1) z1| +
                  Lam * ∑ i : Fin d, ∑ k : Fin d, |velHessF (Hε 1) z1 i k|) := by rw [mul_add]; linarith
            _ ≤ (ε j) ^ (α - 2) * M_op := mul_le_mul_of_nonneg_left hM_ge (Real.rpow_nonneg (hε_pos j).le _)
        have h1_le_pow : 1 ≤ (ε j) ^ (α - 2) := by
          have hε1 : ε j ≤ 1 := by linarith [hε_le j]
          calc (1 : ℝ) = (1 : ℝ) ^ (α - 2) := (Real.one_rpow _).symm
            _ ≤ (ε j) ^ (α - 2) := Real.rpow_le_rpow_of_nonpos (hε_pos j) hε1 (by linarith)
        have hbrack : 1 - c_H * opF (A' j) (Hε (ε j)) z ≤ (1 + c_H * M_op) * (ε j) ^ (α - 2) := by
          have hneg : -opF (A' j) (Hε (ε j)) z ≤ (ε j) ^ (α - 2) * M_op := by linarith [(abs_le.1 habs_op).1]
          have hcm := mul_le_mul_of_nonneg_left hneg hc_H_pos.le
          nlinarith
        calc backwardOperator (fun _t x v => A' j (x, v))
              (fun Q => φ (1 + Q.time - c_H * Hε (ε j) (Q.position, Q.velocity))) P
            ≤ deriv φ (1 + P.time - c_H * Hε (ε j) z) * (1 - c_H * opF (A' j) (Hε (ε j)) z) := hop_upper
          _ ≤ deriv φ (1 + P.time - c_H * Hε (ε j) z) * ((1 + c_H * M_op) * (ε j) ^ (α - 2)) :=
              mul_le_mul_of_nonneg_left hbrack (hφ_d1_nn _)
          _ ≤ M_φ * ((1 + c_H * M_op) * (ε j) ^ (α - 2)) :=
              mul_le_mul_of_nonneg_right (hφ_d1_bd _ hW_lt1) (by positivity)
          _ = Cj := by dsimp only [Cj, C_op]; ring
      · rw [Set.indicator_of_notMem hPE, norm_zero, Real.norm_eq_abs]
        have hgt : (ε j) ^ 6 < rho6 (P.position, P.velocity) := lt_of_not_ge hPE
        have hne : (P.position, P.velocity) ≠ 0 := rho6_pos_iff.1 (lt_trans (pow_pos (hε_pos j) 6) hgt)
        have hev_H : Hε (ε j) =ᶠ[nhds (P.position, P.velocity)] Hprof α C₀ σ R₀ := by
          have hcont : ContinuousAt (fun q : Vec d × Vec d => rho6 q / (ε j) ^ 6) (P.position, P.velocity) :=
            (contDiff_rho6.continuous.div_const _).continuousAt
          have h1lt : 1 < rho6 (P.position, P.velocity) / (ε j) ^ 6 :=
            (one_lt_div (pow_pos (hε_pos j) 6)).2 hgt
          filter_upwards [hcont.eventually (Ioi_mem_nhds h1lt)] with q hq
          dsimp only [Hε]; rw [ramp_eq_one (by norm_num) hq.le, one_mul]
        have hop_eq : opF (A' j) (Hε (ε j)) (P.position, P.velocity) =
            opF (fun q => 1 + (Lam - 1) • Bmat R₀ q) (Hprof α C₀ σ R₀) (P.position, P.velocity) := by
          unfold opF
          rw [transportF_congr_of_eventuallyEq hev_H, velHessF_congr_of_eventuallyEq hev_H,
            hA'_eq j _ hgt.le]
        have hrho_lt2 : rho (P.position, P.velocity) ≤ 2 := by
          have hv : vecNormSq P.velocity < 1 := by
            simpa [originPoint, euclideanBall, euclideanSqDist] using hP.2.2.1
          have hx : vecNormSq P.position < 1 := by
            simpa [originPoint, euclideanBall, euclideanSqDist, relativePosition] using hP.2.2.2
          have hv3 : (vecNormSq P.velocity) ^ 3 ≤ 1 := pow_le_one₀ (vecNormSq_nonneg _) hv.le
          have hrho6_le : rho6 (P.position, P.velocity) ≤ (2 : ℝ) ^ 6 := by
            dsimp only [rho6]; norm_num; linarith
          calc rho (P.position, P.velocity) = (rho6 (P.position, P.velocity)) ^ (1 / 6 : ℝ) := rfl
            _ ≤ ((2 : ℝ) ^ 6) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (rho6_nonneg _) hrho6_le (by norm_num)
            _ = 2 := by rw [← Real.rpow_natCast (2 : ℝ) 6, ← Real.rpow_mul (by norm_num)]; norm_num
        have hrho_pos : 0 < rho (P.position, P.velocity) := Real.rpow_pos_of_pos (rho6_pos_iff.2 hne) _
        have hpow_ge : (2 : ℝ) ^ (α - 2) ≤ (rho (P.position, P.velocity)) ^ (α - 2) :=
          Real.rpow_le_rpow_of_nonpos hrho_pos hrho_lt2 (by linarith)
        have hop_ge : κ * (2 : ℝ) ^ (α - 2) ≤ opF (A' j) (Hε (ε j)) (P.position, P.velocity) := by
          rw [hop_eq]
          exact le_trans (mul_le_mul_of_nonneg_left hpow_ge hκ_pos.le) (hprof_op _ hne)
        have hbrack : 1 - c_H * opF (A' j) (Hε (ε j)) (P.position, P.velocity) ≤ 0 := by
          have := mul_le_mul_of_nonneg_left hop_ge hc_H_pos.le
          linarith [hc_H_κ]
        have hle0 : backwardOperator (fun _t x v => A' j (x, v))
            (fun Q => φ (1 + Q.time - c_H * Hε (ε j) (Q.position, Q.velocity))) P ≤ 0 :=
          le_trans hop_upper (mul_nonpos_of_nonneg_of_nonpos (hφ_d1_nn _) hbrack)
        rw [max_eq_right hle0, abs_zero]
    have hf_meas : AEStronglyMeasurable
        (fun P => max (backwardOperator (fun _t x v => A' j (x, v))
          (fun Q => φ (1 + Q.time - c_H * Hε (ε j) (Q.position, Q.velocity))) P) 0)
        (volume.restrict (backwardCylinder (originPoint d) 1)) := by
      have hcdH2 : ContDiff ℝ 2 (Hε (ε j)) := (hHε_cd (hε_pos j)).of_le (by simp)
      have hcdφ2 : ContDiff ℝ 2 φ := hφ_cd.of_le (by simp)
      have hcdφ1 : ContDiff ℝ 1 (deriv φ) := by
        rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at hcdφ2
        exact (contDiff_succ_iff_deriv.1 hcdφ2).2.2
      have hcont_P : Continuous (fun P : KineticPoint d => (P.position, P.velocity)) :=
        continuous_snd.comp (KineticPoint.homeomorphProd d).continuous
      have hcont_W : Continuous (fun P : KineticPoint d => 1 + P.time - c_H * Hε (ε j) (P.position, P.velocity)) :=
        (continuous_const.add (continuous_fst.comp (KineticPoint.homeomorphProd d).continuous)).sub
          (continuous_const.mul (hcdH2.continuous.comp hcont_P))
      have hcont_tr : Continuous (fun P : KineticPoint d => transportF (Hε (ε j)) (P.position, P.velocity)) :=
        (continuousOn_univ.1 (continuousOn_transportF isOpen_univ hcdH2.contDiffOn)).comp hcont_P
      have hcont_hs : ∀ i k : Fin d, Continuous (fun P : KineticPoint d => velHessF (Hε (ε j)) (P.position, P.velocity) i k) :=
        fun i k => (continuousOn_univ.1 (continuousOn_velHessF isOpen_univ hcdH2.contDiffOn i k)).comp hcont_P
      have hcont_g : ∀ i : Fin d, Continuous (fun P : KineticPoint d =>
          classicalGradient (fun w => Hε (ε j) (P.position, w)) P.velocity i) := fun i => by
        have h1 : Continuous (fun z : Vec d × Vec d => fderiv ℝ (Hε (ε j)) z (0, basisVec i)) :=
          ((hcdH2.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiff_const).continuous
        have heq : (fun P : KineticPoint d => classicalGradient (fun w => Hε (ε j) (P.position, w)) P.velocity i) =
            fun P => fderiv ℝ (Hε (ε j)) (P.position, P.velocity) (0, basisVec i) := by
          ext P
          have hinj : HasFDerivAt (fun w : Vec d => (P.position, w))
              (ContinuousLinearMap.inr ℝ (Vec d) (Vec d)) P.velocity :=
            (hasFDerivAt_const P.position P.velocity).prodMk (hasFDerivAt_id P.velocity)
          exact congrArg (fun L => L (basisVec i))
            ((hcdH2.differentiable (by norm_num) _).hasFDerivAt.comp P.velocity hinj).fderiv
        rw [heq]; exact h1.comp hcont_P
      have hmeas_A : ∀ i k : Fin d, Measurable (fun P : KineticPoint d => A' j (P.position, P.velocity) i k) :=
        fun i k => (hA'_meas j i k).comp hcont_P.measurable
      have hmeas_op : Measurable (fun P : KineticPoint d =>
          backwardOperator (fun _t x v => A' j (x, v))
            (fun Q => φ (1 + Q.time - c_H * Hε (ε j) (Q.position, Q.velocity))) P) := by
        have heq : (fun P : KineticPoint d =>
            backwardOperator (fun _t x v => A' j (x, v))
              (fun Q => φ (1 + Q.time - c_H * Hε (ε j) (Q.position, Q.velocity))) P) =
          fun P =>
            deriv φ (1 + P.time - c_H * Hε (ε j) (P.position, P.velocity)) *
              (1 - c_H * (transportF (Hε (ε j)) (P.position, P.velocity) -
                ∑ i : Fin d, ∑ k : Fin d, A' j (P.position, P.velocity) i k *
                  velHessF (Hε (ε j)) (P.position, P.velocity) i k)) -
            deriv (deriv φ) (1 + P.time - c_H * Hε (ε j) (P.position, P.velocity)) * c_H ^ 2 *
              ∑ i : Fin d, ∑ k : Fin d, A' j (P.position, P.velocity) i k *
                (classicalGradient (fun w => Hε (ε j) (P.position, w)) P.velocity i *
                 classicalGradient (fun w => Hε (ε j) (P.position, w)) P.velocity k) := by
          ext P; exact backwardOperator_comp_phi (A' j) c_H hcdφ2 hcdH2 P
        rw [heq]
        have hm1 : Measurable (fun P : KineticPoint d => deriv φ (1 + P.time - c_H * Hε (ε j) (P.position, P.velocity))) :=
          (hcdφ1.continuous.comp hcont_W).measurable
        have hm2 : Measurable (fun P : KineticPoint d => deriv (deriv φ) (1 + P.time - c_H * Hε (ε j) (P.position, P.velocity))) :=
          ((hcdφ1.continuous_deriv (by norm_num)).comp hcont_W).measurable
        have hm_s1 : Measurable (fun P : KineticPoint d =>
            ∑ i : Fin d, ∑ k : Fin d, A' j (P.position, P.velocity) i k *
              velHessF (Hε (ε j)) (P.position, P.velocity) i k) :=
          Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
            (hmeas_A i k).mul (hcont_hs i k).measurable
        have hm_s2 : Measurable (fun P : KineticPoint d =>
            ∑ i : Fin d, ∑ k : Fin d, A' j (P.position, P.velocity) i k *
              (classicalGradient (fun w => Hε (ε j) (P.position, w)) P.velocity i *
               classicalGradient (fun w => Hε (ε j) (P.position, w)) P.velocity k)) :=
          Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
            (hmeas_A i k).mul ((hcont_g i).measurable.mul (hcont_g k).measurable)
        exact (hm1.mul (measurable_const.sub (measurable_const.mul (hcont_tr.measurable.sub hm_s1)))).sub
          ((hm2.mul measurable_const).mul hm_s2)
      exact (hmeas_op.max measurable_const).aestronglyMeasurable
    have hmono : eLpNorm
        (fun P => max (backwardOperator (fun _t x v => A' j (x, v))
          (fun Q => φ (1 + Q.time - c_H * Hε (ε j) (Q.position, Q.velocity))) P) 0)
        (ENNReal.ofReal p) (volume.restrict (backwardCylinder (originPoint d) 1)) ≤
        eLpNorm (E.indicator (fun _ => Cj))
          (ENNReal.ofReal p) (volume.restrict (backwardCylinder (originPoint d) 1)) := by
      refine eLpNorm_mono_ae hf_meas ?_
      rw [ae_restrict_iff' (isOpen_backwardCylinder_origin d).measurableSet]
      exact Filter.Eventually.of_forall hpw
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp_pos).ne'
    have hind := eLpNorm_indicator_const (c := Cj) (μ := volume.restrict (backwardCylinder (originPoint d) 1))
      hE_meas.nullMeasurableSet hp_ne0 ENNReal.ofReal_ne_top
    have hvol : (volume.restrict (backwardCylinder (originPoint d) 1)) E ≤
        ENNReal.ofReal (4 ^ d * (ε j) ^ (4 * d)) := by
      rw [Measure.restrict_apply hE_meas]
      have heq : E ∩ backwardCylinder (originPoint d) 1 =
          {P : KineticPoint d | P ∈ backwardCylinder (originPoint d) 1 ∧
            rho6 (P.position, P.velocity) ≤ (ε j) ^ 6} := by ext P; simp [E, and_comm]
      rw [heq]; exact volume_sublevel_rho6_le (hε_pos j)
    calc eLpNorm (fun P => max (backwardOperator (fun _t x v => A' j (x, v))
            (fun Q => φ (1 + Q.time - c_H * Hε (ε j) (Q.position, Q.velocity))) P) 0)
            (ENNReal.ofReal p) (volume.restrict (backwardCylinder (originPoint d) 1))
        ≤ eLpNorm (E.indicator (fun _ => Cj))
            (ENNReal.ofReal p) (volume.restrict (backwardCylinder (originPoint d) 1)) := hmono
      _ = ‖Cj‖ₑ * ((volume.restrict (backwardCylinder (originPoint d) 1)) E) ^ (1 / (ENNReal.ofReal p).toReal) := hind
      _ ≤ ENNReal.ofReal Cj * (ENNReal.ofReal (4 ^ d * (ε j) ^ (4 * d))) ^ (1 / p) := by
          rw [Real.enorm_eq_ofReal hCj_nn, ENNReal.toReal_ofReal hp_pos.le]
          exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hvol (by positivity)) bot_le
      _ = bound j := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hCj_nn]
          congr 1
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (ε j) (4 * d),
            ← Real.rpow_mul (hε_pos j).le]
          dsimp only [Cj]
          have hpow : (ε j) ^ (α - 2) * (ε j) ^ (((4 * d : ℕ) : ℝ) * (1 / p)) =
              (ε j) ^ (4 * (d : ℝ) / p + α - 2) := by
            rw [← Real.rpow_add (hε_pos j)]; push_cast; ring_nf
          calc C_op * (ε j) ^ (α - 2) * ((4 ^ d : ℝ) ^ (1 / p) * (ε j) ^ (((4 * d : ℕ) : ℝ) * (1 / p)))
              = C_op * (4 ^ d : ℝ) ^ (1 / p) * ((ε j) ^ (α - 2) * (ε j) ^ (((4 * d : ℕ) : ℝ) * (1 / p))) := by ring
            _ = C_op * (4 ^ d : ℝ) ^ (1 / p) * (ε j) ^ (4 * (d : ℝ) / p + α - 2) := by rw [hpow]
  have hbound_zero : Tendsto bound atTop (nhds 0) := by
    have hε_zero : Tendsto ε atTop (nhds 0) := by
      have hadd : Tendsto (fun j : ℕ => (j : ℝ) + 4) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_inv_atTop_zero.comp hadd
    have hrpow_zero : Tendsto (fun j => (ε j) ^ (4 * (d : ℝ) / p + α - 2)) atTop (nhds 0) := by
      have h1 := (Real.continuousAt_rpow_const 0 (4 * (d : ℝ) / p + α - 2) (Or.inr hexp_pos.le)).tendsto.comp hε_zero
      rw [Real.zero_rpow hexp_pos.ne'] at h1
      exact h1
    have hreal_zero : Tendsto (fun j => C_op * (4 ^ d : ℝ) ^ (1 / p) * (ε j) ^ (4 * (d : ℝ) / p + α - 2))
        atTop (nhds 0) := by
      simpa using hrpow_zero.const_mul (C_op * (4 ^ d : ℝ) ^ (1 / p))
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp hreal_zero
    rw [ENNReal.ofReal_zero] at h1
    exact h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_zero (fun _ => bot_le) hle

private theorem U_eq_zero_on_boundary {α C₀ σ R₀ c_min c_H c_norm r : ℝ}
    (hα0 : 0 < α) (hC₀_nn : 0 ≤ C₀) (hσ_pos : 0 < σ) (hR₀_pos : 0 < R₀)
    (hc_H_pos : 0 < c_H) (hc_H_cmin : 1 ≤ c_H * c_min) (hr_pos : 0 < r) (hr_le : r ≤ 1)
    (hprof_H : ∀ z : Vec d × Vec d, z ≠ 0 → c_min * (rho z) ^ α ≤ Hprof α C₀ σ R₀ z)
    (P : KineticPoint d) (hP : P ∈ initialFullLateralBoundary (originPoint d) 1) :
    c_norm * expNegInvGlue ((1 + P.time - c_H * (ramp (1 / 2) 1 (rho6 (P.position, P.velocity) / r ^ 6) *
      Hprof α C₀ σ R₀ (P.position, P.velocity))) / 4) = 0 := by
  rcases hP with ⟨hPcl, hPface⟩
  have hbox_cl : IsClosed {Q : KineticPoint d | -1 ≤ Q.time ∧ Q.time ≤ 0 ∧
      vecNormSq Q.velocity ≤ 1 ∧ vecNormSq Q.position ≤ 1} := by
    have hcont_t :=
      continuous_fst.comp (KineticPoint.homeomorphProd d).continuous
    have hcont_x :=
      (continuous_fst.comp continuous_snd).comp (KineticPoint.homeomorphProd d).continuous
    have hcont_v :=
      (continuous_snd.comp continuous_snd).comp (KineticPoint.homeomorphProd d).continuous
    exact (isClosed_le continuous_const hcont_t).inter
      ((isClosed_le hcont_t continuous_const).inter
        ((isClosed_le (contDiff_vecNormSq.continuous.comp hcont_v) continuous_const).inter
          (isClosed_le (contDiff_vecNormSq.continuous.comp hcont_x) continuous_const)))
  have hsub_cl : backwardCylinder (originPoint d) 1 ⊆
      {Q : KineticPoint d | -1 ≤ Q.time ∧ Q.time ≤ 0 ∧
        vecNormSq Q.velocity ≤ 1 ∧ vecNormSq Q.position ≤ 1} := fun Q hQ => by
    have ht1 : -1 < Q.time := by simpa [originPoint] using hQ.1
    have ht2 := hQ.2.1
    have hv : vecNormSq Q.velocity < 1 := by
      simpa [originPoint, euclideanBall, euclideanSqDist] using hQ.2.2.1
    have hx : vecNormSq Q.position < 1 := by
      simpa [originPoint, euclideanBall, euclideanSqDist, relativePosition] using hQ.2.2.2
    exact ⟨ht1.le, ht2.le, hv.le, hx.le⟩
  have hPbd :=
    closure_minimal hsub_cl hbox_cl hPcl
  have hH_nn : 0 ≤ ramp (1 / 2) 1 (rho6 (P.position, P.velocity) / r ^ 6) * Hprof α C₀ σ R₀ (P.position, P.velocity) := by
    by_cases hz : (P.position, P.velocity) = 0
    · rw [hz, show rho6 (0 : Vec d × Vec d) = 0 by simp [rho6, vecNormSq, vecDot],
        zero_div, ramp_eq_zero (by norm_num) (by norm_num), zero_mul]
    · exact mul_nonneg (ramp_nonneg _ _ _) (Hprof_pos hC₀_nn hσ_pos hR₀_pos hz).le
  have hof_rho1 : 1 ≤ rho6 (P.position, P.velocity) →
      1 + P.time - c_H * (ramp (1 / 2) 1 (rho6 (P.position, P.velocity) / r ^ 6) *
        Hprof α C₀ σ R₀ (P.position, P.velocity)) ≤ 0 := fun hrho1 => by
    have hne : (P.position, P.velocity) ≠ 0 := rho6_pos_iff.1 (by linarith)
    have hr6 : r ^ 6 ≤ 1 := pow_le_one₀ hr_pos.le hr_le
    have hdiv : 1 ≤ rho6 (P.position, P.velocity) / r ^ 6 := (one_le_div (pow_pos hr_pos 6)).2 (by linarith)
    rw [ramp_eq_one (by norm_num) hdiv, one_mul]
    have h1 := hprof_H _ hne
    have hrho_ge1 : 1 ≤ (rho (P.position, P.velocity)) ^ α :=
      Real.one_le_rpow (Real.one_le_rpow hrho1 (by norm_num)) hα0.le
    have hH_ge : c_min ≤ Hprof α C₀ σ R₀ (P.position, P.velocity) := by nlinarith
    nlinarith [hPbd.2.1]
  have hW_le : 1 + P.time - c_H * (ramp (1 / 2) 1 (rho6 (P.position, P.velocity) / r ^ 6) *
      Hprof α C₀ σ R₀ (P.position, P.velocity)) ≤ 0 := by
    rcases hPface with (ht | hv) | hx
    · have ht' : P.time = -1 := by simpa [originPoint] using ht
      linarith [mul_nonneg hc_H_pos.le hH_nn]
    · have hv' : vecNormSq P.velocity = 1 := by
        simpa [originPoint, euclideanSphere, euclideanSqDist] using hv
      exact hof_rho1 (by dsimp only [rho6]; rw [hv']; linarith [vecNormSq_nonneg P.position])
    · have hx' : vecNormSq P.position = 1 := by
        simpa [originPoint, euclideanSphere, euclideanSqDist, relativePosition] using hx
      exact hof_rho1 (by dsimp only [rho6]; rw [hx']; linarith [pow_nonneg (vecNormSq_nonneg P.velocity) 3])
  rw [expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

end

private theorem phiGlue_deriv_props :
    (∀ s, 0 ≤ deriv phiGlue s) ∧
    (∀ s ≤ 2, 0 ≤ deriv (deriv phiGlue) s) ∧
    (∃ M_φ : ℝ, 0 ≤ M_φ ∧ ∀ s ≤ 1, deriv phiGlue s ≤ M_φ) := by
  have hc_norm_pos : 0 < (expNegInvGlue (3 / 16))⁻¹ := inv_pos.2 (expNegInvGlue.pos_of_pos (by norm_num))
  have hexp_diff : Differentiable ℝ expNegInvGlue :=
    (expNegInvGlue.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable (by norm_num)
  have hφ_deriv : ∀ s : ℝ, deriv phiGlue s = ((expNegInvGlue (3 / 16))⁻¹ / 4) * deriv expNegInvGlue (s / 4) := fun s => by
    have h1 : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) s := by simpa using (hasDerivAt_id' s).div_const 4
    have hd := ((hexp_diff (s / 4)).hasDerivAt.comp s h1).const_mul (expNegInvGlue (3 / 16))⁻¹
    change deriv (fun t => (expNegInvGlue (3 / 16))⁻¹ * (expNegInvGlue ∘ fun u => u / 4) t) s = _
    rw [hd.deriv]; ring
  refine ⟨fun s => by rw [hφ_deriv]; exact mul_nonneg (by positivity) (deriv_expNegInvGlue_nonneg _), ?_, ?_⟩
  · intro s hs
    have hfun := funext hφ_deriv
    rw [hfun]
    have hcd1 : ContDiff ℝ 1 (deriv expNegInvGlue) := by
      have h2 : ContDiff ℝ 2 expNegInvGlue :=
        expNegInvGlue.contDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
      rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at h2
      exact (contDiff_succ_iff_deriv.1 h2).2.2
    have h1 : HasDerivAt (fun u : ℝ => u / 4) (1 / 4) s := by simpa using (hasDerivAt_id' s).div_const 4
    have hd := ((hcd1.differentiable (by norm_num) _).hasDerivAt.comp s h1).const_mul ((expNegInvGlue (3 / 16))⁻¹ / 4)
    change 0 ≤ deriv (fun t => ((expNegInvGlue (3 / 16))⁻¹ / 4) * (deriv expNegInvGlue ∘ fun u => u / 4) t) s
    rw [hd.deriv]
    exact mul_nonneg (by positivity) (mul_nonneg (deriv2_expNegInvGlue_nonneg (by linarith)) (by norm_num))
  · have hcont : Continuous (deriv phiGlue) :=
      (contDiff_phiGlue.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_deriv (by norm_num)
    obtain ⟨s_m, _, hs_m⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (zero_le_one (α := ℝ))) hcont.continuousOn
    refine ⟨max 0 (deriv phiGlue s_m), le_max_left _ _, fun s hs => ?_⟩
    by_cases hs0 : s ≤ 0
    · rw [hφ_deriv, deriv_expNegInvGlue_zero_of_nonpos (by linarith), mul_zero]; exact le_max_left _ _
    · push Not at hs0
      exact (hs_m ⟨hs0.le, hs⟩).trans (le_max_right _ _)

section
variable {d : ℕ}

private theorem exists_opSize1_bound {α C₀ σ R₀ Lam : ℝ} (hσ_pos : 0 < σ) (hR₀_pos : 0 < R₀) :
    ∃ M_op : ℝ, 0 ≤ M_op ∧ ∀ z : Vec d × Vec d, rho6 z ≤ 1 →
      |transportF (fun q => ramp (1 / 2) 1 (rho6 q) * Hprof α C₀ σ R₀ q) z| +
        Lam * ∑ i : Fin d, ∑ j : Fin d,
          |velHessF (fun q => ramp (1 / 2) 1 (rho6 q) * Hprof α C₀ σ R₀ q) z i j| ≤ M_op := by
  let B₁ : Set (Vec d × Vec d) := {z | rho6 z ≤ 1}
  have hB₁_comp : IsCompact B₁ := isCompact_of_isClosed_vecNormSq_le
    (isClosed_le contDiff_rho6.continuous continuous_const) zero_le_one fun z hz => by
      have hz' : vecNormSq z.1 + (vecNormSq z.2) ^ 3 ≤ 1 := hz
      have h1 : vecNormSq z.1 ≤ 1 := by linarith [pow_nonneg (vecNormSq_nonneg z.2) 3]
      have h2 : (vecNormSq z.2) ^ 3 ≤ 1 := by linarith [vecNormSq_nonneg z.1]
      have h2' : vecNormSq z.2 ≤ 1 := by
        by_contra hlt; push Not at hlt
        have : (1 : ℝ) ^ 3 < (vecNormSq z.2) ^ 3 := pow_lt_pow_left₀ hlt zero_le_one (by norm_num)
        linarith
      exact ⟨h1, h2'⟩
  have hB₁_ne : B₁.Nonempty := ⟨0, by show rho6 (0 : Vec d × Vec d) ≤ 1; simp [rho6, vecNormSq, vecDot]⟩
  let H1 : Vec d × Vec d → ℝ := fun q => ramp (1 / 2) 1 (rho6 q) * Hprof α C₀ σ R₀ q
  have hH1_cd : ContDiff ℝ (⊤ : ℕ∞) H1 := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      have hev : H1 =ᶠ[nhds (0 : Vec d × Vec d)] 0 := by
        have hlt : rho6 (0 : Vec d × Vec d) < 1 / 2 := by simp [rho6, vecNormSq, vecDot]
        filter_upwards [contDiff_rho6.continuous.continuousAt.eventually (Iio_mem_nhds hlt)] with q hq
        change ramp (1 / 2) 1 (rho6 q) * Hprof α C₀ σ R₀ q = 0
        rw [ramp_eq_zero (by norm_num) hq.le, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact ((contDiff_ramp (1 / 2) 1).comp contDiff_rho6).contDiffAt.mul
        ((contDiffOn_Hprof hσ_pos hR₀_pos).contDiffAt (isOpen_ne.mem_nhds hz))
  let opSize1 : Vec d × Vec d → ℝ := fun z =>
    |transportF H1 z| + Lam * ∑ i : Fin d, ∑ j : Fin d, |velHessF H1 z i j|
  have hopSize1_cont : Continuous opSize1 := by
    have hcd2 : ContDiffOn ℝ 2 H1 Set.univ := (hH1_cd.of_le (by simp)).contDiffOn
    have htr :=
      continuousOn_univ.1 (continuousOn_transportF isOpen_univ hcd2)
    have hhs : ∀ i j : Fin d, Continuous (fun z => velHessF H1 z i j) := fun i j =>
      continuousOn_univ.1 (continuousOn_velHessF isOpen_univ hcd2 i j)
    exact htr.abs.add (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (hhs i j).abs))
  obtain ⟨z_op1, _, hz_op1_max⟩ := hB₁_comp.exists_isMaxOn hB₁_ne hopSize1_cont.continuousOn
  exact ⟨max 0 (opSize1 z_op1), le_max_left _ _, fun z hz => (hz_op1_max hz).trans (le_max_right _ _)⟩

private theorem counterA_props {R₀ Lam : ℝ} (hR₀_pos : 0 < R₀) (hLam_ge1 : 1 ≤ Lam) :
    (∀ i k, Measurable (fun z : Vec d × Vec d => (1 + (Lam - 1) • Bmat R₀ z) i k)) ∧
    (∀ z : Vec d × Vec d, (1 : Mat d) ≤ 1 + (Lam - 1) • Bmat R₀ z ∧
      1 + (Lam - 1) • Bmat R₀ z ≤ Lam • (1 : Mat d)) := by
  refine ⟨fun i k => ?_, fun z => ?_⟩
  · refine measurable_of_isOpen fun Uopen hUo => ?_
    have hcont_ne : ContinuousOn (fun z : Vec d × Vec d => (1 + (Lam - 1) • Bmat R₀ z) i k) ({0}ᶜ) :=
      continuousOn_const.add (continuousOn_const.mul (contDiffOn_Bmat hR₀_pos i k).continuousOn)
    have hsplit : (fun z : Vec d × Vec d => (1 + (Lam - 1) • Bmat R₀ z) i k) ⁻¹' Uopen =
        (({0}ᶜ : Set (Vec d × Vec d)) ∩ (fun z => (1 + (Lam - 1) • Bmat R₀ z) i k) ⁻¹' Uopen) ∪
        (({0} : Set (Vec d × Vec d)) ∩ (fun z => (1 + (Lam - 1) • Bmat R₀ z) i k) ⁻¹' Uopen) := by
      ext z; by_cases hz : z = 0 <;> simp [hz]
    rw [hsplit]
    refine MeasurableSet.union (hcont_ne.isOpen_inter_preimage isOpen_ne hUo).measurableSet ?_
    by_cases h0 : (1 + (Lam - 1) • Bmat R₀ (0 : Vec d × Vec d)) i k ∈ Uopen
    · have heq : ({0} : Set (Vec d × Vec d)) ∩
          (fun z => (1 + (Lam - 1) • Bmat R₀ z) i k) ⁻¹' Uopen = {0} := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage]
        exact ⟨fun h => h.1, fun h => ⟨h, by rwa [h]⟩⟩
      rw [heq]; exact measurableSet_singleton 0
    · have heq : ({0} : Set (Vec d × Vec d)) ∩
          (fun z => (1 + (Lam - 1) • Bmat R₀ z) i k) ⁻¹' Uopen = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl, hm⟩; exact h0 hm
      rw [heq]; exact MeasurableSet.empty
  · have ⟨hB0, hB1⟩ := Bmat_bounds R₀ z
    rw [Matrix.le_iff, sub_zero] at hB0
    rw [Matrix.le_iff] at hB1
    have hL0 := sub_nonneg.2 hLam_ge1
    refine ⟨?_, ?_⟩
    · rw [Matrix.le_iff, add_sub_cancel_left]; exact hB0.smul hL0
    · rw [Matrix.le_iff]
      have heq : Lam • (1 : Mat d) - (1 + (Lam - 1) • Bmat R₀ z) = (Lam - 1) • (1 - Bmat R₀ z) := by
        ext i j
        by_cases h : i = j
        · simp [h]; ring
        · simp [h]
      rw [heq]; exact hB1.smul hL0

private theorem counterAsm_props {R₀ Lam : ℝ} (hR₀_pos : 0 < R₀) (hLam_ge1 : 1 ≤ Lam) (j : ℕ) :
    (∀ i k, ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec d × Vec d =>
      (1 + (ramp (1 / 2) 1 (rho6 z / (((j : ℝ) + 4)⁻¹) ^ 6) * (Lam - 1)) • Bmat R₀ z) i k)) ∧
    (∀ z : Vec d × Vec d,
      (1 : Mat d) ≤ 1 + (ramp (1 / 2) 1 (rho6 z / (((j : ℝ) + 4)⁻¹) ^ 6) * (Lam - 1)) • Bmat R₀ z ∧
      1 + (ramp (1 / 2) 1 (rho6 z / (((j : ℝ) + 4)⁻¹) ^ 6) * (Lam - 1)) • Bmat R₀ z ≤ Lam • (1 : Mat d)) := by
  refine ⟨fun i k => ?_, fun z => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      have hev : (fun q : Vec d × Vec d =>
          (1 + (ramp (1 / 2) 1 (rho6 q / (((j : ℝ) + 4)⁻¹) ^ 6) * (Lam - 1)) • Bmat R₀ q) i k) =ᶠ[nhds 0]
          fun _ => (1 : Mat d) i k := by
        have hcont : ContinuousAt (fun q : Vec d × Vec d => rho6 q / (((j : ℝ) + 4)⁻¹) ^ 6) 0 :=
          (contDiff_rho6.continuous.div_const _).continuousAt
        have hlt : rho6 (0 : Vec d × Vec d) / (((j : ℝ) + 4)⁻¹) ^ 6 < 1 / 2 := by
          simp [rho6, vecNormSq, vecDot]
        filter_upwards [hcont.eventually (Iio_mem_nhds hlt)] with q hq
        rw [ramp_eq_zero (by norm_num) hq.le]; simp
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact contDiffAt_const.add
        ((((contDiff_ramp (1 / 2) 1).comp (contDiff_rho6.div_const _)).contDiffAt.mul contDiffAt_const).mul
          ((contDiffOn_Bmat hR₀_pos i k).contDiffAt (isOpen_ne.mem_nhds hz)))
  · have ⟨hB0, hB1⟩ := Bmat_bounds R₀ z
    rw [Matrix.le_iff, sub_zero] at hB0
    rw [Matrix.le_iff] at hB1
    have hL0 := sub_nonneg.2 hLam_ge1
    have hr0 : 0 ≤ ramp (1 / 2) 1 (rho6 z / (((j : ℝ) + 4)⁻¹) ^ 6) := ramp_nonneg _ _ _
    have hr1 : ramp (1 / 2) 1 (rho6 z / (((j : ℝ) + 4)⁻¹) ^ 6) ≤ 1 := ramp_le_one _ _ _
    have hc0 := mul_nonneg hr0 hL0
    have hc1 : ramp (1 / 2) 1 (rho6 z / (((j : ℝ) + 4)⁻¹) ^ 6) * (Lam - 1) ≤ Lam - 1 := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [Matrix.le_iff, add_sub_cancel_left]; exact hB0.smul hc0
    · rw [Matrix.le_iff]
      set c := ramp (1 / 2) 1 (rho6 z / (((j : ℝ) + 4)⁻¹) ^ 6) * (Lam - 1)
      have heq : Lam • (1 : Mat d) - (1 + c • Bmat R₀ z) =
          (Lam - 1 - c) • (1 : Mat d) + c • (1 - Bmat R₀ z) := by
        ext i j
        by_cases h : i = j
        · simp [h]; ring
        · simp [h]
      rw [heq]; exact (Matrix.PosSemidef.one.smul (by linarith)).add (hB1.smul hc0)

end

/-- Unified elementary proof of Proposition C.1 for all `d ≥ 1` and `1 ≤ p < 4d`. -/
theorem kinetic_aleksandrov_autonomous_counterexample_unified (hd : 1 ≤ d) (p : ℝ) (hp : 1 ≤ p) (hpd : p < 4 * (d : ℝ)) :
    ∃ lam Lam : ℝ, ∃ P₀ : KineticPoint d, ∃ R : ℝ,
      0 < lam ∧ lam ≤ Lam ∧ 0 < R ∧
      ((∃ A : (Vec d × Vec d) → Mat d,
        ∃ U : ℕ → KineticPoint d → ℝ,
          (∀ i k, Measurable (fun z => A z i k)) ∧
          (∀ z, lam • (1 : Mat d) ≤ A z ∧ A z ≤ Lam • (1 : Mat d)) ∧
          (∀ j, ContDiff ℝ (⊤ : ℕ∞)
            (fun q : ℝ × (Vec d × Vec d) =>
              U j ((KineticPoint.equivProd d).symm q))) ∧
          (∀ j P, 0 ≤ U j P) ∧
          (∀ j P, P ∈ initialFullLateralBoundary P₀ R → U j P = 0) ∧
          (∀ j, ∃ P ∈ backwardCylinder P₀ R, (1 / 4 : ℝ) ≤ U j P) ∧
          Tendsto (fun j => eLpNorm
            (fun P => max (backwardOperator (fun _t x v => A (x, v)) (U j) P) 0)
            (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R)))
            atTop (nhds 0)) ∧
       (∃ A : ℕ → (Vec d × Vec d) → Mat d,
        ∃ U : ℕ → KineticPoint d → ℝ,
          (∀ j i k, ContDiff ℝ (⊤ : ℕ∞) (fun z => A j z i k)) ∧
          (∀ j z, lam • (1 : Mat d) ≤ A j z ∧
            A j z ≤ Lam • (1 : Mat d)) ∧
          (∀ j, ContDiff ℝ (⊤ : ℕ∞)
            (fun q : ℝ × (Vec d × Vec d) =>
              U j ((KineticPoint.equivProd d).symm q))) ∧
          (∀ j P, 0 ≤ U j P) ∧
          (∀ j P, P ∈ initialFullLateralBoundary P₀ R → U j P = 0) ∧
          (∀ j, ∃ P ∈ backwardCylinder P₀ R, (1 / 4 : ℝ) ≤ U j P) ∧
          Tendsto (fun j => eLpNorm
            (fun P => max (backwardOperator (fun _t x v => A j (x, v)) (U j) P) 0)
            (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R)))
            atTop (nhds 0))) := by
  have hp_pos : 0 < p := by linarith
  have h4dp := (one_lt_div hp_pos).2 hpd
  obtain ⟨α, hα0, hα1, hexp_pos⟩ : ∃ α : ℝ, 0 < α ∧ α < 1 ∧ 0 < 4 * (d : ℝ) / p + α - 2 := by
    refine ⟨(max 0 (2 - 4 * (d : ℝ) / p) + 1) / 2, ?_, ?_, ?_⟩
    · have := le_max_left (0 : ℝ) (2 - 4 * (d : ℝ) / p); linarith
    · have : max 0 (2 - 4 * (d : ℝ) / p) < 1 := max_lt zero_lt_one (by linarith); linarith
    · have h1 : 2 - 4 * (d : ℝ) / p ≤ max 0 (2 - 4 * (d : ℝ) / p) := le_max_right _ _
      have h2 : max 0 (2 - 4 * (d : ℝ) / p) < 1 := max_lt zero_lt_one (by linarith); linarith
  obtain ⟨C₀, σ, R₀, Lam, c_min, κ, hC₀_nn, hσ_pos, hR₀_ge4, hLam_ge1, hc_min_pos, hκ_pos, hprof⟩ :=
    exists_profile_params hd hα0 hα1
  have hR₀_pos : 0 < R₀ := by linarith
  let A : Vec d × Vec d → Mat d := fun z => 1 + (Lam - 1) • Bmat R₀ z
  let ε : ℕ → ℝ := fun j => ((j : ℝ) + 4)⁻¹
  have hε_pos : ∀ j, 0 < ε j := fun j => inv_pos.2 (by positivity)
  have hε_le : ∀ j, ε j ≤ 1 / 4 := fun j => by
    dsimp only [ε]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) j]
  let A_sm : ℕ → Vec d × Vec d → Mat d := fun j z =>
    1 + (ramp (1 / 2) 1 (rho6 z / (ε j) ^ 6) * (Lam - 1)) • Bmat R₀ z
  obtain ⟨c_H, hc_H_pos, hc_H_cmin, hc_H_κ⟩ :
      ∃ c_H : ℝ, 0 < c_H ∧ 1 ≤ c_H * c_min ∧ 1 ≤ c_H * κ * (2 : ℝ) ^ (α - 2) := by
    refine ⟨max (1 / c_min) (2 ^ (2 - α) / κ) + 1, by positivity, ?_, ?_⟩
    · have h1 : 1 / c_min ≤ max (1 / c_min) (2 ^ (2 - α) / κ) + 1 := by
        linarith [le_max_left (1 / c_min) (2 ^ (2 - α) / κ)]
      have h2 := mul_le_mul_of_nonneg_right h1 hc_min_pos.le
      rwa [one_div_mul_cancel hc_min_pos.ne'] at h2
    · have h1 : 2 ^ (2 - α) / κ ≤ max (1 / c_min) (2 ^ (2 - α) / κ) + 1 := by
        linarith [le_max_right (1 / c_min) (2 ^ (2 - α) / κ)]
      have h2 := mul_le_mul_of_nonneg_right h1 hκ_pos.le
      rw [div_mul_cancel₀ _ hκ_pos.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (α - 2))
      have h2eq : (2 : ℝ) ^ (2 - α) * (2 : ℝ) ^ (α - 2) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
      linarith
  obtain ⟨hφ_d1_nn, hφ_d2_nn, M_φ, hM_φ_nn, hM_φ⟩ := phiGlue_deriv_props
  obtain ⟨M_op, hM_op_nn, hM_op_bd⟩ := exists_opSize1_bound (d := d) (α := α) (C₀ := C₀) (Lam := Lam) hσ_pos hR₀_pos
  let U : ℕ → KineticPoint d → ℝ := counterU α C₀ σ R₀ c_H
  have hHε_cd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec d × Vec d =>
      ramp (1 / 2) 1 (rho6 z / (ε j) ^ 6) * Hprof α C₀ σ R₀ z) := fun j => by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      have hev : (fun q : Vec d × Vec d => ramp (1 / 2) 1 (rho6 q / (ε j) ^ 6) * Hprof α C₀ σ R₀ q) =ᶠ[nhds 0] 0 := by
        have hcont : ContinuousAt (fun q : Vec d × Vec d => rho6 q / (ε j) ^ 6) 0 :=
          (contDiff_rho6.continuous.div_const _).continuousAt
        have hlt : rho6 (0 : Vec d × Vec d) / (ε j) ^ 6 < 1 / 2 := by
          simp [rho6, vecNormSq, vecDot]
        filter_upwards [hcont.eventually (Iio_mem_nhds hlt)] with q hq
        change ramp (1 / 2) 1 (rho6 q / (ε j) ^ 6) * Hprof α C₀ σ R₀ q = 0
        rw [ramp_eq_zero (by norm_num) hq.le, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact ((contDiff_ramp (1 / 2) 1).comp (contDiff_rho6.div_const _)).contDiffAt.mul
        ((contDiffOn_Hprof hσ_pos hR₀_pos).contDiffAt (isOpen_ne.mem_nhds hz))
  have hU_cd : ∀ j, ContDiff ℝ (⊤ : ℕ∞)
      (fun q : ℝ × (Vec d × Vec d) => U j ((KineticPoint.equivProd d).symm q)) := fun j =>
    contDiff_phiGlue.comp ((contDiff_const.add contDiff_fst).sub (contDiff_const.mul ((hHε_cd j).comp contDiff_snd)))
  have hU_nn : ∀ j P, 0 ≤ U j P := fun j P =>
    mul_nonneg (inv_nonneg.2 (expNegInvGlue.nonneg _)) (expNegInvGlue.nonneg _)
  have hU_bdy : ∀ j P, P ∈ initialFullLateralBoundary (originPoint d) 1 → U j P = 0 := fun j P hP =>
    U_eq_zero_on_boundary hα0 hC₀_nn hσ_pos hR₀_pos hc_H_pos hc_H_cmin (hε_pos j) (by linarith [hε_le j])
      (fun z hz => (hprof z hz).1) P hP
  have hU_peak : ∀ j, ∃ P ∈ backwardCylinder (originPoint d) 1, (1 / 4 : ℝ) ≤ U j P := fun j => by
    refine ⟨⟨-(1 / 4 : ℝ), 0, 0⟩, ?_, ?_⟩
    · simp [backwardCylinder, originPoint, euclideanBall, euclideanSqDist, relativePosition,
        vecNormSq, vecDot]; norm_num
    · have hH0 : ramp (1 / 2) 1 (rho6 ((0 : Vec d), (0 : Vec d)) / (ε j) ^ 6) *
          Hprof (d := d) α C₀ σ R₀ (0, 0) = 0 := by
        rw [show rho6 ((0 : Vec d), (0 : Vec d)) = 0 by simp [rho6, vecNormSq, vecDot],
          zero_div, ramp_eq_zero (by norm_num) (by norm_num), zero_mul]
      dsimp only [U, counterU, phiGlue]
      rw [hH0, mul_zero, sub_zero]
      have harg : (1 + -(1 / 4 : ℝ)) / 4 = 3 / 16 := by norm_num
      rw [harg, inv_mul_cancel₀ (expNegInvGlue.pos_of_pos (by norm_num)).ne']
      norm_num
  have hA_meas : ∀ i k, Measurable (fun z : Vec d × Vec d => A z i k) :=
    (counterA_props hR₀_pos hLam_ge1).1
  have hA_bd : ∀ z, (1 : Mat d) ≤ A z ∧ A z ≤ Lam • (1 : Mat d) :=
    (counterA_props hR₀_pos hLam_ge1).2
  have hAsm_cd : ∀ j i k, ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec d × Vec d => A_sm j z i k) :=
    fun j => (counterAsm_props hR₀_pos hLam_ge1 j).1
  have hAsm_bd : ∀ j z, (1 : Mat d) ≤ A_sm j z ∧ A_sm j z ≤ Lam • (1 : Mat d) :=
    fun j => (counterAsm_props hR₀_pos hLam_ge1 j).2
  refine ⟨1, Lam, originPoint d, 1, zero_lt_one, hLam_ge1, zero_lt_one, ?_, ?_⟩
  · refine ⟨A, U, hA_meas, fun z => by rw [one_smul]; exact hA_bd z, hU_cd, hU_nn, hU_bdy, hU_peak, ?_⟩
    exact eLpNorm_tendsto_zero_aux hp_pos hα1 hexp_pos hC₀_nn hσ_pos hR₀_pos hκ_pos
      hc_H_pos hc_H_κ hM_φ_nn hM_op_nn hφ_d1_nn hφ_d2_nn hM_φ
      (fun z hz => (hprof z hz).2) hM_op_bd (fun _ => A) (fun _ => hA_meas) (fun _ => hA_bd) (fun _ _ _ => rfl)
  · refine ⟨A_sm, U, hAsm_cd, fun j z => by rw [one_smul]; exact hAsm_bd j z, hU_cd, hU_nn, hU_bdy, hU_peak, ?_⟩
    exact eLpNorm_tendsto_zero_aux hp_pos hα1 hexp_pos hC₀_nn hσ_pos hR₀_pos hκ_pos
      hc_H_pos hc_H_κ hM_φ_nn hM_op_nn hφ_d1_nn hφ_d2_nn hM_φ
      (fun z hz => (hprof z hz).2) hM_op_bd A_sm (fun j i k => (hAsm_cd j i k).continuous.measurable) hAsm_bd
      (fun j z hge => by
        dsimp only [A_sm]
        have hdiv := (one_le_div (pow_pos (hε_pos j) 6)).2 hge
        rw [ramp_eq_one (by norm_num) hdiv, one_mul])

end HypoellipticAleksandrov.KineticAleksandrov.Counterexample
