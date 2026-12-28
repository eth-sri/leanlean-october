module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Basic

@[expose] public noncomputable section

open Filter Topology

namespace DOZZ.Proofs

/-- The rational function of the Ward identity: `g(x) = x (x − 1)/(z − x)`. -/
def bpzG (z x : ℂ) : ℂ := x * (x - 1) / (z - x)

/-- The open region away from `0`, `1`, `z`. -/
def bpzReg (z : ℂ) : Set ℂ := {x | x ≠ 0 ∧ x ≠ 1 ∧ x ≠ z}

variable {t : ℝ} {w : ℂ} {m r : ℝ} {z : ℂ} (hm : 0 < m) {c ξ y x : ℂ} (hr : 0 ≤ r)

theorem bpz_rpow_neg_two (ht : 0 ≤ t) : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
  simp

theorem bpz_rpow_neg_two_nonneg (ht : 0 ≤ t) : 0 ≤ t ^ (-2 : ℝ) :=
  Real.rpow_nonneg ht _

/-- Comparison of `X` with the singular weight `1 + t ^ (-2)`, in polynomial form. -/
theorem bpz_le_mul_one_add_rpow {X K : ℝ} (ht : 0 < t) (h : X * t ^ 2 ≤ K * (t ^ 2 + 1)) :
    X ≤ K * (1 + t ^ (-2 : ℝ)) := by
  rw [bpz_rpow_neg_two ht.le, show K * (1 + (t ^ 2)⁻¹) = K * (t ^ 2 + 1) / t ^ 2 by field_simp, le_div_iff₀ (by positivity)]
  assumption

theorem bpz_norm_sub_ge : ‖x - c‖ - ‖y - x‖ ≤ ‖y - c‖ := by
  calc _ = ‖ y - c  - (y - x)‖ - ‖y - x‖ := by simp
    _ ≤ _ := by grind [norm_sub_le]

theorem norm_bpzG_eq : ‖bpzG z ξ‖ = ‖ξ‖ * ‖ξ - 1‖ / ‖ξ - z‖ := by
  simp [bpzG, norm_sub_rev z ξ]

theorem contDiffAt_bpzG (h : ξ ≠ z) {n : WithTop ℕ∞} : ContDiffAt ℝ n (bpzG z) ξ := ((contDiffAt_id.mul (contDiffAt_id.sub contDiffAt_const)).div (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.2 h.symm)).restrict_scalars ℝ

/-- Growth of `g` relative to the distance to `z`; there are no exceptional points. -/
theorem norm_bpzG_le (hξ : ξ ≠ z) :
    ‖bpzG z ξ‖ ≤ (1 + ‖z‖) * (1 + ‖z - 1‖) * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) * ‖ξ - z‖ := by
  have ht  := norm_pos_iff.2 (sub_ne_zero.2 hξ)
  have h : ‖ξ‖ * ‖ξ - 1‖ ≤ (1 + ‖z‖) * (1 + ‖z - 1‖) * (‖ξ - z‖ ^ 2 + 1) := by
      have ha : 0 ≤ ‖z‖ := norm_nonneg _
      have hb : 0 ≤ ‖z - 1‖ := norm_nonneg _
      exact (mul_le_mul (norm_le_norm_sub_add ..) (norm_sub_le_norm_sub_add_norm_sub ..) (norm_nonneg _) (by positivity)).trans (by
              linarith [mul_nonneg ha (sq_nonneg (‖ξ - z‖ - 1 / 2)),
                mul_nonneg hb (sq_nonneg (‖ξ - z‖ - 1 / 2)),
                mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖ξ - z‖)])
  rw [bpz_rpow_neg_two ht.le, norm_bpzG_eq, div_le_iff₀ ht]
  have e : (1 + ‖z‖) * (1 + ‖z - 1‖) * (1 + (‖ξ - z‖ ^ 2)⁻¹) * ‖ξ - z‖ * ‖ξ - z‖ =
      (1 + ‖z‖) * (1 + ‖z - 1‖) * (‖ξ - z‖ ^ 2 + 1) := by
    field_simp
  linarith

theorem bpz_exists_norm_bpzG_div_le :
    ∃ A , 0 ≤ A ∧ ∀ ξ , ξ ≠ z → ξ ≠ 0 → ξ ≠ 1 →
      ‖bpzG z ξ‖ / ‖ξ - z‖ + ‖bpzG z ξ‖ / ‖ξ‖ + ‖bpzG z ξ‖ / ‖ξ - 1‖ ≤
        A * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by
  refine ⟨(1 + ‖z‖) * (1 + ‖z - 1‖) + (1 + ‖z - 1‖) + (1 + ‖z‖), by positivity,
    fun ξ hξz hξ0 hξ1 => ?_⟩
  have h1 : ‖bpzG z ξ‖ / ‖ξ - z‖ ≤ (1 + ‖z‖) * (1 + ‖z - 1‖) * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by
    rw [div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hξz))]
    exact norm_bpzG_le hξz
  have h2 : ‖bpzG z ξ‖ / ‖ξ‖ ≤ (1 + ‖z - 1‖) * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by
      have ht  := norm_pos_iff.2 (sub_ne_zero.2 hξz)
      have hb : 0 ≤ ‖z - 1‖ := norm_nonneg _
      apply bpz_le_mul_one_add_rpow ht
      rw [norm_bpzG_eq, show ‖ξ‖ * ‖ξ - 1‖ / ‖ξ - z‖ / ‖ξ‖ * ‖ξ - z‖ ^ 2 = ‖ξ - 1‖ * ‖ξ - z‖ by field_simp]
      exact (mul_le_mul_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub ..) ht.le).trans (by linarith [mul_nonneg hb (sq_nonneg (‖ξ - z‖ - 1 / 2))])
  have h3 : ‖bpzG z ξ‖ / ‖ξ - 1‖ ≤ (1 + ‖z‖) * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by
      have ht  := norm_pos_iff.2 (sub_ne_zero.2 hξz)
      have hq  := norm_pos_iff.2 (sub_ne_zero.2 hξ1)
      have ha : 0 ≤ ‖z‖ := norm_nonneg _
      apply bpz_le_mul_one_add_rpow ht
      rw [norm_bpzG_eq, show ‖ξ‖ * ‖ξ - 1‖ / ‖ξ - z‖ / ‖ξ - 1‖ * ‖ξ - z‖ ^ 2 = ‖ξ‖ * ‖ξ - z‖ by field_simp]
      exact (mul_le_mul_of_nonneg_right (norm_le_norm_sub_add ξ z) ht.le).trans (by linarith [mul_nonneg ha (sq_nonneg (‖ξ - z‖ - 1 / 2))])
  linarith

/-- A fixed smooth bump on `ℂ`: `1` on the closed unit disc and `0` outside the disc of
radius `2`. -/
def bpzBump : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The underlying function `ψ` of the fixed bump `bpzBump`. -/
def bpzPsi : ℂ → ℝ := bpzBump

theorem contDiff_bpzPsi : ContDiff ℝ (⊤ : ℕ∞) bpzPsi := bpzBump.contDiff

theorem bpzPsi_eq_one (h : ‖w‖ ≤ 1) : bpzPsi w = 1 :=
  bpzBump.one_of_mem_closedBall (by simpa [bpzBump] using h)

theorem bpzPsi_eq_zero (h : 2 ≤ ‖w‖) : bpzPsi w = 0 :=
  bpzBump.zero_of_le_dist (by simpa [bpzBump] using h)

theorem hasCompactSupport_bpzPsi : HasCompactSupport bpzPsi := bpzBump.hasCompactSupport

theorem fderiv_bpzPsi_eq_zero (h : 2 < ‖w‖) : fderiv ℝ bpzPsi w = 0 := by
  rw [(show bpzPsi =ᶠ[𝓝 w] fun _ => (0 : ℝ) by filter_upwards [ (isOpen_lt continuous_const continuous_norm).mem_nhds h ] with v hv using bpzPsi_eq_zero hv.le).fderiv_eq]
  simp

/-- The rescaled and recentred bump `x ↦ ψ (r (x − c))`. -/
def bpzBumpAt (r : ℝ) (c x : ℂ) : ℝ := bpzPsi (r • (x - c))

theorem contDiff_bpzBumpAt : ContDiff ℝ (⊤ : ℕ∞) (bpzBumpAt r c) :=
  contDiff_bpzPsi.comp (by fun_prop)

theorem bpzBumpAt_nonneg : 0 ≤ bpzBumpAt r c x := bpzBump.nonneg

theorem bpzBumpAt_le_one : bpzBumpAt r c x ≤ 1 := bpzBump.le_one

include hr

theorem bpzBumpAt_eq_one (h : r * ‖x - c‖ ≤ 1) :
    bpzBumpAt r c x = 1 := by
  apply bpzPsi_eq_one
  grind [norm_smul, Real.norm_of_nonneg]

theorem bpzBumpAt_eq_zero (h : 2 ≤ r * ‖x - c‖) :
    bpzBumpAt r c x = 0 := by
  apply bpzPsi_eq_zero
  grind [norm_smul, Real.norm_of_nonneg]

/-- The gradient of a rescaled bump is controlled by the inverse distance to its centre. -/
theorem norm_fderiv_bpzBumpAt_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ w, ‖fderiv ℝ bpzPsi w‖ ≤ C) (hx : x ≠ c) :
    ‖fderiv ℝ (bpzBumpAt r c) x‖ ≤ 2 * C / ‖x - c‖ := by
  rw [(show HasFDerivAt (bpzBumpAt r c) ((fderiv ℝ bpzPsi _).comp (r • ContinuousLinearMap.id ℝ ℂ)) x from ((contDiff_bpzPsi.differentiable (by simp)) _).hasFDerivAt.comp x (((hasFDerivAt_id x).sub_const c).const_smul r)).fderiv]
  by_cases h2 : 2 < r * ‖x - c‖
  · rw [fderiv_bpzPsi_eq_zero (by grind [norm_smul, Real.norm_of_nonneg])]
    simp
    positivity
  · calc ‖(fderiv ℝ bpzPsi (r • (x - c))).comp (r • ContinuousLinearMap.id ℝ ℂ)‖ ≤ C * r := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
            refine mul_le_mul (hC _) ?_ (norm_nonneg _) hC0
            calc _ = ‖r‖ * ‖ContinuousLinearMap.id ℝ ℂ‖ :=
                  norm_smul _ _
              _ ≤ r := by
                  rw [Real.norm_of_nonneg hr]
                  norm_num)
      _ ≤ 2 * C / ‖x - c‖ := by
          rw [le_div_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hx))]
          nlinarith

omit hr

/-- The cutoff at scale `m`: the product of the three inner cutoffs `1 - ψ(m (x - c))`, for
`c ∈ {z, 0, 1}`, and the outer cutoff `ψ(x / m)`. -/
def bpzCut (m : ℝ) (z x : ℂ) : ℝ :=
  (1 - bpzBumpAt m z x) * (1 - bpzBumpAt m 0 x) * (1 - bpzBumpAt m 1 x) * bpzBumpAt m⁻¹ 0 x

/-- The cutoff sequence
`χ_n(x) = (1 − ψ(m (x − z))) (1 − ψ(m x)) (1 − ψ(m (x − 1))) ψ(x / m)` with `m = n + 1`. -/
def bpzCutoffSeq (z : ℂ) (n : ℕ) : ℂ → ℝ := bpzCut ((n : ℝ) + 1) z

theorem contDiff_bpzCut : ContDiff ℝ (⊤ : ℕ∞) (bpzCut m z) := by
  have h r c : ContDiff ℝ _ fun x => 1 - bpzBumpAt r c x := contDiff_const.sub (contDiff_bpzBumpAt (r := r) (c := c))
  exact (((h m z).mul (by fun_prop)).mul (by fun_prop)).mul (contDiff_bpzBumpAt (r := m⁻¹) (c := 0))

theorem bpzCut_nonneg : 0 ≤ bpzCut m z x := by
  have h r c : 0 ≤ 1 - bpzBumpAt r c x := sub_nonneg.2  bpzBumpAt_le_one 
  exact mul_nonneg (mul_nonneg (mul_nonneg (h ..) (h ..)) (h ..))  bpzBumpAt_nonneg 

theorem bpzCut_le_one : bpzCut m z x ≤ 1 := by
  have h r c : 0 ≤ 1 - bpzBumpAt r c x := sub_nonneg.2  bpzBumpAt_le_one 
  have h' r c : 1 - bpzBumpAt r c x ≤ 1 := by grind [bpzBumpAt_nonneg]
  exact (mul_le_of_le_one_left  bpzBumpAt_nonneg  ((mul_le_of_le_one_left (h ..) ((mul_le_of_le_one_left (h ..) (h' ..)).trans (h' ..))).trans (h' ..))).trans  bpzBumpAt_le_one 

theorem bpzCut_eq_zero_of_le_z (hm : 0 ≤ m) (h : m * ‖x - z‖ ≤ 1) :
    bpzCut m z x = 0 := by
  grind [bpzCut, bpzBumpAt_eq_one]

include hm in
theorem bpzCut_eq_one_of_far (h1 : 2 ≤ m * ‖x - z‖) (h2 : 2 ≤ m * ‖x‖) (h3 : 2 ≤ m * ‖x - 1‖) (h4 : ‖x‖ ≤ m) : bpzCut m z x = 1 := by
  grind [bpzCut, bpzBumpAt_eq_zero, bpzBumpAt_eq_one, inv_nonneg, sub_zero, inv_mul_le_iff₀]

theorem tsupport_bpzCut_subset {m : ℝ} (hm : 0 < m) (z : ℂ) :
    tsupport (bpzCut m z) ⊆
      {x | 1 ≤ m * ‖x - z‖ ∧ 1 ≤ m * ‖x‖ ∧ 1 ≤ m * ‖x - 1‖ ∧ ‖x‖ ≤ 2 * m} :=
  closure_minimal (by
      intro x hx
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_contra h
        exact hx (bpzCut_eq_zero_of_le_z hm.le (by linarith))
      · by_contra h
        exact hx (by
            have h' : m * ‖x - 0‖ ≤ 1 := by simpa using (not_le.1 h).le
            grind [bpzCut, bpzBumpAt_eq_one])
      · by_contra h
        exact hx (by simp [bpzCut, bpzBumpAt_eq_one hm.le (by linarith)])
      · by_contra h
        exact hx (by
            simp [bpzCut, bpzBumpAt_eq_zero (inv_nonneg.2 hm.le) (by
                rw [sub_zero, inv_mul_eq_div, le_div_iff₀ hm]
                linarith)])) (by
      have h1 : IsClosed {x  | 1 ≤ m * ‖x - z‖} := isClosed_le continuous_const (by fun_prop)
      have h2 : IsClosed {x : ℂ | 1 ≤ m * ‖x‖} := isClosed_le continuous_const (by fun_prop)
      have h3 : IsClosed {x : ℂ | 1 ≤ m * ‖x - 1‖} := isClosed_le continuous_const (by fun_prop)
      have h4 : IsClosed {x : ℂ | ‖x‖ ≤ 2 * m} := isClosed_le (by fun_prop) continuous_const
      exact h1.inter (h2.inter (h3.inter h4)))

include hm

theorem tsupport_bpzCut_subset_reg :
    tsupport (bpzCut m z) ⊆ bpzReg z := by
  intro x hx
  obtain ⟨h1, h2, h3, -⟩ := tsupport_bpzCut_subset hm z hx
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    norm_num at h2
  · rintro rfl
    norm_num at h3
  · rintro rfl
    norm_num at h1

theorem hasCompactSupport_bpzCut : HasCompactSupport (bpzCut m z) :=
  (isCompact_closedBall (0 : ℂ) (2 * m)).of_isClosed_subset (isClosed_tsupport _) fun x hx => by
    simpa using (tsupport_bpzCut_subset hm z hx).2.2.2

omit hm

theorem bpz_norm_fderiv_mul_le {f g : ℂ → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hf1 : |f x| ≤ 1) (hg1 : |g x| ≤ 1) :
    ‖fderiv ℝ (fun y => f y * g y) x‖ ≤ ‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖ := by
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  calc _ ≤ _ := (norm_add_le _ _).trans (Eq.trans_le (by simp [norm_smul]) (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hf1)
(mul_le_of_le_one_left (norm_nonneg _) hg1)))
    _ = _ := add_comm _ _

theorem bpz_norm_fderiv_one_sub_bumpAt :
    ‖fderiv ℝ (fun y => 1 - bpzBumpAt r c y) ξ‖ = ‖fderiv ℝ (bpzBumpAt r c) ξ‖ := by
  rw [fderiv_const_sub, norm_neg]

theorem bpz_abs_one_sub_bumpAt_le : |1 - bpzBumpAt r c x| ≤ 1 := by
  grind [bpzBumpAt_le_one, bpzBumpAt_nonneg]

theorem bpz_abs_bumpAt_le : |bpzBumpAt r c x| ≤ 1 := by
  grind [bpzBumpAt_nonneg, bpzBumpAt_le_one]

theorem bpz_mul_ofReal_eq_smul {a : ℂ} : a * r = r • a := by
  rw [Complex.real_smul, mul_comm]

include hm in
theorem contDiff_bpzG_mul_bpzCut :
    ContDiff ℝ (⊤ : ℕ∞)  fun x => bpzG z x *  bpzCut m z x   := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = z
  · subst hξ
    have hev : (fun x => bpzG ξ x * (bpzCut m ξ x : ℂ)) =ᶠ[𝓝 ξ] fun _ => (0 : ℂ) := by
      have hmem : {x  | m * ‖x - ξ‖ < 1} ∈ 𝓝 ξ :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
      filter_upwards [hmem] with x hx
      simp [bpzCut_eq_zero_of_le_z hm.le hx.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact (contDiffAt_bpzG hξ).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (contDiff_bpzCut  ).contDiffAt)

/-- The truncated function. -/
theorem contDiff_bpzG_mul_cutoff (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)  fun x => bpzG z x *  bpzCutoffSeq z n x   :=
  contDiff_bpzG_mul_bpzCut (Nat.cast_add_one_pos n)

/-- Uniform gradient bound for the truncations, at any scale `m > 0`. -/
theorem bpz_exists_norm_fderiv_bpzG_mul_bpzCut_le :
    ∃ A , 0 ≤ A ∧ ∀ m , 0 < m → ∀ ξ , ξ ≠ z →
      ‖fderiv ℝ (fun x => bpzG z x * (bpzCut m z x)) ξ‖ ≤ A * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := (show ∃ C , 0 ≤ C ∧ ∀ w, ‖fderiv ℝ bpzPsi w‖ ≤ C by
      obtain ⟨C, hC⟩ := (contDiff_bpzPsi.continuous_fderiv (by simp)).bounded_above_of_compact_support
        (hasCompactSupport_bpzPsi.fderiv ℝ)
      exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩)
  obtain ⟨A₁, hA₁0, hA₁⟩ := (show ∃ A , 0 ≤ A ∧ ∀ ξ : ℂ, ξ ≠ z → ‖fderiv ℝ (bpzG z) ξ‖ ≤ A * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) by
      refine ⟨1 + ‖z * (z - 1)‖, by positivity, fun ξ hξ => ?_⟩
      have h : ‖fderiv ℝ (bpzG z) ξ‖ ≤ 1 + ‖z * (z - 1)‖ * ‖ξ - z‖ ^ (-2 : ℝ) := by
          rw [(show HasDerivAt _ (-1 + z * (z - 1) / (z - ξ) ^ 2) ξ by
              have hd  := sub_ne_zero.2 hξ.symm
              have h1 : HasDerivAt (fun y : ℂ => y * (y - 1)) _ ξ :=
                (hasDerivAt_id ξ).mul ((hasDerivAt_id ξ).sub_const 1)
              have h2 : HasDerivAt (fun y : ℂ => z - y) _ ξ := (hasDerivAt_id ξ).const_sub z
              refine (h1.div h2 hd).congr_deriv ?_
              grind).complexToReal_fderiv.fderiv, norm_smul, norm_one, mul_one]
          exact (norm_add_le ..).trans_eq (by simp [norm_sub_rev z ξ, div_eq_mul_inv])
      grind [bpz_rpow_neg_two_nonneg, norm_nonneg])
  obtain ⟨A₂, hA₂0, hA₂⟩ := bpz_exists_norm_bpzG_div_le (z := z)
  refine ⟨A₁ + 4 * C * A₂, by positivity, fun m hm ξ hξ => ?_⟩
  have h1 : ‖fderiv ℝ (fun x => bpzG z x * (bpzCut m z x : ℂ)) ξ‖ ≤ ‖fderiv ℝ (bpzG z) ξ‖ + ‖bpzG z ξ‖ * ‖fderiv ℝ (bpzCut m z) ξ‖ := by
      rw [funext fun x => bpz_mul_ofReal_eq_smul, ((((contDiff_bpzCut (m := m) (z := z)).differentiable (by simp)) ξ).hasFDerivAt.fun_smul ((contDiffAt_bpzG hξ (n := (⊤ : ℕ∞))).differentiableAt (by simp)).hasFDerivAt).fderiv]
      calc ‖bpzCut m z ξ • fderiv ℝ (bpzG z) ξ + (fderiv ℝ (bpzCut m z) ξ).smulRight (bpzG z ξ)‖ ≤ |bpzCut m z ξ| * ‖fderiv ℝ (bpzG z) ξ‖ +
              ‖fderiv ℝ (bpzCut m z) ξ‖ * ‖bpzG z ξ‖ := (norm_add_le _ _).trans_eq (by simp [norm_smul])
        _ ≤ ‖fderiv ℝ (bpzG z) ξ‖ + ‖bpzG z ξ‖ * ‖fderiv ℝ (bpzCut m z) ξ‖ := by
            rw [abs_of_nonneg (bpzCut_nonneg (m := m) (z := z) (x := ξ)), mul_comm ‖fderiv ℝ (bpzCut m z) ξ‖]
            grind [add_le_add, mul_le_of_le_one_left, bpzCut_le_one]
  have hg' := hA₁ ξ hξ
  have hs : 0 ≤ ‖ξ - z‖ ^ (_ : ℝ) := bpz_rpow_neg_two_nonneg (norm_nonneg _)
  by_cases h01 : ξ = 0 ∨ ξ = 1
  · rw [show bpzG .. = 0 by
        rcases h01 with rfl | rfl
        · simp [bpzG]
        · simp [bpzG], norm_zero, zero_mul, add_zero] at h1
    have : 0 ≤ 4 * C * A₂ * (1 + ‖ξ - z‖ ^ (-2 : ℝ)) := by positivity
    linarith
  · push Not at h01
    obtain ⟨h0, h1'⟩ := h01
    have hdiv := hA₂ ξ hξ h0 h1'
    have hx : 0 ≤ ‖bpzG z ξ‖ / ‖ξ - z‖ := by positivity
    have hw : 0 ≤ ‖bpzG z ξ‖ / ‖ξ - 1‖ := by positivity
    have h2 : ‖bpzG z ξ‖ * ‖fderiv ℝ (bpzCut m z) ξ‖ ≤
        2 * C * (2 * (A₂ * (1 + ‖ξ - z‖ ^ (-2 : ℝ)))) := by
      calc ‖bpzG z ξ‖ * ‖fderiv ℝ (bpzCut m z) ξ‖
          ≤ ‖bpzG z ξ‖ * (2 * C * (1 / ‖ξ - z‖ + 2 / ‖ξ‖ + 1 / ‖ξ - 1‖)) :=
            mul_le_mul_of_nonneg_left (by
          have hB r c : Differentiable ℝ (bpzBumpAt r c) := (contDiff_bpzBumpAt (r := r) (c := c)).differentiable (by simp)
          have hF r c : DifferentiableAt ℝ (fun y => 1 - bpzBumpAt ..) ξ := ((hB r c) ξ).const_sub 1
          have hd12  := (hF m z).mul (hF m 0)
          have v12 : |(1 - bpzBumpAt m z ξ) * (1 - bpzBumpAt m 0 ξ)| ≤ 1 := by
            rw [abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) (bpz_abs_one_sub_bumpAt_le)).trans
              (bpz_abs_one_sub_bumpAt_le)
          have v123 : |(1 - bpzBumpAt m z ξ) * (1 - bpzBumpAt m 0 ξ) * (1 - bpzBumpAt m 1 ξ)| ≤ 1 := by
            rw [abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _) v12).trans (bpz_abs_one_sub_bumpAt_le)
          calc ‖fderiv ℝ (bpzCut m z) ξ‖ ≤ 2 * C / ‖ξ - z‖ + 2 * C / ‖ξ‖ + 2 * C / ‖ξ - 1‖ + 2 * C / ‖ξ‖ := ((bpz_norm_fderiv_mul_le (hd12.mul (hF m 1)) ((hB m⁻¹ 0) ξ) v123 (bpz_abs_bumpAt_le)).trans (add_le_add ((bpz_norm_fderiv_mul_le hd12 (hF m 1) v12 (bpz_abs_one_sub_bumpAt_le)).trans (add_le_add (bpz_norm_fderiv_mul_le (hF m z) (hF m 0) (bpz_abs_one_sub_bumpAt_le)
                                                   (bpz_abs_one_sub_bumpAt_le)) le_rfl)) le_rfl)).trans (add_le_add (add_le_add (add_le_add (by
              rw [bpz_norm_fderiv_one_sub_bumpAt]
              exact norm_fderiv_bpzBumpAt_le hm.le hC0 hC hξ) (by
              rw [bpz_norm_fderiv_one_sub_bumpAt]
              simpa using norm_fderiv_bpzBumpAt_le hm.le hC0 hC h0)) (by
              rw [bpz_norm_fderiv_one_sub_bumpAt]
              exact norm_fderiv_bpzBumpAt_le hm.le hC0 hC h1')) (by simpa using norm_fderiv_bpzBumpAt_le (inv_nonneg.2 hm.le) hC0 hC h0))
            _ = 2 * C * (1 / ‖ξ - z‖ + 2 / ‖ξ‖ + 1 / ‖ξ - 1‖) := by ring) (norm_nonneg _)
        _ = 2 * C * (‖bpzG z ξ‖ / ‖ξ - z‖ + 2 * (‖bpzG z ξ‖ / ‖ξ‖) +
              ‖bpzG z ξ‖ / ‖ξ - 1‖) := by ring
        _ ≤ 2 * C * (2 * (A₂ * (1 + ‖ξ - z‖ ^ (-2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-- A gradient bound with the singular weight yields a difference-quotient bound for points that
are close compared to their distance to `z`. -/
theorem bpz_norm_sub_le_near {H : ℂ → ℂ} {A : ℝ} (hA0 : 0 ≤ A) (hH : Differentiable ℝ H) (hA : ∀ ξ , ξ ≠ z → ‖fderiv ℝ H ξ‖ ≤ A * (1 + ‖ξ - z‖ ^ (-2 : ℝ))) (hx : x ≠ z) (hxy : ‖x - y‖ ≤ ‖x - z‖ / 2) :
    ‖H x - H y‖ ≤ 4 * A * (1 + ‖x - z‖ ^ (-2 : ℝ)) * ‖x - y‖ := by
  have ht : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hys : y ∈ Metric.closedBall x (‖x - z‖ / 2) := by
    grind [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  have hbound : ∀ w ∈ Metric.closedBall x (‖x - z‖ / 2),
      ‖fderiv ℝ H w‖ ≤ A * (1 + 4 * ‖x - z‖ ^ (-2 : ℝ)) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hwz : ‖x - z‖ / 2 ≤ ‖w - z‖ := by
      have := bpz_norm_sub_ge (x := x) (y := w) (c := z)
      linarith
    have hwz0 : w ≠ z := by
      rintro rfl
      simp at hwz
      linarith
    exact (hA w hwz0).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (by
rw [bpz_rpow_neg_two (by positivity), bpz_rpow_neg_two ht.le]
exact (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hwz 2)).trans_eq (by ring))) hA0)
  rw [norm_sub_rev _]
  exact (((convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le (fun w _ => hH w) hbound (Metric.mem_closedBall_self (by positivity)) hys).trans_eq (by rw [norm_sub_rev y x])).trans (by grind [mul_le_mul_of_nonneg_right])

theorem bpz_norm_bpzG_mul_bpzCut_le :
    ‖bpzG z x * (bpzCut m z x)‖ ≤ ‖bpzG z x‖ := by
  grind [norm_mul, Complex.norm_real, Real.norm_of_nonneg, bpzCut_nonneg, mul_le_of_le_one_right, bpzCut_le_one]

end DOZZ.Proofs
