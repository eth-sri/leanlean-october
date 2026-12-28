module

public import OAI.NumberTheory.DirichletL.Hecke.DyadicControl
public import OAI.NumberTheory.DirichletL.Hecke.DeletionDerivative

public section

namespace OAI

open Metric Complex

open scoped Classical

namespace SevenEighths.HeckePrimeDyadicControl

open HeckeFamily HeckeLogarithmicInput HeckeLogarithmic HeckeFiniteDeletion HeckeDeletionBounds

variable (e : ℝ) (he : 0<e) (he' : e<1/1000)
include he he'

theorem buffered_original_control :
    ∃ B : ℝ, 0≤B ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (hχ : ∀ j, (χ j).residue ≠ 1) (T a : ℝ) (i : ℕ),
      2<T → 51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*T) < a+2*e →
      ∀ (j : ι) (t : ℝ), |t| ≤ (3*i+2 : ℕ)*T →
      ∀ z ∈ closedBall (2 +t*Complex.I) (2-a-8*e),
        ‖logDeriv (LFunction (χ j)) z‖ ≤ B*Real.log (complexity (χ j) t) +
          localBound (1/2)*Real.log ((radical (χ j).modulus).absNorm) := by
  obtain ⟨B,hB,hbound⟩ := show ∃ B : ℝ, 0≤B ∧ ∀ (χ : Character), χ.residue ≠ 1 → ∀ a t : ℝ, 1/2≤a → a≤1 → (∀ z ∈ ball ((2 : ℂ)+t*Complex.I) (2-a-2*e), LFunction χ z ≠ 0) → ∀ z ∈ closedBall ((2 : ℂ)+t*Complex.I) (2-a-8*e), ‖logDeriv (LFunction χ) z‖ ≤ B*Real.log (complexity χ t) + localBound (1/2)*Real.log ((radical χ.modulus).absNorm : ℝ) by
      obtain ⟨Dp,B,_,hB,hprimitive⟩ := HeckeLogarithmicActual.disk_control e 1 he he' (by norm_num)
      refine ⟨B,hB,?_⟩
      intro χ hχ a t ha ha' hzero z hz
      obtain ⟨ψ,_,hp,hn,hmask⟩ := exists_primitive_character χ
      have hregular : regular ψ = LFunction ψ := regular_eq_nonprincipal ψ (fun h => hχ ((principal_iff_of_mask χ ψ hmask).mpr h))
      have hzeroψ : ∀ w ∈ ball ((2 : ℂ)+t*Complex.I) (2-a-2*e), regular ψ w ≠ 0 := by
        intro w hw
        rw [hregular]
        intro hh
        apply hzero w hw
        rw [LFunction_eq_of_mask_nonprincipal χ ψ hmask hχ (by linarith [LogarithmicControl.disk_re_gt hw]), hh, zero_mul]
      have hbound := (hprimitive ψ hp a t ha ha' hzeroψ).2 z hz
      rw [hregular] at hbound
      have hz2 : z ∈ ball ((2 : ℂ)+t*Complex.I) (2-a-2*e) :=
        closedBall_subset_ball (by linarith) hz
      have hzre : 1/2 ≤ z.re := by
        linarith [LogarithmicControl.disk_re_gt hz2]
      have hzpos : 0 < z.re := by linarith
      have hQ : complexity ψ t ≤ complexity χ t := by
        unfold complexity
        gcongr
      have hc0 : 0 < complexity ψ t := (Real.exp_pos 1).trans_le (complexity_ge_exp ψ t)
      rw [show logDeriv (LFunction χ) z = logDeriv (LFunction ψ) z + logDeriv (factors χ.modulus ψ) z by
          rw [(logDeriv_congr_nhds (by
              filter_upwards [(Complex.isOpen_re_gt 0).mem_nhds hzpos] with z hz
              exact LFunction_eq_of_mask_nonprincipal χ ψ hmask hχ hz)).self_of_nhds]
          exact logDeriv_fun_mul z (by simpa [hregular] using hzeroψ z hz2) (factors_ne_zero _ _ hzpos)
            (LFunction_entire_nonprincipal ψ (fun h => hχ ((principal_iff_of_mask χ ψ hmask).mpr h)) z) (factors_differentiable _ _ z)]
      apply (norm_add_le _ _).trans
      exact add_le_add (hbound.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hc0 hQ) hB)) (HeckeDeletionDerivative.factors_logDeriv_norm (1/2) (by norm_num)
            χ.modulus ψ hzre)
  refine ⟨B,hB,?_⟩
  intro ι _ χ hχ T a i hT ha ha' hmax j t ht z hz
  exact hbound _ (hχ j) a t (by linarith) ha'
    (fun w hw => HeckeDetectorZeros.nonzero_on_buffered_disk χ hχ T a e i hT ha he
      hmax j t ht (ball_subset_closedBall hw)) z hz

theorem buffered_rectangle_control :
    ∃ B : ℝ, 0≤B ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (hχ : ∀ j, (χ j).residue≠1) (T a : ℝ) (i : ℕ),
      2<T → 51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*T)<a+2*e →
      ∀ (j : ι) (z : ℂ), a+8*e≤z.re → z.re≤2 →
      |z.im|≤(3*i+2 : ℕ)*T →
      LFunction (χ j) z≠0 ∧
      ‖logDeriv (LFunction (χ j)) z‖≤
        B*Real.log (complexity (χ j) ((3*i+2 : ℕ)*T)) +
          localBound (1/2)*Real.log ((radical (χ j).modulus).absNorm) := by
  obtain ⟨B,hB,hbound⟩ := buffered_original_control e he he'
  refine ⟨B,hB,?_⟩
  intro ι _ χ hχ T a i hT ha ha' hmax j z hzl hzr hzi
  have hz6 : z ∈ closedBall ((2 : ℂ)+z.im*I) (2-a-8*e) := by
    rw [mem_closedBall,dist_eq_norm]
    rw [show z-(2+z.im*I)=(z.re-2 : ℝ) by apply Complex.ext <;> simp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    linarith
  refine ⟨HeckeDetectorZeros.nonzero_on_buffered_disk χ hχ T a e i hT ha he
    hmax j z.im hzi (closedBall_subset_closedBall (by linarith) hz6), ?_⟩
  apply (hbound χ hχ T a i hT ha ha' hmax j z.im hzi z hz6).trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ hB
  apply Real.log_le_log ((Real.exp_pos 1).trans_le (complexity_ge_exp _ _))
  unfold complexity
  rw [abs_of_nonneg (show 0 ≤ (3*i+2 : ℕ)*T by positivity)]
  gcongr
