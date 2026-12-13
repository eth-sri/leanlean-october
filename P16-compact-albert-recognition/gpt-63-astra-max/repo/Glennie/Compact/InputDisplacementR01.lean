/- Simultaneous bounds on both multiplication operators: after diagonalizing,
they act on the six orthogonal blocks by real scalar multipliers. -/
module
public import Glennie.Diagonalization
public import Glennie.Covariance
import Mathlib.Tactic.GRewrite

public section
namespace Glennie.Compact.NativeNormKernel
set_option maxHeartbeats 500000

private theorem norm_map (g : CompactAutomorphism) (x : Albert) : ‖g.equiv x‖ = ‖x‖ :=
  norm_eq_of_maps g.equiv.toLinearMap g.map_trace g.map_jordan x

private theorem diagonal_jordan (a b c : ℝ) (y : Albert) :
    jordan (diagonalAlbert a b c) y =
      ⟨a*y.d0,b*y.d1,c*y.d2,((a+b)/2) • y.o01,((a+c)/2) • y.o02,((b+c)/2) • y.o12⟩ := by
  ext <;> simp [diagonalAlbert,jordan_coord,oct_coord,smul_eq_mul] <;> ring

private theorem U_diagonal (a b c : ℝ) (z : Albert) :
    U (diagonalAlbert a b c) z =
      ⟨a^2*z.d0,b^2*z.d1,c^2*z.d2,(a*b) • z.o01,
        (a*c) • z.o02,(b*c) • z.o12⟩ := by
  ext
  all_goals simp [U, diagonalAlbert, jordan_coord, oct_coord, smul_smul, smul_eq_mul]
  all_goals ring

private theorem multiplier (y : Albert) (a b c u v w q : ℝ)
    (ha : a^2 ≤ q) (hb : b^2 ≤ q) (hc : c^2 ≤ q)
    (hu : u^2 ≤ q) (hv : v^2 ≤ q) (hw : w^2 ≤ q) :
    ‖(⟨a*y.d0,b*y.d1,c*y.d2,u • y.o01,v • y.o02,w • y.o12⟩ : Albert)‖^2 ≤ q*‖y‖^2 := by
  have := octNormSq_nonneg y.o01
  have := octNormSq_nonneg y.o02
  have := octNormSq_nonneg y.o12
  simp only [native_norm_sq,inner_self_coordinates,octNormSq_smul,mul_pow]
  grw [ha,hb,hc,hu,hv,hw]; ring_nf; rfl

private theorem bounds (x y : Albert) :
    ‖jordan x y‖ ≤ ‖x‖ * ‖y‖ ∧ ‖U x y‖ ≤ ‖x‖ ^ 2 * ‖y‖ := by
  obtain ⟨g,hg⟩ := native_diagonalization x
  rw [← norm_map g (jordan x y), ← norm_map g (U x y),g.map_jordan,g.map_U,
    ← norm_map g x,← norm_map g y,← diagonalAlbert_eq _ hg]
  generalize (g.equiv x).d0 = a, (g.equiv x).d1 = b, (g.equiv x).d2 = c
  have e : ‖diagonalAlbert a b c‖^2 = a^2+b^2+c^2 := by
    simp [native_norm_sq,inner_self_coordinates,diagonalAlbert,octNormSq,Quaternion.normSq_def']
  constructor <;> apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <;> rw [mul_pow,e]
  · rw [diagonal_jordan]
    apply multiplier <;> nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  · rw [U_diagonal]
    apply multiplier <;> apply sq_le_sq' <;>
      nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c),sq_nonneg (a+b),sq_nonneg (a+c),sq_nonneg (b+c)]

theorem jordan_norm (x y) : ‖jordan x y‖ ≤ ‖x‖ * ‖y‖ := (bounds x y).1
theorem U_norm (x y) : ‖U x y‖ ≤ ‖x‖ ^ 2 * ‖y‖ := (bounds x y).2

/-- Balance arguments in the polarization formula via the parallelogram law. -/
private theorem sharp (x y w : Albert) : ‖crossU x y w‖ ≤ 2*‖x‖*‖y‖*‖w‖ := by
  have h (a b : Albert) : ‖crossU a b w‖ ≤ (‖a‖^2+‖b‖^2)*‖w‖ := by
    rw [show crossU a b w = (1/2:ℝ) • (U (a+b) w-U (a-b) w) by
      simp only [crossU,U,jordan_add_left,jordan_add_right,jordan_sub_left,jordan_sub_right,
        jordan_comm b a]; module,norm_smul,Real.norm_eq_abs]
    grw [norm_sub_le,U_norm,U_norm]
    norm_num; rw [← add_mul,parallelogram_law_with_norm ℝ]; ring_nf; rfl
  by_cases hx : x = 0
  · simp [hx,crossU]
  by_cases hy : y = 0
  · simp [hy,crossU]
  have e : crossU (‖y‖ • x) (‖x‖ • y) w = (‖x‖ * ‖y‖) • crossU x y w := by
    simp only [crossU,jordan_smul_left,jordan_smul_right]; module
  have k := h (‖y‖ • x) (‖x‖ • y)
  simp only [e,norm_smul,Real.norm_eq_abs,abs_mul,abs_norm] at k
  apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))
  linarith only [k]

theorem U_diff (a b w : Albert) :
    ‖U a w - U b w‖ ≤ (‖a‖+‖b‖)*‖a-b‖*‖w‖ := by
  rw [show U a w-U b w = (1/2:ℝ) • crossU (a+b) (a-b) w by
    simp only [crossU,U,jordan_add_left,jordan_add_right,jordan_sub_left,jordan_sub_right,
      jordan_comm b a]; module,norm_smul,Real.norm_eq_abs]
  grw [sharp,norm_add_le]; norm_num; ring_nf; rfl

set_option maxHeartbeats 700000

open scoped InnerProductSpace

theorem pairing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c d : E) :
    |⟪a,b⟫_ℝ-⟪c,d⟫_ℝ| ≤ ‖a-c‖*‖b‖ + ‖c‖*‖b-d‖ := by
  refine (abs_sub_le _ ⟪c,b⟫_ℝ _).trans ?_
  rw [← _root_.inner_sub_left, ← _root_.inner_sub_right]
  exact add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)

theorem phi_displacement_18 (x y z x' y' z' : Albert) (R δ : ℝ) (hR : 0 ≤ R)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hx' : ‖x'‖ ≤ R) (hy' : ‖y'‖ ≤ R) (hz' : ‖z'‖ ≤ R)
    (hdx : ‖x-x'‖ ≤ δ) (hdy : ‖y-y'‖ ≤ δ) (hdz : ‖z-z'‖ ≤ δ) :
    |phi x y z-phi x' y' z'| ≤ 18*R^8*δ := by
  have hd := (norm_nonneg _).trans hdx
  have third {a b c d : Albert} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hc : ‖c‖ ≤ R)
      (he : ‖d‖ ≤ R) (ht : ‖c-d‖ ≤ δ) : |phi a b c-phi a b d| ≤ 6*R^8*δ := by
    let F := fun v => U a (U b v)-U b (U a v)
    have bound v : ‖F v‖ ≤ 2*R^4*‖v‖ := by
      unfold F; grw [norm_sub_le,U_norm,U_norm,U_norm,U_norm,ha,hb]; ring_nf; rfl
    have e : F c - F d = F (c-d) := by simp only [F,U,jordan_sub_right,smul_sub]; abel
    change |inner (F c) _ - inner (F d) _| ≤ _
    simp only [← hilbert_inner_eq_native]
    grw [pairing,e,bound,U_norm,bound,U_diff,jordan_norm,ht,hc,he,ha,hb,he]
    ring_nf; rfl
  have a := third hz hy hx hx' hdx
  have b := third hz hx' hy hy' hdy
  rw [phi_swap_first_third x,phi_swap_first_third x',neg_sub_neg,abs_sub_comm] at a
  rw [phi_swap_first_third y,phi_swap_first_third y',phi_swap_first_two x' y,
    phi_swap_first_two x' y',neg_neg,neg_neg] at b
  have c := third hx' hy' hz hz' hdz
  linarith [abs_sub_le (phi x y z) (phi x' y z) (phi x' y' z'),
    abs_sub_le (phi x' y z) (phi x' y' z) (phi x' y' z')]
end Glennie.Compact.NativeNormKernel
