module
public import Glennie.Diagonalization
public import Glennie.Sector
public import Glennie.Hilbert
public import Glennie.Covariance
public import Glennie.Theorems.Frames
public import Glennie.Compact.Sections
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Module

@[expose] public section
namespace Glennie.Compact.DefectAndDisplacement
open Glennie Glennie.Compact.Sections
open scoped BigOperators
noncomputable section
set_option autoImplicit false

private theorem norm_map (g : CompactAutomorphism) (x : Albert) : ‖g.equiv x‖ = ‖x‖ := by
  nlinarith [norm_nonneg (g.equiv x), norm_nonneg x, native_norm_sq (g.equiv x),
    native_norm_sq x, g.inner_map x x]

private theorem diag_norm_sq (a b c : ℝ) :
    ‖diagonalAlbert a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [native_norm_sq, inner_self_coordinates]
  simp [diagonalAlbert, octNormSq, Quaternion.normSq_def']

private theorem diag_mul_sq (y : Albert) {t0 t1 t2 t01 t02 t12 q : ℝ}
    (h0 : t0^2 ≤ q) (h1 : t1^2 ≤ q) (h2 : t2^2 ≤ q)
    (h01 : t01^2 ≤ q) (h02 : t02^2 ≤ q) (h12 : t12^2 ≤ q) :
    ‖(⟨t0*y.d0, t1*y.d1, t2*y.d2, t01 • y.o01, t02 • y.o02, t12 • y.o12⟩ : Albert)‖^2 ≤
      q * ‖y‖^2 := by
  have hs (r : ℝ) (v : Octonion) : octNormSq (r • v) = r^2 * octNormSq v := by
    simp [octNormSq, Quaternion.normSq_def', smul_eq_mul]; ring
  simp only [native_norm_sq, inner_self_coordinates, hs]
  nlinarith only [mul_le_mul_of_nonneg_right h0 (sq_nonneg y.d0),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg y.d1),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg y.d2),
    mul_le_mul_of_nonneg_right h01 (octNormSq_nonneg y.o01),
    mul_le_mul_of_nonneg_right h02 (octNormSq_nonneg y.o02),
    mul_le_mul_of_nonneg_right h12 (octNormSq_nonneg y.o12)]

private theorem diag_eq {x : Albert} (hx : IsDiagonal x) :
    x = diagonalAlbert x.d0 x.d1 x.d2 := by
  apply Albert.ext <;> simp [diagonalAlbert, hx.1, hx.2.1, hx.2.2]

theorem jordan_norm (x y : Albert) : ‖jordan x y‖ ≤ ‖x‖ * ‖y‖ := by
  obtain ⟨g, hg⟩ := native_diagonalization x
  set a := (g.equiv x).d0; set b := (g.equiv x).d1; set c := (g.equiv x).d2; set w := g.equiv y
  have hdj : jordan (diagonalAlbert a b c) w =
      ⟨a*w.d0, b*w.d1, c*w.d2, ((a+b)/2) • w.o01, ((a+c)/2) • w.o02, ((b+c)/2) • w.o12⟩ := by
    ext <;> simp [diagonalAlbert, jordan_d0, jordan_d1, jordan_d2, jordan_o01, jordan_o02,
      jordan_o12, octDot_coordinates, octMul, octConj, smul_smul, smul_eq_mul,
      div_eq_mul_inv, add_mul] <;> ring
  have H : ‖jordan (diagonalAlbert a b c) w‖ ≤ ‖diagonalAlbert a b c‖ * ‖w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, diag_norm_sq, hdj]
    exact diag_mul_sq w (by nlinarith) (by nlinarith) (by nlinarith)
      (by nlinarith [sq_nonneg (a - b)]) (by nlinarith [sq_nonneg (a - c)])
      (by nlinarith [sq_nonneg (b - c)])
  rwa [← diag_eq hg, ← g.map_jordan, norm_map, norm_map, norm_map] at H

theorem U_norm (x y : Albert) : ‖U x y‖ ≤ ‖x‖ ^ 2 * ‖y‖ := by
  obtain ⟨g, hg⟩ := native_diagonalization x
  set a := (g.equiv x).d0; set b := (g.equiv x).d1; set c := (g.equiv x).d2; set w := g.equiv y
  have H : ‖U (diagonalAlbert a b c) w‖ ≤ ‖diagonalAlbert a b c‖ ^ 2 * ‖w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, diag_norm_sq, U_diagonal]
    set s := a^2 + b^2 + c^2
    have hm {u v : ℝ} (hu : u^2 ≤ s) (hv : v^2 ≤ s) : (u * v)^2 ≤ s^2 := by
      rw [mul_pow, pow_two s]; exact mul_le_mul hu hv (sq_nonneg v) (by dsimp [s]; positivity)
    have ha : a^2 ≤ s := by dsimp [s]; nlinarith
    have hb : b^2 ≤ s := by dsimp [s]; nlinarith
    have hc : c^2 ≤ s := by dsimp [s]; nlinarith
    exact diag_mul_sq w (by simpa [sq] using hm ha ha) (by simpa [sq] using hm hb hb)
      (by simpa [sq] using hm hc hc) (hm ha hb) (hm ha hc) (hm hb hc)
  rwa [← diag_eq hg, ← g.map_U, norm_map, norm_map, norm_map] at H

private theorem U_sub_base_radius (a b w : Albert) {R : ℝ}
    (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) : ‖U a w - U b w‖ ≤ 2 * R * ‖a - b‖ * ‖w‖ := by
  have hcs (p q : Albert) : ‖crossU p q w‖ ≤ (‖p‖^2 + ‖q‖^2) * ‖w‖ := by
    have hpol : crossU p q w = (1/2 : ℝ) • (U (p + q) w - U (p - q) w) := by
      simp only [crossU, U, jordan_add_left, jordan_add_right, jordan_sub_left, jordan_sub_right,
        jordan_comm q p]; module
    rw [hpol, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have h1 := norm_sub_le (U (p + q) w) (U (p - q) w)
    have h2 := U_norm (p + q) w; have h3 := U_norm (p - q) w
    have h4 := parallelogram_law_with_norm ℝ p q
    nlinarith [norm_nonneg w]
  set p := a + b; set q := a - b
  have hsub : U a w - U b w = (1/2 : ℝ) • crossU p q w := by
    simp only [p, q, U, crossU, jordan_add_left, jordan_add_right, jordan_sub_left,
      jordan_sub_right, jordan_comm b a]; module
  have hcn : ‖crossU p q w‖ ≤ 2 * ‖p‖ * ‖q‖ * ‖w‖ := by
    by_cases hp : p = 0
    · simp [hp, crossU, jordan_zero_left, jordan_zero_right]
    by_cases hq : q = 0
    · simp [hq, crossU, jordan_zero_left, jordan_zero_right]
    have hpos : 0 < ‖p‖ * ‖q‖ := mul_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hq)
    have hsm : crossU (‖q‖ • p) (‖p‖ • q) w = (‖p‖ * ‖q‖) • crossU p q w := by
      simp only [crossU, jordan_smul_left, jordan_smul_right]; module
    have h1 := hcs (‖q‖ • p) (‖p‖ • q)
    rw [hsm, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hpos, abs_of_nonneg (norm_nonneg p),
      abs_of_nonneg (norm_nonneg q)] at h1
    nlinarith
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have : ‖p‖ ≤ 2 * R := (norm_add_le a b).trans (by linarith)
  nlinarith [mul_nonneg (norm_nonneg q) (norm_nonneg w)]

private theorem phi_sub_first_radius (x x' y z : Albert) {R : ℝ} (hR : 0 ≤ R)
    (hx : ‖x‖ ≤ R) (hx' : ‖x'‖ ≤ R) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) :
    |phi x y z - phi x' y z| ≤ 6 * R^8 * ‖x - x'‖ := by
  let F (a : Albert) := U a (U y z) - U y (U a z)
  let H (a : Albert) := U z (jordan a y)
  have hU {u v : Albert} {S : ℝ} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ S) : ‖U u v‖ ≤ R^2 * S :=
    (U_norm u v).trans (by gcongr)
  have hF' : ‖F x'‖ ≤ 2 * R^5 := by
    have := norm_sub_le (U x' (U y z)) (U y (U x' z))
    have := hU hx' (hU hy hz); have := hU hy (hU hx' hz)
    dsimp [F]; linarith
  have hH : ‖H x‖ ≤ R^4 :=
    (hU hz ((jordan_norm x y).trans (mul_le_mul hx hy (norm_nonneg _) hR))).trans_eq (by ring)
  have hdF : ‖F x - F x'‖ ≤ 4 * R^4 * ‖x - x'‖ := by
    have he : F x - F x' = (U x (U y z) - U x' (U y z)) - U y (U x z - U x' z) := by
      simp only [F, U_sub_argument]; abel
    rw [he]
    have h1 := norm_sub_le (U x (U y z) - U x' (U y z)) (U y (U x z - U x' z))
    have h2 : ‖U x (U y z) - U x' (U y z)‖ ≤ 2 * R^4 * ‖x - x'‖ :=
      ((U_sub_base_radius _ _ _ hx hx').trans
        (mul_le_mul_of_nonneg_left (hU hy hz) (by positivity))).trans_eq (by ring)
    have h3 : ‖U y (U x z - U x' z)‖ ≤ 2 * R^4 * ‖x - x'‖ :=
      (hU hy ((U_sub_base_radius _ _ _ hx hx').trans
        (mul_le_mul_of_nonneg_left hz (by positivity)))).trans_eq (by ring)
    linarith
  have hdH : ‖H x - H x'‖ ≤ R^3 * ‖x - x'‖ := by
    have he : H x - H x' = U z (jordan (x - x') y) := by
      simp only [H, jordan_sub_left, U_sub_argument]
    rw [he]
    exact (hU hz ((jordan_norm _ _).trans
      (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))).trans_eq (by ring)
  have hsp : phi x y z - phi x' y z = inner (F x - F x') (H x) + inner (F x') (H x - H x') := by
    change inner (F x) (H x) - inner (F x') (H x') = _
    simp only [inner_sub_left, inner_sub_right]; ring
  rw [hsp]
  have h1 := abs_add_le (inner (F x - F x') (H x)) (inner (F x') (H x - H x'))
  have h2 := abs_real_inner_le_norm (F x - F x') (H x)
  have h3 := abs_real_inner_le_norm (F x') (H x - H x')
  have h4 : ‖F x - F x'‖ * ‖H x‖ ≤ (4 * R^4 * ‖x - x'‖) * R^4 := by gcongr
  have h5 : ‖F x'‖ * ‖H x - H x'‖ ≤ (2 * R^5) * (R^3 * ‖x - x'‖) := by gcongr
  change |inner (F x - F x') (H x)| ≤ _ at h2
  change |inner (F x') (H x - H x')| ≤ _ at h3
  linarith

theorem phi_displacement_18 (x y z x' y' z' : Albert) (R δ : ℝ) (hR : 0 ≤ R)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hx' : ‖x'‖ ≤ R) (hy' : ‖y'‖ ≤ R) (hz' : ‖z'‖ ≤ R)
    (hdx : ‖x - x'‖ ≤ δ) (hdy : ‖y - y'‖ ≤ δ) (hdz : ‖z - z'‖ ≤ δ) :
    |phi x y z - phi x' y' z'| ≤ 18 * R^8 * δ := by
  have h1 := phi_sub_first_radius x x' y z hR hx hx' hy hz
  have h2 : |phi x' y z - phi x' y' z| ≤ 6 * R^8 * ‖y - y'‖ := by
    have : phi x' y z - phi x' y' z = -(phi y x' z - phi y' x' z) := by
      rw [phi_swap_first_two y x', phi_swap_first_two y' x']; ring
    rw [this, abs_neg]; exact phi_sub_first_radius y y' x' z hR hy hy' hx' hz
  have h3 : |phi x' y' z - phi x' y' z'| ≤ 6 * R^8 * ‖z - z'‖ := by
    have : phi x' y' z - phi x' y' z' = -(phi z y' x' - phi z' y' x') := by
      rw [phi_swap_first_third z y' x', phi_swap_first_third z' y' x']; ring
    rw [this, abs_neg]; exact phi_sub_first_radius z z' y' x' hR hz hz' hy' hx'
  have htri : |phi x y z - phi x' y' z'| ≤
      |phi x y z - phi x' y z| + |phi x' y z - phi x' y' z| + |phi x' y' z - phi x' y' z'| := by
    have : phi x y z - phi x' y' z' =
        (phi x y z - phi x' y z) + (phi x' y z - phi x' y' z) + (phi x' y' z - phi x' y' z') := by ring
    rw [this]; exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have hR8 : 0 ≤ 6 * R^8 := by positivity
  nlinarith

theorem native_compatible_defect_response
    {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Ring M] [Algebra ℝ M]
    (jE : E →ₗ[ℝ] E →ₗ[ℝ] E) (f : Albert →ₗᵢ[ℝ] E)
    (hE : ∀ a b, ‖jE a b‖ ≤ ‖a‖ * ‖b‖)
    (hUE : ∀ a b, ‖(2 : ℝ) • jE a (jE a b) - jE (jE a a) b‖ ≤ ‖a‖^2 * ‖b‖)
    (ρ : E →ₗ[ℝ] M) (τ : M →ₗ[ℝ] ℝ)
    (hj : ∀ a b, ρ (jE a b) = (1/2 : ℝ) • (ρ a * ρ b + ρ b * ρ a))
    (hB : ∀ a b, Inner.inner ℝ a b = τ (ρ a * ρ b))
    (hcyclic : ∀ a b : M, τ (a * b) = τ (b * a))
    (μ R : ℝ) (hμ : 0 ≤ μ) (hR : 0 ≤ R)
    (hdef : ∀ a b : Albert, ‖f (jordan a b) - jE (f a) (f b)‖ ≤ μ * ‖a‖ * ‖b‖)
    (x y z : Albert) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) :
    |phi x y z| ≤ 38 * μ * R^9 := by
  let QE (a b : E) : E := (2 : ℝ) • jE a (jE a b) - jE (jE a a) b
  have hQsub (a b c : E) : QE a (b - c) = QE a b - QE a c := by
    simp only [QE, map_sub]; module
  have hQ (a b : Albert) : ‖f (U a b) - QE (f a) (f b)‖ ≤ 6 * μ * ‖a‖^2 * ‖b‖ := by
    let D (u v : Albert) := f (jordan u v) - jE (f u) (f v)
    let t1 := D a (jordan a b); let t2 := jE (f a) (D a b)
    let t3 := D (jordan a a) b; let t4 := jE (D a a) (f b)
    have hex : f (U a b) - QE (f a) (f b) = (2:ℝ) • t1 + (2:ℝ) • t2 - t3 - t4 := by
      simp only [U, QE, t1, t2, t3, t4, D, map_sub, map_smul, LinearMap.sub_apply]; module
    have h1 : ‖t1‖ ≤ μ * ‖a‖^2 * ‖b‖ :=
      ((hdef _ _).trans (mul_le_mul_of_nonneg_left (jordan_norm _ _) (by positivity))).trans_eq (by ring)
    have h2 : ‖t2‖ ≤ μ * ‖a‖^2 * ‖b‖ := by
      have := (hE (f a) (D a b)).trans (mul_le_mul_of_nonneg_left (hdef a b) (norm_nonneg _))
      rw [f.norm_map] at this; exact this.trans_eq (by ring)
    have h3 : ‖t3‖ ≤ μ * ‖a‖^2 * ‖b‖ :=
      ((hdef _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (jordan_norm _ _) hμ) (norm_nonneg _))).trans_eq (by ring)
    have h4 : ‖t4‖ ≤ μ * ‖a‖^2 * ‖b‖ := by
      have := (hE (D a a) (f b)).trans (mul_le_mul_of_nonneg_right (hdef a a) (norm_nonneg _))
      rw [f.norm_map] at this; exact this.trans_eq (by ring)
    have ht : ‖(2:ℝ) • t1 + (2:ℝ) • t2 - t3 - t4‖ ≤ 2 * ‖t1‖ + 2 * ‖t2‖ + ‖t3‖ + ‖t4‖ := by
      have := norm_sub_le ((2:ℝ) • t1 + (2:ℝ) • t2 - t3) t4
      have := norm_sub_le ((2:ℝ) • t1 + (2:ℝ) • t2) t3
      have := norm_add_le ((2:ℝ) • t1) ((2:ℝ) • t2)
      norm_num [norm_smul] at *; linarith
    rw [hex]; linarith
  have hnest (u v w : Albert) :
      ‖f (U u (U v w)) - QE (f u) (QE (f v) (f w))‖ ≤ 12 * μ * ‖u‖^2 * ‖v‖^2 * ‖w‖ := by
    let A := f (U u (U v w)) - QE (f u) (f (U v w))
    let B := QE (f u) (f (U v w) - QE (f v) (f w))
    have he : f (U u (U v w)) - QE (f u) (QE (f v) (f w)) = A + B := by
      dsimp [A, B]; rw [hQsub (f u) (f (U v w))]; abel
    have hA : ‖A‖ ≤ 6 * μ * ‖u‖^2 * ‖v‖^2 * ‖w‖ :=
      ((hQ _ _).trans (mul_le_mul_of_nonneg_left (U_norm _ _) (by positivity))).trans_eq (by ring)
    have hB : ‖B‖ ≤ 6 * μ * ‖u‖^2 * ‖v‖^2 * ‖w‖ := by
      have := (hUE (f u) _).trans (mul_le_mul_of_nonneg_left (hQ v w) (sq_nonneg _))
      rw [f.norm_map] at this; exact this.trans_eq (by ring)
    rw [he]; linarith [norm_add_le A B]
  let FA := U x (U y z) - U y (U x z)
  let FE := QE (f x) (QE (f y) (f z)) - QE (f y) (QE (f x) (f z))
  let HA := U z (jordan x y); let HE := QE (f z) (jE (f x) (f y))
  have hF : ‖f FA - FE‖ ≤ 24 * μ * ‖x‖^2 * ‖y‖^2 * ‖z‖ := by
    have he : f FA - FE = (f (U x (U y z)) - QE (f x) (QE (f y) (f z))) -
        (f (U y (U x z)) - QE (f y) (QE (f x) (f z))) := by simp only [FA, FE, map_sub]; module
    rw [he]
    have h1 := norm_sub_le (f (U x (U y z)) - QE (f x) (QE (f y) (f z)))
      (f (U y (U x z)) - QE (f y) (QE (f x) (f z)))
    have := hnest x y z; have := hnest y x z; linarith
  have hH : ‖f HA - HE‖ ≤ 7 * μ * ‖z‖^2 * ‖x‖ * ‖y‖ := by
    let A := f (U z (jordan x y)) - QE (f z) (f (jordan x y))
    let B := QE (f z) (f (jordan x y) - jE (f x) (f y))
    have he : f HA - HE = A + B := by simp only [HA, HE, A, B, hQsub]; abel
    have hA : ‖A‖ ≤ 6 * μ * ‖z‖^2 * ‖x‖ * ‖y‖ :=
      ((hQ _ _).trans (mul_le_mul_of_nonneg_left (jordan_norm _ _) (by positivity))).trans_eq (by ring)
    have hB : ‖B‖ ≤ μ * ‖z‖^2 * ‖x‖ * ‖y‖ := by
      have := (hUE (f z) _).trans (mul_le_mul_of_nonneg_left (hdef x y) (sq_nonneg _))
      rw [f.norm_map] at this; exact this.trans_eq (by ring)
    rw [he]; linarith [norm_add_le A B]
  have hnH : ‖f HA‖ ≤ ‖z‖^2 * ‖x‖ * ‖y‖ := by
    rw [f.norm_map]
    exact ((U_norm _ _).trans (mul_le_mul_of_nonneg_left (jordan_norm _ _) (sq_nonneg _))).trans_eq (by ring)
  have hnF : ‖FE‖ ≤ 2 * ‖x‖^2 * ‖y‖^2 * ‖z‖ := by
    have h1 : ‖QE (f x) (QE (f y) (f z))‖ ≤ ‖x‖^2 * ‖y‖^2 * ‖z‖ := by
      have := (hUE (f x) (QE (f y) (f z))).trans (mul_le_mul_of_nonneg_left (hUE (f y) (f z)) (sq_nonneg _))
      simp only [f.norm_map] at this; exact this.trans_eq (by ring)
    have h2 : ‖QE (f y) (QE (f x) (f z))‖ ≤ ‖y‖^2 * ‖x‖^2 * ‖z‖ := by
      have := (hUE (f y) (QE (f x) (f z))).trans (mul_le_mul_of_nonneg_left (hUE (f x) (f z)) (sq_nonneg _))
      simp only [f.norm_map] at this; exact this.trans_eq (by ring)
    have := norm_sub_le (QE (f x) (QE (f y) (f z))) (QE (f y) (QE (f x) (f z)))
    dsimp [FE]; linarith
  have hnull : Inner.inner ℝ FE HE = 0 := by
    have hρQ (a b : E) : ρ (QE a b) = ρ a * ρ b * ρ a := by
      simp only [QE, map_sub, map_smul, hj, smul_mul_assoc, mul_smul_comm, mul_add, add_mul,
        smul_add, smul_smul, mul_assoc]; module
    rw [hB]
    set a := ρ (f x); set b := ρ (f y); set c := ρ (f z)
    set P := a * b * c; set Q := b * a * c
    have h2 : (2 : ℝ) • (ρ FE * ρ HE) = P * Q * P + P * Q * Q - Q * P * P - Q * P * Q := by
      simp only [FE, HE, P, Q, map_sub, hρQ, hj, smul_mul_assoc, mul_smul_comm, mul_add, add_mul,
        sub_mul, smul_add, smul_sub, smul_smul, mul_assoc]; module
    have c1 : τ (P * Q * P) = τ (Q * P * P) := by simpa [mul_assoc] using hcyclic P (Q * P)
    have c2 : τ (P * Q * Q) = τ (Q * P * Q) := by simpa [mul_assoc] using hcyclic (P * Q) Q
    have hz : τ ((2 : ℝ) • (ρ FE * ρ HE)) = 0 := by rw [h2]; simp only [map_add, map_sub, c1, c2]; ring
    rw [map_smul, smul_eq_mul] at hz; linarith
  have hsp : phi x y z = Inner.inner ℝ (f FA - FE) (f HA) + Inner.inner ℝ FE (f HA - HE) := by
    have hphi : phi x y z = Inner.inner ℝ (f FA) (f HA) - Inner.inner ℝ FE HE := by
      rw [hnull, sub_zero, f.inner_map_map]; exact (hilbert_inner_eq_native FA HA).symm
    rw [hphi, _root_.inner_sub_left (f FA) FE, _root_.inner_sub_right FE (f HA) HE]; ring
  rw [hsp]
  have h1 := abs_add_le (Inner.inner ℝ (f FA - FE) (f HA)) (Inner.inner ℝ FE (f HA - HE))
  have h2 := abs_real_inner_le_norm (f FA - FE) (f HA)
  have h3 := abs_real_inner_le_norm FE (f HA - HE)
  have h4 : ‖f FA - FE‖ * ‖f HA‖ ≤ (24 * μ * ‖x‖^2 * ‖y‖^2 * ‖z‖) * (‖z‖^2 * ‖x‖ * ‖y‖) := by gcongr
  have h5 : ‖FE‖ * ‖f HA - HE‖ ≤ (2 * ‖x‖^2 * ‖y‖^2 * ‖z‖) * (7 * μ * ‖z‖^2 * ‖x‖ * ‖y‖) := by gcongr
  have h6 : 38 * μ * ‖x‖^3 * ‖y‖^3 * ‖z‖^3 ≤ 38 * μ * R^3 * R^3 * R^3 := by gcongr
  linarith

theorem frame_encoder_norm_le (p : Fin 3 → Albert) (hp : Frame p) :
    ‖encoder p‖ ≤ Real.sqrt 2 := by
  have hs : ‖encoder p‖^2 = 2 := (native_norm_sq _).trans (frame_encoder_norm p hp)
  have hr : (Real.sqrt (2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [norm_nonneg (encoder p), Real.sqrt_nonneg (2:ℝ)]

theorem defect_lower_of_frame_bound {T : Affine20.Triple}
    {w ε μ : ℝ} (hws : |w - 2 * phiOf T| ≤ 12 * ε)
    (hphi : |phiOf T| ≤ 38 * μ * (Real.sqrt 2)^9) :
    (|w| - 12 * ε) / (1216 * Real.sqrt 2) ≤ μ := by
  have hpow : (Real.sqrt (2:ℝ))^9 = 16 * Real.sqrt 2 := by
    calc (Real.sqrt (2:ℝ))^9 = ((Real.sqrt (2:ℝ))^2)^4 * Real.sqrt 2 := by ring
      _ = 16 * Real.sqrt 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have htri : |w| - 12 * ε ≤ 2 * |phiOf T| := by
    have : |w| ≤ |w - 2 * phiOf T| + |2 * phiOf T| := by
      simpa using abs_add_le (w - 2 * phiOf T) (2 * phiOf T)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at this; linarith
  rw [hpow] at hphi
  have hr : 0 < Real.sqrt (2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  rw [div_le_iff₀ (by positivity)]; nlinarith

theorem diagonalN_defect_response {n : ℕ}
    (f : Albert →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (μ R : ℝ) (hμ : 0 ≤ μ) (hR : 0 ≤ R)
    (hdef : ∀ a b : Albert,
      ‖f (jordan a b) - WithLp.toLp 2 (fun i => f a i * f b i)‖ ≤ μ * ‖a‖ * ‖b‖)
    (x y z : Albert) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) :
    |phi x y z| ≤ 38 * μ * R^9 := by
  let jE : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    { toFun := fun a =>
        { toFun := fun b => WithLp.toLp 2 (fun i => a i * b i)
          map_add' := fun b c => by ext i; exact mul_add (a i) (b i) (c i)
          map_smul' := fun r b => by ext i; exact mul_left_comm (a i) r (b i) }
      map_add' := fun a b => LinearMap.ext fun c => by ext i; exact add_mul (a i) (b i) (c i)
      map_smul' := fun r a => LinearMap.ext fun c => by ext i; exact mul_assoc r (a i) (c i) }
  have hE (a b : EuclideanSpace ℝ (Fin n)) : ‖jE a b‖ ≤ ‖a‖ * ‖b‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq b, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have ha : (a i)^2 ≤ ‖a‖^2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (sq_le_sq₀ (norm_nonneg (a i)) (norm_nonneg a)).mpr (PiLp.norm_apply_le a i)
    change (a i * b i)^2 ≤ ‖a‖^2 * (b i)^2; rw [mul_pow]; gcongr
  have hUE (a b : EuclideanSpace ℝ (Fin n)) :
      ‖(2:ℝ) • jE a (jE a b) - jE (jE a a) b‖ ≤ ‖a‖^2 * ‖b‖ := by
    have hs : (2:ℝ) • jE a (jE a b) - jE (jE a a) b = jE a (jE a b) := by
      ext i; change 2 * (a i * (a i * b i)) - (a i * a i) * b i = a i * (a i * b i); ring
    rw [hs]
    exact ((hE a _).trans (mul_le_mul_of_nonneg_left (hE a b) (norm_nonneg _))).trans_eq (by ring)
  let ρ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun a i => a i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let τ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun a => ∑ i, a i, map_add' := fun _ _ => Finset.sum_add_distrib,
      map_smul' := fun r a => by simp [Finset.mul_sum] }
  exact native_compatible_defect_response jE f hE hUE ρ τ
    (fun a b => by funext i; change a i * b i = (1/2:ℝ) * (a i * b i + b i * a i); ring)
    (fun a b => by change (∑ i, b i * a i) = ∑ i, a i * b i; exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
    (fun a b => by dsimp [τ]; simp_rw [mul_comm]) μ R hμ hR hdef x y z hx hy hz

theorem represented_defect_response
    {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedRing N] [NormedAlgebra ℝ N]
    (jE : E →ₗ[ℝ] E →ₗ[ℝ] E) (f : Albert →ₗᵢ[ℝ] E)
    (ρ : E →ₗᵢ[ℝ] N) (τ : N →ₗ[ℝ] ℝ)
    (hj : ∀ a b, ρ (jE a b) = (1/2 : ℝ) • (ρ a * ρ b + ρ b * ρ a))
    (hB : ∀ a b, Inner.inner ℝ a b = τ (ρ a * ρ b))
    (hcyclic : ∀ a b : N, τ (a * b) = τ (b * a))
    (μ R : ℝ) (hμ : 0 ≤ μ) (hR : 0 ≤ R)
    (hdef : ∀ a b : Albert, ‖f (jordan a b) - jE (f a) (f b)‖ ≤ μ * ‖a‖ * ‖b‖)
    (x y z : Albert) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) :
    |phi x y z| ≤ 38 * μ * R^9 := by
  have hE (a b : E) : ‖jE a b‖ ≤ ‖a‖ * ‖b‖ := by
    rw [← ρ.norm_map (jE a b), hj, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have := norm_add_le (ρ a * ρ b) (ρ b * ρ a)
    have := norm_mul_le (ρ a) (ρ b); have := norm_mul_le (ρ b) (ρ a)
    simp only [ρ.norm_map] at *; linarith
  have hUE (a b : E) : ‖(2:ℝ) • jE a (jE a b) - jE (jE a a) b‖ ≤ ‖a‖^2 * ‖b‖ := by
    rw [← ρ.norm_map]
    have hsw : ρ ((2:ℝ) • jE a (jE a b) - jE (jE a a) b) = ρ a * ρ b * ρ a := by
      simp only [map_sub, map_smul, hj, smul_mul_assoc, mul_smul_comm, mul_add, add_mul,
        smul_add, smul_smul, mul_assoc]; module
    rw [hsw]
    have := (norm_mul_le (ρ a * ρ b) (ρ a)).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le (ρ a) (ρ b)) (norm_nonneg _))
    simp only [ρ.norm_map] at this; exact this.trans_eq (by ring)
  exact native_compatible_defect_response jE f hE hUE ρ.toLinearMap τ hj hB hcyclic
    μ R hμ hR hdef x y z hx hy hz

end
end Glennie.Compact.DefectAndDisplacement
