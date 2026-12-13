module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.NearFull
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.OscillationContractionGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.PropagationBlockTaylor
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.QuadraticCalculusVelocity
import Mathlib.Tactic
import PDEFoundation.Geometry.EuclideanBall.Topology
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.Borel

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder
open PDE Real

variable {d : ℕ}

section
open Set MeasureTheory
/-- A single density threshold gives the source three-quarter cap lower bound. -/
theorem near_full_threshold (d : ℕ) (hd : 1 ≤ d) (Lam p C_A : ℝ) (hp : 1 ≤ p) :
    ∃ eta : ℝ, 0 < eta ∧ eta < 1 ∧
      ∀ lam : ℝ, 0 < lam → lam ≤ Lam →
      ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
      ∀ (P₀ : KineticPoint d) (R ell : ℝ), 0 < R → 0 ≤ ell →
      ∀ O : Set (KineticPoint d), IsOpen O → closure (backwardCylinder P₀ R) ⊆ O →
      ∀ u : KineticPoint d → ℝ, (∀ P ∈ O, 0 ≤ u P) →
        IsAdmissibleSupersolution A O p C_A u →
        (1 - eta) * (volume (backwardCylinder P₀ R)).toReal ≤
          (volume ({P | ell ≤ u P} ∩ backwardCylinder P₀ R)).toReal →
      ∀ P ∈ kineticAffine P₀ R '' cap d, (3 / 4 : ℝ) * ell ≤ u P := by
  obtain ⟨C, hC⟩ := near_full d hd Lam p C_A hp
  let B := max C 0
  let delta := 1 / (4 * (B + 1))
  let eta := min (1 / 2 : ℝ) (delta ^ p)
  have hB : 0 ≤ B := le_max_right _ _
  have hden : 0 < 4 * (B + 1) := by positivity
  have hdelta : 0 < delta := one_div_pos.mpr hden
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have heta : 0 < eta := lt_min (by norm_num) (rpow_pos_of_pos hdelta _)
  have heta1 : eta < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hroot : eta ^ (1 / p) ≤ delta := by
    calc
      _ ≤ (delta ^ p) ^ (1 / p) := rpow_le_rpow heta.le
        (min_le_right _ _) (one_div_nonneg.mpr hp0.le)
      _ = delta := by rw [← rpow_mul hdelta.le]; simp [hp0.ne']
  have hsmall : B * delta ≤ 1 / 4 := by
    rw [mul_one_div, div_le_iff₀ hden]
    linarith only [hB]
  have hCsmall :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg heta.le _)).trans
      ((mul_le_mul_of_nonneg_left hroot hB).trans hsmall)
  refine ⟨eta, heta, heta1, ?_⟩
  intro lam hlam hLam A hA P₀ R ell hR hell O hO hQO u hu0 hu hdensity P hP
  exact (mul_le_mul_of_nonneg_right (by linarith only [hCsmall]) hell).trans
    (hC lam hlam hLam A hA P₀ R ell eta hR hell heta heta1 O hO hQO u hu0 hu hdensity P hP)
end

section
variable (d : ℕ) (lam Lam H T1 : ℝ)
include d lam Lam H T1

/-- Uniform damping budget on blocks no longer than `T1`. -/
def XiStar : ℝ :=
  2 * Lam * (128 * (d : ℝ) / lam) + 2 * H ^ 2 * T1 / (3 * lam)

/-- Source Gaussian level, fixed before coefficients, paths, and solutions. -/
def barrierL : ℝ :=
  2 * sqrt (XiStar d lam Lam H T1)

/-- Source block radius multiplier. -/
def barrierW : ℝ :=
  2 + 3 / 2 * barrierL d lam Lam H T1 * sqrt lam + 2 * H * sqrt T1

/-- Velocity tube containment coefficient. -/
def velocityTubeConstant : ℝ :=
  let W := barrierW d lam Lam H T1
  W + H * W ^ 2 * sqrt T1

/-- Position tube containment coefficient. -/
def positionTubeConstant : ℝ :=
  let W := barrierW d lam Lam H T1
  W ^ 3 + H * W ^ 4 * sqrt T1 / 2

end

/-- The source minimum of time, velocity, and position step restrictions. -/
def stepSize (d : ℕ) (lam Lam H T0 T1 kx kv : ℝ) : ℝ :=
  min (T0 / (barrierW d lam Lam H T1) ^ 2)
    (min ((kv / (2 * velocityTubeConstant d lam Lam H T1)) ^ 2)
      ((kx / (2 * positionTubeConstant d lam Lam H T1)) ^ (2 / 3 : ℝ)))

/-- Source positive Gaussian gap at the block endpoint. -/
def barrierCb (L : ℝ) : ℝ := exp (-3 / 4 * L ^ 2) - exp (-L ^ 2)

/-- Source amplitude loss at one overlap step. -/
def barrierGamma (L : ℝ) : ℝ := barrierCb L * exp (-L ^ 2 / 512)

section
variable (d : ℕ) (lam Lam H T0 T1 kx kv : ℝ)

/-- The source step is at most its time restriction. -/
theorem stepSize_le_time :
    stepSize d lam Lam H T0 T1 kx kv ≤ T0 / (barrierW d lam Lam H T1) ^ 2 :=
  min_le_left _ _

/-- The source step is at most its velocity restriction. -/
theorem stepSize_le_velocity :
    stepSize d lam Lam H T0 T1 kx kv ≤
      (kv / (2 * velocityTubeConstant d lam Lam H T1)) ^ 2 :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- The source step is at most its position restriction. -/
theorem stepSize_le_position :
    stepSize d lam Lam H T0 T1 kx kv ≤
      (kx / (2 * positionTubeConstant d lam Lam H T1)) ^ (2 / 3 : ℝ) :=
  (min_le_right _ _).trans (min_le_right _ _)

end

section
variable (hd : 1 ≤ d) {lam Lam H T1 : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hT1 : 0 ≤ T1)
include hd hlam hLam hT1

/-- The source damping budget is positive in positive dimension. -/
theorem XiStar_pos : 0 < XiStar d lam Lam H T1 := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hLam0 := hlam.trans_le hLam
  unfold XiStar
  exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

/-- The source Gaussian level is positive. -/
theorem barrierL_pos :
    0 < barrierL d lam Lam H T1 :=
  mul_pos (by norm_num) (sqrt_pos.mpr (XiStar_pos hd hlam hLam hT1))

end

section
variable {lam Lam H T1 : ℝ}

/-- Squaring the source level gives exactly four times its damping budget. -/
theorem barrierL_sq (hXi : 0 ≤ XiStar d lam Lam H T1) :
    (barrierL d lam Lam H T1) ^ 2 = 4 * XiStar d lam Lam H T1 := by
  unfold barrierL
  rw [mul_pow, sq_sqrt hXi]
  norm_num

/-- The radius multiplier is at least two. -/
theorem two_le_barrierW (hH : 0 ≤ H) :
    2 ≤ barrierW d lam Lam H T1 := by
  have hL : 0 ≤ barrierL d lam Lam H T1 := mul_nonneg (by norm_num) (sqrt_nonneg _)
  unfold barrierW
  have h1 : 0 ≤ 3 / 2 * barrierL d lam Lam H T1 * sqrt lam := by positivity
  have h2 : 0 ≤ 2 * H * sqrt T1 := by positivity
  linarith

/-- The two tube constants are positive with their literal source formulas. -/
theorem tubeConstants_pos (hH : 0 ≤ H) :
    0 < velocityTubeConstant d lam Lam H T1 ∧ 0 < positionTubeConstant d lam Lam H T1 := by
  have hW : 0 < barrierW d lam Lam H T1 := lt_of_lt_of_le (by norm_num) (two_le_barrierW hH)
  unfold velocityTubeConstant positionTubeConstant
  constructor <;> positivity

end

/-- The source minimum step is strictly positive. -/
theorem stepSize_pos {lam Lam H T0 T1 kx kv : ℝ}
    (hH : 0 ≤ H) (hT0 : 0 < T0) (hkx : 0 < kx) (hkv : 0 < kv) :
    0 < stepSize d lam Lam H T0 T1 kx kv := by
  have hW : 0 < barrierW d lam Lam H T1 := lt_of_lt_of_le (by norm_num) (two_le_barrierW hH)
  obtain ⟨hc1, hc2⟩ := tubeConstants_pos (d := d) (lam := lam) (Lam := Lam) (T1 := T1) hH
  unfold stepSize
  apply lt_min
  · positivity
  · apply lt_min <;> positivity

section
variable {L : ℝ} (hL : 0 < L)
include hL

/-- The Gaussian gap is positive and below one. -/
theorem barrierCb_bounds : 0 < barrierCb L ∧ barrierCb L < 1 := by
  have hsq := sq_pos_of_pos hL
  have he : exp (-L ^ 2) < exp (-3 / 4 * L ^ 2) :=
    exp_lt_exp.mpr (by linarith only [hsq])
  have hu : exp (-3 / 4 * L ^ 2) < 1 := exp_lt_one_iff.mpr (by linarith only [hsq])
  unfold barrierCb
  constructor
  · exact sub_pos.mpr he
  · linarith only [hu, exp_pos (-L ^ 2)]

/-- The source loss factor is strictly between zero and one. -/
theorem barrierGamma_bounds :
    0 < barrierGamma L ∧ barrierGamma L < 1 := by
  obtain ⟨hc0, hc1⟩ := barrierCb_bounds hL
  have he : exp (-L ^ 2 / 512) ≤ 1 :=
    exp_le_one_iff.mpr (by nlinarith only [sq_nonneg L])
  constructor
  · exact mul_pos hc0 (exp_pos _)
  · exact (mul_le_of_le_one_right hc0.le he).trans_lt hc1

end

/-- Every admissible block remains within one quarter of the initial time budget. -/
theorem propagation_step_time {lam Lam H T0 T1 kx kv h : ℝ}
    (hH : 0 ≤ H) (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) :
    (barrierW d lam Lam H T1) ^ 2 * h ≤ T0 ∧ 4 * h ≤ T0 := by
  have hW := two_le_barrierW (d := d) (lam := lam) (Lam := Lam) (T1 := T1) hH
  have hWpos : 0 < barrierW d lam Lam H T1 := by linarith only [hW]
  have ht := (le_div_iff₀ (sq_pos_of_pos hWpos)).mp
    (hhstar.trans (stepSize_le_time d lam Lam H T0 T1 kx kv))
  constructor
  · simpa only [mul_comm] using ht
  · nlinarith only [ht, hW, hh, sq_nonneg (barrierW d lam Lam H T1 - 2)]

/-- Every admissible block satisfies the exact uniform Gaussian damping budget. -/
theorem propagation_step_damping (hd : 1 ≤ d) {lam Lam H T0 T1 kx kv h : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hH : 0 ≤ H) (hT0 : 0 < T0) (hT1 : T0 ≤ T1)
    (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) :
    Xi d lam Lam H h * h ≤ (barrierL d lam Lam H T1) ^ 2 / 4 := by
  have htime := (propagation_step_time hH hh hhstar).2
  have hhT1 : h ≤ T1 := by linarith only [htime, hT1, hh]
  have hXi := (XiStar_pos (H := H) hd hlam hLam (hT0.trans_le hT1).le).le
  rw [barrierL_sq hXi]
  have he : Xi d lam Lam H h * h =
      2 * Lam * (128 * (d : ℝ) / lam) + (2 * H ^ 2 / (3 * lam)) * h := by
    unfold Xi
    field_simp
  rw [he]
  have hm := mul_le_mul_of_nonneg_left hhT1
    (show 0 ≤ 2 * H ^ 2 / (3 * lam) by positivity)
  calc
    _ ≤ 2 * Lam * (128 * (d : ℝ) / lam) + (2 * H ^ 2 / (3 * lam)) * T1 :=
      add_le_add le_rfl hm
    _ = _ := by unfold XiStar; ring

section
variable {lam Lam H T0 T1 kx kv h : ℝ} (hH : 0 ≤ H)
include hH

/-- The source velocity step restriction gives the half-radius containment bound. -/
theorem propagation_step_velocity (hkv : 0 < kv) (_hh : 0 < h)
    (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) :
    velocityTubeConstant d lam Lam H T1 * sqrt h ≤ kv / 2 := by
  have hc := (tubeConstants_pos (d := d) (lam := lam) (Lam := Lam) (T1 := T1) hH).1
  have hratio : 0 < kv / (2 * velocityTubeConstant d lam Lam H T1) := by positivity
  have hb := sqrt_le_sqrt
    (hhstar.trans (stepSize_le_velocity d lam Lam H T0 T1 kx kv))
  rw [sqrt_sq_eq_abs, abs_of_pos hratio] at hb
  calc
    _ ≤ velocityTubeConstant d lam Lam H T1 *
        (kv / (2 * velocityTubeConstant d lam Lam H T1)) :=
      mul_le_mul_of_nonneg_left hb hc.le
    _ = _ := by field_simp

/-- The source position step restriction gives the half-radius containment bound. -/
theorem propagation_step_position (hkx : 0 < kx) (hh : 0 < h)
    (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) :
    positionTubeConstant d lam Lam H T1 * h ^ (3 / 2 : ℝ) ≤ kx / 2 := by
  have hc := (tubeConstants_pos (d := d) (lam := lam) (Lam := Lam) (T1 := T1) hH).2
  have hratio : 0 < kx / (2 * positionTubeConstant d lam Lam H T1) := by positivity
  have hb := rpow_le_rpow hh.le
    (hhstar.trans (stepSize_le_position d lam Lam H T0 T1 kx kv))
    (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  rw [← rpow_mul hratio.le] at hb
  norm_num only [show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, rpow_one] at hb
  calc
    _ ≤ positionTubeConstant d lam Lam H T1 *
        (kx / (2 * positionTubeConstant d lam Lam H T1)) :=
      mul_le_mul_of_nonneg_left hb hc.le
    _ = _ := by field_simp

end

section
open Set
/-- The closure has precisely the weak time and Euclidean radius bounds needed for blocks. -/
theorem closure_backwardCylinder_bounds (P₀ : KineticPoint d) {R : ℝ}
    (hR : 0 < R) :
    closure (backwardCylinder P₀ R) ⊆
      {P | P₀.time - R ^ 2 ≤ P.time ∧ P.time ≤ P₀.time ∧
        vecEuclideanNorm (P.velocity - P₀.velocity) ≤ R ∧
        vecEuclideanNorm (relativePosition P₀ P) ≤ R ^ 3} := by
  have hx : Continuous (relativePosition P₀) := by
    unfold relativePosition
    exact (continuous_position.sub continuous_const).sub
      ((continuous_time.sub continuous_const).smul continuous_const)
  have hv : Continuous (fun P : KineticPoint d => P.velocity - P₀.velocity) :=
    continuous_velocity.sub continuous_const
  apply closure_minimal
  · intro P hP
    refine ⟨hP.1.le, hP.2.1.le, ?_, ?_⟩
    · exact ((mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hP.2.2.1).le
    · have he := (mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hR 3)).mp hP.2.2.2
      simpa only [sub_zero] using he.le
  · exact (isClosed_le continuous_const continuous_time).inter
      ((isClosed_le continuous_time continuous_const).inter
        ((isClosed_le (continuous_vecEuclideanNorm.comp hv) continuous_const).inter
          (isClosed_le (continuous_vecEuclideanNorm.comp hx) continuous_const)))

section
variable {h W : ℝ} (hh : 0 ≤ h)
include hh

/-- The block radius has its literal source time scale. -/
theorem propagation_block_radius_sq :
    (W * sqrt h) ^ 2 = W ^ 2 * h := by rw [mul_pow, sq_sqrt hh]

/-- The block radius has its literal source position scale. -/
theorem propagation_block_radius_cube :
    (W * sqrt h) ^ 3 = W ^ 3 * h ^ (3 / 2 : ℝ) := by
  rw [mul_pow, sqrt_eq_rpow, ← rpow_natCast (h ^ (1 / 2 : ℝ)) 3,
    ← rpow_mul hh]
  norm_num
end

end

section
open Set MeasureTheory
/-- A smooth test with zero localized source and controlled kinetic boundary lies below u. -/
theorem admissible_test_le_of_zero_source {A : FullKineticCoefficient d}
    {O : Set (KineticPoint d)} {p C_A : ℝ} {u psi : KineticPoint d → ℝ}
    (hu : IsAdmissibleSupersolution A O p C_A u) (P₀ : KineticPoint d) {R : ℝ} (hR : 0 < R)
    (hQO : closure (backwardCylinder P₀ R) ⊆ O)
    (hpsi : IsSmoothNear psi (closure (backwardCylinder P₀ R)))
    (hboundary : ∀ P ∈ kineticBoundary P₀ R, psi P ≤ u P)
    (hsource : localizedSource A psi u =ᵐ[volume.restrict (backwardCylinder P₀ R)] 0) :
    ∀ P ∈ closure (backwardCylinder P₀ R), psi P ≤ u P := by
  have hnorm : eLpNorm (localizedSource A psi u) (ENNReal.ofReal p)
      (volume.restrict (backwardCylinder P₀ R)) = 0 := by
    rw [eLpNorm_congr_ae hsource, eLpNorm_zero]
  have hsup : sSup ((fun P => max (psi P - u P) 0) '' kineticBoundary P₀ R) ≤ 0 := by
    apply csSup_le ((kineticBoundary_nonempty P₀ hR).image _)
    rintro _ ⟨P, hP, rfl⟩
    exact max_le (sub_nonpos.mpr (hboundary P hP)) le_rfl
  have hbounded := (isCompact_closure_backwardCylinder P₀ R hR).bddAbove_image
    (hpsi.continuousOn.sub (hu.1.mono hQO))
  intro P hP
  have hpoint := (le_csSup hbounded (mem_image_of_mem (fun T => psi T - u T) hP)).trans
    (hu.2 P₀ R hR hQO psi hpsi)
  rw [hnorm, ENNReal.toReal_zero, mul_zero, add_zero] at hpoint
  exact sub_nonpos.mp (hpoint.trans hsup)
end

section
open Set
/-- The source block closure lies in the path tube with halved position and velocity radii. -/
theorem propagation_block_containment {lam Lam H T0 T1 kx kv h : ℝ}
    (hH : 0 ≤ H) (_hT0 : 0 < T0) (hT1 : T0 ≤ T1) (hkx : 0 < kx) (hkv : 0 < kv)
    (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv)
    (tminus sblock TP : ℝ) (hsblock : 0 ≤ sblock) (hblock : sblock + h ≤ TP)
    {x v : ℝ → Vec d} (hv : Continuous v) (hkin : ∀ t, HasDerivAt x (v t) t)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|) :
    closure (backwardCylinder
      ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩
      (barrierW d lam Lam H T1 * sqrt h)) ⊆
      corridor tminus (-T0) TP (kx / 2) (kv / 2) x v := by
  let W := barrierW d lam Lam H T1
  let b := sblock + h
  let R := W * sqrt h
  let P₀ : KineticPoint d := ⟨tminus + sblock + h, x b, v b⟩
  have hW : 0 < W := lt_of_lt_of_le (by norm_num) (two_le_barrierW hH)
  have hR := mul_pos hW (sqrt_pos.mpr hh)
  have htime := propagation_step_time hH hh hhstar
  have hhT1 : h ≤ T1 := by linarith only [htime.2, hT1, hh]
  have hsqrt := sqrt_le_sqrt hhT1
  have hhalf : h ≤ sqrt T1 * sqrt h := by
    calc
      h = sqrt h * sqrt h := by nlinarith only [sq_sqrt hh.le]
      _ ≤ sqrt T1 * sqrt h :=
        mul_le_mul_of_nonneg_right hsqrt (sqrt_nonneg h)
  have hpower : h ^ 2 = h ^ (3 / 2 : ℝ) * sqrt h := by
    rw [sqrt_eq_rpow, ← rpow_add hh]
    norm_num
  have hthree : h ^ 2 ≤ sqrt T1 * h ^ (3 / 2 : ℝ) := by
    rw [hpower]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hsqrt (rpow_nonneg hh.le _)
  intro P hP
  let s := P.time - tminus
  obtain ⟨htlo, htup, hvel, hpos⟩ := closure_backwardCylinder_bounds P₀ hR hP
  have hdelta : 0 ≤ b - s ∧ b - s ≤ W ^ 2 * h := by
    rw [propagation_block_radius_sq hh.le] at htlo
    change tminus + sblock + h - W ^ 2 * h ≤ P.time at htlo
    change P.time ≤ tminus + sblock + h at htup
    dsimp only [b, s]
    constructor <;> linarith only [htlo, htup]
  have hs : s ∈ Icc (-T0) TP := by
    have hb := hblock
    have ht := htime.1
    constructor <;> dsimp only [b] at * <;> linarith only [hdelta.1, hdelta.2, hb, ht, hsblock, hh]
  have hvelEq : P.velocity - v s = (P.velocity - v b) + (v b - v s) := by abel
  have hvelPath := hLip b s
  rw [abs_of_nonneg hdelta.1] at hvelPath
  have hvelTotal : vecEuclideanNorm (P.velocity - v s) ≤ R + H * (b - s) := by
    rw [hvelEq]
    exact (vecEuclideanNorm_add_le _ _).trans (add_le_add hvel hvelPath)
  have hvelTube : vecEuclideanNorm (P.velocity - v s) ≤
      velocityTubeConstant d lam Lam H T1 * sqrt h := by
    calc
      _ ≤ R + H * (W ^ 2 * h) := hvelTotal.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdelta.2 hH))
      _ ≤ R + (H * W ^ 2) * (sqrt T1 * sqrt h) := by
        apply add_le_add le_rfl
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hhalf
          (mul_nonneg hH (sq_nonneg W))
      _ = _ := by dsimp only [R, W, velocityTubeConstant]; ring
  have hrem := skeleton_position_remainder_le hv hkin hLip s b (sub_nonneg.mp hdelta.1)
  have hposEq : P.position - x s = relativePosition P₀ P +
      (-(x s - x b - (s - b) • v b)) := by
    ext i
    simp only [relativePosition, P₀, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hposTotal : vecEuclideanNorm (P.position - x s) ≤ R ^ 3 + H * (b - s) ^ 2 / 2 := by
    rw [hposEq]
    exact (vecEuclideanNorm_add_le _ _).trans
      (add_le_add hpos (by simpa only [vecEuclideanNorm_neg] using hrem))
  have hdeltaSq :=
    (sq_le_sq₀ hdelta.1 (mul_nonneg (sq_nonneg W) hh.le)).mpr hdelta.2
  have hposTube : vecEuclideanNorm (P.position - x s) ≤
      positionTubeConstant d lam Lam H T1 * h ^ (3 / 2 : ℝ) := by
    calc
      _ ≤ R ^ 3 + H * (W ^ 2 * h) ^ 2 / 2 := hposTotal.trans
        (add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdeltaSq hH) (by norm_num)))
      _ = W ^ 3 * h ^ (3 / 2 : ℝ) + (H * W ^ 4 / 2) * h ^ 2 := by
        rw [propagation_block_radius_cube hh.le]
        ring
      _ ≤ W ^ 3 * h ^ (3 / 2 : ℝ) +
          (H * W ^ 4 / 2) * (sqrt T1 * h ^ (3 / 2 : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hthree (by positivity))
      _ = _ := by dsimp only [W, positionTubeConstant]; ring
  exact ⟨hs, hposTube.trans (propagation_step_position hH hkx hh hhstar),
    hvelTube.trans (propagation_step_velocity hH hkv hh hhstar)⟩
end

/-- The source damping coefficient is nonnegative under positive ellipticity. -/
theorem Xi_nonneg (d : ℕ) {lam Lam H h : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hh : 0 < h) : 0 ≤ Xi d lam Lam H h := by
  have hLam0 := (hlam.trans_le hLam).le
  unfold Xi
  positivity

/-- Positivity of the whole-carrier barrier forces the definite strip and the source q bound. -/
theorem gaussianBarrier_pos_quadratic {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (Lam H L ell tminus sblock : ℝ) (hLam : lam ≤ Lam) (hell : 0 ≤ ell)
    (hbudget : Xi d lam Lam H h * h ≤ L ^ 2 / 4)
    (x v : ℝ → Vec d) (P : KineticPoint d)
    (hpos : 0 < gaussianBarrier lam Lam H h L ell tminus sblock x v P) :
    -(h / 128) < P.time - tminus - sblock ∧
      qform lam h (P.time - tminus - sblock)
        (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus)) <
        (513 / 512 : ℝ) * L ^ 2 := by
  let sigma := P.time - tminus - sblock
  have hs : -(1 / 128 : ℝ) < sigma / h := by
    by_contra hn
    unfold gaussianBarrier at hpos
    rw [ite_eq_right hn] at hpos
    exact lt_irrefl 0 hpos
  have hs' : -(h / 128) < sigma := by
    have he := (lt_div_iff₀ hh).mp hs
    linarith only [he]
  have hXi : 0 ≤ Xi d lam Lam H h := Xi_nonneg d hlam hLam hh
  have hchi := barrierCutoff_bounds (sigma / h)
  rw [gaussianBarrier_eq_formula] at hpos
  dsimp only [gaussianFormula] at hpos
  have hG := pos_of_mul_pos_right hpos (mul_nonneg hell hchi.1)
  have hexp := exp_lt_exp.mp (sub_pos.mp hG)
  have hm := mul_le_mul_of_nonneg_left hs'.le hXi
  constructor
  · exact hs'
  · change qform lam h sigma (P.position - x (P.time - tminus))
      (P.velocity - v (P.time - tminus)) < (513 / 512 : ℝ) * L ^ 2
    linarith only [hexp, hm, hbudget]

/-- The covariance upper bound turns the source q bound into both scaled Euclidean bounds. -/
theorem qform_scaled_norm_bounds {lam h sigma L : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hL : 0 ≤ L) (hs : -(h / 128) ≤ sigma)
    (ht : |sigma / h| ≤ 1) (y V : Vec d)
    (hq : qform lam h sigma y V ≤ (513 / 512 : ℝ) * L ^ 2) :
    vecEuclideanNorm ((h ^ (3 / 2 : ℝ))⁻¹ • y) ≤ (3 / 2 : ℝ) * L * sqrt lam ∧
      vecEuclideanNorm ((h ^ (1 / 2 : ℝ))⁻¹ • V) ≤ (3 / 2 : ℝ) * L * sqrt lam := by
  let Y := (h ^ (3 / 2 : ℝ))⁻¹ • y
  let U := (h ^ (1 / 2 : ℝ))⁻¹ • V
  let C := (3 / 2 : ℝ) * L * sqrt lam
  have hC : 0 ≤ C := by positivity
  have hb := qform_scaled_normSq_le hlam hh hs ht y V
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2 * lam by positivity)
  have hupper : vecNormSq Y + vecNormSq U ≤ C ^ 2 := by
    apply hb.trans (hq'.trans ?_)
    dsimp only [C]
    rw [mul_pow, mul_pow, sq_sqrt hlam.le]
    nlinarith only [mul_nonneg hlam.le (sq_nonneg L)]
  constructor
  · apply (sq_le_sq₀ (vecEuclideanNorm_nonneg Y) hC).mp
    rw [vecEuclideanNorm_sq]
    linarith only [hupper, vecNormSq_nonneg U]
  · apply (sq_le_sq₀ (vecEuclideanNorm_nonneg U) hC).mp
    rw [vecEuclideanNorm_sq]
    linarith only [hupper, vecNormSq_nonneg Y]

/-- Undoing a positive scalar scaling preserves the native Euclidean radius bound exactly. -/
theorem vecEuclideanNorm_le_of_scaled {a C : ℝ} (ha : 0 < a)
    (y : Vec d) (h : vecEuclideanNorm (a⁻¹ • y) ≤ C) :
    vecEuclideanNorm y ≤ C * a := by
  rw [vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr ha)] at h
  have hm := mul_le_mul_of_nonneg_left h ha.le
  simpa only [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, mul_comm a C] using hm

/-- Both native Euclidean coordinates obey the exact source positivity-set radii. -/
theorem gaussianBarrier_positive_set {lam h : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (Lam H L ell tminus sblock : ℝ) (hLam : lam ≤ Lam) (hell : 0 ≤ ell) (hL : 0 ≤ L)
    (hbudget : Xi d lam Lam H h * h ≤ L ^ 2 / 4)
    (x v : ℝ → Vec d) (P : KineticPoint d)
    (hs1 : P.time - tminus - sblock ≤ h)
    (hpos : 0 < gaussianBarrier lam Lam H h L ell tminus sblock x v P) :
    vecEuclideanNorm (P.position - x (P.time - tminus)) ≤
      (3 / 2 : ℝ) * L * sqrt lam * h ^ (3 / 2 : ℝ) ∧
    vecEuclideanNorm (P.velocity - v (P.time - tminus)) ≤
      (3 / 2 : ℝ) * L * sqrt lam * sqrt h := by
  obtain ⟨hs0, hq⟩ := gaussianBarrier_pos_quadratic hlam hh Lam H L ell tminus sblock
    hLam hell hbudget x v P hpos
  have ht0 : -(1 / 128 : ℝ) < (P.time - tminus - sblock) / h := by
    apply (lt_div_iff₀ hh).mpr
    linarith only [hs0]
  have ht1 := (div_le_one hh).mpr hs1
  have ht : |(P.time - tminus - sblock) / h| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [ht0], ht1⟩
  obtain ⟨hy, hV⟩ := qform_scaled_norm_bounds hlam hh hL hs0.le ht _ _ hq.le
  constructor
  · exact vecEuclideanNorm_le_of_scaled (rpow_pos_of_pos hh _)
      (P.position - x (P.time - tminus)) hy
  · have he := vecEuclideanNorm_le_of_scaled (rpow_pos_of_pos hh _)
      (P.velocity - v (P.time - tminus)) hV
    rwa [← sqrt_eq_rpow] at he

section
open Set
section
variable (hd : 1 ≤ d) {lam Lam H T0 T1 kx kv h ell : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hH : 0 ≤ H) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) (hell : 0 ≤ ell) (tminus sblock : ℝ) {x v : ℝ → Vec d} (hv : Continuous v) (hkin : ∀ t, HasDerivAt x (v t) t) (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|) (P : KineticPoint d)
include hd hlam hLam hH hT0 hT1 hh hhstar hell hv hkin hLip

/-- Positivity puts the Gaussian strictly inside the velocity and position block faces. -/
theorem gaussianBarrier_positive_lateral
    (hP : P ∈ closure (backwardCylinder
      ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩
      (barrierW d lam Lam H T1 * sqrt h)))
    (hpos : 0 < gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
      ell tminus sblock x v P) :
    P.velocity ∈ euclideanBall (v (sblock + h))
        (barrierW d lam Lam H T1 * sqrt h) ∧
      relativePosition ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩ P ∈
        euclideanBall (0 : Vec d) ((barrierW d lam Lam H T1 * sqrt h) ^ 3) := by
  let L := barrierL d lam Lam H T1
  let W := barrierW d lam Lam H T1
  let C := (3 / 2 : ℝ) * L * sqrt lam
  let b := sblock + h
  let s := P.time - tminus
  let R := W * sqrt h
  let P₀ : KineticPoint d := ⟨tminus + sblock + h, x b, v b⟩
  have hW2 : 2 ≤ W := two_le_barrierW hH
  have hW : 0 < W := by linarith only [hW2]
  have hR := mul_pos hW (sqrt_pos.mpr hh)
  have hbudget := propagation_step_damping hd hlam hLam hH hT0 hT1 hh hhstar
  have ht := (closure_backwardCylinder_bounds P₀ hR hP).2.1
  have hs1 : P.time - tminus - sblock ≤ h := by
    change P.time ≤ tminus + sblock + h at ht
    linarith only [ht]
  obtain ⟨hs0, _⟩ := gaussianBarrier_pos_quadratic hlam hh Lam H L ell tminus sblock
    hLam hell hbudget x v P hpos
  obtain ⟨hy, hV⟩ := gaussianBarrier_positive_set hlam hh Lam H L ell tminus sblock
    hLam hell (mul_nonneg (by norm_num) (sqrt_nonneg _)) hbudget x v P hs1 hpos
  have hdelta : 0 ≤ b - s ∧ b - s ≤ 2 * h := by
    dsimp only [b, s]
    constructor <;> linarith only [hs0, hs1, hh]
  have hhT1 : h ≤ T1 := by
    have he := (propagation_step_time hH hh hhstar).2
    linarith only [he, hT1, hh]
  have hhalf : h ≤ sqrt T1 * sqrt h := by
    have he := mul_le_mul_of_nonneg_right (sqrt_le_sqrt hhT1) (sqrt_nonneg h)
    nlinarith only [he, sq_sqrt hh.le]
  have hthree : h ^ 2 ≤ sqrt T1 * h ^ (3 / 2 : ℝ) := by
    have he : h ^ 2 = h ^ (3 / 2 : ℝ) * sqrt h := by
      rw [sqrt_eq_rpow, ← rpow_add hh]
      norm_num
    rw [he]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt hhT1) (rpow_nonneg hh.le _)
  have hpathv := hLip s b
  rw [abs_sub_comm, abs_of_nonneg hdelta.1] at hpathv
  have hveq : P.velocity - v b = (P.velocity - v s) + (v s - v b) := by abel
  have hvbound : vecEuclideanNorm (P.velocity - v b) ≤
      (C + 2 * H * sqrt T1) * sqrt h := by
    rw [hveq]
    apply (vecEuclideanNorm_add_le _ _).trans
    calc
      _ ≤ C * sqrt h + H * (b - s) := add_le_add hV hpathv
      _ ≤ C * sqrt h + H * (2 * h) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hdelta.2 hH)
      _ ≤ C * sqrt h + (2 * H) * (sqrt T1 * sqrt h) := by
        have he := mul_le_mul_of_nonneg_left hhalf (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH)
        nlinarith only [he]
      _ = _ := by ring
  have hrel : relativePosition P₀ P = (P.position - x s) +
      (x s - x b - (s - b) • v b) := by
    ext i
    simp only [relativePosition, P₀, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only [b, s]
    ring
  have hrem := skeleton_position_remainder_le hv hkin hLip s b (sub_nonneg.mp hdelta.1)
  have hdeltaSq : (b - s) ^ 2 ≤ (2 * h) ^ 2 :=
    (sq_le_sq₀ hdelta.1 (by positivity)).mpr hdelta.2
  have hxb : vecEuclideanNorm (relativePosition P₀ P) ≤
      (C + 2 * H * sqrt T1) * h ^ (3 / 2 : ℝ) := by
    rw [hrel]
    apply (vecEuclideanNorm_add_le _ _).trans
    calc
      _ ≤ C * h ^ (3 / 2 : ℝ) + H * (b - s) ^ 2 / 2 := add_le_add hy hrem
      _ ≤ C * h ^ (3 / 2 : ℝ) + H * (2 * h) ^ 2 / 2 :=
        add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdeltaSq hH) (by norm_num))
      _ = C * h ^ (3 / 2 : ℝ) + (2 * H) * h ^ 2 := by ring
      _ ≤ C * h ^ (3 / 2 : ℝ) + (2 * H) * (sqrt T1 * h ^ (3 / 2 : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hthree (by positivity))
      _ = _ := by ring
  have hCW : C + 2 * H * sqrt T1 < W := by dsimp only [C, L, W, barrierW]; linarith
  have hcube : W ≤ W ^ 3 := by
    have hsq : 1 ≤ W ^ 2 := by nlinarith only [hW2]
    nlinarith only [mul_nonneg hW.le (sub_nonneg.mpr hsq)]
  constructor
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr
    exact hvbound.trans_lt (mul_lt_mul_of_pos_right hCW (sqrt_pos.mpr hh))
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hR 3)).mpr
    rw [sub_zero, propagation_block_radius_cube hh.le]
    exact hxb.trans_lt (mul_lt_mul_of_pos_right (hCW.trans_le hcube)
      (rpow_pos_of_pos hh _))

/-- The Gaussian is nonpositive on the entire kinetic boundary of a source block. -/
theorem gaussianBarrier_nonpos_boundary
    (hP : P ∈ kineticBoundary
      ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩
      (barrierW d lam Lam H T1 * sqrt h)) :
    gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
      ell tminus sblock x v P ≤ 0 := by
  by_contra hn
  have hp := lt_of_not_ge hn
  obtain ⟨hc, hb⟩ := mem_kineticBoundary_iff.mp hP
  obtain ⟨hvball, hxball⟩ := gaussianBarrier_positive_lateral hd hlam hLam hH hT0 hT1
    hh hhstar hell tminus sblock hv hkin hLip P hc hp
  rcases hb with ht | hvface | ⟨hxface, _⟩
  · have hbudget := propagation_step_damping hd hlam hLam hH hT0 hT1 hh hhstar
    have hs := (gaussianBarrier_pos_quadratic hlam hh Lam H
      (barrierL d lam Lam H T1) ell tminus sblock hLam hell hbudget x v P hp).1
    have hW := two_le_barrierW (d := d) (lam := lam) (Lam := Lam) (T1 := T1) hH
    rw [propagation_block_radius_sq hh.le] at ht
    change P.time = tminus + sblock + h - barrierW d lam Lam H T1 ^ 2 * h at ht
    have he : 4 * h ≤ barrierW d lam Lam H T1 ^ 2 * h := by
      have hw : 4 ≤ barrierW d lam Lam H T1 ^ 2 := by nlinarith only [hW]
      exact mul_le_mul_of_nonneg_right hw hh.le
    linarith
  · exact (ne_of_lt hvball) hvface
  · exact (ne_of_lt hxball) hxface
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Holder
