module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.PropagationBlockBoundary
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.NearFull
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.QuadraticCalculusVelocity
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.Borel
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder
open PDE Real

variable {d : ℕ}

section
open Set MeasureTheory
/-- The globally smooth glued Gaussian is smooth near every set. -/
theorem gaussianBarrier_isSmoothNear {lam h : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (Lam H L ell tminus sblock : ℝ)
    {x v : ℝ → Vec d} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (E : Set (KineticPoint d)) :
    IsSmoothNear (gaussianBarrier lam Lam H h L ell tminus sblock x v) E := by
  refine ⟨univ, isOpen_univ, subset_univ E, ?_⟩
  exact (contDiff_raw_gaussianBarrier hlam hh Lam H L ell tminus sblock hx hv).contDiffOn

/-- Initial-strip comparison and the multiplied sign annihilate the localized source. -/
theorem gaussianBarrier_localizedSource_zero {lam h R : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (hR : 0 < R) (Lam H L ell tminus sblock : ℝ)
    (hLam : lam ≤ Lam) (hH : 0 ≤ H) (hell : 0 ≤ ell)
    (A : FullKineticCoefficient d) (hA : FullElliptic lam Lam A)
    {x v : ℝ → Vec d} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|)
    (u : KineticPoint d → ℝ)
    (hinit : ∀ P ∈ closure (backwardCylinder
      ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩ R),
      P.time - tminus - sblock ≤ 0 →
      gaussianBarrier lam Lam H h L ell tminus sblock x v P ≤ u P) :
    localizedSource A (gaussianBarrier lam Lam H h L ell tminus sblock x v) u
      =ᵐ[volume.restrict (backwardCylinder
        ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩ R)] 0 := by
  let S := {P : KineticPoint d | 0 < P.time - tminus - sblock ∧
    P.time - tminus - sblock ≤ h}
  have ht : Continuous (fun P : KineticPoint d => P.time - tminus - sblock) :=
    (continuous_time.sub continuous_const).sub continuous_const
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const ht).measurableSet.inter
      (isClosed_le ht continuous_const).measurableSet
  have hs := (ae_restrict_iff' hS).mp
    (gaussianBarrier_sign hlam hh Lam H L ell tminus sblock hLam hH hell A hA
      hx hv hkin hLip)
  let Q := backwardCylinder
    (⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩ : KineticPoint d) R
  have hQ : MeasurableSet Q := (isOpen_backwardCylinder _ R hR).measurableSet
  filter_upwards [hs.filter_mono (ae_restrict_le (μ := volume) (s := Q)),
    ae_restrict_mem hQ] with P hsign hP
  by_cases hp : u P < gaussianBarrier lam Lam H h L ell tminus sblock x v P
  · have hc := subset_closure hP
    have hpositive : 0 < P.time - tminus - sblock := by
      by_contra hn
      exact (not_lt_of_ge (hinit P hc (le_of_not_gt hn))) hp
    have hupper := (closure_backwardCylinder_bounds
      (⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩ : KineticPoint d)
      hR hc).2.1
    have hmem : P ∈ S := ⟨hpositive, by change P.time ≤ tminus + sblock + h at hupper
                                        linarith only [hupper]⟩
    have hnonpos := (hsign hmem).1.trans (hsign hmem).2
    rw [localizedSource, indicator_of_mem (show P ∈ {Q | u Q <
      gaussianBarrier lam Lam H h L ell tminus sblock x v Q} from hp)]
    exact max_eq_right hnonpos
  · rw [localizedSource, indicator_of_notMem (show P ∉ {Q | u Q <
      gaussianBarrier lam Lam H h L ell tminus sblock x v Q} from hp)]
    rfl
end

section
open Set
/-- Initial-strip comparison propagates throughout the source block in the halved tube. -/
theorem propagation_one_block (hd : 1 ≤ d)
    {lam Lam H T0 T1 kx kv h ell : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hH : 0 ≤ H) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) (hkx : 0 < kx) (hkv : 0 < kv)
    (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) (hell : 0 ≤ ell)
    (A : FullKineticCoefficient d) (hA : FullElliptic lam Lam A)
    (O : Set (KineticPoint d)) (tminus sblock TP : ℝ)
    (hsblock : 0 ≤ sblock) (hblock : sblock + h ≤ TP)
    {x v : ℝ → Vec d} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|)
    (htube : corridor tminus (-T0) TP (kx / 2) (kv / 2) x v ⊆ O)
    {p C_A : ℝ} (u : KineticPoint d → ℝ) (hnonneg : ∀ P ∈ O, 0 ≤ u P)
    (hu : IsAdmissibleSupersolution A O p C_A u)
    (hinit : ∀ P ∈ closure (backwardCylinder
      ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩
      (barrierW d lam Lam H T1 * sqrt h)),
      P.time - tminus - sblock ≤ 0 →
      gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
        ell tminus sblock x v P ≤ u P) :
    ∀ P ∈ closure (backwardCylinder
      ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩
      (barrierW d lam Lam H T1 * sqrt h)),
      gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
        ell tminus sblock x v P ≤ u P := by
  let R := barrierW d lam Lam H T1 * sqrt h
  let P₀ : KineticPoint d :=
    ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩
  have hR : 0 < R := mul_pos
    (lt_of_lt_of_le (by norm_num) (two_le_barrierW hH)) (sqrt_pos.mpr hh)
  have hQO := (propagation_block_containment hH hT0 hT1 hkx hkv hh hhstar
    tminus sblock TP hsblock hblock hv.continuous hkin hLip).trans htube
  apply admissible_test_le_of_zero_source hu P₀ hR hQO
    (gaussianBarrier_isSmoothNear hlam hh Lam H (barrierL d lam Lam H T1)
      ell tminus sblock hx hv _)
  · intro P hP
    exact (gaussianBarrier_nonpos_boundary hd hlam hLam hH hT0 hT1 hh hhstar
      hell tminus sblock hv.continuous hkin hLip P hP).trans
      (hnonneg P (hQO (mem_kineticBoundary_iff.mp hP).1))
  · exact gaussianBarrier_localizedSource_zero hlam hh hR Lam H
      (barrierL d lam Lam H T1) ell tminus sblock hLam hH hell A hA
      hx hv hkin hLip u hinit
end

/-- Before the block starts its positive Gaussian height is at most the source loss factor. -/
theorem gaussianBarrier_initial_upper {lam h : ℝ}
    (hlam : 0 < lam) (hh : 0 < h) (Lam H L ell tminus sblock : ℝ)
    (hLam : lam ≤ Lam) (hell : 0 ≤ ell)
    (hbudget : Xi d lam Lam H h * h ≤ L ^ 2 / 4)
    (x v : ℝ → Vec d) (P : KineticPoint d)
    (_ht : P.time - tminus - sblock ≤ 0) :
    gaussianBarrier lam Lam H h L ell tminus sblock x v P ≤
      ell * exp (L ^ 2 / 512) := by
  by_cases hp : 0 < gaussianBarrier lam Lam H h L ell tminus sblock x v P
  · have hs := (gaussianBarrier_pos_quadratic hlam hh Lam H L ell tminus sblock
      hLam hell hbudget x v P hp).1
    have hq := qform_nonneg hlam hh hs.le
      (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))
    have hXi := Xi_nonneg d (H := H) hlam hLam hh
    have htime := mul_le_mul_of_nonneg_left hs.le hXi
    have hexp : exp (-Xi d lam Lam H h * (P.time - tminus - sblock) -
        qform lam h (P.time - tminus - sblock)
          (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) ≤
        exp (L ^ 2 / 512) := by
      apply exp_le_exp.mpr
      linarith
    rw [gaussianBarrier_eq_formula]
    dsimp only [gaussianFormula]
    have hc := barrierCutoff_bounds ((P.time - tminus - sblock) / h)
    have hg : 0 ≤ exp (-Xi d lam Lam H h * (P.time - tminus - sblock) -
        qform lam h (P.time - tminus - sblock)
          (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) -
        exp (-L ^ 2) := by
      rw [gaussianBarrier_eq_formula] at hp
      dsimp only [gaussianFormula] at hp
      exact (pos_of_mul_pos_right hp (mul_nonneg hell hc.1)).le
    calc
      _ ≤ ell * (exp (-Xi d lam Lam H h * (P.time - tminus - sblock) -
          qform lam h (P.time - tminus - sblock)
            (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) -
          exp (-L ^ 2)) := by
        have he := mul_le_mul_of_nonneg_right hc.2 hell
        nlinarith
      _ ≤ ell * exp (L ^ 2 / 512) :=
        mul_le_mul_of_nonneg_left
          ((sub_le_self _ (exp_pos _).le).trans hexp) hell
  · exact (le_of_not_gt hp).trans (mul_nonneg hell (exp_pos _).le)

/-- In the terminal half-height ellipsoid the Gaussian dominates the source block height. -/
theorem gaussianBarrier_terminal_lower {lam h : ℝ}
    (hh : 0 < h) (Lam H L ell tminus sblock : ℝ) (hell : 0 ≤ ell)
    (hXi : 0 ≤ Xi d lam Lam H h) (hbudget : Xi d lam Lam H h * h ≤ L ^ 2 / 4)
    (x v : ℝ → Vec d) (P : KineticPoint d)
    (hs : 0 ≤ P.time - tminus - sblock) (ht : P.time - tminus - sblock ≤ h)
    (hq : qform lam h (P.time - tminus - sblock)
      (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus)) ≤ L ^ 2 / 2) :
    ell * barrierCb L ≤ gaussianBarrier lam Lam H h L ell tminus sblock x v P := by
  rw [gaussianBarrier_eq_formula]
  dsimp only [gaussianFormula]
  rw [barrierCutoff_one (div_nonneg hs hh.le), mul_one]
  apply mul_le_mul_of_nonneg_left _ hell
  unfold barrierCb
  apply sub_le_sub_right
  apply exp_le_exp.mpr
  have he := (mul_le_mul_of_nonneg_left ht hXi).trans hbudget
  linarith

section
open Set Filter
open scoped Topology
/-- Interior spatial coordinates and the closed terminal time belong to the cylinder closure. -/
theorem mem_closure_backwardCylinder_of_strict_spatial
    (P₀ P : KineticPoint d) {R : ℝ} (_hR : 0 < R)
    (htlo : P₀.time - R ^ 2 < P.time) (htup : P.time ≤ P₀.time)
    (hv : P.velocity ∈ euclideanBall P₀.velocity R)
    (hx : relativePosition P₀ P ∈ euclideanBall (0 : Vec d) (R ^ 3)) :
    P ∈ closure (backwardCylinder P₀ R) := by
  by_cases ht : P.time < P₀.time
  · exact subset_closure ⟨htlo, ht, hv, hx⟩
  have heq := le_antisymm htup (le_of_not_gt ht)
  let f : ℝ → KineticPoint d := fun r =>
    ⟨P.time + r, P.position + r • P₀.velocity, P.velocity⟩
  have hf : Continuous f := KineticPoint.continuous_mk
    (continuous_const.add continuous_id)
    (continuous_const.add (continuous_id.smul continuous_const)) continuous_const
  have hf0 : f 0 = P := by simp [f]
  have hlimit : Tendsto f (𝓝[<] (0 : ℝ)) (𝓝 P) :=
    hf0 ▸ hf.continuousAt.tendsto.mono_left inf_le_left
  apply mem_closure_of_tendsto hlimit
  have hcont : ContinuousAt (fun r : ℝ => P.time + r) 0 :=
    continuousAt_const.add continuousAt_id
  have hlow : ∀ᶠ r in 𝓝[<] (0 : ℝ), P₀.time - R ^ 2 < P.time + r :=
    hcont.eventually
      (lt_mem_nhds (by simpa only [add_zero] using htlo)) |>.filter_mono inf_le_left
  filter_upwards [hlow, self_mem_nhdsWithin] with r hr hneg
  refine ⟨hr, ?_, hv, ?_⟩
  · change P.time + r < P₀.time
    rw [heq]
    change r < 0 at hneg
    linarith only [hneg]
  · have hrel : relativePosition P₀ (f r) = relativePosition P₀ P := by
      ext i
      simp only [relativePosition, f, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simpa only [hrel] using hx
end

section
open Set
section
variable (hd : 1 ≤ d) {lam Lam H T0 T1 kx kv h ell : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hH : 0 ≤ H) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) (hell : 0 ≤ ell) (tminus sblock : ℝ) {x v : ℝ → Vec d} (hv : Continuous v) (hkin : ∀ t, HasDerivAt x (v t) t) (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|) (P : KineticPoint d) (ht : P.time - tminus - sblock ≤ 0)
include hd hlam hLam hH hT0 hT1 hh hhstar hell hv hkin hLip ht

/-- An initial-strip positive point lies strictly inside the preceding block spatial faces. -/
theorem gaussianBarrier_initial_previous_spatial
    (hpos : 0 < gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
      ell tminus sblock x v P) :
    P.velocity ∈ euclideanBall (v sblock)
        (barrierW d lam Lam H T1 * sqrt h) ∧
      relativePosition ⟨tminus + sblock, x sblock, v sblock⟩ P ∈
        euclideanBall (0 : Vec d) ((barrierW d lam Lam H T1 * sqrt h) ^ 3) := by
  let L := barrierL d lam Lam H T1
  let W := barrierW d lam Lam H T1
  let C := (3 / 2 : ℝ) * L * sqrt lam
  let b := sblock
  let s := P.time - tminus
  let R := W * sqrt h
  let P₀ : KineticPoint d := ⟨tminus + sblock, x b, v b⟩
  have hW2 : 2 ≤ W := two_le_barrierW hH
  have hW : 0 < W := by linarith only [hW2]
  have hR := mul_pos hW (sqrt_pos.mpr hh)
  have hbudget := propagation_step_damping hd hlam hLam hH hT0 hT1 hh hhstar
  obtain ⟨hs0, _⟩ := gaussianBarrier_pos_quadratic hlam hh Lam H L ell tminus sblock
    hLam hell hbudget x v P hpos
  obtain ⟨hy, hV⟩ := gaussianBarrier_positive_set hlam hh Lam H L ell tminus sblock
    hLam hell (mul_nonneg (by norm_num) (sqrt_nonneg _)) hbudget x v P (ht.trans hh.le) hpos
  have hdelta : 0 ≤ b - s ∧ b - s ≤ 2 * h := by
    dsimp only [b, s]
    constructor <;> linarith only [hs0, ht, hh]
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

/-- The source overlap contraction gives both preceding-block membership and height control. -/
theorem gaussianBarrier_overlap_compare
    (hp : 0 < gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
      (barrierGamma (barrierL d lam Lam H T1) * ell) tminus sblock x v P) :
    P ∈ closure (backwardCylinder ⟨tminus + sblock, x sblock, v sblock⟩
      (barrierW d lam Lam H T1 * sqrt h)) ∧
      gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
        (barrierGamma (barrierL d lam Lam H T1) * ell) tminus sblock x v P ≤
      gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
        ell tminus (sblock - h) x v P := by
  let L := barrierL d lam Lam H T1
  let W := barrierW d lam Lam H T1
  let sigma := P.time - tminus - sblock
  have hL : 0 < L := barrierL_pos hd hlam hLam (hT0.le.trans hT1)
  have hgamma := (barrierGamma_bounds hL).1
  have hell' := mul_nonneg hgamma.le hell
  have hbudget := propagation_step_damping hd hlam hLam hH hT0 hT1 hh hhstar
  obtain ⟨hs, hq⟩ := gaussianBarrier_pos_quadratic hlam hh Lam H L
    (barrierGamma L * ell) tminus sblock hLam hell' hbudget x v P hp
  obtain ⟨hvball, hxball⟩ := gaussianBarrier_initial_previous_spatial hd hlam hLam
    hH hT0 hT1 hh hhstar hell' tminus sblock hv hkin hLip P ht hp
  have hW := two_le_barrierW (d := d) (lam := lam) (Lam := Lam) (T1 := T1) hH
  have hR : 0 < W * sqrt h := mul_pos (by linarith only [hW])
    (sqrt_pos.mpr hh)
  constructor
  · apply mem_closure_backwardCylinder_of_strict_spatial _ P hR _ _ hvball hxball
    · rw [propagation_block_radius_sq hh.le]
      change tminus + sblock - W ^ 2 * h < P.time
      have he : 4 * h ≤ W ^ 2 * h :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hW]) hh.le
      linarith
    · change P.time ≤ tminus + sblock
      linarith only [ht]
  · have hqover := qform_overlap hlam hh hs.le ht
      (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))
    have hqhalf : qform lam h (sigma + h)
        (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus)) ≤ L ^ 2 / 2 := by
      have he := mul_le_mul_of_nonneg_left hq.le (by norm_num : (0 : ℝ) ≤ 13 / 50)
      nlinarith
    have hs' : 0 ≤ P.time - tminus - (sblock - h) := by linarith only [hs, hh]
    have ht' : P.time - tminus - (sblock - h) ≤ h := by linarith only [ht]
    have hq' : qform lam h (P.time - tminus - (sblock - h))
        (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus)) ≤ L ^ 2 / 2 := by
      have he : P.time - tminus - (sblock - h) = sigma + h := by
        ring
      rwa [he]
    have hlower := gaussianBarrier_terminal_lower hh Lam H L ell tminus (sblock - h)
      hell (Xi_nonneg d (H := H) hlam hLam hh) hbudget x v P hs' ht' hq'
    have hupper := gaussianBarrier_initial_upper hlam hh Lam H L (barrierGamma L * ell)
      tminus sblock hLam hell' hbudget x v P ht
    have heq : barrierGamma L * ell * exp (L ^ 2 / 512) = ell * barrierCb L := by
      unfold barrierGamma
      have hexp : exp (-L ^ 2 / 512) * exp (L ^ 2 / 512) = 1 := by
        rw [← exp_add]
        have he : -L ^ 2 / 512 + L ^ 2 / 512 = 0 := by ring
        rw [he, exp_zero]
      calc
        _ = ell * barrierCb L *
          (exp (-L ^ 2 / 512) * exp (L ^ 2 / 512)) := by ring
        _ = _ := by rw [hexp, mul_one]
    exact (hupper.trans_eq heq).trans hlower

end

section
variable (hd : 1 ≤ d) {lam Lam H T0 T1 kx kv h ell TP : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (hH : 0 ≤ H) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) (hkx : 0 < kx) (hkv : 0 < kv) (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) (hell : 0 ≤ ell) (n : ℕ)
include hd hlam hLam hH hT0 hT1 hkx hkv hh hhstar hell

/-- Successive source Gaussian blocks propagate their comparison through the halved tube. -/
theorem propagation_overlap_induction (hnTP : (n : ℝ) * h ≤ TP)
    (A : FullKineticCoefficient d) (hA : FullElliptic lam Lam A)
    (O : Set (KineticPoint d)) (tminus : ℝ)
    {x v : ℝ → Vec d} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|)
    (htube : corridor tminus (-T0) TP (kx / 2) (kv / 2) x v ⊆ O)
    {p C_A : ℝ} (u : KineticPoint d → ℝ) (hnonneg : ∀ P ∈ O, 0 ≤ u P)
    (hu : IsAdmissibleSupersolution A O p C_A u)
    (hinitial : ∀ P ∈ corridor tminus (-T0) TP (kx / 2) (kv / 2) x v,
      P.time ≤ tminus → ell ≤ u P) :
    ∀ k : ℕ, k < n → ∀ P ∈ closure (backwardCylinder
      ⟨tminus + (k : ℝ) * h + h, x ((k : ℝ) * h + h), v ((k : ℝ) * h + h)⟩
      (barrierW d lam Lam H T1 * sqrt h)),
      gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
        ((barrierGamma (barrierL d lam Lam H T1)) ^ k *
          exp (-(barrierL d lam Lam H T1) ^ 2 / 512) * ell)
        tminus ((k : ℝ) * h) x v P ≤ u P := by
  let L := barrierL d lam Lam H T1
  let gamma := barrierGamma L
  let a := fun k : ℕ => gamma ^ k * exp (-L ^ 2 / 512) * ell
  have hL := barrierL_pos (H := H) hd hlam hLam (hT0.le.trans hT1)
  have hgamma := (barrierGamma_bounds hL).1
  have ha : ∀ k, 0 ≤ a k := fun k =>
    mul_nonneg (mul_nonneg (pow_nonneg hgamma.le k) (exp_pos _).le) hell
  have hstep : ∀ k, a (k + 1) = gamma * a k := by
    intro k
    dsimp only [a]
    rw [pow_succ]
    ring
  have hbudget := propagation_step_damping hd hlam hLam hH hT0 hT1 hh hhstar
  intro k
  induction k with
  | zero =>
    intro hkn
    simp only [Nat.cast_zero, zero_mul]
    have hb : h ≤ TP := by
      have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) hh.le
      norm_num at he
      exact he.trans hnTP
    apply propagation_one_block hd hlam hLam hH hT0 hT1 hkx hkv hh hhstar (ha 0)
      A hA O tminus 0 TP (by norm_num) (by simpa only [zero_add] using hb)
      hx hv hkin hLip htube u hnonneg hu
    intro P hP ht
    have hcont := propagation_block_containment hH hT0 hT1 hkx hkv hh hhstar
      tminus 0 TP (by norm_num) (by
        have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) hh.le
        norm_num at he ⊢
        exact he.trans hnTP) hv.continuous hkin hLip hP
    have hupper := gaussianBarrier_initial_upper hlam hh Lam H L (a 0) tminus 0
      hLam (ha 0) hbudget x v P ht
    have heq : a 0 * exp (L ^ 2 / 512) = ell := by
      dsimp only [a]
      rw [pow_zero, one_mul, mul_comm _ ell, mul_assoc, ← exp_add]
      simp only [neg_div, neg_add_cancel, exp_zero, mul_one]
    exact (hupper.trans_eq heq).trans (hinitial P hcont (by linarith only [ht]))
  | succ k ih =>
    intro hkn
    have hk := Nat.lt_trans (Nat.lt_succ_self k) hkn
    have hb : ((k + 1 : ℕ) : ℝ) * h + h ≤ TP := by
      have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) hh.le
      push_cast at he ⊢
      linarith only [he, hnTP]
    apply propagation_one_block hd hlam hLam hH hT0 hT1 hkx hkv hh hhstar (ha (k + 1))
      A hA O tminus (((k + 1 : ℕ) : ℝ) * h) TP (by positivity) hb
      hx hv hkin hLip htube u hnonneg hu
    intro P hP ht
    by_cases hp : 0 < gaussianBarrier lam Lam H h L (a (k + 1))
        tminus (((k + 1 : ℕ) : ℝ) * h) x v P
    · rw [hstep] at hp
      obtain ⟨hprev, hcompare⟩ := gaussianBarrier_overlap_compare hd hlam hLam hH hT0 hT1
        hh hhstar (ha k) tminus (((k + 1 : ℕ) : ℝ) * h)
        hv.continuous hkin hLip P ht hp
      have heq : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
      rw [heq, ← add_assoc] at hprev
      have hprevtime : ((k + 1 : ℕ) : ℝ) * h - h = (k : ℝ) * h := by
        rw [heq]
        ring
      rw [hprevtime] at hcompare
      rw [hstep]
      exact hcompare.trans (ih hk P hprev)
    · have hcont := propagation_block_containment hH hT0 hT1 hkx hkv hh hhstar
        tminus (((k + 1 : ℕ) : ℝ) * h) TP (by positivity) hb hv.continuous hkin hLip hP
      exact (le_of_not_gt hp).trans (hnonneg P (htube hcont))

/-- The source endpoint allowance closes propagation along a smooth approximating path. -/
theorem propagation_smooth_endpoint (hn : 0 < n) (hnTP : (n : ℝ) * h = TP)
    (A : FullKineticCoefficient d) (hA : FullElliptic lam Lam A)
    (O : Set (KineticPoint d)) (tminus : ℝ)
    {x v : ℝ → Vec d} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|)
    (htube : corridor tminus (-T0) TP (kx / 2) (kv / 2) x v ⊆ O)
    {p C_A : ℝ} (u : KineticPoint d → ℝ) (hnonneg : ∀ P ∈ O, 0 ≤ u P)
    (hu : IsAdmissibleSupersolution A O p C_A u)
    (hinitial : ∀ Q ∈ corridor tminus (-T0) TP (kx / 2) (kv / 2) x v,
      Q.time ≤ tminus → ell ≤ u Q)
    (P : KineticPoint d) (htime : P.time = tminus + TP)
    (hposition : vecEuclideanNorm (P.position - x TP) ≤
      (barrierL d lam Lam H T1 * sqrt lam / 8) * h ^ (3 / 2 : ℝ))
    (hvelocity : vecEuclideanNorm (P.velocity - v TP) ≤
      (barrierL d lam Lam H T1 * sqrt lam / 8) * sqrt h) :
    (barrierGamma (barrierL d lam Lam H T1)) ^ n * ell ≤ u P := by
  let L := barrierL d lam Lam H T1
  let W := barrierW d lam Lam H T1
  let C := L * sqrt lam / 8
  let a := (barrierGamma L) ^ (n - 1) * exp (-L ^ 2 / 512) * ell
  have hL : 0 < L := barrierL_pos hd hlam hLam (hT0.le.trans hT1)
  have hg := (barrierGamma_bounds hL).1
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hW : 2 ≤ W := two_le_barrierW hH
  have hCW : C < W := by
    have he : 0 ≤ L * sqrt lam := mul_nonneg hL.le (sqrt_nonneg _)
    dsimp only [C, W, barrierW]
    linarith only [he, mul_nonneg hH (sqrt_nonneg T1)]
  have hcube : W ≤ W ^ 3 := by
    have hw : 0 ≤ W := by linarith only [hW]
    have hw2 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    nlinarith only [mul_nonneg hw (sub_nonneg.mpr hw2)]
  have hR : 0 < W * sqrt h := mul_pos (by linarith only [hW])
    (sqrt_pos.mpr hh)
  have hnstep : ((n - 1 : ℕ) : ℝ) * h + h = TP := by
    have he := Nat.sub_add_cancel hn
    have he' := congrArg (fun k : ℕ => (k : ℝ) * h) he
    push_cast at he'
    linarith only [he', hnTP]
  have hclosure : P ∈ closure (backwardCylinder
      ⟨tminus + ((n - 1 : ℕ) : ℝ) * h + h,
        x (((n - 1 : ℕ) : ℝ) * h + h), v (((n - 1 : ℕ) : ℝ) * h + h)⟩
      (W * sqrt h)) := by
    rw [add_assoc tminus, hnstep]
    apply mem_closure_backwardCylinder_of_strict_spatial _ P hR
    · change tminus + TP - (W * sqrt h) ^ 2 < P.time
      rw [htime]
      nlinarith only [sq_pos_of_pos hR]
    · change P.time ≤ tminus + TP
      exact htime.le
    · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr
      exact hvelocity.trans_lt (mul_lt_mul_of_pos_right hCW (sqrt_pos.mpr hh))
    · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hR 3)).mpr
      have hrel : relativePosition ⟨tminus + TP, x TP, v TP⟩ P = P.position - x TP := by
        simp only [relativePosition, htime, sub_self, zero_smul, sub_zero]
      rw [hrel, sub_zero, propagation_block_radius_cube hh.le]
      exact hposition.trans_lt
        (mul_lt_mul_of_pos_right (hCW.trans_le hcube) (rpow_pos_of_pos hh _))
  have hcomparison := propagation_overlap_induction hd hlam hLam hH hT0 hT1 hkx hkv
    hh hhstar hell n hnTP.le A hA O tminus hx hv hkin hLip htube u hnonneg hu
    hinitial (n - 1) (Nat.sub_lt hn (by norm_num)) P hclosure
  have hbudget := propagation_step_damping hd hlam hLam hH hT0 hT1 hh hhstar
  have hs : P.time - tminus - ((n - 1 : ℕ) : ℝ) * h = h := by
    linarith only [htime, hnstep]
  have hPt : P.time - tminus = TP := by linarith only [htime]
  have hq := qform_endpoint_half hlam hh hL.le
    (P.position - x TP) (P.velocity - v TP) hposition hvelocity
  have hlower := gaussianBarrier_terminal_lower hh Lam H L a tminus
    (((n - 1 : ℕ) : ℝ) * h) ha (Xi_nonneg d (H := H) hlam hLam hh)
    hbudget x v P (by rw [hs]; exact hh.le) (by rw [hs]) (by rw [hs, hPt]; exact hq)
  have heq : a * barrierCb L = (barrierGamma L) ^ n * ell := by
    have hn' := (Nat.sub_add_cancel hn).symm
    rw [hn', pow_succ]
    dsimp only [a, barrierGamma]
    ring
  exact (heq.symm ▸ hlower).trans hcomparison
end

end

/-- The source ceiling partition has steps between half the allowed size and the allowed size. -/
theorem propagation_ceiling_steps {hs TP T1 : ℝ} (hhs : 0 < hs) (hTP : hs ≤ TP)
    (hT1 : TP ≤ T1) :
    0 < Nat.ceil (TP / hs) ∧
      0 < TP / (Nat.ceil (TP / hs) : ℝ) ∧
      TP / (Nat.ceil (TP / hs) : ℝ) ≤ hs ∧
      hs / 2 ≤ TP / (Nat.ceil (TP / hs) : ℝ) ∧
      Nat.ceil (TP / hs) ≤ Nat.ceil (T1 / hs) ∧
      (Nat.ceil (TP / hs) : ℝ) * (TP / (Nat.ceil (TP / hs) : ℝ)) = TP := by
  have hTP0 := hhs.trans_le hTP
  have hn := Nat.ceil_pos.mpr (div_pos hTP0 hhs)
  have hnr : 0 < (Nat.ceil (TP / hs) : ℝ) := Nat.cast_pos.mpr hn
  have hratio : 1 ≤ TP / hs := (le_div_iff₀ hhs).mpr (by simpa using hTP)
  have hlo := Nat.le_ceil (TP / hs)
  have hup := Nat.ceil_lt_add_one (div_pos hTP0 hhs).le
  have htwice : (Nat.ceil (TP / hs) : ℝ) ≤ 2 * (TP / hs) := by
    linarith only [hup, hratio]
  refine ⟨hn, div_pos hTP0 hnr, ?_, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hnr).mpr
    have he := (div_le_iff₀ hhs).mp hlo
    simpa only [mul_comm] using he
  · apply (le_div_iff₀ hnr).mpr
    have he := (le_div_iff₀ hhs).mp (by
      simpa only [mul_div_assoc] using htwice :
      (Nat.ceil (TP / hs) : ℝ) ≤ (2 * TP) / hs)
    nlinarith only [he]
  · exact Nat.ceil_mono (div_le_div_of_nonneg_right hT1 hhs.le)
  · field_simp

end HypoellipticAleksandrov.KineticAleksandrov.Holder
