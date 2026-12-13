module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.PropagationIterationSpatial
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! # Applying the literal source comparison inequality when both error terms vanish -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Holder

open Set MeasureTheory

/-- A smooth test with zero localized source and controlled kinetic boundary lies below u. -/
theorem admissible_test_le_of_zero_source {d} {A}
    {O} {p C_A} {u psi}
    (hu : IsAdmissibleSupersolution A O p C_A u) (P₀ : KineticPoint d) {R} (hR : 0 < R)
    (hQO : closure (backwardCylinder P₀ R) ⊆ O)
    (hpsi : IsSmoothNear psi (closure (backwardCylinder P₀ R)))
    (hboundary : ∀ P ∈ kineticBoundary P₀ R, psi P ≤ u P)
    (hsource : localizedSource A psi u =ᵐ[volume.restrict (backwardCylinder P₀ R)] 0) :
    ∀ P ∈ closure (backwardCylinder P₀ R), psi P ≤ u P := by
  have hnorm : eLpNorm (localizedSource A psi u) (ENNReal.ofReal p)
      (volume.restrict (backwardCylinder P₀ R)) = 0 := by
    rw [eLpNorm_congr_ae hsource, eLpNorm_zero]
  intro P hP
  have hpoint := (le_csSup ((isCompact_closure_backwardCylinder P₀ R hR).bddAbove_image
    (hpsi.continuousOn.sub (hu.1.mono hQO))) (mem_image_of_mem (fun T => psi T - u T) hP)).trans
    (hu.2 P₀ R hR hQO psi hpsi)
  rw [hnorm, ENNReal.toReal_zero, mul_zero, add_zero] at hpoint
  refine sub_nonpos.mp (hpoint.trans ?_)
  apply csSup_le ((kineticBoundary_nonempty P₀ hR).image _)
  rintro _ ⟨P, hP, rfl⟩
  exact max_le (sub_nonpos.mpr (hboundary P hP)) le_rfl

/-! # The source one-block comparison with all boundary and source terms discharged -/

/-- Initial-strip comparison propagates throughout the source block in the halved tube. -/
theorem propagation_one_block {d} (hd : 1 ≤ d)
    {lam Lam H T0 T1 kx kv h ell} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hH : 0 ≤ H) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) (hkx : 0 < kx) (hkv : 0 < kv)
    (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) (hell : 0 ≤ ell)
    (A : FullKineticCoefficient d) (hA : FullElliptic lam Lam A)
    O tminus sblock TP
    (hsblock : 0 ≤ sblock) (hblock : sblock + h ≤ TP)
    {x v} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (hLip : ∀ s t, PDE.vecEuclideanNorm (v s - v t) ≤ H * |s - t|)
    (htube : corridor tminus (-T0) TP (kx / 2) (kv / 2) x v ⊆ O)
    {p C_A} u (hnonneg : ∀ P ∈ O, 0 ≤ u P)
    (hu : IsAdmissibleSupersolution A O p C_A u)
    (hinit : ∀ P ∈ closure (backwardCylinder
      ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩
      (barrierW d lam Lam H T1 * Real.sqrt h)),
      P.time - tminus - sblock ≤ 0 →
      gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
        ell tminus sblock x v P ≤ u P) :
    ∀ P ∈ closure (backwardCylinder
      ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩
      (barrierW d lam Lam H T1 * Real.sqrt h)),
      gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
        ell tminus sblock x v P ≤ u P := by
  let R := barrierW d lam Lam H T1 * Real.sqrt h
  have hR : 0 < R := mul_pos
    (lt_of_lt_of_le (by norm_num) (two_le_barrierW hH)) (Real.sqrt_pos.mpr hh)
  have hQO := (propagation_block_containment hH hT0 hT1 hkx hkv hh hhstar
    tminus sblock TP hsblock hblock hv.continuous hkin hLip).trans htube
  apply admissible_test_le_of_zero_source hu ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩ hR hQO
    (by
      refine ⟨univ, isOpen_univ, subset_univ
        (closure (backwardCylinder { time := tminus + sblock + h, position := x (sblock + h), velocity := v (sblock + h) } R)), ?_⟩
      exact (contDiff_raw_gaussianBarrier hlam hh Lam H (barrierL d lam Lam H T1) ell tminus sblock hx hv).contDiffOn)
  · intro P hP
    have gaussianBarrier_nonpos_boundary :
      gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
      ell tminus sblock x v P ≤ 0 := by
      by_contra hn
      have hp := lt_of_not_ge hn
      obtain ⟨hc, hb⟩ := mem_kineticBoundary_iff.mp hP
      obtain ⟨hvball, hxball⟩ := gaussianBarrier_positive_lateral hd hlam hLam hH hT0 hT1
        hh hhstar hell tminus sblock hv.continuous hkin hLip P hc hp
      rcases hb with ht | hvface | ⟨hxface, _⟩
      · have hs := (gaussianBarrier_pos_quadratic hlam hh Lam H
          (barrierL d lam Lam H T1) ell tminus sblock hLam hell
            (propagation_step_damping hd hlam hLam hH hT0 hT1 hh hhstar) x v P hp).1
        have hW := two_le_barrierW (d := d) (lam := lam) (Lam := Lam) (T1 := T1) hH
        rw [propagation_block_radius_sq hh.le] at ht
        have he : 4 * h ≤ barrierW d lam Lam H T1 ^ 2 * h := mul_le_mul_of_nonneg_right (by nlinarith only [hW]) hh.le
        linarith only [ht, hs, he, hh]
      · exact (ne_of_lt hvball) hvface
      · exact (ne_of_lt hxball) hxface
    exact (gaussianBarrier_nonpos_boundary).trans
      (hnonneg P (hQO (mem_kineticBoundary_iff.mp hP).1))
  · let L := barrierL d lam Lam H T1
    let S := {P : KineticPoint d | 0 < P.time - tminus - sblock ∧
      P.time - tminus - sblock ≤ h}
    have ht : Continuous (fun P : KineticPoint d => P.time - tminus - sblock) :=
      (continuous_time.sub continuous_const).sub continuous_const
    have hs := (ae_restrict_iff' ((isOpen_lt continuous_const ht).measurableSet.inter
      (isClosed_le ht continuous_const).measurableSet)).mp
      (gaussianBarrier_sign hlam hh Lam H L ell tminus sblock hLam hH hell A hA
        hx hv hkin hLip)
    let Q := backwardCylinder
      ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩ R
    filter_upwards [hs.filter_mono (ae_restrict_le),
      ae_restrict_mem (isOpen_backwardCylinder _ R hR).measurableSet] with P hsign hP
    by_cases hp : u P < gaussianBarrier lam Lam H h L ell tminus sblock x v P
    · have hc := subset_closure hP
      have hmem : P ∈ S := ⟨(by
        grind), by linarith only [((closure_backwardCylinder_bounds
          ⟨tminus + sblock + h, x (sblock + h), v (sblock + h)⟩
          hR hc).2.1)]⟩
      rw [localizedSource, Set.indicator_of_mem (show P ∈ {Q | u Q <
        gaussianBarrier lam Lam H h L ell tminus sblock x v Q} from hp)]
      exact max_eq_right ((hsign hmem).1.trans (hsign hmem).2)
    · rw [localizedSource, Set.indicator_of_notMem (show P ∉ {Q | u Q <
        gaussianBarrier lam Lam H h L ell tminus sblock x v Q} from hp)]
      rfl

/-! # Gaussian height estimates for source overlap induction -/

/-- Before the block starts its positive Gaussian height is at most the source loss factor. -/
theorem gaussianBarrier_initial_upper {d} {lam h}
    (hlam : 0 < lam) (hh : 0 < h) Lam H L ell tminus sblock
    (hLam : lam ≤ Lam) (hell : 0 ≤ ell)
    (hbudget : Xi d lam Lam H h * h ≤ L ^ 2 / 4)
    x v (P : KineticPoint d)
    (_ht : P.time - tminus - sblock ≤ 0) :
    gaussianBarrier lam Lam H h L ell tminus sblock x v P ≤
      ell * Real.exp (L ^ 2 / 512) := by
  by_cases hp : 0 < gaussianBarrier lam Lam H h L ell tminus sblock x v P
  · have hs := (gaussianBarrier_pos_quadratic hlam hh Lam H L ell tminus sblock
      hLam hell hbudget x v P hp).1
    have hq :
      0 ≤ qform lam h (P.time - tminus - sblock) ((P.position - x (P.time - tminus))) ((P.velocity - v (P.time - tminus))) :=
      blockQuadratic_nonneg (posDef_gramian hlam hh hs.le).inv.posSemidef (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))
    have hexp : Real.exp (-Xi d lam Lam H h * (P.time - tminus - sblock) -
        qform lam h (P.time - tminus - sblock)
          (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) ≤
        Real.exp (L ^ 2 / 512) := by
      apply Real.exp_le_exp.mpr
      linarith only [(mul_le_mul_of_nonneg_left hs.le (Xi_nonneg d (H := H) hlam hLam hh)), hbudget, hq]
    rw [gaussianBarrier_eq_formula]
    dsimp only [gaussianFormula]
    have hc := barrierCutoff_bounds ((P.time - tminus - sblock) / h)
    have hg : 0 ≤ Real.exp (-Xi d lam Lam H h * (P.time - tminus - sblock) -
        qform lam h (P.time - tminus - sblock)
          (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) -
        Real.exp (-L ^ 2) := by
      rw [gaussianBarrier_eq_formula] at hp
      exact (pos_of_mul_pos_right hp (mul_nonneg hell hc.1)).le
    calc
      _ ≤ ell * (Real.exp (-Xi d lam Lam H h * (P.time - tminus - sblock) -
          qform lam h (P.time - tminus - sblock)
            (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))) -
          Real.exp (-L ^ 2)) := by
        nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc.2 hell) hg]
      _ ≤ ell * Real.exp (L ^ 2 / 512) :=
        mul_le_mul_of_nonneg_left
          ((sub_le_self _ (Real.exp_pos _).le).trans hexp) hell
  · exact (le_of_not_gt hp).trans (mul_nonneg hell (Real.exp_pos _).le)

/-- In the terminal half-height ellipsoid the Gaussian dominates the source block height. -/
theorem gaussianBarrier_terminal_lower {d} {lam h}
    (hh : 0 < h) Lam H L ell tminus sblock (hell : 0 ≤ ell)
    (hXi : 0 ≤ Xi d lam Lam H h) (hbudget : Xi d lam Lam H h * h ≤ L ^ 2 / 4)
    x v (P : KineticPoint d)
    (hs : 0 ≤ P.time - tminus - sblock) (ht : P.time - tminus - sblock ≤ h)
    (hq : qform lam h (P.time - tminus - sblock)
      (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus)) ≤ L ^ 2 / 2) :
    ell * barrierCb L ≤ gaussianBarrier lam Lam H h L ell tminus sblock x v P := by
  rw [gaussianBarrier_eq_formula]
  dsimp [gaussianFormula]
  rw [barrierCutoff_one (div_nonneg hs hh.le), mul_one]
  apply mul_le_mul_of_nonneg_left _ hell
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  linarith only [(mul_le_mul_of_nonneg_left ht hXi).trans hbudget, hq]

open Filter
open scoped Topology

/-! # Closed top-face and adjacent-block geometry -/

/-- Interior spatial coordinates and the closed terminal time belong to the cylinder closure. -/
theorem mem_closure_backwardCylinder_of_strict_spatial {d}
    P₀ P {R} (_hR : 0 < R)
    (htlo : P₀.time - R ^ 2 < P.time) (htup : P.time ≤ P₀.time)
    (hv : P.velocity ∈ PDE.euclideanBall P₀.velocity R)
    (hx : relativePosition P₀ P ∈ PDE.euclideanBall (0 : PDE.Vec d) (R ^ 3)) :
    P ∈ closure (backwardCylinder P₀ R) := by
  by_cases ht : P.time < P₀.time
  · exact subset_closure ⟨htlo, ht, hv, hx⟩
  let f : ℝ → KineticPoint d := fun r =>
    ⟨P.time + r, P.position + r • P₀.velocity, P.velocity⟩
  have hf0 : f 0 = P := by simp [f]
  have hlimit : Tendsto f (𝓝[<] 0) (𝓝 P) :=
    hf0 ▸ (KineticPoint.continuous_mk
      (continuous_const.add continuous_id)
      (continuous_const.add (continuous_id.smul continuous_const)) continuous_const).continuousAt.tendsto.mono_left inf_le_left
  apply mem_closure_of_tendsto hlimit
  filter_upwards [(continuousAt_const.add continuousAt_id).eventually
    (lt_mem_nhds (by simpa using htlo)) |>.filter_mono inf_le_left, self_mem_nhdsWithin] with r hr hneg
  refine ⟨hr, ?_, hv, ?_⟩
  · change P.time + r < P₀.time
    rw [le_antisymm htup (le_of_not_gt ht)]
    change r < 0 at hneg
    linarith only [hneg]
  · have hrel : relativePosition P₀ (f r) = relativePosition P₀ P := by
      ext i
      simp [relativePosition, f]
      ring
    simpa [hrel] using hx

/-! # The preceding Gaussian dominates each positive initial-strip point -/

/-- The source overlap contraction gives both preceding-block membership and height control. -/
theorem gaussianBarrier_overlap_compare {d} (hd : 1 ≤ d)
    {lam Lam H T0 T1 kx kv h ell} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hH : 0 ≤ H) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) (hh : 0 < h)
    (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) (hell : 0 ≤ ell)
    tminus sblock {x v} (hv : Continuous v)
    (hkin : ∀ t, HasDerivAt x (v t) t)
    (hLip : ∀ s t, PDE.vecEuclideanNorm (v s - v t) ≤ H * |s - t|)
    (P : KineticPoint d) (ht : P.time - tminus - sblock ≤ 0)
    (hp : 0 < gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
      (barrierGamma (barrierL d lam Lam H T1) * ell) tminus sblock x v P) :
    P ∈ closure (backwardCylinder ⟨tminus + sblock, x sblock, v sblock⟩
      (barrierW d lam Lam H T1 * Real.sqrt h)) ∧
      gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
        (barrierGamma (barrierL d lam Lam H T1) * ell) tminus sblock x v P ≤
      gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
        ell tminus (sblock - h) x v P := by
  let L := barrierL d lam Lam H T1
  let W := barrierW d lam Lam H T1
  have hL : 0 < L := barrierL_pos hd hlam hLam (hT0.le.trans hT1)
  have hell' := mul_nonneg ((barrierGamma_bounds hL).1).le hell
  have hbudget := propagation_step_damping hd hlam hLam hH hT0 hT1 hh hhstar
  obtain ⟨hs, hq⟩ := gaussianBarrier_pos_quadratic hlam hh Lam H L
    (barrierGamma L * ell) tminus sblock hLam hell' hbudget x v P hp
  obtain ⟨hvball, hxball⟩ :
    P.velocity ∈ PDE.euclideanBall (v sblock)
      (barrierW d lam Lam H T1 * Real.sqrt h) ∧
    relativePosition ⟨tminus + sblock, x sblock, v sblock⟩ P ∈
      PDE.euclideanBall (0 : PDE.Vec d) ((barrierW d lam Lam H T1 * Real.sqrt h) ^ 3) := by
    let L := barrierL d lam Lam H T1
    let W := barrierW d lam Lam H T1
    let C := (3 / 2 : ℝ) * L * Real.sqrt lam
    let b := sblock
    let s := P.time - tminus
    let R := W * Real.sqrt h
    let P₀ : KineticPoint d := ⟨tminus + sblock, x b, v b⟩
    have hW2 : 2 ≤ W := two_le_barrierW hH
    have hW : 0 < W := by positivity
    have hR := mul_pos hW (Real.sqrt_pos.mpr hh)
    have hbudget := propagation_step_damping hd hlam hLam hH hT0 hT1 hh hhstar
    obtain ⟨hs0, _⟩ := gaussianBarrier_pos_quadratic hlam hh Lam H L (barrierGamma L * ell) tminus sblock
      hLam hell' hbudget x v P hp
    obtain ⟨hy, hV⟩ := gaussianBarrier_positive_set hlam hh Lam H L (barrierGamma L * ell) tminus sblock
      hLam hell' (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hbudget x v P (ht.trans hh.le) hp
    have hdelta : 0 ≤ b - s ∧ b - s ≤ 2 * h := by
      constructor <;> linarith only [hs0, ht, hh]
    have hhT1 : h ≤ T1 := by
      linarith only [((propagation_step_time hH hh hhstar).2), hT1, hh]
    have hhalf : h ≤ Real.sqrt T1 * Real.sqrt h := by
      nlinarith only [(mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hhT1) (Real.sqrt_nonneg h)), Real.sq_sqrt hh.le]
    have hthree : h ^ 2 ≤ Real.sqrt T1 * h ^ (3 / 2 : ℝ) := by
      have he : h ^ 2 = h ^ (3 / 2 : ℝ) * Real.sqrt h := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hh]
        norm_num
      rw [he]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt hhT1) (Real.rpow_nonneg hh.le _)
    have hpathv := hLip s b
    rw [abs_sub_comm, abs_of_nonneg hdelta.1] at hpathv
    have hveq : P.velocity - v b = (P.velocity - v s) + (v s - v b) := by abel
    have hvbound : PDE.vecEuclideanNorm (P.velocity - v b) ≤
        (C + 2 * H * Real.sqrt T1) * Real.sqrt h := by
      rw [hveq]
      apply (PDE.vecEuclideanNorm_add_le _ _).trans
      calc
        _ ≤ C * Real.sqrt h + H * (b - s) := add_le_add hV hpathv
        _ ≤ C * Real.sqrt h + H * (2 * h) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hdelta.2 hH)
        _ ≤ C * Real.sqrt h + (2 * H) * (Real.sqrt T1 * Real.sqrt h) := by
          nlinarith only [(mul_le_mul_of_nonneg_left hhalf (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH))]
        _ = _ := by ring
    have hrel : relativePosition P₀ P = (P.position - x s) +
        (x s - x b - (s - b) • v b) := by
      ext i
      simp only [relativePosition, P₀, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hrem := skeleton_position_remainder_le hv hkin hLip s b (sub_nonneg.mp hdelta.1)
    have hdeltaSq :=
      (sq_le_sq₀ hdelta.1 (by positivity)).mpr hdelta.2
    have hxb : PDE.vecEuclideanNorm (relativePosition P₀ P) ≤
        (C + 2 * H * Real.sqrt T1) * h ^ (3 / 2 : ℝ) := by
      rw [hrel]
      apply (PDE.vecEuclideanNorm_add_le _ _).trans
      calc
        _ ≤ C * h ^ (3 / 2 : ℝ) + H * (b - s) ^ 2 / 2 := add_le_add hy hrem
        _ ≤ C * h ^ (3 / 2 : ℝ) + H * (2 * h) ^ 2 / 2 :=
          add_le_add le_rfl (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdeltaSq hH) (by norm_num))
        _ = C * h ^ (3 / 2 : ℝ) + (2 * H) * h ^ 2 := by ring
        _ ≤ C * h ^ (3 / 2 : ℝ) + (2 * H) * (Real.sqrt T1 * h ^ (3 / 2 : ℝ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hthree (by positivity))
        _ = _ := by ring
    have hCW : C + 2 * H * Real.sqrt T1 < W := by dsimp [C, L, W, barrierW]; linarith
    constructor
    · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr
      exact hvbound.trans_lt (mul_lt_mul_of_pos_right hCW (Real.sqrt_pos.mpr hh))
    · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hR 3)).mpr
      rw [sub_zero, propagation_block_radius_cube hh.le]
      refine hxb.trans_lt (mul_lt_mul_of_pos_right (hCW.trans_le ?_)
        (Real.rpow_pos_of_pos hh _))
      have hsq : 1 ≤ W ^ 2 := by nlinarith only [hW2]
      nlinarith only [mul_nonneg hW.le (sub_nonneg.mpr hsq)]
  have hW := two_le_barrierW (d := d) (lam := lam) (Lam := Lam) (T1 := T1) hH
  have hR := mul_pos (by linarith only [hW])
    (Real.sqrt_pos.mpr hh)
  constructor
  · apply mem_closure_backwardCylinder_of_strict_spatial _ P hR _ _ hvball hxball
    · rw [propagation_block_radius_sq hh.le]
      change tminus + sblock - W ^ 2 * h < P.time
      have he : 4 * h ≤ W ^ 2 * h :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hW]) hh.le
      linarith
    · linarith only [ht]
  · have hlower := gaussianBarrier_terminal_lower hh Lam H L ell tminus (sblock - h)
      hell (Xi_nonneg d (H := H) hlam hLam hh) hbudget x v P (by linarith) (by linarith only [ht]) (by
        have he : P.time - tminus - (sblock - h) = (P.time - tminus - sblock) + h := by
          ring
        rw [he]
        nlinarith only [(qform_overlap hlam hh hs.le ht
          (P.position - x (P.time - tminus)) (P.velocity - v (P.time - tminus))), (mul_le_mul_of_nonneg_left hq.le (by norm_num : (0 : ℝ) ≤ 13 / 50)), sq_nonneg L])
    refine ((gaussianBarrier_initial_upper hlam hh Lam H L (barrierGamma L * ell)
      tminus sblock hLam hell' hbudget x v P ht).trans_eq ?_).trans hlower
    unfold barrierGamma
    have hexp : Real.exp (-L ^ 2 / 512) * Real.exp (L ^ 2 / 512) = 1 := by
      rw [← Real.exp_add]
      have he : -L ^ 2 / 512 + L ^ 2 / 512 = 0 := by ring
      rw [he, Real.exp_zero]
    calc
      _ = ell * barrierCb L *
        (Real.exp (-L ^ 2 / 512) * Real.exp (L ^ 2 / 512)) := by ring
      _ = _ := by rw [hexp, mul_one]

/-! # Source overlap induction on the finite Gaussian block chain -/

/-- Successive source Gaussian blocks propagate their comparison through the halved tube. -/
theorem propagation_overlap_induction {d} (hd : 1 ≤ d)
    {lam Lam H T0 T1 kx kv h ell TP} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hH : 0 ≤ H) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) (hkx : 0 < kx) (hkv : 0 < kv)
    (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) (hell : 0 ≤ ell)
    (n : ℕ) (hnTP : n * h ≤ TP)
    (A : FullKineticCoefficient d) (hA : FullElliptic lam Lam A)
    O tminus
    {x v} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (hLip : ∀ s t, PDE.vecEuclideanNorm (v s - v t) ≤ H * |s - t|)
    (htube : corridor tminus (-T0) TP (kx / 2) (kv / 2) x v ⊆ O)
    {p C_A} u (hnonneg : ∀ P ∈ O, 0 ≤ u P)
    (hu : IsAdmissibleSupersolution A O p C_A u)
    (hinitial : ∀ P ∈ corridor tminus (-T0) TP (kx / 2) (kv / 2) x v,
      P.time ≤ tminus → ell ≤ u P) :
    ∀ k, k < n → ∀ P ∈ closure (backwardCylinder
      ⟨tminus + k * h + h, x (k * h + h), v (k * h + h)⟩
      (barrierW d lam Lam H T1 * Real.sqrt h)),
      gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
        ((barrierGamma (barrierL d lam Lam H T1)) ^ k *
          Real.exp (-(barrierL d lam Lam H T1) ^ 2 / 512) * ell)
        tminus (k * h) x v P ≤ u P := by
  let L := barrierL d lam Lam H T1
  let gamma := barrierGamma L
  let a := fun k => gamma ^ k * Real.exp (-L ^ 2 / 512) * ell
  have ha : ∀ k, 0 ≤ a k := fun k =>
    mul_nonneg (mul_nonneg (pow_nonneg
      (barrierGamma_bounds (barrierL_pos hd hlam hLam (hT0.le.trans hT1))).1.le k) (Real.exp_pos _).le) hell
  have hstep : ∀ k, a (k + 1) = gamma * a k := by
    intro k
    dsimp only [a]
    ring
  intro k
  induction k with
  | zero =>
    intro hkn
    simp only [Nat.cast_zero, zero_mul]
    have hb := by
      have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) hh.le
      norm_num at he
      exact he.trans hnTP
    apply propagation_one_block hd hlam hLam hH hT0 hT1 hkx hkv hh hhstar (ha 0)
      A hA O tminus 0 TP (by norm_num) (by simpa using hb)
      hx hv hkin hLip htube u hnonneg hu
    intro P hP ht
    refine ((gaussianBarrier_initial_upper hlam hh Lam H L (a 0) tminus 0
      hLam (ha 0) (propagation_step_damping hd hlam hLam hH hT0 hT1 hh hhstar) x v P ht).trans_eq ?_).trans (hinitial P
        (propagation_block_containment hH hT0 hT1 hkx hkv hh hhstar
          tminus 0 TP (by norm_num) (by
            bound) hv.continuous hkin hLip hP) (by linarith only [ht]))
    dsimp [a]
    rw [pow_zero, one_mul, mul_comm _ ell, mul_assoc, ← Real.exp_add]
    simp [neg_div, neg_add_cancel, Real.exp_zero, mul_one]
  | succ k ih =>
    intro hkn
    have hb : (k + 1 : ℕ) * h + h ≤ TP := by
      have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) hh.le
      push_cast at he ⊢
      linarith
    apply propagation_one_block hd hlam hLam hH hT0 hT1 hkx hkv hh hhstar (ha (k + 1))
      A hA O tminus ((k + 1 : ℕ) * h) TP (by positivity) hb
      hx hv hkin hLip htube u hnonneg hu
    intro P hP ht
    by_cases hp : 0 < gaussianBarrier lam Lam H h L (a (k + 1))
        tminus ((k + 1 : ℕ) * h) x v P
    · rw [hstep] at hp
      obtain ⟨hprev, hcompare⟩ := gaussianBarrier_overlap_compare hd hlam hLam hH hT0 hT1
        hh hhstar (ha k) tminus ((k + 1 : ℕ) * h)
        hv.continuous hkin hLip P ht hp
      have heq : (k + 1 : ℕ) * h = k * h + h := by push_cast; ring
      rw [heq, ← add_assoc] at hprev
      have hprevtime : (k + 1 : ℕ) * h - h = k * h := by
        rw [heq]
        ring
      rw [hprevtime] at hcompare
      rw [hstep]
      grind
    · exact (le_of_not_gt hp).trans (hnonneg P (htube
        (propagation_block_containment hH hT0 hT1 hkx hkv hh hhstar
          tminus ((k + 1 : ℕ) * h) TP (by positivity) hb hv.continuous hkin hLip hP)))

/-! # Endpoint allowance and the source half-height quadratic estimate -/

/-- Cancelling a positive spatial scale preserves the Euclidean endpoint allowance. -/
theorem endpoint_scaled_norm_le {d} {a C} (ha : 0 < a)
    (y : PDE.Vec d) (hy : PDE.vecEuclideanNorm y ≤ C * a) :
    PDE.vecEuclideanNorm (a⁻¹ • y) ≤ C := by
  rw [PDE.vecEuclideanNorm_smul, abs_of_pos (inv_pos.mpr ha)]
  exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr ha.le)).trans_eq (by field_simp)

/-! # Endpoint closure of the finite source Gaussian chain -/

/-- The source endpoint allowance closes propagation along a smooth approximating path. -/
theorem propagation_smooth_endpoint {d} (hd : 1 ≤ d)
    {lam Lam H T0 T1 kx kv h ell TP} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hH : 0 ≤ H) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) (hkx : 0 < kx) (hkv : 0 < kv)
    (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) (hell : 0 ≤ ell)
    (n : ℕ) (hn : 0 < n) (hnTP : n * h = TP)
    A (hA : FullElliptic lam Lam A)
    O tminus
    {x v} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (hLip : ∀ s t, PDE.vecEuclideanNorm (v s - v t) ≤ H * |s - t|)
    (htube : corridor tminus (-T0) TP (kx / 2) (kv / 2) x v ⊆ O)
    {p C_A} u (hnonneg : ∀ P ∈ O, 0 ≤ u P)
    (hu : IsAdmissibleSupersolution A O p C_A u)
    (hinitial : ∀ Q ∈ corridor tminus (-T0) TP (kx / 2) (kv / 2) x v,
      Q.time ≤ tminus → ell ≤ u Q)
    (P : KineticPoint d) (htime : P.time = tminus + TP)
    (hposition : PDE.vecEuclideanNorm (P.position - x TP) ≤
      (barrierL d lam Lam H T1 * Real.sqrt lam / 8) * h ^ (3 / 2 : ℝ))
    (hvelocity : PDE.vecEuclideanNorm (P.velocity - v TP) ≤
      (barrierL d lam Lam H T1 * Real.sqrt lam / 8) * Real.sqrt h) :
    (barrierGamma (barrierL d lam Lam H T1)) ^ n * ell ≤ u P := by
  let L := barrierL d lam Lam H T1
  let W := barrierW d lam Lam H T1
  let C := L * Real.sqrt lam / 8
  let a := barrierGamma L ^ (n - 1) * Real.exp (-L ^ 2 / 512) * ell
  have hL : 0 < L := barrierL_pos hd hlam hLam (hT0.le.trans hT1)
  have hg := (barrierGamma_bounds hL).1
  have hW : 2 ≤ W := two_le_barrierW hH
  have hCW : C < W := by
    have he : 0 ≤ L * Real.sqrt lam := mul_nonneg hL.le (Real.sqrt_nonneg _)
    dsimp [C, W, barrierW]
    linarith only [he, mul_nonneg hH (Real.sqrt_nonneg T1)]
  have hR := mul_pos (by linarith only [hW])
    (Real.sqrt_pos.mpr hh)
  have hnstep : (n - 1 : ℕ) * h + h = TP := by
    have he' := congrArg (fun k : ℕ => (k : ℝ) * h) (Nat.sub_add_cancel hn)
    push_cast at he'
    linarith
  have hcomparison := propagation_overlap_induction hd hlam hLam hH hT0 hT1 hkx hkv
    hh hhstar hell n hnTP.le A hA O tminus hx hv hkin hLip htube u hnonneg hu
    hinitial (n - 1) (Nat.sub_lt hn (by norm_num)) P (by
      rw [add_assoc, hnstep]
      apply mem_closure_backwardCylinder_of_strict_spatial _ P hR
      · simp [*]
      · exact htime.le
      · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr
        exact hvelocity.trans_lt (mul_lt_mul_of_pos_right hCW (Real.sqrt_pos.mpr hh))
      · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hR 3)).mpr
        have hrel : relativePosition ⟨tminus + TP, x TP, v TP⟩ P = P.position - x TP := by
          simp [relativePosition, htime]
        rw [hrel, sub_zero, propagation_block_radius_cube hh.le]
        refine hposition.trans_lt
          (mul_lt_mul_of_pos_right (hCW.trans_le ?_) (Real.rpow_pos_of_pos hh _))
        have hw : 0 ≤ W := by positivity
        bound)
  have hs : P.time - tminus - (n - 1 : ℕ) * h = h := by linarith
  have hPt : P.time - tminus = TP := by linarith only [htime]
  have hq : qform lam h h (P.position - x TP) (P.velocity - v TP) ≤ L ^ 2 / 2 := by
    let y := P.position - x TP
    let V := P.velocity - v TP
    let C := L * Real.sqrt lam / 8
    have hC : 0 ≤ C := by positivity
    have hV' := endpoint_scaled_norm_le (Real.sqrt_pos.mpr hh) V hvelocity
    rw [Real.sqrt_eq_rpow] at hV'
    have hysq := (sq_le_sq₀ (PDE.vecEuclideanNorm_nonneg _) hC).mpr
      (endpoint_scaled_norm_le (Real.rpow_pos_of_pos hh (3 / 2)) y hposition)
    have hVsq := (sq_le_sq₀ (PDE.vecEuclideanNorm_nonneg _) hC).mpr hV'
    rw [PDE.vecEuclideanNorm_sq] at hysq hVsq
    have hn : PDE.vecNormSq ((h ^ (3 / 2 : ℝ))⁻¹ • y) +
        PDE.vecNormSq ((h ^ (1 / 2 : ℝ))⁻¹ • V) ≤ 2 * C ^ 2 := by linarith
    have qform_endpoint_upper :
      qform lam h h y V ≤ 16 / lam *
      (PDE.vecNormSq ((h ^ (3 / 2 : ℝ))⁻¹ • y) +
        PDE.vecNormSq ((h ^ (1 / 2 : ℝ))⁻¹ • V)) := by
      rw [qform_eq_dimensionless lam hh, div_self hh.ne']
      have he := by
        have hM := posDef_ghat hlam (show -(1 / 128 : ℝ) ≤ 1 by norm_num)
        have hc := show 0 < lam / 16 by positivity
        have hscalar : ((lam / 16) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := Matrix.PosDef.one.smul hc
        have he := blockQuadratic_mono hM.inv.isHermitian.isSymm hscalar.inv.isHermitian.isSymm
          (covariance_inv_antitone hscalar hM (ghat_one_lower hlam)) ((h ^ (3 / 2 : ℝ))⁻¹ • y) ((h ^ (1 / 2 : ℝ))⁻¹ • V)
        rw [covariance_scalar_one_inv hc, blockQuadratic_smul, blockQuadratic_one] at he
        exact he
      convert he using 1
      field_simp
    apply (qform_endpoint_upper).trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_)
    rw [div_pow, mul_pow, Real.sq_sqrt hlam.le]
    field_simp
    nlinarith only [sq_nonneg L]
  have hlower := gaussianBarrier_terminal_lower hh Lam H L a tminus
    ((n - 1 : ℕ) * h) (by positivity) (Xi_nonneg d hlam hLam hh)
    (propagation_step_damping hd hlam hLam hH hT0 hT1 hh hhstar) x v P (by rw [hs]; exact hh.le) (by rw [hs]) (by rw [hs, hPt]; exact hq)
  have heq : a * barrierCb L = barrierGamma L ^ n * ell := by
    rw [((Nat.sub_add_cancel hn).symm), pow_succ]
    dsimp only [a, barrierGamma]
    ring
  linarith

/-! # Uniform step bounds for the source ceiling partition -/

/-- The source ceiling partition has steps between half the allowed size and the allowed size. -/
theorem propagation_ceiling_steps {hs TP T1} (hhs : 0 < hs) (hTP : hs ≤ TP)
    (hT1 : TP ≤ T1) :
    0 < Nat.ceil (TP / hs) ∧
      0 < TP / (Nat.ceil (TP / hs) : ℝ) ∧
      TP / (Nat.ceil (TP / hs)) ≤ hs ∧
      hs / 2 ≤ TP / (Nat.ceil (TP / hs)) ∧
      Nat.ceil (TP / hs) ≤ Nat.ceil (T1 / hs) ∧
      (Nat.ceil (TP / hs)) * (TP / (Nat.ceil (TP / hs))) = TP := by
  have hTP0 := hhs.trans_le hTP
  have hn := Nat.ceil_pos.mpr (div_pos hTP0 hhs)
  have hnr : 0 < (Nat.ceil (TP / hs) : ℝ) := Nat.cast_pos.mpr hn
  have hratio : 1 ≤ TP / hs := (le_div_iff₀ hhs).mpr (by simpa using hTP)
  have htwice : (Nat.ceil (TP / hs)) ≤ 2 * (TP / hs) := by
    linarith only [Nat.ceil_lt_add_one (div_pos hTP0 hhs).le, hratio]
  refine ⟨hn, div_pos hTP0 hnr, ?_, ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hnr).mpr
    simpa [mul_comm] using (div_le_iff₀ hhs).mp (Nat.le_ceil (TP / hs))
  · apply (le_div_iff₀ hnr).mpr
    nlinarith only [(le_div_iff₀ hhs).mp (by
      simpa [mul_div_assoc] using htwice :
      (Nat.ceil (TP / hs)) ≤ 2 * TP / hs)]
  · bound
  · field_simp

/-! # Halved corridors under uniform smooth skeleton approximation -/

/-- A uniformly close path's halved corridor lies in the original full corridor. -/
theorem corridor_half_subset_of_approximation {d}
    tminus a b kx kv eps (x v y w : ℝ → PDE.Vec d)
    (hex : eps ≤ kx / 2) (hev : eps ≤ kv / 2)
    (hclose : ∀ s ∈ Icc a b, PDE.vecEuclideanNorm (y s - x s) < eps ∧
      PDE.vecEuclideanNorm (w s - v s) < eps) :
    corridor tminus a b (kx / 2) (kv / 2) y w ⊆ corridor tminus a b kx kv x v := by
  intro P hP
  obtain ⟨ht, hx, hv⟩ := hP
  have hc := hclose (P.time - tminus) ht
  refine ⟨ht, ?_, ?_⟩
  · have heq : P.position - x (P.time - tminus) =
        P.position - y (P.time - tminus) + (y (P.time - tminus) - x (P.time - tminus)) :=
      by abel
    rw [heq]
    apply (PDE.vecEuclideanNorm_add_le _ _).trans
    linarith
  · have heq : P.velocity - v (P.time - tminus) =
        P.velocity - w (P.time - tminus) + (w (P.time - tminus) - v (P.time - tminus)) :=
      by abel
    rw [heq]
    apply (PDE.vecEuclideanNorm_add_le _ _).trans
    linarith

/-! # Propagation with the explicit source constant for C-one-one skeletons -/

/-- The explicit source constant propagates along the original C-one-one skeleton. -/
theorem propagation_explicit d (hd : 1 ≤ d) lam Lam H T0 T1 kx kv
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hH : 0 < H)
    (hkx : 0 < kx) (hkv : 0 < kv) (hT0 : 0 < T0) (hT1 : T0 ≤ T1)
    p C_A (_hp : 1 ≤ p) A
    (hA : FullElliptic lam Lam A) O (_hO : IsOpen O)
    tminus (P : KineticPoint d) (_hPO : P ∈ O)
    (hTP0 : T0 ≤ P.time - tminus) (hTP1 : P.time - tminus ≤ T1)
    x v (hsk : IsSkeleton x v H (-T0) (P.time - tminus))
    (hxP : x (P.time - tminus) = P.position) (hvP : v (P.time - tminus) = P.velocity)
    (htube : corridor tminus (-T0) (P.time - tminus) kx kv x v ⊆ O)
    ell (hell : 0 ≤ ell) u
    (hnonneg : ∀ Q ∈ O, 0 ≤ u Q) (hu : IsAdmissibleSupersolution A O p C_A u)
    (hinitial : ∀ Q ∈ corridor tminus (-T0) (P.time - tminus) kx kv x v,
      Q.time ≤ tminus → ell ≤ u Q) :
    (barrierGamma (barrierL d lam Lam H T1)) ^
      Nat.ceil (T1 / stepSize d lam Lam H T0 T1 kx kv) * ell ≤ u P := by
  let TP := P.time - tminus
  let hs := stepSize d lam Lam H T0 T1 kx kv
  let L := barrierL d lam Lam H T1
  let C := L * Real.sqrt lam / 8
  have hhs : 0 < hs := by
    have hW : 0 < barrierW d lam Lam H T1 := lt_of_lt_of_le (by norm_num) (two_le_barrierW hH.le)
    obtain ⟨hc1, hc2⟩ := tubeConstants_pos (d := d) (lam := lam) (Lam := Lam) (T1 := T1) hH.le
    apply lt_min
    · positivity
    · apply lt_min <;> positivity
  obtain ⟨hn, hh, hhstar, hhalf, hnstar, hnTP⟩ :=
    propagation_ceiling_steps hhs (by
      linarith only [(propagation_step_time hH.le hhs (le_refl hs)).2, hTP0, hhs]) hTP1
  let n := Nat.ceil (TP / hs)
  have hL : 0 < L := barrierL_pos hd hlam hLam (hT0.le.trans hT1)
  let eps := min (kx / 2) (min (kv / 2)
    (min (C * (hs / 2) ^ (3 / 2 : ℝ)) (C * Real.sqrt (hs / 2))))
  obtain ⟨y, w, hy, hw, hkin, hLip, hclose⟩ :=
    smooth_skeleton_approx x v H (-T0) TP (by linarith)
      hH.le hsk eps (by positivity)
  have hcontain := corridor_half_subset_of_approximation tminus (-T0) TP kx kv eps
    x v y w (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hclose
  have hfinal := hclose TP ⟨by linarith, le_rfl⟩
  have hendpoint := propagation_smooth_endpoint hd hlam hLam hH.le hT0 hT1 hkx hkv
    hh hhstar hell n hn hnTP A hA O tminus hy hw hkin hLip (hcontain.trans htube)
    u hnonneg hu (fun Q hQ ↦ hinitial Q (hcontain hQ)) P
    (by ring) (by
      rw [PDE.vecEuclideanNorm_sub_comm, ← hxP]
      apply hfinal.1.le.trans (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans ?_)
      gcongr) (by
      rw [PDE.vecEuclideanNorm_sub_comm, ← hvP]
      exact hfinal.2.le.trans
        (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhalf)
          (div_pos (mul_pos hL (Real.sqrt_pos.mpr hlam)) (by norm_num)).le)))
  have hg := barrierGamma_bounds hL
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hg.1.le hg.2.le hnstar) hell).trans hendpoint

/-! # Exact dependence of source propagation parameters under dimensional substitution -/

/-- The dimensional substitution preserves the source barrier height and width. -/
theorem propagation_barrier_scaling d lam Lam b {T} (hT : 0 < T) :
    barrierL d lam Lam (b / Real.sqrt T) T = barrierL d lam Lam b 1 ∧
      barrierW d lam Lam (b / Real.sqrt T) T = barrierW d lam Lam b 1 := by
  have hs := (Real.sqrt_pos.mpr hT).ne'
  have he : (b / Real.sqrt T) ^ 2 * T = b ^ 2 := by
    rw [div_pow]
    calc
      _ = b ^ 2 / Real.sqrt T ^ 2 * Real.sqrt T ^ 2 := by
        rw [Real.sq_sqrt hT.le]
      _ = b ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hs)
  have hL : barrierL d lam Lam (b / Real.sqrt T) T = barrierL d lam Lam b 1 := by
    unfold barrierL XiStar
    rw [mul_assoc 2 ((b / Real.sqrt T) ^ 2) T, he]
    simp
  refine ⟨hL, ?_⟩
  unfold barrierW
  rw [hL]
  have he' : 2 * (b / Real.sqrt T) * Real.sqrt T = 2 * b := by
    rw [mul_assoc, div_mul_cancel₀ b hs]
  rw [he']
  simp

/-- The complete source step restriction scales linearly with the terminal time. -/
theorem propagation_step_scaling d lam Lam a b cx cv
    (hb : 0 ≤ b) (hcx : 0 ≤ cx) {T} (hT : 0 < T) :
    stepSize d lam Lam (b / Real.sqrt T) (a * T) T
      (cx * T ^ (3 / 2 : ℝ)) (cv * Real.sqrt T) =
      T * stepSize d lam Lam b a 1 cx cv := by
  obtain ⟨hc1, hc2⟩ :
    velocityTubeConstant d lam Lam (b / Real.sqrt T) T =
      velocityTubeConstant d lam Lam b 1 ∧
    positionTubeConstant d lam Lam (b / Real.sqrt T) T =
      positionTubeConstant d lam Lam b 1 := by
    have hW := (propagation_barrier_scaling d lam Lam b hT).2
    have he := div_mul_cancel₀ b (Real.sqrt_pos.mpr hT).ne'
    constructor
    · unfold velocityTubeConstant
      rw [hW]
      simp only [Real.sqrt_one, mul_one]
      have hm : b / Real.sqrt T * barrierW d lam Lam b 1 ^ 2 * Real.sqrt T =
          b * barrierW d lam Lam b 1 ^ 2 := by
        calc
          _ = b / Real.sqrt T * Real.sqrt T * barrierW d lam Lam b 1 ^ 2 := by ring
          _ = _ := by rw [he]
      rw [hm]
    · unfold positionTubeConstant
      rw [hW]
      simp only [Real.sqrt_one, mul_one]
      have hm : b / Real.sqrt T * barrierW d lam Lam b 1 ^ 4 * Real.sqrt T =
          b * barrierW d lam Lam b 1 ^ 4 := by
        calc
          _ = b / Real.sqrt T * Real.sqrt T * barrierW d lam Lam b 1 ^ 4 := by ring
          _ = _ := by rw [he]
      rw [hm]
  obtain ⟨_, hc2pos⟩ := tubeConstants_pos (d := d) (lam := lam) (Lam := Lam) (T1 := 1) hb
  have htime : a * T / barrierW d lam Lam b 1 ^ 2 =
      T * (a / barrierW d lam Lam b 1 ^ 2) := by ring
  have hvel : (cv * Real.sqrt T / (2 * velocityTubeConstant d lam Lam b 1)) ^ 2 =
      T * (cv / (2 * velocityTubeConstant d lam Lam b 1)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hT.le]
    ring
  have hpos : (cx * T ^ (3 / 2 : ℝ) / (2 * positionTubeConstant d lam Lam b 1)) ^
      (2 / 3 : ℝ) = T * (cx / (2 * positionTubeConstant d lam Lam b 1)) ^ (2 / 3 : ℝ) := by
    have he : cx * T ^ (3 / 2 : ℝ) / (2 * positionTubeConstant d lam Lam b 1) =
        cx / (2 * positionTubeConstant d lam Lam b 1) * T ^ (3 / 2 : ℝ) := by ring
    rw [he, Real.mul_rpow (div_nonneg hcx (by positivity))
      (Real.rpow_nonneg hT.le _), ← Real.rpow_mul hT.le]
    norm_num
    ring
  unfold stepSize
  rw [(propagation_barrier_scaling d lam Lam b hT).2, hc1, hc2, htime, hvel, hpos]
  rw [mul_min_of_nonneg _ _ hT.le, mul_min_of_nonneg _ _ hT.le]

/-! # Propagation along C-one-one skeletons with uniform source constants -/

/-- The source propagation constant is uniform over coefficients, domains and skeletons. -/
theorem propagation d (hd : 1 ≤ d) lam Lam
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    H kx kv T0 T1 (hH : 0 < H) (hkx : 0 < kx)
    (hkv : 0 < kv) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) :
  ∃ cprop, 0 < cprop ∧ cprop ≤ 1 ∧
    ∀ p C_A, 1 ≤ p →
    ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
    ∀ O, IsOpen O →
    ∀ tminus P, P ∈ O →
      T0 ≤ P.time-tminus → P.time-tminus ≤ T1 →
    ∀ x v,
      IsSkeleton x v H (-T0) (P.time-tminus) →
      x (P.time-tminus) = P.position → v (P.time-tminus) = P.velocity →
      corridor tminus (-T0) (P.time-tminus) kx kv x v ⊆ O →
    ∀ ell, 0 ≤ ell →
    ∀ u,
      (∀ Q ∈ O, 0 ≤ u Q) → IsAdmissibleSupersolution A O p C_A u →
      (∀ Q ∈ corridor tminus (-T0) (P.time-tminus) kx kv x v,
        Q.time ≤ tminus → ell ≤ u Q) → cprop*ell ≤ u P := by
  let L := barrierL d lam Lam H T1
  have hL : 0 < L := barrierL_pos hd hlam hLam (hT0.le.trans hT1)
  have hg := barrierGamma_bounds hL
  refine ⟨barrierGamma L ^ Nat.ceil (T1 / stepSize d lam Lam H T0 T1 kx kv), pow_pos hg.1 _,
    pow_le_one₀ hg.1.le hg.2.le, ?_⟩
  intro p C_A hp A hA O hO tminus P hPO hTP0 hTP1 x v hsk hxP hvP htube
    ell hell u hnonneg hu hinitial
  exact propagation_explicit d hd lam Lam H T0 T1 kx kv hlam hLam hH hkx hkv hT0 hT1
    p C_A hp A hA O hO tminus P hPO hTP0 hTP1 x v hsk hxP hvP htube
    ell hell u hnonneg hu hinitial

/-! # Propagation with a constant chosen before the dimensional time scale -/

/-- The propagation constant depends only on the source dimensionless parameters. -/
theorem propagation_dimensionless
    d (hd : 1 ≤ d) lam Lam a0 b0 cx cv
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (ha0 : 0 < a0) (ha01 : a0 ≤ 1)
    (hb0 : 0 < b0) (hcx : 0 < cx) (hcv : 0 < cv) :
  ∃ cprop, 0 < cprop ∧ cprop ≤ 1 ∧
    ∀ T1, 0 < T1 →
    ∀ p C_A, 1 ≤ p →
    ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
    ∀ O, IsOpen O →
    ∀ tminus P, P ∈ O →
      a0*T1 ≤ P.time-tminus → P.time-tminus ≤ T1 →
    ∀ x v,
      IsSkeleton x v (b0/Real.sqrt T1) (-a0*T1) (P.time-tminus) →
      x (P.time-tminus) = P.position → v (P.time-tminus) = P.velocity →
      corridor tminus (-a0*T1) (P.time-tminus)
        (cx*T1^(3/2 : ℝ)) (cv*Real.sqrt T1) x v ⊆ O →
    ∀ ell, 0 ≤ ell →
    ∀ u,
      (∀ Q ∈ O, 0 ≤ u Q) → IsAdmissibleSupersolution A O p C_A u →
      (∀ Q ∈ corridor tminus (-a0*T1) (P.time-tminus)
          (cx*T1^(3/2 : ℝ)) (cv*Real.sqrt T1) x v,
        Q.time ≤ tminus → ell ≤ u Q) → cprop*ell ≤ u P := by
  let L := barrierL d lam Lam b0 1
  let hs := stepSize d lam Lam b0 a0 1 cx cv
  have hL : 0 < L := barrierL_pos hd hlam hLam (by norm_num)
  have hg := barrierGamma_bounds hL
  refine ⟨barrierGamma L ^ Nat.ceil (1 / hs), pow_pos hg.1 _,
    pow_le_one₀ hg.1.le hg.2.le, ?_⟩
  intro T1 hT1 p C_A hp A hA O hO tminus P hPO hTP0 hTP1 x v hsk hxP hvP htube
    ell hell u hnonneg hu hinitial
  have hsqrt := Real.sqrt_pos.mpr hT1
  have hratio : T1 / (T1 * hs) = 1 / hs := by
    field_simp
  have hconstant :
      barrierGamma (barrierL d lam Lam (b0 / Real.sqrt T1) T1) ^
        Nat.ceil (T1 / stepSize d lam Lam (b0 / Real.sqrt T1) (a0 * T1) T1
          (cx * T1 ^ (3 / 2 : ℝ)) (cv * Real.sqrt T1)) =
      barrierGamma L ^ Nat.ceil (1 / hs) := by
    rw [(propagation_barrier_scaling d lam Lam b0 hT1).1, propagation_step_scaling d lam Lam a0 b0 cx cv hb0.le hcx.le hT1, hratio]
  have hresult := propagation_explicit d hd lam Lam (b0 / Real.sqrt T1) (a0 * T1) T1
    (cx * T1 ^ (3 / 2 : ℝ)) (cv * Real.sqrt T1) hlam hLam (div_pos hb0 hsqrt) (mul_pos hcx (Real.rpow_pos_of_pos hT1 _)) (mul_pos hcv hsqrt) (mul_pos ha0 hT1) (by
      simpa using mul_le_mul_of_nonneg_right ha01 hT1.le)
    p C_A hp A hA O hO tminus P hPO hTP0 hTP1 x v
    (by simpa using hsk) hxP hvP
    (by simpa using htube) ell hell u hnonneg hu
    (by simpa using hinitial)
  rw [hconstant] at hresult
  exact hresult

end HypoellipticAleksandrov.KineticAleksandrov.Holder
