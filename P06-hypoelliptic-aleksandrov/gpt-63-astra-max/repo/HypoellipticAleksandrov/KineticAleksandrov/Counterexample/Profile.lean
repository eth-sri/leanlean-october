module

public import HypoellipticAleksandrov.KineticAleksandrov.Counterexample.Seed
public import HypoellipticAleksandrov.KineticAleksandrov.Counterexample.Jets
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Frechet differentials of the Euclidean ansatz coordinates

The derivatives live on the native finite product, with its existing calculus.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Counterexample

section
variable {d : ℕ}

/-- The Euclidean radius differential on native coordinates. -/
def positionRadiusDifferential (x : PDE.Vec d) : PDE.Vec d →L[ℝ] ℝ :=
  (PDE.vecEuclideanNorm x)⁻¹ • seedDotLinear x

/-- The exact derivative of the Euclidean position radius. -/
theorem hasFDerivAt_positionRadius x (hx : x ≠ 0) :
    HasFDerivAt (PDE.vecEuclideanNorm (d := d)) (positionRadiusDifferential x) x := by
  have hb := by
    simpa [seedBase]
      using hasFDerivAt_seedBase 0 x 0
  have hbase := PDE.vecNormSq_eq_zero_iff.not.mpr hx
  convert hb.sqrt hbase using 1
  · rfl
  · ext w
    simp only [positionRadiusDifferential, PDE.vecEuclideanNorm, smul_apply,
      smul_eq_mul, two_smul, add_apply]
    field_simp
    ring

/-- The radius derivative applied to a native direction is its Euclidean dot product. -/
theorem positionRadiusDifferential_apply (x w : PDE.Vec d) :
    positionRadiusDifferential x w = PDE.vecDot (positionDirection x) w := by
  simp [positionRadiusDifferential, smul_apply, smul_eq_mul, seedDotLinear_apply]
  unfold positionDirection PDE.vecDot
  simp [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

end

/-!
# Literal extension of the homogeneous cutoff profile

The position-zero branch is the radial source formula, including its zero origin value.
-/

/-- The literal profile with the source's extension at zero position. -/
def geometricProfile {d : ℕ} (alpha C₀ sigma R : ℝ) (q : PDE.Vec d × PDE.Vec d) : ℝ :=
  if q.1 = 0 then radialProfile alpha q.2 else
    homogeneousAnsatz alpha (cutoffProfile alpha C₀ sigma R) q.1 q.2

/-- The profile vanishes at the joint origin for positive homogeneity degree. -/
theorem geometricProfile_zero d alpha C₀ sigma R (ha : 0 < alpha) :
    geometricProfile (d := d) alpha C₀ sigma R 0 = 0 := by
  simp [geometricProfile, radialProfile, PDE.vecNormSq, PDE.vecDot, Real.rpow_eq_pow,
    Real.zero_rpow (ne_of_gt (div_pos ha (by norm_num : (0 : ℝ) < 2)))]

section
variable {d : ℕ}

/-- The extended profile has exact kinetic homogeneity, including both axes. -/
theorem geometricProfile_homogeneous alpha C₀ sigma R r (hr : 0 < r)
    (q : PDE.Vec d × PDE.Vec d) :
    geometricProfile alpha C₀ sigma R (r ^ 3 • q.1, r • q.2) =
      Real.rpow r alpha * geometricProfile alpha C₀ sigma R q := by
  unfold geometricProfile
  by_cases hx : q.1 = 0
  · simp [hx]
    unfold radialProfile
    rw [PDE.vecNormSq_smul]
    simp [Real.rpow_eq_pow]
    rw [Real.mul_rpow (sq_nonneg r) (PDE.vecNormSq_nonneg q.2),
      ← Real.rpow_natCast_mul hr.le]
    norm_num only [Nat.cast_ofNat]
    congr 2
    ring
  · simp [hx, (smul_eq_zero_iff_right (pow_ne_zero 3 hr.ne')).not.mpr]
    unfold homogeneousAnsatz
    rw [show normalizedVelocity (r ^ 3 • q.1) (r • q.2) = normalizedVelocity q.1 q.2 from by
        unfold normalizedVelocity
        rw [PDE.vecEuclideanNorm_smul, abs_of_pos (pow_pos hr 3)]
        simp only [Real.rpow_eq_pow]
        rw [Real.mul_rpow (pow_nonneg hr.le 3) (PDE.vecEuclideanNorm_nonneg q.1),
          ← Real.rpow_natCast_mul hr.le]
        norm_num
        rw [Real.rpow_neg_one, smul_smul]
        congr 1
        field_simp, show positionDirection (r ^ 3 • q.1) = positionDirection q.1 from by
        unfold positionDirection
        rw [PDE.vecEuclideanNorm_smul, abs_of_pos (pow_pos hr 3), mul_inv_rev, smul_smul]
        have h : (PDE.vecEuclideanNorm q.1)⁻¹ * (r ^ 3)⁻¹ * r ^ 3 =
            (PDE.vecEuclideanNorm q.1)⁻¹ := by
          field_simp
        rw [h],
      PDE.vecEuclideanNorm_smul, abs_of_pos (pow_pos hr 3)]
    simp [Real.rpow_eq_pow]
    rw [Real.mul_rpow (pow_nonneg hr.le 3) (PDE.vecEuclideanNorm_nonneg q.1),
      ← Real.rpow_natCast_mul hr.le]
    have h : 3 * (alpha / 3) = alpha := by ring
    norm_num only [Nat.cast_ofNat]
    rw [h, mul_assoc]

section
variable (alpha C₀ sigma R : ℝ)

/-- The extended profile is positive at every nonzero kinetic point. -/
theorem geometricProfile_pos
    (hC₀ : 0 ≤ C₀) (hsigma : 0 < sigma) (hR : 0 < R)
    (q : PDE.Vec d × PDE.Vec d) (hq : q ≠ 0) :
    0 < geometricProfile alpha C₀ sigma R q := by
  unfold geometricProfile
  split_ifs with hx
  · apply radialProfile_pos
    intro hv
    exact hq (Prod.ext hx hv)
  · apply mul_pos
    · exact Real.rpow_pos_of_pos (PDE.vecEuclideanNorm_pos_iff.mpr hx) _
    · exact cutoffProfile_pos alpha C₀ sigma R hC₀ hsigma hR _ _

/-- The physical outer-region condition forces exact radial agreement. -/
theorem geometricProfile_eq_radial_of_outer (hR : 0 < R)
    (q : PDE.Vec d × PDE.Vec d)
    (hout : 2 * R * Real.rpow (PDE.vecEuclideanNorm q.1) (1 / 3) ≤
      PDE.vecEuclideanNorm q.2) :
    geometricProfile alpha C₀ sigma R q = radialProfile alpha q.2 := by
  by_cases hx : q.1 = 0
  · simp [geometricProfile, hx]
  · rw [geometricProfile, ite_eq_right hx]
    suffices hout : 2 * R ≤ PDE.vecEuclideanNorm (normalizedVelocity q.1 q.2) by
      have hr := PDE.vecEuclideanNorm_pos_iff.mpr hx
      unfold homogeneousAnsatz
      rw [cutoffProfile_eq_radial alpha C₀ sigma R hR _ _ hout]
      unfold radialProfile normalizedVelocity
      rw [PDE.vecNormSq_smul]
      simp only [Real.rpow_eq_pow]
      rw [Real.mul_rpow (sq_nonneg _) (PDE.vecNormSq_nonneg q.2),
        ← Real.rpow_natCast_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
      norm_num only [Nat.cast_ofNat]
      rw [← mul_assoc, ← Real.rpow_add hr]
      have he : alpha / 3 + -(1 / 3 : ℝ) * (2 * (alpha / 2)) = 0 := by ring
      rw [he, Real.rpow_zero, one_mul]
    have hr := PDE.vecEuclideanNorm_pos_iff.mpr hx
    have hp : 0 < Real.rpow (PDE.vecEuclideanNorm q.1) (1 / 3) :=
      Real.rpow_pos_of_pos hr _
    unfold normalizedVelocity
    simp only [Real.rpow_eq_pow] at hp hout ⊢
    rw [PDE.vecEuclideanNorm_smul,
      abs_of_pos (Real.rpow_pos_of_pos hr (-(1 / 3)))]
    rw [Real.rpow_neg hr.le]
    simpa [div_eq_mul_inv, mul_comm] using (le_div_iff₀ hp).mpr hout

section
variable (hsigma : 0 < sigma) (hR : 0 < R)
include hsigma hR

/-- The literal extension is smooth everywhere except the joint origin. -/
theorem geometricProfile_smooth_off_origin :
    ContDiffOn ℝ (⊤ : ℕ∞) (geometricProfile (d := d) alpha C₀ sigma R) ({0}ᶜ) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  by_cases hx : q.1 = 0
  · have hv : q.2 ≠ 0 := by
      intro hv
      apply hq
      exact Set.mem_singleton_iff.mpr (Prod.ext hx hv)
    have hr : ContDiffAt ℝ (⊤ : ℕ∞)
        (radialProfile alpha ·.2) q :=
      (PDE.contDiff_vecNormSq.comp contDiff_snd).contDiffAt.rpow_const_of_ne
        (PDE.vecNormSq_eq_zero_iff.not.mpr hv)
    have hc : Continuous (fun z : PDE.Vec d × PDE.Vec d =>
        2 * R * Real.rpow (PDE.vecEuclideanNorm z.1) (1 / 3)) := by
      apply continuous_const.mul
      exact (PDE.continuous_vecEuclideanNorm.comp continuous_fst).rpow_const
        (fun _ => Or.inr (by norm_num))
    apply hr.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt hc (PDE.continuous_vecEuclideanNorm.comp continuous_snd)).mem_nhds (by
      simpa [hx, PDE.vecEuclideanNorm, PDE.vecNormSq, PDE.vecDot, Real.rpow_eq_pow]
        using PDE.vecEuclideanNorm_pos_iff.mpr hv)] with z hz
    exact geometricProfile_eq_radial_of_outer alpha C₀ sigma R hR z hz.le
  · apply (show ContDiffAt ℝ (⊤ : ℕ∞) (fun z => homogeneousAnsatz alpha (cutoffProfile alpha C₀ sigma R) z.1 z.2) q from by
        have hnorm := PDE.vecEuclideanNorm_eq_zero_iff.not.mpr hx
        have hr :=
          (PDE.contDiff_vecNormSq.comp contDiff_fst).contDiffAt.sqrt (PDE.vecNormSq_eq_zero_iff.not.mpr hx)
        have he :=
          (hr.inv hnorm).smul contDiffAt_fst
        have hy :=
          (hr.rpow_const_of_ne (p := -(1 / 3)) hnorm).smul contDiffAt_snd
        exact (hr.rpow_const_of_ne (p := alpha / 3) hnorm).mul
          ((contDiff_cutoffProfile alpha C₀ sigma R hsigma hR).contDiffAt.comp q (hy.prodMk he))).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually_ne hx] with z hz
    simp [geometricProfile, ite_eq_right hz]

end

end

end
/-! # Compact gauge-shell comparison for the actual homogeneous profile -/

/-- The unit kinetic gauge shell is compact in native coordinates. -/
theorem isCompact_unitGaugeShell d : IsCompact {q : XV d | rho q = 1} :=
  (isCompact_rho_sublevel d 1).of_isClosed_subset
    (isClosed_eq (continuous_rho d) continuous_const) (fun _ ↦ le_of_eq)

/-! # Canonical gauge normalization of the profile jets -/

section
variable {d : ℕ}

/-- The positive kinetic dilation carrying every nonzero point to the unit gauge shell. -/
def normalizeGauge (q : XV d) : XV d := dilate (rho q)⁻¹ q

section
variable (q : XV d) (hq : q ≠ 0)
include hq

/-- A nonzero point normalizes to the unit gauge shell. -/
theorem rho_normalizeGauge : rho (normalizeGauge q) = 1 := by
  have hr := (rho_nonneg q).lt_of_ne' ((rho_eq_zero_iff q).not.mpr hq)
  rw [normalizeGauge, rho_dilate _ (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']

/-- Gauge normalization preserves nonzero points. -/
theorem normalizeGauge_ne_zero : normalizeGauge q ≠ 0 := by
  intro hz
  have hh := rho_normalizeGauge q hq
  simp [hz] at hh

/-- Positive dilation by the gauge recovers the original nonzero point. -/
theorem dilate_normalizeGauge :
    dilate (rho q) (normalizeGauge q) = q := by
  rw [normalizeGauge, dilate_mul, mul_inv_cancel₀ ((rho_eq_zero_iff q).not.mpr hq), dilate_one]

end

end

open Filter Set
open scoped MatrixOrder Matrix.Norms.Elementwise
variable {d : ℕ}

/-- A single negative velocity curvature suffices: one may diffuse strongly in
this direction. The small isotropic part will be added after smooth selection. -/
theorem feasible_of_negative {H : XV d → ℝ} {x v w : PDE.Vec d}
    (h : ContDiffAt ℝ (⊤ : ℕ∞) H (x, v))
    (hw : fderiv ℝ (fun z => fderiv ℝ (fun y => H (x, y)) z w) v w < 0) :
    ∃ M, 0 ≤ M ∧ 0 < stat H (x,v) M := by
  let L : PDE.Vec d →L[ℝ] XV d := (0 : PDE.Vec d →L[ℝ] PDE.Vec d).prod (.id ℝ _)
  have hf (z) : HasFDerivAt (fun y => (x, y)) L z :=
    (hasFDerivAt_const x z).prodMk (hasFDerivAt_id z)
  have hQ : dotProduct w ((dvv H (x,v)).mulVec w) < 0 := by
    let B := ((ContinuousLinearMap.compL ℝ _ _ _).flip L).comp ((fderiv ℝ (fderiv ℝ H) (x,v)).comp L)
    have e : dvv H (x,v) = fun i k => B (Pi.single i 1) (Pi.single k 1) := by
      ext i k; rw [dvv_eq _ _ h]; rfl
    rw [e, dotProduct_matrix_of_bilinear]
    exact lt_of_eq_of_lt (affine_second (H := H) (x := v) hf h w w).symm hw
  let W := Matrix.vecMulVec w w
  have hW : 0 ≤ W := Matrix.nonneg_iff_posSemidef.mpr (by
    simpa [W] using Matrix.posSemidef_vecMulVec_self_star w)
  have hn : matrixContraction W (dvv H (x,v)) < 0 := by
    simpa [matrixContraction, W, Matrix.vecMulVec, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using hQ
  let b := fderiv ℝ H (x,v) (v, 0)
  obtain ⟨t, ht⟩ := exists_gt (max 0 (b / matrixContraction W (dvv H (x,v))))
  obtain ⟨ht, htb⟩ := max_lt_iff.mp ht
  refine ⟨t • W, smul_nonneg ht.le hW, ?_⟩
  rw [stat, matrixContraction_smul_left]
  exact sub_pos.mpr ((div_lt_iff_of_neg hn).mp htb)

/-- At unit position, increasing the additive constant in the seed increases
transport strictly throughout its small ball. No sphere derivatives are needed. -/
theorem choose_seed_constant α (ha : 0 < α) σ (hs : 0 < σ) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R, 2 < R → ∀ x v : PDE.Vec d,
      PDE.vecNormSq x = 1 → PDE.vecEuclideanNorm (v - x) ≤ 1 / 4 →
      0 < fderiv ℝ (geometricProfile α C σ R) (x, v) (v, 0) := by
  let F : XV d → ℝ := geometricProfile α 0 σ 2
  have hF := geometricProfile_smooth_off_origin (d := d) α 0 σ 2 hs (by norm_num)
  obtain ⟨B, hB⟩ := (isCompact_smallSeedBall d).bddAbove_image
    (f := fun z => |fderiv ℝ F z.swap (z.1, 0)|) (by
      apply ContinuousOn.abs
      refine ContinuousOn.clm_apply (ContinuousOn.comp
        (hF.continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl (by simp))
        continuous_swap.continuousOn ?_) (continuous_fst.prodMk continuous_const).continuousOn
      intro z hz he
      have hh : z.2 = 0 := congrArg Prod.fst (show z.swap = 0 from he)
      simpa [hh, PDE.vecNormSq, PDE.vecDot] using hz.1)
  let C := 4 * (|B| + 1) / α
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C, hc.le, ?_⟩
  intro R hR x v hx hv
  have hn : PDE.vecEuclideanNorm x = 1 := by simp [PDE.vecEuclideanNorm, hx]
  have hx0 : x ≠ 0 := PDE.vecEuclideanNorm_pos_iff.mp (by simp [hn])
  have hv2 : PDE.vecEuclideanNorm (normalizedVelocity x v) < 2 := by
    have ht := PDE.vecEuclideanNorm_add_le (v-x) x
    rw [sub_add_cancel, hn] at ht
    simp [normalizedVelocity, hn, Real.rpow_eq_pow]
    linarith
  let G : XV d → ℝ := fun q => Real.rpow (PDE.vecEuclideanNorm q.1) (α / 3) * C
  have he : geometricProfile (d := d) α C σ R =ᶠ[nhds (x,v)] F + G := by
    have hy : ContinuousAt (fun q : XV d => normalizedVelocity q.1 q.2) (x,v) :=
      ((PDE.continuous_vecEuclideanNorm.comp continuous_fst).continuousAt.rpow_const
        (Or.inl (by simp [hn]))).smul continuous_snd.continuousAt
    filter_upwards [continuous_fst.continuousAt.eventually_ne hx0,
      (PDE.continuous_vecEuclideanNorm.continuousAt.comp hy).eventually_lt_const hv2]
      with q hq hq'
    simp only [F, G, Pi.add_apply, geometricProfile, hq, ite_false, homogeneousAnsatz]
    rw [cutoffProfile_eq_seed _ _ _ _ (by linarith : 0 < R) _ _ (hq'.le.trans hR.le),
      cutoffProfile_eq_seed _ _ _ _ (by norm_num : (0:ℝ) < 2) _ _ hq'.le]
    unfold seed; ring
  have hG := (((hasFDerivAt_positionRadius x hx0).rpow_const (p := α / 3) (Or.inl (by simp [hn]))).mul_const C).comp (x,v) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,v)))
  have hf := (hF.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (show (x,v) ≠ 0 from
    fun he => hx0 (congrArg Prod.fst he)))).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ G (x,v) := hG.differentiableAt
  have hdot : 3 / 4 ≤ PDE.vecDot x v := by
    have hi := PDE.abs_vecDot_le_vecEuclideanNorm_mul x (v - x)
    rw [hn, one_mul] at hi
    have eb : PDE.vecDot x (v - x) = PDE.vecDot x v - PDE.vecNormSq x := by
      simp [PDE.vecNormSq, PDE.vecDot, mul_sub, Finset.sum_sub_distrib]
    rw [eb, hx] at hi
    linarith [(abs_le.mp (hi.trans hv)).1]
  have hd : |fderiv ℝ F (x,v) (v,0)| ≤ B := hB ⟨(v,x), ⟨hx,hv⟩, rfl⟩
  have hg' : fderiv ℝ G (x,v) (v,0) = α / 3 * PDE.vecDot x v * C := by
    rw [show fderiv ℝ G (x,v) = _ from hG.fderiv]
    simp [positionRadiusDifferential_apply, positionDirection, hn, mul_comm, mul_assoc, mul_left_comm]
  rw [he.fderiv_eq, fderiv_add hf hg, add_apply, hg']
  have hconst : α / 3 * (3 / 4) * C = |B| + 1 := by unfold C; field_simp
  linarith [(abs_le.mp hd).1, le_abs_self B,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdot (by positivity : 0 ≤ α / 3)) hc.le]


/-- A positive profile of any degree strictly between zero and one, and a
strict diffusion inequality at each point. Only one curvature sign is used,
so the construction works in dimension one as well. -/
theorem exists_profile d (α : ℝ) (ha : 0 < α) (ha1 : α < 1) :
    ∃ H : XV d → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) H {0}ᶜ ∧
      (∀ r : ℝ, 0 < r → ∀ q, H (dilate r q) = r ^ α * H q) ∧
      ∀ q, q ≠ 0 → 0 < H q ∧ ∃ M, 0 ≤ M ∧ 0 < stat H q M := by
  let σ := (1 - α) / 8
  have hs : 0 < σ := div_pos (sub_pos.mpr ha1) (by norm_num)
  obtain ⟨C, hc, ht⟩ := choose_seed_constant α ha σ hs d
  obtain ⟨R, hr, hn⟩ := (eventually_cutoff_negative_direction d α C σ ha ha1 hs (by
    unfold σ; nlinarith [sq_nonneg α])).exists
  have hR : 0 < R := by linarith
  let H : XV d → ℝ := geometricProfile α C σ R
  have hH := geometricProfile_smooth_off_origin (d := d) α C σ R hs hR
  have hh (r) (h : 0 < r) : H ∘ dilate r = r ^ α • H :=
    funext (geometricProfile_homogeneous α C σ R r h)
  refine ⟨H, hH, fun r h q => congrFun (hh r h) q, ?_⟩
  rintro ⟨x, v⟩ hq
  refine ⟨geometricProfile_pos _ _ _ _ hc hs hR _ hq, ?_⟩
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) H (x,v) := hH.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hq)
  by_cases hx : x = 0
  · subst x
    have hv : v ≠ 0 := fun he => hq (Prod.ext rfl he)
    apply feasible_of_negative (w := v) hd
    simp only [H, geometricProfile, ite_true]
    rw [radialProfile_hessian α v v v hv]
    exact radialHessian_radial_neg α ha ha1 v hv
  let r := PDE.vecEuclideanNorm x ^ (-(1 / 3 : ℝ))
  have hr' : 0 < r := Real.rpow_pos_of_pos (PDE.vecEuclideanNorm_pos_iff.mpr hx) _
  let e := r ^ 3 • x
  let y := r • v
  have he : PDE.vecNormSq e = 1 := by
    have hp := PDE.vecEuclideanNorm_pos_iff.mpr hx
    unfold e r
    rw [PDE.vecNormSq_smul, ← Real.rpow_mul_natCast hp.le, ← PDE.vecEuclideanNorm_sq]
    norm_num
    rw [Real.rpow_neg_one]
    field_simp
  have he' : PDE.vecEuclideanNorm e = 1 := by simp [PDE.vecEuclideanNorm, he]
  have hne : e ≠ 0 := PDE.vecEuclideanNorm_pos_iff.mp (by simp [he'])
  have hd' : ContDiffAt ℝ (⊤ : ℕ∞) H (e,y) := hH.contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds (show (e,y) ≠ 0 from fun he => hne (congrArg Prod.fst he)))
  suffices ∃ M, 0 ≤ M ∧ 0 < stat H (e,y) M by
    obtain ⟨M, hm, h⟩ := this
    have heq := stat_dilate H (x,v) M r hd'
    rw [hh r hr', stat_smul] at heq
    exact ⟨M, hm, (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos hr' α)).mp
      (heq.trans_gt (mul_pos (sq_pos_of_pos hr') h))⟩
  by_cases hy : 1 / 4 < PDE.vecEuclideanNorm (y - e)
  · obtain ⟨w, hw⟩ := hn y e he hy
    apply feasible_of_negative (w := w) hd'
    simpa only [H, geometricProfile, hne, ite_false, homogeneousAnsatz,
      normalizedVelocity, positionDirection, he', Real.rpow_eq_pow, Real.one_rpow,
      one_mul, inv_one, one_smul] using! hw
  · exact ⟨0, le_rfl, by simpa [stat, matrixContraction] using ht R hr e y he (le_of_not_gt hy)⟩

end HypoellipticAleksandrov.KineticAleksandrov.Counterexample
