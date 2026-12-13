module

public import HypoellipticAleksandrov.KineticAleksandrov.Counterexample.Selection

/-! # Normalization and regularization at the origin -/

@[expose] public noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Counterexample

open Filter Set Metric
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

/-- Normalize both the value and the strict differential inequality from below
by one on the unit shell. -/
structure Profile (d : ℕ) (α : ℝ) where
  H : XV d → ℝ
  A : XV d → PDE.Mat d
  l : ℝ
  L : ℝ
  pos : 0 < l
  le : l ≤ L
  ell : ∀ q, ‖q‖ ≤ 1 → l • 1 ≤ A q ∧ A q ≤ L • 1
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) H {0}ᶜ
  coeff : ContDiff ℝ (⊤ : ℕ∞) A
  hom : ∀ r : ℝ, 0 < r → ∀ q, H (dilate r q) = r ^ α * H q
  nn : ∀ q, q ≠ 0 → 0 ≤ H q
  unit : ∀ q, rho q = 1 → 1 ≤ H q ∧ 1 ≤ stat H q (A q)

variable {d : ℕ} {α : ℝ}

theorem profile_exists d (ha : 0 < α) (ha1 : α < 1) : Nonempty (Profile d α) := by
  obtain ⟨H, hs, he, hp⟩ := exists_profile d α ha ha1
  obtain ⟨A, hA, ht, l, L, hl, hL, hell⟩ := smooth_choice hs hp
  have hn (q : XV d) (hq : rho q = 1) : q ≠ 0 := fun h => by simp [h] at hq
  let f (q : XV d) := min (H q) (stat H q (A q))
  have hf : ContinuousOn f {q | rho q = 1} := by
    intro q hq
    have hd := hs.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (hn q hq))
    apply ContinuousAt.continuousWithinAt
    exact hd.continuousAt.min (continuousAt_stat (H := H) hd continuousAt_id hA.continuous.continuousAt)
  obtain ⟨m, hm, hmin⟩ := (isCompact_unitGaugeShell d).exists_forall_le' hf
    (fun q hq => lt_min (hp q (hn q hq)).1 (ht q hq))
  refine ⟨m⁻¹ • H, A, l, L, hl, hL, hell, contDiffOn_const.smul hs, hA, ?_, ?_, ?_⟩
  · intro r hr q; simp [he r hr, mul_left_comm]
  · exact fun q hq => mul_nonneg (inv_pos.mpr hm).le (hp q hq).1.le
  intro q hq
  rw [Pi.smul_apply, smul_eq_mul, stat_smul]
  simpa [← inv_mul_le_iff₀ hm, hm.ne'] using
    And.intro (mul_le_mul_of_nonneg_left (le_min_iff.mp (hmin q hq)).1 (inv_pos.mpr hm).le)
      (mul_le_mul_of_nonneg_left (le_min_iff.mp (hmin q hq)).2 (inv_pos.mpr hm).le)

theorem smooth_rho {q : XV d} (hq : q ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) rho q := by
  apply ((PDE.contDiff_vecNormSq.comp contDiff_fst).add
    ((PDE.contDiff_vecNormSq.comp contDiff_snd).pow 3)).contDiffAt.rpow_const_of_ne
  intro e
  apply hq
  rw [← rho_eq_zero_iff]
  dsimp at e
  simp [rho, e, Real.rpow_eq_pow]

theorem smooth_normalize : ContDiffOn ℝ (⊤ : ℕ∞) (normalizeGauge (d := d)) {0}ᶜ := by
  intro q hq
  have h := (smooth_rho hq).inv ((rho_eq_zero_iff q).not.mpr hq)
  exact (((h.pow 3).smul contDiffAt_fst).prodMk (h.smul contDiffAt_snd)).contDiffWithinAt

/-- Erase the singularity by a smooth cutoff which is one outside radius r. -/
def erase {E : Type*} [SMul ℝ E] (r : ℝ) (F : XV d → E) (q : XV d) :=
  Real.smoothTransition (2 * (rho q / r) - 1) • F q

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : XV d → E} {r : ℝ}

theorem smooth_erase (r) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F {0}ᶜ) :
    ContDiff ℝ (⊤ : ℕ∞) (erase r F) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q = 0
  · subst q
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    have h : Continuous (fun z : XV d => 2 * (rho z / r) - 1) :=
      (continuous_const.mul ((continuous_rho d).div_const r)).sub continuous_const
    filter_upwards [h.continuousAt.eventually_lt_const (show 2 * (rho 0 / r) - 1 < (0:ℝ) by simp)] with z hz
    rw [erase, Real.smoothTransition.zero_of_nonpos hz.le, zero_smul]
  exact (Real.smoothTransition.contDiff.contDiffAt.comp q
    ((contDiffAt_const.mul ((smooth_rho hq).div_const r)).sub contDiffAt_const)).smul
      (hF.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hq))

theorem erase_eq (hr : 0 < r) {q} (hq : r ≤ rho q) : erase r F q = F q := by
  have h := (le_div_iff₀ hr).mpr (by simpa using hq : 1 * r ≤ rho q)
  rw [erase, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * (rho q / r) - 1), one_smul]

end

theorem norm_normalize (q : XV d) : ‖normalizeGauge q‖ ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq, normalizeGauge, dilate]
  rw [Prod.norm_def]
  have hh := rho_coordinate_bounds (normalizeGauge q)
  rw [rho_normalizeGauge q hq, one_pow] at hh
  exact max_le ((PDE.norm_le_vecEuclideanNorm _).trans hh.1) ((PDE.norm_le_vecEuclideanNorm _).trans hh.2)

namespace Profile
variable (P : Profile d α)

def field (q : XV d) := P.A (normalizeGauge q)
def fieldAt (r : ℝ) (q : XV d) := P.A (erase r normalizeGauge q)
def value (r : ℝ) : XV d → ℝ := (r ^ α) • (erase 1 P.H ∘ dilate r⁻¹)

theorem fieldAt_smooth (r) i k : ContDiff ℝ (⊤ : ℕ∞) (fun q => P.fieldAt r q i k) :=
  (Evolution.contDiff_matrix_iff _).mp (P.coeff.comp (smooth_erase r smooth_normalize)) i k

theorem field_measurable i k : Measurable (fun q => P.field q i k) := by
  have hi := (continuous_rho d).measurable.inv
  exact (P.coeff.continuous.matrix_elem i k).measurable.comp
    (((hi.pow_const 3).smul measurable_fst).prodMk (hi.smul measurable_snd))

/-- Both families take values in the same compact range. -/
theorem range {r} {B : XV d → PDE.Mat d} (hb : B = P.field ∨ B = P.fieldAt r) q :
    ∃ z, ‖z‖ ≤ 1 ∧ B q = P.A z := by
  rcases hb with rfl|rfl
  · exact ⟨_, norm_normalize q, rfl⟩
  refine ⟨_, ?_, rfl⟩
  rw [erase, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans (norm_normalize q)

theorem value_smooth (r) : ContDiff ℝ (⊤ : ℕ∞) (P.value r) :=
  contDiff_const.smul ((smooth_erase 1 P.smooth).comp (dilationLinearMap d r⁻¹).contDiff)

theorem value_nonneg (r q) (hr : 0 < r) : 0 ≤ P.value r q := by
  have he (y : XV d) : 0 ≤ erase 1 P.H y := by
    by_cases hy : y = 0
    · simp [hy, erase, Real.smoothTransition.zero_of_nonpos]
    exact mul_nonneg (Real.smoothTransition.nonneg _) (P.nn y hy)
  exact mul_nonneg (Real.rpow_nonneg hr.le _) (he _)

@[simp] theorem value_zero (r) : P.value r 0 = 0 := by
  simp [value, erase, show dilate r⁻¹ (0 : XV d) = 0 by simp [dilate], Real.smoothTransition.zero_of_nonpos]

variable {r : ℝ} (hr : 0 < r)
include hr

theorem value_eq {q} (hq : r ≤ rho q) : P.value r q = P.H q := by
  have h : 1 ≤ rho (dilate r⁻¹ q) := by
    rw [rho_dilate _ (inv_pos.mpr hr), inv_mul_eq_div, le_div_iff₀ hr, one_mul]
    exact hq
  simp only [value, Pi.smul_apply, smul_eq_mul, Function.comp_apply, erase_eq zero_lt_one h]
  rw [← P.hom _ hr, dilate_mul, mul_inv_cancel₀ hr.ne', dilate_one]

theorem value_ge (ha : 0 < α) (h1 : r ≤ 1) {q} (hq : 1 ≤ rho q) : 1 ≤ P.value r q := by
  have h := zero_lt_one.trans_le hq
  have hn := (rho_eq_zero_iff q).not.mp h.ne'
  rw [P.value_eq hr (h1.trans hq), ← dilate_normalizeGauge q hn, P.hom _ h]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hq ha.le) (P.unit _ (rho_normalizeGauge q hn)).1

theorem outer (ha : 0 < α) (ha1 : α < 1) (h1 : r ≤ 1) {B} (hb : B = P.field ∨ B = P.fieldAt r)
    {q} (hq : r < rho q) (hv : P.value r q < 1) : 1 ≤ stat (P.value r) q (B q) := by
  have h := hr.trans hq
  have hn := (rho_eq_zero_iff q).not.mp h.ne'
  have he : P.value r =ᶠ[𝓝 q] P.H := by
    filter_upwards [(continuous_rho d).continuousAt.eventually_const_lt hq] with z hz
    exact P.value_eq hr hz.le
  have hB : B q = P.A (normalizeGauge q) := by
    rcases hb with rfl|rfl
    · rfl
    rw [fieldAt, erase_eq hr hq.le]
  rw [stat_congr _ _ _ he, hB]
  let y := normalizeGauge q
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) P.H (dilate (rho q) y) := by
    rw [dilate_normalizeGauge q hn]
    exact P.smooth.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hn)
  have hh := stat_dilate P.H y (P.A y) _ hd
  rw [show (P.H ∘ dilate (rho q)) = rho q ^ α • P.H from funext (P.hom _ h), stat_smul,
    show dilate (rho q) y = q from dilate_normalizeGauge q hn] at hh
  have hrho := lt_of_not_ge (fun hg => hv.not_ge (P.value_ge hr ha h1 hg))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
  rw [← hh, mul_one]
  exact (show rho q ^ 2 ≤ rho q ^ α from by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge h hrho.le (by linarith)).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg h.le _) (P.unit _ (rho_normalizeGauge q hn)).2)

omit hr in
theorem core : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ B, B = P.field ∨ B = P.fieldAt r →
    ∀ q, rho q ≤ r → -stat (P.value r) q (B q) ≤ C * r ^ (α - 2) := by
  let G := erase 1 P.H
  obtain ⟨M, hM⟩ := ((isCompact_rho_sublevel d 1).prod
    (isCompact_closedBall (0 : XV d) 1)).bddAbove_image
      (f := fun p => -stat G p.1 (P.A p.2)) (by
        intro p _
        exact (continuousAt_stat (H := G) (smooth_erase _ P.smooth).contDiffAt
          continuousAt_fst (P.coeff.continuous.comp continuous_snd).continuousAt).neg.continuousWithinAt)
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro r hr B hb q hq
  obtain ⟨z, hz, he⟩ := P.range hb q
  have hy : rho (dilate r⁻¹ q) ≤ 1 := by
    rwa [rho_dilate _ (inv_pos.mpr hr), inv_mul_eq_div, div_le_iff₀ hr, one_mul]
  have hb' : -stat G (dilate r⁻¹ q) (P.A z) ≤ max 0 M :=
    (hM ⟨(dilate r⁻¹ q, z), ⟨hy, by simpa using hz⟩, rfl⟩).trans (le_max_right _ _)
  rw [value, he, stat_smul, stat_dilate _ _ _ _ (smooth_erase _ P.smooth).contDiffAt]
  rw [Real.rpow_sub hr, Real.rpow_two]
  convert mul_le_mul_of_nonneg_right hb' (div_nonneg (Real.rpow_nonneg hr.le α) (sq_nonneg r)) using 1
  unfold G; ring

end Profile
end HypoellipticAleksandrov.KineticAleksandrov.Counterexample
