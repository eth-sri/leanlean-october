module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth.Assembly
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.OscillationContractionGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.OscillationDecayArithmetic
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder
open Set

section
open MeasureTheory
section
variable (d : ℕ) (hd : 1 ≤ d) (lam Lam p C_A : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 1 ≤ p)
include hd hlam hLam hp

/-- The growth constants give an upper value improvement from a half-density lower sample. -/
theorem exists_growth_half_upper_bound :
    ∃ (theta : ℝ) (S : KineticPoint d) (r kappa : ℝ),
      0 < theta ∧ theta < 1 ∧ 0 < r ∧ 0 < kappa ∧ kappa ≤ 1 ∧
      closure (backwardCylinder S r) ⊆
        backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 ∧
      ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
      ∀ O : Set (KineticPoint d), IsOpen O →
      ∀ (P0 : KineticPoint d) (R : ℝ), 0 < R → closure (backwardCylinder P0 R) ⊆ O →
      ∀ u : KineticPoint d → ℝ, IsAdmissibleSupersolution A O p C_A (fun P => -u P) →
      ∀ b h : ℝ, 0 < h → (∀ P ∈ closure (backwardCylinder P0 R), u P ≤ b) →
        (1 / 2 : ℝ) * (volume (kineticAffine P0 R '' backwardCylinder S r)).toReal ≤
          (volume ({P | u P ≤ b - h} ∩
            kineticAffine P0 R '' backwardCylinder S r)).toReal →
        ∀ P ∈ backwardCylinder P0 (theta * R), u P ≤ b - kappa * h := by
  obtain ⟨theta, ht, ht1, S, r, hr, hS, hbeta⟩ :=
    kinetic_growth_lemma_aux d hd lam Lam p C_A hlam hLam hp
  obtain ⟨k, hk, hbound⟩ := hbeta (1 / 2) (by norm_num) (by norm_num)
  refine ⟨theta, S, r, min k 1, ht, ht1, hr, lt_min hk (by norm_num),
    min_le_right _ _, hS, ?_⟩
  intro A hA O hO P0 R hR hQ u hu b h hh hupper hdense P hP
  have hcont : ContinuousOn u O := by
    have heq : (-(fun P => -u P)) = u := by funext P; simp only [Pi.neg_apply, neg_neg]
    rw [← heq]
    exact hu.1.neg
  have hlocal : ∀ epsilon : ℝ, 0 < epsilon → u P ≤ b - min k 1 * h + epsilon := by
    intro epsilon hepsilon
    let U := O ∩ {Z | u Z < b + epsilon}
    have hU : IsOpen U := hcont.isOpen_inter_preimage hO isOpen_Iio
    have hQU : closure (backwardCylinder P0 R) ⊆ U := by
      intro Z hZ
      exact ⟨hQ hZ, (hupper Z hZ).trans_lt (by linarith only [hepsilon])⟩
    let w := fun Z => h⁻¹ * (-u Z) + (b + epsilon) / h
    have hw : IsAdmissibleSupersolution A U p C_A w :=
      (admissible_pos_affine hu h⁻¹ ((b + epsilon) / h) (inv_pos.mpr hh)).mono
        inter_subset_left
    have hn : ∀ Z ∈ U, 0 ≤ w Z := by
      intro Z hZ
      dsimp only [w]
      rw [inv_mul_eq_div, ← add_div]
      have hz : u Z < b + epsilon := hZ.2
      exact div_nonneg (by linarith only [hz]) hh.le
    have hlevels : {Z | u Z ≤ b - h} ∩ kineticAffine P0 R '' backwardCylinder S r ⊆
        {Z | 1 ≤ w Z} ∩ kineticAffine P0 R '' backwardCylinder S r := by
      intro Z hZ
      refine ⟨?_, hZ.2⟩
      change 1 ≤ h⁻¹ * (-u Z) + (b + epsilon) / h
      rw [inv_mul_eq_div, ← add_div]
      apply (le_div_iff₀ hh).mpr
      have hz : u Z ≤ b - h := hZ.1
      linarith only [hz, hepsilon]
    have hfinite : volume (kineticAffine P0 R '' backwardCylinder S r) ≠ ⊤ := by
      have hinside : kineticAffine P0 R '' backwardCylinder S r ⊆ backwardCylinder P0 R := by
        rw [← kineticAffine_image_unitCylinder P0 hR]
        exact image_mono (subset_closure.trans hS)
      exact ne_top_of_le_ne_top (Covering.volume_cylinder_pos_ne_top P0 hR).2
        (measure_mono hinside)
    have hdenw :=
      hdense.trans (ENNReal.toReal_mono
        (ne_top_of_le_ne_top hfinite (measure_mono inter_subset_right)) (measure_mono hlevels))
    have hkP := hbound A hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 P0 R hR U hU hQU
      w hn hw hdenw P hP
    have hkP' : min k 1 ≤ w P := (min_le_left _ _).trans hkP
    dsimp only [w] at hkP'
    rw [inv_mul_eq_div, ← add_div, le_div_iff₀ hh] at hkP'
    linarith only [hkP']
  apply le_of_forall_pos_le_add
  exact hlocal

/-- The same source comparison data yield a strict, uniform oscillation contraction. -/
theorem oscillation_contraction :
    ∃ theta q : ℝ, 0 < theta ∧ theta < 1 ∧ 0 < q ∧ q < 1 ∧
      ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
      ∀ O : Set (KineticPoint d), IsOpen O →
      ∀ (P0 : KineticPoint d) (R : ℝ), 0 < R →
        closure (backwardCylinder P0 R) ⊆ O →
      ∀ u : KineticPoint d → ℝ, IsAdmissibleSolution A O p C_A u →
        oscillationOn u (backwardCylinder P0 (theta * R)) ≤
          q * oscillationOn u (backwardCylinder P0 R) := by
  obtain ⟨theta, S, r, kappa, ht, ht1, _hr, hk, hk1, _hS, hupper⟩ :=
    exists_growth_half_upper_bound d hd lam Lam p C_A hlam hLam hp
  refine ⟨theta, 1 - kappa / 2, ht, ht1, by linarith only [hk1],
    by linarith only [hk], ?_⟩
  intro A hA O hO P0 R hR hQ u hu
  let Q := backwardCylinder P0 R
  let Qsmall := backwardCylinder P0 (theta * R)
  let Sigma := kineticAffine P0 R '' backwardCylinder S r
  have hQc := isCompact_closure_backwardCylinder P0 R hR
  have huc := hu.1.1.mono hQ
  have habc := hQc.bddAbove_image huc
  have hbbc := hQc.bddBelow_image huc
  have hab := habc.mono (image_mono subset_closure)
  have hbb := hbbc.mono (image_mono subset_closure)
  have hsub : Qsmall ⊆ Q := backwardCylinder_radius_mono P0 (mul_pos ht hR)
    ((mul_le_mul_of_nonneg_right ht1.le hR.le).trans_eq (one_mul R))
  have hne := backwardCylinder_nonempty P0 (mul_pos ht hR)
  have hosc := oscillationOn_nonneg
    (backwardCylinder_nonempty P0 hR) hab hbb
  by_cases hz : oscillationOn u Q = 0
  · have hm := oscillationOn_mono hne hsub hab hbb
    change oscillationOn u Qsmall ≤ (1 - kappa / 2) * oscillationOn u Q
    simpa only [hz, mul_zero] using hm
  have hpos : 0 < oscillationOn u Q := lt_of_le_of_ne hosc (Ne.symm hz)
  let M := sSup (u '' Q)
  let m := sInf (u '' Q)
  let half := oscillationOn u Q / 2
  have hhalf : 0 < half := div_pos hpos (by norm_num)
  have hM (P : KineticPoint d) (hP : P ∈ closure Q) :=
    closure_values_le_sup huc hab hP
  have hm (P : KineticPoint d) (hP : P ∈ closure Q) : m ≤ u P :=
    inf_le_closure_values huc hbb hP
  have hmid : M - half = m + half := by
    dsimp only [half, oscillationOn, M, m]
    ring
  rcases half_density_alternative u Sigma (M - half) with hlo | hhi
  · have himproved := hupper A hA O hO P0 R hR hQ u hu.2 M half hhalf hM hlo
    have hb := oscillationOn_le hne
      (fun P hP => hm P (subset_closure (hsub hP))) himproved
    apply hb.trans_eq
    dsimp only [half, oscillationOn, M, m]
    ring
  · have hneg : IsAdmissibleSupersolution A O p C_A (fun P => -(-u P)) := by
      simpa only [neg_neg] using hu.1
    have hupperneg (P : KineticPoint d) (hP : P ∈ closure Q) :=
      neg_le_neg (hm P hP)
    have hlevels : {P | M - half ≤ u P} = {P | -u P ≤ -m - half} := by
      ext P
      simp only [mem_ofPred_eq]
      rw [hmid]
      constructor <;> intro h <;> linarith only [h]
    rw [hlevels] at hhi
    have himproved := hupper A hA O hO P0 R hR hQ (fun P => -u P)
      hneg (-m) half hhalf hupperneg hhi
    have hb := oscillationOn_le (a := m + kappa * half) (b := M) hne
      (fun P hP => by have hh := himproved P hP; linarith only [hh])
      (fun P hP => hM P (subset_closure (hsub hP)))
    apply hb.trans_eq
    dsimp only [half, oscillationOn, M, m]
    ring
end

end

/-- The source logarithmic exponent yields uniform oscillation decay at every smaller radius. -/
theorem oscillation_decay (d : ℕ) (hd : 1 ≤ d)
    (lam Lam p C_A : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 1 ≤ p) :
    ∃ alpha D : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧
      ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
      ∀ O : Set (KineticPoint d), IsOpen O →
      ∀ (P0 : KineticPoint d) (R rho : ℝ), 0 < R → 0 < rho → rho ≤ R →
        closure (backwardCylinder P0 R) ⊆ O →
      ∀ u : KineticPoint d → ℝ, IsAdmissibleSolution A O p C_A u →
        oscillationOn u (backwardCylinder P0 rho) ≤
          D * (rho / R) ^ alpha * oscillationOn u (backwardCylinder P0 R) := by
  obtain ⟨theta, q, ht, ht1, hq, hq1, hcontract⟩ :=
    oscillation_contraction d hd lam Lam p C_A hlam hLam hp
  let alpha := min 1 (Real.log (1 / q) / Real.log (1 / theta))
  obtain ⟨ha, ha1, hqa⟩ := source_holder_exponent ht ht1 hq hq1
  refine ⟨alpha, theta ^ (-alpha), ha, ha1, ?_⟩
  intro A hA O hO P0 R rho hR hrho hrhoR hQ u hu
  have hcompact := isCompact_closure_backwardCylinder P0 R hR
  have hcont := hu.1.1.mono hQ
  have hab := (hcompact.bddAbove_image hcont).mono (image_mono subset_closure)
  have hbb := (hcompact.bddBelow_image hcont).mono (image_mono subset_closure)
  have hosc := oscillationOn_nonneg (backwardCylinder_nonempty P0 hR) hab hbb
  have hrad (n : ℕ) : 0 < theta ^ n * R := mul_pos (pow_pos ht n) hR
  have hrads (n : ℕ) : theta ^ n * R ≤ R :=
    (mul_le_mul_of_nonneg_right (pow_le_one₀ ht.le ht1.le) hR.le).trans_eq (one_mul R)
  have hsub (n : ℕ) := backwardCylinder_radius_mono P0 (hrad n) (hrads n)
  have hiter (n : ℕ) : oscillationOn u (backwardCylinder P0 (theta ^ n * R)) ≤
      q ^ n * oscillationOn u (backwardCylinder P0 R) := by
    induction n with
    | zero => simp only [pow_zero, one_mul, le_refl]
    | succ n ih =>
      have hc := hcontract A hA O hO P0 (theta ^ n * R) (hrad n)
        ((closure_mono (hsub n)).trans hQ) u hu
      have he : theta * (theta ^ n * R) = theta ^ (n + 1) * R := by rw [pow_succ]; ring
      rw [he] at hc
      have hb := hc.trans (mul_le_mul_of_nonneg_left ih hq.le)
      exact hb.trans_eq (by rw [pow_succ]; ring)
  have hx := div_pos hrho hR
  have hx1 := (div_le_one hR).mpr hrhoR
  obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near_of_lt_one hx hx1 ht ht1
  have hsmall := (div_le_iff₀ hR).mp hnhi
  have hm := oscillationOn_mono (backwardCylinder_nonempty P0 hrho)
    (backwardCylinder_radius_mono P0 hrho hsmall)
    (hab.mono (image_mono (hsub n))) (hbb.mono (image_mono (hsub n)))
  have hpower := contraction_power_le_scale_power ht hq.le ha hqa n hnlo
  exact (hm.trans (hiter n)).trans (mul_le_mul_of_nonneg_right hpower hosc)

end HypoellipticAleksandrov.KineticAleksandrov.Holder
