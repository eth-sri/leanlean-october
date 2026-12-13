module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth.Assembly
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! # The half-density growth comparison and its positive-domain epsilon limit -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Holder

open Set MeasureTheory

/-- The growth constants give an upper value improvement from a half-density lower sample. -/
theorem exists_growth_half_upper_bound d (hd : 1 ≤ d) lam Lam p C_A
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 1 ≤ p) :
    ∃ (theta : ℝ) (S : KineticPoint d) (r kappa : ℝ),
      0 < theta ∧ theta < 1 ∧ 0 < r ∧ 0 < kappa ∧ kappa ≤ 1 ∧
      closure (backwardCylinder S r) ⊆
        backwardCylinder ⟨0, 0, 0⟩ 1 ∧
      ∀ A, FullElliptic lam Lam A →
      ∀ O, IsOpen O →
      ∀ P0 R, 0 < R → closure (backwardCylinder P0 R) ⊆ O →
      ∀ u : KineticPoint d → ℝ, IsAdmissibleSupersolution A O p C_A (fun P => -u P) →
      ∀ b h, 0 < h → (∀ P ∈ closure (backwardCylinder P0 R), u P ≤ b) →
        (1 / 2) * (volume (kineticAffine P0 R '' backwardCylinder S r)).toReal ≤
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
    have heq : (-(-u ·)) = u := by funext P; simp
    rw [← heq]
    exact hu.1.neg
  have hlocal : ∀ epsilon : ℝ, 0 < epsilon → u P ≤ b - min k 1 * h + epsilon := by
    intro epsilon hepsilon
    let U := O ∩ {Z | u Z < b + epsilon}
    let w := fun Z => h⁻¹ * (-u Z) + (b + epsilon) / h
    have hn : ∀ Z ∈ U, 0 ≤ w Z := by
      intro Z hZ
      dsimp [w]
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
    have hfinite := by
      have hinside : kineticAffine P0 R '' backwardCylinder S r ⊆ backwardCylinder P0 R := by
        rw [← kineticAffine_image_unitCylinder P0 hR]
        exact image_mono (subset_closure.trans hS)
      exact ne_top_of_le_ne_top (Covering.volume_cylinder_pos_ne_top P0 hR).2
        (measure_mono hinside)
    have hkP := hbound A hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 P0 R hR U
      (hcont.isOpen_inter_preimage hO isOpen_Iio) (fun Z hZ => ⟨hQ hZ, (hupper Z hZ).trans_lt (by linarith only [hepsilon])⟩)
      w hn (by
        have hu₀ := admissible_pos_affine hu h⁻¹ ((b + epsilon) / h) (inv_pos.mpr hh)
        exact ⟨hu₀.1.mono inter_subset_left, fun P R hR hQU ↦ hu₀.2 P R hR (hQU.trans inter_subset_left)⟩)
          (hdense.trans (ENNReal.toReal_mono
            (ne_top_of_le_ne_top hfinite (measure_mono inter_subset_right)) (measure_mono hlevels))) P hP
    have hkP' : min k 1 ≤ w P := (min_le_left _ _).trans hkP
    dsimp only [w] at hkP'
    rw [inv_mul_eq_div, ← add_div, le_div_iff₀ hh] at hkP'
    linarith only [hkP']
  apply le_of_forall_pos_le_add
  exact hlocal

/-! # Uniform one-scale oscillation contraction from the internal growth theorem -/

/-- The same source comparison data yield a strict, uniform oscillation contraction. -/
theorem oscillation_contraction d (hd : 1 ≤ d)
    lam Lam p C_A (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 1 ≤ p) :
    ∃ theta q, 0 < theta ∧ theta < 1 ∧ 0 < q ∧ q < 1 ∧
      ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
      ∀ O, IsOpen O →
      ∀ P0 R, 0 < R →
        closure (backwardCylinder P0 R) ⊆ O →
      ∀ u, IsAdmissibleSolution A O p C_A u →
        oscillationOn u (backwardCylinder P0 (theta * R)) ≤
          q * oscillationOn u (backwardCylinder P0 R) := by
  obtain ⟨theta, S, r, kappa, ht, ht1, _hr, hk, hk1, _hS, hupper⟩ :=
    exists_growth_half_upper_bound d hd lam Lam p C_A hlam hLam hp
  refine ⟨theta, 1 - kappa / 2, ht, ht1, by linarith only [hk1],
    by linarith only [hk], ?_⟩
  intro A hA O hO P0 R hR hQ u hu
  let Q := backwardCylinder P0 R
  let Qsmall := backwardCylinder P0 (theta * R)
  have hQc := isCompact_closure_backwardCylinder P0 R hR
  have huc := hu.1.1.mono hQ
  have hab := (hQc.bddAbove_image huc).mono (image_mono subset_closure)
  have hbb := (hQc.bddBelow_image huc).mono (image_mono subset_closure)
  have hsub : Qsmall ⊆ Q := backwardCylinder_radius_mono P0 (mul_pos ht hR)
    ((mul_le_mul_of_nonneg_right ht1.le hR.le).trans_eq (one_mul R))
  have hne := HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.cylinder_nonempty P0 (mul_pos ht hR)
  by_cases hz : oscillationOn u Q = 0
  · change _ ≤ (1 - kappa / 2) * oscillationOn u Q
    simpa [hz] using oscillationOn_mono hne hsub hab hbb
  let M := sSup (u '' Q)
  let m := sInf (u '' Q)
  let half := oscillationOn u Q / 2
  have hhalf : 0 < half := div_pos (lt_of_le_of_ne (oscillationOn_nonneg
    (HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.cylinder_nonempty P0 hR) hab hbb) (Ne.symm hz)) (by norm_num)
  have hM (P : KineticPoint d) (hP : P ∈ closure Q) :=
    closure_values_le_sup huc hab hP
  have hm P (hP : P ∈ closure Q) :=
    inf_le_closure_values huc hbb hP
  have hmid : M - half = m + half := by
    dsimp [half, oscillationOn, M, m]
    ring
  rcases half_density_alternative u (kineticAffine P0 R '' backwardCylinder S r) (M - half) with hlo | hhi
  · apply (oscillationOn_le hne
      (fun P hP => hm P (subset_closure (hsub hP)))
        (hupper A hA O hO P0 R hR hQ u hu.2 M half hhalf hM hlo)).trans_eq
    dsimp [half, oscillationOn, M, m]
    ring
  · have hupperneg P hP :=
      neg_le_neg (hm P hP)
    have hlevels : {P | M - half ≤ u P} = {P | -u P ≤ -m - half} := by
      grind
    rw [hlevels] at hhi
    have himproved := hupper A hA O hO P0 R hR hQ (-u ·)
      (by
        simpa using hu.1) (-m) half hhalf hupperneg hhi
    apply (oscillationOn_le (a := m + kappa * half) hne
      (fun P hP => by linarith only [himproved P hP])
      (fun P hP => hM P (subset_closure (hsub hP)))).trans_eq
    dsimp [half, oscillationOn, M, m]
    ring

/-! # The source logarithmic exponent and the geometric-to-power interpolation -/

/-! # Power decay of oscillation from the internally proved one-scale contraction -/

/-- The source logarithmic exponent yields uniform oscillation decay at every smaller radius. -/
theorem oscillation_decay d (hd : 1 ≤ d)
    lam Lam p C_A (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 1 ≤ p) :
    ∃ alpha D : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧
      ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
      ∀ O, IsOpen O →
      ∀ P0 R rho, 0 < R → 0 < rho → rho ≤ R →
        closure (backwardCylinder P0 R) ⊆ O →
      ∀ u, IsAdmissibleSolution A O p C_A u →
        oscillationOn u (backwardCylinder P0 rho) ≤
          D * (rho / R) ^ alpha * oscillationOn u (backwardCylinder P0 R) := by
  obtain ⟨theta, q, ht, ht1, hq, hq1, hcontract⟩ :=
    oscillation_contraction d hd lam Lam p C_A hlam hLam hp
  let alpha := min 1 (Real.log (1 / q) / Real.log (1 / theta))
  obtain ⟨ha, ha1, hqa⟩ :
    let alpha := min 1 (Real.log (1 / q) / Real.log (1 / theta))
    0 < alpha ∧ alpha ≤ 1 ∧ q ≤ theta ^ alpha := by
    have hlt := Real.log_neg ht ht1
    have hratio : Real.log (1 / q) / Real.log (1 / theta) =
        Real.log q / Real.log theta := by simp
    rw [hratio]
    refine ⟨lt_min zero_lt_one (div_pos_of_neg_of_neg (Real.log_neg hq hq1) hlt), min_le_left _ _, ?_⟩
    apply (Real.le_rpow_iff_log_le hq ht).mpr
    have he := mul_le_mul_of_nonpos_right (min_le_right 1
      (Real.log q / Real.log theta)) hlt.le
    rw [div_mul_cancel₀ _ hlt.ne] at he
    exact he
  refine ⟨alpha, theta ^ (-alpha), ha, ha1, ?_⟩
  intro A hA O hO P0 R rho hR hrho hrhoR hQ u hu
  have hcompact := isCompact_closure_backwardCylinder P0 R hR
  have hcont := hu.1.1.mono hQ
  have hab := (hcompact.bddAbove_image hcont).mono (image_mono subset_closure)
  have hbb := (hcompact.bddBelow_image hcont).mono (image_mono subset_closure)
  have hrad n := mul_pos (pow_pos ht n) hR
  have hrads n : theta ^ n * R ≤ R :=
    (mul_le_mul_of_nonneg_right (pow_le_one₀ ht.le ht1.le) hR.le).trans_eq (one_mul R)
  have hsub n := backwardCylinder_radius_mono P0 (hrad n) (hrads n)
  have hiter n : oscillationOn u (backwardCylinder P0 (theta ^ n * R)) ≤
      q ^ n * oscillationOn u (backwardCylinder P0 R) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hc := hcontract A hA O hO P0 (theta ^ n * R) (hrad n)
        ((closure_mono (hsub n)).trans hQ) u hu
      have he : theta * (theta ^ n * R) = theta ^ (n + 1) * R := by ring
      rw [he] at hc
      exact (hc.trans (mul_le_mul_of_nonneg_left ih hq.le)).trans_eq (by ring)
  obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near_of_lt_one (div_pos hrho hR) ((div_le_one hR).mpr hrhoR) ht ht1
  have hm := oscillationOn_mono (HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.cylinder_nonempty P0 hrho)
    (backwardCylinder_radius_mono P0 hrho ((div_le_iff₀ hR).mp hnhi))
    (hab.mono (image_mono (hsub n))) (hbb.mono (image_mono (hsub n)))
  exact (hm.trans (hiter n)).trans (mul_le_mul_of_nonneg_right
    (by
      let alpha := min 1 (Real.log (1 / q) / Real.log (1 / theta))
      have hs := (lt_div_iff₀ ht).mpr hnlo
      calc
        q ^ n ≤ (theta ^ alpha) ^ n := pow_le_pow_left₀ hq.le hqa n
        _ = (theta ^ n) ^ alpha := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le,
            ← Real.rpow_natCast, ← Real.rpow_mul ht.le, mul_comm]
        _ ≤ (rho / R / theta) ^ alpha := Real.rpow_le_rpow (pow_nonneg ht.le n) hs.le ha.le
        _ = theta ^ (-alpha) * (rho / R) ^ alpha := by
          rw [Real.div_rpow (by linarith only [hnlo, pow_pos ht (n + 1)]) ht.le,
            Real.rpow_neg ht.le, div_eq_mul_inv, mul_comm])
    (oscillationOn_nonneg (HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.cylinder_nonempty P0 hR) hab hbb))

end HypoellipticAleksandrov.KineticAleksandrov.Holder

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set MeasureTheory Holder
open scoped ENNReal MatrixOrder

/-! # The kinetic Holder theorem from the proved growth and oscillation estimates -/

/-- The kinetic Holder theorem, conditional only on its admissibility predicate. -/
theorem kinetic_holder_of_aleksandrov_aux
    d (hd : 1 ≤ d) (lam Lam p C_A : ℝ)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hp : 1 ≤ p) :
    ∃ alpha C : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧
      ∀ A,
        Measurable (fullKineticCoefficientAt A) →
        (∀ P, (fullKineticCoefficientAt A P).IsSymm) →
        (∀ᵐ P ∂volume,
          lam • 1 ≤ fullKineticCoefficientAt A P) →
        (∀ᵐ P ∂volume,
          fullKineticCoefficientAt A P ≤ Lam • (1 : PDE.Mat d)) →
      ∀ Omega, IsOpen Omega →
      ∀ u,
        (∃ M, ∀ P ∈ Omega, |u P| ≤ M) →
        IsAdmissibleSolution A Omega p C_A u →
      ∀ K, K ⊆ Omega → IsCompact K →
      ∀ R₀, 0 < R₀ →
        (∀ P ∈ K, closure (backwardCylinder P (2 * R₀)) ⊆ Omega) →
      ∀ P ∈ K, ∀ P' ∈ K,
        |u P - u P'| ≤ C * oscillationOn u (holderNeighbourhood R₀ K) *
          (quasiDistance P P' / R₀) ^ alpha  := by
  obtain ⟨alpha, D, ha, ha1, hdecay⟩ := oscillation_decay d hd lam Lam p C_A hlam hLam hp
  let C := max D 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨alpha, C, ha, ha1, ?_⟩
  intro A hmeas hsym hlo hhi Omega hOmega u _hbounded hu K _hKO hK R0 hR0 hQ
  let E := holderNeighbourhood R0 K
  obtain ⟨hclosed, hcompact⟩ := holder_neighbourhood_compact K hK R0 hR0
  have hcont : ContinuousOn u (closure E) := hu.1.1.mono (by
    rw [hclosed]
    intro Z hZ
    simp only [mem_iUnion] at hZ
    grind)
  have habc := hcompact.bddAbove_image hcont
  have hbbc := hcompact.bddBelow_image hcont
  have hab := habc.mono (image_mono subset_closure)
  have hbb := hbbc.mono (image_mono subset_closure)
  have hcenter P (hP : P ∈ K) : P ∈ closure E := by
    rw [hclosed]
    exact mem_iUnion.mpr ⟨P, mem_iUnion.mpr ⟨hP,
      Covering.top_mem_closure_cylinder P (by positivity : 0 < 2 * R0)
        (PDE.center_mem_euclideanBall _ (by positivity))⟩⟩
  have hpair (P : KineticPoint d) (hP : P ∈ K) (P' : KineticPoint d) (hP' : P' ∈ K)
      (ht : P.time ≤ P'.time) :
      |u P - u P'| ≤ C * oscillationOn u E * (quasiDistance P P' / R0) ^ alpha := by
    have hne : E.Nonempty := by
      obtain ⟨Z, hZ⟩ := HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.cylinder_nonempty P (by positivity : 0 < 2 * R0)
      exact ⟨Z, mem_iUnion.mpr ⟨P, mem_iUnion.mpr ⟨hP, hZ⟩⟩⟩
    have hosc := oscillationOn_nonneg hne hab hbb
    have hdelta := quasiDistance_nonneg P P'
    by_cases hz : quasiDistance P P' = 0
    · rw [congrArg u ((quasiDistance_eq_zero_iff P P').mp hz), sub_self, abs_zero]
      bound
    have hdpos := lt_of_le_of_ne hdelta (Ne.symm hz)
    by_cases hnear : quasiDistance P P' ≤ R0
    · have hR : 0 < 2 * R0 := by positivity
      have hdistR : quasiDistance P P' ≤ 2 * R0 := by linarith
      obtain ⟨hpcl, hp'cl⟩ := pair_mem_closed_later_cylinder P P' ht hdpos
      have hcsmall := isCompact_closure_backwardCylinder P' _ hdpos
      have hucsmall := hu.1.1.mono
        ((closure_mono (backwardCylinder_radius_mono P' hdpos hdistR)).trans (hQ P' hP'))
      have habdiff := abs_sub_le_oscillationOn (hcsmall.bddAbove_image hucsmall) (hcsmall.bddBelow_image hucsmall) hpcl hp'cl
      rw [oscillationOn_closure (HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.cylinder_nonempty P' hdpos) hcsmall hucsmall]
        at habdiff
      have hd := hdecay A ⟨hmeas, hsym, hlo, hhi⟩ Omega hOmega P' (2 * R0) (quasiDistance P P')
        hR hdpos hdistR (hQ P' hP') u hu
      have hbigE : backwardCylinder P' (2 * R0) ⊆ E := fun Z hZ =>
        mem_iUnion.mpr ⟨P', mem_iUnion.mpr ⟨hP', hZ⟩⟩
      have hb := (habdiff.trans hd).trans
        (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (div_nonneg hdelta hR.le) _)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hdelta hR.le)
            (div_le_div_of_nonneg_left hdelta hR0 (by linarith only [hR0])) ha.le) hC.le)) (oscillationOn_nonneg (HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.cylinder_nonempty P' hR)
          (hab.mono (image_mono hbigE)) (hbb.mono (image_mono hbigE))))
      exact (hb.trans (mul_le_mul_of_nonneg_left
        (oscillationOn_mono (HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.cylinder_nonempty P' hR) hbigE hab hbb)
        (mul_nonneg hC.le (Real.rpow_nonneg (div_nonneg hdelta hR0.le) _)))).trans_eq (by ring)
    · have hbase := abs_sub_le_oscillationOn habc hbbc (hcenter P hP) (hcenter P' hP')
      rw [oscillationOn_closure hne hcompact hcont] at hbase
      have hpower := by
        simpa using Real.rpow_le_rpow zero_le_one
          ((one_le_div hR0).mpr (le_of_not_ge hnear)) ha.le
      have hb := mul_le_mul_of_nonneg_right ((le_max_right D 1).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpower hC.le)) hosc
      rw [one_mul] at hb
      exact hbase.trans (hb.trans_eq (by ring))
  intro P hP P' hP'
  rcases le_total P.time P'.time with ht | ht
  · exact hpair P hP P' hP' ht
  · simpa [abs_sub_comm, quasiDistance_symm] using hpair P' hP' P hP ht

end HypoellipticAleksandrov.KineticAleksandrov
