module

public import Erdos821.S2Empty.SmallMassBound
public import Erdos821.S2Empty.BigMass

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Empty

open Erdos821.Blueprint.Graph

theorem initial_boundary_mass_le_two_of_budget
    (F) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (e) (hehalf : e ≤ 1 / 2)
    (hbudget : (J + F.ell) * (Fintype.card P.BigGroup : ℝ) * e ≤ 1 / 2)
    (hV : ∀ g, 0 < P.V g)
    (hfloor : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      1 - e ≤ baselinePrime F n p.val) :
    Erdos821.S2Core.initialMemoryBoundaryMass A n ≤ 2 := by
  classical
  let M : ℕ := J + F.ell
  let smallTerm : ℝ :=
    (Fintype.card P.SmallResidues : ℝ)⁻¹ *
      (∏ g : P.SmallGroup, P.V g.val ^ (-(M : ℤ))) *
      ∑ y : P.SmallResidues, ∑ s : SmallLabels P M,
        if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then 1 else 0
  let bigTerm : ℝ := ∑ b : BigLabels P M, bigLabelWeight F P n M b
  have hfactor : Erdos821.S2Core.initialMemoryBoundaryMass A n = smallTerm * bigTerm := by
    rw [show Erdos821.S2Core.initialMemoryBoundaryMass A n = (Fintype.card P.SmallResidues : ℝ)⁻¹ * (∏ g : P.SmallGroup, P.V g.val ^ (-(J + F.ell : ℕ) : ℤ)) * ((∑ y : P.SmallResidues, ∑ s : SmallLabels P (J + F.ell), if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then (1 : ℝ) else 0) * ∑ b : BigLabels P (J + F.ell), bigLabelWeight F P n (J + F.ell) b) by
        have hbase : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val := (by
              intro g p
              grind)
        classical
        let M := J + F.ell
        let C : ℝ := (Fintype.card P.SmallResidues : ℝ)⁻¹ *
          ∏ g : P.SmallGroup, P.V g.val ^ (-M : ℤ)
        have hsmallProd : 0 < ∏ g : P.SmallGroup, P.V g.val ^ (-M : ℤ) := by
          apply Finset.prod_pos
          intro g _
          exact zpow_pos (hV g.val) _
        have htilt (g : P.BigGroup) (p : P.Prime g.val) :
            0 < tiltedMu F P n g.val p := by
          unfold tiltedMu
          exact inv_pos.mpr (mul_pos (mul_pos (hV g.val) (by exact_mod_cast (P.prime g.val p.val p.property).pos)) (hbase g p))
        have hweight (b : BigLabels P M) : 0 ≤ bigLabelWeight F P n M b := by
          apply Finset.prod_nonneg
          intro g _
          apply Finset.prod_nonneg
          grind
        have hterm (y : P.SmallResidues) (a : P.Labels M) :
            |P.memoryMass F J n (y, a, fun _ => 0)| =
              if P.smallPhysical y a then
                C * bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0 := by
          rw [Erdos821.S2Core.memoryMass_empty]
          by_cases hs : P.smallPhysical y a
          · rw [ite_eq_left hs]
            have hbig :
                ∏ g : P.BigGroup, ∏ j : Fin (J + F.ell),
                  tiltedMu F P n g.val (a g.val j) =
                    bigLabelWeight F P n M ((labelSplitEquiv P M a).2) := by
              rfl
            calc
              _ = |C * bigLabelWeight F P n M ((labelSplitEquiv P M a).2)| := by
                grind
              _ = _ := by
                rw [abs_of_nonneg (mul_nonneg (show 0 < C by positivity).le (hweight _)), ite_eq_left hs]
          grind
        unfold Erdos821.S2Core.initialMemoryBoundaryMass
        simp_rw [hterm]
        change
          (∑ y : P.SmallResidues, ∑ a : P.Labels M,
            if P.smallPhysical y a then
              C * bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0) = _
        calc
          _ = ∑ y : P.SmallResidues, ∑ a : P.Labels M,
              C * if P.smallPhysical y a then
                bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0 := by
            grind
          _ = _ := by
            calc
              _ = ∑ y : P.SmallResidues, C * ∑ a : P.Labels M,
                  if P.smallPhysical y a then
                    bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0 := by
                grind [fintype_sum_const_mul]
              _ = _ := fintype_sum_const_mul C _
          _ = C * ((∑ y : P.SmallResidues, ∑ s : SmallLabels P M,
                if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then 1 else 0) *
              ∑ b : BigLabels P M, bigLabelWeight F P n M b) := by
            congr 1
            calc
              _ = ∑ y : P.SmallResidues,
                  (∑ s : SmallLabels P M,
                    if ∀ g : P.SmallGroup, smallLocalGood g (y g) (s g) then 1 else 0) *
                    ∑ b : BigLabels P M, bigLabelWeight F P n M b := by
                apply Finset.sum_congr rfl
                intro y _
                exact full_label_sum_factor F P n M y
              _ = _ := by rw [Finset.sum_mul]
          _ = _ := by
            ring]
    ring
  have hsmall_le : smallTerm ≤ 1 := by
    simpa [smallTerm, M] using small_boundary_factor_le_one P (J + F.ell) hV
  have hbig_le : bigTerm ≤ 2 := by
    simpa [bigTerm, M] using by
        classical
        let S : P.BigGroup → ℝ := fun g => ∑ p : P.Prime g.val, tiltedMu F P n g.val p
        have htermPos (g : P.BigGroup) (p : P.Prime g.val) :
            0 < tiltedMu F P n g.val p := by
          unfold tiltedMu
          exact inv_pos.mpr (mul_pos (mul_pos (hV g.val) (by exact_mod_cast (P.prime g.val p.val p.property).pos)) (by grind))
        have hS (g : P.BigGroup) : 0 ≤ S g ∧ S g ≤ (1 - e)⁻¹ := by
          constructor
          · apply Finset.sum_nonneg
            grind
          · have hV := (hV g.val)
            have he : e < 1 := (by linarith)
            have hfloor := (hfloor g)
            classical
            have hVeq : ∑ p : P.Prime g.val, (p.val : ℝ)⁻¹ = P.V g.val := by
              change ∑ p : P.primes g.val, (p : ℝ)⁻¹ =
                ∑ p ∈ P.primes g.val, (p : ℝ)⁻¹
              exact Finset.sum_coe_sort (P.primes g.val) (fun p => (p : ℝ)⁻¹)
            have hterm (p : P.Prime g.val) :
                tiltedMu F P n g.val p ≤ P.mu g.val p * (1 - e)⁻¹ := by
              have hp : p.val ≠ 0 := by
                exact_mod_cast (P.prime g.val p.val p.property).ne_zero
              have hratio : (baselinePrime F n p.val)⁻¹ ≤ (1 - e)⁻¹ :=
                (inv_le_inv₀ (by grind) (by linarith)).mpr (hfloor p)
              rw [show tiltedMu F P n g.val p = P.mu g.val p * (baselinePrime F n p.val)⁻¹ by
                  unfold tiltedMu PrimeGroups.mu
                  ring]
              have hmuNonneg : 0 ≤ P.mu g.val p := by
                unfold PrimeGroups.mu
                positivity
              gcongr
            calc
              _ ≤ ∑ p : P.Prime g.val, P.mu g.val p * (1 - e)⁻¹ := by
                apply Finset.sum_le_sum
                grind
              _ = _ := by rw [← Finset.sum_mul, show ∑ p : P.Prime g.val, P.mu g.val p = 1 by
                  calc
                    _ = ∑ p : P.Prime g.val, (P.V g.val)⁻¹ * (p.val : ℝ)⁻¹ := by
                      apply Finset.sum_congr rfl
                      intro p hp
                      simp [PrimeGroups.mu]
                      ring
                    _ = (P.V g.val)⁻¹ * ∑ p : P.Prime g.val, (p.val : ℝ)⁻¹ := by
                      rw [Finset.mul_sum]
                    _ = 1 := by grind]
              _ = (1 - e)⁻¹ := by ring
        change ∑ b : BigLabels P (J + F.ell),
          ∏ g : P.BigGroup, ∏ j : Fin (J + F.ell), tiltedMu F P n g.val (b g j) ≤ 2
        rw [show ∑ a : BigLabels P (J + F.ell), ∏ g : P.BigGroup, ∏ j : Fin (J + F.ell), tiltedMu F P n g.val (a g j) = ∏ g : P.BigGroup, (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ^ (J + F.ell) by
            classical
            let β : P.BigGroup → Type := fun g => Fin (J + F.ell) → P.Prime g.val
            let f : ∀ g : P.BigGroup, β g → ℝ := fun g a =>
              ∏ j : Fin (J + F.ell), tiltedMu F P n g.val (a j)
            calc
              _ = _ := by
                exact sum_pi_prod (ι := P.BigGroup) (β := β) f
              _ = _ := by
                apply Finset.prod_congr rfl
                intro g _
                calc
                  _ = _ :=
                    sum_pi_prod (ι := Fin (J + F.ell)) (β := fun _ => P.Prime g.val)
                      (fun _ p => tiltedMu F P n g.val p)
                  _ = _ := by simp]
        exact big_label_product_le_two P (J + F.ell) e hehalf (by grind) S hS
  have hsmall0 : 0 ≤ smallTerm := by
    exact mul_nonneg (mul_nonneg (by positivity) (by
        apply Finset.prod_nonneg
        intro g hg
        exact zpow_nonneg (hV g.val).le _)) (by
        apply Finset.sum_nonneg
        intro y hy
        apply Finset.sum_nonneg
        grind)
  nlinarith
