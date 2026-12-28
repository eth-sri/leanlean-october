module

public import Erdos821.S2High.Baseline

public section

namespace Erdos821.S2High

open Erdos821.Blueprint.Graph

section
variable (P : PrimeGroups) (g : P.BigGroup)

lemma reciprocalPrime_sum_eq_V :
    ∑ p : P.Prime g.val, (p.val : ℝ)⁻¹ = P.V g.val := by
  classical
  exact Finset.sum_attach (P.primes g.val) (fun p => (p : ℝ)⁻¹)

lemma reciprocalTilt_sum_eq_one
    (hV : 0 < P.V g.val) :
    ∑ p : P.Prime g.val, (P.V g.val * p.val)⁻¹ = 1 := by
  calc
    _ =
        ∑ p : P.Prime g.val, (P.V g.val)⁻¹ * (p.val : ℝ)⁻¹ := by
      ring
    _ = (P.V g.val)⁻¹ * ∑ p : P.Prime g.val, (p.val : ℝ)⁻¹ := by
      rw [← Finset.mul_sum]
    _ = 1 := by rw [reciprocalPrime_sum_eq_V, inv_mul_cancel₀ hV.ne']

end

variable (F : FixedData) (P : PrimeGroups)

section
variable (n : ℕ) (g : P.BigGroup) (p : P.Prime g.val)

theorem tiltedMu_factor :
    tiltedMu F P n g.val p =
      (P.V g.val * p.val)⁻¹ * (baselinePrime F n p.val)⁻¹ := by
  unfold tiltedMu
  ring

theorem tiltedMu_atom_bound (Pstar : ℝ)
    (hV : F.vMin ≤ P.V g.val) (hp : Pstar ≤ (p.val : ℝ))
    (hPstarPos : 0 < Pstar) (hbase : 1 / 2 ≤ baselinePrime F n p.val) :
    tiltedMu F P n g.val p ≤ 2 / (F.vMin * Pstar) := by
  have hVpos : 0 < P.V g.val := lt_of_lt_of_le F.vMin_pos hV
  have hpPos : 0 < (p.val : ℝ) := by
    linarith
  calc
    _ =
        1 / (P.V g.val * (p.val : ℝ) * baselinePrime F n p.val) := by
          simp [tiltedMu, mul_assoc]
    _ ≤ _ :=
          one_div_le_one_div_of_le (show 0 < F.vMin * Pstar * (1 / 2) from mul_pos (mul_pos F.vMin_pos hPstarPos) (by norm_num)) (by
              calc
                _ ≤ P.V g.val * (Pstar * (1 / 2)) := by
                  nlinarith
                _ ≤ P.V g.val * ((p.val : ℝ) * baselinePrime F n p.val) := by
                  gcongr
                _ = P.V g.val * (p.val : ℝ) * baselinePrime F n p.val := by ring)
    _ = _ := by ring

end

theorem tiltedMu_group_mass_bounds (x)
    (n : ℕ) (hP : P.Admissible F x)
    (hcut : n + 1 ≤ Real.exp (L x ^ F.c) / 2)
    (g : P.BigGroup) :
    (∀ p : P.Prime g.val, 0 < tiltedMu F P n g.val p ∧
      tiltedMu F P n g.val p ≤ 2 / (F.vMin * Real.exp (L x ^ F.c))) ∧
    1 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p ∧
      ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2 := by
  have hAdm := hP
  rcases hP with ⟨_, _, _, _, hV, hPrime⟩
  have hVmin : F.vMin ≤ P.V g.val := by grind
  have hVpos := lt_of_lt_of_le F.vMin_pos hVmin
  have hBase (p : P.Prime g.val) := show 1 / 2 ≤ baselinePrime F n p.val ∧ baselinePrime F n p.val ≤ 1 by
      rcases hAdm with ⟨_, _, _, _, hV, hPrime⟩
      have hpRange := hPrime g.val p.val p.property
      simp only [g.property, ite_true] at hpRange
      have hpPos : 0 < (p.val : ℝ) := by
        linarith
      let e : ℝ := ∑ i : Fin (n + 1), eta F n i
      have heLe : e ≤ n + 1 := by
        calc
          _ ≤ _ :=
            Finset.sum_le_sum (fun i _ => (eta_bounds F n i).2)
          _ = _ := by simp
      have hbaseEq : baselinePrime F n p.val = 1 - e / p.val := by
        rw [baselinePrime_eq_sum_div]
      have hdivNonneg : 0 ≤ e / p.val := div_nonneg (by
          dsimp [e]
          exact Finset.sum_nonneg (fun i _ => (eta_bounds F n i).1)) hpPos.le
      have hdivLe : e / (p.val : ℝ) ≤ 1 / 2 :=
        (div_le_iff₀ hpPos).2 (by nlinarith)
      grind
  have hPstar (p : P.Prime g.val) :
      Real.exp (L x ^ F.c) ≤ p.val := by
    grind
  have hpos (p : P.Prime g.val) : 0 < tiltedMu F P n g.val p := by
    rw [tiltedMu_factor F P n g p]
    exact mul_pos (inv_pos.mpr (mul_pos hVpos (by grind)))
      (inv_pos.mpr (lt_of_lt_of_le (by norm_num) (hBase p).1))
  have hAtom (p : P.Prime g.val) := tiltedMu_atom_bound F P n g p
    (Real.exp (L x ^ F.c)) hVmin (hPstar p) (Real.exp_pos _) (hBase p).1
  have hfactor (p : P.Prime g.val) :
      tiltedMu F P n g.val p =
        (P.V g.val * p.val)⁻¹ * (baselinePrime F n p.val)⁻¹ :=
    tiltedMu_factor F P n g p
  have hInvLower (p : P.Prime g.val) :
      1 ≤ (baselinePrime F n p.val)⁻¹ := by
    simpa using one_div_le_one_div_of_le (by grind) (hBase p).2
  have hInvUpper (p : P.Prime g.val) :
      (baselinePrime F n p.val)⁻¹ ≤ 2 := by
    simpa using one_div_le_one_div_of_le
      (by norm_num) (hBase p).1
  have hmuBaseNonneg (p : P.Prime g.val) :
      0 ≤ (P.V g.val * p.val)⁻¹ := by positivity
  constructor
  · intro p
    exact ⟨hpos p, hAtom p⟩
  constructor
  · calc
      1 = _ :=
        (reciprocalTilt_sum_eq_one P g hVpos).symm
      _ ≤ _ :=
        Finset.sum_le_sum fun p _ => by
          rw [hfactor p]
          simpa  using
            mul_le_mul_of_nonneg_left (hInvLower p) (hmuBaseNonneg p)
  · calc
      _ ≤
          ∑ p : P.Prime g.val, 2 * (P.V g.val * p.val)⁻¹ :=
        Finset.sum_le_sum fun p _ => by
          rw [hfactor p]
          calc
            _ ≤
                _ :=
              mul_le_mul_of_nonneg_left (hInvUpper p) (hmuBaseNonneg p)
            _ = _ := by ring
      _ = 2 := by
        calc
          _ =
              2 * ∑ p : P.Prime g.val, (P.V g.val * p.val)⁻¹ := by
            rw [← Finset.mul_sum]
          _ = 2 := by rw [reciprocalTilt_sum_eq_one P g hVpos]; ring
