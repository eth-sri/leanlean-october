module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

lemma pow_mul_rho_bound (rho) (hrho0 : 0 < rho) (hrho1 : rho < 1) (Amax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (_ : a ≤ Amax) (z : ℕ), z ^ a * rho ^ z ≤ C := by
  classical
  -- Handle a=0 separately (1*rho^z ≤1), and a≥1 via aux with A=a (need uniform C over a≤Amax)
  -- Since Amax finite, take max over a≤Amax of individual bounds.
  -- For each a, get C_a; then take max +1 to ensure positivity and uniform.
  -- To avoid max over many, use bound with A=Amax: z^a ≤ max(1, z^Amax)? Since a≤Amax.
  -- Simpler: prove uniform bound via Amax directly: z^a ≤ 1 + z^Amax? Since for z≥1, z^a ≤ z^Amax; for z=0, 0^a ≤1? Need careful for a=0 (0^0=1).
  -- Use: z^a ≤ 1 + z^Amax for all z,a≤Amax? Check: If z=0, LHS is 0^a (0 if a>0, 1 if a=0) ≤1 ≤1+z^Amax. Good. If z≥1, z^a ≤ z^Amax (since a≤Amax and z≥1, monotonic). So z^a ≤ z^Amax ≤1+z^Amax. Good. Then z^a*rho^z ≤ (1+z^Amax)*rho^z = rho^z + z^Amax*rho^z ≤1 + C_Amax (since rho^z≤1 and second term bounded by aux). Good!
  -- Need aux bound for Amax (if Amax≥1; if Amax=0, then a=0 only, bound by 1).
  by_cases hMax : Amax = 0
  · subst hMax
    refine ⟨1, zero_lt_one, fun a ha z => ?_⟩
    have ha0 : a = 0 := Nat.le_zero.mp ha
    subst ha0
    simp
    -- 1*rho^z ≤1 since rho^z ≤1 (as 0<rho≤1? Actually rho<1, rho^z ≤1)
    simpa using pow_le_one₀ hrho0.le hrho1.le
  · -- Amax ≥1
    obtain ⟨Cmax, hCmax_pos, hCmax⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ, (z : ℝ) ^ Amax * rho ^ z ≤ C by
        classical
        have hlog : Real.log rho < 0 := by
          have h1 : Real.log rho < Real.log 1 := Real.log_lt_log hrho0 hrho1
          simpa using h1
        let δ : ℝ := -Real.log rho / 2
        have hδ : 0 < δ := by
          unfold δ
          linarith
        let e1 : ℝ := Real.exp 1
        have he1 : 1 < e1 := by
          linarith [Real.add_one_le_exp 1]
        let C0 : ℝ := (Amax / (e1 * δ)) ^ Amax
        have hC0pos : 0 < C0 := by
          positivity
        refine ⟨C0, hC0pos, fun z => ?_⟩
        have hz := (show ∀ z : ℕ, z ^ Amax ≤ C0 * Real.exp (δ * z) by
            intro z
            have hy : δ * z / (Amax : ℝ) ≤ Real.exp (δ * z / Amax - 1) := by
              linarith [Real.add_one_le_exp (δ * (z : ℝ) / Amax - 1)]
            rw [show Real.exp (δ * (z : ℝ) / (Amax : ℝ) - 1) = Real.exp (δ * z / (Amax : ℝ)) / e1 by rw [Real.exp_sub]] at hy
            have hz_le : (z : ℝ) ≤ Amax / (e1 * δ) * Real.exp (δ * z / (Amax : ℝ)) := by
              have h1 : (Amax : ℝ) / δ * (δ * (z : ℝ) / (Amax : ℝ)) ≤ (Amax : ℝ) / δ * (Real.exp (δ * z / (Amax : ℝ)) / e1) := by
                gcongr
              have lhs : (Amax : ℝ) / δ * (δ * (z : ℝ) / (Amax : ℝ)) = (z : ℝ) := by
                field_simp
              have rhs : (Amax : ℝ) / δ * (Real.exp (δ * z / (Amax : ℝ)) / e1) = Amax / (e1 * δ) * Real.exp (δ * z / (Amax : ℝ)) := by
                field_simp
              grind
            have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hz_le Amax
            have hexpA : (Amax / (e1 * δ) * Real.exp (δ * (z : ℝ) / (Amax : ℝ))) ^ Amax =
                C0 * Real.exp (δ * (z : ℝ)) := by
              unfold C0
              rw [mul_pow]
              congr 1
              have h2 := Real.exp_nat_mul (δ * (z : ℝ) / (Amax : ℝ)) Amax
              grind
            grind) z
        have hr := (show ∀ z : ℕ, rho ^ z = Real.exp (Real.log rho * (z : ℝ)) by
            intro z
            have h1 : rho ^ (z : ℝ) = Real.exp (Real.log rho * (z : ℝ)) := Real.rpow_def_of_pos hrho0 _
            have h2 : rho ^ (z : ℝ) = rho ^ z := Real.rpow_natCast rho z
            grind) z
        calc _
            = (z : ℝ) ^ Amax * Real.exp (Real.log rho * z) := by grind
          _ ≤ C0 * Real.exp (δ * z) * Real.exp (Real.log rho * z) := by
              gcongr
          _ = C0 * (Real.exp (δ * z) * Real.exp (Real.log rho * z)) := by ring_nf
          _ = C0 * Real.exp ((δ + Real.log rho) * z) := by
              rw [← Real.exp_add]
              congr 1
              ring_nf
          _ ≤ C0 * 1 := by
              apply mul_le_mul_of_nonneg_left _ hC0pos.le
              -- exp((δ+log rho)z) ≤ 1 since (δ+log rho) = log rho/2 <0 and z≥0 => exponent ≤0
              rw [← Real.exp_zero]
              exact Real.exp_le_exp.mpr (by
                  have hsum : δ + Real.log rho = Real.log rho / 2 := by
                    unfold δ
                    ring_nf
                  nlinarith)
          _ = C0 := by ring_nf
    refine ⟨1 + Cmax, by linarith, fun a ha z => ?_⟩
    have hz_a_le : (z : ℝ) ^ a ≤ 1 + (z : ℝ) ^ Amax := by
      by_cases hz0 : (z : ℝ) = 0
      · -- z=0: LHS is 0^a (0 or 1) ≤1 ≤1+...
        have h0a : (z : ℝ) ^ a ≤ (1:ℝ) := by
          rw [hz0]
          exact pow_le_one₀ le_rfl zero_le_one
        have hnonneg : 0 ≤ (z : ℝ) ^ Amax := by positivity
          -- Actually z=0 here, but still nonneg; use generic nonneg with hz0? No, (z:ℝ)=0, so (z)^Amax ≥0 via pow_nonneg of 0? Still holds via Nat.cast_nonneg? Wait (z:ℝ)=0, but pow_nonneg needs 0≤base, which holds since base=0 (via hz0? Actually base is (z:ℝ)=0, 0≤0 true). Use le_of_eq hz0.symm? Simpler: exact pow_nonneg _ _ with base nonneg via le_of_eq? Let's just use positivity of 1+...: 1+... ≥1 ≥0^a? Actually h0a gives ≤1, and 1 ≤1+... since ...≥0? Need ...≥0 to get 1 ≤1+... . ... = (z)^Amax ≥0 (since base≥0? Base is (z:ℝ), which could be 0, still ≥0? Since (z:ℝ)≥0 always via Nat.cast_nonneg, even if =0, still ≥0. Good, so ...≥0 via pow_nonneg of Nat.cast_nonneg, independent of hz0. Good.
        linarith
      · -- z≠0, so z≥1 as Nat? Actually (z:ℝ)≠0 => z≠0 => z≥1 => (z:ℝ)≥1
        linarith [pow_le_pow_right₀ (show (1:ℝ) ≤ (z : ℝ) by exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (fun h => hz0 (by simp [h])))) ha]
    have hrho_le_one : rho ^ z ≤ (1:ℝ) := pow_le_one₀ hrho0.le hrho1.le
    calc _
        ≤ (1 + (z : ℝ) ^ Amax) * rho ^ z := by
          gcongr
      _ = rho ^ z + (z : ℝ) ^ Amax * rho ^ z := by ring_nf
      _ ≤ 1 + Cmax := by
          grind

lemma descFactorial_le_pow (z a : ℕ) : ((z.descFactorial a : ℕ) : ℝ) ≤ (z : ℝ) ^ a := by
  have h := Nat.descFactorial_le_pow z a
  have hcast : z.descFactorial a ≤ ((z ^ a : ℕ) : ℝ) := Nat.cast_le.mpr h
  grind
