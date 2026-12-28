module

public import Erdos821.S2.AnalyticParametersTasks
public import Erdos821.S34.ScaleGrowth

public section

open Filter

namespace Erdos821.S2Gpar

open Erdos821.Blueprint.Graph

section
variable (F : FixedData)

theorem eventually_N_plus_one_le_half_exp :
    ∀ᶠ x : ℝ in atTop,
      N x + 1 ≤ 1 / 2 * Real.exp (L x ^ F.c) := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [show ∀ᶠ x : ℝ in atTop, L x ^ (1 : ℝ) ≤ 1 / 10 * Real.exp (L x ^ F.c) by
      filter_upwards [Erdos821.S34Core.eventually_power_le_label_scale
            1 F.c (1 / 10) (lt_trans F.a_pos (lt_trans F.ab F.bc)) (by norm_num)] with x hx
      simpa [Erdos821.Blueprint.Analytic.L, Erdos821.Blueprint.Graph.L] using hx, hL.eventually_ge_atTop 1] with x hx hLx
  have hLpow : L x ^ (1 : ℝ) = L x := Real.rpow_one _
  have hscale' : L x ≤ 1 / 10 * Real.exp (L x ^ F.c) := by
    grind
  have hpow₀ : L x ^ ((52 : ℝ) / 100) ≤ L x ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hLx (by norm_num : (52 : ℝ) / 100 ≤ 1)
  have hpow : L x ^ ((52 : ℝ) / 100) ≤ L x := by
    grind
  have hceil : (R x : ℝ) < L x ^ ((52 : ℝ) / 100) + 1 := by
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
  have hR : (R x : ℝ) ≤ L x + 1 := by
    grind
  have hN : (N x : ℝ) + 1 ≤ 5 * L x := by
    dsimp [N]
    grind
  grind

theorem baselinePrime_ge_half_of_scale (x) (p : ℕ)
    (_hL : 1 ≤ L x)
    (hN : N x + 1 ≤ 1 / 2 * Real.exp (L x ^ F.c))
    (hp : Real.exp (L x ^ F.c) ≤ p)
    (hppos : 0 < (p : ℝ)) :
    1 / 2 ≤ baselinePrime F (N x) p := by
  have heta (i : Fin (N x + 1)) : eta F (N x) i ≤ 1 := by
    unfold eta
    have hv : 0 ≤ visitQ F.q (N x) i := by
      unfold visitQ
      split
      · exact Real.sqrt_nonneg _
      · exact F.q_pos.le
    linarith
  have hprod :
      (p : ℝ)⁻¹ * ∑ i : Fin (N x + 1), eta F (N x) i ≤ 1 / 2 := by
    calc
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (by
            calc
              _ ≤
                  _ :=
                Finset.sum_le_sum (fun i _ => heta i)
              _ = _ := by simp) (inv_nonneg.mpr hppos.le)
      _ ≤ _ := show (p : ℝ)⁻¹ * (N x + 1) ≤ 1 / 2 by
          have hmul := mul_le_mul_of_nonneg_left (show N x + 1 ≤ (p : ℝ) / 2 by linarith) (inv_nonneg.mpr hppos.le)
          grind
  unfold baselinePrime
  linarith

end

theorem GhostAnalyticParametersTask_proof :
    ∀ F r,
      Erdos821.S2Core.GhostAnalyticParametersTask F r := by
  intro F r
  let Acoef : ℝ := 4 * max 1 F.vMax * r.v / r.rho
  let Cv : ℝ := Acoef * F.C₀
  have hAcoefPos : 0 < Acoef := by
    dsimp [Acoef]
    exact div_pos (mul_pos (mul_pos (by norm_num) (by positivity)) (lt_trans zero_lt_one r.v_gt)) r.rho_pos
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (show ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ x ∧ N x + 1 ≤ 1 / 2 * Real.exp (L x ^ F.c) by
      filter_upwards [eventually_N_plus_one_le_half_exp F, eventually_ge_atTop (Real.exp 1)] with x hxscale hxexp
      grind)
  refine ⟨Cv, by
      dsimp [Cv]
      exact mul_nonneg hAcoefPos.le F.C₀_pos.le, x₀, ?_⟩
  intro x hx P hP
  rcases hx₀ x hx with ⟨hxexp, hN⟩
  have hL : 1 ≤ L x := by
    have hlog := Real.log_le_log (Real.exp_pos 1) hxexp
    simpa only [L, Real.log_exp] using hlog
  rcases hP with ⟨_, _, _, hBigCount, hV, hPrime⟩
  have hVpos : ∀ g : P.Group, 0 < P.V g ∧ P.V g ≤ F.vMax := by
    intro g
    rcases hV g with ⟨hlo, hhi⟩
    exact ⟨lt_of_lt_of_le F.vMin_pos hlo, hhi⟩
  have hBaselineHalf : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      1 / 2 ≤ baselinePrime F (N x) p.val := by
    grind [baselinePrime_ge_half_of_scale]
  have hBaseline : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
      0 < baselinePrime F (N x) p.val := by
    intro g p
    grind
  refine ⟨hVpos, ?_, ?_, ?_⟩
  · exact hBaseline
  · intro g
    have hVg : 0 < P.V g.val := by grind
    calc
      _ ≤
          ∑ p : P.Prime g.val,
            2 * (P.V g.val)⁻¹ * (p.val : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro p _
        have hpPos : 0 < (p.val : ℝ) := by
          grind
        have hbase := hBaselineHalf g p
        calc
          _ =
              _ := rfl
          _ ≤ _ :=
            (inv_le_inv₀ (by positivity) (by positivity)).mpr (show P.V g.val * (p.val : ℝ) * (1 / 2) ≤ P.V g.val * (p.val : ℝ) * baselinePrime F (N x) p.val by gcongr)
          _ = 2 * (P.V g.val)⁻¹ * (p.val : ℝ)⁻¹ := by
            ring
      _ = 2 * (P.V g.val)⁻¹ *
          ∑ p : P.Prime g.val, (p.val : ℝ)⁻¹ := by
        rw [← Finset.mul_sum]
      _ = 2 := by
        have hVsum : ∑ p : P.Prime g.val, (p.val : ℝ)⁻¹ = P.V g.val := by
          change ∑ p ∈ (P.primes g.val).attach, (p.val : ℝ)⁻¹ =
            ∑ p ∈ P.primes g.val, (p : ℝ)⁻¹
          exact Finset.sum_attach (P.primes g.val) (fun p => (p : ℝ)⁻¹)
        grind
  · calc
      _ =
          Real.exp (Acoef * (P.bigGroups.card : ℝ)) := by
            dsimp [Acoef]
            rw [← Real.exp_nat_mul]
            ring
      _ ≤ Real.exp (Acoef * (F.C₀ * T x)) := by
        gcongr
      _ = L x ^ Cv := by
        rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hL)]
        congr 1
        dsimp [Cv, Acoef, T, L]
        ring
