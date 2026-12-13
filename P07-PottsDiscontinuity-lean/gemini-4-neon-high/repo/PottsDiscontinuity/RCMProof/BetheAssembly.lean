module

public import PottsDiscontinuity.Bethe.RatioAnySign
public import PottsDiscontinuity.SixVertex.Cor34FinalExistence

@[expose] public section

open Filter Topology

namespace PottsDiscontinuity.RCMProof

open Bethe BetheAnsatz SixVertex

/-- Theorem 1.3, equation (1.7), along the tail of the subsequence `N ∈ 4ℕ`. -/
theorem apply_17_at_critical_c
    (q : ℝ) (hq : 4 < q) (r : ℕ) (hr : 1 ≤ r) :
    ∃ B : ℕ, ∃ S : ℝ,
      Tendsto (PottsDiscontinuity.altTanhPartial
        (Real.arcosh (Real.sqrt q / 2))) atTop (𝓝 S) ∧
      Tendsto (fun i : ℕ =>
        Lambda (Real.sqrt (2 + Real.sqrt q)) (4 * (i + B)) r /
          Lambda (Real.sqrt (2 + Real.sqrt q)) (4 * (i + B)) 0)
        atTop (𝓝 (Real.exp (-(r : ℝ) *
          (Real.arcosh (Real.sqrt q / 2) + 2 * S)))) := by
  let Δcrit := -Real.sqrt q / 2
  let c := Real.sqrt (2 + Real.sqrt q)
  have hsqrtq : 2 < Real.sqrt q := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ q), Real.sqrt_nonneg q]
  have hΔcrit : Δcrit < -1 := by dsimp [Δcrit]; linarith
  have hc : 2 < c := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hlamEq : Bethe.lamOf Δcrit = Real.arcosh (Real.sqrt q / 2) :=
    (Bethe.eq_lamOf (Real.arcosh_pos (by linarith))
      (by rw [Real.cosh_arcosh (by linarith)]; dsimp [Δcrit]; ring)).symm
  have hcΔ : BetheAnsatz.anisotropy c = Δcrit := by
    dsimp [BetheAnsatz.anisotropy, c, Δcrit]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 + Real.sqrt q)]
  have hcPhys : Real.sqrt (2 - 2 * Δcrit) = c := by dsimp [Δcrit, c]; congr 1; ring
  obtain ⟨Kq, hKq, Nq, _, hEqQ⟩ := cor34_final_exists_family_at_endpoint r hΔcrit
  obtain ⟨Kp, hKp, Np, _, hEqP⟩ := cor34_final_exists_family_at_endpoint 0 hΔcrit
  let B := max (max Nq Np) (r + 2)
  let N : ℕ → ℕ := fun i => 4 * (i + B)
  have hNlim : Tendsto (fun i : ℕ => (N i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun k =>
      (eventually_ge_atTop k).mono fun i hi => by dsimp [N]; omega)
  have hhalf (i : ℕ) : N i / 2 = 2 * (i + B) := by dsimp [N]; omega
  have hQ := fun i => hEqQ (N i) (by dsimp [N, B]; omega) ⟨2 * (i + B), by dsimp [N]; omega⟩
  have hP := fun i => hEqP (N i) (by dsimp [N, B]; omega) ⟨2 * (i + B), by dsimp [N]; omega⟩
  choose hnQ hsizeQ rootsQ hrootsQmem hrootsQBE hnormQ hlamQ using hQ
  choose hnP hsizeP rootsP hrootsPmem hrootsPBE hnormP hlamP using hP
  have hbp (i : ℕ) := Bethe.rootStepDensity_error_bddAbove hΔcrit (rootsP i) (hrootsPmem i) (hnP i) (hsizeP i)
  have hbq (i : ℕ) := Bethe.rootStepDensity_error_bddAbove hΔcrit (rootsQ i) (hrootsQmem i) (hnQ i) (hsizeQ i)
  let K := max Kp Kq
  have hrate : ∀ᶠ i : ℕ in atTop,
      Bethe.densityNorm Δcrit hΔcrit (fun x => Bethe.rootStepDensity (N i) (N i / 2) (rootsP i) (hrootsPmem i)
        (hnP i) (hsizeP i) x - Bethe.rho Δcrit x) (hbp i) ≤ K / N i ∧
      Bethe.densityNorm Δcrit hΔcrit (fun x => Bethe.rootStepDensity (N i) (N i / 2 - r) (rootsQ i) (hrootsQmem i)
        (hnQ i) (hsizeQ i) x - Bethe.rho Δcrit x) (hbq i) ≤ K / N i :=
    Eventually.of_forall fun i =>
      ⟨(hnormP i).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
       (hnormQ i).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  obtain ⟨S, hS, hratio⟩ := Bethe.ratio_eigenvalue_limit_fourier hΔcrit r N
    (fun i => ⟨i + B, rfl⟩) (fun i => by dsimp [N, B]; omega) (fun i => by dsimp [N, B]; omega) hnQ
    rootsP rootsQ hrootsPmem hrootsQmem hrootsPBE hrootsQBE hNlim hbp hbq (by dsimp [K]; positivity) hrate hr hc hcΔ
  have hquot (i : ℕ) :
      (if r % 2 = 0 then BetheAnsatz.eigenvalueRegular c (rootsQ i)
       else BetheAnsatz.eigenvalueZero (N i) c (rootsQ i) ⟨(N i / 2 - r) / 2, Nat.div_lt_self (hnQ i) (by omega)⟩) /
        BetheAnsatz.eigenvalueRegular c (rootsP i) = ((Lambda c (N i) r / Lambda c (N i) 0 : ℝ) : ℂ) := by
    have htop : BetheAnsatz.eigenvalueRegular c (rootsP i) = ((Lambda c (N i) 0 : ℝ) : ℂ) := by
      have hpar : Even (N i / 2) := ⟨i + B, by rw [hhalf]; omega⟩
      have h1 : BetheAnsatz.eigenvalueRegular c (rootsP i) = ((cor34BetheLambda (N i) (N i / 2) c (rootsP i) : ℝ) : ℂ) := by
        simpa [cor34BetheLambda, hpar] using Bethe.ratio_eigenvalueRegular hc (hrootsPmem i)
      exact h1.trans (congrArg ((↑) : ℝ → ℂ) (by simpa [hcPhys] using hlamP i))
    have hbot : (if r % 2 = 0 then BetheAnsatz.eigenvalueRegular c (rootsQ i)
        else BetheAnsatz.eigenvalueZero (N i) c (rootsQ i) ⟨(N i / 2 - r) / 2, Nat.div_lt_self (hnQ i) (by omega)⟩) =
        ((Lambda c (N i) r : ℝ) : ℂ) := by
      by_cases hrEven : r % 2 = 0
      · have hpar : Even (N i / 2 - r) := ⟨(N i / 2 - r) / 2, by rw [hhalf]; omega⟩
        simp only [hrEven, ↓reduceIte]
        have h1 : BetheAnsatz.eigenvalueRegular c (rootsQ i) = ((cor34BetheLambda (N i) (N i / 2 - r) c (rootsQ i) : ℝ) : ℂ) := by
          simpa [cor34BetheLambda, hpar] using Bethe.ratio_eigenvalueRegular hc (hrootsQmem i)
        exact h1.trans (congrArg ((↑) : ℝ → ℂ) (by simpa [hcPhys] using hlamQ i))
      · have hpar : ¬ Even (N i / 2 - r) := fun ⟨k, hk⟩ => hrEven (by rw [hhalf] at hk; omega)
        simp only [hrEven, ↓reduceIte]
        let l : Fin (N i / 2 - r) := ⟨(N i / 2 - r) / 2, Nat.div_lt_self (hnQ i) (by omega)⟩
        have hnq : N i / 2 - r + 1 = 2 * ((N i / 2 - r) / 2 + 1) := by rw [hhalf]; omega
        have h1 := Bethe.ratio_eigenvalueZero (N := N i) hc (hrootsQmem i) l (by simpa [l] using cor34_odd_S_n_center_zero (hrootsQmem i) hnq)
        have h2 : BetheAnsatz.eigenvalueZero (N i) c (rootsQ i) l = ((cor34BetheLambda (N i) (N i / 2 - r) c (rootsQ i) : ℝ) : ℂ) := by
          simpa [cor34BetheLambda, hpar, l] using h1
        exact h2.trans (congrArg ((↑) : ℝ → ℂ) (by simpa [hcPhys] using hlamQ i))
    rw [hbot, htop]; push_cast; rfl
  refine ⟨B, S, by simpa [hlamEq] using hS, ?_⟩
  have hreal := (Complex.continuous_re.tendsto _).comp (hratio.congr hquot)
  simpa only [Function.comp_def, Complex.ofReal_re, hlamEq, N, c] using hreal

end PottsDiscontinuity.RCMProof
