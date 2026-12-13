module

public import Erdos821.P3Clean.TiltedAdjoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Elementary scale estimates and exponential domination of fixed polynomials. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

section
open Filter Erdos821.Blueprint.Graph

theorem N_add_one_le (x : ℝ) (hL : 1 ≤ L x) : (N x : ℝ) + 1 ≤ 5 * L x := by
  have hp : L x ^ ((52 : ℝ) / 100) ≤ L x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
      <| show (52 : ℝ) / 100 ≤ 1 by norm_num
  have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg (zero_le_one.trans hL) <| (52 : ℝ) / 100) |>.le
  unfold N R
  push_cast
  linarith

theorem bigGroup_card (P : PrimeGroups) : Fintype.card P.BigGroup = P.bigGroups.card := by
  rw [Fintype.card_subtype]
  rfl

section
variable (F : FixedData) (x : ℝ) (P : PrimeGroups) (hP : P.Admissible F x)
include hP

theorem bigGroup_card_le (hL : 1 ≤ L x) :
    (Fintype.card P.BigGroup : ℝ) ≤ F.C₀ * L x := by
  rw [bigGroup_card]
  exact hP.2.2.2.1.trans <| mul_le_mul_of_nonneg_left (Real.log_le_self <| zero_le_one.trans hL) F.C₀_pos.le

theorem bigPrime_lower
    (g : P.BigGroup) (p : P.Prime g.val) : Real.exp (L x ^ F.c) ≤ (p.val : ℝ) := by
  have h := hP.2.2.2.2.2 g.val p.val p.property
  grind

end

theorem density_power_error (eps : ℝ) (he : 0 ≤ eps) (q : ℕ) (ht : (q : ℝ) * eps ≤ 1) :
    1 ≤ (1 + eps) ^ q ∧ (1 + eps) ^ q - 1 ≤ 2 * q * eps ∧ (1 + eps) ^ q ≤ 3 := by
  have hlo : 1 ≤ (1 + eps) ^ q := one_le_pow₀ <| by linarith
  have hpow : (1 + eps) ^ q ≤ Real.exp ((q : ℝ) * eps) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by simpa only [add_comm] using Real.add_one_le_exp eps) q
  have ht0 : 0 ≤ (q : ℝ) * eps := mul_nonneg (Nat.cast_nonneg _) he
  have herr := Real.abs_exp_sub_one_le (x := (q : ℝ) * eps)
    <| by simpa only [abs_of_nonneg ht0] using ht
  grind

theorem eventually_polynomial_exp (c : ℝ) (hc : 0 < c) (K s E : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * L x ^ s / Real.exp (L x ^ c) ≤ L x ^ (-E) := by
  have hlog : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have hpow : Tendsto (fun x => L x ^ c) atTop atTop := tendsto_rpow_atTop hc |>.comp hlog
  have hlim := tendsto_exp_div_rpow_atTop ((s + E) / c) |>.comp hpow
  filter_upwards [hlim.eventually (eventually_ge_atTop K), hlog.eventually (eventually_ge_atTop 1)] with x hx hL
  have hp : 0 < L x := zero_lt_one.trans_le hL
  have hpc : 0 ≤ L x := hp.le
  have heq : (L x ^ c) ^ ((s + E) / c) = L x ^ (s + E) := by
    rw [← Real.rpow_mul hpc]
    congr 1
    field_simp [hc.ne']
  change K ≤ Real.exp (L x ^ c) / (L x ^ c) ^ ((s + E) / c) at hx
  rw [heq] at hx
  have h := le_div_iff₀ (Real.rpow_pos_of_pos hp <| s + E) |>.mp hx
  rw [Real.rpow_add hp] at h
  apply div_le_iff₀ (Real.exp_pos _) |>.mpr
  rw [Real.rpow_neg hp.le, mul_comm (L x ^ E)⁻¹]
  exact le_mul_inv_iff₀ (Real.rpow_pos_of_pos hp E) |>.mpr <| by simpa only [mul_assoc] using h

end

/-! The same quantitative comparison holds in both signed directions. -/

section
open Erdos821.Blueprint.Graph
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem normBound_tiltedBannedKernel (A : Model F P J m) (n : ℕ) (C D atom : ℝ)
    (hD : 1 ≤ D) (hat : 0 ≤ atom)
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hatom : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, P.mu g.val p ≤ atom)
    (hsqrt : ∀ v : Fin A.patternCount, ∀ a b,
      1 ≤ Real.sqrt (freshDensity F n (A.pattern v) a) * Real.sqrt (freshDensity F n (A.pattern v) b) ∧
        Real.sqrt (freshDensity F n (A.pattern v) a) * Real.sqrt (freshDensity F n (A.pattern v) b) ≤ D)
    (hideal : ∀ theta : ℝ, NormBound P.idealMass (A.idealKernel theta) C)
    (theta : ℝ) (forward : Bool) :
    NormBound (tiltedIdealMass F n) (tiltedBannedKernel A n theta forward)
      <| C + (D - 1 + D * ((Fintype.card P.BigGroup : ℝ) * J * (J + F.ell) * (2 * atom))) *
        A.patternMass := by
  cases forward with
  | false =>
    rw [tiltedBannedKernel_backward A n theta hb]
    exact normBound_weightedAdjoint _ _ _ (fun a => tiltedIdealMass_pos F n hb a |>.ne')
      <| normBound_tiltedBannedKernel_forward A n (-theta) C D atom hD hat hV hb hatom hsqrt <| hideal <| -theta
  | true =>
    exact normBound_tiltedBannedKernel_forward A n theta C D atom hD hat hV hb hatom hsqrt <| hideal theta

end

/-! Big-prime exponential separation makes the signed perturbation negligible. -/

open Filter Erdos821.Blueprint.Graph

variable (F : FixedData)

def comparisonPolynomial (J : ℕ) : ℝ :=
  20 * (J + F.ell) * F.C₀ + 6 * F.C₀ * J * (J + F.ell) / F.vMin

theorem comparisonPolynomial_nonneg (J : ℕ) : 0 ≤ comparisonPolynomial F J := by
  have hC := F.C₀_pos
  have hv := F.vMin_pos
  unfold comparisonPolynomial
  positivity

theorem eventually_tiltedBanned_norm (J m : ℕ) (C₁ Eid : ℝ) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      (0 < L x ∧ (∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F (N x) p.val)) ∧
      ∀ A : Model F P J m, A.patternMass ≤ L x ^ C₁ →
        (∀ theta : ℝ, NormBound P.idealMass (A.idealKernel theta) <| L x ^ (-Eid)) →
        ∀ theta : ℝ, ∀ forward : Bool,
          NormBound (tiltedIdealMass F <| N x) (tiltedBannedKernel A (N x) theta forward)
            <| 2 * L x ^ (-Eid) := by
  have hv := F.vMin_pos
  have hPolynomial := comparisonPolynomial_nonneg F J
  have hc := lt_trans F.a_pos <| lt_trans F.ab F.bc
  have hL := Real.tendsto_log_atTop.eventually <| eventually_ge_atTop 1
  have hprime := eventually_polynomial_exp F.c hc 10 1 0
  have hsmall := eventually_polynomial_exp F.c hc (10 * (J + F.ell) * F.C₀) 2 0
  have herr := eventually_polynomial_exp F.c hc (comparisonPolynomial F J) (2 + C₁) Eid
  have hall : ∀ᶠ x : ℝ in atTop,
      1 ≤ L x ∧ 10 * L x / Real.exp (L x ^ F.c) ≤ 1 ∧
      10 * (J + F.ell) * F.C₀ * L x ^ (2 : ℕ) / Real.exp (L x ^ F.c) ≤ 1 ∧
      comparisonPolynomial F J * L x ^ (2 + C₁) / Real.exp (L x ^ F.c) ≤ L x ^ (-Eid) := by
    filter_upwards [hL, hprime, hsmall, herr] with x hL hp hs he
    exact ⟨hL, by simpa using hp,
      by simpa using hs, he⟩
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 hall
  refine ⟨x₀, ?_⟩
  intro x hx P hP
  obtain ⟨hL1, hprime, hsmall, herr⟩ := hx₀ x hx
  have hLpos := zero_lt_one.trans_le hL1
  let pstar := Real.exp <| L x ^ F.c
  let t := pstar⁻¹
  have hpstar : 0 < pstar := Real.exp_pos _
  have hG := bigGroup_card_le F x P hP hL1
  have hN := N_add_one_le x hL1
  have hpbound := div_le_one hpstar |>.mp hprime
  have hV (g : P.Group) := F.vMin_pos.trans_le (hP.2.2.2.2.1 g).1
  have hbase (g : P.BigGroup) (p : P.Prime g.val) :
      0 < baselinePrime F (N x) p.val ∧ 1 ≤ (baselinePrime F (N x) p.val)⁻¹ ∧
        (baselinePrime F (N x) p.val)⁻¹ ≤ 1 + 10 * L x * t := by
    have hpl := bigPrime_lower F x P hP g p
    have hpp : 0 < (p.val : ℝ) := hpstar.trans_le hpl
    obtain ⟨hb, h1, h2⟩ := baselinePrime_bounds F (N x) p.val (P.prime g.val p.val p.property).pos <| by
      have hnR : 2 * ((N x : ℝ) + 1) ≤ (p.val : ℝ) := by linarith
      exact_mod_cast hnR
    have hinv : (p.val : ℝ)⁻¹ ≤ t := inv_le_inv₀ hpp hpstar |>.mpr hpl
    have hfrac : 2 * ((N x + 1 : ℕ) : ℝ) / p.val ≤ 10 * L x * t := by
      have hnum : 2 * ((N x + 1 : ℕ) : ℝ) ≤ 10 * L x := by push_cast; linarith
      exact (mul_le_mul hnum hinv (inv_nonneg.mpr hpp.le) (by positivity : 0 ≤ 10 * L x))
    exact ⟨hb, h1, h2.trans <| by linarith⟩
  have hb :=
    fun g p => hbase g p |>.1
  refine ⟨⟨hLpos, hb⟩, ?_⟩
  intro A hpat hideal theta forward
  let eps := 10 * L x * t
  let atom := F.vMin⁻¹ * t
  let q := (J + F.ell) * Fintype.card P.BigGroup
  let D := (1 + eps) ^ q
  have heps : 0 ≤ eps := by dsimp [eps]; positivity
  have hatom0 : 0 ≤ atom := by dsimp [atom]; positivity
  have hatom (g : P.BigGroup) (p : P.Prime g.val) : P.mu g.val p ≤ atom := by
    have hi := inv_le_inv₀
      (mul_pos (hV g.val) <| hpstar.trans_le <| bigPrime_lower F x P hP g p)
      (mul_pos F.vMin_pos hpstar) |>.mpr <| mul_le_mul (hP.2.2.2.2.1 g.val).1 (bigPrime_lower F x P hP g p)
          hpstar.le (hV g.val).le
    simpa only [PrimeGroups.mu, atom, t, mul_inv_rev, mul_comm] using hi
  have hqeps : (q : ℝ) * eps ≤ 10 * (J + F.ell) * F.C₀ * L x ^ (2 : ℕ) * t := by
    have h := mul_le_mul_of_nonneg_left hG
      <| show 0 ≤ 10 * ((J + F.ell : ℕ) : ℝ) * L x * t by positivity
    dsimp [q, eps]
    push_cast at h ⊢
    nlinarith only [h]
  obtain ⟨hD, hDe, hD3⟩ := density_power_error eps heps q <| hqeps.trans <| by simpa only [div_eq_mul_inv, t] using hsmall
  have hsqrt (v : Fin A.patternCount) (a b : P.BigLabels <| J + F.ell) :=
    freshSqrtFactor_bounds F P (N x) (A.pattern v) eps heps (fun g p => hbase g p |>.2) a b
  let banCost := (Fintype.card P.BigGroup : ℝ) * J * (J + F.ell) * (2 * atom)
  have hban0 : 0 ≤ banCost := by dsimp [banCost]; positivity
  have hLsq : L x ≤ L x ^ (2 : ℕ) := by nlinarith
  have hban : 3 * banCost ≤
      6 * F.C₀ * J * (J + F.ell) / F.vMin * L x ^ (2 : ℕ) * t := by
    have h := mul_le_mul_of_nonneg_left (hG.trans <| mul_le_mul_of_nonneg_left hLsq F.C₀_pos.le)
      <| show 0 ≤ 6 * (J : ℝ) * (J + F.ell : ℕ) * F.vMin⁻¹ * t by positivity
    dsimp [banCost, atom]
    push_cast at h ⊢
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith only [h]
  have hdelta : D - 1 + D * banCost ≤
      comparisonPolynomial F J * L x ^ (2 : ℕ) * t := by
    have hfirst : D - 1 ≤ 20 * (J + F.ell) * F.C₀ * L x ^ (2 : ℕ) * t :=
      hDe.trans <| by nlinarith only [hqeps]
    have hsecond := mul_le_mul_of_nonneg_right hD3 hban0 |>.trans hban
    dsimp [comparisonPolynomial]
    nlinarith only [hfirst, hsecond]
  have herror : (D - 1 + D * banCost) * A.patternMass ≤ L x ^ (-Eid) := le_trans
      (mul_le_mul hdelta hpat (by rw [← sum_patternAmplitude]; exact Finset.sum_nonneg fun v _ => patternAmplitude_nonneg A v) <| by positivity)
      <| le_of_eq_of_le (by
        rw [Real.rpow_add hLpos, Real.rpow_two]
        ring) herr
  exact normBound_mono (normBound_tiltedBannedKernel A (N x) (L x ^ (-Eid)) D atom hD hatom0
    (fun g => hV g.val |>.ne') hb hatom hsqrt hideal theta forward) <| by linarith

end Erdos821.P3Clean

namespace Erdos821.S2Core

/-! The frozen signed clean-memory norm task. -/

open Erdos821.Blueprint.Graph Erdos821.P3Clean

theorem MemoryCleanTask_proof (F : FixedData) (r : MemoryParameters F) : MemoryCleanTask F r := by
  obtain ⟨Cs, hclean⟩ := clean_projected_norm F r
  refine ⟨Cs, ?_⟩
  intro m C₁ J C₂ Eid hEid
  obtain ⟨x₀, hx₀⟩ := eventually_tiltedBanned_norm F J m C₁ Eid
  refine ⟨x₀, ?_⟩
  intro x hx P hP A hpat _ _ hideal theta i
  obtain ⟨⟨hL, hb⟩, hbig⟩ := hx₀ x hx P hP
  have h := hclean x P hP hL J m (N x) (memoryCutoff x) A theta i
    (2 * L x ^ (-Eid)) (by positivity) hb <| hbig A hpat hideal
  rw [mul_assoc, ← Real.rpow_add hL] at h
  exact h

end Erdos821.S2Core
