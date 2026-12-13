module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.DualMiddleExpansion
public import OAI.NumberTheory.DirichletL.Eisenstein.SmoothCuspCutoffs

@[expose] public noncomputable section

namespace OAI
open scoped Topology SchwartzMap
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace CubicEisenstein

variable (a b : ℝ)

lemma cuspSeed_row_defect (s c : ℂ) (u : Fin 2 → ℂ) (hu : u≠0)
    (p : SpatialCoordinates) (hp : 0<p 2) :
    axisLaplacian (fun q => c*cuspSeedProfile a b s (rowHeight u q)) p-
      s*(s-2)*(c*cuspSeedProfile a b s (rowHeight u p))=
        c*cuspSeedDefectProfile a b s (rowHeight u p) := by
  rw [axisLaplacian_const_mul,rowProfile_laplacian _ (cuspSeedProfile_contDiffAt a b s) u hu p hp]
  linear_combination c*cuspSeedProfile_laplace_defect a b s (rowHeight u p) (rowHeight_pos u hu p hp).ne'

variable (s : ℂ)

theorem heightPoincare_cuspSeed_laplace_defect (ha : 1<a) (hab : a<b)
    (p : SpatialCoordinates) (hp : 0<p 2) :
    axisLaplacian (heightPoincareField <| cuspSeedProfile a b s) p-
      s*(s-2)*heightPoincareField (cuspSeedProfile a b s) p=
        heightPoincareField (cuspSeedDefectProfile a b s) p := by
  obtain ⟨U,hU,hpU,S,hrows⟩ := locally_finite_high_rows p hp
  let f :=
    fun r q => (cosetCharacter r)⁻¹*cuspSeedProfile a b s (rowHeight (embeddedRow r) q)
  have heq : heightPoincareField (cuspSeedProfile a b s) =ᶠ[𝓝 p] (∑r∈S,f r ·) := by
    filter_upwards [hU.mem_nhds hpU] with q hq
    apply tsum_eq_sum
    intro r hr
    rw [cuspSeedProfile_zero a b s _ hab <| le_trans (hrows q hq |>.2 r hr).le ha.le,mul_zero]
  have hD : heightPoincareField (cuspSeedDefectProfile a b s) p=
      ∑r∈S,(cosetCharacter r)⁻¹*cuspSeedDefectProfile a b s (rowHeight (embeddedRow r) p) := by
    apply tsum_eq_sum
    intro r hr
    rw [cuspSeedDefectProfile_zero a b s _ hab <| Or.inl <| hrows p hpU |>.2 r hr |>.trans ha,mul_zero]
  rw [axisLaplacian_congr_eventuallyEq _ _ p heq,axisLaplacian_finset_sum S f (by
    intro r hr q hq j
    have hc : ∀v,0<v→ContDiffAt ℝ ∞ (fun v => (cosetCharacter r)⁻¹*cuspSeedProfile a b s v) v :=
      fun v hv => contDiffAt_const.mul <| cuspSeedProfile_contDiffAt a b s v hv
    have h := rowProfile_axis_derivatives _ hc (embeddedRow r) (embeddedRow_ne_zero r) q hq j
    exact ⟨h.1.differentiableAt,h.2.differentiableAt⟩) p hp,
    heq.eq_of_nhds,hD,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  exact cuspSeed_row_defect a b s (cosetCharacter r)⁻¹ (embeddedRow r) (embeddedRow_ne_zero r) p hp

def smoothCuspSeedField (p : SpatialCoordinates) : ℂ :=
  if hp : 0<p 2 then smoothCuspSeed a b s
    (upperPoint ((p 0:ℂ)+(p 1:ℂ)*Complex.I) (p 2) hp) else 0

def smoothCuspSeedDefectField (p : SpatialCoordinates) : ℂ :=
  if hp : 0<p 2 then smoothCuspSeedDefect a b s
    (upperPoint ((p 0:ℂ)+(p 1:ℂ)*Complex.I) (p 2) hp) else 0

variable (ha : 1<a) (hab : a<b) (p : SpatialCoordinates) (hp : 0<p 2)
include ha hab hp

lemma smoothCuspSeedField_eq :
    smoothCuspSeedField a b s p=heightPoincareField (cuspSeedProfile a b s) p := by
  rw [smoothCuspSeedField,dite_eq_left hp,smoothCuspSeed_coordinate a b s ha hab p hp]

lemma smoothCuspSeedDefectField_eq :
    smoothCuspSeedDefectField a b s p=heightPoincareField (cuspSeedDefectProfile a b s) p := by
  rw [smoothCuspSeedDefectField,dite_eq_left hp,smoothCuspSeedDefect_coordinate a b s ha hab p hp]

lemma actual_smoothCuspSeed_contDiffAt : ContDiffAt ℝ ∞ (smoothCuspSeedField a b s) p := by
  exact smoothCuspSeed_contDiffAt a b s ha hab p hp |>.congr_of_eventuallyEq <| by
    filter_upwards [(continuous_apply 2).continuousAt.eventually_const_lt hp] with q hq
    exact smoothCuspSeedField_eq a b s ha hab q hq

theorem actual_smoothCuspSeed_laplace_defect :
    axisLaplacian (smoothCuspSeedField a b s) p-s*(s-2)*smoothCuspSeedField a b s p=
      smoothCuspSeedDefectField a b s p := by
  rw [axisLaplacian_congr_positive _ _ (smoothCuspSeedField_eq a b s ha hab) p hp,
    smoothCuspSeedField_eq a b s ha hab p hp,smoothCuspSeedDefectField_eq a b s ha hab p hp]
  apply heightPoincare_cuspSeed_laplace_defect <;> assumption

end CubicEisenstein

namespace CanonicalQuadraticSieve

section
open ConcretePrimeRowBridge EisensteinSchwartzPoisson TruncatedPrincipalPoisson

def sectorBadIdeal (E : fixedBadPrimes.powerset) : Ideal O := ∏ P ∈ E.val, P

section
variable (I : Ideal O) (hI : Squarefree I) (E : fixedBadPrimes.powerset)
  (hE : badPrimeSector I = E)
include hI hE

theorem sector_bad_good_product :
    sectorBadIdeal E * goodSquarefreePart I = I := by
  have hs : badPrimeSupport I = E.val := congrArg Subtype.val hE
  simpa only [hs, sectorBadIdeal] using squarefree_bad_good_product I hI

theorem sectorBadIdeal_ne_zero_of_row : sectorBadIdeal E ≠ 0 := by
  intro hz
  have hp := sector_bad_good_product I hI E hE
  rw [hz, zero_mul] at hp
  exact hI.ne_zero hp.symm

end
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

section
variable (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O) (a : n → ℂ) (b : p → ℂ)
  (hrows : ∀ i, Squarefree <| rows i) (hleft : ∀ j, Admissible <| left j)
  (hright : ∀ k, Admissible <| right k) (hray : ∀ j k, columnRay (left j) = columnRay (right k))
  (E : fixedBadPrimes.powerset) (hE : ∀ i, badPrimeSector (rows i) = E) (i : m) (j : n) (k : p)

def unrestrictedPairTerm : ℂ :=
  if IsCoprime (left j) <| right k then
    star (a j) * b k * unrestrictedPairCharacter (left j) (right k) (rows i) else 0

include hrows hleft hright hray hE in
omit [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem unrestrictedPairTerm_sector :
    unrestrictedPairTerm rows left right a b i j k =
      originalTerm (fun i => goodSquarefreePart <| rows i) left right
        (fun j => a j * quadraticRow (left j) (idealGenerator <| sectorBadIdeal E))
        (fun k => b k * quadraticRow (right k) (idealGenerator <| sectorBadIdeal E)) 1 1 i j k := by
  classical
  by_cases hc : IsCoprime (left j) (right k)
  · simp only [unrestrictedPairTerm, originalTerm, hc, ite_true, one_dvd]
    have hp := unrestrictedPairCharacter_squarefree_bad_split (left j) (right k) (rows i)
      (hleft j) (hright k) (hray j k) <| hrows i
    have hs : badPrimeSupport (rows i) = E.val := congrArg Subtype.val <| hE i
    rw [hp, hs]
    simp only [sectorBadIdeal, unrestrictedPairCharacter, star_mul,
      canonical_quadraticRow_star _ <| hleft j]
    ring
  · simp only [unrestrictedPairTerm, originalTerm, hc, ite_false]

end

variable (W : 𝒮ℂ) (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
  (a : n → ℂ) (b : p → ℂ) (M F : ℝ) (Y Z : m → ℝ) (lengthScale : ℝ)

def unrestrictedDualTruncatedMiddle : ℂ :=
  ∑ i, ∑ j, ∑ k, unrestrictedPairTerm rows left right a b i j k *
    (((M / (Real.sqrt (𝒩 (left j) * 𝒩 (right k)) * F) : ℝ) : ℂ) *
      middleTruncation (fun P : primePool {left j * right k} => P.val) Finset.univ W
        (Real.sqrt <| F * 𝒩 (left j) * 𝒩 (right k) /
          (M * 𝒩 (rows i))) (Y i) (Z i) lengthScale)

omit [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem unrestrictedDualTruncatedMiddle_sector
    (hrows : ∀ i, Squarefree <| rows i) (hleft : ∀ j, Admissible <| left j) (hright : ∀ k, Admissible <| right k)
    (hray : ∀ j k, columnRay (left j) = columnRay (right k))
    (E : fixedBadPrimes.powerset) (hE : ∀ i, badPrimeSector (rows i) = E)
    (hQ : sectorBadIdeal E ≠ 0) :
    unrestrictedDualTruncatedMiddle W rows left right a b M F Y Z lengthScale =
      ((1 / 𝒩 (sectorBadIdeal E) : ℝ) : ℂ) *
        dualTruncatedMiddle W (fun i => goodSquarefreePart <| rows i) left right
          (fun j => a j * quadraticRow (left j) (idealGenerator <| sectorBadIdeal E))
          (fun k => b k * quadraticRow (right k) (idealGenerator <| sectorBadIdeal E))
          (M * 𝒩 (sectorBadIdeal E)) F Y Z lengthScale := by
  classical
  have hQn : 𝒩 (sectorBadIdeal E) ≠ 0 := by
    exact_mod_cast (show Ideal.absNorm (sectorBadIdeal E) ≠ 0 from fun h => hQ <| Ideal.absNorm_eq_zero_iff.mp h)
  unfold unrestrictedDualTruncatedMiddle dualTruncatedMiddle
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  rw [unrestrictedPairTerm_sector rows left right a b hrows hleft hright hray E hE i j k]
  have hn : 𝒩 (rows i) =
      𝒩 (sectorBadIdeal E) * 𝒩 (goodSquarefreePart <| rows i) := Eq.trans (congrArg (fun I => 𝒩 I)
          (sector_bad_good_product (rows i) (hrows i) E <| hE i).symm) <| by simp
  rw [hn]
  have harg : F * 𝒩 (left j) * 𝒩 (right k) /
      (M * (𝒩 (sectorBadIdeal E) * 𝒩 (goodSquarefreePart <| rows i))) =
    F * 𝒩 (left j) * 𝒩 (right k) /
      (M * 𝒩 (sectorBadIdeal E) * 𝒩 (goodSquarefreePart <| rows i)) := by ring
  rw [harg]
  have hs : (M / (Real.sqrt (𝒩 (left j) * 𝒩 (right k)) * F) : ℝ) =
      1 / 𝒩 (sectorBadIdeal E) *
        (M * 𝒩 (sectorBadIdeal E) /
          (Real.sqrt (𝒩 (left j) * 𝒩 (right k)) * F)) := by
    field_simp [hQn]
  rw [hs, Complex.ofReal_mul]
  ring

end

section
open ConcretePrimeRowBridge EisensteinSchwartzPoisson

lemma divisorEnergyFactor_mono_coefficients {n p : Type*} [Fintype n] [Fintype p]
    (ε : ℝ) (hε : 0 < ε) (N : ℝ) (a a' : n → ℂ) (b b' : p → ℂ)
    (ha : ∀ j, ‖a' j‖ ≤ ‖a j‖) (hb : ∀ k, ‖b' k‖ ≤ ‖b k‖) :
    divisorEnergyFactor ε hε N a' b' ≤ divisorEnergyFactor ε hε N a b := by
  have hA : (∑ j, ‖a' j‖ ^ 2) ≤ ∑ j, ‖a j‖ ^ 2 :=
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (ha j) _
  have hB : (∑ k, ‖b' k‖ ^ 2) ≤ ∑ k, ‖b k‖ ^ 2 :=
    Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hb k) _
  have hs := IdealCoprimeSieveOperator.supportConstant_pos ε hε |>.le
  have hd := DivisorBlockCauchy.divisorConstant_pos ε hε |>.le
  unfold divisorEnergyFactor
  gcongr

lemma dual_bad_sector_scale (M F B Q U α : ℝ)
    (hM : 0 < M) (hF : 0 < F) (hB : 0 ≤ B) (hQ : 1 ≤ Q)
    (hU : 0 ≤ U) (hα : 1 / 2 ≤ α) :
    1 / Q * (M * Q / F + 2 * U * Real.sqrt (M * Q / F) * (B / Q) ^ (α - 1 / 2)) ≤
      M / F + 2 * U * Real.sqrt (M / F) * B ^ (α - 1 / 2) := by
  have hQp : 0 < Q := by linarith
  have hpow : (B / Q) ^ (α - 1 / 2) ≤ B ^ (α - 1 / 2) :=
    Real.rpow_le_rpow (by positivity) (div_le_self hB hQ) <| by linarith
  have hsQ := Real.sqrt_le_self_iff.mpr <| Or.inr hQ
  have hs : 1 / Q * Real.sqrt (M * Q / F) ≤ Real.sqrt (M / F) := by
    rw [show M * Q / F = M / F * Q by ring, Real.sqrt_mul <| by positivity]
    exact le_of_eq_of_le (by ring) <| le_of_le_of_eq (mul_le_mul_of_nonneg_left (div_le_one hQp |>.mpr hsQ) <| Real.sqrt_nonneg _) <| mul_one _
  calc
    _ = M / F + 2 * U * (1 / Q * Real.sqrt (M * Q / F)) * (B / Q) ^ (α - 1 / 2) := by
      field_simp

    _ ≤ _ := by gcongr

section
variable {n p : Type} [Fintype n] [Fintype p] {α : ℝ} (hexp : HasSieveExponent α) (deltaLoss : ℝ)
  (hδ : 0 < deltaLoss) (ε : ℝ) (hε : 0 < ε) (B N M F U : ℝ) (a : n → ℂ) (b : p → ℂ) (W : 𝒮ℂ)

def dualMiddleMajorant : ℝ :=
  ((columnDyadicLength N + 1 : ℕ) : ℝ) ^ 2 *
    (2 * nonzeroLatticeEnvelopeConstant * dualMiddleDecayConstant W *
      divisorEnergyFactor ε hε N a b * (divisorExponentConstant hexp deltaLoss hδ * (B * N) ^ deltaLoss) *
        (M / F + 2 * U * Real.sqrt (M / F) * B ^ (α - 1 / 2)))

lemma dualMiddleMajorant_nonneg
    (hB : 0 ≤ B) (hN : 0 ≤ N) (hM : 0 ≤ M) (hF : 0 ≤ F) (hU : 0 ≤ U) :
    0 ≤ dualMiddleMajorant hexp deltaLoss hδ ε hε B N M F U a b W := by
  have hc := nonzeroLatticeEnvelopeConstant_nonneg
  have hW := dualMiddleDecayConstant_nonneg W
  have he := divisorEnergyFactor_nonneg ε hε N a b
  have hd := divisorExponentConstant_pos hexp deltaLoss hδ |>.le
  unfold dualMiddleMajorant
  positivity

end
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

theorem HasSieveExponent.dual_truncated_middle_sector {α : ℝ} (hexp : HasSieveExponent α)
    (hα : 1 / 2 ≤ α) (deltaLoss : ℝ) (hδ : 0 < deltaLoss) (ε : ℝ) (hε : 0 < ε)
    (B N M F U : ℝ) (hB : 1 ≤ B) (hN : 1 ≤ N) (hM : 0 < M) (hF : 0 < F) (hU : 0 ≤ U)
    (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
    (hr : Function.Injective rows) (hl : Function.Injective left) (hri : Function.Injective right)
    (hrows : ∀ i, Squarefree (rows i) ∧ B / 2 ≤ 𝒩 (rows i) ∧ 𝒩 (rows i) ≤ B)
    (a : n → ℂ) (b : p → ℂ) (W : 𝒮ℂ) (Y Z : m → ℝ) (lengthScale : ℝ)
    (hleft : ∀ j, Admissible (left j) ∧ N / 2 ≤ 𝒩 (left j) ∧ 𝒩 (left j) ≤ N)
    (hright : ∀ k, Admissible (right k) ∧ N / 2 ≤ 𝒩 (right k) ∧ 𝒩 (right k) ≤ N)
    (hray : ∀ j k, columnRay (left j) = columnRay (right k))
    (hZ : ∀ i, Z i ≤ U * (N * Real.sqrt (F / (M * 𝒩 (rows i)))))
    (E : fixedBadPrimes.powerset) (hE : ∀ i, badPrimeSector (rows i) = E) :
    ‖unrestrictedDualTruncatedMiddle W rows left right a b M F Y Z lengthScale‖ ≤
      dualMiddleMajorant hexp deltaLoss hδ ε hε B N M F U a b W := by
  classical
  cases isEmpty_or_nonempty m with
  | inl hempty =>
    let := hempty
    simp only [unrestrictedDualTruncatedMiddle, Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
    exact dualMiddleMajorant_nonneg hexp deltaLoss hδ ε hε B N M F U a b W (by linarith) (by linarith) hM.le hF.le hU
  | inr hnonempty =>
    let i₀ := Classical.choice hnonempty
    let Q : ℝ := Ideal.absNorm <| sectorBadIdeal E
    let good := fun i => goodSquarefreePart <| rows i
    let a' := fun j => a j * quadraticRow (left j) (idealGenerator <| sectorBadIdeal E)
    let b' := fun k => b k * quadraticRow (right k) (idealGenerator <| sectorBadIdeal E)
    have hQnz := sectorBadIdeal_ne_zero_of_row (rows i₀) (hrows i₀).1 E <| hE i₀
    have hQ : 1 ≤ Q := by
      dsimp only [Q]
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr fun h => hQnz <| Ideal.absNorm_eq_zero_iff.mp h)
    have hQp : 0 < Q := by linarith
    have hn (i : m) : 𝒩 (rows i) = Q * 𝒩 (good i) := by
      have hi := congrArg (fun I => 𝒩 I)
        <| sector_bad_good_product (rows i) (hrows i).1 E <| hE i
      simpa only [map_mul, Nat.cast_mul] using hi.symm
    have hgr : Function.Injective good := fun i k h => hr <| goodSquarefreePart_injective_on_sector _ _ (hrows i).1 (hrows k).1
        (hE i |>.trans (hE k).symm) h
    have hg (i : m) : Admissible (good i) ∧ B / Q / 2 ≤ 𝒩 (good i) ∧
        𝒩 (good i) ≤ B / Q := by
      refine ⟨goodSquarefreePart_admissible _, ?_, ?_⟩
      · rw [show B / Q / 2 = B / 2 / Q by ring]
        apply div_le_iff₀ hQp |>.2
        have hx := hrows i |>.2.1
        rw [hn i] at hx
        nlinarith
      · exact le_div_iff₀ hQp |>.2 <| by simpa only [mul_comm] using hn i |>.symm.trans_le (hrows i).2.2
    have hBQ : 1 ≤ B / Q := by
      have hh : 1 ≤ 𝒩 (good i₀) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr fun h => hg i₀ |>.1.1 <| Ideal.absNorm_eq_zero_iff.mp h)
      exact hh.trans (hg i₀).2.2
    have hZa (i : m) : Z i ≤ U * (N * Real.sqrt (F / (M * Q * 𝒩 (good i)))) := by
      simpa only [hn i, mul_assoc] using hZ i
    have hbnd := hexp.dual_truncated_middle deltaLoss hδ ε hε (B / Q) N (M * Q) F U hBQ hN
      (by positivity) hF hU good left right hgr hl hri hg a' b' W Y Z lengthScale hleft hright hZa
    change ‖dualTruncatedMiddle W good left right a' b' (M * Q) F Y Z lengthScale‖ ≤
      dualMiddleMajorant hexp deltaLoss hδ ε hε (B / Q) N (M * Q) F U a' b' W at hbnd
    have htr := unrestrictedDualTruncatedMiddle_sector W rows left right a b M F Y Z lengthScale
      (fun i => hrows i |>.1) (fun j => hleft j |>.1) (fun k => hright k |>.1) hray E hE hQnz
    change unrestrictedDualTruncatedMiddle W rows left right a b M F Y Z lengthScale =
      ((1 / Q : ℝ) : ℂ) * dualTruncatedMiddle W good left right a' b' (M * Q) F Y Z lengthScale at htr
    rw [htr, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / Q)]
    apply mul_le_mul_of_nonneg_left hbnd (by positivity) |>.trans
    have hae (j : n) : ‖a' j‖ ≤ ‖a j‖ := by
      dsimp only [a']; rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) <| quadraticRow_norm_le_one _ _
    have hbe (k : p) : ‖b' k‖ ≤ ‖b k‖ := by
      dsimp only [b']; rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) <| quadraticRow_norm_le_one _ _
    have he := divisorEnergyFactor_mono_coefficients ε hε N a a' b b' hae hbe
    have hp : (B / Q * N) ^ deltaLoss ≤ (B * N) ^ deltaLoss := by
      apply Real.rpow_le_rpow (by positivity) _ hδ.le
      exact mul_le_mul_of_nonneg_right (div_le_self (by linarith) hQ) <| by linarith
    have hs := dual_bad_sector_scale M F B Q U α hM hF (by linarith) hQ hU hα
    have hc := nonzeroLatticeEnvelopeConstant_nonneg
    have hW := dualMiddleDecayConstant_nonneg W
    have heb := divisorEnergyFactor_nonneg ε hε N a b
    have hd := divisorExponentConstant_pos hexp deltaLoss hδ |>.le
    unfold dualMiddleMajorant
    calc
      _ = ((columnDyadicLength N + 1 : ℕ) : ℝ) ^ 2 *
        (2 * nonzeroLatticeEnvelopeConstant * dualMiddleDecayConstant W *
          divisorEnergyFactor ε hε N a' b' * (divisorExponentConstant hexp deltaLoss hδ * (B / Q * N) ^ deltaLoss) *
            (1 / Q * (M * Q / F + 2 * U * Real.sqrt (M * Q / F) * (B / Q) ^ (α - 1 / 2)))) := by ring
      _ ≤ _ := by gcongr

end
open ConcretePrimeRowBridge EisensteinSchwartzPoisson
variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

theorem HasSieveExponent.unrestricted_dual_truncated_middle {α : ℝ} (hexp : HasSieveExponent α)
    (hα : 1 / 2 ≤ α) (deltaLoss : ℝ) (hδ : 0 < deltaLoss) (ε : ℝ) (hε : 0 < ε)
    (B N M F U : ℝ) (hB : 1 ≤ B) (hN : 1 ≤ N) (hM : 0 < M) (hF : 0 < F) (hU : 0 ≤ U)
    (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
    (hr : Function.Injective rows) (hl : Function.Injective left) (hri : Function.Injective right)
    (hrows : ∀ i, Squarefree (rows i) ∧ B / 2 ≤ 𝒩 (rows i) ∧ 𝒩 (rows i) ≤ B)
    (a : n → ℂ) (b : p → ℂ) (W : 𝒮ℂ) (Y Z : m → ℝ) (lengthScale : ℝ)
    (hleft : ∀ j, Admissible (left j) ∧ N / 2 ≤ 𝒩 (left j) ∧ 𝒩 (left j) ≤ N)
    (hright : ∀ k, Admissible (right k) ∧ N / 2 ≤ 𝒩 (right k) ∧ 𝒩 (right k) ≤ N)
    (hray : ∀ j k, columnRay (left j) = columnRay (right k))
    (hZ : ∀ i, Z i ≤ U * (N * Real.sqrt (F / (M * 𝒩 (rows i))))) :
    ‖unrestrictedDualTruncatedMiddle W rows left right a b M F Y Z lengthScale‖ ≤
      4 * dualMiddleMajorant hexp deltaLoss hδ ε hε B N M F U a b W := by
  classical
  let σ := fun i => badPrimeSector <| rows i
  have hs : unrestrictedDualTruncatedMiddle W rows left right a b M F Y Z lengthScale =
      ∑ E : fixedBadPrimes.powerset,
        unrestrictedDualTruncatedMiddle W (fun i : {i // σ i = E} => rows i.val)
          left right a b M F (fun i => Y i.val) (fun i => Z i.val) lengthScale := by
    unfold unrestrictedDualTruncatedMiddle
    exact Fintype.sum_fiberwise σ _ |>.symm
  have hb (E : fixedBadPrimes.powerset) :
      ‖unrestrictedDualTruncatedMiddle W (fun i : {i // σ i = E} => rows i.val)
          left right a b M F (fun i => Y i.val) (fun i => Z i.val) lengthScale‖ ≤
        dualMiddleMajorant hexp deltaLoss hδ ε hε B N M F U a b W := by
    apply hexp.dual_truncated_middle_sector hα deltaLoss hδ ε hε B N M F U hB hN hM hF hU
      (fun i : {i // σ i = E} => rows i.val) left right
      (fun i k h => Subtype.ext <| hr h) hl hri (fun i => hrows i.val) a b W
      (fun i => Y i.val) (fun i => Z i.val) lengthScale hleft hright hray (fun i => hZ i.val) E
    exact fun i => i.property
  rw [hs]
  calc
    _ ≤ ∑ _E : fixedBadPrimes.powerset, dualMiddleMajorant hexp deltaLoss hδ ε hε B N M F U a b W :=
      le_trans (norm_sum_le _ _) <| Finset.sum_le_sum fun E _ => hb E
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe,
        fixedBadPrimes_powerset_card]
      norm_num

end CanonicalQuadraticSieve

namespace SecondPassArithmetic
open FirstPassCubeLabels (primeProduct primeProductNorm squarefreeLabel jLabel j2Label b0Label bit parity conductorExponent cubeActiveSupport)

lemma element_norm_le_of_dvd {a b : O} (hb : b ≠ 0) (h : a ∣ b) :
    ‖eisEmbedding a‖^2 ≤ ‖eisEmbedding b‖^2 := by
  obtain ⟨c,rfl⟩ := h
  have hc := mul_ne_zero_iff.mp hb |>.2
  rw [map_mul, norm_mul, mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) <| element_norm_ge_one c hc

variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]

variable (B : Finset ι)

section
variable (v : ι → ℕ)

include hp in
omit [DecidableEq ι] [∀ (i : ι), span {p i} |>.IsMaximal] in
lemma primeProduct_ne_zero : primeProduct p B v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _hi => pow_ne_zero _ <| hp i

include hp in
omit [∀ (i : ι), span {p i} |>.IsMaximal] in
lemma squarefreeLabel_active_bound (ε₁ ε₂ : ι → Bool) :
    ‖eisEmbedding <| squarefreeLabel p B v‖^2 ≤ primeProductNorm p (cubeActiveSupport B v ε₁ ε₂) := by
  let S := B.filter fun i => parity <| v i
  have he : squarefreeLabel p B v = ∏ i ∈ S, p i := by
    unfold squarefreeLabel primeProduct S
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i hi
    cases hb : parity <| v i <;> simp [bit,hb]
  have hsub : S ⊆ cubeActiveSupport B v ε₁ ε₂ := by
    intro i hi
    obtain ⟨hi,hpi⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨hi,?_⟩
    change parity (v i) = true at hpi
    rw [hpi]
    cases h1 : ε₁ i <;> cases h2 : ε₂ i <;> decide
  rw [he]
  exact primeProductNorm_mono p hp hsub

end

variable (v₁ v₂ : ι → ℕ) (ε₁ ε₂ : ι → Bool) (hv : ∀ i ∈ B, 0 < v₁ i+v₂ i)
include hv

omit [DecidableEq ι] [∀ (i : ι), span {p i} |>.IsMaximal] in
lemma jLabel_dvd_cube_product :
    jLabel p B (fun i => v₁ i+v₂ i) ε₁ ε₂ ∣ primeProduct p B v₁ * primeProduct p B v₂ := by
  rw [← primeProduct_add]
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  apply pow_dvd_pow
  dsimp only
  unfold bit
  split <;> have h := hv i hi <;> omega

omit [DecidableEq ι] [∀ (i : ι), span {p i} |>.IsMaximal] in
lemma b0_square_dvd_cube_product :
    b0Label p B (fun i => v₁ i+v₂ i) ε₁ ε₂ ^ 2 ∣ primeProduct p B v₁ * primeProduct p B v₂ := by
  rw [FirstPassCubeLabels.cube_pair_product_decomposition p B v₁ v₂ ε₁ ε₂ hv]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

omit [DecidableEq ι] [∀ (i : ι), span {p i} |>.IsMaximal] in
lemma b0_jLabel_square :
    (b0Label p B (fun i => v₁ i+v₂ i) ε₁ ε₂ * jLabel p B (fun i => v₁ i+v₂ i) ε₁ ε₂)^2 =
      primeProduct p B v₁ * primeProduct p B v₂ * squarefreeLabel p B (fun i => v₁ i+v₂ i) := by
  rw [FirstPassCubeLabels.jLabel_eq_squarefree_mul_j2,
    FirstPassCubeLabels.cube_pair_product_decomposition p B v₁ v₂ ε₁ ε₂ hv]
  ring

include hp in

omit [∀ (i : ι), span {p i} |>.IsMaximal] in
theorem cube_label_norm_bounds (B₀ : ℝ) (hB : 0 ≤ B₀)
    (hb₁ : ‖eisEmbedding <| primeProduct p B v₁‖^2 ≤ B₀)
    (hb₂ : ‖eisEmbedding <| primeProduct p B v₂‖^2 ≤ B₀) :
    let v := fun i => v₁ i+v₂ i
    ‖eisEmbedding <| jLabel p B v ε₁ ε₂‖^2 ≤ B₀^2 ∧
    ‖eisEmbedding <| b0Label p B v ε₁ ε₂‖^2 ≤ B₀ ∧
    ‖eisEmbedding <| b0Label p B v ε₁ ε₂‖^2 ≤
      B₀*‖eisEmbedding <| ∏ i ∈ cubeActiveSupport B v ε₁ ε₂,p i‖ /
        ‖eisEmbedding <| jLabel p B v ε₁ ε₂‖^2 := by
  dsimp only
  have hbb : ‖eisEmbedding <| primeProduct p B v₁ * primeProduct p B v₂‖^2 ≤ B₀^2 := by
    rw [map_mul,norm_mul,mul_pow]
    simpa only [pow_two] using mul_le_mul hb₁ hb₂ (sq_nonneg _) hB
  have hbb0 := mul_ne_zero (primeProduct_ne_zero p hp B v₁) <| primeProduct_ne_zero p hp B v₂
  have hJ := element_norm_le_of_dvd hbb0 (jLabel_dvd_cube_product p B v₁ v₂ ε₁ ε₂ hv) |>.trans hbb
  have hb0sq := element_norm_le_of_dvd hbb0 (b0_square_dvd_cube_product p B v₁ v₂ ε₁ ε₂ hv) |>.trans hbb
  simp only [map_pow,norm_pow] at hb0sq
  refine ⟨hJ,by
    nlinarith [sq_nonneg ‖eisEmbedding <| b0Label p B (fun i => v₁ i+v₂ i) ε₁ ε₂‖],?_⟩
  have heq := congrArg (‖eisEmbedding ·‖^2) <| b0_jLabel_square p B v₁ v₂ ε₁ ε₂ hv
  simp only [map_pow,map_mul,norm_pow,norm_mul,mul_pow] at heq
  have hs := squarefreeLabel_active_bound p hp B (fun i => v₁ i+v₂ i) ε₁ ε₂
  have hmul := mul_le_mul (by
    simpa only [map_mul,norm_mul,mul_pow] using hbb) hs (sq_nonneg _) <| sq_nonneg B₀
  change _ ≤ B₀^2*‖eisEmbedding <| ∏ i ∈ cubeActiveSupport B (fun i => v₁ i+v₂ i) ε₁ ε₂,p i‖^2 at hmul
  apply le_div_iff₀ (by
    exact zero_lt_one.trans_le <| element_norm_ge_one _ <| primeProduct_ne_zero p hp B _) |>.mpr
  apply sq_le_sq₀ (mul_nonneg (sq_nonneg _) <| sq_nonneg _)
    (mul_nonneg hB <| norm_nonneg _) |>.mp
  linarith

end SecondPassArithmetic

end OAI
