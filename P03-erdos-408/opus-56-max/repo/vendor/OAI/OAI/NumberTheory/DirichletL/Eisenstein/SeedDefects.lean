module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.DualMiddleExpansion
public import OAI.NumberTheory.DirichletL.Eisenstein.SmoothCuspCutoffs

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped SchwartzMap Classical ContDiff

namespace CubicEisenstein

variable (a b : ℝ) (s : ℂ)

section
variable (p : SpatialCoordinates)

def smoothCuspSeedField  :=
  if hp : 0<p 2 then smoothCuspSeed a b s
    (upperPoint (p 0 + p 1 *Complex.I) (p 2) hp) else 0

def smoothCuspSeedDefectField  :=
  if hp : 0<p 2 then smoothCuspSeedDefect a b s
    (upperPoint (p 0 + p 1 *Complex.I) (p 2) hp) else 0

end

variable (ha : 1<a) (hab : a<b) (p : SpatialCoordinates) (hp : 0<p 2)
include ha hab hp

lemma smoothCuspSeedField_eq :
    smoothCuspSeedField a b s p=heightPoincareField (cuspSeedProfile a b s) p := by
  rw [smoothCuspSeedField,dite_eq_left hp, show smoothCuspSeed a b s (upperPoint ((p 0:ℂ)+(p 1:ℂ)*Complex.I) (p 2) hp)= heightPoincareField (cuspSeedProfile a b s) p from (heightPoincareField_eq_cuspCorrection _
      (fun v hv => cuspSeedProfile_zero a b s v hab (hv.trans ha.le)) p hp).symm]

lemma actual_smoothCuspSeed_contDiffAt : ContDiffAt ℝ ∞ (smoothCuspSeedField a b s) p := (show ContDiffAt ℝ ∞ (heightPoincareField (cuspSeedProfile a b s)) p by grind [heightPoincareField_contDiffAt, cuspSeedProfile_zero, cuspSeedProfile_contDiffAt]).congr_of_eventuallyEq (by
      filter_upwards [(continuous_apply 2).continuousAt.eventually_const_lt hp] with q hq
      exact smoothCuspSeedField_eq a b s ha hab q hq)

end CubicEisenstein

namespace CanonicalQuadraticSieve

section

open ConcretePrimeRowBridge EisensteinSchwartzPoisson CompletedGauss TruncatedPrincipalPoisson IdealMobiusDivisorSum

def sectorBadIdeal (E : fixedBadPrimes.powerset)  := ∏ P ∈ E.val, P

section
variable (I : Ideal O) (hI : Squarefree I) (E : fixedBadPrimes.powerset) (hE : badPrimeSector I = E)
include I hI hE

theorem sector_bad_good_product :
    sectorBadIdeal E * goodSquarefreePart I = I := by
  simpa only [show badPrimeSupport I = E.val from congrArg Subtype.val hE, sectorBadIdeal] using squarefree_bad_good_product I hI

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

def unrestrictedPairTerm (i) (j) (k)  :=
  if IsCoprime (left j) (right k) then
    star (a j) * b k * unrestrictedPairCharacter (left j) (right k) (rows i) else 0

omit [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem unrestrictedPairTerm_sector
    (hrows : ∀ i, Squarefree (rows i)) (hleft : ∀ j, Admissible (left j)) (hright : ∀ k, Admissible (right k))
    (hray : ∀ j k, columnRay (left j) = columnRay (right k))
    (E) (hE : ∀ i, badPrimeSector (rows i) = E) (i) (j) (k) :
    unrestrictedPairTerm rows left right a b i j k =
      originalTerm (fun i => goodSquarefreePart (rows i)) left right
        (fun j => a j * quadraticRow (left j) (idealGenerator (sectorBadIdeal E)))
        (fun k => b k * quadraticRow (right k) (idealGenerator (sectorBadIdeal E))) 1 1 i j k := by
  classical
  by_cases hc : IsCoprime (left j) (right k)
  · simp only [unrestrictedPairTerm, originalTerm, hc, ite_true, one_dvd]
    rw [unrestrictedPairCharacter_squarefree_bad_split (left j) (right k) (rows i)
          (hleft j) (hright k) (hray j k) (hrows i), show badPrimeSupport (rows i) = E.val from congrArg Subtype.val (hE i)]
    simp only [sectorBadIdeal, unrestrictedPairCharacter, star_mul,
      canonical_quadraticRow_star _ (hleft j)]
    ring
  · simp only [unrestrictedPairTerm, originalTerm, hc, ite_false]

end

def unrestrictedDualTruncatedMiddle (W : 𝓢(ℝ, ℂ))
    (rows) (left) (right)
    (a : n → ℂ) (b : p → ℂ) (M F) (Y Z : m → ℝ) (lengthScale)  :=
  ∑ i, ∑ j, ∑ k, unrestrictedPairTerm rows left right a b i j k *
    ((M / (Real.sqrt (Ideal.absNorm (left j) * Ideal.absNorm (right k)) * F) : ℝ) *
      middleTruncation (fun P : primePool {left j * right k} => P.val) Finset.univ W
        (Real.sqrt (F * Ideal.absNorm (left j) * Ideal.absNorm (right k) /
          (M * Ideal.absNorm (rows i)))) (Y i) (Z i) lengthScale)

end

section

open ConcretePrimeRowBridge EisensteinSchwartzPoisson CompletedGauss

lemma divisorEnergyFactor_mono_coefficients {n p } [Fintype n] [Fintype p]
    (ε : ℝ) (hε : 0 < ε) (N) (a a' : n → ℂ) (b b' : p → ℂ)
    (ha : ∀ j, ‖a' j‖ ≤ ‖a j‖) (hb : ∀ k, ‖b' k‖ ≤ ‖b k‖) :
    divisorEnergyFactor ε hε N a' b' ≤ divisorEnergyFactor ε hε N a b := by
  have hA : ∑ j, ‖a' j‖ ^ 2 ≤ ∑ j, ‖a j‖ ^ 2 :=
    Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (ha j) _)
  have hB : ∑ k, ‖b' k‖ ^ 2 ≤ ∑ k, ‖b k‖ ^ 2 :=
    Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hb k) _)
  have hs := (IdealCoprimeSieveOperator.supportConstant_pos ε hε).le
  have hd := (DivisorBlockCauchy.divisorConstant_pos ε hε).le
  unfold divisorEnergyFactor
  gcongr

lemma dual_bad_sector_scale (M F B Q U α : ℝ)
    (hM : 0 < M) (hF : 0 < F) (hB : 0 ≤ B) (hQ : 1 ≤ Q)
    (hU : 0 ≤ U) (hα : 1 / 2 ≤ α) :
    1 / Q * (M * Q / F + 2 * U * Real.sqrt (M * Q / F) * (B / Q) ^ (α - 1 / 2)) ≤
      M / F + 2 * U * Real.sqrt (M / F) * B ^ (α - 1 / 2) := by
  have hpow : (B / Q) ^ (α - 1 / 2) ≤ B ^ (α - 1 / 2) :=
    Real.rpow_le_rpow (by positivity) (div_le_self hB hQ) (by linarith)
  have hs : 1 / Q * Real.sqrt (M * Q / F) ≤ Real.sqrt (M / F) := by
    rw [show M * Q / F = M / F * Q by ring, Real.sqrt_mul (by positivity)]
    calc
      _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (Real.sqrt_le_self_iff.mpr (Or.inr hQ))) (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  calc
    _ = M / F + 2 * U * (1 / Q * Real.sqrt (M * Q / F)) * (B / Q) ^ (α - 1 / 2) := by
      field_simp

    _ ≤ _ := by gcongr

section
variable {n p : Type} [Fintype n] [Fintype p] {α : ℝ} (hexp : HasSieveExponent α) (deltaLoss : ℝ) (hδ : 0 < deltaLoss) (ε : ℝ) (hε : 0 < ε) (B N M F U : ℝ) (a : n → ℂ) (b : p → ℂ) (W : 𝓢(ℝ, ℂ))

def dualMiddleMajorant  :=
  (columnDyadicLength N + 1 : ℕ) ^ 2 *
    (2 * nonzeroLatticeEnvelopeConstant * dualMiddleDecayConstant W *
      divisorEnergyFactor ε hε N a b * (divisorExponentConstant hexp deltaLoss hδ * (B * N) ^ deltaLoss) *
        (M / F + 2 * U * Real.sqrt (M / F) * B ^ (α - 1 / 2)))

lemma dualMiddleMajorant_nonneg
    (hB : 0 ≤ B) (hN : 0 ≤ N) (hM : 0 ≤ M) (hF : 0 ≤ F) (hU : 0 ≤ U) :
    0 ≤ dualMiddleMajorant hexp deltaLoss hδ ε hε B N M F U a b W := by
  have hc := nonzeroLatticeEnvelopeConstant_nonneg
  have hW := dualMiddleDecayConstant_nonneg W
  have he := divisorEnergyFactor_nonneg ε hε N a b
  have hd := (divisorExponentConstant_pos hexp deltaLoss hδ).le
  unfold dualMiddleMajorant
  positivity

end

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

theorem HasSieveExponent.dual_truncated_middle_sector {α } (hexp : HasSieveExponent α)
    (hα : 1 / 2 ≤ α) (deltaLoss : ℝ) (hδ : 0 < deltaLoss) (ε : ℝ) (hε : 0 < ε)
    (B N M F U : ℝ) (hB : 1 ≤ B) (hN : 1 ≤ N) (hM : 0 < M) (hF : 0 < F) (hU : 0 ≤ U)
    (rows : m → Ideal O) (left) (right)
    (hr : Function.Injective rows) (hl : Function.Injective left) (hri : Function.Injective right)
    (hrows : ∀ i, Squarefree (rows i) ∧ B / 2 ≤ Ideal.absNorm (rows i) ∧ Ideal.absNorm (rows i) ≤ B)
    (a : n → ℂ) (b : p → ℂ) (W : 𝓢(ℝ, ℂ)) (Y Z) (lengthScale : ℝ)
    (hleft : ∀ j, Admissible (left j) ∧ N / 2 ≤ Ideal.absNorm (left j) ∧ Ideal.absNorm (left j) ≤ N)
    (hright : ∀ k, Admissible (right k) ∧ N / 2 ≤ Ideal.absNorm (right k) ∧ Ideal.absNorm (right k) ≤ N)
    (hray : ∀ j k, columnRay (left j) = columnRay (right k))
    (hZ : ∀ i, Z i ≤ U * (N * Real.sqrt (F / (M * Ideal.absNorm (rows i)))))
    (E) (hE : ∀ i, badPrimeSector (rows i) = E) :
    ‖unrestrictedDualTruncatedMiddle W rows left right a b M F Y Z lengthScale‖ ≤
      dualMiddleMajorant hexp deltaLoss hδ ε hε B N M F U a b W := by
  classical
  cases isEmpty_or_nonempty m with
  | inl hempty =>
    let := hempty
    simp only [unrestrictedDualTruncatedMiddle, Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
    grind [dualMiddleMajorant_nonneg]
  | inr hnonempty =>
    let := hnonempty
    let i₀ : m := Classical.choice hnonempty
    let Q : ℝ := Ideal.absNorm (sectorBadIdeal E)
    let good := fun i => goodSquarefreePart (rows i)
    let a' := fun j => a j * quadraticRow (left j) (idealGenerator (sectorBadIdeal E))
    let b' := fun k => b k * quadraticRow (right k) (idealGenerator (sectorBadIdeal E))
    have hQnz := sectorBadIdeal_ne_zero_of_row (rows i₀) (hrows i₀).1 E (hE i₀)
    have hQ : 1 ≤ Q := by
      dsimp only [Q]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hQnz (Ideal.absNorm_eq_zero_iff.mp h))
    have hQp : 0 < Q := by linarith
    have hn (i : m) : (Ideal.absNorm (rows i) : ℝ) = Q * (Ideal.absNorm (good i) : ℝ) := by
      simpa only [map_mul, Nat.cast_mul] using (congrArg (fun I : Ideal O => (Ideal.absNorm I : ℝ))
            (sector_bad_good_product (rows i) (hrows i).1 E (hE i))).symm
    have hgr : Function.Injective good := by
      intro i k h
      exact hr (goodSquarefreePart_injective_on_sector _ _ (hrows i).1 (hrows k).1
        ((hE i).trans (hE k).symm) h)
    have hg (i : m) : Admissible (good i) ∧ B / Q / 2 ≤ (Ideal.absNorm (good i) : ℝ) ∧
        (Ideal.absNorm (good i) : ℝ) ≤ B / Q := by
      refine ⟨goodSquarefreePart_admissible _, ?_, ?_⟩
      · rw [show B / Q / 2 = B / 2 / Q by ring]
        apply (div_le_iff₀ hQp).2
        grind
      · exact (le_div_iff₀ hQp).2 (by grind)
    have hZa (i : m) : Z i ≤ U * (N * Real.sqrt (F / (M * Q * (Ideal.absNorm (good i) : ℝ)))) := by
      simpa only [hn i, mul_assoc] using hZ i
    have hbnd := hexp.dual_truncated_middle deltaLoss hδ ε hε (B / Q) N (M * Q) F U (by
        exact (show 1 ≤ (Ideal.absNorm (good i₀) : ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => (hg i₀).1.1 (Ideal.absNorm_eq_zero_iff.mp h))).trans (hg i₀).2.2) hN
      (by positivity) hF hU good left right hgr hl hri hg a' b' W Y Z lengthScale hleft hright hZa
    change ‖dualTruncatedMiddle W good left right a' b' (M * Q) F Y Z lengthScale‖ ≤
      dualMiddleMajorant hexp deltaLoss hδ ε hε (B / Q) N (M * Q) F U a' b' W at hbnd
    have htr := show unrestrictedDualTruncatedMiddle W rows left right a b M F Y Z lengthScale = ((1 / (Ideal.absNorm (sectorBadIdeal E) : ℝ) : ℝ) : ℂ) * dualTruncatedMiddle W (fun i => goodSquarefreePart (rows i)) left right (fun j => a j * quadraticRow (left j) (idealGenerator (sectorBadIdeal E))) (fun k => b k * quadraticRow (right k) (idealGenerator (sectorBadIdeal E))) (M * (Ideal.absNorm (sectorBadIdeal E) : ℝ)) F Y Z lengthScale by
        have hrows := (fun i => (hrows i).1)
        classical
        have hQn : (Ideal.absNorm (sectorBadIdeal E) : ℝ) ≠ 0 := by
          exact_mod_cast show Ideal.absNorm (sectorBadIdeal E) ≠ 0 from fun h => hQnz (Ideal.absNorm_eq_zero_iff.mp h)
        unfold unrestrictedDualTruncatedMiddle dualTruncatedMiddle
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro k hk
        rw [unrestrictedPairTerm_sector rows left right a b hrows (fun j => (hleft j).1) (fun k => (hright k).1) hray E hE i j k, show (Ideal.absNorm (rows i) : ℝ) = (Ideal.absNorm (sectorBadIdeal E) : ℝ) * (Ideal.absNorm (goodSquarefreePart (rows i)) : ℝ) by
            calc
              (Ideal.absNorm (rows i) : ℝ) =
                  _ :=
                congrArg (fun I => (Ideal.absNorm I : ℝ))
                  (sector_bad_good_product _ (hrows i) E (hE i)).symm
              _ = _ := by simp, show F * Ideal.absNorm (left j) * Ideal.absNorm (right k) / (M * ((Ideal.absNorm (sectorBadIdeal E) : ℝ) * Ideal.absNorm (goodSquarefreePart (rows i)))) = F * Ideal.absNorm (left j) * Ideal.absNorm (right k) / (M * (Ideal.absNorm (sectorBadIdeal E) : ℝ) * Ideal.absNorm (goodSquarefreePart (rows i))) by ring, show M / (Real.sqrt (Ideal.absNorm (left j) * Ideal.absNorm (right k)) * F) = 1 / (Ideal.absNorm (sectorBadIdeal E) : ℝ) * (M * (Ideal.absNorm (sectorBadIdeal E) : ℝ) / (Real.sqrt (Ideal.absNorm (left j) * Ideal.absNorm (right k)) * F)) by grind, Complex.ofReal_mul]
        ring
    change unrestrictedDualTruncatedMiddle W rows left right a b M F Y Z lengthScale =
      (1 / Q : ℝ) * dualTruncatedMiddle W good left right a' b' (M * Q) F Y Z lengthScale at htr
    rw [htr, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left hbnd (by positivity)).trans
    have hae (j : n) : ‖a' j‖ ≤ ‖a j‖ := by
      dsimp only [a']; rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (quadraticRow_norm_le_one _ _)
    have hbe (k : p) : ‖b' k‖ ≤ ‖b k‖ := by
      dsimp only [b']; rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (quadraticRow_norm_le_one _ _)
    have he := divisorEnergyFactor_mono_coefficients ε hε N a a' b b' hae hbe
    have hp : (B / Q * N) ^ deltaLoss ≤ (B * N) ^ deltaLoss := by
      apply Real.rpow_le_rpow (by positivity) _ hδ.le
      exact mul_le_mul_of_nonneg_right (div_le_self (by linarith) hQ) (by linarith)
    have hs := dual_bad_sector_scale M F B Q U α hM hF (by linarith) hQ hU hα
    have hc := nonzeroLatticeEnvelopeConstant_nonneg
    have hW := dualMiddleDecayConstant_nonneg W
    have heb := divisorEnergyFactor_nonneg ε hε N a b
    have hd := (divisorExponentConstant_pos hexp deltaLoss hδ).le
    unfold dualMiddleMajorant
    calc
      _ = (columnDyadicLength N + 1 : ℕ) ^ 2 *
        (2 * nonzeroLatticeEnvelopeConstant * dualMiddleDecayConstant W *
          divisorEnergyFactor ε hε N a' b' * (divisorExponentConstant hexp deltaLoss hδ * (B / Q * N) ^ deltaLoss) *
            (1 / Q * (M * Q / F + 2 * U * Real.sqrt (M * Q / F) * (B / Q) ^ (α - 1 / 2)))) := by ring
      _ ≤ _ := by gcongr

end

open ConcretePrimeRowBridge EisensteinSchwartzPoisson CompletedGauss

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

theorem HasSieveExponent.unrestricted_dual_truncated_middle {α } (hexp : HasSieveExponent α)
    (hα : 1 / 2 ≤ α) (deltaLoss : ℝ) (hδ : 0 < deltaLoss) (ε : ℝ) (hε : 0 < ε)
    (B N M F U : ℝ) (hB : 1 ≤ B) (hN : 1 ≤ N) (hM : 0 < M) (hF : 0 < F) (hU : 0 ≤ U)
    (rows : m → Ideal O) (left) (right)
    (hr : Function.Injective rows) (hl : Function.Injective left) (hri : Function.Injective right)
    (hrows : ∀ i, Squarefree (rows i) ∧ B / 2 ≤ Ideal.absNorm (rows i) ∧ Ideal.absNorm (rows i) ≤ B)
    (a : n → ℂ) (b : p → ℂ) (W : 𝓢(ℝ, ℂ)) (Y Z) (lengthScale)
    (hleft : ∀ j, Admissible (left j) ∧ N / 2 ≤ Ideal.absNorm (left j) ∧ Ideal.absNorm (left j) ≤ N)
    (hright : ∀ k, Admissible (right k) ∧ N / 2 ≤ Ideal.absNorm (right k) ∧ Ideal.absNorm (right k) ≤ N)
    (hray : ∀ j k, columnRay (left j) = columnRay (right k))
    (hZ : ∀ i, Z i ≤ U * (N * Real.sqrt (F / (M * Ideal.absNorm (rows i))))) :
    ‖unrestrictedDualTruncatedMiddle W rows left right a b M F Y Z lengthScale‖ ≤
      4 * dualMiddleMajorant hexp deltaLoss hδ ε hε B N M F U a b W := by
  classical
  let σ := fun i => badPrimeSector (rows i)
  have hb (E : fixedBadPrimes.powerset) :
      ‖unrestrictedDualTruncatedMiddle W (fun i : {i // σ i = E} => rows i.val)
          left right a b M F (fun i => Y i.val) (fun i => Z i.val) lengthScale‖ ≤
        dualMiddleMajorant hexp deltaLoss hδ ε hε B N M F U a b W := by
    apply hexp.dual_truncated_middle_sector hα deltaLoss hδ ε hε B N M F U hB hN hM hF hU
      (fun i : {i // σ i = E} => rows i.val) left right
      (fun i k h => Subtype.ext (hr h)) hl hri (fun i => hrows i.val) a b W
      (fun i => Y i.val) (fun i => Z i.val) lengthScale hleft hright hray (fun i => hZ i.val) E
    grind
  rw [show unrestrictedDualTruncatedMiddle W rows left right a b M F Y Z lengthScale = ∑ E : fixedBadPrimes.powerset, unrestrictedDualTruncatedMiddle W (fun i : {i // σ i = E} => rows i.val) left right a b M F (fun i => Y i.val) (fun i => Z i.val) lengthScale by
      unfold unrestrictedDualTruncatedMiddle
      exact (Fintype.sum_fiberwise σ _).symm]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ :=
      Finset.sum_le_sum (fun E _ => hb E)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe,
        fixedBadPrimes_powerset_card]
      norm_num

end CanonicalQuadraticSieve

namespace SecondPassArithmetic

open FirstPassCubeLabels (primeProduct primeProductNorm squarefreeLabel jLabel b0Label bit parity cubeActiveSupport)

open ConcreteTraceCRT (eisEmbedding)

lemma element_norm_le_of_dvd {a b : O} (hb : b ≠ 0) (h : a ∣ b) :
    ‖eisEmbedding a‖^2 ≤ ‖eisEmbedding b‖^2 := by
  obtain ⟨c,rfl⟩ := h
  rw [map_mul, norm_mul, mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) (element_norm_ge_one c (by grind))

variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]

variable (B : Finset ι)

section
variable (v : ι → ℕ)

include hp in
omit [DecidableEq ι] [∀ i, (span {p i}).IsMaximal] in
lemma primeProduct_ne_zero : primeProduct p B v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _hi => pow_ne_zero _ (hp i))

include hp in
omit [∀ i, (span {p i}).IsMaximal] in
lemma squarefreeLabel_active_bound (ε₁ ε₂) :
    ‖eisEmbedding (squarefreeLabel p B v)‖^2 ≤ primeProductNorm p (cubeActiveSupport B v ε₁ ε₂) := by
  let S := B.filter (fun i => parity (v i))
  rw [show squarefreeLabel p B v = ∏ i ∈ S, p i by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro i hi
      cases hb : parity (v i) <;> simp [bit,hb]]
  exact primeProductNorm_mono p hp (by
      intro i hi
      obtain ⟨hi,hpi⟩ := Finset.mem_filter.mp hi
      apply Finset.mem_filter.mpr
      refine ⟨hi,?_⟩
      rw [hpi]
      cases h1 : ε₁ i <;> cases h2 : ε₂ i <;> decide)

end

variable (v₁ v₂ : ι → ℕ) (ε₁ ε₂ : ι → Bool) (hv : ∀ i ∈ B, 0 < v₁ i+v₂ i)
include hv

omit [DecidableEq ι] [∀ i, (span {p i}).IsMaximal] in
lemma jLabel_dvd_cube_product :
    jLabel p B (fun i => v₁ i+v₂ i) ε₁ ε₂ ∣ primeProduct p B v₁ * primeProduct p B v₂ := by
  rw [← primeProduct_add]
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  apply pow_dvd_pow
  dsimp only
  unfold bit
  grind

include hp in

omit [∀ i, (span {p i}).IsMaximal] in
theorem cube_label_norm_bounds (B₀) (hB : 0 ≤ B₀)
    (hb₁ : ‖eisEmbedding (primeProduct p B v₁)‖^2 ≤ B₀)
    (hb₂ : ‖eisEmbedding (primeProduct p B v₂)‖^2 ≤ B₀) :
    let v := fun i => v₁ i+v₂ i
    ‖eisEmbedding (jLabel p B v ε₁ ε₂)‖^2 ≤ B₀^2 ∧
    ‖eisEmbedding (b0Label p B v ε₁ ε₂)‖^2 ≤ B₀ ∧
    ‖eisEmbedding (b0Label p B v ε₁ ε₂)‖^2 ≤
      B₀*‖eisEmbedding (∏ i ∈ cubeActiveSupport B v ε₁ ε₂,p i)‖ /
        ‖eisEmbedding (jLabel p B v ε₁ ε₂)‖^2 := by
  dsimp only
  have hbb : ‖eisEmbedding (primeProduct p B v₁ * primeProduct p B v₂)‖^2 ≤ B₀^2 := by
    rw [map_mul,norm_mul,mul_pow]
    simpa only [pow_two] using mul_le_mul hb₁ hb₂ (sq_nonneg _) hB
  have hbb0 := mul_ne_zero (primeProduct_ne_zero p hp B v₁) (primeProduct_ne_zero p hp B v₂)
  have hb0sq := (element_norm_le_of_dvd hbb0 (show b0Label p B (fun i => v₁ i+v₂ i) ε₁ ε₂ ^ 2 ∣ primeProduct p B v₁ * primeProduct p B v₂ by
      rw [FirstPassCubeLabels.cube_pair_product_decomposition p B v₁ v₂ ε₁ ε₂ hv]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).trans hbb
  simp only [map_pow,norm_pow] at hb0sq
  refine ⟨(element_norm_le_of_dvd hbb0 (jLabel_dvd_cube_product p B v₁ v₂ ε₁ ε₂ hv)).trans hbb,by nlinarith,?_⟩
  have heq := congrArg (fun a => ‖eisEmbedding a‖^2) (show (b0Label p B (fun i => v₁ i+v₂ i) ε₁ ε₂ * jLabel p B (fun i => v₁ i+v₂ i) ε₁ ε₂)^2 = primeProduct p B v₁ * primeProduct p B v₂ * squarefreeLabel p B (fun i => v₁ i+v₂ i) by
      rw [FirstPassCubeLabels.jLabel_eq_squarefree_mul_j2,
        FirstPassCubeLabels.cube_pair_product_decomposition p B v₁ v₂ ε₁ ε₂ hv]
      ring)
  simp only [map_pow,map_mul,norm_pow,norm_mul,mul_pow] at heq
  have hmul := mul_le_mul (show ‖eisEmbedding (primeProduct p B v₁)‖^2 * ‖eisEmbedding (primeProduct p B v₂)‖^2 ≤ B₀^2 by nlinarith) (squarefreeLabel_active_bound p hp B (fun i => v₁ i+v₂ i) ε₁ ε₂) (sq_nonneg _) (sq_nonneg B₀)
  change _ ≤ B₀^2*‖eisEmbedding (∏ i ∈ cubeActiveSupport B (fun i => v₁ i+v₂ i) ε₁ ε₂,p i)‖^2 at hmul
  apply (le_div_iff₀ (by exact zero_lt_one.trans_le (element_norm_ge_one _ (primeProduct_ne_zero p hp B _)))).mpr
  apply (sq_le_sq₀ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg hB (norm_nonneg _))).mp
  linarith
