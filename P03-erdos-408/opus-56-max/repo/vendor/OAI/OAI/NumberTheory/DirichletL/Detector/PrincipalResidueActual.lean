module

public import OAI.NumberTheory.DirichletL.Detector.PrincipalNormalizer
public import OAI.NumberTheory.DirichletL.Detector.FiniteProductBounds

@[expose] public noncomputable section

namespace OAI

open Complex MeasureTheory

namespace SevenEighths.ProbePrincipalResidueActual

open HeckeFamily PrincipalMellinResidues PrincipalSignalComparison ProbeFiniteProductBounds ProbeEuler HeckeSignal ProbePhysical CompletedGauss

variable {κ : Type*}

def residueWeights (W : κ → ℝ → ℝ) (scale : κ → ℝ)
    (j) (p : PrimeIdeal)  :=
  W j (Ideal.absNorm p.val /scale j) * Ideal.absNorm p.val ^(-(5/6 : ℝ))

theorem normalized_actual_window_residue
    (E : Finset (Ideal HeckeFamily.O)) (hE : SourceExclusions E) (η)
    {a } (ha : 7/8<a) (ha2 : a≤2) (hβ : HeckeZeroSupremum.beta<a) (S) :
    letI : NeZero (∏p∈E,p) := ⟨fixedPrimeProduct_ne_zero E hE.prime⟩
    ∃D : ℝ, 0≤D ∧ ∀ (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ),
      0<a0 → 0<a1 → Function.support W0⊆Set.Icc a0 b0 →
      Function.support W1⊆Set.Icc a1 b1 →
      (∀y,(W0 y).im=0) → (∀y,(W1 y).im=0) →
      (∀y,0≤(W0 y).re) → (∀y,0≤(W1 y).re) → W0≠0 → W1≠0 →
      ∀ (T : κ → Finset PrimeIdeal) (W : κ → ℝ → ℝ) (scale : κ → ℝ) (P Y Z : ℝ),
      480≤P → 1440*P^(-(7/8 : ℝ))≤1 →
      (∀j∈S,∀p∈T j,0≤W j ((Ideal.absNorm p.val : ℝ)/scale j)) →
      (∀j∈S,∀p∈T j,P≤ Ideal.absNorm p.val) →
      (∀j∈S,∀p∈T j,IsCoprime p.val η.modulus) →
      (∀j∈S,0<slotMass T (residueWeights W scale) j) → 1≤Z →
      let B := windowMultiplier η S T (fun j t => (W j t)) scale
      let normer := sourceResidueConstant W0 W1 (∏p∈E,p) *
        Probe.principalScalar S Z (1/6) (slotMass T (residueWeights W scale))
      normer≠0 ∧
      Integrable (fun t : ℝ => fixedPrincipalResidue (∏p∈E,p)^2/6 *
        sourceMultiplier W0 W1 (Z^(17/48 : ℝ)) Y Z (η.excludePrimes E hE.prime)
          (a +t*I) (globalClosedCorrection η E (a +t*I))
          (B (a +t*I)) 1 (1/6)) ∧
      ‖sourceResidueIntegral W0 W1 (∏p∈E,p) (η.excludePrimes E hE.prime)
          a (Z^(17/48 : ℝ)) Y Z (globalClosedCorrection η E) B / normer -
          signal (η.excludePrimes E hE.prime) (sourceCorrection η E) (-11/16) Z‖ ≤
        D*Z^(a-11/16)*P^(-(7/8 : ℝ)) := by
  dsimp only
  let : NeZero (∏p∈E,p) := ⟨fixedPrimeProduct_ne_zero E hE.prime⟩
  obtain ⟨D,hD,hbound⟩ := exists_normalized_actual_source_bound E hE η ha ha2 hβ S
  refine ⟨D,hD,?_⟩
  intro W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hr0 hr1 hp0 hp1 hn0 hn1
    T W scale P Y Z hP hsmall hW hnorm hcop hmass hZ
  refine hbound W0 W1 T _ P Y Z
    _
    hP hsmall ?_ hnorm hcop hmass hZ ?_ ?_
  · intro j hj p hp
    exact mul_nonneg (hW j hj p hp) (Real.rpow_nonneg (by positivity) _)
  · exact ProbePrincipalNormalizer.sourceResidueConstant_ne_zero (∏p∈E,p)
      W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hr0 hr1 hp0 hp1 hn0 hn1
  · intro t
    exact show windowMultiplier η S T (fun j t => (W j t : ℂ)) scale (↑a + ↑t * Complex.I) 1 (1/6) = ∏ j ∈ S, ∑ P ∈ T j, ((W j ((Ideal.absNorm P.val : ℝ)/scale j) * (Ideal.absNorm P.val : ℝ)^(-(5/6 : ℝ)) : ℝ) : ℂ) * PrincipalSlotEstimate.principalSlot (Ideal.absNorm P.val) (actualAPhase η (primaryGenerator P.val)) (idealCoeff η P.val) (↑a + ↑t * Complex.I) by
                unfold windowMultiplier slotMultiplier
                apply Finset.prod_congr rfl
                intro j hj
                apply Finset.sum_congr rfl
                intro P hp
                rw [local_eq_regionSlot,PrincipalSlotEstimate.region_slot_at_residue]
                rw [Complex.ofReal_mul,Complex.ofReal_cpow (show 0 < (Ideal.absNorm P.val : ℝ) by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr P.property.ne_zero)).le]
                norm_num
                ring_nf
