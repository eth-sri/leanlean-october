module

public import NearlyMinimax.Model

@[expose] public section

/-! Three disjoint sample blocks from arbitrary sample sizes and pair fluctuation scale. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false

def threeBlockSize (n : ℕ) : ℕ := n / 3

theorem threeBlockSize_two_le {n : ℕ} (hn : 6 ≤ n) : 2 ≤ threeBlockSize n := by
  unfold threeBlockSize; omega

theorem threeBlockSize_fraction {n : ℕ} (hn : 6 ≤ n) : (1 / 4 : ℝ) * n ≤ threeBlockSize n := by
  have h : (n : ℝ) ≤ 4 * (threeBlockSize n : ℝ) := by exact_mod_cast (show n ≤ 4 * threeBlockSize n by unfold threeBlockSize; omega)
  linarith

def sampleBlockSplitEquiv (d a b c : ℕ) :
    (Fin (a + b + c) → Observation d) ≃ᵐ
      (((Fin a → Observation d) × (Fin b → Observation d)) × (Fin c → Observation d)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : (Fin a ⊕ Fin b) ⊕ Fin c => Observation d)
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin c))).trans finSumFinEquiv).symm).trans
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin a ⊕ Fin b) ⊕ Fin c => Observation d)).trans
  (MeasurableEquiv.prodCongr
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => Observation d))
    (MeasurableEquiv.refl (Fin c → Observation d))))

def initialSampleSplitEquiv (d m r : ℕ) :
    (Fin (m + r) → Observation d) ≃ᵐ ((Fin m → Observation d) × (Fin r → Observation d)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin r => Observation d)
    (finSumFinEquiv : (Fin m ⊕ Fin r) ≃ Fin (m + r)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin r => Observation d))

def threeBlockEstimator {d n : ℕ}
    (T : (((Fin (threeBlockSize n) → Observation d) × (Fin (threeBlockSize n) → Observation d)) ×
      (Fin (threeBlockSize n) → Observation d)) → ℝ) (hmT : Measurable T) : Estimator d n := by
  have htot : n = threeBlockSize n + threeBlockSize n + threeBlockSize n + (n - (threeBlockSize n + threeBlockSize n + threeBlockSize n)) := by
    unfold threeBlockSize; omega
  exact htot.symm ▸ ⟨fun z => T (sampleBlockSplitEquiv d _ _ _ (initialSampleSplitEquiv d _ _ z).1),
    hmT.comp ((sampleBlockSplitEquiv d _ _ _).measurable.comp (measurable_fst.comp (initialSampleSplitEquiv d _ _).measurable))⟩

theorem threeBlockEstimator_risk_eq {d n : ℕ} (C : ModelConstants d)
    (θ : RegressionParameter d) (hθ : Admissible C θ)
    (T : (((Fin (threeBlockSize n) → Observation d) × (Fin (threeBlockSize n) → Observation d)) ×
      (Fin (threeBlockSize n) → Observation d)) → ℝ) (hmT : Measurable T) :
    meanSquaredRisk (threeBlockEstimator T hmT) θ =
      ∫⁻ z, ENNReal.ofReal ((T z - θ.variance) ^ 2)
        ∂((sampleLaw θ (threeBlockSize n)).prod (sampleLaw θ (threeBlockSize n))).prod (sampleLaw θ (threeBlockSize n)) := by
  let a := threeBlockSize n; let r := n - (a + a + a)
  have htot : n = a + a + a + r := by dsimp [a, r, threeBlockSize]; omega
  have hmp : ∀ {m : ℕ} (h : m = a + a + a + r),
      meanSquaredRisk (h.symm ▸ (⟨fun z => T (sampleBlockSplitEquiv d a a a (initialSampleSplitEquiv d (a + a + a) r z).1),
        hmT.comp ((sampleBlockSplitEquiv d a a a).measurable.comp (measurable_fst.comp (initialSampleSplitEquiv d (a + a + a) r).measurable))⟩ : Estimator d (a + a + a + r))) θ =
      ∫⁻ z, ENNReal.ofReal ((T z - θ.variance) ^ 2) ∂((sampleLaw θ a).prod (sampleLaw θ a)).prod (sampleLaw θ a) := by
    rintro _ rfl
    have := observationLaw_isProbability C θ hθ
    have := sampleLaw_isProbability C θ hθ a; have := sampleLaw_isProbability C θ hθ (a + a + a); have := sampleLaw_isProbability C θ hθ r
    have hs1 := ((measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin a => observationLaw θ)).prod (MeasurePreserving.id (sampleLaw θ a))).comp
      ((measurePreserving_sumPiEquivProdPi (fun _ : (Fin a ⊕ Fin a) ⊕ Fin a => observationLaw θ)).comp
        (measurePreserving_piCongrLeft (fun _ : (Fin a ⊕ Fin a) ⊕ Fin a => observationLaw θ)
          ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin a))).trans finSumFinEquiv).symm))
    have hs2 := (measurePreserving_fst (μ := sampleLaw θ (a + a + a)) (ν := sampleLaw θ r)).comp
      ((measurePreserving_sumPiEquivProdPi (fun _ : Fin (a + a + a) ⊕ Fin r => observationLaw θ)).comp
        (measurePreserving_piCongrLeft (fun _ : Fin (a + a + a) ⊕ Fin r => observationLaw θ)
          (finSumFinEquiv : (Fin (a + a + a) ⊕ Fin r) ≃ Fin (a + a + a + r)).symm))
    exact (hs1.comp hs2).lintegral_comp ((hmT.sub measurable_const).pow_const 2).ennreal_ofReal
  exact hmp htot

def pairFluctuationScale {d : ℕ} (n k : ℕ) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ + Real.sqrt ((k : ℝ) ^ d) / (n : ℝ)

theorem pairFluctuationScale_nonneg {d : ℕ} (n k : ℕ) :
    0 ≤ pairFluctuationScale (d := d) n k := by unfold pairFluctuationScale; positivity

end NearlyMinimax
