module

public import OAI.NumberTheory.DirichletL.Descent.ReopenedIntegralEnergy

public section

namespace OAI.SevenEighths.InverseMoment

open MeasureTheory ActualEisensteinCubic CanonicalRowCompletion ConcretePrimeRowBridge CanonicalQuadraticSieve FirstPassCubeLabels CanonicalCubeSeparation JointLogSeparation

open scoped SchwartzMap ContDiff

local notation "O" => ActualEisensteinCubic.O

theorem markedReopenedCubeBin_energy
    {σ : Type*} [DecidableEq σ]
    (S : Finset (Ideal O)) (D : ℕ) (hbad : fixedBadPrimes ⊆ S) (hSp : ∀P∈S,Prime P)
    (Q : Finset (primePool (InitialMeanSquare.outsideSquarefreeIdeals S D) →₀ ℕ))
    (labels : Finset (Ideal O)) (Ψ : O →* ℂ) (m : O) (W : ℝ → ℂ)
    (a b : ℝ) (ha : 0 < a) (hb : 0≤b) (hs : Function.support W ⊆ Set.Icc a b)
    (hW : ContDiff ℝ ∞ W) (V : 𝓢(ℝ,ℂ))
    (hV : ∀ u, |u| ≤ columnWindowRadius a b → V u = 1)
    (B ell X H₀ K E : ℝ) (d : ℕ)
    (hB : 0 < B) (hell : 0 < ell) (hX : X = B^3*ell) (hD : b*X≤D) (hK : 0 < K) (hE : 0 ≤ E)
    (hn : ∀ v ∈ Q, B ≤ (Ideal.absNorm (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v) : ℝ))
    (hn' : ∀ v ∈ Q, (Ideal.absNorm (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v) : ℝ) ≤ Real.exp 1*B)
    (slots : Finset σ)
    (lists : σ→Finset (primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)))
    (weights : σ→primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→ℂ) :
    let F := InitialMeanSquare.outsideSquarefreeIdeals S D
    let hF := InitialMeanSquare.outsideSquarefree_admissible S D hbad
    letI : ∀ i : primePool F, (Ideal.span {poolPrimary F i}).IsMaximal :=
      fun i => by rw [poolPrimary_span F hF i]; infer_instance
    let β := fun I v => reopenedCubeCoefficient H₀
      (rowTwist Ψ (m*excludedGenerator S) (idealGenerator I) 1) (cubeIdeal F v)
    let n := fun v => (Ideal.absNorm (cubeIdeal F v) : ℝ)
    (∀ ξ : ℝ, rowFamilyEnergy labels (fun I z =>
      varyingReopenedRow (poolPrimary F) (poolPrimary_ne_zero F hF)
        (poolPrimary_coprime F hF) (poolPrimary_good F hF) Finset.univ Q
        (separatedCubeCoefficient (β I) n B ξ) Ψ m (idealGenerator I)
        (fun v T => primeMark slots lists weights (T∪v.support)*frequencyTwist V ξ (columnLog (poolPrimary F) ell T)) z) K ≤
      E*(1+|ξ|)^(2*d)) →
    rowFamilyEnergy labels (fun I z =>
      markedReopenedCubeBin S D Q Ψ m (idealGenerator I) z W X H₀ slots lists weights) K ≤
      (B^2*ell)⁻¹ * E *
        (∫ ξ : ℝ, ‖reopeningCoefficient W a b ha hs hW ξ‖*(1+|ξ|)^d)^2 := by
  dsimp only
  let F := InitialMeanSquare.outsideSquarefreeIdeals S D
  have hF := InitialMeanSquare.outsideSquarefree_admissible S D hbad
  let : ∀ i : primePool F, (Ideal.span {poolPrimary F i}).IsMaximal :=
    fun i => by rw [poolPrimary_span F hF i]; infer_instance
  let β := fun I v => reopenedCubeCoefficient H₀
    (rowTwist Ψ (m*excludedGenerator S) (idealGenerator I) 1) (cubeIdeal F v)
  let n := fun v => (Ideal.absNorm (cubeIdeal F v) : ℝ)
  intro hbound
  have hrows : (fun I z => markedReopenedCubeBin S D Q Ψ m (idealGenerator I) z W X H₀ slots lists weights) =
      fun I z => ((B*Real.sqrt ell : ℝ) : ℂ)⁻¹ * ∫ ξ : ℝ,
        reopeningCoefficient W a b ha hs hW ξ *
          varyingReopenedRow (poolPrimary F) (poolPrimary_ne_zero F hF)
            (poolPrimary_coprime F hF) (poolPrimary_good F hF) Finset.univ Q
            (separatedCubeCoefficient (β I) n B ξ) Ψ m (idealGenerator I)
            (fun v T => primeMark slots lists weights (T∪v.support)*frequencyTwist V ξ (columnLog (poolPrimary F) ell T)) z := by
    funext I z
    exact markedReopenedCubeBin_separated S D hbad hSp Q Ψ m (idealGenerator I) z W a b ha hb hs hW V hV
      B ell X H₀ hB hell hX hD hn hn' slots lists weights
  rw [hrows]
  have hp := (poolPrimary_ne_zero F hF)
  have hcop := (poolPrimary_coprime F hF)
  have hg := (poolPrimary_good F hF)
  have hφ (I : Ideal O) (z : O) : Integrable (fun ξ => (reopeningCoefficient W a b ha hs hW) ξ *
      varyingReopenedRow (poolPrimary F) hp hcop hg Finset.univ Q (separatedCubeCoefficient (β I) n B ξ)
        Ψ m (idealGenerator I) (fun v T => (fun v T=>primeMark slots lists weights (T∪v.support)) v T*frequencyTwist V ξ (columnLog (poolPrimary F) ell T)) z) :=
    by
        let A : (↥(OAI.ConcretePrimeRowBridge.primePool F) →₀ ℕ) → Finset (↥(OAI.ConcretePrimeRowBridge.primePool F)) → ℂ := fun v T =>
          multiplicityRow (fun i => Ideal.span {(poolPrimary F) i}) hg Finset.univ v z ^ 3 *
            OAI.SecondPassArithmetic.canonicalSourceCoefficient (poolPrimary F) hp hcop hg Ψ m (OAI.ConcretePrimeRowBridge.idealGenerator I) (fun _ => 1) T *
            finiteSquarefreeRow (fun i => Ideal.span {(poolPrimary F) i}) hg T z*(fun v T=>primeMark slots lists weights (T∪v.support)) v T
        convert show Integrable (fun ξ : ℝ => (reopeningCoefficient W a b ha hs hW) ξ * ∑v∈Q,∑j∈Finset.univ.powerset, separatedCubeCoefficient (β I) n B ξ v * A v j * frequencyTwist V ξ (Real.log ((primeProductNorm (poolPrimary F)) j/ell))) by
            convert show Integrable (fun ξ : ℝ => ∑v∈Q,∑j∈Finset.univ.powerset, (β I) v*A v j *((reopeningCoefficient W a b ha hs hW) ξ*cubeFrequencyFactor (Real.log (n v/B)) ξ* frequencyTwist V ξ (Real.log ((primeProductNorm (poolPrimary F)) j/ell)))) by
                apply integrable_finsetSum
                intro v hv
                apply integrable_finsetSum
                intro j hj
                exact (reopening_integrable (reopeningCoefficient W a b ha hs hW) V _ _).const_mul _ using 1
            funext ξ
            simp only [Finset.mul_sum, separatedCubeCoefficient]
            grind using 1
        funext ξ
        rw [varyingReopenedRow_integrand (poolPrimary F) hp hcop hg]
        simp only [A,Finset.mul_sum,columnLog]
        grind
  have hn : ‖((B*Real.sqrt ell : ℝ) : ℂ)⁻¹‖^2 = (B^2*ell)⁻¹ := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (mul_pos hB (Real.sqrt_pos.mpr hell)),inv_pow,mul_pow,Real.sq_sqrt hell.le]
  rw [rowFamilyEnergy_const_mul labels _ K hK, hn]
  nlinarith [rowFamilyEnergy_integral_polynomial labels K hK (reopeningCoefficient W a b ha hs hW) (fun I z ξ => varyingReopenedRow (poolPrimary F) hp hcop hg Finset.univ Q (separatedCubeCoefficient (β I) n B ξ) Ψ m (idealGenerator I) (fun v T => (fun v T=>primeMark slots lists weights (T∪v.support)) v T*frequencyTwist V ξ (columnLog (poolPrimary F) ell T)) z) d E hE (by simpa only [Real.norm_eq_abs,mul_comm] using weighted_schwartz_integrable (reopeningCoefficient W a b ha hs hW) d) hφ hbound]
