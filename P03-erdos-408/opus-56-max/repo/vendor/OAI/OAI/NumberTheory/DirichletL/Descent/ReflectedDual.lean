module

public import OAI.NumberTheory.DirichletL.Descent.ControlledMultiplier

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open CompletedGauss CubicEisenstein CubicKubota CompletedDyadic ShortDraftCusp

open scoped Classical ContDiff MatrixGroups

noncomputable section

noncomputable local instance dualQuotientFintype (P : Ideal Eis) [P.IsMaximal] :
    Fintype (Eis ⧸ P) := Fintype.ofFinite _

variable {ι : Type*} [Fintype ι] {p : ι → Eis} {N a0 c0 : Eis} {mode : Bool}

variable (D : ControlledStratumArithmetic p N a0 c0 mode) [∀ i, (Ideal.span {p i}).IsMaximal]

def mixedSmoothedValue
    (hN : 9 * c0 ∣ N) (hr : λ₀ ^ 2 ∣ ∏ i, p i - 1)
    (hbase : if mode then λ₀ ^ 2 ∣ a0 - 1 else λ₀ ^ 2 ∣ c0 - 1)
    (s)
    (hp : ∀ i, p i ≠ 0) (hc0 : c0 ≠ 0) (hg : ∀ i, λ₀ ∉ Ideal.span {p i})
    (j) (S) (W) (X)  :=
  ∑ v : ∀ i, (Eis ⧸ Ideal.span {p i})ˣ,
    fullLocalFourierWeight hp (mixedPrimeFunction p hg j S) v *
      (D.datum hN hr hbase s hp hc0 v).smoothedKernel W X

def mixedReflectedValue
    (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a0 c0 mode))
    (hp : ∀ i, p i ≠ 0) (hc0 : c0 ≠ 0) (hg : ∀ i, λ₀ ∉ Ideal.span {p i})
    (j) (S) (W) (X)  :=
  fixedRadialCoefficientScalar * s.stratumShapeFactor (c0 * ∏ i, p i) *
    ∑' t : ThetaFullIndex,
      s.amplitude t.1 t.2.1 t.2.2.1.val t.2.2.2.val /
        (ramifiedScale 1 completedRamifiedStep t.2.1 *
          Real.sqrt (Ideal.absNorm t.2.2.1.val) * Ideal.absNorm t.2.2.2.val : ℝ) *
      CubicReflectionKernel.paperKernel (Vstar W)
        (X / (27 * sourceCuspScale s.index ^ 2 * Ideal.absNorm (Ideal.span {c0 * ∏ i, p i}) ^ 2) *
          ramifiedScale 1 completedRamifiedStep t.2.1 ^ 3 *
          Ideal.absNorm t.2.2.1.val * Ideal.absNorm t.2.2.2.val ^ 3) *
      (star D.fixedFactor * A4BadPhase c0 hc0 (D.matrix (fun _ => 1) 1 1) D.U
          (sourceCuspPhaseNumerator s.index (s.upper 0 0) (thetaFullFrequency t)) *
        ∏ i, mixedActiveBracket hp hg j S D i
          (sourceCuspPhaseNumerator s.index (s.upper 0 0) (thetaFullFrequency t)))

theorem mixed_smoothed_eq_reflected
    (hN : 9 * c0 ∣ N) (hr : λ₀ ^ 2 ∣ ∏ i, p i - 1)
    (hbase : if mode then λ₀ ^ 2 ∣ a0 - 1 else λ₀ ^ 2 ∣ c0 - 1)
    (s)
    (hp : ∀ i, p i ≠ 0) (hc0 : c0 ≠ 0)
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hg : ∀ i, λ₀ ∉ Ideal.span {p i}) (hc : ∀ i, ringChar (Eis ⧸ Ideal.span {p i}) ≠ 2)
    (j) (hj : ∀ i, j i < 6) (S)
    (W) (lo hi) (hlo : 0 < lo) (hsupp : Function.support W ⊆ Set.Icc lo hi)
    (hW : ContDiff ℝ ∞ W) (X) (hX : 0 < X) :
    mixedSmoothedValue D hN hr hbase s hp hc0 hg j S W X =
      mixedReflectedValue D s hp hc0 hg j S W X := by
  have hden : c0 * ∏ i, p i ≠ 0 :=
    mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr (fun i _ => hp i))
  have hmat (v : ∀ i, (Eis ⧸ Ideal.span {p i})ˣ) :
      (D.sourceGamma hN hr hbase v : SL(2, Eis)) *
        ControlledStratumArithmetic.fixedCusp a0 c0 mode = D.matrix v :=
    D.sourceGamma_mul hN hr hbase v
  have hchar (v : ∀ i, (Eis ⧸ Ideal.span {p i})ˣ) :
      levelTwoComplexCharacter (D.sourceGamma hN hr hbase v) =
        complexCharacter (D.relativeGamma hN hr hbase v) :=
    D.sourceGamma_character hN hr hbase v
  have he := s.sum_smoothedKernel_integral_phase (D.sourceGamma hN hr hbase) _ hden (by
      intro v
      exact (congrArg (fun M => M 1 0) (hmat v)).trans (D.denominator v))
    (fullLocalFourierWeight hp (mixedPrimeFunction p hg j S)) W lo hi hlo hsupp hW X hX
  change mixedSmoothedValue D hN hr hbase s hp hc0 hg j S W X = _ at he
  rw [he]
  unfold mixedReflectedValue
  apply congrArg (fun z : ℂ => fixedRadialCoefficientScalar * s.stratumShapeFactor (c0 * ∏ i, p i) * z)
  apply tsum_congr
  intro t
  congr 1
  simpa only [hchar, hmat, map_mul] using
    by
        rw [controlled_local_multiplier D hN hr hbase hp hc0 hcop hg]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        have hh := actual_mixed_frequency_units (Ideal.span {p i}) (hg i) (hc i)
          (quotientTrace (p i) (hp i))
          (GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive (p i) (hp i))
          (decide (i ∈ S)) (j i) (hj i) (D.sigma i) (D.epsilon i) (Ideal.Quotient.mk _ (sourceCuspPhaseNumerator s.index (s.upper 0 0) (thetaFullFrequency t)))
        have hfun : mixedPrimeFunction p hg j S i = fun t =>
            if i ∈ S then zeroMark t else (actualSextic (Ideal.span {p i}) (hg i) ^ j i) t := rfl
        rw [hfun]
        by_cases hi : i ∈ S
        · simpa only [hi, decide_true, mixedFrequencyRow, mixedPrimeFunction, mixedActiveBracket,
            ite_true, markedFrequencyRow] using hh
        · simpa only [hi, decide_false, mixedFrequencyRow, mixedPrimeFunction, mixedActiveBracket,
            Bool.false_eq_true, ite_false, OAI.LocalReflectionBrackets.frequencyRow] using hh
