module

public import OAI.NumberTheory.DirichletL.PrimeRows.WeightedTuple
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open MeasureTheory HeckeFamily HeckeInverseAmplification ProbePhysical ProbeEuler
open CanonicalQuadraticSieve CompletedGauss

section
variable {α : Type*} [MeasurableSpace α]

@[fun_prop] lemma measurable_const_cpow
    (Q : ℂ) (hQ : Q≠0) (f : α→ℂ) (hf : Measurable f) : Measurable fun t=>Q^f t :=
  (continuous_id.const_cpow (Or.inl hQ) |>.measurable).comp hf

lemma rowClosedMarked_measurable
    (p : HeckeO) (hp : Prime p) [(⟮p⟯:HeckeIdeal).IsMaximal]
    (hg : ConcretePrimeRowBridge.goodLambda∉⟮p⟯) (η a ρ : ℂ) (j : ℕ)
    (X W V : α→ℂ) (hX : Measurable X) (hW : Measurable W) (hV : Measurable V) :
    Measurable fun t=>rowClosedMarked p hp hg η a (X t) (W t) (V t) ρ j := by
  unfold rowClosedMarked rowBaseFinite rowMarkedTerm rowWeightedScalar weightedScalar evenRatio
  fun_prop

section
variable (η : Character) (u : FreeRow) (P : PrimeIdeal)

section
variable (hs : Supported P.val) (x w z : α→ℂ) (hx : Measurable x) (hw : Measurable w)
  (hz : Measurable z)
include hx hw hz

lemma continuedMarkedLocal_measurable :
    Measurable fun t=>continuedMarkedLocal η u P hs (x t) (w t) <| z t := by
  have hQ : (P.val.absNorm:ℂ)≠0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr P.property.ne_zero)
  let :=
    PrincipalIdealRing.isMaximal_of_irreducible (supported_primeGenerator_prime P hs).irreducible
  unfold continuedMarkedLocal
  apply rowClosedMarked_measurable
  · fun_prop
  · fun_prop
  · unfold coordV
    fun_prop

lemma ramifiedCorrection_measurable :
    Measurable fun t=>ramifiedCorrection η u P hs (x t) (w t) <| z t := by
  have hm := continuedMarkedLocal_measurable η u P hs x w z hx hw hz
  have hQ : ((P.val.absNorm:ℝ):ℂ)≠0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr P.property.ne_zero)
  simp_rw [ramifiedCorrection_eq_marked]
  unfold coordV
  fun_prop

end

lemma idealUnramifiedCorrection_measurable
    (x w z : α→ℂ) (hx : Measurable x) (hw : Measurable w) (hz : Measurable z) :
    Measurable fun t=>idealUnramifiedCorrection η u P (x t) (w t) <| z t := by
  have hQ : ((P.val.absNorm:ℝ):ℂ)≠0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr P.property.ne_zero)
  unfold idealUnramifiedCorrection unramifiedClosed ProbeLocal.continuedCorrection markedFactor
    coordV coordR coordW coordD coordK
  fun_prop

end

lemma continuedCorrection_measurable
    (S : HeckeIdeals) (hS : SourceExclusions S) (η : Character) (u : FreeRow)
    (x w z : α→ℂ) (hx : Measurable x) (hw : Measurable w) (hz : Measurable z) :
    Measurable fun t=>continuedCorrection S hS η u (x t) (w t) <| z t := by
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro P hP
    exact ramifiedCorrection_measurable η u P.val _ x w z hx hw hz
  · apply Measurable.tprod
    intro P
    unfold unramifiedFactor
    split_ifs
    · exact measurable_const
    · exact idealUnramifiedCorrection_measurable η u P.val x w z hx hw hz

lemma continuedCompensatedLocal_measurable
    (η : Character) (u : FreeRow) (P : PrimeIdeal) (hs : Supported P.val)
    (x w z B q : α→ℂ) (hx : Measurable x) (hw : Measurable w) (hz : Measurable z)
    (hB : Measurable B) (hq : Measurable q) :
    Measurable fun t=>continuedCompensatedLocal η u P hs (x t) (w t) (z t) (B t) <| q t := by
  have hM := continuedMarkedLocal_measurable η u P hs x w z hx hw hz
  have hQ : ((P.val.absNorm:ℝ):ℂ)≠0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr P.property.ne_zero)
  unfold continuedCompensatedLocal ProbeLocal.compensatedReplacement coordV coordW coordD
  fun_prop

end

section
variable (χ : Character)

lemma LFunction_measurable : Measurable <| LFunction χ := by
  apply measurable_of_countable_not_continuousAt
  apply Set.finite_singleton (1:ℂ) |>.insert 0 |>.countable.mono
  intro s hs
  by_contra hn
  have h0 : s≠0 := fun h=>hn <| by simp [h]
  exact hs (LFunction_differentiableAt χ h0 <| Or.inl fun h=>hn <| by simp [h]).continuousAt

lemma regularizedL_measurable : Measurable <| HeckeReciprocal.regularizedL χ := by
  apply measurable_of_countable_not_continuousAt
  apply Set.countable_singleton (0:ℂ) |>.mono
  intro s hs
  by_contra hn
  exact hs (HeckeReciprocal.regularizedL_differentiableAt χ <| by simpa using hn).continuousAt

lemma reciprocal_measurable : Measurable <| HeckeReciprocal.reciprocal χ := by
  have hL := LFunction_measurable χ
  have hR := regularizedL_measurable χ
  unfold HeckeReciprocal.reciprocal
  split_ifs <;> fun_prop

lemma continuedL_measurable : Measurable <| HeckeOrigin.continued χ := by
  have hL := LFunction_measurable χ
  have hR := HeckeOrigin.poleRemoved_entire χ |>.continuous.measurable
  unfold HeckeOrigin.continued
  split_ifs <;> fun_prop

end

section
variable {α : Type*} [MeasurableSpace α] {K : ℕ} (S : HeckeIdeals) (hS : SourceExclusions S)
  (T : Finset PrimeIdeal) (hT : ∀P∈T,P.val∉S) (hmax : ∀P∈S,P.IsMaximal) (η : Character)
  (u : FreeRow)

lemma physicalCompensatedRow_measurable
    (x w z : α→ℂ) (hx : Measurable x) (hw : Measurable w) (hz : Measurable z) :
    Measurable fun t=>physicalCompensatedRow S hS T hT η u (x t) (w t) <| z t := by
  unfold physicalCompensatedRow continuedCompensatedRow
  apply Measurable.mul
  · exact LFunction_measurable _ |>.comp (by fun_prop) |>.mul
      (continuedL_measurable _ |>.comp hw) |>.mul <| reciprocal_measurable _ |>.comp hx
  · apply Measurable.mul
    · apply continuedCorrection_measurable <;> assumption
    · apply Finset.measurable_prod
      intro P hP
      have hQ : (P.val.val.absNorm:ℂ)≠0 := by
        exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr P.val.property.ne_zero)
      apply continuedCompensatedLocal_measurable _ _ _ _ x w z _ _ hx hw hz
      · fun_prop
      fun_prop

lemma calibratedTupleValue_measurable (P : Fin K→PrimeIdeal) (hPS : ∀i,(P i).val∉S)
    (W : Fin K→ℝ→ℂ) (Y : Fin K→ℝ)
    (x w z : α→ℂ) (hx : Measurable x) (hw : Measurable w) (hz : Measurable z) :
    Measurable fun t=>calibratedTupleValue S hS hmax η u P hPS W Y (x t) (w t) <| z t := by
  unfold calibratedTupleValue
  apply Measurable.mul
  · fun_prop
  · apply physicalCompensatedRow_measurable <;> assumption

end

lemma calibratedTupleValue_onLines_aestronglyMeasurable {K : ℕ}
    (S : HeckeIdeals) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (η : Character) (u : FreeRow) (P : Fin K→PrimeIdeal) (hPS : ∀i,(P i).val∉S)
    (W : Fin K→ℝ→ℂ) (Y : Fin K→ℝ) (σ υ ξ : ℝ)
    (μ : Measure ((ℝ×ℝ)×ℝ)) :
    AEStronglyMeasurable (fun t : (ℝ×ℝ)×ℝ=>
      calibratedTupleValue S hS hmax η u P hPS W Y
        ((σ:ℂ)+t.1.1*Complex.I) ((υ:ℂ)+t.2*Complex.I) <| (ξ:ℂ)+t.1.2*Complex.I) μ :=
  calibratedTupleValue_measurable S hS hmax η u P hPS W Y _ _ _
    (by fun_prop) (by fun_prop) (by fun_prop) |>.aestronglyMeasurable

end OAI.SevenEighths.ProbeHighRowFamily
