module

public import OAI.NumberTheory.DirichletL.Reflection.ShellRows
public import OAI.NumberTheory.DirichletL.Reflection.TruncatedSource

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseMoment

open scoped Classical ContDiff

noncomputable section

variable {φ σ : Type*} [Fintype φ] [Fintype σ] {N a c : Eis} {mode : Bool}

variable (F : PrimeFamily φ) (K : Ideal Eis) (hK : Admissible K) (S : Ideal Eis→PrimeFamily σ) (jF : φ→ℕ) (Pset : Finset (Ideal Eis)) (D : ∀ P : Pset, IsCoprime K P.val → ControlledStratumArithmetic (F.reflected K hK (S P.val)).generator N a c mode) (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode)) (hc : c≠0)

def literalWholeRow
    (W) (θ X) (r aw : Ideal Eis→ℂ)  :=
  ∑ P : {P : Pset // IsCoprime K P.val}, r K*aw P.val.val*
    mixedReflectedValue (D P.val P.property) s (F.reflected K hK (S P.val.val)).generator_ne_zero hc
      (F.reflected K hK (S P.val.val)).generator_good (reflectedExponent jF)
      (slotIndices φ (PrimeIndex K) σ) (CompletedHeight.normTwistedSource W θ) X

theorem literalWholeRow_eq_dyadic
    (hN : 9 *c∣N)
    (hbase : if mode then ConcretePrimeRowBridge.goodLambda^2∣a-1 else ConcretePrimeRowBridge.goodLambda^2∣c-1)
    (hchar : ∀ P∈Pset, ∀ i, ringChar (Eis⧸(F.reflected K hK (S P)).ideal i)≠2)
    (hj : ∀ i,jF i<6) (hprod : ∀ P∈Pset, ∏ j,(S P).ideal j =P)
    (W) (lo hi) (hlo : 0<lo) (hWs : Function.support W⊆Set.Icc lo hi)
    (hW : ContDiff ℝ ∞ W) (θ X) (hX : 0<X) (r aw) :
    literalWholeRow F K hK S jF Pset D s hc W θ X r aw=
      fixedRadialCoefficientScalar*s.stratumShapeFactor (c*primaryGenerator (∏ i,F.ideal i)) *
        ∑' u : Eisˣ,∑' i : ℕ×ℕ×ℕ,
          literalDyadicRow F K hK S jF Pset D s hc u i W θ X
            (fun K => r K*shapeArgument (primaryGenerator K))
            (fun P => aw P*shapeArgument (primaryGenerator P)) := by
  let : Finite Eisˣ := PrimaryIdealUnitReindex.finite_units
  let : Fintype Eisˣ := Fintype.ofFinite _
  have htw : ContDiff ℝ ∞ (CompletedHeight.normTwistedSource W θ) := by
    rw [←show CompletedHeight.uniformTwistedSchwartz W lo hi hlo hWs hW θ = CompletedHeight.normTwistedSource W θ by
        funext x
        exact CompletedHeight.uniformTwistedSchwartz_apply W lo hi hlo hWs hW θ x]
    fun_prop
  have hts := (CompletedHeight.normTwistedSource_support W θ).trans hWs
  have hj' : ∀ i : φ ⊕ PrimeIndex K ⊕ σ, reflectedExponent jF i<6 := by
    intro i
    rcases i with f | k | p
    · exact hj f
    · norm_num [reflectedExponent]
    positivity
  let L := {P : Pset // IsCoprime K P.val}
  let block := fun (P : L) u i => literalDyadicBlock (F.reflected K hK (S P.val.val))
    (D P.val P.property) s hc (reflectedExponent jF) (slotIndices φ (PrimeIndex K) σ)
    (CompletedHeight.normTwistedSource W θ) X u i
  let wt := fun P : L => r K*shapeArgument (primaryGenerator K) *(aw P.val.val*shapeArgument (primaryGenerator P.val.val))
  have hs (P : L) (u : Eisˣ) : Summable (fun i => wt P*block P u i) :=
    (literalDyadicBlock_summable (F.reflected K hK (S P.val.val)) (D P.val P.property) s hc hN hbase
      (hchar P.val.val P.val.property) (reflectedExponent jF) hj' (slotIndices φ (PrimeIndex K) σ)
      (CompletedHeight.normTwistedSource W θ) lo hi hlo hts htw X hX u).mul_left _
  have hp (P : L) : r K*aw P.val.val*
      mixedReflectedValue (D P.val P.property) s (F.reflected K hK (S P.val.val)).generator_ne_zero hc
        (F.reflected K hK (S P.val.val)).generator_good (reflectedExponent jF)
        (slotIndices φ (PrimeIndex K) σ) (CompletedHeight.normTwistedSource W θ) X=
      fixedRadialCoefficientScalar*s.stratumShapeFactor (c*primaryGenerator (∏ i,F.ideal i)) *
        ∑' u : Eisˣ,∑' i : ℕ×ℕ×ℕ,wt P*block P u i := by
    rw [show mixedReflectedValue (D P.val P.property) s (F.reflected K hK (S P.val.val)).generator_ne_zero hc (F.reflected K hK (S P.val.val)).generator_good (reflectedExponent jF) (slotIndices φ (PrimeIndex K) σ) (CompletedHeight.normTwistedSource W θ) X= fixedRadialCoefficientScalar*s.stratumShapeFactor (c*∏ i,(F.reflected K hK (S P.val.val)).generator i)* ∑' u : Eisˣ, ∑' i : ℕ×ℕ×ℕ, literalDyadicBlock (F.reflected K hK (S P.val.val)) (D P.val P.property) s hc (reflectedExponent jF) (slotIndices φ (PrimeIndex K) σ) (CompletedHeight.normTwistedSource W θ) X u i by
        have hs := (literalRawSeries_summable_norm (F.reflected K hK (S P.val.val)) (D P.val P.property) s hc hN hbase (hchar P.val.val P.val.property) (reflectedExponent jF) hj' (slotIndices φ (PrimeIndex K) σ) (CompletedHeight.normTwistedSource W θ) lo hi hlo hts htw X hX).of_norm
        rw [mixedReflectedValue_eq_fullRaw,hs.tsum_prod]
        congr 1
        apply tsum_congr
        intro u
        exact tsum_dualIdealDyads _ (hs.prod_factor u),
      actual_shape_separation,hprod P.val.val P.val.property]
    simp only [tsum_mul_left]
    ring
  unfold literalWholeRow
  simp_rw [hp]
  rw [←Finset.mul_sum, show ∑ p∈Finset.univ,∑' u,∑' i,(fun P u i => wt P*block P u i) p u i =∑' u,∑' i,∑ p∈Finset.univ,(fun P u i => wt P*block P u i) p u i by
      simp only [tsum_fintype]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      exact (Summable.tsum_finsetSum (fun p hp => (fun P _ u => hs P u) p hp u)).symm]
  rfl
