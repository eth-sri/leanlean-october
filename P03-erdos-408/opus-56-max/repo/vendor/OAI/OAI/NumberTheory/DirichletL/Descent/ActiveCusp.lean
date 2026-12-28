module

public import OAI.NumberTheory.DirichletL.Descent.CuspCongruence
public import OAI.NumberTheory.DirichletL.Descent.MarkedStratum

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open CubicEisenstein ConcreteTraceCRT

open scoped Classical

noncomputable section

noncomputable local instance activeQuotientFintype (P : Ideal Eis) [P.IsMaximal] :
    Fintype (Eis ⧸ P) := Fintype.ofFinite _

variable {ι : Type*} [Fintype ι]

section
variable (p : ι → Eis) [∀ i, (Ideal.span {p i}).IsMaximal] (hp : ∀ i, p i ≠ 0) (F : ∀ i, (Eis ⧸ Ideal.span {p i}) → ℂ) (A : Finset ι)

def localInactiveWeight  :=
  ∏ i ∈ Finset.univ \ A,
    finiteAdditiveFourierCoeff (quotientTrace (p i) (hp i)) (F i) 0

def localActiveWeight (v : ∀ i : A, (Eis ⧸ Ideal.span {p i.val})ˣ)  :=
  ∏ i : A, finiteAdditiveFourierCoeff (quotientTrace (p i.val) (hp i.val)) (F i.val) (v i)

end

theorem activeStratum_function_multiplier
    (p : ι → Eis) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hp : ∀ i, p i ≠ 0) (hprimary : ∀ i, λ₀ ^ 2 ∣ p i - 1)
    (F : ∀ i, Eis ⧸ Ideal.span {p i} → ℂ)
    {N a0 c0 } {mode }
    (D : ∀ A : Finset ι, ControlledStratumArithmetic (fun i : A => p i.val) N a0 c0 mode)
    (hN : 9 * c0 ∣ N) (hc0 : c0 ≠ 0)
    (hbase : if mode then λ₀ ^ 2 ∣ a0 - 1 else λ₀ ^ 2 ∣ c0 - 1)
    (s) (n : Eis) :
    ∑ A : Finset ι, localInactiveWeight p hp F A *
      ∑ v : ∀ i : A, (Eis ⧸ Ideal.span {p i.val})ˣ,
        localActiveWeight p hp F A v * ShortDraftTrace.breveE (-cuspFrequency n *
          (activeStratumDatum p hp hprimary D hN hc0 hbase s A v).point) =
      ShortDraftTrace.breveE (-cuspFrequency n * (eisEmbedding a0 / eisEmbedding c0)) *
        ∏ i, F i (Ideal.Quotient.mk _ n) := by
  have hlocal (A : Finset ι) (v : ∀ i : A, (Eis ⧸ Ideal.span {p i.val})ˣ) :
      ShortDraftTrace.breveE (-cuspFrequency n *
        (activeStratumDatum p hp hprimary D hN hc0 hbase s A v).point) =
      ShortDraftTrace.breveE (-cuspFrequency n * (eisEmbedding a0 / eisEmbedding c0)) *
        ∏ i : A, quotientTrace (p i.val) (hp i.val)
          ((v i : Eis ⧸ Ideal.span {p i.val}) * Ideal.Quotient.mk _ n) :=
    (D A).datum_fourier_phase hN
      (primary_finset_product Finset.univ (fun i : A => p i.val) (fun i _ => hprimary i.val))
      hbase s (fun i => hp i.val) hc0 v n
  simp_rw [hlocal]
  rw [show ∏ i, F i (Ideal.Quotient.mk _ n) = ∑ A : Finset ι, localInactiveWeight p hp F A * ∑ v : ∀ i : A, (Eis ⧸ Ideal.span {p i.val})ˣ, localActiveWeight p hp F A v * ∏ i : A, quotientTrace (p i.val) (hp i.val) ((v i : Eis ⧸ Ideal.span {p i.val}) * Ideal.Quotient.mk _ n) by
      let (i : ι) : Field (Eis ⧸ Ideal.span {p i}) := Ideal.Quotient.field _
      simpa only [show (Finset.univ : Finset ι).powerset = Finset.univ by
          ext A
          simp, localInactiveWeight, localActiveWeight] using
        by
            let f:=fun i (a:(fun i => Eis ⧸ Ideal.span {p i}) i)=>CubicEisenstein.finiteAdditiveFourierCoeff ((fun i => quotientTrace (p i) (hp i)) i) (F i) a*(fun i => quotientTrace (p i) (hp i)) i (a*(fun i => Ideal.Quotient.mk _ n) i)
            have he: ∑h:∀i,(fun i => Eis ⧸ Ideal.span {p i}) i,∏i,f i (h i) =∏i,F i ((fun i => Ideal.Quotient.mk _ n) i):=by
              rw [←Fintype.prod_sum]
              apply Finset.prod_congr rfl
              intro i hi
              exact CubicEisenstein.finiteAdditiveFourier_inversion ((fun i => quotientTrace (p i) (hp i)) i) ((fun i => GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive (p i) (hp i)) i) (F i) ((fun i => Ideal.Quotient.mk _ n) i)
            rw [←he,OAI.FixedRayActiveSet.sum_by_active_strata]
            apply Finset.sum_congr rfl
            intro A hA
            rw [OAI.FixedRayActiveSet.sum_active_stratum]
            have hz: ∏i∈(Finset.univ:Finset ι)\A,f i 0 =
                ∏i∈(Finset.univ:Finset ι)\A,CubicEisenstein.finiteAdditiveFourierCoeff ((fun i => quotientTrace (p i) (hp i)) i) (F i) 0:=by
              apply Finset.prod_congr rfl
              intro i hi
              simp only [f,zero_mul,AddChar.map_zero_eq_one,mul_one]
            rw [hz,mul_comm]
            congr 1
            rw [show ∑v:∀i:A,((fun i => Eis ⧸ Ideal.span {p i}) i.val)ˣ,
                (∏i:A,CubicEisenstein.finiteAdditiveFourierCoeff ((fun i => quotientTrace (p i) (hp i)) i.val) (F i.val) (v i)) *
                  ∏i:A,(fun i => quotientTrace (p i) (hp i)) i.val ((v i:(fun i => Eis ⧸ Ideal.span {p i}) i.val)*(fun i => Ideal.Quotient.mk _ n) i.val) =
                ∑v:∀i:A,((fun i => Eis ⧸ Ideal.span {p i}) i.val)ˣ,∏i:A,f i.val (v i) by
              apply Finset.sum_congr rfl
              intro v hv
              exact (Finset.prod_mul_distrib).symm]
            calc
              _=_:=
                (Finset.prod_coe_sort A (fun i=>∑u:((fun i => Eis ⧸ Ideal.span {p i}) i)ˣ,f i (u:(fun i => Eis ⧸ Ideal.span {p i}) i))).symm
              _=_:=Fintype.prod_sum (fun (i:A) (u:((fun i => Eis ⧸ Ideal.span {p i}) i.val)ˣ)=>f i.val u)]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  grind

def fixedActiveFunctionWeight
    (p : ι → Eis) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hp : ∀ i, p i ≠ 0) (F : ∀ i, Eis ⧸ Ideal.span {p i} → ℂ)
    (c) (hc : c ≠ 0) [Fintype (Eis ⧸ Ideal.span {c})]
    (φ) (t : FixedActiveCuspIndex c p)  :=
  fixedThetaRowCoeff c hc φ t.1 * localInactiveWeight p hp F t.2.1 *
    localActiveWeight p hp F t.2.1 t.2.2

theorem fixedActiveFunction_multiplier
    (p : ι → Eis) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hp : ∀ i, p i ≠ 0) (hprimary : ∀ i, λ₀ ^ 2 ∣ p i - 1)
    (F : ∀ i, Eis ⧸ Ideal.span {p i} → ℂ)
    (c : Eis) (hc : c ≠ 0) [Fintype (Eis ⧸ Ideal.span {c})]
    (G : ∀ h, FixedFourierGeometry c h) (N)
    (hN : ∀ h, 9 * (G h).c0 ∣ N)
    (D : ∀ h : Eis ⧸ Ideal.span {c}, ∀ A : Finset ι,
      ControlledStratumArithmetic (fun i : A => p i.val) N (G h).a0 (G h).c0 (G h).mode)
    (Q) (hcQ : Ideal.span {c} ≤ Ideal.span { 9 } * Q)
    (φ : Eis →* ℂ) (hφ : CanonicalCoefficientClass.FactorsModulo Q φ) (n : Eis) :
    ∑ t : FixedActiveCuspIndex c p, fixedActiveFunctionWeight p hp F c hc φ t *
      ShortDraftTrace.breveE (-cuspFrequency n *
        (fixedActiveCuspDatum p hp hprimary c G N hN D t).point) =
      fixedThetaTwist φ n * ∏ i, F i (Ideal.Quotient.mk _ n) := by
  simp only [FixedActiveCuspIndex, Fintype.sum_sigma, fixedActiveFunctionWeight, fixedActiveCuspDatum]
  have hf : ∑ h : Eis ⧸ Ideal.span {c}, fixedThetaRowCoeff c hc φ h *
      ShortDraftTrace.breveE (-cuspFrequency n * thetaFourierTranslation c h) = fixedThetaTwist φ n := by
    simp only [fixedThetaRowCoeff]
    rw [thetaFourierTranslation_inversion c hc,
      fixedThetaQuotient_mk φ Q hφ c hcQ]
  rw [← hf, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h hh
  calc
    _ = fixedThetaRowCoeff c hc φ h *
        ∑ A : Finset ι, localInactiveWeight p hp F A *
          ∑ v : ∀ i : A, (Eis ⧸ Ideal.span {p i.val})ˣ,
            localActiveWeight p hp F A v * ShortDraftTrace.breveE (-cuspFrequency n *
              (activeStratumDatum p hp hprimary (D h) (hN h) (G h).denominator_ne_zero
                (G h).primary (G h).shape A v).point) := by
      simp only [Finset.mul_sum]
      ring
    _ = _ := by
      rw [activeStratum_function_multiplier p hp hprimary F (D h) (hN h)
        (G h).denominator_ne_zero (G h).primary _ n, (G h).point]
      ring
