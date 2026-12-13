module

public import OAI.NumberTheory.DirichletL.Reflection.WholeRow
public import OAI.NumberTheory.DirichletL.Reflection.FamilyTail
public import OAI.NumberTheory.DirichletL.Reflection.SectorData

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase
open scoped Classical ContDiff
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve
universe u v
variable {φ : Type u} {σ : Type v} [Fintype φ] [Fintype σ] {N a c : Eis} {mode : Bool}

section
variable {α β : Type*} [Fintype α] (f : α→β→ℂ) (w : α→ℂ) (J : Finset β) (E : ℝ)
  (hf : ∀ p, Summable <| f p)
include hf

lemma finite_weighted_truncation :
    (∑' i,∑ p,w p*f p i)-(∑ i∈J,∑ p,w p*f p i)=
      ∑ p,w p*((∑' i,f p i)-∑ i∈J,f p i) := by
  rw [Summable.tsum_finsetSum fun p _ => hf p |>.mul_left <| w p,Finset.sum_comm]
  simp only [tsum_mul_left,←Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]

lemma finite_weighted_truncation_norm (hw : ∀ p,‖w p‖≤1)
    (he : ∀ p, ‖(∑' i,f p i)-∑ i∈J,f p i‖≤E) :
    ‖(∑' i,∑ p,w p*f p i)-(∑ i∈J,∑ p,w p*f p i)‖≤Fintype.card α*E := by
  rw [finite_weighted_truncation f w J hf]
  calc
    _ ≤ ∑ _p : α,E :=
      le_trans (norm_sum_le _ _) <| by
      apply Finset.sum_le_sum
      intro p hp
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw p) (norm_nonneg _) |>.trans <| by simpa using he p
    _ = _ := by simp

end

variable (lo hi : ℝ) (hlo : 0<lo) (A : ℕ) (W : ℝ→ℂ) (hWs : Function.support W⊆Set.Icc lo hi)
  (hW : ContDiff ℝ ∞ W)
include hlo hWs hW

theorem original_family_row_tail :
    ∃ (degree : ℕ) (C : ℝ), 0<C ∧
    ∀ {φ : Type u} {σ : Type v} [Fintype φ] [Fintype σ]
      (F : PrimeFamily φ) (K : EisIdeal) (hK : Admissible K)
      (S : EisIdeal→PrimeFamily σ) (jF : φ→ℕ) (Pset : EisIdeals)
      (D : ∀ P : Pset, IsCoprime K P.val →
        ControlledStratumArithmetic (F.reflected K hK <| S P.val).generator N a c mode)
      (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0),
      (9:Eis)*c∣N → (if mode then ConcretePrimeRowBridge.goodLambda^2∣a-1 else ConcretePrimeRowBridge.goodLambda^2∣c-1) →
      (∀ P∈Pset, ∀ i, ringChar (Eis⧸(F.reflected K hK <| S P).ideal i)≠2) →
      (∀ i,jF i<6) → (∀ P∈Pset,(∏ j,(S P).ideal j)=P) →
    ∀ (u : Eisˣ) (θ X T QK QP : ℝ) (r aw : EisIdeal→ℂ),
      0<X → 0<T → 0<QK → 0<QP →
      𝒩 K≤QK → (∀ P∈Pset,𝒩 P≤QP) →
      ‖r K‖≤1 → (∀ P∈Pset,‖aw P‖≤1) →
      ‖(∑' i : ℕ×ℕ×ℕ,literalDyadicRow F K hK S jF Pset D s hc u i W θ X r aw)-
        ∑ i∈retainedDyads (familyRawScale F s X QK QP) <| 16*T,
          literalDyadicRow F K hK S jF Pset D s hc u i W θ X r aw‖≤
        Pset.card*(C*(1+‖θ‖)^degree*(𝒩 (∏ i,F.ideal i)*QK*QP)*
          T^(-(A:ℝ))*(familyRawScale F s X QK QP^2)⁻¹) := by
  obtain ⟨degree,C,hC,hbound⟩ := original_family_dyadic_tail
    (N:=N) (a:=a) (c:=c) (mode:=mode) lo hi hlo A W hWs hW
  refine ⟨degree,C,hC,?_⟩
  intro φ σ _ _ F K hK S jF Pset D s hc hN hbase hchar hj hprod u θ X T QK QP r aw hX hT hQK hQP hKr hPr hr haw
  let L := {P : Pset // IsCoprime K P.val}
  let block := fun (P : L) i => literalDyadicBlock (F.reflected K hK <| S P.val.val)
    (D P.val P.property) s hc (reflectedExponent jF) (slotIndices φ (PrimeIndex K) σ)
    (CompletedHeight.normTwistedSource W θ) X u i
  let J := retainedDyads (familyRawScale F s X QK QP) <| 16*T
  have htw : ContDiff ℝ ∞ <| CompletedHeight.normTwistedSource W θ := by
    rw [←show (CompletedHeight.uniformTwistedSchwartz W lo hi hlo hWs hW θ:ℝ→ℂ)=
        CompletedHeight.normTwistedSource W θ by
      funext x
      exact CompletedHeight.uniformTwistedSchwartz_apply W lo hi hlo hWs hW θ x]
    exact CompletedHeight.uniformTwistedSchwartz W lo hi hlo hWs hW θ |>.smooth ⊤
  have hj' : ∀ i : φ ⊕ (PrimeIndex K ⊕ σ), reflectedExponent jF i<6 := by
    intro i
    rcases i with f | k | p
    · exact hj f
    · norm_num [reflectedExponent]
    · positivity
  have hs (P : L) :=
    literalDyadicBlock_summable (F.reflected K hK <| S P.val.val) (D P.val P.property) s hc hN hbase
      (hchar P.val.val P.val.property) (reflectedExponent jF) hj' (slotIndices φ (PrimeIndex K) σ)
      (CompletedHeight.normTwistedSource W θ) lo hi hlo
      (CompletedHeight.normTwistedSource_support W θ |>.trans hWs) htw X hX u
  have he (P : L) : ‖(∑' i,block P i)-∑ i∈J,block P i‖≤
      C*(1+‖θ‖)^degree*(𝒩 (∏ i,F.ideal i)*QK*QP)*
        T^(-(A:ℝ))*(familyRawScale F s X QK QP^2)⁻¹ := by
    rw [tsum_sub_finset_eq_tail (block P) (hs P) J]
    have hh := hbound F K hK (S P.val.val) (D P.val P.property) s hc hN hbase
      (hchar P.val.val P.val.property) jF hj u θ X T QK QP hX hT hQK hQP hKr
      <| by simp [*]
    apply le_trans ?_ hh
    apply le_of_eq
    congr 1
    apply tsum_congr
    intro i
    by_cases hi : i∈J <;> simp [J] at hi ⊢ <;> simp [hi,block]
  have hw (P : L) : ‖r K*aw P.val.val‖≤1 := by
    rw [norm_mul]
    exact mul_le_mul hr (haw P.val.val P.val.property) (norm_nonneg _) zero_le_one |>.trans_eq <| one_mul 1
  have hh := finite_weighted_truncation_norm block (r K*aw ·.val.val) J _ hs hw he
  change ‖(∑' i,∑ P : L,r K*aw P.val.val*block P i)-∑ i∈J,∑ P : L,r K*aw P.val.val*block P i‖≤_
  apply hh.trans
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast (Fintype.card_subtype_le (IsCoprime K ·.val)).trans_eq <| Fintype.card_coe Pset
  · positivity

theorem original_family_whole_tail :
    ∃ (degree : ℕ) (C : ℝ), 0<C ∧
    ∀ {φ : Type u} {σ : Type v} [Fintype φ] [Fintype σ]
      (F : PrimeFamily φ) (K : EisIdeal) (hK : Admissible K)
      (S : EisIdeal→PrimeFamily σ) (jF : φ→ℕ) (Pset : EisIdeals)
      (D : ∀ P : Pset, IsCoprime K P.val →
        ControlledStratumArithmetic (F.reflected K hK <| S P.val).generator N a c mode)
      (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0),
      (9:Eis)*c∣N → (if mode then ConcretePrimeRowBridge.goodLambda^2∣a-1 else ConcretePrimeRowBridge.goodLambda^2∣c-1) →
      (∀ P∈Pset, ∀ i, ringChar (Eis⧸(F.reflected K hK <| S P).ideal i)≠2) →
      (∀ i,jF i<6) → (∀ P∈Pset,(∏ j,(S P).ideal j)=P) →
      (∀ P∈Pset,CubicSieve.Admissible P) →
    ∀ (θ X T QK QP : ℝ) (r aw : EisIdeal→ℂ),
      0<X → 0<T → 0<QK → 0<QP →
      𝒩 K≤QK → (∀ P∈Pset,𝒩 P≤QP) →
      ‖r K‖≤1 → (∀ P∈Pset,‖aw P‖≤1) →
      ‖literalWholeRow F K hK S jF Pset D s hc W θ X r aw-
        fixedRadialCoefficientScalar*s.stratumShapeFactor (c*primaryGenerator (∏ i,F.ideal i))*
          ∑' u : Eisˣ,∑ i∈retainedDyads (familyRawScale F s X QK QP) <| 16*T,
            literalDyadicRow F K hK S jF Pset D s hc u i W θ X
              (fun K => r K*shapeArgument (primaryGenerator K))
              (fun P => aw P*shapeArgument (primaryGenerator P))‖≤
        6*‖fixedRadialCoefficientScalar‖*‖s.stratumShapeFactor c‖*Pset.card*
          (C*(1+‖θ‖)^degree*(𝒩 (∏ i,F.ideal i)*QK*QP)*
            T^(-(A:ℝ))*(familyRawScale F s X QK QP^2)⁻¹) := by
  obtain ⟨degree,C,hC,hbound⟩ := original_family_row_tail
    (N:=N) (a:=a) (c:=c) (mode:=mode) lo hi hlo A W hWs hW
  refine ⟨degree,C,hC,?_⟩
  intro φ σ _ _ F K hK S jF Pset D s hc hN hbase hchar hj hprod hPad θ X T QK QP r aw hX hT hQK hQP hKr hPr hr haw
  let := PrimaryIdealUnitReindex.finite_units
  let : Fintype Eisˣ := Fintype.ofFinite _
  let J := retainedDyads (familyRawScale F s X QK QP) <| 16*T
  let rr := fun K => r K*shapeArgument (primaryGenerator K)
  let aa := fun P => aw P*shapeArgument (primaryGenerator P)
  let E := C*(1+‖θ‖)^degree*(𝒩 (∏ i,F.ideal i)*QK*QP)*
    T^(-(A:ℝ))*(familyRawScale F s X QK QP^2)⁻¹
  have hb (v : Eisˣ) :=
    hbound F K hK S jF Pset D s hc hN hbase hchar hj hprod v θ X T QK QP rr aa hX hT hQK hQP hKr hPr
      (by simpa only [rr,row_shape_weight_norm r K hK] using hr)
      fun P hp => by simpa only [aa,slot_shape_weight_norm aw P <| hPad P hp] using haw P hp
  have hcard : Fintype.card Eisˣ=6 := by
    rw [←Nat.card_eq_fintype_card]
    exact PrimaryIdealUnitReindex.card_units_eq_six
  rw [literalWholeRow_eq_dyadic F K hK S jF Pset D s hc hN hbase hchar hj hprod W lo hi hlo hWs hW θ X hX r aw,
    ←mul_sub,norm_mul, norm_mul,stratumShapeFactor_frozen_norm]
  simp only [tsum_fintype]
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ‖fixedRadialCoefficientScalar‖*‖s.stratumShapeFactor c‖*
        ∑ v : Eisˣ,‖(∑' i,literalDyadicRow F K hK S jF Pset D s hc v i W θ X rr aa)-
          ∑ i∈J,literalDyadicRow F K hK S jF Pset D s hc v i W θ X rr aa‖ := by
      bound
    _ ≤ ‖fixedRadialCoefficientScalar‖*‖s.stratumShapeFactor c‖*∑ _v : Eisˣ,Pset.card*E := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hb v) <| by positivity
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul]; ring

end OAI.SevenEighths.InverseReflectedPhase
