module

public import OAI.NumberTheory.DirichletL.Reflection.WholeRow
public import OAI.NumberTheory.DirichletL.Reflection.FamilyTail

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CompletedGauss CanonicalQuadraticSieve

open scoped Classical ContDiff

noncomputable section

universe u v

variable {φ : Type u} {σ : Type v} [Fintype φ] [Fintype σ] {N a c : Eis} {mode : Bool}

lemma finite_weighted_truncation_norm {α β } [Fintype α]
    (f : α→β→ℂ) (w : α→ℂ) (J) (E)
    (hf : ∀ p, Summable (f p)) (hw : ∀ p,‖w p‖≤1)
    (he : ∀ p, ‖ ∑' i,f p i -∑ i∈J,f p i‖≤E) :
    ‖ ∑' i,∑ p,w p*f p i -(∑ i∈J,∑ p,w p*f p i)‖≤Fintype.card α*E := by
  rw [show ∑' i,∑ p,w p*f p i - ∑ i∈J,∑ p,w p*f p i = ∑ p,w p*(∑' i,f p i -∑ i∈J,f p i) by
      rw [Summable.tsum_finsetSum (fun p _ => (hf p).mul_left (w p)),Finset.sum_comm]
      simp only [tsum_mul_left,←Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _p : α,E := by
      apply Finset.sum_le_sum
      intro p hp
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hw p) (norm_nonneg _)).trans (by grind)
    _ = _ := by simp

theorem original_family_row_tail (lo hi) (hlo : 0<lo) (A : ℕ)
    (W) (hWs : Function.support W⊆Set.Icc lo hi) (hW : ContDiff ℝ ∞ W) :
    ∃ (degree : ℕ) (C : ℝ), 0<C ∧
    ∀ {φ : Type u} {σ : Type v} [Fintype φ] [Fintype σ]
      (F : PrimeFamily φ) (K : Ideal Eis) (hK : Admissible K)
      (S : Ideal Eis→PrimeFamily σ) (jF : φ→ℕ) (Pset : Finset (Ideal Eis))
      (D : ∀ P : Pset, IsCoprime K P.val →
        ControlledStratumArithmetic (F.reflected K hK (S P.val)).generator N a c mode)
      (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode)) (hc : c≠0),
      9 *c∣N → (if mode then ConcretePrimeRowBridge.goodLambda^2∣a-1 else ConcretePrimeRowBridge.goodLambda^2∣c-1) →
      (∀ P∈Pset, ∀ i, ringChar (Eis⧸(F.reflected K hK (S P)).ideal i)≠2) →
      (∀ i,jF i<6) → (∀ P∈Pset, ∏ j,(S P).ideal j =P) →
    ∀ (u : Eisˣ) (θ X T QK QP : ℝ) (r aw : Ideal Eis→ℂ),
      0<X → 0<T → 0<QK → 0<QP →
      Ideal.absNorm K ≤QK → (∀ P∈Pset, Ideal.absNorm P ≤QP) →
      ‖r K‖≤1 → (∀ P∈Pset,‖aw P‖≤1) →
      ‖ ∑' i : ℕ×ℕ×ℕ,literalDyadicRow F K hK S jF Pset D s hc u i W θ X r aw -
        ∑ i∈retainedDyads (familyRawScale F s X QK QP) (16*T),
          literalDyadicRow F K hK S jF Pset D s hc u i W θ X r aw‖≤
        Pset.card*(C*(1+‖θ‖)^degree*(Ideal.absNorm (∏ i,F.ideal i) *QK*QP)*
          T^(-(A:ℝ))*(familyRawScale F s X QK QP^2)⁻¹) := by
  obtain ⟨degree,C,hC,hbound⟩ := show ∃ (degree : ℕ) (C : ℝ), 0<C ∧ ∀ {φ : Type u} {σ : Type v} [Fintype φ] [Fintype σ] (F : PrimeFamily φ) (K : Ideal Eis) (hK : Admissible K) (S : PrimeFamily σ) (D : ControlledStratumArithmetic (F.reflected K hK S).generator N a c mode) (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode)) (hc : c≠0), (9:Eis)*c∣N → (if mode then ConcretePrimeRowBridge.goodLambda^2∣a-1 else ConcretePrimeRowBridge.goodLambda^2∣c-1) → (∀ i, ringChar (Eis⧸(F.reflected K hK S).ideal i)≠2) → ∀ jF : φ→ℕ, (∀ i, jF i<6) → ∀ (u : Eisˣ) (θ X T QK QP : ℝ), 0<X → 0<T → 0<QK → 0<QP → (Ideal.absNorm K:ℝ)≤QK → (Ideal.absNorm (∏ i,S.ideal i):ℝ)≤QP → ‖∑' i : ℕ×ℕ×ℕ, if i∉retainedDyads (familyRawScale F s X QK QP) (16*T) then literalDyadicBlock (F.reflected K hK S) D s hc (reflectedExponent jF) (slotIndices φ (PrimeIndex K) σ) (CompletedHeight.normTwistedSource W θ) X u i else 0‖≤ C*(1+‖θ‖)^degree*((Ideal.absNorm (∏ i,F.ideal i):ℝ)*QK*QP)* T^(-(A:ℝ))*(familyRawScale F s X QK QP^2)⁻¹ by
      obtain ⟨degree,C,hC,hbound⟩ := literal_dyadic_tail_uniform_height_type_uniform
        (N:=N) (a:=a) (c:=c) (mode:=mode) lo hi hlo A W hWs hW
      refine ⟨degree,C,hC,?_⟩
      intro φ σ _ _ F K hK S D s hc hN hbase hchar jF hj u θ X T QK QP hX hT hQK hQP hKr hPr
      have hs := familyRawScale_le_literal F K hK S s hc X QK QP hX hKr hPr
      have hsp := familyRawScale_pos F s hc X QK QP hX hQK hQP
      have hcut (i : ℕ×ℕ×ℕ) (hi : i∉retainedDyads (familyRawScale F s X QK QP) (16*T)) :
          16*T≤rawDyadicCenter (literalRawScale (F.reflected K hK S) s X) i := by
        apply (lt_of_not_ge (fun h => hi ((mem_retainedDyads _ _ hsp i).mpr h))).le.trans
        unfold rawDyadicCenter
        rw [ramifiedScale_one_cube]
        gcongr
      apply (show ‖∑' i : ℕ×ℕ×ℕ, if i∉retainedDyads (familyRawScale F s X QK QP) (16*T) then literalDyadicBlock (F.reflected K hK S) D s hc (reflectedExponent jF) (slotIndices φ (PrimeIndex K) σ) (CompletedHeight.normTwistedSource W θ) X u i else 0‖≤ C*(1+‖θ‖)^degree*(Ideal.absNorm (∏ i,(F.reflected K hK S).ideal i):ℝ)*T^(-(A:ℝ))* (literalRawScale (F.reflected K hK S) s X^2)⁻¹ by
          apply le_trans ?_ (hbound _ D s hc hN hbase hchar _ (show ∀ i : φ ⊕ PrimeIndex K ⊕ σ, reflectedExponent jF i<6 by
                  intro i
                  rcases i with f | k | p
                  · exact hj f
                  · norm_num [reflectedExponent]
                  positivity)
                (slotIndices φ (PrimeIndex K) σ) u θ X T hX hT
                _ hcut)
          apply le_of_eq
          congr 1
          apply tsum_congr
          simp).trans
      have hnorm := reflected_norm_le_centers F K hK S QK QP hKr hPr
      gcongr
  refine ⟨degree,C,hC,?_⟩
  intro φ σ _ _ F K hK S jF Pset D s hc hN hbase hchar hj hprod u θ X T QK QP r aw hX hT hQK hQP hKr hPr hr haw
  let L := {P : Pset // IsCoprime K P.val}
  let block := fun (P : L) i => literalDyadicBlock (F.reflected K hK (S P.val.val))
    (D P.val P.property) s hc (reflectedExponent jF) (slotIndices φ (PrimeIndex K) σ)
    (CompletedHeight.normTwistedSource W θ) X u i
  let J := retainedDyads (familyRawScale F s X QK QP) (16*T)
  have hj' : ∀ i : φ ⊕ PrimeIndex K ⊕ σ, reflectedExponent jF i<6 := by
    intro i
    rcases i with f | k | p
    · exact hj f
    · norm_num [reflectedExponent]
    positivity
  have hs (P : L) : Summable (block P) :=
    literalDyadicBlock_summable (F.reflected K hK (S P.val.val)) (D P.val P.property) s hc hN hbase
      (hchar P.val.val P.val.property) (reflectedExponent jF) hj' (slotIndices φ (PrimeIndex K) σ)
      (CompletedHeight.normTwistedSource W θ) lo hi hlo
      ((CompletedHeight.normTwistedSource_support W θ).trans hWs) (by
          rw [←show CompletedHeight.uniformTwistedSchwartz W lo hi hlo hWs hW θ = CompletedHeight.normTwistedSource W θ by
              funext x
              exact CompletedHeight.uniformTwistedSchwartz_apply W lo hi hlo hWs hW θ x]
          fun_prop) X hX u
  have he (P : L) : ‖ ∑' i,block P i -∑ i∈J,block P i‖≤
      C*(1+‖θ‖)^degree*((Ideal.absNorm (∏ i,F.ideal i):ℝ)*QK*QP)*
        T^(-(A:ℝ))*(familyRawScale F s X QK QP^2)⁻¹ := by
    rw [tsum_sub_finset_eq_tail (block P) (hs P) J]
    apply le_trans ?_ (hbound F K hK _ (D P.val P.property) s hc hN hbase
          (hchar P.val.val P.val.property) jF hj u θ X T QK QP hX hT hQK hQP hKr
          (by rw [hprod P.val.val P.val.property]; exact hPr P.val.val P.val.property))
    apply le_of_eq
    congr 1
    apply tsum_congr
    intro i
    by_cases hi : i∈J <;> simp [J] at hi ⊢ <;> simp [hi,block]
  have hw (P : L) : ‖r K*aw P.val.val‖≤1 := by
    rw [norm_mul]
    exact (mul_le_mul hr (haw P.val.val P.val.property) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  change ‖ ∑' i,∑ P : L,r K*aw P.val.val*block P i -∑ i∈J,∑ P : L,r K*aw P.val.val*block P i‖≤_
  apply (finite_weighted_truncation_norm block _ J _ hs hw he).trans
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast (Fintype.card_subtype_le (fun P => IsCoprime K P.val)).trans_eq (Fintype.card_coe Pset)
  · positivity
