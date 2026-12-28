module

public import OAI.NumberTheory.DirichletL.Descent.CubeSource

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic SecondPassArithmetic InverseSecondFibers

open scoped Classical

open InverseInitialArithmetic (sourceIdeal sourceIdeal_injective)

noncomputable section

@[ext] structure MarkedSecondSource (ι : Type*) (Jo Jn : ℕ) where
  cube : CubeCoordinates ι
  firstCommon : Finset ι
  firstDivisor : Finset ι
  second : SecondExpansionData ι
  quotient : Ideal Eis
  oldAssigned : Fin Jo → SmoothMobiusCorrection.PrimeIdeal
  newAssigned : Fin Jn → ι

variable {ι : Type*} [DecidableEq ι] (p : ι → Eis)
  [∀ i, (Ideal.span {p i}).IsMaximal]

def markedSecondOriginal {Jo Jn } (x : MarkedSecondSource ι Jo Jn)  :=
  cubeSecondSource p x.cube.support x.firstCommon x.firstDivisor
    x.second.sourceCommon x.second.divisor x.second.overlap
    x.cube.leftExponent x.cube.rightExponent x.cube.leftBit x.cube.rightBit
    x.quotient x.second.frequency x.oldAssigned x.newAssigned

variable (hp : ∀ i, p i ≠ 0)
include hp

section
variable (hinj : Function.Injective (fun i => Ideal.span {p i})) {Jo Jn : ℕ}
include hinj

theorem markedSecondOriginal_injOn :
    Set.InjOn (markedSecondOriginal (Jo:=Jo) (Jn:=Jn) p) {x | x.cube.Admissible} := by
  intro x hx y hy hxy
  apply MarkedSecondSource.ext (by
      apply cubeDivisorKey_injective_on_product p hp hinj hx hy
      · simpa only [markedSecondOriginal,cubeSecondSource,cubeProductIdeal] using
          congrArg (fun z => z.b1*z.b2) hxy
      · funext i
        fin_cases i
        · simpa [markedSecondOriginal,cubeSecondSource,cubeDivisorKey] using
            congrArg SecondOriginalSource.b1 hxy
        · simpa [markedSecondOriginal,cubeSecondSource,cubeDivisorKey] using
            congrArg SecondOriginalSource.A1 hxy
        · simpa [markedSecondOriginal,cubeSecondSource,cubeDivisorKey] using
            congrArg SecondOriginalSource.A2 hxy)
  · exact sourceIdeal_injective p hinj (congrArg SecondOriginalSource.C hxy)
  · exact sourceIdeal_injective p hinj (congrArg SecondOriginalSource.dK hxy)
  · apply SecondExpansionData.ext
    · exact congrArg SecondOriginalSource.common hxy
    · exact congrArg SecondOriginalSource.divisor hxy
    · exact congrArg SecondOriginalSource.overlap hxy
    · exact congrArg SecondOriginalSource.frequency hxy
  · exact congrArg SecondOriginalSource.quotient hxy
  · exact congrArg SecondOriginalSource.oldAssigned hxy
  · exact congrArg SecondOriginalSource.newAssigned hxy

theorem markedSecondTuple_injOn (u v) :
    Set.InjOn (fun x : MarkedSecondSource ι Jo Jn => originalSecondTuple p u v (markedSecondOriginal p x))
      {x | x.cube.Admissible} := by
  intro x hx y hy he
  exact markedSecondOriginal_injOn p hp hinj hx hy
    (originalSecondTuple_injective p hinj u v he)

end

theorem actual_marked_second_source_fiber
    (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i - 1)
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hinj : Function.Injective (fun i => Ideal.span {p i}))
    {Jo Jn } (u v) (source : Finset (MarkedSecondSource ι Jo Jn))
    (ha : ∀ x ∈ source, x.cube.Admissible)
    (hCB : ∀ x ∈ source, Disjoint x.firstCommon x.cube.support)
    (hD : ∀ x ∈ source, x.firstDivisor ⊆ x.firstCommon∪x.cube.support)
    (hE : ∀ x ∈ source, x.second.divisor ⊆ x.second.sourceCommon)
    (hold : ∀ x ∈ source, ∀ i, (x.oldAssigned i).val ∣
      sourceIdeal p x.cube.support*sourceIdeal p x.firstCommon*x.quotient)
    (hnew : ∀ x ∈ source, ∀ i, x.newAssigned i ∈ x.second.sourceCommon∪x.second.overlap)
    (γ : OuterTriple) (f) (k)
    (hf : f ≠ 0) (hq : γ.q0 ≠ 0) (ht : γ.quotient ≠ 0) (hr : γ.residual ≠ 0)
    (K) (ho : Jo ≤ 2*K) (hn : Jn ≤ 2*K) :
    (source.filter (fun x => secondChild (originalSecondTuple p u v (markedSecondOriginal p x)) = (γ,f,k))).card ≤
      (IdealMobiusDivisorSum.idealDivisors f).card^(9+4*K) *
      (IdealMobiusDivisorSum.idealDivisors γ.q0).card^(5+2*K) *
      (IdealMobiusDivisorSum.idealDivisors γ.quotient).card^(2*K) *
      (IdealMobiusDivisorSum.idealDivisors γ.residual).card^(2*K) := by
  classical
  let encode := fun x : MarkedSecondSource ι Jo Jn => originalSecondTuple p u v (markedSecondOriginal p x)
  let S := source.filter (fun x => secondChild (encode x) = (γ,f,k))
  have hvalid : ∀ x ∈ source,
      Valid (encode x) (secondChild (encode x)).1 (secondChild (encode x)).2.1 (secondChild (encode x)).2.2 := by
    intro x hx
    exact originalSecondTuple_valid p hp hpr u v (markedSecondOriginal p x)
      (show SecondOriginalValid (cubeSecondSource p x.cube.support x.firstCommon x.firstDivisor x.second.sourceCommon x.second.divisor x.second.overlap x.cube.leftExponent x.cube.rightExponent x.cube.leftBit x.cube.rightBit x.quotient x.second.frequency x.oldAssigned x.newAssigned) by
            have hv := x.cube.support_pos
            constructor
            · change Ideal.span {OAI.FirstPassCubeLabels.squarefreeLabel p x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i)} *
                  Ideal.span {OAI.FirstPassCubeLabels.j2Label p x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit} = _
              rw [Ideal.span_singleton_mul_span_singleton,←OAI.FirstPassCubeLabels.jLabel_eq_squarefree_mul_j2]
              rfl
            · simpa only [cubeSecondSource,pow_two,←Ideal.span_singleton_mul_span_singleton] using congrArg (fun a : Eis => (Ideal.span {a} : Ideal Eis))
                      (OAI.FirstPassCubeLabels.cube_pair_product_decomposition p x.cube.support x.cube.leftExponent x.cube.rightExponent x.cube.leftBit x.cube.rightBit hv)
            · exact (aLabel_dvd_cubeSupport p x.cube.support x.cube.leftBit).trans (cubeSupport_dvd_radical p hcop x.cube.support x.cube.leftExponent x.cube.rightExponent hv)
            · exact (aLabel_dvd_cubeSupport p x.cube.support x.cube.rightBit).trans (cubeSupport_dvd_radical p hcop x.cube.support x.cube.leftExponent x.cube.rightExponent hv)
            · have hd := InverseInitialArithmetic.sourceIdeal_dvd p x.firstDivisor (x.firstCommon∪x.cube.support) (hD x hx)
              rw [OAI.SevenEighths.InverseInitialArithmetic.sourceIdeal_union p x.firstCommon x.cube.support (hCB x hx)] at hd
              exact hd.trans (mul_dvd_mul_left _ (cubeSupport_dvd_radical p hcop x.cube.support x.cube.leftExponent x.cube.rightExponent hv))
            · change OAI.CompletedGauss.primaryGenerator (sourceIdeal p x.firstDivisor) ≠ 0
              rw [OAI.SevenEighths.InverseInitialArithmetic.sourceIdeal_gen p hp hpr]
              exact Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
            · exact hE x hx
            · exact fun i => by
                have hb := span_dvd_of_element_dvd (cubeRadical_dvd_jLabel_b0 p x.cube.support (fun i => x.cube.leftExponent i + x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit hv)
                rw [←Ideal.span_singleton_mul_span_singleton,mul_comm (Ideal.span {OAI.FirstPassCubeLabels.jLabel p x.cube.support (fun i => x.cube.leftExponent i + x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit})] at hb
                exact ((hold x hx) i).trans (mul_dvd_mul_right (mul_dvd_mul_right hb _) _)
            · exact hnew x hx)
  have hi : Set.InjOn encode S := by
    intro x hx y hy he
    exact markedSecondTuple_injOn p hp hinj u v
      (ha x (Finset.mem_filter.mp hx).1) (ha y (Finset.mem_filter.mp hy).1) he
  have hb := show (S.image encode).card ≤ (OAI.IdealMobiusDivisorSum.idealDivisors f).card^(9+4*K) * (OAI.IdealMobiusDivisorSum.idealDivisors γ.q0).card^(5+2*K) * (OAI.IdealMobiusDivisorSum.idealDivisors γ.quotient).card^(2*K) * (OAI.IdealMobiusDivisorSum.idealDivisors γ.residual).card^(2*K) by
      have hT : ∀ x ∈ S.image encode, Valid x γ f k := (by grind)
      apply (show (S.image encode).card ≤ (OAI.IdealMobiusDivisorSum.idealDivisors f).card^(9+Jo+Jn) * (OAI.IdealMobiusDivisorSum.idealDivisors γ.q0).card^(5+Jo) * (OAI.IdealMobiusDivisorSum.idealDivisors γ.quotient).card^Jo * (OAI.IdealMobiusDivisorSum.idealDivisors γ.residual).card^Jn by
          let df := (OAI.IdealMobiusDivisorSum.idealDivisors f).card
          let dq := (OAI.IdealMobiusDivisorSum.idealDivisors γ.q0).card
          let dt := (OAI.IdealMobiusDivisorSum.idealDivisors γ.quotient).card
          let dr := (OAI.IdealMobiusDivisorSum.idealDivisors γ.residual).card
          have hqf := OAI.SevenEighths.InverseInitialFibers.divisor_card_mul_le _ _ hq hf
          have hsq : (OAI.IdealMobiusDivisorSum.idealDivisors ((γ.q0*f)^2)).card ≤ (dq*df)^2 :=
            (divisor_card_sq_le _ (mul_ne_zero hq hf)).trans (Nat.pow_le_pow_left hqf 2)
          have hold : (OAI.IdealMobiusDivisorSum.idealDivisors (γ.q0*f*γ.quotient)).card ≤ dq*df*dt :=
            (OAI.SevenEighths.InverseInitialFibers.divisor_card_mul_le _ _ (mul_ne_zero hq hf) ht).trans (Nat.mul_le_mul_right _ hqf)
          have hnew : (OAI.IdealMobiusDivisorSum.idealDivisors (f*γ.residual)).card ≤ df*dr := OAI.SevenEighths.InverseInitialFibers.divisor_card_mul_le _ _ hf hr
          apply (show (S.image encode).card ≤ (OAI.IdealMobiusDivisorSum.idealDivisors f).card^4 * (OAI.IdealMobiusDivisorSum.idealDivisors ((γ.q0*f)^2)).card * (OAI.IdealMobiusDivisorSum.idealDivisors (γ.q0*f)).card^3 * (OAI.IdealMobiusDivisorSum.idealDivisors (γ.q0*f*γ.quotient)).card^Jo * (OAI.IdealMobiusDivisorSum.idealDivisors (f*γ.residual)).card^Jn by
              let D := OAI.IdealMobiusDivisorSum.idealDivisors f
              let E := OAI.IdealMobiusDivisorSum.idealDivisors ((γ.q0*f)^2)
              let F := OAI.IdealMobiusDivisorSum.idealDivisors (γ.q0*f)
              let A := OAI.IdealMobiusDivisorSum.idealDivisors (γ.q0*f*γ.quotient)
              let B := OAI.IdealMobiusDivisorSum.idealDivisors (f*γ.residual)
              let Target := (Fin 4 → D) × E × (Fin 3 → F) × (Fin Jo → A) × (Fin Jn → B)
              let encode (x : (S.image encode)) : Target :=
                (fun i => ⟨x.val.core ⟨i.val, by omega⟩,
                  (OAI.IdealMobiusDivisorSum.mem_idealDivisors hf).mpr (core_dvd_label (hT x.val x.property) i)⟩,
                ⟨x.val.core 4, (OAI.IdealMobiusDivisorSum.mem_idealDivisors (pow_ne_zero 2 (mul_ne_zero hq hf))).mpr
                  (cube_factor_dvd_target (hT x.val x.property))⟩,
                fun i => ⟨x.val.core ⟨i.val+5, by omega⟩,
                  (OAI.IdealMobiusDivisorSum.mem_idealDivisors (mul_ne_zero hq hf)).mpr (core_dvd_outer_label (hT x.val x.property) i)⟩,
                fun i => ⟨(x.val.oldAssigned i).val,
                  (OAI.IdealMobiusDivisorSum.mem_idealDivisors (mul_ne_zero (mul_ne_zero hq hf) ht)).mpr
                    ((hT x.val x.property).old_dvd i)⟩,
                fun i => ⟨(x.val.newAssigned i).val,
                  (OAI.IdealMobiusDivisorSum.mem_idealDivisors (mul_ne_zero hf hr)).mpr ((hT x.val x.property).new_dvd i)⟩)
              simpa only [Target, D, E, F, A, B, Fintype.card_coe, Fintype.card_prod,
                Fintype.card_fun, Fintype.card_fin, Nat.mul_assoc] using Fintype.card_le_of_injective encode (by
                    intro x y he
                    apply Subtype.ext
                    apply valid_key_injective γ f k hf hq (hT x.val x.property) (hT y.val y.property)
                    · funext i
                      fin_cases i
                      · exact congrArg (fun z => (z.1 0).val) he
                      · exact congrArg (fun z => (z.1 1).val) he
                      · exact congrArg (fun z => (z.1 2).val) he
                      · exact congrArg (fun z => (z.1 3).val) he
                      · grind
                      · exact congrArg (fun z => (z.2.2.1 0).val) he
                      · exact congrArg (fun z => (z.2.2.1 1).val) he
                      · exact congrArg (fun z => (z.2.2.1 2).val) he
                    · funext i
                      apply Subtype.ext
                      exact congrArg (fun z => (z.2.2.2.1 i).val) he
                    · funext i
                      apply Subtype.ext
                      exact congrArg (fun z => (z.2.2.2.2 i).val) he)).trans
          calc
            _ ≤ df^4 * (dq*df)^2 * (dq*df)^3 * (dq*df*dt)^Jo * (df*dr)^Jn := by
              gcongr
            _ = _ := by
              ring).trans
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (pow_le_pow_right₀ (OAI.SevenEighths.InverseInitialFibers.divisor_card_pos f hf) (by omega))
        (pow_le_pow_right₀ (OAI.SevenEighths.InverseInitialFibers.divisor_card_pos γ.q0 hq) (by omega)))
        (pow_le_pow_right₀ (OAI.SevenEighths.InverseInitialFibers.divisor_card_pos γ.quotient ht) ho))
        (pow_le_pow_right₀ (OAI.SevenEighths.InverseInitialFibers.divisor_card_pos γ.residual hr) hn)
  grind
