module

public import OAI.NumberTheory.DirichletL.Reflection.ExtractedEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve

def SourcePair (rows Pset : EisIdeals) :=
  {x : rows × Pset // IsCoprime x.1.val x.2.val}

variable {φ σ : Type*} [Fintype φ] [Fintype σ]

theorem exists_source_pair_templates (F : PrimeFamily φ)
    (rows Pset : EisIdeals) (S : EisIdeal → PrimeFamily σ)
    (hrows : ∀ K ∈ rows, Admissible K)
    (hprod : ∀ P ∈ Pset, (∏ i, (S P).ideal i)=P)
    (N a c : Eis) (mode : Bool)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)
    (hc : c ≠ 0) (hN : (9:Eis)*c ∣ N)
    (hbase : if mode then λ₀^2 ∣ a-1 else λ₀^2 ∣ c-1) (hac : IsCoprime a c)
    (hF : Pairwise <| Function.onFun IsCoprime F.ideal)
    (hNF : ∀ f, IsCoprime ⟮N⟯ <| F.ideal f)
    (hrowcop : ∀ K ∈ rows, (∀ f, IsCoprime (F.ideal f) K) ∧ IsCoprime ⟮N⟯ K)
    (hScop : ∀ P ∈ Pset, Pairwise (Function.onFun IsCoprime (F.sum <| S P).ideal))
    (hSN : ∀ P ∈ Pset, ∀ i, IsCoprime ⟮N⟯ <| (S P).ideal i) :
    ∃ E : ∀ x : SourcePair rows Pset,
      ControlledStratumArithmetic
        (F.reflected x.val.1.val (hrows x.val.1.val x.val.1.property) <| S x.val.2.val).generator N a c mode,
      ∃ (κ : ((Eis ⧸ ⟮N^2⟯) × (Eis ⧸ ⟮N^2⟯)) → ℂ)
        (A : ((Eis ⧸ ⟮N^2⟯) × (Eis ⧸ ⟮N^2⟯)) →
          Eisˣ → ℕ → EisIdeal → EisIdeal → ℂ),
        (∀ q, ‖κ q‖ ≤ 1) ∧ (∀ q u m n b, ‖A q u m n b‖ ≤ 1) ∧
        (∀ x, (E x).fixedFactor = κ (separateSector N (primaryGenerator x.val.1.val)
          <| primaryGenerator x.val.2.val)) ∧
        ∀ x u m n b, actualCuspColumn (E x) s hc u m n b =
          A (separateSector N (primaryGenerator x.val.1.val) <| primaryGenerator x.val.2.val) u m n b := by
  let G := fun x : SourcePair rows Pset =>
    F.reflected x.val.1.val (hrows x.val.1.val x.val.1.property) <| S x.val.2.val
  have hpair (x : SourcePair rows Pset) : Pairwise <| Function.onFun IsCoprime (G x).ideal := by
    apply F.reflected_pairwise x.val.1.val (hrows x.val.1.val x.val.1.property) (S x.val.2.val) hF
    · intro i k hik
      change IsCoprime ((F.sum (S x.val.2.val)).ideal <| Sum.inr i)
        <| (F.sum (S x.val.2.val)).ideal <| Sum.inr k
      exact hScop x.val.2.val x.val.2.property <| Sum.inr_injective.ne hik
    · grind
    · exact (hrowcop _ x.val.1.property).1
    · intro f i
      change IsCoprime ((F.sum (S x.val.2.val)).ideal <| Sum.inl f)
        <| (F.sum (S x.val.2.val)).ideal <| Sum.inr i
      exact hScop x.val.2.val x.val.2.property (Sum.inl_ne_inr : (Sum.inl f : φ ⊕ σ) ≠ Sum.inr i)
  have hNp (x : SourcePair rows Pset) : ∀ i, IsCoprime ⟮N⟯ <| (G x).ideal i :=
    F.reflected_period _ _ _ N hNF (hrowcop _ x.val.1.property).2 <| hSN _ x.val.2.property
  apply canonical_bounded_cusp_templates G N a c mode s hc hN hbase hac hpair hNp
    (∏ i, F.ideal i) (·.val.1.val) (·.val.2.val)
  intro x
  rw [PrimeFamily.reflected_product,hprod _ x.val.2.property]

end
open scoped Classical
open ActualEisensteinCubic CubicEisenstein CubicKubota ConcreteTraceCRT CompletedGauss
open CanonicalQuadraticSieve

def shapeArgument (z : Eis) : ℂ := (𝒩 ⟮z⟯:ℂ)/eisEmbedding z^2

lemma shapeArgument_mul (x y : Eis) : shapeArgument (x*y) = shapeArgument x*shapeArgument y := by
  unfold shapeArgument
  rw [← Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,Complex.ofReal_mul,map_mul,mul_pow]
  apply mul_div_mul_comm

lemma shapeArgument_norm (z : Eis) (hz : z ≠ 0) : ‖shapeArgument z‖ = 1 := by
  rw [shapeArgument,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg <| Nat.cast_nonneg _,
    ← eisEmbedding_norm_sq_eq_absNorm_span]
  exact div_self <| pow_ne_zero _ <| norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero hz

lemma stratumShapeFactor_mul {H : Matrix.SpecialLinearGroup (Fin 2) Eis}
    (s : FixedCuspShape H) (c r P : Eis) :
    s.stratumShapeFactor (c*r*P) = s.stratumShapeFactor c*shapeArgument r*shapeArgument P := by
  have he (z : Eis) : s.stratumShapeFactor z =
      -star (levelTwoComplexCharacter s.gamma)*eisEmbedding (s.upper 0 0)^2*shapeArgument z := by
    unfold FixedCuspShape.stratumShapeFactor shapeArgument
    ring
  rw [he <| c*r*P,he c,shapeArgument_mul,shapeArgument_mul]
  ring

lemma actual_shape_separation {φ σ : Type*} [Fintype φ] [Fintype σ]
    {H : Matrix.SpecialLinearGroup (Fin 2) Eis} (s : FixedCuspShape H)
    (F : PrimeFamily φ) (K : EisIdeal) (hK : Admissible K) (S : PrimeFamily σ) (c : Eis) :
    s.stratumShapeFactor (c*∏ i, (F.reflected K hK S).generator i) =
      s.stratumShapeFactor (c*primaryGenerator (∏ i, F.ideal i))*
        shapeArgument (primaryGenerator K)*shapeArgument (primaryGenerator <| ∏ i, S.ideal i) := by
  rw [F.reflected K hK S |>.generator_product,F.reflected_product K hK S,
    primaryGenerator_mul,primaryGenerator_mul,
    show c*(primaryGenerator (∏ i, F.ideal i)*primaryGenerator K*primaryGenerator (∏ i, S.ideal i)) =
    c*primaryGenerator (∏ i, F.ideal i)*primaryGenerator K*primaryGenerator (∏ i, S.ideal i) by ring]
  apply stratumShapeFactor_mul

end OAI.SevenEighths.InverseReflectedPhase
