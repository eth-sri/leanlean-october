module

public import OAI.NumberTheory.DirichletL.Reflection.Shape
public import OAI.NumberTheory.DirichletL.Reflection.WeightedMeasurable

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CubicEisenstein CanonicalQuadraticSieve
universe u v
variable {φ : Type u} {σ : Type v} [Fintype φ] [Fintype σ] {N a c : Eis} {mode : Bool}

structure SectorArithmetic (F : PrimeFamily φ) (rows Pset : EisIdeals)
    (S : EisIdeal→PrimeFamily σ) (hrows : ∀ K∈rows, Admissible K)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c≠0) where
  referenceIndex : Type (max u v)
  [referenceFintype : Fintype referenceIndex]
  referencePrimes : PrimeFamily referenceIndex
  referenceArithmetic : ControlledStratumArithmetic referencePrimes.generator N a c mode
  completion : ∀ K : rows, ∀ P : Pset, IsCoprime K.val P.val →
    ControlledStratumArithmetic (F.reflected K.val (hrows K.val K.property) <| S P.val).generator N a c mode
  fixedFactor_eq : ∀ K P hp, (completion K P hp).fixedFactor=referenceArithmetic.fixedFactor
  cuspColumn_eq : ∀ K P hp u m n b,
    actualCuspColumn (completion K P hp) s hc u m n b=actualCuspColumn referenceArithmetic s hc u m n b

attribute [instance] SectorArithmetic.referenceFintype

end

section
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve

@[simp] lemma shapeArgument_one : shapeArgument (1:Eis)=1 := by
  simp [shapeArgument,Ideal.span_singleton_one]

lemma stratumShapeFactor_mul_one {H : Matrix.SpecialLinearGroup (Fin 2) Eis}
    (s : FixedCuspShape H) (c r : Eis) :
    s.stratumShapeFactor (c*r)=s.stratumShapeFactor c*shapeArgument r := by
  simpa using stratumShapeFactor_mul s c r 1

section
variable {φ : Type*} [Fintype φ] {H : Matrix.SpecialLinearGroup (Fin 2) Eis}
  (s : FixedCuspShape H) (c : Eis) (F : PrimeFamily φ)

lemma primeFamily_primary_product_ne_zero :
    primaryGenerator (∏ i,F.ideal i)≠0 := by
  rw [←F.generator_product]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => F.generator_ne_zero i

lemma stratumShapeFactor_frozen_norm :
    ‖s.stratumShapeFactor <| c*primaryGenerator (∏ i,F.ideal i)‖=‖s.stratumShapeFactor c‖ := by
  rw [stratumShapeFactor_mul_one,norm_mul,shapeArgument_norm _ <| primeFamily_primary_product_ne_zero F,mul_one]

end

lemma row_shape_weight_norm (r : EisIdeal→ℂ) (K : EisIdeal) (hK : Admissible K) :
    ‖r K*shapeArgument (primaryGenerator K)‖=‖r K‖ := by
  rw [norm_mul,shapeArgument_norm _ <| PrimaryIdealUnitReindex.primaryGenerator_ne_zero_of_good_factors K hK.1 fun P hP => hK.2.2 P hP |>.1,mul_one]

lemma slot_shape_weight_norm (aw : EisIdeal→ℂ) (P : EisIdeal) (hP : CubicSieve.Admissible P) :
    ‖aw P*shapeArgument (primaryGenerator P)‖=‖aw P‖ := by
  rw [norm_mul,shapeArgument_norm _ hP.2,mul_one]

end
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseMoment
universe u v
variable {Ω : Type*} [MeasurableSpace Ω] {N a c : Eis} {mode : Bool}

variable (ε : ℝ) (hε : 0 < ε)
include hε

theorem bounded_column_hybrid_energy_extracted_type_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ : Type u} [Fintype φ], ∀ X Y B L : ℝ, 1 ≤ X → 1 ≤ L →
    ∀ (F : PrimeFamily φ), Pairwise (Function.onFun IsCoprime F.ideal) →
    ∀ (jF : φ → ℕ) (e : φ → Fin 3) (A : EisIdeal → EisIdeal → ℂ),
      (∀ n b, ‖A n b‖ ≤ 1) →
    ∀ (rows nset bset Pset : EisIdeals) (aP : EisIdeal → ℂ),
      (∀ K ∈ rows, Admissible K ∧ 𝒩 K ≤ X) →
      (∀ n ∈ nset, CubicSieve.Admissible n ∧ 𝒩 n ≤ Y) →
      (∀ b ∈ bset, primaryGenerator b ≠ 0 ∧ 𝒩 b ≤ B) →
      (∀ P ∈ Pset, CubicSieve.Admissible P ∧ L ≤ 𝒩 P ∧ 𝒩 P ≤ 2*L) →
      (∀ P ∈ Pset, ‖aP P‖ ≤ 1) →
      let Yq := extractedDualScale (frozenExtracted F jF e 1) Y
      let Bq := extractedDualScale (frozenExtracted F jF e 2) B
      (∑ K ∈ rows, ‖hybridRow Pset nset bset aP
        (frozenBranchColumn F jF e A) K‖^2) ≤
      frozenBranchScale F jF e^2*
        (C*(X*Yq*Bq*L)^ε*(X+Yq*Bq)*Bq*(Yq+L+(Yq*L) ^ᵣ (2/3))) := by
  obtain ⟨C,hC,he⟩ := hybridRow_energy ε hε
  refine ⟨C,hC,?_⟩
  intro φ _ X Y B L hX hL F hF jF e A hA rows nset bset Pset aP hrows hn hb hP ha
  let D1 := frozenExtracted F jF e 1
  let D2 := frozenExtracted F jF e 2
  let Yq := extractedDualScale D1 Y
  let Bq := extractedDualScale D2 B
  have hD1 := frozenExtracted_ne_zero F jF e 1
  have hD2 := frozenExtracted_ne_zero F jF e 2
  have hnq : ∀ n ∈ quotientSupport D1 nset, CubicSieve.Admissible n ∧ 𝒩 n ≤ Yq := fun n hn' => ⟨quotientSupport_cubic_admissible D1 hD1 nset (fun n h => hn n h |>.1) n hn',
      quotientSupport_norm_div D1 hD1 nset Y (fun n h => hn n h |>.2) n hn' |>.trans <| le_max_right _ _⟩
  have hbq : ∀ b ∈ quotientSupport D2 bset, primaryGenerator b ≠ 0 ∧ 𝒩 b ≤ Bq := by
    intro b hb'
    have hsource := hb (D2*b) <| mem_quotientSupport D2 b hD2 bset |>.mp hb'
    rw [primaryGenerator_mul] at hsource
    exact ⟨mul_ne_zero_iff.mp hsource.1 |>.2,
      quotientSupport_norm_div D2 hD2 bset B (fun b h => hb b h |>.2) b hb' |>.trans <| le_max_right _ _⟩
  have hacoeff : ∀ P ∈ Pset, ‖aP P*extractedSlotFactor D1 D2 P‖ ≤ 1 := by
    intro P hP'
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha P hP') |>.trans <| extractedSlotFactor_norm_le_one D1 D2 P
  have hh := he X Yq Bq L hX (le_max_left _ _) (le_max_left _ _) hL rows
    (quotientSupport D1 nset) (quotientSupport D2 bset) Pset
    (fun P => aP P*extractedSlotFactor D1 D2 P)
    (extractedFrozenColumn F jF e A)
    hrows hnq hbq hP hacoeff fun n _ b _ => extractedFrozenColumn_norm_le_one F jF e A hA n b
  apply le_trans (Finset.sum_le_sum fun K hK => ?_)
    ((by rw [← Finset.mul_sum]; gcongr) :
      (∑ K ∈ rows, frozenBranchScale F jF e^2*
        ‖hybridRow Pset (quotientSupport D1 nset) (quotientSupport D2 bset)
          (fun P => aP P*extractedSlotFactor D1 D2 P)
          (extractedFrozenColumn F jF e A) K‖^2) ≤ _)
  rw [hybridRow_frozen_extraction F hF jF e _ nset bset Pset
    (fun n h => hn n h |>.1.2) (fun b h => hb b h |>.1) aP K (hrows K hK).1
    fun P h => hP P h |>.1.2]
  have hp := frozenBranchScale_pos F jF e
  have hs := extractedRowFactor_norm_le_one D1 D2 K
  have hs2 : ‖extractedRowFactor D1 D2 K‖^2 ≤ 1 := by
    have h0 := norm_nonneg <| extractedRowFactor D1 D2 K
    nlinarith
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_pow]
  change frozenBranchScale F jF e^2*‖extractedRowFactor D1 D2 K‖^2* _ ≤ _
  bound

theorem actual_weighted_reflected_branch_energy_type_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ : Type u} {σ : Type v} [Fintype φ] [Fintype σ], ∀ (X Y B L : ℝ), 1 ≤ X → 1 ≤ Y → 1 ≤ B → 1 ≤ L →
    ∀ (F : PrimeFamily φ) (jF : φ → ℕ) (e : φ → Fin 3)
      (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)
      (hc : c ≠ 0), (9:Eis)*c ∣ N →
      (if mode then λ₀^2 ∣ a-1 else λ₀^2 ∣ c-1) → IsCoprime a c →
      Pairwise (Function.onFun IsCoprime F.ideal) →
      (∀ f, IsCoprime ⟮N⟯ <| F.ideal f) →
      (∀ f, ringChar (Eis ⧸ F.ideal f) ≠ 2) → (∀ f, jF f < 6) →
    ∀ {ι : Type*} [Fintype ι] (G0 : PrimeFamily ι)
      (D0 : ControlledStratumArithmetic G0.generator N a c mode)
      (u : Eisˣ) (m : ℕ) (rows nset bset Pset : EisIdeals)
      (S : EisIdeal → PrimeFamily σ)
      (r aw : EisIdeal → ℂ) (w : EisIdeal → EisIdeal → ℂ),
      (∀ K ∈ rows, Admissible K ∧ 𝒩 K ≤ X) →
      (∀ K ∈ rows, (∀ f, IsCoprime (F.ideal f) K) ∧ IsCoprime ⟮N⟯ K) →
      (∀ P ∈ Pset, (∏ i, (S P).ideal i) = P) →
      (∀ P ∈ Pset, Pairwise (Function.onFun IsCoprime (F.sum <| S P).ideal)) →
      (∀ P ∈ Pset, ∀ i, IsCoprime ⟮N⟯ <| F.sum (S P) |>.ideal i) →
      (∀ P ∈ Pset, ∀ i, ringChar (Eis ⧸ (F.sum <| S P).ideal i) ≠ 2) →
      (∀ n ∈ nset, CubicSieve.Admissible n ∧ 𝒩 n ≤ Y) →
      (∀ b ∈ bset, primaryGenerator b ≠ 0 ∧ 𝒩 b ≤ B) →
      (∀ P ∈ Pset, CubicSieve.Admissible P ∧ L ≤ 𝒩 P ∧ 𝒩 P ≤ 2*L) →
      (∀ K ∈ rows, ‖r K‖ ≤ 1) → (∀ P ∈ Pset, ‖aw P‖ ≤ 1) → (∀ n b, ‖w n b‖ ≤ 1) →
      let Yq := extractedDualScale (frozenExtracted F jF e 1) Y
      let Bq := extractedDualScale (frozenExtracted F jF e 2) B
      (∑ K ∈ rows, ‖weightedReflectedBranchHybridRow F jF e S s D0.fixedFactor
        (actualCuspColumn D0 s hc u m) r aw w u m Pset nset bset K‖^2) ≤
      frozenBranchScale F jF e^2*
        (C*(X*Yq*Bq*L)^ε*(X+Yq*Bq)*Bq*(Yq+L+(Yq*L) ^ᵣ (2/3))) := by
  obtain ⟨C,hC,he⟩ := bounded_column_hybrid_energy_extracted_type_uniform  ε hε
  refine ⟨C,hC,?_⟩
  intro φ σ _ _ X Y B L hX _hY _hB hL F jF e s hc hN hbase hac hF hNF hcharF hj
    ι _ G0 D0 u m rows nset bset Pset S r aw w hrows hrowcop _hproducts hScop hSN hSchar hn hb hP hr haw hw
  have hfrozen :=
    actualFrozenPhase_norm_le_one F jF D0.fixedFactor (D0.fixedFactor_norm hN G0.generator_product_primary hbase).le
      s hc hN hbase hac hF hNF hcharF hj u m
  have hrow (K : EisIdeal) (hK : K ∈ rows) : ‖actualRowPhaseExtension F jF s u m K‖ ≤ 1 := by
    rw [actualRowPhaseExtension,dite_eq_left (hrows K hK).1]
    exact actualRowPhase_norm_le_one F K (hrows K hK).1 jF s hc hN hbase hac hF
      (hrowcop K hK).1 hNF (hrowcop K hK).2 hcharF u m
  have hslot (P : EisIdeal) (hP : P ∈ Pset) : ‖actualSlotPhase F (S P) jF s u m*aw P‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (two_block_phase_bounds F (S P) jF s hc hN hbase hac (hScop P hP) (hSN P hP) (hSchar P hP) u m).2 |>.trans
      <| haw P hP
  apply le_trans (Finset.sum_le_sum fun K hK => ?_)
    <| he X Y B L hX hL F hF jF e (fun n b => actualCuspColumn D0 s hc u m n b*w n b) (actualCuspWeightedColumn_norm_le_one G0 D0 s hc u m w hw)
      rows nset bset Pset (fun P => actualSlotPhase F (S P) jF s u m*aw P) hrows hn hb hP hslot
  have hphase : ‖(-1:ℂ)^Fintype.card σ*actualFrozenPhase F jF D0.fixedFactor s u m*
      actualRowPhaseExtension F jF s u m K*r K‖ ≤ 1 := by
    simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (mul_le_of_le_one_left (norm_nonneg _) hfrozen |>.trans <| hrow K hK) |>.trans <| hr K hK
  have hphase0 := norm_nonneg <| (-1:ℂ)^Fintype.card σ*actualFrozenPhase F jF D0.fixedFactor s u m*
      actualRowPhaseExtension F jF s u m K*r K
  rw [weightedReflectedBranchHybridRow,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _) |>.trans_eq <| one_mul _

end OAI.SevenEighths.InverseReflectedPhase
