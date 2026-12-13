module

public import OAI.NumberTheory.DirichletL.Reflection.Canonical

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase.PrimeFamily
open scoped Classical
open CompletedGauss CanonicalQuadraticSieve
variable {ι κ : Type*}

def sum (G : PrimeFamily ι) (H : PrimeFamily κ) : PrimeFamily (ι ⊕ κ) where
  ideal := Sum.elim G.ideal H.ideal
  maximal i := by cases i with | inl i => exact G.maximal i | inr i => exact H.maximal i
  good i := by cases i with | inl i => exact G.good i | inr i => exact H.good i

lemma sum_product [Fintype ι] [Fintype κ] (G : PrimeFamily ι) (H : PrimeFamily κ) :
    (∏ i, (G.sum H).ideal i) = (∏ i, G.ideal i)*(∏ i, H.ideal i) := by
  simp only [sum,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr]

lemma sum_pairwise (G : PrimeFamily ι) (H : PrimeFamily κ)
    (hG : Pairwise <| Function.onFun IsCoprime G.ideal)
    (hH : Pairwise <| Function.onFun IsCoprime H.ideal)
    (hcross : ∀ i k, IsCoprime (G.ideal i) <| H.ideal k) :
    Pairwise <| Function.onFun IsCoprime (G.sum H).ideal := by
  intro i k hik
  cases i with
  | inl i => cases k with
    | inl k => exact hG fun h => hik <| congrArg Sum.inl h
    | inr k => exact hcross i k
  | inr i => cases k with
    | inl k => exact hcross k i |>.symm
    | inr k => exact hH fun h => hik <| congrArg Sum.inr h

section
variable (K : EisIdeal) (hK : Admissible K)
include hK

def residual : PrimeFamily <| PrimeIndex K where
  ideal := fun P => P.val
  maximal _P := inferInstance
  good := admissiblePrimeGood K hK

lemma residual_product :
    (∏ P, (residual K hK).ideal P) = K := admissible_primeIndex_product K hK

lemma residual_dvd (P : PrimeIndex K) : P.val ∣ K :=
  Ideal.dvd_iff_le.mpr <| primeIndex_le K hK.1 P

lemma residual_pairwise :
    Pairwise <| Function.onFun IsCoprime (residual K hK).ideal := by
  intro P Q hPQ
  apply Ideal.isCoprime_of_isMaximal
  intro h
  exact hPQ <| Subtype.ext h

end

variable {φ σ : Type*}

def reflected (F : PrimeFamily φ) (K : EisIdeal) (hK : Admissible K)
    (S : PrimeFamily σ) : PrimeFamily (φ ⊕ (PrimeIndex K ⊕ σ)) := F.sum <| residual K hK |>.sum S

lemma reflected_product [Fintype φ] [Fintype σ]
    (F : PrimeFamily φ) (K : EisIdeal) (hK : Admissible K) (S : PrimeFamily σ) :
    (∏ i, (F.reflected K hK S).ideal i) = (∏ i, F.ideal i)*K*(∏ i, S.ideal i) := by
  rw [reflected,sum_product,sum_product,residual_product]
  ring

lemma reflected_pairwise [Fintype σ]
    (F : PrimeFamily φ) (K : EisIdeal) (hK : Admissible K) (S : PrimeFamily σ)
    (hF : Pairwise <| Function.onFun IsCoprime F.ideal)
    (hS : Pairwise <| Function.onFun IsCoprime S.ideal)
    (hKS : IsCoprime K <| ∏ i, S.ideal i)
    (hFK : ∀ f, IsCoprime (F.ideal f) K)
    (hFS : ∀ f i, IsCoprime (F.ideal f) <| S.ideal i) :
    Pairwise <| Function.onFun IsCoprime (F.reflected K hK S).ideal := by
  apply sum_pairwise F _ hF
  · apply sum_pairwise _ S (residual_pairwise K hK) hS
    intro P i
    exact hKS.of_isCoprime_of_dvd_left (residual_dvd K hK P) |>.of_isCoprime_of_dvd_right
      <| Finset.dvd_prod_of_mem S.ideal <| Finset.mem_univ i
  · intro f i
    cases i with
    | inl P => exact hFK f |>.of_isCoprime_of_dvd_right <| residual_dvd K hK P
    | inr i => exact hFS f i

lemma reflected_period
    (F : PrimeFamily φ) (K : EisIdeal) (hK : Admissible K) (S : PrimeFamily σ) (N : Eis)
    (hF : ∀ f, IsCoprime ⟮N⟯ <| F.ideal f)
    (hK' : IsCoprime ⟮N⟯ K)
    (hS : ∀ i, IsCoprime ⟮N⟯ <| S.ideal i) :
    ∀ i, IsCoprime ⟮N⟯ <| F.reflected K hK S |>.ideal i := by
  intro i
  cases i with
  | inl f => exact hF f
  | inr i => cases i with
    | inl P => exact hK'.of_isCoprime_of_dvd_right <| residual_dvd K hK P
    | inr i => exact hS i

end OAI.SevenEighths.InverseReflectedPhase.PrimeFamily

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CompletedGauss CanonicalQuadraticSieve

def reflectedExponent {φ ρ σ : Type*} (jF : φ → ℕ) : φ ⊕ (ρ ⊕ σ) → ℕ :=
  Sum.elim jF <| Sum.elim (fun _ => 1) fun _ => 0

section
variable (φ ρ σ : Type*)

def frozenIndices [Fintype φ] : Finset (φ ⊕ (ρ ⊕ σ)) :=
  @Finset.image φ (φ ⊕ (ρ ⊕ σ)) (Classical.decEq _) Sum.inl Finset.univ

def residualIndices [Fintype ρ] : Finset (φ ⊕ (ρ ⊕ σ)) :=
  @Finset.image ρ (φ ⊕ (ρ ⊕ σ)) (Classical.decEq _) (Sum.inr ∘ Sum.inl) Finset.univ

def slotIndices [Fintype σ] : Finset (φ ⊕ (ρ ⊕ σ)) :=
  @Finset.image σ (φ ⊕ (ρ ⊕ σ)) (Classical.decEq _) (Sum.inr ∘ Sum.inr) Finset.univ

lemma reflected_indices_partition [Fintype φ] [Fintype ρ] [Fintype σ] :
    Disjoint (residualIndices φ ρ σ) (slotIndices φ ρ σ) ∧
    Disjoint (residualIndices φ ρ σ ∪ slotIndices φ ρ σ) (frozenIndices φ ρ σ) ∧
    residualIndices φ ρ σ ∪ slotIndices φ ρ σ ∪ frozenIndices φ ρ σ = Finset.univ := by
  classical
  simp only [residualIndices, slotIndices, frozenIndices, Finset.disjoint_left,
    Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Function.comp_apply]
  constructor
  · simp_all
  constructor
  · grind
  grind

end

lemma reflected_residual_exponent {φ ρ σ : Type*} [Fintype ρ] (jF : φ → ℕ) :
    ∀ i ∈ residualIndices φ ρ σ, reflectedExponent jF i = 1 := by
  let : DecidableEq (φ ⊕ (ρ ⊕ σ)) := Classical.decEq _
  rintro i hi
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi
  rfl

namespace PrimeFamily

variable {φ σ : Type*} [Fintype φ] [Fintype σ] (F : PrimeFamily φ) (K : EisIdeal)
  (hK : Admissible K) (S : PrimeFamily σ)

lemma reflected_residual_product :
    (∏ i ∈ residualIndices φ (PrimeIndex K) σ,
      ⟮(F.reflected K hK S).generator i⟯) = K := by
  classical
  let : DecidableEq (φ ⊕ (PrimeIndex K ⊕ σ)) := Classical.decEq _
  simp only [generator_span, residualIndices]
  rw [Finset.prod_image (Sum.inr_injective.comp Sum.inl_injective).injOn]
  exact residual_product K hK

lemma reflected_slot_product :
    (∏ i ∈ slotIndices φ (PrimeIndex K) σ,
      ⟮(F.reflected K hK S).generator i⟯) = ∏ i, S.ideal i := by
  classical
  let : DecidableEq (φ ⊕ (PrimeIndex K ⊕ σ)) := Classical.decEq _
  simp only [generator_span, slotIndices]
  rw [Finset.prod_image (Sum.inr_injective.comp Sum.inr_injective).injOn]
  rfl

end PrimeFamily

end

section
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve
variable {φ σ : Type*} [Fintype φ] [Fintype σ]
variable {a c : Eis} {mode : Bool}

variable (F : PrimeFamily φ)

section
variable (K : EisIdeal) (hK : Admissible K) (S : PrimeFamily σ) (jF : φ → ℕ)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (u : Eisˣ) (m : ℕ)

def actualRowPhase : ℂ :=
  sourceRowPhase s (F.sum <| PrimeFamily.residual K hK).generator_ne_zero
    (F.sum <| PrimeFamily.residual K hK).generator_good (Sum.elim jF fun _ => 1)
    (Finset.univ.image Sum.inr) (Finset.univ.image Sum.inl) u m

def actualSlotPhase : ℂ :=
  sourceSlotPhase s (F.sum S).generator_ne_zero (F.sum S).generator_good
    (Sum.elim jF fun _ => 0) (Finset.univ.image Sum.inr) (Finset.univ.image Sum.inl) u m

end

variable (K : EisIdeal) (hK : Admissible K) (S : PrimeFamily σ) (jF : φ → ℕ)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (u : Eisˣ) (m : ℕ)

omit [Fintype σ] in
theorem sourceRowPhase_eq_actual :
    sourceRowPhase s (F.reflected K hK S).generator_ne_zero
      (F.reflected K hK S).generator_good (reflectedExponent jF)
      (residualIndices φ (PrimeIndex K) σ) (frozenIndices φ (PrimeIndex K) σ) u m =
      actualRowPhase F K hK jF s u m := by
  classical
  let f : φ ⊕ PrimeIndex K → φ ⊕ (PrimeIndex K ⊕ σ) := Sum.elim Sum.inl <| Sum.inr ∘ Sum.inl
  have he := sourceRowPhase_transport s (F.reflected K hK S).generator_ne_zero
    (F.reflected K hK S).generator_good (reflectedExponent jF) f (by
      intro i k h
      cases i <;> cases k <;> simp_all [f])
    (Finset.univ.image Sum.inr) (Finset.univ.image Sum.inl) u m
  have hp : (fun i => F.reflected K hK S |>.generator <| f i) =
      (F.sum <| PrimeFamily.residual K hK).generator := by
    funext i
    cases i <;> rfl
  have hj : (fun i => reflectedExponent jF <| f i) = Sum.elim jF (fun _ => 1) := by
    funext i
    cases i <;> rfl
  have hh := sourceRowPhase_congr_functions s
    (fun i => F.reflected K hK S |>.generator_ne_zero <| f i)
    (fun i => F.reflected K hK S |>.generator_good <| f i)
    (F.sum <| PrimeFamily.residual K hK).generator_ne_zero
    (F.sum <| PrimeFamily.residual K hK).generator_good
    _ _ (Finset.univ.image Sum.inr) (Finset.univ.image Sum.inl) u m hp hj
  rw [he] at hh
  simpa only [actualRowPhase,residualIndices,frozenIndices,Finset.image_image,
    Function.comp_def,f,Sum.elim_inl,Sum.elim_inr] using hh

theorem sourceSlotPhase_eq_actual :
    sourceSlotPhase s (F.reflected K hK S).generator_ne_zero
      (F.reflected K hK S).generator_good (reflectedExponent jF)
      (slotIndices φ (PrimeIndex K) σ) (frozenIndices φ (PrimeIndex K) σ) u m =
      actualSlotPhase F S jF s u m := by
  classical
  let f : φ ⊕ σ → φ ⊕ (PrimeIndex K ⊕ σ) := Sum.elim Sum.inl <| Sum.inr ∘ Sum.inr
  have he := sourceSlotPhase_transport s (F.reflected K hK S).generator_ne_zero
    (F.reflected K hK S).generator_good (reflectedExponent jF) f (by
      intro i k h
      cases i <;> cases k <;> simp_all [f])
    (Finset.univ.image Sum.inr) (Finset.univ.image Sum.inl) u m
  have hp : (fun i => F.reflected K hK S |>.generator <| f i) = (F.sum S).generator := by
    funext i
    cases i <;> rfl
  have hj : (fun i => reflectedExponent jF <| f i) = Sum.elim jF (fun _ => 0) := by
    funext i
    cases i <;> rfl
  have hh := sourceSlotPhase_congr_functions s
    (fun i => F.reflected K hK S |>.generator_ne_zero <| f i)
    (fun i => F.reflected K hK S |>.generator_good <| f i)
    (F.sum S).generator_ne_zero (F.sum S).generator_good
    _ _ (Finset.univ.image Sum.inr) (Finset.univ.image Sum.inl) u m hp hj
  rw [he] at hh
  simpa only [actualSlotPhase,slotIndices,frozenIndices,Finset.image_image,
    Function.comp_def,f,Sum.elim_inl,Sum.elim_inr] using hh

end

section
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseMoment
variable {φ σ : Type*} [Fintype φ] [Fintype σ] {N a c : Eis} {mode : Bool}

variable (F : PrimeFamily φ) (K : EisIdeal) (hK : Admissible K) (S : PrimeFamily σ) (jF : φ → ℕ)
  (D : ControlledStratumArithmetic (F.reflected K hK S).generator N a c mode)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c ≠ 0)
  (hcop : Pairwise <| Function.onFun IsCoprime (F.reflected K hK S).ideal) (u : Eisˣ) (m : ℕ)
  (n b : EisIdeal)

def actualMixedCoefficient : ℂ :=
  s.amplitude u m n b *
    (star D.fixedFactor * ShortDraftCusp.A4BadPhase c hc (D.matrix (fun _ => 1) 1 1) D.U
      (s.modelDualNumerator u m n b)) *
    ∏ i, mixedActiveBracket (F.reflected K hK S).generator_ne_zero
      (F.reflected K hK S).generator_good (reflectedExponent jF)
      (slotIndices φ (PrimeIndex K) σ) D i (s.modelDualNumerator u m n b)

include hcop in
theorem actualMixedCoefficient_factor (hb : primaryGenerator b ≠ 0) :
    actualMixedCoefficient F K hK S jF D s hc u m n b =
      (-1:ℂ)^Fintype.card σ*actualRowPhase F K hK jF s u m*actualSlotPhase F S jF s u m*
        sourceFrozenPhase D s (F.reflected K hK S).generator_ne_zero
          (F.reflected K hK S).generator_good (reflectedExponent jF)
          (frozenIndices φ (PrimeIndex K) σ) u m*
      sourceColumn D s hc (F.reflected K hK S).generator_good (reflectedExponent jF)
        (frozenIndices φ (PrimeIndex K) σ) u m n b *
      (Real.sqrt 𝒩 (∏ i, S.ideal i):ℂ)⁻¹*
      quadraticRow K (primaryGenerator <| n*b)*inverseCubicKernel (∏ i, S.ideal i) n*
      (if IsCoprime (∏ i, S.ideal i) b then 1 else 0)*
      (if IsCoprime K <| ∏ i, S.ideal i then 1 else 0) := by
  classical
  let : DecidableEq (φ ⊕ (PrimeIndex K ⊕ σ)) := Classical.decEq _
  obtain ⟨hRS,hF,hu⟩ := reflected_indices_partition φ (PrimeIndex K) σ
  have hF' : Disjoint (residualIndices φ (PrimeIndex K) σ ∪ slotIndices φ (PrimeIndex K) σ)
      <| frozenIndices φ (PrimeIndex K) σ := by
    simpa only [Finset.disjoint_left,Finset.mem_union] using hF
  have hu' : residualIndices φ (PrimeIndex K) σ ∪ slotIndices φ (PrimeIndex K) σ ∪
      frozenIndices φ (PrimeIndex K) σ = Finset.univ := by
    simpa only [Finset.ext_iff,Finset.mem_union] using hu
  have hcp : Pairwise (Function.onFun IsCoprime
      (⟮(F.reflected K hK S).generator ·⟯)) := by
    simpa only [PrimeFamily.generator_span] using hcop
  have he := mixed_coefficient_hybrid_original_exponents D s
    (F.reflected K hK S).generator_ne_zero hc (F.reflected K hK S).generator_good hcp
    (F.reflected K hK S).generator_primary _ _ _ hRS hF' hu'
    (reflectedExponent jF) (reflected_residual_exponent jF) (by
      rw [F.reflected_residual_product K hK S]
      exact hK) u m n b hb
  rw [show (slotIndices φ (PrimeIndex K) σ).card = Fintype.card σ by
    rw [slotIndices,Finset.card_image_of_injective _ <| Sum.inr_injective.comp Sum.inr_injective]
    rfl,sourceRowPhase_eq_actual,sourceSlotPhase_eq_actual,
    F.reflected_residual_product K hK S,F.reflected_slot_product K hK S] at he
  exact he

end

section
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve LocalReflectionBrackets
variable {ι φ σ : Type*} [Fintype ι] [Fintype φ] [Fintype σ]
variable {p : ι → Eis} {N a c : Eis} {mode : Bool}

section
variable (D : ControlledStratumArithmetic p N a c mode)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c ≠ 0) (u : Eisˣ)
  (m : ℕ) (n b : EisIdeal)

def actualCuspColumn : ℂ :=
  fixedCuspArrayWithPhase s.index u
    (s.reflectionStaticPhase c hc (Ideal.Quotient.mk _ <| -(D.matrix (fun _ => 1) 1 1)*D.U)
      (s.modelDualNumerator u) u) m n b

lemma actualCuspColumn_norm_le_one : ‖actualCuspColumn D s hc u m n b‖ ≤ 1 :=
  fixedCuspArrayWithPhase_norm_le_one s.index u _
    (s.reflectionStaticPhase_norm_le_one c hc _ _ u) m n b

end

variable (F : PrimeFamily φ)

section
variable (jF : φ → ℕ) (e : φ → Fin 3)

def frozenBranchColumn (A : EisIdeal → EisIdeal → ℂ) (n b : EisIdeal) : ℂ :=
  A n b * reflectedBranch (fun i => ⟮F.generator i⟯) F.generator_good jF e
    (primaryGenerator n) (primaryGenerator b)

def frozenExtracted (v : Fin 3) : EisIdeal :=
  reflectionExtractedDivisor (fun i => ⟮F.generator i⟯) jF e v

def frozenBranchScale : ℝ :=
  Real.sqrt 𝒩 (frozenExtracted F jF e 1)*
    Real.sqrt 𝒩 (frozenExtracted F jF e 2)/
    Real.sqrt 𝒩 (frozenExtracted F jF e 0)

end

theorem sourceColumn_eq_sum_frozenBranches (K : EisIdeal) (hK : Admissible K)
    (S : PrimeFamily σ) (jF : φ → ℕ)
    (D : ControlledStratumArithmetic (F.reflected K hK S).generator N a c mode)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c ≠ 0)
    (u : Eisˣ) (m : ℕ) (n b : EisIdeal) :
    sourceColumn D s hc (F.reflected K hK S).generator_good (reflectedExponent jF)
      (frozenIndices φ (PrimeIndex K) σ) u m n b =
      ∑ e : φ → Fin 3, frozenBranchColumn F jF e (actualCuspColumn D s hc u m) n b := by
  classical
  let : DecidableEq (φ ⊕ (PrimeIndex K ⊕ σ)) := Classical.decEq _
  unfold sourceColumn frozenIndices
  rw [Finset.prod_image Sum.inl_injective.injOn]
  change actualCuspColumn D s hc u m n b *
    (∏ i, bracket (actualSextic ⟮F.generator i⟯ <| F.generator_good i) (jF i)
      (Ideal.Quotient.mk _ <| primaryGenerator n*primaryGenerator b^3)) = _
  exact (congrArg (actualCuspColumn D s hc u m n b * ·)
    (prod_bracket_eq_full_branches (⟮F.generator ·⟯) F.generator_good
      jF (primaryGenerator n) <| primaryGenerator b)).trans <| Finset.mul_sum _ _ _

theorem frozenBranchColumn_norm_le (jF : φ → ℕ) (e : φ → Fin 3)
    (A : EisIdeal → EisIdeal → ℂ) (hA : ∀ n b, ‖A n b‖ ≤ 1) (n b : EisIdeal) :
    ‖frozenBranchColumn F jF e A n b‖ ≤ frozenBranchScale F jF e := by
  rw [frozenBranchColumn,norm_mul]
  exact le_trans (mul_le_mul_of_nonneg_right (hA n b) <| norm_nonneg _) <| by
      rw [one_mul]
      apply reflectedBranch_norm_bound

end

section
open scoped Classical
open CubicEisenstein CompletedGauss

section
variable (z : ℂ)

def boundedExtension : ℂ := if ‖z‖ ≤ 1 then z else 0

lemma boundedExtension_norm : ‖boundedExtension z‖ ≤ 1 := by
  unfold boundedExtension
  split_ifs with h
  · exact h
  · simp

lemma boundedExtension_eq (hz : ‖z‖ ≤ 1) : boundedExtension z = z := ite_eq_left hz

end

theorem canonical_bounded_cusp_templates {α : Type*} {ι : α → Type*}
    [∀ x, Fintype <| ι x] (G : ∀ x, PrimeFamily <| ι x)
    (N a c : Eis) (mode : Bool)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)
    (hc : c ≠ 0) (hN : (9:Eis)*c ∣ N)
    (hbase : if mode then λ₀^2 ∣ a-1 else λ₀^2 ∣ c-1) (hac : IsCoprime a c)
    (hcop : ∀ x, Pairwise <| Function.onFun IsCoprime (G x).ideal)
    (hNp : ∀ x i, IsCoprime ⟮N⟯ <| (G x).ideal i)
    (fixedIdeal : EisIdeal) (row slot : α → EisIdeal)
    (hprod : ∀ x, (∏ i, (G x).ideal i) = fixedIdeal*row x*slot x) :
    ∃ E : ∀ x, ControlledStratumArithmetic (G x).generator N a c mode,
      ∃ (κ : ((Eis ⧸ ⟮N^2⟯) × (Eis ⧸ ⟮N^2⟯)) → ℂ)
        (A : ((Eis ⧸ ⟮N^2⟯) × (Eis ⧸ ⟮N^2⟯)) →
          Eisˣ → ℕ → EisIdeal → EisIdeal → ℂ),
        (∀ q, ‖κ q‖ ≤ 1) ∧ (∀ q u m n b, ‖A q u m n b‖ ≤ 1) ∧
        (∀ x, (E x).fixedFactor = κ (separateSector N (primaryGenerator <| row x)
          <| primaryGenerator <| slot x)) ∧
        ∀ x u m n b, actualCuspColumn (E x) s hc u m n b =
          A (separateSector N (primaryGenerator <| row x) <| primaryGenerator <| slot x) u m n b := by
  let D := fun x =>
    Classical.choice <| (G x).exists_controlled N a c mode hc hN hbase hac (hcop x) <| hNp x
  have hproduct (x : α) : (∏ i, (G x).generator i) =
      primaryGenerator fixedIdeal*primaryGenerator (row x)*primaryGenerator (slot x) := by
    rw [(G x).generator_product,hprod x,primaryGenerator_mul,primaryGenerator_mul]
  obtain ⟨E,_,_,_,_,κ,A,hκ,hA⟩ := exists_separate_ray_templates
    (fun x => (G x).generator) N a c mode D s hc hN
    (fun x => (G x).generator_product_primary) hbase
    (fun x => (G x).generator_product_coprime_period N c ((dvd_mul_left c 9).trans hN) <| hNp x)
    (primaryGenerator fixedIdeal) (fun x => primaryGenerator <| row x)
    (fun x => primaryGenerator <| slot x) hproduct
  refine ⟨E,fun q => boundedExtension <| κ q,fun q u m n b => boundedExtension <| A q u m n b,
    fun q => boundedExtension_norm _,fun q u m n b => boundedExtension_norm _,?_,?_⟩
  · intro x
    change (E x).fixedFactor = boundedExtension _
    rw [← hκ x,boundedExtension_eq _ ((E x).fixedFactor_norm hN
      (G x).generator_product_primary hbase).le]
  · intro x u m n b
    change actualCuspColumn (E x) s hc u m n b = boundedExtension _
    rw [← hA x u m n b]
    exact (boundedExtension_eq _ (actualCuspColumn_norm_le_one (E x) s hc u m n b)).symm

end

section
open scoped Classical
open CubicEisenstein FiniteGaussPhase
variable {ι : Type*} {p : ι → Eis} {N a c : Eis} {mode : Bool}

section
variable [MaximalSpans p] (hg : ∀ i, λ₀ ∉ ⟮p i⟯)
  (hcop : CoprimeSpans p)
include hcop

lemma frozenCofactorCharacter_cross_norm (i k : ι) (hik : i ≠ k) (j : ℕ) :
    ‖frozenCofactorCharacter ⟮p i⟯ (hg i) j <| p k‖ = 1 := by
  have hn := crossSymbol_norm hg hcop i k hik
  unfold frozenCofactorCharacter
  split_ifs
  · simp only [MonoidHom.comp_apply,RingHom.toMonoidHom_eq_coe,MulChar.coe_toMonoidHom,
      MulChar.pow_apply' _ (by decide : (2:ℕ) ≠ 0),MulChar.inv_apply_eq_inv',norm_pow,norm_inv]
    change ‖MixedCrossSeparation.crossSymbol p hg i k‖⁻¹^2 = 1
    rw [hn]; norm_num
  · simp only [MonoidHom.comp_apply,RingHom.toMonoidHom_eq_coe,MulChar.coe_toMonoidHom,
      MulChar.pow_apply' _ (by omega : 2*j+2 ≠ 0),norm_pow]
    change ‖MixedCrossSeparation.crossSymbol p hg i k‖^(2*j+2) = 1
    rw [hn,one_pow]

lemma frozenCofactorCharacter_product_norm
    (i : ι) (S : Finset ι) (hi : i ∉ S) (j : ℕ) :
    ‖frozenCofactorCharacter ⟮p i⟯ (hg i) j <| ∏ k ∈ S, p k‖ = 1 := by
  rw [map_prod,norm_prod]
  apply Finset.prod_eq_one
  intro k hk
  exact frozenCofactorCharacter_cross_norm hg hcop i k (fun h => hi <| h ▸ hk) j

end
variable [Fintype ι]

variable [MaximalSpans p] (D : ControlledStratumArithmetic p N a c mode)
  (hp : ∀ i, p i ≠ 0) (hg : ∀ i, λ₀ ∉ ⟮p i⟯)
  (hchar : ∀ i, ringChar (Eis ⧸ ⟮p i⟯) ≠ 2)
include D hchar

lemma frozenPrimeScalar_norm
    (hcop : CoprimeSpans p)
    (i : ι) (j : ℕ) (hj : j < 6) : ‖frozenPrimeScalar (p i) c (hp i) (hg i) j‖ = 1 := by
  have hh := local_phase_norm D hp hg hchar i j hj
  rw [controlled_frozen_phase,norm_mul] at hh
  simpa only [show ‖frozenCofactorCharacter ⟮p i⟯ (hg i) j <| cofactor p i‖ = 1 by
    exact frozenCofactorCharacter_product_norm hg hcop i (Finset.univ.erase i) (by simp) j,mul_one] using hh

lemma frozenCore_norm
    (hcop : CoprimeSpans p)
    (j : ι → ℕ) (F : Finset ι) (hj : ∀ i ∈ F, j i < 6) : ‖frozenCore hp hg c j F‖ = 1 := by
  rw [frozenCore,norm_prod]
  apply Finset.prod_eq_one
  intro i hi
  rw [norm_mul,frozenPrimeScalar_norm D hp hg hchar hcop i (j i) <| hj i hi,one_mul]
  exact frozenCofactorCharacter_product_norm hg hcop i (F.erase i) (by simp) <| j i

end
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve
variable {φ σ : Type*} [Fintype φ] [Fintype σ] {N a c : Eis} {mode : Bool}

variable (F : PrimeFamily φ)

section
variable (K : EisIdeal) (hK : Admissible K) (S : PrimeFamily σ) (jF : φ → ℕ) (κ : ℂ)
  (D : ControlledStratumArithmetic (F.reflected K hK S).generator N a c mode)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (u : Eisˣ) (m : ℕ)

def actualFrozenPhase : ℂ :=
  star κ * frozenCore F.generator_ne_zero F.generator_good c jF Finset.univ *
    ramifiedBlock F.generator_good jF Finset.univ
      (sourcePhaseUnit s.index s.phaseUpperUnit u) (sourcePhaseExponent s.index m)

lemma sourceFrozenPhase_eq_actual :
    sourceFrozenPhase D s (F.reflected K hK S).generator_ne_zero
      (F.reflected K hK S).generator_good (reflectedExponent jF)
      (frozenIndices φ (PrimeIndex K) σ) u m = actualFrozenPhase F jF D.fixedFactor s u m := by
  classical
  unfold sourceFrozenPhase frozenIndices
  rw [← frozenCore_transport (F.reflected K hK S).generator_ne_zero
      (F.reflected K hK S).generator_good c (reflectedExponent jF) Sum.inl Sum.inl_injective Finset.univ,
    ← ramifiedBlock_transport (F.reflected K hK S).generator_good
      (reflectedExponent jF) Sum.inl Sum.inl_injective Finset.univ]
  rfl

end

variable (jF : φ → ℕ) (e : φ → Fin 3)

lemma frozenExtracted_ne_zero (v : Fin 3) :
    frozenExtracted F jF e v ≠ 0 := by
  apply reflectionExtractedDivisor_ne_zero
  intro i
  exact NeZero.ne _

lemma frozenBranchScale_pos :
    0 < frozenBranchScale F jF e := by
  have hn (v : Fin 3) : (0:ℝ) < Ideal.absNorm (frozenExtracted F jF e v) := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| frozenExtracted_ne_zero F jF e v
  exact div_pos (mul_pos (Real.sqrt_pos.mpr <| hn 1) <| Real.sqrt_pos.mpr <| hn 2)
    <| Real.sqrt_pos.mpr <| hn 0

variable (A : EisIdeal → EisIdeal → ℂ)

def normalizedFrozenColumn (n b : EisIdeal) : ℂ :=
  (frozenBranchScale F jF e : ℂ)⁻¹ * frozenBranchColumn F jF e A n b

lemma normalizedFrozenColumn_norm_le_one (hA : ∀ n b, ‖A n b‖ ≤ 1) (n b : EisIdeal) :
    ‖normalizedFrozenColumn F jF e A n b‖ ≤ 1 := by
  have hp := frozenBranchScale_pos F jF e
  rw [normalizedFrozenColumn,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (frozenBranchColumn_norm_le F jF e A hA n b) <| inv_nonneg.mpr hp.le)
    <| inv_mul_cancel₀ hp.ne'

lemma frozenBranchColumn_eq_normalized (n b : EisIdeal) :
    frozenBranchColumn F jF e A n b =
      (frozenBranchScale F jF e : ℂ)*normalizedFrozenColumn F jF e A n b := by
  rw [normalizedFrozenColumn,← mul_assoc,mul_inv_cancel₀,one_mul]
  exact_mod_cast frozenBranchScale_pos F jF e |>.ne'

end OAI.SevenEighths.InverseReflectedPhase
