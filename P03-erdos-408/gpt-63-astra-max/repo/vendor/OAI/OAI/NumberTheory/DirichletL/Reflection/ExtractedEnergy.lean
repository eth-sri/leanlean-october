module

public import OAI.NumberTheory.DirichletL.Reflection.ActualBounds
public import OAI.NumberTheory.DirichletL.Reflection.FamilyFactorization
public import OAI.NumberTheory.DirichletL.Descent.SecondPass

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open CubicEisenstein CanonicalQuadraticSieve
variable {φ σ : Type*} [Fintype φ] [Fintype σ] {N a c : Eis} {mode : Bool}

def actualRowPhaseExtension (F : PrimeFamily φ) (jF : φ → ℕ)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)
    (u : Eisˣ) (m : ℕ) (K : EisIdeal) : ℂ :=
  if hK : Admissible K then actualRowPhase F K hK jF s u m else 0

end

section
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseMoment
variable {φ σ ι : Type*} [Fintype φ] [Fintype σ] [Fintype ι]
variable {N a c : Eis} {mode : Bool}

theorem masked_actual_coefficient (F : PrimeFamily φ) (K : EisIdeal) (hK : Admissible K)
    (S : PrimeFamily σ) (P : EisIdeal) (hprod : (∏ i, S.ideal i) = P) (jF : φ → ℕ)
    (D : IsCoprime K P → ControlledStratumArithmetic (F.reflected K hK S).generator N a c mode)
    (hcop : IsCoprime K P → Pairwise (Function.onFun IsCoprime (F.reflected K hK S).ideal))
    (G0 : PrimeFamily ι) (D0 : ControlledStratumArithmetic G0.generator N a c mode)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hc : c ≠ 0)
    (hκ : ∀ h, (D h).fixedFactor = D0.fixedFactor)
    (hA : ∀ h u m n b, actualCuspColumn (D h) s hc u m n b = actualCuspColumn D0 s hc u m n b)
    (u : Eisˣ) (m : ℕ) (n b : EisIdeal) (hb : primaryGenerator b ≠ 0) :
    (if h : IsCoprime K P then actualMixedCoefficient F K hK S jF (D h) s hc u m n b else 0) =
      ∑ e : φ → Fin 3,
        (-1:ℂ)^Fintype.card σ*actualFrozenPhase F jF D0.fixedFactor s u m*
          actualRowPhaseExtension F jF s u m K*
        (actualSlotPhase F S jF s u m / (Real.sqrt 𝒩 P:ℂ))*
        (if IsCoprime K P then 1 else 0)*
        (frozenBranchColumn F jF e (actualCuspColumn D0 s hc u m) n b*
          quadraticRow K (primaryGenerator <| n*b)*inverseCubicKernel P n*
          (if IsCoprime P b then 1 else 0)) := by
  by_cases hKP : IsCoprime K P
  · rw [dite_eq_left hKP]
    have hh := actualMixedCoefficient_common_branches F K hK S jF (D hKP) s hc (hcop hKP)
      D0.fixedFactor (actualCuspColumn D0 s hc) (hκ hKP) (hA hKP) u m n b hb
    rw [hprod] at hh
    rw [hh]
    apply Finset.sum_congr rfl
    intro e he
    rw [actualRowPhaseExtension,dite_eq_left hK,frozenBranchColumn_eq_normalized]
    ring
  · simp [*]

end

section
open scoped Classical
open CompletedGauss InverseMoment
variable {φ : Type*} [Fintype φ]

variable (F : PrimeFamily φ) (hF : Pairwise <| Function.onFun IsCoprime F.ideal) (jF : φ → ℕ)
  (e : φ → Fin 3)
include hF

section
variable (A : EisIdeal → EisIdeal → ℂ) (n b : EisIdeal) (hn : primaryGenerator n ≠ 0)
  (hb : primaryGenerator b ≠ 0)
include hn hb

lemma frozenBranchColumn_divisibility
    (hz : frozenBranchColumn F jF e A n b ≠ 0) :
    frozenExtracted F jF e 1 ∣ n ∧ frozenExtracted F jF e 2 ∣ b ∧
      ∀ i, jF i=4 → e i=2 → primaryGenerator n ∉ F.ideal i := by
  have hh := reflectedBranch_divisibility (⟮F.generator ·⟯) F.generator_good (by
    simpa only [PrimeFamily.generator_span] using hF)
    jF e (primaryGenerator n) (primaryGenerator b) (mul_ne_zero_iff.mp hz).2
  simpa only [frozenExtracted,primaryGenerator_spec n hn |>.1,primaryGenerator_spec b hb |>.1,
    PrimeFamily.generator_span] using hh

lemma frozenBranchColumn_zero_of_not_dvd
    (hz : ¬ frozenExtracted F jF e 1 ∣ n ∨ ¬ frozenExtracted F jF e 2 ∣ b) :
    frozenBranchColumn F jF e A n b = 0 := by
  by_contra hh
  obtain ⟨hd1,hd2,_⟩ := frozenBranchColumn_divisibility F hF jF e A n b hn hb hh
  grind

end

theorem frozenBranchColumn_dual_reindex
    (A W : EisIdeal → EisIdeal → ℂ) (nset bset : EisIdeals)
    (hn : ∀ n ∈ nset, primaryGenerator n ≠ 0) (hb : ∀ b ∈ bset, primaryGenerator b ≠ 0) :
    (∑ n ∈ nset, ∑ b ∈ bset, frozenBranchColumn F jF e A n b*W n b) =
      ∑ n ∈ quotientSupport (frozenExtracted F jF e 1) nset,
        ∑ b ∈ quotientSupport (frozenExtracted F jF e 2) bset,
          frozenBranchColumn F jF e A (frozenExtracted F jF e 1*n) (frozenExtracted F jF e 2*b)*
            W (frozenExtracted F jF e 1*n) (frozenExtracted F jF e 2*b) := by
  classical
  have hfilter :
      (∑ n ∈ nset, ∑ b ∈ bset, frozenBranchColumn F jF e A n b*W n b) =
      ∑ n ∈ nset with frozenExtracted F jF e 1 ∣ n,
        ∑ b ∈ bset with frozenExtracted F jF e 2 ∣ b, frozenBranchColumn F jF e A n b*W n b := by
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn'
    by_cases hd1 : frozenExtracted F jF e 1 ∣ n
    · rw [ite_eq_left hd1]
      apply Finset.sum_congr rfl
      intro b hb'
      by_cases hd2 : frozenExtracted F jF e 2 ∣ b
      · rw [ite_eq_left hd2]
      · rw [ite_eq_right hd2,frozenBranchColumn_zero_of_not_dvd F hF jF e A n b (hn n hn') (hb b hb') <| Or.inr hd2,zero_mul]
    · rw [ite_eq_right hd1]
      apply Finset.sum_eq_zero
      intro b hb'
      rw [frozenBranchColumn_zero_of_not_dvd F hF jF e A n b (hn n hn') (hb b hb') <| Or.inl hd1,zero_mul]
  rw [hfilter,sum_quotientSupport]
  apply Finset.sum_congr rfl
  intro n hn'
  exact sum_quotientSupport _ _ _

end

section
open scoped Classical
open CompletedGauss CanonicalQuadraticSieve InverseMoment

def extractedRowFactor (D1 D2 K : EisIdeal) : ℂ := quadraticRow K <| primaryGenerator <| D1*D2

def extractedSlotFactor (D1 D2 P : EisIdeal) : ℂ :=
  inverseCubicKernel P D1 * (if IsCoprime P D2 then 1 else 0)

lemma extractedRowFactor_norm_le_one (D1 D2 K : EisIdeal) : ‖extractedRowFactor D1 D2 K‖ ≤ 1 :=
  quadraticRow_norm_le_one K _

lemma extractedSlotFactor_norm_le_one (D1 D2 P : EisIdeal) : ‖extractedSlotFactor D1 D2 P‖ ≤ 1 := by
  unfold extractedSlotFactor
  split_ifs
  · simpa using inverseCubicKernel_norm_le_one P D1
  · simp

lemma coprime_product_mask (P D b : EisIdeal) :
    (if IsCoprime P <| D*b then (1:ℂ) else 0) =
      (if IsCoprime P D then 1 else 0)*(if IsCoprime P b then 1 else 0) := by
  by_cases hD : IsCoprime P D <;> by_cases hb : IsCoprime P b
  · simp [hD,hb,hD.mul_right hb]
  · have hn : ¬IsCoprime P (D*b) := fun h => hb <| h.of_isCoprime_of_dvd_right <| dvd_mul_left _ _
    simp [hD,hb,hn]
  · have hn : ¬IsCoprime P (D*b) := fun h => hD <| h.of_isCoprime_of_dvd_right <| dvd_mul_right _ _
    simp [hD,hb,hn]
  · have hn : ¬IsCoprime P (D*b) := fun h => hD <| h.of_isCoprime_of_dvd_right <| dvd_mul_right _ _
    simp [hD,hb,hn]

theorem forced_dual_kernel_factor (D1 D2 K P n b : EisIdeal)
    (hK : Admissible K) (hP : primaryGenerator P ≠ 0) :
    quadraticRow K (primaryGenerator <| D1*n*(D2*b))*inverseCubicKernel P (D1*n)*
      (if IsCoprime P <| D2*b then 1 else 0)*(if IsCoprime K P then 1 else 0) =
      extractedRowFactor D1 D2 K*extractedSlotFactor D1 D2 P*
        quadraticRow K (primaryGenerator <| n*b)*inverseCubicKernel P n*
        (if IsCoprime P b then 1 else 0)*(if IsCoprime K P then 1 else 0) := by
  rw [show D1*n*(D2*b)=D1*D2*(n*b) by ring,primaryGenerator_mul,
    canonical_quadraticRow_argument_mul K hK,inverseCubicKernel_mul_right P D1 n hP,
    coprime_product_mask]
  unfold extractedRowFactor extractedSlotFactor
  ring

variable {φ : Type*} [Fintype φ] (F : PrimeFamily φ) (jF : φ → ℕ) (e : φ → Fin 3)
  (A : EisIdeal → EisIdeal → ℂ)

def extractedFrozenColumn (n b : EisIdeal) : ℂ :=
  normalizedFrozenColumn F jF e A (frozenExtracted F jF e 1*n) <| frozenExtracted F jF e 2*b

lemma extractedFrozenColumn_norm_le_one
    (hA : ∀ n b, ‖A n b‖ ≤ 1) (n b : EisIdeal) : ‖extractedFrozenColumn F jF e A n b‖ ≤ 1 :=
  normalizedFrozenColumn_norm_le_one F jF e A hA _ _

end

section
open scoped Classical
open CompletedGauss CanonicalQuadraticSieve InverseMoment
variable {φ : Type*} [Fintype φ]

section
variable (F : PrimeFamily φ) (hF : Pairwise <| Function.onFun IsCoprime F.ideal) (jF : φ → ℕ)
  (e : φ → Fin 3) (A : EisIdeal → EisIdeal → ℂ)
include hF

lemma hybridInner_frozen_dual_reindex (nset bset : EisIdeals)
    (hn : ∀ n ∈ nset, primaryGenerator n ≠ 0) (hb : ∀ b ∈ bset, primaryGenerator b ≠ 0)
    (K P : EisIdeal) :
    hybridInner nset bset (frozenBranchColumn F jF e A) K P =
      ∑ n ∈ quotientSupport (frozenExtracted F jF e 1) nset,
        ∑ b ∈ quotientSupport (frozenExtracted F jF e 2) bset,
          frozenBranchColumn F jF e A (frozenExtracted F jF e 1*n) (frozenExtracted F jF e 2*b)*
            quadraticRow K (primaryGenerator <| frozenExtracted F jF e 1*n*(frozenExtracted F jF e 2*b))*
            inverseCubicKernel P (frozenExtracted F jF e 1*n)*
            (if IsCoprime P <| frozenExtracted F jF e 2*b then 1 else 0) := by
  simpa only [hybridInner,mul_assoc] using frozenBranchColumn_dual_reindex F hF jF e A
    (fun n b => quadraticRow K (primaryGenerator <| n*b)*inverseCubicKernel P n*(if IsCoprime P b then 1 else 0))
    nset bset hn hb

theorem hybridRow_frozen_extraction (nset bset Pset : EisIdeals)
    (hn : ∀ n ∈ nset, primaryGenerator n ≠ 0) (hb : ∀ b ∈ bset, primaryGenerator b ≠ 0)
    (aP : EisIdeal → ℂ) (K : EisIdeal) (hK : Admissible K)
    (hP : ∀ P ∈ Pset, primaryGenerator P ≠ 0) :
    hybridRow Pset nset bset aP (frozenBranchColumn F jF e A) K =
      (frozenBranchScale F jF e:ℂ)*extractedRowFactor (frozenExtracted F jF e 1) (frozenExtracted F jF e 2) K*
        hybridRow Pset (quotientSupport (frozenExtracted F jF e 1) nset)
          (quotientSupport (frozenExtracted F jF e 2) bset)
          (fun P => aP P*extractedSlotFactor (frozenExtracted F jF e 1) (frozenExtracted F jF e 2) P)
          (extractedFrozenColumn F jF e A) K := by
  unfold hybridRow
  simp_rw [hybridInner_frozen_dual_reindex F hF jF e A nset bset hn hb]
  simp only [hybridInner,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P hP'
  apply Finset.sum_congr rfl
  intro n hn'
  apply Finset.sum_congr rfl
  intro b hb'
  rw [frozenBranchColumn_eq_normalized]
  have he := congrArg (fun z => aP P/(Real.sqrt 𝒩 P:ℂ)*
    (frozenBranchScale F jF e:ℂ)*extractedFrozenColumn F jF e A n b*z) <| forced_dual_kernel_factor (frozenExtracted F jF e 1) (frozenExtracted F jF e 2)
      K P n b hK <| hP P hP'
  convert he using 1 <;> simp only [extractedFrozenColumn,div_eq_mul_inv] <;> ring

end

lemma quotientSupport_norm_div (D : EisIdeal) (hD : D ≠ 0) (S : EisIdeals) (Y : ℝ)
    (hS : ∀ I ∈ S, 𝒩 I ≤ Y) (J : EisIdeal) (hJ : J ∈ quotientSupport D S) :
    𝒩 J ≤ Y/𝒩 D := by
  have hpos : (0:ℝ) < Ideal.absNorm D := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hD
  have hh := hS (D*J) <| mem_quotientSupport D J hD S |>.mp hJ
  rw [map_mul,Nat.cast_mul] at hh
  exact le_div_iff₀ hpos |>.mpr <| by simpa only [mul_comm] using hh

end
open scoped Classical
variable {φ ι : Type*} [Fintype φ] [Fintype ι] {N a c : Eis} {mode : Bool}

def extractedDualScale (D : EisIdeal) (Y : ℝ) : ℝ := max 1 <| Y/𝒩 D

end OAI.SevenEighths.InverseReflectedPhase
