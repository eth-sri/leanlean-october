module

public import OAI.NumberTheory.DirichletL.Reflection.PhysicalIntegral

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase

section
open scoped Classical
open MeasureTheory

variable (windows : Fin 4→ℝ→ℂ) (M : Fin 4→ℝ)

section
variable (hw : ∀ i y, ‖windows i y‖≤1) (hs : ∀ i y, windows i y≠0 → |y|≤M i) (a : ℂ) (ha : ‖a‖≤1)
include hw hs ha

lemma weightedKernelCoordinate_norm (i : Fin 4) (slope Q t q : ℝ) :
    ‖a*kernelCoordinateWeight (reciprocalKernelWindows windows M i) slope Q t q‖≤1 := by
  rw [norm_mul,kernelCoordinateWeight_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) ha |>.trans <| reciprocalKernelWindows_norm windows M hw hs i _

lemma weightedKernelDual_norm (Qn Qb t n b : ℝ) :
    ‖a*kernelDualWeight (reciprocalKernelWindows windows M) Qn Qb t n b‖≤1 := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ha |>.trans
    <| kernelDualWeight_norm_le_one _ (reciprocalKernelWindows_norm windows M hw hs) Qn Qb t n b

end

lemma weightedKernelCoordinate_measurable (a : ℂ) (i : Fin 4) (slope Q q : ℝ) :
    AEStronglyMeasurable (a*kernelCoordinateWeight (reciprocalKernelWindows windows M i) slope Q · q) :=
  kernelCoordinateWeight_continuous _ _ _ _ |>.const_mul a |>.aestronglyMeasurable

lemma weightedKernelDual_measurable (a : ℂ) (Qn Qb n b : ℝ) :
    AEStronglyMeasurable (a*kernelDualWeight (reciprocalKernelWindows windows M) Qn Qb · n b) := kernelCoordinateWeight_continuous _ _ _ _ |>.mul
    (kernelCoordinateWeight_continuous _ _ _ _) |>.const_mul a |>.aestronglyMeasurable

end
open scoped Classical
open CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseMoment
variable {φ σ : Type*} [Fintype φ] [Fintype σ] {a c : Eis} {mode : Bool}

variable (F : PrimeFamily φ)

section
variable (jF : φ→ℕ)

section
variable (A : EisIdeal→EisIdeal→ℂ) (nset bset : EisIdeals)

def survivingFrozenBranches : Finset (φ→Fin 3) :=
  Finset.univ.filter fun e => ∃ n∈nset, ∃ b∈bset, frozenBranchColumn F jF e A n b≠0

lemma mem_survivingFrozenBranches (e : φ→Fin 3) :
    e∈survivingFrozenBranches F jF A nset bset ↔
      ∃ n∈nset, ∃ b∈bset, frozenBranchColumn F jF e A n b≠0 := by
  simp [survivingFrozenBranches]

end

section
variable (e : φ→Fin 3)

lemma frozenBranchColumn_weight
    (A w : EisIdeal→EisIdeal→ℂ) (n b : EisIdeal) :
    frozenBranchColumn F jF e (fun n b => A n b*w n b) n b =
      w n b*frozenBranchColumn F jF e A n b := by
  unfold frozenBranchColumn
  ring

lemma weighted_branch_zero_of_not_surviving (S : EisIdeal→PrimeFamily σ)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)
    (κ : ℂ) (A : EisIdeal→EisIdeal→ℂ)
    (r aw : EisIdeal→ℂ) (w : EisIdeal→EisIdeal→ℂ) (u : Eisˣ) (m : ℕ)
    (Pset nset bset : EisIdeals) (K : EisIdeal)
    (he : e∉survivingFrozenBranches F jF A nset bset) :
    weightedReflectedBranchHybridRow F jF e S s κ A r aw w u m Pset nset bset K=0 := by
  have hz : ∀ n∈nset, ∀ b∈bset, frozenBranchColumn F jF e A n b=0 := by
    intro n hn b hb
    by_contra h
    exact he <| mem_survivingFrozenBranches F jF A nset bset e |>.mpr ⟨n,hn,b,hb,h⟩
  unfold weightedReflectedBranchHybridRow hybridRow hybridInner
  simp only [frozenBranchColumn_weight]
  simp_all

end

lemma sum_branches_eq_surviving (S : EisIdeal→PrimeFamily σ)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)
    (κ : ℂ) (A : EisIdeal→EisIdeal→ℂ)
    (r aw : EisIdeal→ℂ) (w : EisIdeal→EisIdeal→ℂ) (u : Eisˣ) (m : ℕ)
    (Pset nset bset : EisIdeals) (K : EisIdeal) :
    (∑ e : φ→Fin 3, weightedReflectedBranchHybridRow F jF e S s κ A r aw w u m Pset nset bset K)=
    ∑ e∈survivingFrozenBranches F jF A nset bset,
      weightedReflectedBranchHybridRow F jF e S s κ A r aw w u m Pset nset bset K := by
  apply Finset.sum_subset (Finset.subset_univ _) ?_ |>.symm
  intro e _ he
  apply weighted_branch_zero_of_not_surviving <;> assumption

end

variable (hF : Pairwise <| Function.onFun IsCoprime F.ideal) (jF : φ→ℕ)
  (A : EisIdeal→EisIdeal→ℂ) (nset bset : EisIdeals) (Y B : ℝ)
  (hn : ∀ n∈nset, primaryGenerator n≠0 ∧ 𝒩 n≤Y)
  (hb : ∀ b∈bset, primaryGenerator b≠0 ∧ 𝒩 b≤B) (e : φ→Fin 3)
  (he : e∈survivingFrozenBranches F jF A nset bset)
include hF hn hb he

theorem surviving_forced_norms :
    𝒩 (frozenExtracted F jF e 1)≤Y ∧
    𝒩 (frozenExtracted F jF e 2)≤B := by
  obtain ⟨n,hn',b,hb',hz⟩ := mem_survivingFrozenBranches F jF A nset bset e |>.mp he
  obtain ⟨hd1,hd2,_⟩ := frozenBranchColumn_divisibility F hF jF e A n b (hn n hn').1 (hb b hb').1 hz
  have hn0 : n≠0 := fun h => hn n hn' |>.1 <| by rw [h,primaryGenerator_zero]
  have hb0 : b≠0 := fun h => hb b hb' |>.1 <| by rw [h,primaryGenerator_zero]
  constructor
  · exact le_trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hn0) <| map_dvd Ideal.absNorm hd1) (hn n hn').2
  · exact le_trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hb0) <| map_dvd Ideal.absNorm hd2) (hb b hb').2

theorem surviving_extracted_scales :
    extractedDualScale (frozenExtracted F jF e 1) Y = Y/Ideal.absNorm (frozenExtracted F jF e 1) ∧
    extractedDualScale (frozenExtracted F jF e 2) B = B/Ideal.absNorm (frozenExtracted F jF e 2) := by
  have h := surviving_forced_norms F hF jF A nset bset Y B hn hb e he
  have hp (v : Fin 3) : (0:ℝ)<Ideal.absNorm (frozenExtracted F jF e v) := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| frozenExtracted_ne_zero F jF e v
  exact ⟨max_eq_right <| one_le_div (hp 1) |>.mpr h.1,
    max_eq_right <| one_le_div (hp 2) |>.mpr h.2⟩

end OAI.SevenEighths.InverseReflectedPhase
