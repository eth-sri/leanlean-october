module

public import OAI.NumberTheory.DirichletL.Reflection.PhysicalEnergy
public import OAI.NumberTheory.DirichletL.Inversion.TerminalWidths

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CompletedGauss CanonicalQuadraticSieve InverseMoment

open scoped Classical

noncomputable section

variable {φ σ : Type*} [Fintype φ] [Fintype σ] {a c : Eis} {mode : Bool}

variable (F : PrimeFamily φ)

section
variable (jF : φ→ℕ)

section
variable (A : Ideal Eis→Ideal Eis→ℂ) (nset bset : Finset (Ideal Eis))

def survivingFrozenBranches  :=
  Finset.univ.filter (fun e => ∃ n∈nset, ∃ b∈bset, frozenBranchColumn F jF e A n b≠0)

lemma mem_survivingFrozenBranches (e) :
    e∈survivingFrozenBranches F jF A nset bset ↔
      ∃ n∈nset, ∃ b∈bset, frozenBranchColumn F jF e A n b≠0 := by
  simp [survivingFrozenBranches]

end

section
variable (e : φ→Fin 3)

lemma frozenBranchColumn_weight
    (A w : Ideal Eis→Ideal Eis→ℂ) (n b) :
    frozenBranchColumn F jF e (fun n b => A n b*w n b) n b =
      w n b*frozenBranchColumn F jF e A n b := by
  unfold frozenBranchColumn
  ring

lemma weighted_branch_zero_of_not_surviving
    (S : Ideal Eis→PrimeFamily σ)
    (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))
    (κ) (A)
    (r aw) (w) (u) (m)
    (Pset nset bset) (K)
    (he : e∉survivingFrozenBranches F jF A nset bset) :
    weightedReflectedBranchHybridRow F jF e S s κ A r aw w u m Pset nset bset K=0 := by
  have hz : ∀ n∈nset, ∀ b∈bset, frozenBranchColumn F jF e A n b=0 := by
    grind [mem_survivingFrozenBranches]
  unfold weightedReflectedBranchHybridRow hybridRow hybridInner
  simp only [frozenBranchColumn_weight]
  have hi (P : Ideal Eis) : ∑ n∈nset, ∑ b∈bset,
      w n b*frozenBranchColumn F jF e A n b * quadraticRow K (primaryGenerator (n*b))*
        inverseCubicKernel P n*(if IsCoprime P b then 1 else 0) =0 := by
    apply Finset.sum_eq_zero
    intro n hn
    apply Finset.sum_eq_zero
    grind
  simp only [hi,mul_zero,Finset.sum_const_zero]

end

lemma sum_branches_eq_surviving
    (S : Ideal Eis→PrimeFamily σ)
    (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))
    (κ) (A)
    (r aw) (w) (u) (m)
    (Pset nset bset : Finset (Ideal Eis)) (K) :
    ∑ e : φ→Fin 3, weightedReflectedBranchHybridRow F jF e S s κ A r aw w u m Pset nset bset K =
    ∑ e∈survivingFrozenBranches F jF A nset bset,
      weightedReflectedBranchHybridRow F jF e S s κ A r aw w u m Pset nset bset K := by
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  grind [weighted_branch_zero_of_not_surviving]

end

variable (hF : Pairwise (Function.onFun IsCoprime F.ideal)) (jF : φ→ℕ) (A : Ideal Eis→Ideal Eis→ℂ) (nset bset : Finset (Ideal Eis)) (Y B : ℝ) (hn : ∀ n∈nset, primaryGenerator n≠0 ∧ (Ideal.absNorm n:ℝ)≤Y) (hb : ∀ b∈bset, primaryGenerator b≠0 ∧ (Ideal.absNorm b:ℝ)≤B) (e : φ→Fin 3) (he : e∈survivingFrozenBranches F jF A nset bset)
include hF A nset bset hn hb he

theorem surviving_forced_norms :
    Ideal.absNorm (frozenExtracted F jF e 1) ≤Y ∧
    Ideal.absNorm (frozenExtracted F jF e 2) ≤B := by
  obtain ⟨n,hn',b,hb',hz⟩ := (mem_survivingFrozenBranches F jF A nset bset e).mp he
  obtain ⟨hd1,hd2,_⟩ := frozenBranchColumn_divisibility F hF jF e A n b (hn n hn').1 (hb b hb').1 hz
  constructor
  · exact le_trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (show n≠0 by
          intro h
          exact (hn n hn').1 (by rw [h,primaryGenerator_zero])))) (map_dvd Ideal.absNorm hd1)) (hn n hn').2
  · exact le_trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (show b≠0 by
      intro h
      exact (hb b hb').1 (by rw [h,primaryGenerator_zero])))) (map_dvd Ideal.absNorm hd2)) (hb b hb').2

theorem surviving_extracted_scales :
    extractedDualScale (frozenExtracted F jF e 1) Y = Y/Ideal.absNorm (frozenExtracted F jF e 1) ∧
    extractedDualScale (frozenExtracted F jF e 2) B = B/Ideal.absNorm (frozenExtracted F jF e 2) := by
  have h := surviving_forced_norms F hF jF A nset bset Y B hn hb e he
  have hp (v : Fin 3) : (0:ℝ)<Ideal.absNorm (frozenExtracted F jF e v) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (frozenExtracted_ne_zero F jF e v))
  exact ⟨max_eq_right ((one_le_div (hp 1)).mpr h.1),
    max_eq_right ((one_le_div (hp 2)).mpr h.2)⟩
