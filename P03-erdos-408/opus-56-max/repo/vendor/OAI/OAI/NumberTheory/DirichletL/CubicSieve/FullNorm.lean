module

public import OAI.NumberTheory.DirichletL.CubicSieve.Gcd

@[expose] public section

namespace OAI.SevenEighths.CubicSieve

open ActualEisensteinCubic CompletedGauss ConcreteTraceCRT ConcretePrimeRowBridge

open scoped Classical

noncomputable section

local notation "O" => ActualEisensteinCubic.O

section
variable (M : ℝ)

def elementRange : Finset O :=
  (ShortDraftLatticeCount.rowNormBall ⌊M⌋₊).filter
    (fun z => z ≠ 0 ∧ Ideal.absNorm (Ideal.span {z}) ≤ M)

lemma mem_elementRange (z) :
    z ∈ elementRange M ↔ z ≠ 0 ∧ Ideal.absNorm (Ideal.span {z}) ≤ M := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨?_, h⟩
    apply ShortDraftLatticeCount.mem_rowNormBall_of_qNat_le
    rw [ActualEisensteinCubic.qNat_eq_absNorm_span]
    exact Nat.le_floor h.2

section
variable (N : ℝ)

def elementMatrix : Matrix (elementRange M) (idealRange N) ℂ :=
  fun z J => cubicRow J.val z.val

def elementSieveNorm  := squaredNorm (elementMatrix M N)

lemma elementSieveNorm_nonneg : 0 ≤ elementSieveNorm M N := squaredNorm_nonneg _

end

end

theorem element_family_squared_norm_le {m n } [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (rows : m → O) (cols : n → Ideal O)
    (hr : Function.Injective rows) (hc : Function.Injective cols)
    (M N : ℝ) (hrows : ∀ i, rows i ≠ 0 ∧ (Ideal.absNorm (Ideal.span {rows i}) : ℝ) ≤ M)
    (hcols : ∀ j, Admissible (cols j) ∧ (Ideal.absNorm (cols j) : ℝ) ≤ N) :
    squaredNorm (fun i j => cubicRow (cols j) (rows i)) ≤ elementSieveNorm M N := by
  let r : m → elementRange M := fun i => ⟨rows i, (mem_elementRange M _).mpr (hrows i)⟩
  let c : n → idealRange N := fun j => ⟨cols j, mem_idealRange.mpr (hcols j)⟩
  have h := FiniteSieveRestriction.submatrix_norm_le r (fun i j h => hr (congrArg Subtype.val h)) c (fun i j h => hc (congrArg Subtype.val h)) (elementMatrix M N)
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

variable (M N : ℝ)

lemma sieveNorm_le_elementSieveNorm : sieveNorm M N ≤ elementSieveNorm M N := by
  apply element_family_squared_norm_le
    _ _
  · intro I J he
    exact Subtype.ext (primaryGenerator_inj_on_cubic_admissible
      (mem_idealRange.mp I.property).1 (mem_idealRange.mp J.property).1 he)
  · exact Subtype.val_injective
  · intro I
    exact ⟨(mem_idealRange.mp I.property).1.2, by
      rw [(primaryGenerator_spec I.val (mem_idealRange.mp I.property).1.2).1]
      exact (mem_idealRange.mp I.property).2⟩
  · intro J
    exact mem_idealRange.mp J.property

theorem elementSieveNorm_initial (hM : 1 ≤ M) (hN : 1 ≤ N) :
    elementSieveNorm M N ≤ QuadraticInitialBound.initialSieveConstant * (M + ⌈N⌉₊ ^ 2) := by
  let F := idealRange N
  have hF : ∀ I ∈ F, Admissible I := fun I hI => (mem_idealRange.mp hI).1
  have hFp := fun I hI => primaryGenerator_ne_zero_ideal I (hF I hI).2
  have hFg := fun I hI P hP => (primaryPrime_spec P
      (primaryPrime_factor_ne_zero I P (hF I hI).2 hP)).2.1
  apply FiniteSieveOperator.squared_norm_le_of_energy (elementMatrix M N)
  · have hc := (QuadraticInitialBound.initialSieveConstant_pos).le
    positivity
  intro a
  let aext (I : Ideal O) : ℂ := if h : I ∈ F then a ⟨I, h⟩ else 0
  have hinner (z : O) :
      ∑ I ∈ F, aext I * idealSexticRow F hFp hFg I z ^ 2 =
        ∑ J : F, cubicRow J.val z * a J := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro J hJ
    change aext J.val * idealSexticRow F hFp hFg J.val z ^ 2 =
      eisEmbedding (CubicJacobiGlobal.idealSymbol J.val z) * a J
    rw [idealSymbol_eq_idealSexticRow_sq F hFp hFg J.val J.property (hF J.val J.property).1 z]
    grind
  have he := ideal_initial_cubic_sieve F hFp hFg
    (fun I hI => (hF I hI).1) ⌈N⌉₊ (Nat.one_le_ceil_iff.mpr (by linarith)) (by
        intro I hI
        exact Nat.cast_le.mp ((mem_idealRange.mp hI).2.trans (Nat.le_ceil N))) aext M hM (elementRange M) (by
        intro z hz
        rw [eisEmbedding_norm_sq_eq_absNorm_span]
        exact ((mem_elementRange M z).mp hz).2)
  simp_rw [hinner] at he
  rwa [show ∑ I ∈ F, ‖aext I‖ ^ 2 = ∑ J : F, ‖a J‖ ^ 2 by
      rw [← Finset.sum_coe_sort]
      grind, ← Finset.sum_coe_sort] at he
