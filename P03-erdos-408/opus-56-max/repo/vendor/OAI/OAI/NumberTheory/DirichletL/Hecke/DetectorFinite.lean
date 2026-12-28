module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorTail
public import OAI.NumberTheory.DirichletL.Hecke.DetectorPartition

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorFinite

open HeckeFamily HeckeDetectorWitnessArithmetic HeckeDetectorTail HeckeDetectorPartition CompletedGauss ConcretePrimeRowBridge

local notation "O" => HeckeFamily.O

def pairSet (U : ℝ) : Finset (Ideal O × Ideal O) :=
  idealsUpTo ⌈2*U⌉₊ ×ˢ idealsUpTo ⌈2*U⌉₊

variable (χ : Character) (V T : ℝ → ℂ) (D Y U : ℝ)

section
variable (s : ℂ) (J : Ideal O)

lemma pairCoefficient_zero_left :
    pairCoefficient χ V T D Y U s (0,J) = 0 := by
  simp only [pairCoefficient,zero_mul,map_zero,mul_zero]

lemma pairCoefficient_zero_right :
    pairCoefficient χ V T D Y U s (J,0) = 0 := by
  simp only [pairCoefficient,mul_zero,map_zero,zero_mul]

end

theorem pairCoefficient_support
    (hU : 0 < U) (hT : ∀ x, 2 ≤ x → T x = 0) (s)
    (p) (hp : p ∉ pairSet U) :
    pairCoefficient χ V T D Y U s p = 0 := by
  by_cases h1 : p.1 = 0
  · grind [pairCoefficient_zero_left]
  by_cases h2 : p.2 = 0
  · grind [pairCoefficient_zero_right]
  have hnpos := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (show p.1*p.2 ≠ 0 from mul_ne_zero h1 h2))
  have hz := hT _ ((le_div_iff₀ hU).mpr (show 2*U ≤ Ideal.absNorm (p.1*p.2) by
      by_contra h
      have hb : Ideal.absNorm (p.1*p.2) ≤ ⌈2*U⌉₊ := by
        exact_mod_cast le_trans (lt_of_not_ge h).le (Nat.le_ceil (2*U))
      apply hp
      exact Finset.mem_product.mpr
        ⟨mem_idealsUpTo.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr h1),(Nat.le_of_dvd hnpos (map_dvd Ideal.absNorm (dvd_mul_right p.1 p.2))).trans hb⟩,
         mem_idealsUpTo.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr h2),(Nat.le_of_dvd hnpos (map_dvd Ideal.absNorm (dvd_mul_left p.2 p.1))).trans hb⟩⟩))
  simp only [pairCoefficient,hz,mul_zero]

section
variable (s : ℂ)

theorem pair_fiber (I : Ideal O) :
    ∑' p : MulFiber I, pairCoefficient χ V T D Y U s p.val =
      terminalTerm χ V T D Y U s I := by
  unfold terminalTerm exponentialTerm
  rw [←weighted_fiber χ V D s I,←tsum_mul_right,←tsum_mul_right,←tsum_mul_right]
  apply tsum_congr
  intro p
  simp only [pairCoefficient,p.property]

def dyadicBlock (j k)  :=
  ∑ p ∈ pairSet U, pairCoefficient χ V T D Y U s p *
    DyadicTransfer.annularCutoff V (Ideal.absNorm p.1 / 2 ^j) *
    DyadicTransfer.annularCutoff V (Ideal.absNorm p.2 / 2 ^k)

end

theorem exists_dyadic_block
    (hU : 0 < U) (hT : ∀ x, 2 ≤ x → T x = 0)
    (hV : ∀ x, 0 ≤ x → x ≤ 1 → V x = 1)
    (hVzero : ∀ x, 2 ≤ x → V x = 0) (s) (c)
    (hc : c ≤ ‖∑' I : Ideal O, terminalTerm χ V T D Y U s I‖) :
    ∃ j ∈ Finset.range (length (⌈2*U⌉₊)+1),
      ∃ k ∈ Finset.range (length (⌈2*U⌉₊)+1),
        c ≤ (length (⌈2*U⌉₊)+1 : ℕ) ^2 *‖dyadicBlock χ V T D Y U s j k‖ := by
  rw [show ∑' I : Ideal O, terminalTerm χ V T D Y U s I = ∑ j ∈ Finset.range (length (⌈2*U⌉₊ : ℝ)+1), ∑ k ∈ Finset.range (length (⌈2*U⌉₊ : ℝ)+1), dyadicBlock χ V T D Y U s j k by
      have hX : (0 : ℝ) < ⌈2*U⌉₊ := by positivity
      rw [show ∑' I : Ideal O, terminalTerm χ V T D Y U s I = ∑ p ∈ pairSet U, pairCoefficient χ V T D Y U s p by
          have hsum := (summable_of_hasFiniteSupport (show Function.HasFiniteSupport (pairCoefficient χ V T D Y U s) by
              apply (pairSet U).finite_toSet.subset
              intro p hp
              by_contra hn
              exact hp (pairCoefficient_support χ V T D Y U hU hT s p hn))).hasSum.tsum_fiberwise
            (fun p => p.1*p.2)
          change HasSum (fun I => ∑' p : MulFiber I, pairCoefficient χ V T D Y U s p.val)
            (∑' p, pairCoefficient χ V T D Y U s p) at hsum
          simp_rw [pair_fiber] at hsum
          rw [hsum.tsum_eq]
          exact tsum_eq_sum (pairCoefficient_support χ V T D Y U hU hT s)]
      apply actual_pair_reassembly χ V T hV hVzero D Y U _ _ hX hX s
      intro p hp
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
      obtain ⟨hp1,hp1b⟩ := mem_idealsUpTo.mp h1
      obtain ⟨hp2,hp2b⟩ := mem_idealsUpTo.mp h2
      exact ⟨Ideal.absNorm_eq_zero_iff.not.mp (by omega),
        Ideal.absNorm_eq_zero_iff.not.mp (by omega),by exact_mod_cast hp1b,by exact_mod_cast hp2b⟩] at hc
  obtain ⟨j,hj,k,hk,hb⟩ := exists_large_pair (length (⌈2*U⌉₊))
    (length (⌈2*U⌉₊)) (dyadicBlock χ V T D Y U s)
  grind

theorem nonzero_block_scale_bounds
    (hD : 0 < D) (hU : 0 < U)
    (hT : ∀ x, 2 ≤ x → T x = 0)
    (hV : ∀ x, 0 ≤ x → x ≤ 1 → V x = 1)
    (hVzero : ∀ x, 2 ≤ x → V x = 0) (s) (j k)
    (hb : dyadicBlock χ V T D Y U s j k ≠ 0) :
    2 ^j < 4*D ∧ D/8 < 2 ^j* 2 ^k ∧
      2 ^j* 2 ^k < 8*U := by
  obtain ⟨p,hp,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have hc := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1).1
  simp only [pairCoefficient,ne_eq,mul_eq_zero,not_or] at hc
  obtain ⟨⟨⟨⟨⟨hmu,hfirst⟩,hweight⟩,hexp⟩,hproduct⟩,hterminal⟩ := hc
  apply pair_scale_bounds V T hV hVzero hT
    (Ideal.absNorm p.1) (Ideal.absNorm p.2) D U (by positivity) (by positivity)
    hD hU j k ((mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1).2) ((mul_ne_zero_iff.mp hne).2) hfirst
  · simpa  using hproduct
  · simpa  using hterminal
