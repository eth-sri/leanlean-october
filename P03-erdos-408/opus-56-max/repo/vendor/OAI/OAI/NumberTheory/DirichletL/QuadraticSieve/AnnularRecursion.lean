module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.GcdReduction

@[expose] public noncomputable section

namespace OAI

open Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding NumberField Set

open scoped SchwartzMap Classical ContDiff

namespace CanonicalQuadraticSieve

section

open CompletedGauss FiniteSieveRestriction QuadraticSquarefreeKernel

variable (N : ℝ) (D : Ideal O) (c : EisensteinEPrimaryPhase.Coord) (a : idealRange N → ℂ) (I : Ideal O)

def rayPairValue  :=
  ∑ J : idealRange N, ∑ lengthScale : idealRange N,
    gcdTerm D (fun _ => I) (fun J => J.val)
      (sectorCoefficient (fun J => columnRay J.val) c a) () J lengthScale

theorem rayPairValue_eq :
    rayPairValue N D c a I = ∑ J : idealRange N, ∑ lengthScale : idealRange N,
      if gcd J.val lengthScale.val = D ∧ columnRay J.val = c ∧ columnRay lengthScale.val = c then
        star (quadraticRow J.val (primaryGenerator I) * a J) *
          (quadraticRow lengthScale.val (primaryGenerator I) * a lengthScale) else 0 := by
  simpa only [rayPairValue, rayGcdBlock, gcdBlock, Fintype.sum_unique, gcdTerm] using
    rayGcdBlock_eq D c (fun _ : Unit => I) (fun J => J.val) a

end

theorem exists_dyadic_shell (n lengthScale : ℕ) (hn : 1 ≤ n) (hL : (n : ℝ) ≤ (2 : ℝ) ^ lengthScale) :
    ∃ j ∈ Finset.range (lengthScale + 1), (2 : ℝ) ^ j / 2 < n ∧ (n : ℝ) ≤ (2 : ℝ) ^ j := by
  have hex : ∃ j : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ j := by grind
  let j := Nat.find hex
  have hj : (n : ℝ) ≤ (2 : ℝ) ^ j := Nat.find_spec hex
  have hjL : j ≤ lengthScale := Nat.find_min' hex hL
  refine ⟨j, Finset.mem_range.mpr (by omega), ?_, hj⟩
  have hjfind : j = Nat.find hex := rfl
  rcases j with _ | j
  · have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    norm_num
    linarith
  · have hprev : ¬ (n : ℝ) ≤ (2 : ℝ) ^ j := Nat.find_min hex (by omega)
    simpa only [pow_succ, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using lt_of_not_ge hprev

end CanonicalQuadraticSieve

namespace QuadraticInitialBound

def annularSieveBump : ContDiffBump (3 / 4 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def annularSieveCutoff : 𝓢(ℝ, ℂ) := by
  have hc : HasCompactSupport (fun t : ℝ => (annularSieveBump t : ℂ)) :=
    annularSieveBump.hasCompactSupport.comp_left Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ (fun t : ℝ => (annularSieveBump t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp annularSieveBump.contDiff
  exact hc.toSchwartzMap hs

@[simp] theorem annularSieveCutoff_apply (t : ℝ) : annularSieveCutoff t = (annularSieveBump t : ℂ) := rfl

section
variable {t : ℝ}

theorem annularSieveBump_eq_one (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) : annularSieveBump t = 1 := by
  apply annularSieveBump.one_of_mem_closedBall
  change dist t (3 / 4) ≤ 1 / 4
  rw [Real.dist_eq, abs_le]
  grind

theorem annularSieveBump_zero_of_le (ht : t ≤ 1 / 4) : annularSieveBump t = 0 := by
  apply annularSieveBump.zero_of_le_dist
  change 1 / 2 ≤ dist t (3 / 4)
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

theorem annularSieveBump_zero_of_ge (ht : 5 / 4 ≤ t) : annularSieveBump t = 0 := by
  apply annularSieveBump.zero_of_le_dist
  change 1 / 2 ≤ dist t (3 / 4)
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

end

@[simp] theorem annularSieveCutoff_zero : annularSieveCutoff 0 = 0 := by
  rw [annularSieveCutoff_apply, annularSieveBump_zero_of_le (by norm_num), Complex.ofReal_zero]

end QuadraticInitialBound

namespace CanonicalQuadraticSieve

section

open CompletedGauss IdealCoprimeSieveOperator DivisorBlockCauchy

variable (M : ℝ)

def annularHighWeight (I : Ideal O)  :=
  QuadraticInitialBound.annularSieveBump (Ideal.absNorm I / M)

variable (N K : ℝ)

def annularHighEnergy (a : idealRange N → ℂ)  :=
  ∑ I : highKernelRange (2 * M) K, annularHighWeight M I.val *
    ‖∑ J : idealRange N, quadraticRow J.val (primaryGenerator I.val) * a J‖ ^ 2

def annularRayGcdBlock (D) (c)
    (a)  :=
  weightedRayGcdBlock D c (fun I : highKernelRange (2 * M) K => I.val)
    (fun J : idealRange N => J.val) (fun I => annularHighWeight M I.val) a

end

open CompletedGauss QuadraticSquarefreeKernel

variable (M : ℝ)

theorem annularHighWeight_eq_zero (hM : 0 < M) (I)
    (hI : 2 * M ≤ Ideal.absNorm I) : annularHighWeight M I = 0 := by
  have ht : 2 ≤ Ideal.absNorm I / M := (le_div_iff₀ hM).mpr (by linarith)
  exact QuadraticInitialBound.annularSieveBump_zero_of_ge (by linarith)

variable (N K : ℝ)

theorem annularRayGcdBlock_eq_finite (D) (c)
    (a) :
    annularRayGcdBlock M N K D c a =
      ∑ I : highKernelRange (2 * M) K, annularHighWeight M I.val * rayPairValue N D c a I.val := by
  rfl

theorem annularRayGcdBlock_eq_tsum (hM : 0 < M)
    (D) (c) (a) :
    annularRayGcdBlock M N K D c a =
      ∑' I : Ideal O, if Supported I ∧ K < Ideal.absNorm (squarefreePart I) then
        QuadraticInitialBound.annularSieveCutoff (Ideal.absNorm I / M) * rayPairValue N D c a I else 0 := by
  rw [annularRayGcdBlock_eq_finite,
    Finset.sum_coe_sort (highKernelRange (2 * M) K) (fun I => (annularHighWeight M I : ℂ) * rayPairValue N D c a I)]
  symm
  rw [tsum_eq_sum (s := highKernelRange (2 * M) K) (fun I hI => ?_)]
  · apply Finset.sum_congr rfl
    intro I hI
    rw [ite_eq_left (by
        have h := mem_highKernelRange.mp hI
        grind), QuadraticInitialBound.annularSieveCutoff_apply]
    rfl
  · by_cases hp : Supported I ∧ K < Ideal.absNorm (squarefreePart I)
    · rw [ite_eq_left hp, QuadraticInitialBound.annularSieveCutoff_apply]
      change (annularHighWeight M I : ℂ) * _ = 0
      rw [annularHighWeight_eq_zero M hM I (show 2 * M < (Ideal.absNorm I : ℝ) by
          by_contra hh
          exact hI (mem_highKernelRange.mpr ⟨hp.1, le_of_not_gt hh, hp.2⟩)).le]
      simp
    grind
