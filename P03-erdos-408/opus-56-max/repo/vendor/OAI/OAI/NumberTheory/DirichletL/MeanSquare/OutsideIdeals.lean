module

public import OAI.NumberTheory.DirichletL.MeanSquare.InputEnergy

@[expose] public noncomputable section

namespace OAI

open Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding NumberField Set

open scoped Classical

namespace InitialMeanSquare

open ConcretePrimeRowBridge CanonicalQuadraticSieve

open FirstPassCubeLabels (primeProductNorm)

variable (S : Finset (Ideal O)) (D : ℕ)

def outsideSquarefreeIdeals : Finset (Ideal O) :=
  (outsideIdealsUpTo S D).filter Squarefree

variable (hbad : fixedBadPrimes ⊆ S)
include hbad

theorem outsideSquarefree_admissible : ∀ I ∈ outsideSquarefreeIdeals S D, Admissible I := by
  intro I hI
  obtain ⟨ho,hs⟩ := Finset.mem_filter.mp hI
  have hn := outsideIdealsUpTo_ne_bot S D I ho
  refine ⟨hn,hs,?_⟩
  intro P hP
  obtain ⟨hp,hd⟩ := (UniqueFactorizationMonoid.mem_normalizedFactors_iff hn).mp hP
  let : P.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  apply (prime_good_iff_not_bad P).mpr
  intro hPb
  exact (mem_outsideIdealsUpTo.mp ho).2.2 P (hbad hPb) hd

theorem selectedIdealTest_outside (hSp : ∀ P ∈ S, Prime P)
    (W : ℝ → ℂ) (b Z) (hZ : 0 < Z)
    (hs : ∀ t, W t ≠ 0 → t ≤ b) (hD : b*Z ≤ D)
    (T) :
    selectedIdealTest (outsideSquarefreeIdeals S D) (fun n => W (n/Z)) T =
    W (primeProductNorm (poolPrimary (outsideSquarefreeIdeals S D)) T/Z) := by
  let F := outsideSquarefreeIdeals S D
  have hF := outsideSquarefree_admissible S D hbad
  rw [poolPrimary_norm F hF T]
  unfold selectedIdealTest
  by_cases hw : W (Ideal.absNorm (∏ i ∈ T,i.val) /Z)=0
  · grind
  · rw [ite_eq_left]
    have ha := poolProduct_admissible F hF T
    apply Finset.mem_filter.mpr
    refine ⟨mem_outsideIdealsUpTo.mpr ⟨Nat.one_le_iff_ne_zero.mpr (fun hz => ha.1 (Ideal.absNorm_eq_zero_iff.mp hz)),?_,by
        intro P hPS hdiv
        obtain ⟨i,hi,hPi⟩ := ((hSp P hPS).dvd_finsetProd_iff
          (fun i : primePool (outsideSquarefreeIdeals S D) => i.val)).mp hdiv
        obtain ⟨I,hIF,hiI⟩ := mem_primePool_iff.mp i.property
        have ho := (Finset.mem_filter.mp hIF).1
        exact (mem_outsideIdealsUpTo.mp ho).2.2 P hPS (hPi.trans ((UniqueFactorizationMonoid.mem_normalizedFactors_iff (outsideIdealsUpTo_ne_bot S D I ho)).mp hiI |>.2))⟩,ha.2.1⟩
    · exact_mod_cast ((div_le_iff₀ hZ).mp (hs _ hw)).trans hD
