module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.PrincipalMajorants

@[expose] public noncomputable section

namespace OAI.CanonicalQuadraticSieve

open Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT NumberField Set

open scoped SchwartzMap Classical

section

section

open ConcretePrimeRowBridge EisensteinSchwartzPoisson TruncatedPrincipalPoisson IdealMobiusDivisorSum

section
variable (G : Ideal O)

def primePoolDensity  :=
  ∏ P : primePool {G}, (1- 1 /(Ideal.absNorm P.val:ℂ))

theorem principalTruncation_scaled (hG : Squarefree G)
    (W) (c X Z) :
    c *principalTruncation (fun P : primePool {G} => P.val) Finset.univ W X Z =
      (c*X:ℝ) *paperRadialFourier W 0*primePoolDensity G -
      paperRadialFourier W 0 * (∑ d ∈ idealDivisors G, if Z < Ideal.absNorm d then
        UniqueFactorizationMonoid.moebius d *((c*X / Ideal.absNorm d :ℝ):ℂ) else 0) -
      W 0 * ∑ d ∈ idealDivisors G, if Ideal.absNorm d ≤ Z then
        UniqueFactorizationMonoid.moebius d *(c:ℂ) else 0 := by
  classical
  rw [principalTruncation_eq_ideal_divisors G hG,show (∑ d ∈ idealDivisors G, if Z < (Ideal.absNorm d:ℝ) then (UniqueFactorizationMonoid.moebius d:ℂ)*((c*X /(Ideal.absNorm d:ℝ):ℝ):ℂ) else 0) = ((c*X:ℝ):ℂ)* ∑ d ∈ idealDivisors G, if Z < (Ideal.absNorm d:ℝ) then (UniqueFactorizationMonoid.moebius d:ℂ)/(Ideal.absNorm d:ℂ) else 0 by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : Z < (Ideal.absNorm d:ℝ)
      · simp only [hd,ite_true,Complex.ofReal_div,Complex.ofReal_natCast]
        ring
      grind,show (∑ d ∈ idealDivisors G, if (Ideal.absNorm d:ℝ) ≤ Z then (UniqueFactorizationMonoid.moebius d:ℂ)*c else 0) = c* ∑ d ∈ idealDivisors G, if Ideal.absNorm d ≤ Z then (UniqueFactorizationMonoid.moebius d:ℂ) else 0 by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      grind]
  unfold primePoolDensity
  push_cast
  ring

end

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

def unrestrictedPrincipalDensity
    (rows : m → Ideal O) (left) (right)
    (a : n → ℂ) (b : p → ℂ) (R)  :=
  ∑ i, ∑ j, ∑ k, unrestrictedPairTerm rows left right a b i j k *
    Real.sqrt (R/ Ideal.absNorm (rows i)) *primePoolDensity (left j*right k)

variable (W : ℝ → ℂ) (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O) (a : n → ℂ) (b : p → ℂ) (M F : ℝ) (Z : m → ℝ)

def unrestrictedDualPrincipalTruncation  :=
  ∑ i, ∑ j, ∑ k, unrestrictedPairTerm rows left right a b i j k *
    ((M/(Real.sqrt (Ideal.absNorm (left j) * Ideal.absNorm (right k))*F):ℝ) *
      principalTruncation (fun P : primePool {left j*right k} => P.val) Finset.univ W
        (Real.sqrt (F* Ideal.absNorm (left j) * Ideal.absNorm (right k) /
          (M* Ideal.absNorm (rows i)))) (Z i))

omit [DecidableEq m] [DecidableEq n] [DecidableEq p] in
theorem unrestrictedDualPrincipalTruncation_eq (hM : 0 < M) (hF : 0 < F)
    (hrows : ∀ i, rows i ≠ 0) (hleft : ∀ j, Admissible (left j)) (hright : ∀ k, Admissible (right k)) :
    unrestrictedDualPrincipalTruncation W rows left right a b M F Z =
      paperRadialFourier W 0*unrestrictedPrincipalDensity rows left right a b (M/F) -
      paperRadialFourier W 0*unrestrictedLargePrincipalSum rows left right a b M F Z -
      W 0*unrestrictedSmallPrincipalSum rows left right a b M F (fun d i => Ideal.absNorm d ≤ Z i) := by
  classical
  have hpos (I : Ideal O) (hI : I ≠ 0) : 0 < (Ideal.absNorm I:ℝ) := by
    exact_mod_cast Nat.pos_iff_ne_zero.mpr (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))
  have ht (i : m) (j : n) (k : p) :
      unrestrictedPairTerm rows left right a b i j k *
        (((M/(Real.sqrt ((Ideal.absNorm (left j):ℝ)*(Ideal.absNorm (right k):ℝ))*F):ℝ):ℂ) *
          principalTruncation (fun P : primePool {left j*right k} => P.val) Finset.univ W
            (Real.sqrt (F*(Ideal.absNorm (left j):ℝ)*(Ideal.absNorm (right k):ℝ)/
              (M*(Ideal.absNorm (rows i):ℝ)))) (Z i)) =
      paperRadialFourier W 0 * (unrestrictedPairTerm rows left right a b i j k *
        ((Real.sqrt (M/F /(Ideal.absNorm (rows i):ℝ)):ℝ):ℂ)*primePoolDensity (left j*right k)) -
      paperRadialFourier W 0 * (unrestrictedPairTerm rows left right a b i j k *
        ∑ d ∈ idealDivisors (left j*right k), if Z i < (Ideal.absNorm d:ℝ) then
          (UniqueFactorizationMonoid.moebius d:ℂ)*
            ((Real.sqrt (M/F /(Ideal.absNorm (rows i):ℝ))/(Ideal.absNorm d:ℝ):ℝ):ℂ) else 0) -
      W 0 * (unrestrictedPairTerm rows left right a b i j k *
        ∑ d ∈ idealDivisors (left j*right k), if (Ideal.absNorm d:ℝ) ≤ Z i then
          (UniqueFactorizationMonoid.moebius d:ℂ)*
            ((M/(Real.sqrt ((Ideal.absNorm (left j):ℝ)*(Ideal.absNorm (right k):ℝ))*F):ℝ):ℂ) else 0) := by
    by_cases hc : IsCoprime (left j) (right k)
    · have hsq : Squarefree (left j*right k) :=
        squarefree_mul_iff.mpr ⟨hc.isRelPrime,(hleft j).2.1,(hright k).2.1⟩
      rw [principalTruncation_scaled _ hsq,dual_principal_prefactor_identity M F (Ideal.absNorm (rows i))
        (Ideal.absNorm (left j)) (Ideal.absNorm (right k)) hM hF
        (hpos _ (hrows i)) (hpos _ (hleft j).1) (hpos _ (hright k).1)]
      ring
    · have hz : unrestrictedPairTerm rows left right a b i j k = 0 := by
        simp only [unrestrictedPairTerm,hc,ite_false]
      grind
  unfold unrestrictedDualPrincipalTruncation
  simp_rw [ht]
  simp only [unrestrictedPrincipalDensity,unrestrictedLargePrincipalSum,unrestrictedSmallPrincipalSum,
    Finset.sum_sub_distrib,Finset.mul_sum]

end

section

open ConcretePrimeRowBridge EisensteinSchwartzPoisson TruncatedPrincipalPoisson UnrestrictedIdealReindex GaussGeneratorTransport

theorem dualPrincipalIdeal_truncated_all_conductors
    (I J) (hI : Admissible I) (hJ : Admissible J)
    (V : 𝓢(ℝ,ℂ)) (X Y Z lengthScale) (hX : 0<X) :
    dualPrincipalIdeal I J V X = (6:ℂ)⁻¹ *
      (principalTruncation (fun P : primePool {I*J} => P.val) Finset.univ V X Z +
       middleTruncation (fun P : primePool {I*J} => P.val) Finset.univ V X Y Z lengthScale +
       truncationError (fun P : primePool {I*J} => P.val) Finset.univ V X Y Z lengthScale) := by
  let P := fun P : primePool {I*J} => P.val
  let f : O → ℂ := fun z => rowCoprimeMask P Finset.univ z *
    if z=0 then 0 else V (‖eisEmbedding z‖^2/X)
  have h0 : f 0=0 := by grind
  have hu (u : Oˣ) (z : O) : f (u.val*z)=f z := by
    dsimp only [f]
    rw [QuadraticUnitInvariance.rowCoprimeMask_unit_mul,norm_eisEmbedding_unit_mul]
    simp only [mul_eq_zero,u.ne_zero,false_or]
  have he := tsum_unit_invariant_of_zero f (by
      apply Summable.of_norm
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (by simpa  using actual_eisenstein_summable_norm (scaledRadialTest V X hX))
      intro z
      dsimp only [f]
      by_cases hz : z=0
      · simp only [hz,ite_true,mul_zero,norm_zero]
        exact norm_nonneg _
      · rw [ite_eq_right hz,norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (QuadraticUnitInvariance.rowCoprimeMask_norm_le_one P Finset.univ z)) h0 hu
  have hm (z : O) : rowCoprimeMask P Finset.univ z=idealZeroMask I z*idealZeroMask J z := by
    rw [singleton_rowCoprimeMask_eq_idealZeroMask,idealZeroMask_mul I J hI.1 hJ.1]
  have hd : ∑' A : NonzeroIdeal, f (idealGenerator A.val) =dualPrincipalIdeal I J V X := by
    unfold dualPrincipalIdeal
    apply tsum_congr
    intro A
    simp only [f,hm,ite_eq_right (idealGenerator_ne_zero A.val A.property),idealGenerator_norm_sq]
  rw [hd] at he
  have hs : principalTruncation P Finset.univ V X Z + middleTruncation P Finset.univ V X Y Z lengthScale +
      truncationError P Finset.univ V X Y Z lengthScale = ∑' z : O, f z := by
    unfold truncationError
    ring
  grind

end

open ConcretePrimeRowBridge EisensteinSchwartzPoisson IdealCoprimeSieveOperator

section

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def retainedDualPrincipalSum (W : 𝓢(ℝ,ℂ))
    (rows : m → Ideal O) (cols) (a : n → ℂ) (M F)  :=
  ∑ i, ∑ j, ∑ k, unrestrictedPairTerm rows cols cols a a i j k *
    ((M/(Real.sqrt (Ideal.absNorm (cols j) * Ideal.absNorm (cols k))*F):ℝ) *
      dualPrincipalIdeal (cols j) (cols k) W
        (Real.sqrt (F* Ideal.absNorm (cols j) * Ideal.absNorm (cols k) /
          (M* Ideal.absNorm (rows i)))))

end

lemma norm_four_correction_terms (A B C D : ℂ) :
    ‖-A-B+C+D‖ ≤ ‖A‖+‖B‖+‖C‖+‖D‖ := by
  have hab := norm_sub_le (-A) B
  have habc := norm_add_le (-A-B) C
  have habcd := norm_add_le (-A-B+C) D
  simp only [norm_neg] at hab
  linarith

lemma sum_ideal_subtype_dyadic {A } [AddCommMonoid A]
    (S : Finset (Ideal O)) (K) (f : Ideal O → A) :
    ∑ I : S, f I.val = ∑ j : Fin (columnDyadicLength K+1),
      ∑ I : divisorDyadicBin S K j, f I.val := by
  classical
  rw [Finset.sum_coe_sort S f,sum_divisorDyadicBins S K f]
  exact Finset.sum_congr rfl (fun j _ => (Finset.sum_coe_sort (divisorDyadicBin S K j) f).symm)

def retainedDualMajorant {n } [Fintype n]
    (s : Finset (ℕ×ℕ)) (C) (l)
    {α } (hexp : HasSieveExponent α) (deltaLoss : ℝ) (hδ : 0<deltaLoss)
    (ε : ℝ) (hε : 0<ε) (B N M F T) (a : n → ℂ) (W : 𝓢(ℝ,ℂ))  :=
  ‖paperRadialFourier W 0‖*(4*smallPrincipalMajorant hexp deltaLoss hδ ε hε B N M F (1/2) a a) +
  ‖W 0‖*(4*smallPrincipalMajorant hexp deltaLoss hδ ε hε B N M F T a a) +
  4*dualMiddleMajorant hexp deltaLoss hδ ε hε B N M F T a a W +
  16384*B*N*(2*M/(F*N) *(supportConstant ε hε*(N*N)^ε *
    (C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/T^l))*∑ j, ‖a j‖^2

end

open QuadraticSquarefreeKernel CompletedGauss

variable (M K : ℝ)

def highSquareParts : Finset (Ideal O) := (highKernelRange M K).image squarePart

theorem highSquareParts_bounds (hK : 0 < K) (A)
    (hA : A ∈ highSquareParts M K) :
    Supported A ∧ 1 ≤ (Ideal.absNorm A : ℝ) ∧
    Ideal.absNorm A ≤ Real.sqrt (M/K) ∧
    1 ≤ M/ Ideal.absNorm A ^2 := by
  obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨hs,hN,hlarge⟩ := mem_highKernelRange.mp hI
  have hparts := (supported_square_parts I).mp hs
  have hna : 1 ≤ (Ideal.absNorm (squarePart I) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hparts.1.1 (Ideal.absNorm_eq_zero_iff.mp h))
  have hnb : 1 ≤ (Ideal.absNorm (squarefreePart I) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hparts.2.1 (Ideal.absNorm_eq_zero_iff.mp h))
  have hprod : (Ideal.absNorm (squarePart I) : ℝ)^2*(Ideal.absNorm (squarefreePart I) : ℝ) ≤ M := by
    have he : (Ideal.absNorm (squarePart I) : ℝ)^2*(Ideal.absNorm (squarefreePart I) : ℝ) =
        Ideal.absNorm I := by exact_mod_cast norm_decomposition I
    linarith
  have hsquare : (Ideal.absNorm (squarePart I) : ℝ)^2 ≤ M/K := by
    apply (le_div_iff₀ hK).mpr
    nlinarith
  refine ⟨hparts.1,hna,by nlinarith [Real.sq_sqrt (by nlinarith),Real.sqrt_nonneg (M/K)],?_⟩
  apply (le_div_iff₀ (by positivity : 0 < (Ideal.absNorm (squarePart I) : ℝ)^2)).mpr
  nlinarith

def highSquarePartFiber (A : Ideal O) : Finset (Ideal O) :=
  (highKernelRange M K).filter (fun I => squarePart I = A)
