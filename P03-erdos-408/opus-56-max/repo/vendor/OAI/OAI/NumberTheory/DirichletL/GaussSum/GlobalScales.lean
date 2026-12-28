module

public import OAI.NumberTheory.DirichletL.Eisenstein.FundamentalDomain

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding Ideal NumberField Set

open scoped Classical

namespace CanonicalQuadraticSieve

open ConcretePrimeRowBridge IdealMobiusDivisorSum CompletedGauss QuadraticSquarefreeKernel

def liftingPrimeElement : O := ActualEisensteinCoordinates.eval 1 3

def liftingPrime  := Ideal.span {liftingPrimeElement}

theorem liftingPrimeElement_norm : ShortDraftLatticeCount.qNat liftingPrimeElement=7 := by
  unfold ShortDraftLatticeCount.qNat liftingPrimeElement
  rw [ShortDraftLatticeCount.coords_eval]
  norm_num [ShortDraftLatticeCount.q]

theorem liftingPrime_norm : Ideal.absNorm liftingPrime=7 := by
  rw [liftingPrime,←qNat_eq_absNorm_span,liftingPrimeElement_norm]

theorem liftingPrime_prime : Prime liftingPrime := by
  apply Ideal.prime_of_isPrime
  · intro h
    have hh := Ideal.absNorm_eq_zero_iff.mpr h
    rw [liftingPrime_norm] at hh
    norm_num at hh
  · exact Ideal.isPrime_of_irreducible_absNorm (by
      rw [liftingPrime_norm,Nat.irreducible_iff_nat_prime]
      exact by decide)

theorem liftingPrime_supported : Supported liftingPrime := by
  apply (supported_span_iff liftingPrimeElement).mpr
  constructor
  · rintro ⟨z,hz⟩
    have h := congrArg ShortDraftLatticeCount.qNat hz
    rw [liftingPrimeElement_norm,ShortDraftLatticeCount.qNat_mul,show ShortDraftLatticeCount.qNat lambda=3 by
        rw [theta_counter_lambda_eq]
        unfold ShortDraftLatticeCount.qNat
        rw [ShortDraftLatticeCount.coords_eval]
        norm_num [ShortDraftLatticeCount.q]] at h
    omega
  · rintro ⟨z,hz⟩
    have h := congrArg ShortDraftLatticeCount.qNat hz
    rw [liftingPrimeElement_norm,ShortDraftLatticeCount.qNat_mul,show ShortDraftLatticeCount.qNat 2=4 by
        rw [show 2=ActualEisensteinCoordinates.eval 2 0 by simp [ActualEisensteinCoordinates.eval]]
        unfold ShortDraftLatticeCount.qNat
        rw [ShortDraftLatticeCount.coords_eval]
        norm_num [ShortDraftLatticeCount.q]] at h
    omega

theorem supported_pow {I : Ideal O} (hI : Supported I) (k : ℕ) : Supported (I^k) := by
  induction k with
  | zero =>
    refine ⟨one_ne_zero,?_⟩
    intro P hP
    change P∈UniqueFactorizationMonoid.normalizedFactors 1 at hP
    rw [UniqueFactorizationMonoid.normalizedFactors_one] at hP
    grind
  | succ k hk =>
    rw [pow_succ]
    exact (supported_mul_iff _ _).mpr ⟨hk,hI⟩

variable (M : ℝ) (I : Ideal O)

theorem exists_lifting_exponent (hI : I≠0)
    (hIM : Ideal.absNorm I ≤M) :
    ∃k, M< 49 ^k* Ideal.absNorm I ∧
      49 ^k* Ideal.absNorm I ≤49*M := by
  have hN : 0<(Ideal.absNorm I:ℝ) := by
    exact_mod_cast Nat.pos_iff_ne_zero.mpr (fun hz => hI (Ideal.absNorm_eq_zero_iff.mp hz))
  obtain ⟨k,hlo,hhi⟩ := exists_nat_pow_near ((le_div_iff₀ hN).mpr (by simpa using hIM))
    (by norm_num : (1:ℝ)<49)
  refine ⟨k+1, (div_lt_iff₀ hN).mp hhi,?_⟩
  · rw [pow_succ]
    nlinarith [(le_div_iff₀ hN).mp hlo]

section
variable (hI : I≠0) (hIM : (Ideal.absNorm I:ℝ)≤M)

def liftingExponent  :=
  (exists_lifting_exponent M I hI hIM).choose

def liftedRow  :=
  (liftingPrime^liftingExponent M I hI hIM)^2*I

theorem liftedRow_norm :
    Ideal.absNorm (liftedRow M I hI hIM) = 49 ^liftingExponent M I hI hIM*(Ideal.absNorm I:ℝ) := by
  simp only [liftedRow,map_mul,map_pow,liftingPrime_norm,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [←pow_mul, Nat.mul_comm, pow_mul]
  norm_num

end

variable (hI : Admissible I) (hIM : (Ideal.absNorm I:ℝ)≤M)

theorem liftedRow_squarefreePart : squarefreePart (liftedRow M I hI.1 hIM)=I :=
  (squarePart_mul_squarefree (pow_ne_zero _ liftingPrime_prime.ne_zero) hI.2.1).2

theorem liftedRow_character (J) (hJ : Admissible J)
    (hPJ : IsCoprime liftingPrime J) :
    quadraticRow J (primaryGenerator (liftedRow M I hI.1 hIM)) =
      quadraticRow J (primaryGenerator I) := by
  rw [liftedRow,canonical_quadraticRow_primary_squarefree J hJ,
    idealZeroMask_primary_eq_indicator J _ hJ.1 (supported_pow liftingPrime_supported _),
    ite_eq_left hPJ.pow_left,one_mul]
