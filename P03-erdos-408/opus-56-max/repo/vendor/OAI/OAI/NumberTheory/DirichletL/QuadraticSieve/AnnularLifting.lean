module

public import OAI.NumberTheory.DirichletL.GaussSum.GlobalScales
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public noncomputable section

namespace OAI.CanonicalQuadraticSieve

open MulChar Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding Ideal NumberField Set

open scoped Classical

section

section

open ConcretePrimeRowBridge CompletedGauss QuadraticSquarefreeKernel

section
variable (M K : ℝ)

def squarefreeHighRange  :=
  (idealRange M).filter (fun I => K< Ideal.absNorm I)

def annularLift (I : squarefreeHighRange M K)  :=
  liftedRow M I.val (mem_idealRange.mp (Finset.mem_filter.mp I.property).1).1.1
    (mem_idealRange.mp (Finset.mem_filter.mp I.property).1).2

end

lemma exists_lifted_annular_scale (M x : ℝ) (hM : 0<M) (hx : M<x) (hupper : x≤49*M) :
    ∃j : Fin 7, 2 ^j.val*M /2≤x ∧ x≤ 2 ^j.val*M := by
  have hratio : 1≤x/M := (le_div_iff₀ hM).mpr (by linarith)
  obtain ⟨k,hlo,hhi⟩ := exists_nat_pow_near hratio (by norm_num : (1:ℝ)<2)
  have hratioU : x/M≤49 := (div_le_iff₀ hM).mpr hupper
  have hk : k<6 := by
    by_contra hn
    have h6 : 6≤k := by omega
    have hp : (2:ℝ)^6≤(2:ℝ)^k := pow_le_pow_right₀ (by norm_num) h6
    grind
  refine ⟨⟨k+1,by omega⟩,?_,?_⟩
  · have hl := (le_div_iff₀ hM).mp hlo
    simpa only [pow_succ,mul_assoc,mul_div_assoc,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] using hl
  · exact ((div_lt_iff₀ hM).mp hhi).le

lemma sum_injective_mask_le {ι } [Fintype ι]
    (f : ι → Ideal O) (hf : Function.Injective f) (S)
    (v : Ideal O → ℝ) (hv : ∀I, 0≤v I) :
    (∑i, if f i∈S then v (f i) else 0)≤∑I∈S,v I := by
  classical
  rw [←Finset.sum_filter, ←Finset.sum_image (f := v) (g := f) (by intro i hi j hj he; exact hf he)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · grind
  grind

theorem squarefreeHigh_energy_le_annuli (M N K) (hM : 0<M)
    (a) (hcop : ∀J, a J≠0 → IsCoprime liftingPrime J.val) :
    ∑I : squarefreeHighRange M K,
      ‖∑J : idealRange N, quadraticRow J.val (primaryGenerator I.val)*a J‖^2 ≤
      ∑j : Fin 7, annularHighEnergy (2 ^j.val*M) N K a := by
  classical
  let E := fun I : Ideal O => ‖∑J : idealRange N, quadraticRow J.val (primaryGenerator I)*a J‖^2
  have hE (I : Ideal O) : 0≤E I := sq_nonneg _
  have hlift :
      ∑I : squarefreeHighRange M K, E I.val = ∑I : squarefreeHighRange M K, E (annularLift M K I) := by
    apply Finset.sum_congr rfl
    intro I _
    dsimp only [E]
    rw [show ∑J : idealRange N, quadraticRow J.val (primaryGenerator (annularLift M K I))*a J = ∑J : idealRange N, quadraticRow J.val (primaryGenerator I.val)*a J by
        apply Finset.sum_congr rfl
        intro J _
        by_cases hz : a J=0
        · grind
        · rw [annularLift,liftedRow_character M I.val
            (mem_idealRange.mp (Finset.mem_filter.mp I.property).1).1 _ J.val
            (mem_idealRange.mp J.property).1 (hcop J hz)]]
  change ∑I : squarefreeHighRange M K, E I.val ≤_
  rw [hlift]
  have hpoint (I : squarefreeHighRange M K) : E (annularLift M K I) ≤
      ∑j : Fin 7, if annularLift M K I∈highKernelRange (2*((2:ℝ)^j.val*M)) K then
        annularHighWeight ((2:ℝ)^j.val*M) (annularLift M K I)*E (annularLift M K I) else 0 := by
    have hp := show Supported (annularLift M K I) ∧ K<(Ideal.absNorm (squarefreePart (annularLift M K I)):ℝ) ∧ M<(Ideal.absNorm (annularLift M K I):ℝ) ∧ (Ideal.absNorm (annularLift M K I):ℝ)≤49*M by
        have hi := mem_idealRange.mp (Finset.mem_filter.mp I.property).1
        have hn := show M<(Ideal.absNorm (liftedRow M I.val hi.1.1 hi.2):ℝ) ∧ (Ideal.absNorm (liftedRow M I.val hi.1.1 hi.2):ℝ)≤49*M by
            rw [liftedRow_norm]
            exact (exists_lifting_exponent M I.val hi.1.1 hi.2).choose_spec
        refine ⟨(supported_mul_iff _ _).mpr
            ⟨supported_pow (supported_pow liftingPrime_supported _) _,admissible_supported hi.1⟩,?_,hn⟩
        simpa only [annularLift,liftedRow_squarefreePart M I.val hi.1] using (Finset.mem_filter.mp I.property).2
    obtain ⟨j,hjlo,hjhi⟩ := exists_lifted_annular_scale M _ hM hp.2.2.1 hp.2.2.2
    have hMj : 0<(2:ℝ)^j.val*M := by positivity
    have hm : annularLift M K I∈highKernelRange (2*((2:ℝ)^j.val*M)) K :=
      mem_highKernelRange.mpr ⟨hp.1,by linarith,hp.2.1⟩
    have hw : annularHighWeight ((2:ℝ)^j.val*M) (annularLift M K I)=1 := by
      apply QuadraticInitialBound.annularSieveBump_eq_one
      · exact (le_div_iff₀ hMj).mpr (by linarith)
      · exact (div_le_one hMj).mpr hjhi
    have hh := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 7)))
      (f := fun j => if annularLift M K I∈highKernelRange (2*((2:ℝ)^j.val*M)) K then
        annularHighWeight ((2:ℝ)^j.val*M) (annularLift M K I)*E (annularLift M K I) else 0)
      (fun j _ => by split_ifs; exact mul_nonneg QuadraticInitialBound.annularSieveBump.nonneg (hE _); exact le_rfl)
      (Finset.mem_univ j)
    simpa only [hm,ite_true,hw,one_mul] using hh
  calc
    _ ≤ ∑I : squarefreeHighRange M K, ∑j : Fin 7,
        if annularLift M K I∈highKernelRange (2*((2:ℝ)^j.val*M)) K then
          annularHighWeight ((2:ℝ)^j.val*M) (annularLift M K I)*E (annularLift M K I) else 0 :=
      Finset.sum_le_sum (fun I _ => hpoint I)
    _ = ∑j : Fin 7, ∑I : squarefreeHighRange M K,
        if annularLift M K I∈highKernelRange (2*((2:ℝ)^j.val*M)) K then
          annularHighWeight ((2:ℝ)^j.val*M) (annularLift M K I)*E (annularLift M K I) else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      rw [annularHighEnergy,Finset.sum_coe_sort (highKernelRange (2*((2:ℝ)^j.val*M)) K)
        (fun I => annularHighWeight ((2:ℝ)^j.val*M) I*E I)]
      exact sum_injective_mask_le (annularLift M K) (by
          intro I J h
          have he := congrArg squarefreePart h
          apply Subtype.ext
          simpa only [annularLift,
            liftedRow_squarefreePart M I.val (mem_idealRange.mp (Finset.mem_filter.mp I.property).1).1,
            liftedRow_squarefreePart M J.val (mem_idealRange.mp (Finset.mem_filter.mp J.property).1).1] using he)
        (highKernelRange (2*((2:ℝ)^j.val*M)) K)
        (fun I => annularHighWeight ((2:ℝ)^j.val*M) I*E I)
        (fun I => mul_nonneg QuadraticInitialBound.annularSieveBump.nonneg (hE I))

end

section

open ConcretePrimeRowBridge IdealMobiusDivisorSum FiniteSieveRestriction

variable (N : ℝ)

def liftingDivisibleColumns : Finset (idealRange N) :=
  Finset.univ.filter (fun J => liftingPrime∣J.val)

def liftingQuotientColumn (J : liftingDivisibleColumns N) : idealRange N :=
  ⟨idealQuotient liftingPrime J.val.val, by
    have hd := (Finset.mem_filter.mp J.property).2
    have hj := mem_idealRange.mp J.val.property
    refine mem_idealRange.mpr ⟨admissible_idealQuotient hj.1 hd,?_⟩
    have hn := idealQuotient_norm_le liftingPrime_prime.ne_zero hd N hj.2
    rw [liftingPrime_norm] at hn
    linarith⟩

theorem liftingQuotientColumn_injective : Function.Injective (liftingQuotientColumn N) := by
  intro I J h
  apply Subtype.ext
  apply Subtype.ext
  exact idealQuotient_injective_on liftingPrime
    (Finset.mem_filter.mp I.property).2 (Finset.mem_filter.mp J.property).2 (congrArg Subtype.val h)

section
variable (a : idealRange N → ℂ)

def liftingFreeCoefficient  :=
  fun J => if liftingPrime∣J.val then 0 else a J

def liftingDividedCoefficient  :=
  extendByZero Finset.univ (liftingQuotientColumn N) (fun J => a J.val)

theorem liftingDividedCoefficient_coprime
    (J) (hJ : liftingDividedCoefficient N a J≠0) : IsCoprime liftingPrime J.val := by
  classical
  obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp (by
      by_contra hn
      exact hJ (extendByZero_zero _ _ _ _ hn))
  have hdiv := (Finset.mem_filter.mp I.property).2
  exact ideals_coprime_of_relprime _ _ (squarefree_mul_iff.mp (show Squarefree (liftingPrime*idealQuotient liftingPrime I.val.val) by
      rw [idealQuotient_mul hdiv]
      exact (mem_idealRange.mp I.val.property).1.2.1)).1

section
variable (z : O)

theorem liftingDividedCoefficient_row_sum :
    ∑J : idealRange N, quadraticRow J.val z*liftingDividedCoefficient N a J =
      ∑J : liftingDivisibleColumns N, quadraticRow (idealQuotient liftingPrime J.val.val) z*a J.val := by
  simpa only [liftingDividedCoefficient,liftingQuotientColumn] using
    extendByZero_matrix Finset.univ (liftingQuotientColumn N)
      (fun J => a J.val) (fun _ J => quadraticRow J.val z) ()

theorem liftingCoefficient_row_split :
    ∑J : idealRange N, quadraticRow J.val z*a J =
      ∑J : idealRange N, quadraticRow J.val z*liftingFreeCoefficient N a J +
      quadraticRow liftingPrime z* ∑J : idealRange N, quadraticRow J.val z*liftingDividedCoefficient N a J := by
  rw [liftingDividedCoefficient_row_sum,Finset.mul_sum,
    Finset.sum_coe_sort (liftingDivisibleColumns N)
      (fun J => quadraticRow liftingPrime z*(quadraticRow (idealQuotient liftingPrime J.val) z*a J))]
  simp only [liftingDivisibleColumns,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro J _
  by_cases hd : liftingPrime∣J.val
  · simp only [hd,ite_true,liftingFreeCoefficient,mul_zero,zero_add]
    rw [quadraticRow_divisor_factor J.val liftingPrime (mem_idealRange.mp J.property).1 hd z]
    ring
  · simp only [hd,ite_false,liftingFreeCoefficient,add_zero]

end

theorem liftingCoefficient_energy :
    ∑J : idealRange N, ‖liftingFreeCoefficient N a J‖^2 +
      ∑J : idealRange N, ‖liftingDividedCoefficient N a J‖^2 = ∑J, ‖a J‖^2 := by
  have he := extendByZero_energy Finset.univ (liftingQuotientColumn N)
    (fun J => a J.val) (liftingQuotientColumn_injective N).injOn
  change ∑J : idealRange N, ‖liftingDividedCoefficient N a J‖^2 =
    ∑J : liftingDivisibleColumns N, ‖a J.val‖^2 at he
  rw [he,Finset.sum_coe_sort (liftingDivisibleColumns N) (fun J => ‖a J‖^2)]
  simp only [liftingDivisibleColumns,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro J _
  by_cases hd : liftingPrime∣J.val <;>
    simp only [liftingFreeCoefficient,hd,ite_true,ite_false,norm_zero,zero_pow (by decide : 2≠0),zero_add,add_zero]

theorem liftingCoefficient_row_energy (z) :
    ‖∑J : idealRange N, quadraticRow J.val z*a J‖^2 ≤
      2*(‖∑J : idealRange N, quadraticRow J.val z*liftingFreeCoefficient N a J‖^2 +
        ‖∑J : idealRange N, quadraticRow J.val z*liftingDividedCoefficient N a J‖^2) := by
  rw [liftingCoefficient_row_split]
  let u := ∑J : idealRange N, quadraticRow J.val z*liftingFreeCoefficient N a J
  let v := ∑J : idealRange N, quadraticRow J.val z*liftingDividedCoefficient N a J
  have hp : ‖quadraticRow liftingPrime z*v‖≤‖v‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (quadraticRow_norm_le_one _ _)
  nlinarith [sq_nonneg (‖u‖-‖v‖), pow_le_pow_left₀ (norm_nonneg _) (show ‖u+quadraticRow liftingPrime z*v‖≤‖u‖+‖v‖ by linarith [norm_add_le u (quadraticRow liftingPrime z*v)]) 2]

end

theorem liftingDividedCoefficient_shell (X) (a)
    (ha : CoefficientOnShell N X a) : CoefficientOnShell N (X/7) (liftingDividedCoefficient N a) := by
  classical
  intro J hJ
  obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp (by
      by_contra hn
      exact hJ (extendByZero_zero _ _ _ _ hn))
  have he : liftingDividedCoefficient N a (liftingQuotientColumn N I)=a I.val :=
    extendByZero_apply_image _ _ _ (liftingQuotientColumn_injective N).injOn I (Finset.mem_univ I)
  have hs := ha I.val (by grind)
  change X/7 /2< Ideal.absNorm (idealQuotient liftingPrime I.val.val) ∧
    Ideal.absNorm (idealQuotient liftingPrime I.val.val) ≤X/7
  rw [idealQuotient_norm_eq liftingPrime I.val.val liftingPrime_prime.ne_zero
    (Finset.mem_filter.mp I.property).2,liftingPrime_norm]
  grind

end

section

open ConcretePrimeRowBridge CompletedGauss

variable (M N : ℝ)

def ballQuadraticEnergy (a : idealRange N → ℂ)  :=
  ∑I : idealRange M, ‖∑J : idealRange N, quadraticRow J.val (primaryGenerator I.val)*a J‖^2

theorem ballQuadraticEnergy_lifted_annuli (K) (hM : 0<M) (a) :
    ballQuadraticEnergy M N a ≤ sieveNorm K N* ∑J, ‖a J‖^2 +
      2*(∑j : Fin 7, annularHighEnergy (2 ^j.val*M) N K (liftingFreeCoefficient N a) +
        ∑j : Fin 7, annularHighEnergy (2 ^j.val*M) N K (liftingDividedCoefficient N a)) := by
  have hs : ∑I : squarefreeHighRange M K,
      ‖∑J : idealRange N, quadraticRow J.val (primaryGenerator I.val)*a J‖^2 ≤
      2*(∑I : squarefreeHighRange M K,
          ‖∑J : idealRange N, quadraticRow J.val (primaryGenerator I.val)*liftingFreeCoefficient N a J‖^2 +
        ∑I : squarefreeHighRange M K,
          ‖∑J : idealRange N, quadraticRow J.val (primaryGenerator I.val)*liftingDividedCoefficient N a J‖^2) := by
    calc
      _ ≤ _ :=
        Finset.sum_le_sum (fun I _ => liftingCoefficient_row_energy N a _)
      _ = _ := by rw [←Finset.mul_sum,Finset.sum_add_distrib]
  linarith [show ballQuadraticEnergy M N a ≤ sieveNorm K N* ∑J, ‖a J‖^2 + ∑I : squarefreeHighRange M K, ‖∑J : idealRange N, quadraticRow J.val (primaryGenerator I.val)*a J‖^2 by
      classical
      let E := fun I => ‖∑J : idealRange N, quadraticRow J.val (primaryGenerator I)*a J‖^2
      have hlo : ∑I∈(idealRange M).filter (fun I => Ideal.absNorm I ≤K), E I ≤
          sieveNorm K N* ∑J, ‖a J‖^2 := by
        calc
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
              intro I hI
              exact mem_idealRange.mpr ⟨(mem_idealRange.mp (Finset.mem_filter.mp hI).1).1,(Finset.mem_filter.mp hI).2⟩) (fun I hI hnot => sq_nonneg _)
          _ = _ := (Finset.sum_coe_sort (idealRange K) E).symm
          _ ≤ _ := FiniteSieveOperator.energy_bound (matrix K N) a
      change ∑I : idealRange M,E I.val ≤_+ ∑I : squarefreeHighRange M K,E I.val
      rw [Finset.sum_coe_sort (idealRange M) E,
        ←Finset.sum_filter_add_sum_filter_not (idealRange M) (fun I => Ideal.absNorm I ≤K) E, Finset.sum_coe_sort (squarefreeHighRange M K) E]
      simp only [not_le,squarefreeHighRange]
      linarith, squarefreeHigh_energy_le_annuli M N K hM (liftingFreeCoefficient N a) (by
      intro J hJ
      apply ideals_coprime_of_relprime
      apply liftingPrime_prime.irreducible.isRelPrime_iff_not_dvd.mpr
      intro hd
      exact hJ (by simp only [liftingFreeCoefficient,hd,ite_true])), squarefreeHigh_energy_le_annuli M N K hM (liftingDividedCoefficient N a) (liftingDividedCoefficient_coprime N a)]

end

open CompletedGauss

theorem ballQuadraticEnergy_mono {M M' N } (hM : M≤M') (a) :
    ballQuadraticEnergy M N a≤ballQuadraticEnergy M' N a := by
  unfold ballQuadraticEnergy
  rw [Finset.sum_coe_sort (idealRange M)
    (fun I => ‖∑J : idealRange N, quadraticRow J.val (primaryGenerator I)*a J‖^2),
    Finset.sum_coe_sort (idealRange M')
    (fun I => ‖∑J : idealRange N, quadraticRow J.val (primaryGenerator I)*a J‖^2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (idealRange_mono hM) (fun I hI hnot => sq_nonneg _)

variable (M N : ℝ)

theorem ballQuadraticEnergy_coefficientAtScale (X : ℝ) (a)
    (ha : ∀J, a J≠0 → (Ideal.absNorm J.val:ℝ)≤X) :
    ballQuadraticEnergy M N a=ballQuadraticEnergy M X (coefficientAtScale N X a) := by
  unfold ballQuadraticEnergy
  simp_rw [coefficientAtScale_row_sum N X a ha]

variable (lengthScale : ℕ) (hNL : N≤(2:ℝ)^lengthScale) (a : idealRange N → ℂ)

theorem ballQuadraticEnergy_column_shells :
    ballQuadraticEnergy M N a ≤ (lengthScale+1)*∑j : Fin (lengthScale+1),
      ballQuadraticEnergy M N (dyadicColumnCoefficient N lengthScale hNL j a) := by
  simpa only [one_mul,ballQuadraticEnergy] using
    weighted_energy_column_shells N lengthScale hNL
      (fun I : idealRange M => fun J => quadraticRow J.val (primaryGenerator I.val))
      (fun _ => 1) (fun _ => by norm_num) a

theorem ballQuadraticEnergy_column_shells_at_scale :
    ballQuadraticEnergy M N a ≤ (lengthScale+1)*∑j : Fin (lengthScale+1),
      ballQuadraticEnergy M (2 ^j.val)
        (coefficientAtScale N (2 ^j.val) (dyadicColumnCoefficient N lengthScale hNL j a)) := by
  apply (ballQuadraticEnergy_column_shells M N lengthScale hNL a).trans_eq
  apply congrArg (fun x : ℝ => (lengthScale + 1) * x)
  apply Finset.sum_congr rfl
  intro j _
  exact ballQuadraticEnergy_coefficientAtScale M N _ _
    (fun J hJ => (dyadicColumnCoefficient_shell N lengthScale hNL j a J hJ).2)

end

section

open ConcretePrimeRowBridge CompletedGauss IdealCoprimeSieveOperator DivisorBlockCauchy

theorem gcdPool_admissible {n } [Fintype n] (cols : n → Ideal O)
    (hcols : ∀j, Admissible (cols j)) (D) (hD : D∈gcdPool cols) : Admissible D := by
  obtain ⟨⟨j,k⟩,_,rfl⟩ := Finset.mem_image.mp hD
  exact admissible_of_dvd (hcols j) (GCDMonoid.gcd_dvd_left _ _)

theorem HasSieveExponent.annular_energy_from_scalar_cost {α } (hexp : HasSieveExponent α)
    (hα : 1/2≤α) (deltaLoss) (hδ : 0<deltaLoss) (l A) :
    ∃ (sD sS sT : Finset (ℕ×ℕ)) (CD CS CT CP CH : ℝ),
      0<CD ∧ 0<CS ∧ 0<CT ∧ 0<CP ∧ 0<CH ∧
      ∀ (ε : ℝ) (hε : 0<ε) (M N K T H C : ℝ),
      1≤M → 1≤N → 1≤K → 4≤T → 0<H → H≤N/2 → 0≤C →
      (∀D∈gcdPool (fun J : idealRange N => J.val), Ideal.absNorm D ≤H →
        poissonComparisonMajorant sD sS sT CD CS CT CP l A hexp deltaLoss hδ ε hε
          (commonMaskIdeal D) K (N/ Ideal.absNorm D) M T
          (fun _ : Unit => 1) QuadraticInitialBound.annularSieveCutoff≤C) →
      ∀ (a : idealRange N → ℂ), CoefficientOnShell N N a →
      annularHighEnergy M N K a ≤
        16*(C/6 *(divisorConstant ε hε*N^ε) +
          CH*(2*M *(N/H))^deltaLoss*(2*M+Real.sqrt (2*M /K)*(N/H)^α) *
            (supportConstant ε hε*divisorConstant ε hε)*(N^ε)^2)*∑J,‖a J‖^2 := by
  obtain ⟨sD,sS,sT,CD,CS,CT,CP,hCD,hCS,hCT,hCP,hsmall⟩ :=
    hexp.annular_small_gcd_complete hα deltaLoss hδ l A
  obtain ⟨CH,hCH,hhigh⟩ := hexp.high_kernel deltaLoss hδ
  refine ⟨sD,sS,sT,CD,CS,CT,CP,CH,hCD,hCS,hCT,hCP,hCH,?_⟩
  intro ε hε M N K T H C hM hN hK hT hH hHN hC hcost a ha
  classical
  let S := (gcdPool (fun J : idealRange N => J.val)).filter (fun D => (Ideal.absNorm D:ℝ)≤H)
  have hb (D : Ideal O) (hD : D∈S) (c : EisensteinEPrimaryPhase.Coord) :
      ‖annularRayGcdBlock M N K D c a‖ ≤
        C/6 *∑j : gcdRaySupport (fun I : idealRange N => I.val) a D c, ‖a j.val‖^2 := by
    have hd := Finset.mem_filter.mp hD
    have hadm := gcdPool_admissible _
      (fun J => (mem_idealRange.mp J.property).1) D hd.1
    have hh := hsmall ε hε M N N K T hM hK hT a ha D hadm.1 (hd.2.trans hHN) c
    rw [poissonComparisonMajorant_energy_factor] at hh
    have hbound := mul_le_mul_of_nonneg_right (hcost D hd.1 hd.2)
      (show 0≤∑j : gcdRaySupport (fun I : idealRange N => I.val) a D c, ‖a j.val‖^2 by positivity)
    rw [show ‖6*annularRayGcdBlock M N K D c a‖=6*‖annularRayGcdBlock M N K D c a‖ by simp] at hh
    change _≤_* ∑j : gcdRaySupport (fun I => I.val) a D c, ‖a j.val‖^2 at hh
    nlinarith
  have hs := gcdRaySupport_weighted_sum_bound ε hε S (fun J => J.val)
    (fun J => (mem_idealRange.mp J.property).1.1) a N (C/6) (by positivity)
    (fun J hJ => (mem_idealRange.mp J.property).2)
    (fun D c => ‖annularRayGcdBlock M N K D c a‖) hb
  have hh := hhigh (2*M) _ K (by linarith) (show 1≤N/H from (le_div_iff₀ hH).mpr (by linarith)) hK
  apply (show annularHighEnergy M N K a ≤ 16*(∑c : EisensteinEPrimaryPhase.Coord, ∑D∈(gcdPool (fun J : idealRange N => J.val)).filter (fun D => (Ideal.absNorm D:ℝ)≤H), ‖annularRayGcdBlock M N K D c a‖ + highKernelNorm (2*M) (N/H) K*(supportConstant ε hε*divisorConstant ε hε)*(N^ε)^2*∑J,‖a J‖^2) by
      simpa only [annularHighEnergy,annularRayGcdBlock,one_mul] using highKernel_weighted_energy_ray_gcd_reduction ε hε H hH
            (fun I : highKernelRange (2*M) K => I.val) (fun J : idealRange N => J.val)
            Subtype.val_injective Subtype.val_injective (2*M) N K hN (fun I => I.property)
            (fun J => mem_idealRange.mp J.property) (fun I => annularHighWeight M I.val) 1 (by norm_num)
            (fun I => ⟨QuadraticInitialBound.annularSieveBump.nonneg,QuadraticInitialBound.annularSieveBump.le_one⟩) a).trans
  have hsupp := (supportConstant_pos ε hε).le
  have hdiv := (divisorConstant_pos ε hε).le
  calc
    _ ≤ 16*(C/6 *(divisorConstant ε hε*N^ε)*∑J,‖a J‖^2 +
      CH*(2*M *(N/H))^deltaLoss*(2*M+Real.sqrt (2*M /K)*(N/H)^α) *
        (supportConstant ε hε*divisorConstant ε hε)*(N^ε)^2*∑J,‖a J‖^2) := by
      gcongr
    _ = _ := by ring

end

section
variable (C η r q : ℝ)

def cutoffRescaleCoefficient  := C*r*q^2/(r/q)^η

theorem cutoffRescaleCoefficient_bounds
    (hC : 0≤C) (hη : 0≤η) (hη1 : η≤1) (hr : 1≤r) (hr64 : r≤64) (hq : 1≤q) (hq7 : q≤7) :
    C≤cutoffRescaleCoefficient C η r q ∧ cutoffRescaleCoefficient C η r q≤21952*C := by
  rw [show cutoffRescaleCoefficient C η r q=C*r^(1-η)*q^(2+η) by
      have hr : 0<r := (by linarith)
      have hq : 0<q := (by linarith)
      rw [cutoffRescaleCoefficient,Real.div_rpow hr.le hq.le,
        Real.rpow_sub hr,Real.rpow_one,Real.rpow_add hq,Real.rpow_two]
      grind]
  have hrlo : 1≤r^(1-η) := Real.one_le_rpow hr (by linarith)
  have hqlo : 1≤q^(2+η) := Real.one_le_rpow hq (by linarith)
  have hrup : r^(1-η)≤r := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr (show 1-η≤1 by linarith)
  have hqup : q^(2+η)≤q^3 := by
    simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hq (show 2+η≤3 by linarith)
  constructor
  · calc
      C = C*1*1 := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ C*r*q^3 := by gcongr
      _ ≤ C*64*7^3 := by gcongr
      _ = _ := by ring

end

section
variable (α N : ℝ)

def largeGcdThreshold  := N^(1-1/α)

theorem largeGcdThreshold_bounds (hα1 : 1≤α) (hα2 : α≤2) (hN : 4≤N) :
    1≤largeGcdThreshold α N ∧ largeGcdThreshold α N≤N/2 := by
  refine ⟨Real.one_le_rpow (by linarith) (by
      linarith [(div_le_one (by linarith)).mpr hα1]),?_⟩
  calc
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        have hi : 1/2 ≤1/α := by gcongr
        linarith)
    _ = _ := (Real.sqrt_eq_rpow N).symm
    _ ≤ _ := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩

end

theorem chosen_large_gcd_full (α deltaLoss C M N K : ℝ) (hα1 : 1≤α) (hα2 : α≤2)
    (hδ : 0≤deltaLoss) (hC : 0≤C) (hM : 0<M) (hN : 4≤N) (hK : 0<K)
    (hcut : N^2/M≤K) :
    C*(2*M *(N/largeGcdThreshold α N))^deltaLoss*
      (2*M+Real.sqrt (2*M /K)*(N/largeGcdThreshold α N)^α) ≤
        4*C*2^deltaLoss *(M*N)^deltaLoss*M := by
  have hh := largeGcdThreshold_bounds α N hα1 hα2 hN
  have hH : 0<largeGcdThreshold α N := by linarith
  have hN0 : 0<N := by linarith
  have hp : (2*M *(N/largeGcdThreshold α N))^deltaLoss≤(2*(M*N))^deltaLoss := by
    apply Real.rpow_le_rpow (by positivity) _ hδ
    nlinarith [div_le_self hN0.le hh.1]
  have hm := show 2*M+Real.sqrt (2*M /K)*(N/largeGcdThreshold α N)^α≤4*M by
      rw [show (N/largeGcdThreshold α N)^α=N by
          rw [show N/largeGcdThreshold α N=N^(1/α) by
              rw [show 1/α=1-(1-1/α) by ring,Real.rpow_sub hN0,Real.rpow_one]
              rfl,←Real.rpow_mul hN0.le]
          field_simp
          simp]
      linarith [show Real.sqrt (2*M /K)*N≤2*M by
          have hNK : N^2≤M*K := by
            nlinarith [(div_le_iff₀ hM).mp hcut]
          let s := Real.sqrt (2*M /K)
          have hs : s^2*K=2*M := by
            rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hK.ne']
          nlinarith]
  calc
    _ ≤ C*(2*(M*N))^deltaLoss*(4*M) := by gcongr
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity)]; ring
