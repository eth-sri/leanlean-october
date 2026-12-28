module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.CrossSeparation

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField UniqueFactorizationMonoid Set

open scoped Classical

namespace IdealMobiusDivisorSum

abbrev O := ActualEisensteinCubic.O

def idealDivisors (I)  :=
  (Ideal.finite_setOfPred_absNorm_le (S := O) (Ideal.absNorm I)).toFinset.filter
    (fun J => J ∣ I)

theorem mem_idealDivisors {I J } (hI : I ≠ ⊥) :
    J ∈ idealDivisors I ↔ J ∣ I := by
  simp only [idealDivisors, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · exact And.right
  · intro hJI
    exact ⟨Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr
          (fun hz => hI (Ideal.absNorm_eq_zero_iff.mp hz))) (map_dvd Ideal.absNorm hJI), hJI⟩

def primeSupport (I : Ideal O)  := (normalizedFactors I).toFinset

section
variable {I : Ideal O}

theorem support_prime {P } (hP : P ∈ primeSupport I) : Prime P :=
  prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)

section
variable {S : Finset (Ideal O)} (hS : S ⊆ primeSupport I)
include hS

theorem support_product_ne_zero : ∏ P ∈ S, P ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _P hP => (support_prime (hS hP)).ne_zero)

theorem factors_support_product : normalizedFactors (∏ P ∈ S, P) = S.val := by
  simpa using normalizedFactors_prod_of_prime (fun P hP => support_prime (hS hP))

theorem squarefree_support_product : Squarefree (∏ P ∈ S, P) := by
  apply (squarefree_iff_nodup_normalizedFactors (support_product_ne_zero hS)).mpr
  rw [factors_support_product hS]
  exact S.nodup

end

theorem support_product_dvd (hI : I ≠ ⊥) {S }
    (hS : S ⊆ primeSupport I) : ∏ P ∈ S, P ∣ I := by
  apply (dvd_iff_normalizedFactors_le_normalizedFactors (support_product_ne_zero hS) hI).mpr
  rw [factors_support_product hS]
  apply (Multiset.le_iff_subset S.nodup).mpr
  intro P hP
  exact Multiset.mem_toFinset.mp (hS hP)

theorem moebius_support_product {S }
    (hS : S ⊆ primeSupport I) :
    moebius (∏ P ∈ S, P) = (-1 : ℂ) ^ S.card := by
  rw [(squarefree_support_product hS).moebius_eq, factors_eq_normalizedFactors,
    factors_support_product hS]
  simp

theorem support_product_injective
    {S T } (hS : S ⊆ primeSupport I) (hT : T ⊆ primeSupport I)
    (h : ∏ P ∈ S, P = ∏ P ∈ T, P) : S = T := by
  have hf := congrArg normalizedFactors h
  rw [factors_support_product hS, factors_support_product hT] at hf
  exact Finset.val_inj.mp hf

end

theorem squarefree_support_product_self {J } (hJ : Squarefree J) :
    ∏ P ∈ primeSupport J, P = J := by
  have hn : (normalizedFactors J).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hJ.ne_zero).mp hJ
  have hv : (primeSupport J).val = normalizedFactors J := by
    simpa only [primeSupport, Multiset.toFinset_val] using hn.dedup
  calc
    _ = _ := (Finset.prod_val _).symm
    _ = _ := by grind
    _ = J := Ideal.prod_normalizedFactors_eq_self hJ.ne_zero

variable (I : Ideal O) (hI : I ≠ ⊥)
include hI

theorem squarefree_divisors_eq_image :
    (idealDivisors I).filter Squarefree =
      (primeSupport I).powerset.image (fun S => ∏ P ∈ S, P) := by
  ext J
  simp only [Finset.mem_filter, mem_idealDivisors hI, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨hJI, hJ⟩
    exact ⟨primeSupport J, by
        intro P hP
        exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors hJ.ne_zero hI).mp hJI) (Multiset.mem_toFinset.mp hP)),
      squarefree_support_product_self hJ⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨support_product_dvd hI hS, squarefree_support_product hS⟩

theorem sum_moebius_divisors :
    ∑ J ∈ idealDivisors I, (moebius J : ℂ) = if I = ⊤ then 1 else 0 := by
  rw [show ∑ J ∈ idealDivisors I, (moebius J : ℂ) = ∑ J ∈ (idealDivisors I).filter Squarefree, (moebius J : ℂ) by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro J hJ hnot
      rw [moebius_of_not_squarefree (by grind), Int.cast_zero], squarefree_divisors_eq_image I hI, Finset.sum_image]
  · rw [show ∑ S ∈ (primeSupport I).powerset, (moebius (∏ P ∈ S, P) : ℂ) = ∑ S ∈ (primeSupport I).powerset, (-1 : ℂ) ^ S.card by exact Finset.sum_congr rfl (fun S hS => moebius_support_product (Finset.mem_powerset.mp hS)), CoprimeMobiusExtension.sum_subset_sign]
    simp only [show primeSupport I = ∅ ↔ I = ⊤ by
        constructor
        · intro h
          have hz : normalizedFactors I = 0 := Multiset.toFinset_eq_empty.mp h
          have hp := Ideal.prod_normalizedFactors_eq_self hI
          grind
        · intro h
          subst I
          simp [primeSupport, ← Ideal.one_eq_top]]
  · intro S hS T hT hST
    exact support_product_injective (Finset.mem_powerset.mp hS)
      (Finset.mem_powerset.mp hT) hST

end IdealMobiusDivisorSum

namespace CompletedGauss

abbrev O := ActualEisensteinCubic.O

section
variable (P : Ideal O)

def primaryPrime : O :=
  if h : P.IsMaximal ∧ lambda ∉ P then
    letI : P.IsMaximal := h.1
    (cubicJacobi_exists_primary_generator P h.2).choose
  else 0

theorem primaryPrime_spec (h : primaryPrime P ≠ 0) :
    P.IsMaximal ∧ lambda ∉ P ∧
      Ideal.span {primaryPrime P} = P ∧ lambda ^ 2 ∣ primaryPrime P - 1 := by
  classical
  by_cases hg : P.IsMaximal ∧ lambda ∉ P
  · let : P.IsMaximal := hg.1
    have hs := (cubicJacobi_exists_primary_generator P hg.2).choose_spec
    simpa only [primaryPrime, dite_eq_left hg] using ⟨hg.1, hg.2, hs.1.symm, hs.2.1⟩
  · simp only [primaryPrime, dite_eq_right hg, ne_eq, not_true_eq_false] at h

theorem primaryPrime_ne_zero [P.IsMaximal] (hg : lambda ∉ P) :
    primaryPrime P ≠ 0 := by
  classical
  have hs := (cubicJacobi_exists_primary_generator P hg).choose_spec
  intro hz
  rw [show (cubicJacobi_exists_primary_generator P hg).choose = 0 by simpa only [primaryPrime, dite_eq_left (show P.IsMaximal ∧ lambda ∉ P by grind)] using hz] at hs
  exact (NeZero.ne P) (by simpa using hs.1)

end

def primaryGenerator (I)  :=
  if I = 0 then 0 else ((UniqueFactorizationMonoid.normalizedFactors I).map primaryPrime).prod

@[simp] theorem primaryGenerator_zero : primaryGenerator 0 = 0 := by rw [primaryGenerator, ite_eq_left rfl]

@[simp] theorem primaryGenerator_bot : primaryGenerator ⊥ = 0 := primaryGenerator_zero

@[simp] theorem primaryGenerator_one : primaryGenerator 1 = 1 := by
  rw [primaryGenerator, ite_eq_right one_ne_zero, UniqueFactorizationMonoid.normalizedFactors_one]
  rfl

theorem primaryGenerator_mul (I J) :
    primaryGenerator (I * J) = primaryGenerator I * primaryGenerator J := by
  classical
  by_cases hI : I = 0
  · simp [hI]
  by_cases hJ : J = 0
  · simp [hJ]
  simp only [primaryGenerator, ite_eq_right hI, ite_eq_right hJ, ite_eq_right (mul_ne_zero hI hJ),
    UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.map_add, Multiset.prod_add]

def primaryGeneratorHom : Ideal O →*₀ O where
  toFun := primaryGenerator
  map_zero' := primaryGenerator_zero
  map_one' := primaryGenerator_one
  map_mul' := primaryGenerator_mul

theorem primaryGenerator_ne_zero_ideal (I) (h : primaryGenerator I ≠ 0) : I ≠ 0 := by
  intro hI
  exact h (by simp [hI])

theorem primaryPrime_factor_ne_zero (I P) (hI : primaryGenerator I ≠ 0)
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors I) : primaryPrime P ≠ 0 := by
  have hI0 := primaryGenerator_ne_zero_ideal I hI
  intro hz
  exact (show ((UniqueFactorizationMonoid.normalizedFactors I).map primaryPrime).prod ≠ 0 by simpa only [primaryGenerator, ite_eq_right hI0] using hI) (Multiset.prod_eq_zero_iff.mpr (Multiset.mem_map.mpr ⟨P, hP, hz⟩))

theorem span_multiset_prod (s : Multiset O) :
    Ideal.span {s.prod} = (s.map (fun x => Ideal.span {x})).prod := by
  simp

theorem primaryGenerator_spec (I) (h : primaryGenerator I ≠ 0) :
    Ideal.span {primaryGenerator I} = I ∧ lambda ^ 2 ∣ primaryGenerator I - 1 := by
  classical
  have hI0 := primaryGenerator_ne_zero_ideal I h
  have hprime : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
      Ideal.span {primaryPrime P} = P ∧ lambda ^ 2 ∣ primaryPrime P - 1 := by
    intro P hP
    exact (primaryPrime_spec P (primaryPrime_factor_ne_zero I P h hP)).2.2
  rw [primaryGenerator, ite_eq_right hI0]
  constructor
  · rw [span_multiset_prod, Multiset.map_map, show (UniqueFactorizationMonoid.normalizedFactors I).map ((fun x => Ideal.span {x}) ∘ primaryPrime) = UniqueFactorizationMonoid.normalizedFactors I by
        calc
          _ = _ :=
            Multiset.map_congr rfl (fun P hP => (hprime P hP).1)
          _ = _ := Multiset.map_id' _]
    exact Ideal.prod_normalizedFactors_eq_self hI0
  · apply primary_multiset_prod
    intro r hr
    obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hr
    grind

theorem primaryGenerator_span (n : O) (hn : n ≠ 0)
    (hprimary : lambda ^ 2 ∣ n - 1) : primaryGenerator (Ideal.span {n}) = n := by
  classical
  have hI0 : Ideal.span {n} ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr hn
  have hspec := primaryGenerator_spec _ (by
      rw [primaryGenerator, ite_eq_right hI0]
      apply Multiset.prod_ne_zero
      intro hzero
      obtain ⟨P, hP, hz⟩ := Multiset.mem_map.mp hzero
      have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
      let : P.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
      exact primaryPrime_ne_zero P (primary_maximal_divisor_good n hprimary P ((((Ideal.mem_normalizedFactors_iff hI0).mp hP).2) (Ideal.subset_span (by simp)))) hz)
  exact primary_associated_eq _ _ (Ideal.span_singleton_eq_span_singleton.mp hspec.1)
    hspec.2 hprimary

theorem primaryGenerator_norm_sq (I) (h : primaryGenerator I ≠ 0) :
    ‖ConcreteTraceCRT.eisEmbedding (primaryGenerator I)‖ ^ 2 = Ideal.absNorm I := by
  rw [eisEmbedding_norm_sq_eq_absNorm_span, (primaryGenerator_spec I h).1]

theorem compact_window_bound (W : ℝ → ℂ) (hW : HasCompactSupport W) :
    ∃ B : ℝ, 0 < B ∧ ∀ y, W y ≠ 0 → y ≤ B := by
  obtain ⟨B, hB⟩ := hW.bddAbove
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro y hy
  exact (hB (subset_tsupport W hy)).trans (le_max_left _ _)

theorem norm_at_least_one (I : Ideal O) (hI : I ≠ 0) :
    (1 : ℝ) ≤ Ideal.absNorm I := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)

theorem triple_scale_bounds (a b c : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    a ≤ a * b ^ 3 * c ^ 3 ∧ b ≤ a * b ^ 3 * c ^ 3 ∧ c ≤ a * b ^ 3 * c ^ 3 := by
  have hb3 : 1 ≤ b ^ 3 := one_le_pow₀ hb
  have hc3 : 1 ≤ c ^ 3 := one_le_pow₀ hc
  constructor
  · calc a = a * 1 * 1 := by ring
         _ ≤ a * b ^ 3 * c ^ 3 := by gcongr
  constructor
  · calc b ≤ b ^ 3 := le_self_pow₀ hb (by decide)
         _ = 1 * b ^ 3 * 1 := by ring
         _ ≤ _ := by gcongr
  · calc c ≤ c ^ 3 := le_self_pow₀ hc (by decide)
         _ = 1 * 1 * c ^ 3 := by ring
         _ ≤ _ := by gcongr

theorem finite_support_norm_triple (W : ℝ → ℂ) (hW : HasCompactSupport W)
    (X : ℝ) (hX : 0 < X) (F : Ideal O × Ideal O × Ideal O → ℂ)
    (hzero : ∀ I J H, I = 0 ∨ J = 0 ∨ H = 0 → F (I, J, H) = 0)
    (hwindow : ∀ I J H,
      W ((Ideal.absNorm I : ℝ) * (Ideal.absNorm J : ℝ) ^ 3 *
        (Ideal.absNorm H : ℝ) ^ 3 / X) = 0 → F (I, J, H) = 0) :
    (Function.support F).Finite := by
  obtain ⟨B, hB, hbound⟩ := compact_window_bound W hW
  obtain ⟨M, hM⟩ := exists_nat_gt (B * X)
  let S := {I : Ideal O | Ideal.absNorm I ≤ M}
  have hS : S.Finite := Ideal.finite_setOfPred_absNorm_le M
  apply (hS.prod (hS.prod hS)).subset
  rintro ⟨I, J, H⟩ hF
  have hF0 : F _ ≠ 0 := hF
  have hsize := (div_le_iff₀ hX).mp (hbound _ (show W ((Ideal.absNorm I : ℝ) * (Ideal.absNorm J : ℝ) ^ 3 * (Ideal.absNorm H : ℝ) ^ 3 / X) ≠ 0 by grind))
  have hb := triple_scale_bounds _ _ _ (norm_at_least_one I (by grind))
    (norm_at_least_one J (by grind)) (norm_at_least_one H (by grind))
  have hIM : Ideal.absNorm I ≤ M := by exact_mod_cast (hb.1.trans hsize).trans hM.le
  have hJM : Ideal.absNorm J ≤ M := by exact_mod_cast (hb.2.1.trans hsize).trans hM.le
  have hHM : Ideal.absNorm H ≤ M := by exact_mod_cast (hb.2.2.trans hsize).trans hM.le
  grind

def primeSupport (I : Ideal O)  :=
  (UniqueFactorizationMonoid.normalizedFactors I).toFinset

abbrev PrimeIndex (I) := {P : Ideal O // P ∈ primeSupport I}

instance primeIndexMaximal (I : Ideal O) (P : PrimeIndex I) : P.val.IsMaximal := by
  have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P.val
    (Multiset.mem_toFinset.mp P.property)
  exact (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero

section
variable (I : Ideal O)

theorem primeIndex_good (hI : primaryGenerator I ≠ 0) (P : PrimeIndex I) :
    lambda ∉ P.val :=
  (primaryPrime_spec P.val (primaryPrime_factor_ne_zero I P.val hI
    (Multiset.mem_toFinset.mp P.property))).2.1

theorem primeIndex_le (hI : I ≠ 0) (P : PrimeIndex I) : I ≤ P.val :=
  ((Ideal.mem_normalizedFactors_iff hI).mp (Multiset.mem_toFinset.mp P.property)).2

section
variable (hI : primaryGenerator I ≠ 0)

def cubicRow (x : O ⧸ I)  :=
  ∏ P : PrimeIndex I,
    (canonicalSextic P.val (primeIndex_good I hI P) ^ 2)
      (Ideal.Quotient.factor (primeIndex_le I (primaryGenerator_ne_zero_ideal I hI) P) x)

def gaussTwo : ℂ := by
  let n := primaryGenerator I
  letI : Finite (O ⧸ Ideal.span {n}) := finite_quotient_span hI
  letI : Fintype (O ⧸ Ideal.span {n}) := Fintype.ofFinite _
  let e := Ideal.quotEquivOfEq (primaryGenerator_spec I hI).1
  let ψ := eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates n hI
  exact (∑ x : O ⧸ Ideal.span {n}, cubicRow I hI (e x) * ψ x) / (‖eisEmbedding n‖ : ℂ)

end

def squarefreeGaussCoefficient  :=
  if h : Squarefree I ∧ primaryGenerator I ≠ 0 then
    star (FiniteGaussPhase.angularFactor (primaryGenerator I)) * gaussTwo I h.2
  else 0

end

@[simp] theorem squarefreeGaussCoefficient_bot : squarefreeGaussCoefficient ⊥ = 0 :=
  by simp [squarefreeGaussCoefficient]

theorem squarefreeGaussCoefficient_eq (I) (hs : Squarefree I)
    (hI : primaryGenerator I ≠ 0) :
    squarefreeGaussCoefficient I =
      star (FiniteGaussPhase.angularFactor (primaryGenerator I)) * gaussTwo I hI := by
  rw [squarefreeGaussCoefficient, dite_eq_left ⟨hs, hI⟩]

theorem angularFactor_mul (a b : O) :
    FiniteGaussPhase.angularFactor (a * b) =
      FiniteGaussPhase.angularFactor a * FiniteGaussPhase.angularFactor b := by
  simp only [FiniteGaussPhase.angularFactor, map_mul, norm_mul, Complex.ofReal_mul]
  ring

section
variable (Ψ : O →* ℂ)

def cubeWeight : Ideal O →* ℂ where
  toFun I := star (FiniteGaussPhase.angularFactor (primaryGenerator I)) ^ 3 *
    Ψ (primaryGenerator I) ^ 3 / (Ideal.absNorm I : ℂ)
  map_one' := by
    simp only [primaryGenerator_one, FiniteGaussPhase.angularFactor, map_one,
      norm_one, Complex.ofReal_one, div_one, star_one, one_pow, one_mul, Nat.cast_one]
  map_mul' I J := by
    simp only [primaryGenerator_mul, angularFactor_mul, map_mul, star_mul, mul_pow, Nat.cast_mul]
    ring

@[simp] theorem cubeWeight_zero : cubeWeight Ψ 0 = 0 := by
  simp [cubeWeight, FiniteGaussPhase.angularFactor]

@[simp] theorem cubeWeight_bot : cubeWeight Ψ ⊥ = 0 := cubeWeight_zero Ψ

def columnWeight (I)  :=
  squarefreeGaussCoefficient I * Ψ (primaryGenerator I)

@[simp] theorem columnWeight_zero : columnWeight Ψ 0 = 0 := by
  simp [columnWeight]

@[simp] theorem columnWeight_bot : columnWeight Ψ ⊥ = 0 := columnWeight_zero Ψ

end

def Vstar (W : ℝ → ℂ) (y)  := Real.sqrt y * W y

section
variable (Ψ : O →* ℂ) (W : ℝ → ℂ) (X : ℝ)

def summand (I J)  :=
  columnWeight Ψ I / Real.sqrt (Ideal.absNorm I) * cubeWeight Ψ J *
    Vstar W (Ideal.absNorm I * Ideal.absNorm J ^ 3 / X)

def completedT  :=
  ∑' I : Ideal O, ∑' J : Ideal O, summand Ψ W X I J

theorem summand_zero_left (J) :
    summand Ψ W X 0 J = 0 := by simp [summand]

theorem summand_zero_right (I) :
    summand Ψ W X I 0 = 0 := by simp [summand]

end

section
variable (I : Ideal O) (hI : primaryGenerator I ≠ 0)
include hI

theorem cubicRow_mk (a) :
    cubicRow I hI (Ideal.Quotient.mk I a) =
      ∏ P : PrimeIndex I, (canonicalSextic P.val (primeIndex_good I hI P) ^ 2)
        (Ideal.Quotient.mk P.val a) := by
  simp only [cubicRow, Ideal.Quotient.factor_mk]

theorem primaryGenerator_norm :
    ‖eisEmbedding (primaryGenerator I)‖ = Real.sqrt (Ideal.absNorm I) := by
  rw [← primaryGenerator_norm_sq I hI, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

end

theorem columnWeight_eq (Ψ) (I) (hs : Squarefree I)
    (hI : primaryGenerator I ≠ 0) :
    columnWeight Ψ I = star (FiniteGaussPhase.angularFactor (primaryGenerator I)) *
      gaussTwo I hI * Ψ (primaryGenerator I) := by
  rw [columnWeight, squarefreeGaussCoefficient_eq I hs hI]

open IdealMobiusDivisorSum (idealDivisors mem_idealDivisors sum_moebius_divisors)

def MulFiber (B) := {p : Ideal O × Ideal O // p.1 * p.2 = B}

def mulFiberDivisorEquiv (B : Ideal O) (hB : B ≠ 0) :
    MulFiber B ≃ {D : Ideal O // D ∈ idealDivisors B} := by
  let f : MulFiber B → {D : Ideal O // D ∈ idealDivisors B} :=
    fun p => ⟨p.val.1, (mem_idealDivisors hB).mpr ⟨p.val.2, p.property.symm⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q hpq
    have hfst : p.val.1 = q.val.1 := congrArg Subtype.val hpq
    apply Subtype.ext
    apply Prod.ext hfst
    have hn : p.val.1 ≠ 0 := by
      intro hz
      have he := p.property
      rw [hz, zero_mul] at he
      exact hB he.symm
    apply mul_left_cancel₀ hn
    grind
  · intro D
    obtain ⟨J, hJ⟩ := (mem_idealDivisors hB).mp D.property
    exact ⟨⟨(D.val, J), hJ.symm⟩, rfl⟩

theorem mulFiber_moebius_sum (B) (hB : B ≠ 0) :
    ∑' p : MulFiber B, (UniqueFactorizationMonoid.moebius p.val.1 : ℂ) =
      if B = 1 then 1 else 0 := by
  let e := mulFiberDivisorEquiv B hB
  calc
    _ = ∑' D : {D : Ideal O // D ∈ idealDivisors B},
        (UniqueFactorizationMonoid.moebius D.val : ℂ) := by
      exact e.tsum_eq (fun D => (UniqueFactorizationMonoid.moebius D.val : ℂ))
    _ = ∑ D ∈ idealDivisors B, (UniqueFactorizationMonoid.moebius D : ℂ) := by
      rw [tsum_fintype]
      exact (Finset.sum_subtype (idealDivisors B) (fun D => Iff.rfl)
        (fun D => (UniqueFactorizationMonoid.moebius D : ℂ))).symm
    _ = _ := by
      simpa  using sum_moebius_divisors B hB
