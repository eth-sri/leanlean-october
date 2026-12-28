module

public import OAI.NumberTheory.DirichletL.CubicSieve.DivisorTargets

@[expose] public noncomputable section

namespace OAI

open Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding Ideal NumberField UniqueFactorizationMonoid Set

open scoped Classical

namespace CompletedGauss

section

open LocalReflectionBrackets

variable (P : Ideal O) [P.IsMaximal] (hg : lambda∉P)

theorem bracket_one_eq_quadratic (z) :
    bracket (actualSextic P hg) 1 (Ideal.Quotient.mk P z)=
      actualSextic P hg (Ideal.Quotient.mk P z) ^3 := by
  simp only [bracket,show (1:ℕ)≠4 by decide,show (1:ℕ)≠0 by decide,↓reduceIte]
  rw [show (1:ℕ)+2=3 by rfl,MulChar.inv_apply_eq_inv',MulChar.pow_apply' _ (by decide : (3:ℕ)≠0)]
  by_cases hz : z∈P
  · have he : Ideal.Quotient.mk P z=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
    simp [he, MulChar.map_zero]
  · have h6 := canonicalSextic_sixth_power_mask P hg z
    change actualSextic P hg (Ideal.Quotient.mk P (z^6))=_ at h6
    simp only [map_pow,ite_eq_right hz] at h6
    apply inv_eq_of_mul_eq_one_right
    calc
      _ = actualSextic P hg (Ideal.Quotient.mk P z) ^6 := by ring
      _ = 1 := h6

theorem quadratic_value_cube (b) :
    actualSextic P hg (Ideal.Quotient.mk P (b^3)) ^3=
      actualSextic P hg (Ideal.Quotient.mk P b) ^3 := by
  by_cases hb : b∈P
  · simp [Ideal.Quotient.eq_zero_iff_mem.mpr hb]
  · have h6 := canonicalSextic_sixth_power_mask P hg b
    grind

theorem residual_bracket_cube (z n b) :
    bracket (actualSextic P hg) 1 (Ideal.Quotient.mk P (z*n*b^3))=
      actualSextic P hg (Ideal.Quotient.mk P z) ^3 *
      actualSextic P hg (Ideal.Quotient.mk P (n*b)) ^3 := by
  rw [bracket_one_eq_quadratic]
  simp only [map_mul,mul_pow]
  rw [quadratic_value_cube]
  ring

end

theorem nonresidual_prime_square_dvd (I Q P) (hI : I≠0) (hP : Prime P)
    (hd : P∣I) (hr : ¬P∣rowResidualPart I Q) :
    P^2∣rowPowerfulPart I* rowMaskPart I Q ^2 := by
  rcases hP.dvd_mul.mp (by
      rw [←row_powerful_mask_residual_product I Q hI] at hd
      exact (hP.dvd_mul.mp hd).resolve_right hr) with ha|ht
  · exact dvd_mul_of_dvd_left (by
      have hI := (rowPowerfulPart_powerful I)
      apply (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero 2 hP.ne_zero) hI.1).mpr
      rw [normalizedFactors_pow,normalizedFactors_irreducible hP.irreducible,normalize_eq]
      apply Multiset.le_iff_count.mpr
      intro Q
      by_cases hQP : Q=P
      · subst Q
        simpa using hI.2 P ((UniqueFactorizationMonoid.mem_normalizedFactors_iff hI.1).mpr ⟨hP,ha⟩)
      · simp [hQP]) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ht 2) _

def nonresidualGain (I P : Ideal O)  := if P∣I then P^2 else P

def completedLocalExponent (I F P : Ideal O)  :=
  ((normalizedFactors I).count P+4* if P∣F then 1 else 0)%6

def reflectionExtractedPrime (P : Ideal O) (j) (e v : Fin 3)  :=
  if j=4 ∧ e=v ∨ j=0 ∧ v=0 then P else 1

section
variable {ι : Type*} [Fintype ι] (P : ι→Ideal O) (j : ι→ℕ) (e : ι→Fin 3)

def reflectionExtractedDivisor (v)  :=
  ∏i,reflectionExtractedPrime (P i) (j i) (e i) v

def reflectionConductorCost  :=
  Ideal.absNorm (∏i,P i) ^2/
    (Ideal.absNorm (reflectionExtractedDivisor P j e 1) *
     Ideal.absNorm (reflectionExtractedDivisor P j e 0) *
     (Ideal.absNorm (reflectionExtractedDivisor P j e 2):ℝ)^4)

end

def reflectionLocalCost (q : ℝ) (j) (e : Fin 3)  :=
  if j=4 then if e=2 then 1/q^2 else q
  else if j=0 then q else q^2

theorem reflectionConductorCost_eq_prod {ι } [Fintype ι]
    (P) (hP : ∀i,P i≠0) (j) (e : ι→Fin 3) :
    reflectionConductorCost P j e=∏i,reflectionLocalCost (Ideal.absNorm (P i):ℝ) (j i) (e i) := by
  have hn i : Ideal.absNorm (P i) ≠0 := by
    exact_mod_cast fun hz => hP i (Ideal.absNorm_eq_zero_iff.mp hz)
  simp only [reflectionConductorCost,reflectionExtractedDivisor,map_prod,Nat.cast_prod,
    ←Finset.prod_pow,←Finset.prod_mul_distrib,←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hj4 : j i=4
  · rw [hj4]
    generalize he : e i=v
    fin_cases v <;> simp [reflectionExtractedPrime,reflectionLocalCost] <;> field_simp
  · by_cases hj0 : j i=0
    · simp [reflectionExtractedPrime,reflectionLocalCost,hj0]
      field_simp
    · simp [reflectionExtractedPrime,reflectionLocalCost,hj4,hj0]

section
variable (q : ℝ) (hq : 1≤q) (j : ℕ) (e : Fin 3)
include hq

theorem reflectionLocalCost_le_square :
    reflectionLocalCost q j e≤q^2 := by
  have hq2 : 1≤q^2 := one_le_pow₀ hq
  unfold reflectionLocalCost
  split_ifs
  · exact (div_le_one (by positivity)).mpr hq2 |>.trans hq2
  · nlinarith
  · nlinarith
  · rfl

theorem reflectionLocalCost_le_single
    (hj : j=0 ∨ j=4) : reflectionLocalCost q j e≤q := by
  rcases hj with rfl|rfl
  · simp [reflectionLocalCost]
  · simp only [reflectionLocalCost,ite_true]
    split_ifs
    · exact ((div_le_one (by positivity)).mpr (one_le_pow₀ hq)).trans hq
    · rfl

end

theorem completedLocalExponent_of_not_dvd (I F P) (hI : I≠0) (_hP : Prime P)
    (hn : ¬P∣I) : completedLocalExponent I F P=0 ∨ completedLocalExponent I F P=4 := by
  have hm : P∉normalizedFactors I := by
    intro h
    exact hn ((UniqueFactorizationMonoid.mem_normalizedFactors_iff hI).mp h).2
  simp only [completedLocalExponent,Multiset.count_eq_zero.mpr hm,zero_add]
  grind
