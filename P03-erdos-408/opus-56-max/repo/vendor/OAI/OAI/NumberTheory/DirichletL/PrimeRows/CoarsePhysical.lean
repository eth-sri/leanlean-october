module

public import OAI.NumberTheory.DirichletL.PrimeRows.CoarseUniform
public import OAI.NumberTheory.DirichletL.PrimeRows.BufferedHeightGrowth

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical

variable {ι : Type*} [Fintype ι]

theorem buffered_denominator_polynomial_growth (e) (he : 0<e) (he' : e<1/1000)
    (S) (hS : ∀P∈S,Prime P) :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (u : FreeRow) (ψ : ι→Character)
      (a B H : ℝ) (i : ℕ), 51/100 ≤a → a≤1 → 2<B → H≤(3*i+2:ℕ)*B →
      detectorMaximum (sourceDetectorFamily S hS η u ψ) (3*(i+1:ℕ)*B)<a+2*e →
      ∀x : ℂ,a+16*e≤x.re → x.re≤2 → |x.im|≤H →
      ‖HeckeReciprocal.reciprocal ((targetRow η u).excludePrimes S hS) x‖≤
        C* η.modulus.absNorm ^2* (Ideal.span {u.val}:Ideal O).absNorm ^2*(3+|H|)^2 := by
  obtain ⟨C,hC,hbound⟩ := buffered_rectangle_reciprocal_bound e 1 he he' (by norm_num)
  let A : ℝ := conductorConstant* (∏P∈S,P).absNorm
  refine ⟨2*C*(1+A^2),by positivity,?_⟩
  intro η u ψ a B H i ha haTop hB hH hbin x hxl hxr hxi
  let χ := (targetRow η u).excludePrimes S hS
  have hb := hbound _ B a H i hB ha haTop hH hbin (Sum.inl false) x hxl hxr hxi
  simp only [sourceDetectorFamily_denominator,Real.rpow_one] at hb
  have hQ : χ.modulus.absNorm≤η.modulus.absNorm*A* (Ideal.span {u.val}).absNorm := by
    have hh := targetRow_excluded_conductor S hS η u
    dsimp [χ,A]
    exact_mod_cast by grind
  apply hb.trans
  unfold HeckeReciprocalGrowth.presentationComplexity HeckeLogarithmic.complexity
  have hrad := HeckeDyadic.radical_norm_le_modulus χ
  calc
    _ ≤ C*(χ.modulus.absNorm*(2*χ.modulus.absNorm*(3+|H|)^2)) := by gcongr
    _ ≤ C*(η.modulus.absNorm*A* (Ideal.span {u.val}).absNorm *
        (2*(η.modulus.absNorm*A* (Ideal.span {u.val}).absNorm)*(3+|H|)^2)) := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (η.modulus.absNorm* (Ideal.span {u.val}).absNorm *(3+|H|))]

def coarsePrimeCost (T : Finset PrimeIdeal) : ℝ := ∏P∈T,(8192:ℝ)*(P.val.absNorm:ℝ)^3
