module

public import OAI.NumberTheory.DirichletL.Reflection.Ramified

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CompletedGauss LocalReflectionBrackets

open scoped Classical

noncomputable section

variable {ι : Type*} [Fintype ι] {p : ι → Eis} {N a c : Eis} {mode : Bool}

noncomputable local instance phaseNormField (P : Ideal Eis) [P.IsMaximal] : Field (Eis ⧸ P) := Ideal.Quotient.field P

noncomputable local instance phaseNormFinite (P : Ideal Eis) [P.IsMaximal] : Fintype (Eis ⧸ P) := Fintype.ofFinite _

omit [Fintype ι] in
theorem crossSymbol_norm [∀ i, (Ideal.span {p i}).IsMaximal]
    (hg : ∀ i, λ₀ ∉ Ideal.span {p i})
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (i k) (hik : i ≠ k) : ‖MixedCrossSeparation.crossSymbol p hg i k‖ = 1 := by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (6:ℕ) ≠ 0)).mp
  simpa  using congrArg norm (show MixedCrossSeparation.crossSymbol p hg i k ^ 6 = 1 by
      simpa only [MixedCrossSeparation.crossSymbol,map_pow,ite_eq_right (show p k ∉ Ideal.span {p i} by
          intro hm
          have ht := (hcop hik).sup_eq
          rw [sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm))] at ht
          exact (inferInstance : (Ideal.span {p i}).IsMaximal).ne_top ht)] using
        canonicalSextic_sixth_power_mask (Ideal.span {p i}) (hg i) (p k))

theorem local_phase_norm [∀ i, (Ideal.span {p i}).IsMaximal]
    (D : ControlledStratumArithmetic p N a c mode)
    (hp : ∀ i, p i ≠ 0) (hg : ∀ i, λ₀ ∉ Ideal.span {p i})
    (hchar : ∀ i, ringChar (Eis ⧸ Ideal.span {p i}) ≠ 2)
    (i) (j) (hj : j < 6) :
    ‖((actualSextic (Ideal.span {p i}) (hg i))⁻¹ ^2) (D.sigma i)*
      phase (actualSextic (Ideal.span {p i}) (hg i)) (quotientTrace (p i) (hp i)) j (D.epsilon i)‖ = 1 := by
  rw [norm_mul,FiniteRayExpansion.norm_char_unit,one_mul]
  have hgood := (hg i)
  let : Field (OAI.LocalReflectionBrackets.O ⧸ Ideal.span {p i}) := Ideal.Quotient.field (Ideal.span {p i})
  exact phase_norm _ (quotientTrace (p i) (hp i)) (canonicalSextic_pow_six (Ideal.span {p i}) hgood)
    (fun k hk0 hk6 => canonicalSextic_pow_ne_one (Ideal.span {p i}) hgood (hchar i) hk0 hk6) (GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive (p i) (hp i)) j hj (D.epsilon i)
