module

public import OAI.NumberTheory.DirichletL.Detector.MellinPoisson

@[expose] public noncomputable section

namespace OAI

open scoped Classical ContDiff

namespace SevenEighths.ProbePhysical

open CompletedGauss CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

variable (η : HeckeFamily.Character) (C : CalibrationData) (D : Ideal O) (W₀ W₁ : ℝ → ℂ)

def poissonPhysicalProbe (X Y Z : ℝ)  :=
  (Y:ℂ)⁻¹ * ∑' s : {I : Ideal O // Supported I},
    if ∀ p∈C.excluded, ¬p∣s.val then
      let a := primaryGenerator s.val
      let has := (supported_span_primaryGenerator_iff s.val).mpr s.property
      let q_s : ℝ := Ideal.absNorm s.val
      W₁ (q_s/Y) * CanonicalRowCompletion.idealRowHom C.generator s.val /
        (C.tau*C.residueMonoid a* Real.sqrt (elementNorm C.generator*q_s*X)) *
      verticalIntegral 4 (fun t => (Real.sqrt q_s:ℂ)⁻¹*(Z ^t*Complex.exp (t^2)) *
        ∑' p : Ideal O × Ideal O, transformedSpectralTerm η C C.excluded D a has W₀
          (elementNorm C.generator*q_s*X) t p.1 p.2)
    else 0

theorem markedPhysicalProbe_eq_poisson (hWc : HasCompactSupport W₀)
    (hWs : ContDiff ℝ ∞ W₀) (X Y Z) (hX : 0<X) (hZ : 0<Z) :
    markedPhysicalProbe η C D W₀ W₁ X Y Z = poissonPhysicalProbe η C D W₀ W₁ X Y Z := by
  unfold markedPhysicalProbe poissonPhysicalProbe
  congr 1
  apply tsum_congr
  intro s
  split_ifs with h
  · dsimp only
    congr 1
    have hb : 0<elementNorm C.generator := by
      unfold elementNorm
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
        (Ideal.span_singleton_eq_bot.not.mpr C.generator_ne_zero))
    have hs : 0< Ideal.absNorm s.val := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr s.property.1)
    simpa only [show elementNorm (primaryGenerator s.val) = Ideal.absNorm s.val by
        unfold elementNorm
        rw [(primaryGenerator_spec s.val (supported_primaryGenerator_ne_zero s.val s.property)).1]] using inner_mellin_poisson η C D (primaryGenerator s.val) ((supported_span_primaryGenerator_iff s.val).mpr s.property)
      W₀ hWc hWs (elementNorm C.generator* Ideal.absNorm s.val *X) Z (by positivity) hZ
  · rfl
