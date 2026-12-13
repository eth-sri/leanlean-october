module

public import DedekindZetaZeroFree.Nonvanishing.Mellin.Quantitative.TwelfthRootNonvanishing
public import DedekindZetaZeroFree.Nonvanishing.Descent.AbelianZeroTransfer
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Reciprocity.RayCharacterGaloisRealization
public import DedekindZetaZeroFree.LFunctions.Hecke.EulerProducts.RayCharacterFiniteCorrection
public import DedekindZetaZeroFree.Arithmetic.Kummer.TwelfthRootsTotallyComplex

@[expose] public section

namespace DedekindZetaZeroFree
open AbelianQuotient HeckeCorollary IsDedekindDomain
open scoped NumberField

variable (K : Type) [Field K] [NumberField K]

theorem main : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      (∀ s, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
      ∀ s, 31 / 32 < s.re → s ≠ 1 → f s ≠ 0 := by
  let L := CyclotomicField 12 K
  let := IsCyclotomicExtension.isGalois (S := {12}) (K := K) (L := L)
  let := IsCyclotomicExtension.isMulCommutative {12} K L
  let : IsAbelianGalois K L := {}
  obtain ⟨ζ, hζ⟩ := (inferInstance : IsCyclotomicExtension {12} K L).exists_isPrimitiveRoot
    (Set.mem_singleton 12) (by norm_num)
  exact (abelianDescent K L (Quantitative.mu12_continuation_ne_zero L
    (primitive12_totallyComplex L ζ hζ) ⟨ζ, hζ⟩)).1

theorem heckeCorollary
    (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (χ : RayClassCharacter K m) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      (¬ χ.IsPrincipal → Differentiable ℂ f) ∧
      (∀ s, 1 < s.re → HasSum (fun I : Ideal (𝓞 K) =>
        χ I * (Ideal.absNorm I : ℂ) ^ (-s)) (f s)) ∧
      ∀ s, 31 / 32 < s.re → (s ≠ 1 ∨ ¬ χ.IsPrincipal) → f s ≠ 0 := by
  obtain ⟨R, ρ, hρ, hp⟩ := exists_rayCharacter_galoisRealization K m hm χ
  obtain ⟨m₀, χ₀, f, hm₀, hp₀, hf, hd, hsum, hn⟩ :=
    (abelianDescent K R.extension (main R.extension)).2 ρ
  -- Restoring the original modulus costs only finitely many Euler factors.
  let S := (narrowIdealModulus K m hm).finitePart.support
  have agree : ∀ P ∉ S, χ P.asIdeal = χ₀ P.asIdeal := by
    intro P hP
    obtain ⟨Q⟩ := Ideal.nonempty_primesOver (R := 𝓞 K) (S := 𝓞 R.extension) P.asIdeal
    let W : HeightOneSpectrum (𝓞 R.extension) :=
      ⟨Q.1, Q.2.1, Ideal.ne_bot_of_mem_primesOver P.ne_bot Q.2⟩
    exact (hp P hP W Q.2.2).trans (hp₀ P W Q.2.2).symm
  have hc := finiteEulerCorrection_differentiable K χ₀ S
  refine ⟨fun s => f s * finiteEulerCorrection K χ₀ S s, hf.mul hc.differentiableOn,
    fun h => (hd (mt hρ.mp h)).mul hc, ?_, ?_⟩
  · intro s hs
    have h := (weightedIdealSummability K χ χ.map_mul' χ.map_top'
      ((χ.eq_zero_iff' ⊥).mpr (Or.inl rfl)) (rayCharacter_norm_le_one K m hm χ) s hs).of_norm.hasSum
    rw [rayCharacter_eulerCorrection K m m₀ hm hm₀ χ χ₀ S
      (rayCharacter_eq_zero_of_mem_modulus_support K m hm χ) agree s hs, (hsum s hs).tsum_eq] at h
    exact h
  · intro s hs h
    exact mul_ne_zero (hn s hs (h.imp_right (mt hρ.mp)))
      (finiteEulerCorrection_ne_zero K χ₀ (rayCharacter_norm_le_one K m₀ hm₀ χ₀) S s (by linarith))

end DedekindZetaZeroFree
