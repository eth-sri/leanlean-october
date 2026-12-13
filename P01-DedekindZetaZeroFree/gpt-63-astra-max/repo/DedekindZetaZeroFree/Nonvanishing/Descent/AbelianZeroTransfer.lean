module

public import DedekindZetaZeroFree.LFunctions.Dedekind.GaloisCharacterFactorization
public import DedekindZetaZeroFree.LFunctions.Dedekind.HolomorphicContinuation
public import DedekindZetaZeroFree.LFunctions.Dedekind.ContinuationUniqueness
public import DedekindZetaZeroFree.LFunctions.Dedekind.AbelianFactorizationNonvanishingAtOne

@[expose] public section

namespace DedekindZetaZeroFree
open AbelianQuotient HeckeCorollary IsDedekindDomain
open scoped NumberField

abbrev ZeroFreeZeta (K : Type) [Field K] [NumberField K] :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
    (∀ s, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
    ∀ s, 31 / 32 < s.re → s ≠ 1 → f s ≠ 0

/-- The same factorization gives descent for zeta and nonvanishing of every
character factor. The residue comparison handles the missing point at one. -/
theorem abelianDescent (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (hL : ZeroFreeZeta L) :
    ZeroFreeZeta K ∧ ∀ ρ : ComplexDual (L ≃ₐ[K] L),
    ∃ (m : Ideal (𝓞 K)) (χ : RayClassCharacter K m) (f : ℂ → ℂ),
      m ≠ ⊥ ∧
      (∀ (p : HeightOneSpectrum (𝓞 K)) (W : HeightOneSpectrum (𝓞 L)),
        W.asIdeal.LiesOver p.asIdeal → χ p.asIdeal = primeArtinValue ρ W) ∧
      DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧ (ρ ≠ 1 → Differentiable ℂ f) ∧
      (∀ s, 1 < s.re → HasSum (fun I : Ideal (𝓞 K) =>
        χ I * (Ideal.absNorm I : ℂ) ^ (-s)) (f s)) ∧
      ∀ s, 31 / 32 < s.re → (s ≠ 1 ∨ ρ ≠ 1) → f s ≠ 0 := by
  classical
  obtain ⟨Z, hZ, hZe, hZn⟩ := hL
  obtain ⟨z, hz, hze⟩ := zetaContinuation K
  obtain ⟨m, χ, hm, _, ht, hn, hp⟩ := conductorRayRealization K L
  have trivialSum (s : ℂ) (hs : 1 < s.re) : HasSum (fun I : Ideal (𝓞 K) =>
      χ 1 I * (Ideal.absNorm I : ℂ) ^ (-s)) (NumberField.dedekindZeta K s) := by
    apply (Odlyzko.hasSum_idealInverseNormPower K hs).congr_fun
    intro I
    by_cases h : I = ⊥ <;> simp [ht, h, Odlyzko.idealInverseNormPower]
  let D := ComplexDual (L ≃ₐ[K] L)
  let E := {ρ : D // ρ ≠ 1}
  choose F hF hsum using fun ρ : E =>
    rayCharacterEntire K (m ρ.1) (hm ρ.1) (χ ρ.1) (hn ρ.1 ρ.2)
  have factor (s : ℂ) (hs : 1 < s.re) :
      NumberField.dedekindZeta L s = (∏ ρ : E, F ρ s) * NumberField.dedekindZeta K s := by
    let T := fun ρ : D => ∑' I : Ideal (𝓞 K), χ ρ I * (Ideal.absNorm I : ℂ) ^ (-s)
    rw [allCharacterFactorization K L m χ hm hp s hs,
      ← Finset.prod_erase_mul _ T (Finset.mem_univ 1),
      Finset.prod_subtype (p := fun ρ : D => ρ ≠ 1) (Finset.univ.erase 1) (by simp)]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun ρ _ => (hsum ρ s hs).tsum_eq)
      (trivialSum s hs).tsum_eq
  have hprod : Differentiable ℂ (fun s => ∏ ρ : E, F ρ s) :=
    Differentiable.fun_finsetProd fun ρ _ => hF ρ
  have eq := continuation_unique_off_one _ _ (hprod.differentiableOn.mul hz) hZ
    (fun s hs => by simp only [Pi.mul_apply, hze s hs, hZe s hs, factor s hs])
  have ne (s : ℂ) (hs : 31 / 32 < s.re) (h : s ≠ 1) :
      (∏ ρ : E, F ρ s) ≠ 0 ∧ z s ≠ 0 := by
    apply mul_ne_zero_iff.mp
    rw [show (∏ ρ : E, F ρ s) * z s = Z s from eq (show s ∈ ({1}ᶜ : Set ℂ) from h)]
    exact hZn s hs h
  have nz := fun s hs h => (ne s hs h).2
  refine ⟨⟨z, hz, hze, nz⟩, fun ρ => ?_⟩
  by_cases h : ρ = 1
  · subst ρ
    exact ⟨m 1, χ 1, z, hm 1, hp 1, hz, fun h => (h rfl).elim,
      fun s hs => hze s hs ▸ trivialSum s hs, fun s hs h => nz s hs (h.resolve_right (· rfl))⟩
  let r : E := ⟨ρ, h⟩
  refine ⟨m ρ, χ ρ, F r, hm ρ, hp ρ, (hF r).differentiableOn, fun _ => hF r, hsum r, ?_⟩
  intro s hs _
  by_cases h1 : s = 1
  · subst s
    exact zetaFactorization_factor_one_ne_zero K L F
      (fun i => (hF i).continuous.continuousAt) factor r
  exact Finset.prod_ne_zero_iff.mp (ne s hs h1).1 r (Finset.mem_univ _)

end DedekindZetaZeroFree
