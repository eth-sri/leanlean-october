module

public import OAI.NumberTheory.DirichletL.Hecke.PrimeRay
public import OAI.NumberTheory.DirichletL.Hecke.RowClosure
public import OAI.NumberTheory.DirichletL.Hecke.Conjugation

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.HeckePrimeRow

open HeckeFamily CanonicalRowCompletion

variable (M : Ideal O) [NeZero M]

variable (H : Subgroup (O ⧸ M)ˣ)

omit [NeZero M] in
theorem identityClass_coprime_larger {I J }
    (hI : I∈RayQuotient.identityClass M H) (hMJ : M≤J) : IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq]
  apply top_unique
  rw [←Ideal.isCoprime_iff_sup_eq.mp (show IsCoprime I M by
      obtain ⟨hI,a,ha,u,hu,huH⟩ := hI
      rw [←ha]
      exact (IdealCharacter.isUnit_mk_iff_isCoprime M a).mp (hu ▸ u.isUnit))]
  gcongr

omit [NeZero M] in
theorem identityClass_prime_good (m : O) (hmLam : λ₀∣m) (hMm : M≤Ideal.span {m})
    (P : Ideal O) [P.IsMaximal] (hP : P∈RayQuotient.identityClass M H) : λ₀∉P := by
  have hm : m∉P := (SixthPowerAverage.prime_coprime_span_iff P m).mp
    (identityClass_coprime_larger M H hP hMm)
  intro hLam
  obtain ⟨a,rfl⟩ := hmLam
  exact hm (P.mul_mem_right a hLam)

def canonicalPrimeAmplitude (u : O) (W : ℝ→ℂ) (b D) (z : ℂ)  :=
  D ^(-(1/2 : ℂ))*∑ P∈(HeckePrimeAnnular.annulusSet b D).filter
    (fun P => Prime P ∧ P∈RayQuotient.identityClass M H),
    starRingEnd ℂ (idealRowHom u P)*W (P.absNorm /D)*
      (P.absNorm /D : ℝ) ^(z-1)
