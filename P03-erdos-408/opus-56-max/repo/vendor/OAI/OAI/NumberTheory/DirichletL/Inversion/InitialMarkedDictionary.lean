module

public import OAI.NumberTheory.DirichletL.Inversion.InitialDetectorSource

public section

namespace OAI

open scoped Classical

namespace SevenEighths.InverseInitialMarkedDictionary

open HeckeFamily HeckeDyadic InverseInitialRawDictionary InverseInitialConjugateEnergy InverseInitialPoissonBridge

variable {ι : Type*}

theorem indexed_conjugate_mark_norm (T) (P : ι→Ideal O) (A : ι→ℂ)
    (η : Ideal O →* ℂ) (χ) (u : O)
    (hrow : ∀I,idealCoeff χ I=η I*CanonicalRowCompletion.idealRowHom u I)
    (W) (Z r z σ freq) (hZ : 0<Z) (S : Finset (Ideal O))
    (hc : ∀I,I≠0 → W ((I.absNorm:ℝ)/Z^r)≠0 → I∈S)
    (hη : ∀i∈T,A i≠0 → η (P i)≠0) :
    ‖polynomial χ true W (Z^r) σ freq*(Z^(-z/2):ℝ)*
      (∑i∈T,A i*star (CanonicalRowCompletion.idealRowHom u (P i)))‖=
      ‖∑i∈T, star (A i)/η (P i) *originalTotalPolynomial S (P i) η (fun _=>1)
        (twistedProfile W σ freq) Z r z u‖ := by
  rw [← show polynomial χ true W (Z^r) σ freq*(Z^(-z/2):ℝ)* ∑i∈T,(fun i => Star.star (A i) / η (P i)) i*idealCoeff χ (P i) = ∑i∈T,(fun i => Star.star (A i) / η (P i)) i*originalTotalPolynomial S (P i) η (fun _=>1) (twistedProfile W σ freq) Z r z u by
      rw [inverse_eq_initial_source η χ u hrow W Z r σ freq hZ S hc]
      have hn : (Z^(-r/2):ℝ)*(Z^(-z/2):ℝ)=((Z^(-(r+z)/2):ℝ):ℂ) := by
        rw [←Complex.ofReal_mul,←Real.rpow_add hZ]
        congr 2
        ring
      unfold originalTotalPolynomial
      simp only [add_zero,map_one,mul_one,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro I hI
      rw [hrow]
      simp only [heckeIdealCharacter_apply]
      grind,show ∑i∈T, star (A i)/η _ *idealCoeff χ (P i) = star (∑i∈T,A i*star (CanonicalRowCompletion.idealRowHom u (P i))) by
      simp only [star_sum,star_mul,star_star]
      apply Finset.sum_congr rfl
      grind]
  simp only [norm_mul,norm_star]

theorem conjugate_mark_product [Fintype ι]
    (T) (A : ι→Ideal O→ℂ) (u : O) :
    ∏i,∑P∈T i,A i P*star (CanonicalRowCompletion.idealRowHom u P) =
      ∑p∈Fintype.piFinset T,(∏i,A i (p i))*
        star (CanonicalRowCompletion.idealRowHom u (∏i,p i)) := by
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.prod_mul_distrib,map_prod,star_prod]
