module

public import OAI.NumberTheory.DirichletL.Reflection.ThreeBlocks

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase
open scoped Classical
open CubicEisenstein CompletedGauss LocalReflectionBrackets
variable {ι : Type*} [Fintype ι] {p : ι → Eis} {N a c : Eis} {mode : Bool}

section
variable [MaximalSpans p]

section
variable (hg : ∀ i, λ₀ ∉ ⟮p i⟯)

def ramifiedBlock (j : ι → ℕ) (S : Finset ι) (u : Eisˣ) (m : ℕ) : ℂ :=
  ∏ i ∈ S, unitArgumentFactor (actualSextic ⟮p i⟯ <| hg i) (j i)
    (Ideal.Quotient.mk _ <| u.val*λ₀^m)

theorem ramifiedPhase_three_blocks (R P F : Finset ι)
    (hRP : Disjoint R P) (hF : Disjoint (R ∪ P) F) (hu : R ∪ P ∪ F = Finset.univ)
    (j : ι → ℕ) (hRj : ∀ i ∈ R, j i = 1) (hPj : ∀ i ∈ P, j i = 0)
    (u : Eisˣ) (m : ℕ) :
    ramifiedBranchPhase (spans p) hg j u m =
      ramifiedBlock hg (fun _ => 1) R u m * ramifiedBlock hg (fun _ => 0) P u m *
      ramifiedBlock hg j F u m := by
  rw [show ramifiedBranchPhase (spans p) hg j u m =
      ramifiedBlock hg j R u m * ramifiedBlock hg j P u m * ramifiedBlock hg j F u m by
    unfold ramifiedBranchPhase ramifiedBlock
    rw [← Finset.prod_union hRP,← Finset.prod_union hF,hu]
    rfl]
  congr 2
  · apply Finset.prod_congr rfl
    intro i hi
    rw [hRj i hi]
  · apply Finset.prod_congr rfl
    intro i hi
    rw [hPj i hi]

end

theorem modelRowPhase_three_blocks
    (D : ControlledStratumArithmetic p N a c mode)
    (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)
    (hp : ∀ i, p i ≠ 0) (hg : ∀ i, λ₀ ∉ ⟮p i⟯)
    (hcop : CoprimeSpans p)
    (hprimary : ∀ i, λ₀^2 ∣ p i-1) (R P F : Finset ι)
    (hRP : Disjoint R P) (hF : Disjoint (R ∪ P) F) (hu : R ∪ P ∪ F = Finset.univ)
    (j : ι → ℕ) (hRj : ∀ i ∈ R, j i = 1) (hPj : ∀ i ∈ P, j i = 0)
    (u : Eisˣ) (m : ℕ) :
    D.modelRowPhase s hp hg j u m =
      residualWithFrozen hp hg c R F * ramifiedBlock hg (fun _ => 1) R
        (sourcePhaseUnit s.index s.phaseUpperUnit u) (sourcePhaseExponent s.index m) *
      (markedWithFrozen hp hg c P F * ramifiedBlock hg (fun _ => 0) P
        (sourcePhaseUnit s.index s.phaseUpperUnit u) (sourcePhaseExponent s.index m)) *
      (star D.fixedFactor * frozenPhase D hp hg j F * ramifiedBlock hg j F
        (sourcePhaseUnit s.index s.phaseUpperUnit u) (sourcePhaseExponent s.index m)) := by
  dsimp only [ControlledStratumArithmetic.modelRowPhase]
  rw [activePhase_three_blocks D hp hg hcop hprimary R P F hRP hF hu j hRj hPj,
    ramifiedPhase_three_blocks hg R P F hRP hF hu j hRj hPj]
  ring

end
open ActualEisensteinCubic

noncomputable local instance phaseNormField (P : EisIdeal) [P.IsMaximal] : Field <| Eis ⧸ P := Ideal.Quotient.field P
noncomputable local instance phaseNormFinite (P : EisIdeal) [P.IsMaximal] : Fintype <| Eis ⧸ P := Fintype.ofFinite _

variable [MaximalSpans p]

omit [Fintype ι] in
theorem crossSymbol_norm (hg : ∀ i, λ₀ ∉ ⟮p i⟯)
    (hcop : CoprimeSpans p)
    (i k : ι) (hik : i ≠ k) : ‖MixedCrossSeparation.crossSymbol p hg i k‖ = 1 := by
  have hnot : p k ∉ ⟮p i⟯ := by
    intro hm
    have ht := hcop hik |>.sup_eq
    rw [sup_eq_left.mpr <| Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr hm] at ht
    exact (inferInstance : ⟮p i⟯.IsMaximal).ne_top ht
  have h6 : MixedCrossSeparation.crossSymbol p hg i k ^ 6 = 1 := by
    simpa only [MixedCrossSeparation.crossSymbol,map_pow,ite_eq_right hnot] using
      canonicalSextic_sixth_power_mask ⟮p i⟯ (hg i) <| p k
  apply pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (6:ℕ) ≠ 0) |>.mp
  simpa using congrArg norm h6

variable (D : ControlledStratumArithmetic p N a c mode) (hp : ∀ i, p i ≠ 0)
  (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (hchar : ∀ i, ringChar (Eis ⧸ ⟮p i⟯) ≠ 2)
include D hchar

theorem local_phase_norm (i : ι) (j : ℕ) (hj : j < 6) :
    ‖(((actualSextic ⟮p i⟯ <| hg i)⁻¹)^2) (D.sigma i)*
      phase (actualSextic ⟮p i⟯ <| hg i) (quotientTrace (p i) <| hp i) j (D.epsilon i)‖ = 1 := by
  rw [norm_mul,FiniteRayExpansion.norm_char_unit,one_mul]
  exact canonical_phase_norm ⟮p i⟯ (hg i) (hchar i) (quotientTrace (p i) <| hp i)
    (GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive (p i) <| hp i) j hj <| D.epsilon i

variable (hcop : CoprimeSpans p)
include hcop

theorem markedPrimeScalar_norm (i : ι) :
    ‖markedPrimeScalar (p i) c (hp i) <| hg i‖ = 1 := by
  have h := local_phase_norm D hp hg hchar i 0 <| by decide
  rw [controlled_marked_phase,norm_mul,norm_prod] at h
  simpa only [show (∏ k ∈ Finset.univ.erase i, ‖MixedCrossSeparation.crossSymbol p hg i k^2‖) = 1 by
    apply Finset.prod_eq_one
    intro k hk
    rw [norm_pow,crossSymbol_norm hg hcop i k (Finset.mem_erase.mp hk).1.symm,one_pow],mul_one] using h

theorem residualPrimeScalar_norm (i : ι) :
    ‖residualPrimeScalar (p i) c (hp i) <| hg i‖ = 1 := by
  have h := local_phase_norm D hp hg hchar i 1 <| by decide
  rw [controlled_residual_phase,norm_mul,norm_prod] at h
  simpa only [show (∏ k ∈ Finset.univ.erase i, ‖MixedCrossSeparation.crossSymbol p hg i k^4‖) = 1 by
    apply Finset.prod_eq_one
    intro k hk
    rw [norm_pow,crossSymbol_norm hg hcop i k (Finset.mem_erase.mp hk).1.symm,one_pow],mul_one] using h

theorem residualWithFrozen_norm
    (R F : Finset ι) (hd : Disjoint R F) : ‖residualWithFrozen hp hg c R F‖ = 1 := by
  unfold residualWithFrozen
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro i hi
  simp only [norm_mul,norm_prod,norm_pow,residualPrimeScalar_norm D hp hg hchar hcop i,one_mul]
  have hR : (∏ k ∈ R.erase i, ‖MixedCrossSeparation.crossSymbol p hg i k‖^4) = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    rw [crossSymbol_norm hg hcop i k (Finset.mem_erase.mp hk).1.symm,one_pow]
  rw [hR,show (∏ k ∈ F, ‖MixedCrossSeparation.crossSymbol p hg i k‖^4) = 1 by
    apply Finset.prod_eq_one
    intro k hk
    rw [crossSymbol_norm hg hcop i k fun h => Finset.disjoint_left.mp hd hi <| h ▸ hk,one_pow],one_mul]

theorem markedWithFrozen_norm
    (P F : Finset ι) (hd : Disjoint P F) : ‖markedWithFrozen hp hg c P F‖ = 1 := by
  unfold markedWithFrozen
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro i hi
  simp only [norm_mul,norm_prod,norm_pow,markedPrimeScalar_norm D hp hg hchar hcop i,one_mul]
  have hP : (∏ k ∈ P.erase i, ‖MixedCrossSeparation.crossSymbol p hg i k‖^2) = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    rw [crossSymbol_norm hg hcop i k (Finset.mem_erase.mp hk).1.symm,one_pow]
  rw [hP,show (∏ k ∈ F, ‖MixedCrossSeparation.crossSymbol p hg i k‖^2) = 1 by
    apply Finset.prod_eq_one
    intro k hk
    rw [crossSymbol_norm hg hcop i k fun h => Finset.disjoint_left.mp hd hi <| h ▸ hk,one_pow],one_mul]

end OAI.SevenEighths.InverseReflectedPhase
