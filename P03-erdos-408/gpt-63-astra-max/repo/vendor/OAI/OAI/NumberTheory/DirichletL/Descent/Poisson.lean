module

public import OAI.NumberTheory.DirichletL.GaussSum.ActiveReindexing
public import OAI.NumberTheory.DirichletL.Descent.Basic

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open ActualEisensteinCubic

noncomputable local instance markedQuotientField (P : EisIdeal)
    [P.IsMaximal] : Field <| ActualEisensteinCubic.O ⧸ P := Ideal.Quotient.field P

noncomputable local instance markedQuotientFintype (P : EisIdeal)
    [P.IsMaximal] : Fintype <| ActualEisensteinCubic.O ⧸ P := Fintype.ofFinite _

section
variable (P : EisIdeal) [P.IsMaximal]
  (hg : ConcretePrimeRowBridge.goodLambda ∉ P)
  (hchar : ringChar (ActualEisensteinCubic.O ⧸ P) ≠ 2)
  (ψ : AddChar (ActualEisensteinCubic.O ⧸ P) ℂ) (hψ : ψ.IsPrimitive)
  (σ ε : (ActualEisensteinCubic.O ⧸ P)ˣ) (x : ActualEisensteinCubic.O ⧸ P)
include hψ

theorem actual_marked_active_eq :
    localReflectionActive zeroMark (CompletedGauss.actualSextic P hg) ψ σ ε x =
      -LocalReflectionBrackets.activeRow (CompletedGauss.actualSextic P hg) ψ 0 σ ε x := marked_active_eq_neg_trivial (CompletedGauss.actualSextic P hg) ψ hψ σ ε x

include hchar in
theorem actual_marked_active_formula :
    localReflectionActive zeroMark (CompletedGauss.actualSextic P hg) ψ σ ε x =
      (LocalReflectionBrackets.rootCard <| ActualEisensteinCubic.O ⧸ P : ℂ)⁻¹ *
        LocalReflectionBrackets.tau (CompletedGauss.actualSextic P hg) ψ 2 *
        ((CompletedGauss.actualSextic P hg ^ 2)⁻¹)
          ((σ : ActualEisensteinCubic.O ⧸ P) * (ε : ActualEisensteinCubic.O ⧸ P) * x) := by
  rw [actual_marked_active_eq P hg ψ hψ σ ε x,
    LocalReflectionBrackets.canonical_A5_normalized P hg hchar ψ hψ 0 <| by norm_num]
  simp only [LocalReflectionBrackets.phase, LocalReflectionBrackets.bracket,
    show (0 : ℕ) ≠ 4 by decide, ↓reduceIte, inv_pow, map_mul]
  ring

end
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι → ActualEisensteinCubic.O) (hp : ∀ i, p i ≠ 0)
  [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)
include hcop

variable (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda ^ 2 ∣ p i - 1)
include hpr

omit [DecidableEq ι] in
theorem row_slot_cross_phase (i k : ι) (hik : i ≠ k) :
    MixedCrossSeparation.crossSymbol p hg i k ^ 4 *
      MixedCrossSeparation.crossSymbol p hg k i ^ 2 = 1 := by
  have hs : MixedCrossSeparation.crossSymbol p hg i k ^ 2 =
      MixedCrossSeparation.crossSymbol p hg k i ^ 2 :=
    canonicalSextic_sq_reciprocity_primary ⟮p i⟯ ⟮p k⟯
      (hg i) (hg k) (p i) (p k) rfl rfl (hpr i) <| hpr k
  have hnot : p k ∉ ⟮p i⟯ := by
    intro hm
    have hle : ⟮p k⟯ ≤ ⟮p i⟯ :=
      Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr hm
    have ht := hcop hik |>.sup_eq
    rw [sup_eq_left.mpr hle] at ht
    exact (inferInstance : ⟮p i⟯.IsMaximal).ne_top ht
  have h6 : MixedCrossSeparation.crossSymbol p hg i k ^ 6 = 1 := by
    simpa only [MixedCrossSeparation.crossSymbol, map_pow, ite_eq_right hnot] using
      canonicalSextic_sixth_power_mask ⟮p i⟯ (hg i) <| p k
  calc
    _ = MixedCrossSeparation.crossSymbol p hg i k ^ 6 := by rw [← hs]; ring
    _ = 1 := h6

omit [DecidableEq ι] in
theorem row_slot_product_phase (R P : Finset ι) (hRP : Disjoint R P) :
    (∏ i ∈ R, ∏ k ∈ P,
      MixedCrossSeparation.crossSymbol p hg i k ^ 4 *
        MixedCrossSeparation.crossSymbol p hg k i ^ 2) = 1 := by
  apply Finset.prod_eq_one
  intro i hi
  apply Finset.prod_eq_one
  intro k hk
  exact row_slot_cross_phase p hcop hg hpr i k fun h =>
    Finset.disjoint_left.mp hRP hi <| h.symm ▸ hk

end OAI.SevenEighths.InverseMoment
