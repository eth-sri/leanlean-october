module

public import OAI.NumberTheory.DirichletL.GaussSum.ActiveReindexing
public import OAI.NumberTheory.DirichletL.Moments.Basic
public import Mathlib.Analysis.Normed.Ring.Finite

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentLattice
open scoped Classical SchwartzMap ContDiff
open ActualEisensteinCubic ConcreteTraceCRT EisensteinSchwartzPoisson QuadraticInitialBound

section
variable (W : 𝒮ℂ)

theorem radial_zero_mode_error (t : ℝ) (ht : 0 < t)
    (A : Eis → ℂ) (B : ℝ) (hB : 0 ≤ B) (hA : ∀ h, ‖A h‖ ≤ B) :
    ‖t • (∑' h : Eis, A h * paperRadialFourier W (t * ‖eisEmbedding h‖ ^ 2)) -
      t • (A 0 * paperRadialFourier W 0)‖ ≤ B * pvControl W := by
  let F := fun h => A h * paperRadialFourier W (t * ‖eisEmbedding h‖ ^ 2)
  have hs := paperRadialFourier_lattice_summable_norm W t ht
  have hF (h : Eis) : ‖F h‖ ≤ B * ‖paperRadialFourier W (t * ‖eisEmbedding h‖ ^ 2)‖ := by
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hA h) (norm_nonneg _)
  have hFs :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF (hs.mul_left B)
  have hsplit := hFs.of_norm.tsum_eq_add_tsum_ite 0
  have hzero : F 0 = A 0 * paperRadialFourier W 0 := by simp only [F, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have htail : (∑' h : Eis, if h = 0 then 0 else F h) =
      ∑' h : {h : Eis // h ≠ 0}, F h := by
    rw [← tsum_subtype_eq_of_support_subset (s := {h : Eis | h ≠ 0}) (by
      intro h hh hz
      subst h
      exact hh (by simp))]
    apply tsum_congr
    intro h
    simp only [ite_eq_right h.property]
  have heq : (∑' h : Eis, F h) - F 0 = ∑' h : {h : Eis // h ≠ 0}, F h := by
    rw [hsplit, htail]
    ring
  have hn : ‖∑' h : {h : Eis // h ≠ 0}, F h‖ ≤
      B * (∑' h : {h : Eis // h ≠ 0},
        ‖paperRadialFourier W (t * ‖eisEmbedding h.val‖ ^ 2)‖) := le_trans
      (norm_tsum_le_tsum_norm (hFs.subtype _))
      (le_of_le_of_eq
        ((hFs.subtype _).tsum_le_tsum (fun h => hF h) ((hs.subtype _).mul_left B))
        tsum_mul_left)
  change ‖t • (∑' h : Eis, F h) - t • (A 0 * paperRadialFourier W 0)‖ ≤ _
  rw [← hzero, ← smul_sub, heq, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  exact le_trans (mul_le_mul_of_nonneg_left hn ht.le) (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (pv_lattice_bound W t ht) hB))

theorem periodic_lattice_volume_error (X : ℝ) (hX : 0 < X)
    (c : Eis) (hc : c ≠ 0) (P : Eis ⧸ ⟮c⟯ → ℂ) :
    letI : Finite <| Eis ⧸ ⟮c⟯ := finite_quotient_span hc
    letI : Fintype <| Eis ⧸ ⟮c⟯ := Fintype.ofFinite _
    ‖(∑' z : Eis, P (Ideal.Quotient.mk ⟮c⟯ z) *
        W (‖eisEmbedding z‖ ^ 2 / X)) -
      (X / ‖eisEmbedding c‖ ^ 2 : ℝ) •
        ((∑ r : Eis ⧸ ⟮c⟯, P r) * paperRadialFourier W 0)‖ ≤
      (∑ r : Eis ⧸ ⟮c⟯, ‖P r‖) * pvControl W := by
  classical
  let := finite_quotient_span hc
  let : Fintype <| Eis ⧸ ⟮c⟯ := Fintype.ofFinite _
  let ψ := eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates c hc
  let A := fun h => ∑ r : Eis ⧸ ⟮c⟯,
    P r * ψ (Ideal.Quotient.mk ⟮c⟯ h * r)
  let B := ∑ r : Eis ⧸ ⟮c⟯, ‖P r‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hA (h : Eis) : ‖A h‖ ≤ B := by
    apply norm_sum_le _ _ |>.trans
    dsimp only [B]
    apply Finset.sum_le_sum
    intro r _
    rw [norm_mul, ψ.norm_apply, mul_one]
  have hA0 : A 0 = ∑ r : Eis ⧸ ⟮c⟯, P r := by
    simp only [A, map_zero, zero_mul, AddChar.map_zero_eq_one, mul_one]
  have h := radial_zero_mode_error W (X / ‖eisEmbedding c‖ ^ 2)
    (div_pos hX <| sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero hc) A B hB hA
  rw [actual_radial_paper_poisson_trace W X hX c hc P]
  rw [hA0] at h
  simpa only [A, B, ψ, div_mul_eq_mul_div] using h

end

theorem logPhase_eq_normPower (t x : ℝ) (hx : 0 < x) :
    FourierBridge.logPhase (t / (2 * Real.pi)) (Real.log x) =
      (x : ℂ) ^ (Complex.I * t) := by
  rw [Complex.cpow_def_of_ne_zero <| Complex.ofReal_ne_zero.mpr <| ne_of_gt hx]
  unfold FourierBridge.logPhase
  rw [← Complex.ofReal_log hx.le]
  congr 1
  push_cast
  field_simp

variable (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hs : Function.support W ⊆ Set.Icc a b)
  (hW : ContDiff ℝ ∞ W)

def normPowerProfile (t : ℝ) : 𝒮ℂ :=
  CompletedHeight.uniformTwistedSchwartz W a b ha hs hW <| t / (2 * Real.pi)

theorem normPowerProfile_apply (t x : ℝ) :
    normPowerProfile W a b ha hs hW t x = (x : ℂ) ^ (Complex.I * t) * W x := by
  rw [normPowerProfile, CompletedHeight.uniformTwistedSchwartz_apply]
  unfold CompletedHeight.normTwistedSource
  by_cases hx : W x = 0
  · simp only [hx, mul_zero]
  · rw [logPhase_eq_normPower t x <| lt_of_lt_of_le ha (hs hx).1]

end OAI.SevenEighths.CenteredMomentLattice

namespace OAI.SevenEighths.CenteredMomentPrimary
open scoped Classical ContDiff
open ActualEisensteinCubic ConcreteTraceCRT CompletedGauss
open PrimaryIdealUnitReindex (GoodIdeal)
open CubicEisenstein (PrimaryLower primaryLowerIdealEquiv)

variable (c : Eis)

section
variable (χ : MulChar (Eis ⧸ ⟮c⟯) ℂ)

def primaryIdealCharacter :
    EisIdeal →* ℂ :=
  χ.toMonoidHom.comp <| Ideal.Quotient.mk ⟮c⟯ |>.toMonoidHom.comp
    primaryGeneratorHom.toMonoidHom

@[simp] theorem primaryIdealCharacter_apply (I : EisIdeal) :
    primaryIdealCharacter c χ I =
      χ (Ideal.Quotient.mk ⟮c⟯ <| primaryGenerator I) := rfl

end

theorem primaryIdealCharacter_norm_le_one (hc : c ≠ 0)
    (χ : MulChar (Eis ⧸ ⟮c⟯) ℂ) (I : EisIdeal) :
    ‖primaryIdealCharacter c χ I‖ ≤ 1 := by
  let := finite_quotient_span hc
  let : Fintype <| Eis ⧸ ⟮c⟯ := Fintype.ofFinite _
  exact QuadraticInitialBound.norm_finite_character_le_one χ _

end OAI.SevenEighths.CenteredMomentPrimary
