module

public import OAI.NumberTheory.DirichletL.Detector.PhysicalCoefficient
public import OAI.NumberTheory.DirichletL.Detector.PhysicalAnalytic
public import OAI.NumberTheory.DirichletL.Detector.Windows

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeRow
open ActualEisensteinCubic CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve
open ProbeCompleted

def baseRowCoefficient (η : HeckeFamily.Character) (Xi : Eis →* ℂ)
    (s : Eis) (hs : Supported ⟮s⟯) : Eis →* ℂ :=
  targetMonoid η * InitialMeanSquare.conjugateMonoid Xi * reciprocityPhaseMonoid s hs

variable (S : EisIdeals) (D I J : EisIdeal)

lemma spectralSummand_mul_fixed_twist (φ Ψ : Eis →* ℂ) (t : ℂ) :
    spectralSummand S D (φ*Ψ) t I J =
      φ (completedIndex I J) * spectralSummand S D Ψ t I J := by
  have hc (η : Eis →* ℂ) : cubeWeight η J =
      star (FiniteGaussPhase.angularFactor <| primaryGenerator J)^3 *
        η (primaryGenerator J)^3 / (Ideal.absNorm J:ℂ) := rfl
  unfold spectralSummand
  rw [hc, hc]
  simp only [columnWeight, MonoidHom.mul_apply, map_mul, map_pow, mul_pow, completedIndex]
  ring

theorem spectralSummand_row_separation
    (η : HeckeFamily.Character) (Xi : Eis →* ℂ) (s : Eis)
    (hs : Supported ⟮s⟯) (m : Eis) (t : ℂ) :
    spectralSummand S D (rowCoefficient η Xi s hs m) t I J =
      idealRowHom m ⟮completedIndex I J⟯ *
        spectralSummand S D (baseRowCoefficient η Xi s hs) t I J := by
  rw [show rowCoefficient η Xi s hs m =
      ((idealRowHom m).toMonoidHom.comp principalIdealHom.toMonoidHom) *
        baseRowCoefficient η Xi s hs by
    change _ * _ = _ * _
    exact mul_comm _ _, spectralSummand_mul_fixed_twist]
  rfl

theorem spectralSummand_zero_completedIndex
    (Ψ : Eis →* ℂ) (t : ℂ) (hz : completedIndex I J=0) :
    spectralSummand S D Ψ t I J=0 := by
  rcases mul_eq_zero.mp hz with hI | hJ
  · simp only [spectralSummand, columnWeight, show squarefreeGaussCoefficient I=0 by
        unfold squarefreeGaussCoefficient
        rw [dite_eq_right <| by simp [hI]], zero_mul, zero_div, mul_zero]
  · have hc : cubeWeight Ψ J=0 := by
      change star (FiniteGaussPhase.angularFactor <| primaryGenerator J)^3 *
        Ψ (primaryGenerator J)^3 / (Ideal.absNorm J:ℂ)=0
      simp [pow_eq_zero_iff (by decide : 3≠0) |>.mp hJ, FiniteGaussPhase.angularFactor]
    simp only [spectralSummand, hc, mul_zero, zero_mul]

end OAI.SevenEighths.ProbeRow

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open ActualEisensteinCubic ProbeCompleted ProbeRow CanonicalQuadraticSieve

lemma supportedElement_ne_zero (s : Eis) (hs : Supported ⟮s⟯) : s≠0 := by
  intro h
  apply hs.1
  simp [h]

lemma finite_support_tsum_comm {α β : Type*} (f : α → β → ℂ) (S : Finset α)
    (hz : ∀ a, a∉S → ∀ b, f a b=0) (hs : ∀ a∈S, Summable (f a)) :
    (∑' a, ∑' b, f a b) = ∑' b, ∑' a, f a b := by
  calc
    _ = ∑' b, ∑ a∈S, f a b :=
      Eq.trans (tsum_eq_sum fun a ha => by simp only [hz a ha, tsum_zero]) (Summable.tsum_finsetSum hs).symm
    _ = _ := by
      apply tsum_congr
      intro b
      exact tsum_eq_sum (fun a ha => hz a ha b) |>.symm

theorem physical_spectral_reopen (η : HeckeFamily.Character) (C : CalibrationData)
    (S : EisIdeals) (D : EisIdeal) (s : Eis)
    (hs : Supported ⟮s⟯) (W : ℝ → ℂ) (hW : HasCompactSupport W)
    (K : ℝ) (hK : 0<K) (t : ℂ) (ht : 1<t.re) :
    (∑' m : Eis, C.residueMonoid m * sexticGauss s (supportedElement_ne_zero s hs) (-m) *
      W (elementNorm m/K) * spectralRow S D (rowCoefficient η C.Xi s hs m) t) =
    ∑' p : EisIdeal × EisIdeal, spectralSummand S D (baseRowCoefficient η C.Xi s hs) t p.1 p.2 *
      ∑' m : Eis, calibratedNumerator C (completedIndex p.1 p.2) m *
        sexticGauss s (supportedElement_ne_zero s hs) (-m) * W (elementNorm m/K) := by
  let F (m : Eis) (p : EisIdeal × EisIdeal) : ℂ :=
    C.residueMonoid m * sexticGauss s (supportedElement_ne_zero s hs) (-m) * W (elementNorm m/K) *
      spectralSummand S D (rowCoefficient η C.Xi s hs m) t p.1 p.2
  have hfin := elementWindow_finite_support W hW K hK
  have hzero : ∀ m, m∉hfin.toFinset → ∀ p, F m p=0 := by
    intro m hm p
    simp only [F, show W (elementNorm m/K)=0 by simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hm, mul_zero, zero_mul]
  have hsum (m : Eis) : Summable <| F m :=
    spectralRow_summable S D (rowCoefficient η C.Xi s hs m)
      (rowCoefficient_norm_le_one η C.Xi C.Xi_norm_le_one s hs m) t ht |>.mul_left _
  have he := finite_support_tsum_comm F hfin.toFinset hzero fun m _ => hsum m
  calc
    _ = ∑' m : Eis, ∑' p : EisIdeal × EisIdeal, F m p := by
      simp only [F, spectralRow, tsum_mul_left]
    _ = _ :=
      Eq.trans he <| by
      apply tsum_congr
      intro p
      rw [← tsum_mul_left]
      apply tsum_congr
      intro m
      unfold F
      rw [spectralSummand_row_separation]
      unfold calibratedNumerator
      ring

end OAI.SevenEighths.ProbePhysical
