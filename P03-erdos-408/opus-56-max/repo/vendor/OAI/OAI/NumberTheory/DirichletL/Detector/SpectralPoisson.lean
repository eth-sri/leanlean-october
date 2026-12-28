module

public import OAI.NumberTheory.DirichletL.Detector.PhysicalPoisson
public import OAI.NumberTheory.DirichletL.Detector.PhysicalReopen

@[expose] public noncomputable section

namespace OAI

open scoped Classical ContDiff

namespace SevenEighths.ProbePhysical

open ActualEisensteinCubic ProbeCompleted ProbeRow CanonicalQuadraticSieve EisensteinSchwartzPoisson

local notation "O" => ActualEisensteinCubic.O

variable (η : HeckeFamily.Character) (C : CalibrationData) (S : Finset (Ideal O)) (D : Ideal O) (s : O) (hs : Supported (Ideal.span {s})) (W : ℝ → ℂ)

def transformedSpectralTerm (K) (t) (I J)  :=
  if hA : completedIndex I J≠0 then
    spectralSummand S D (baseRowCoefficient η C.Xi s hs) t I J *
      (K/elementNorm (C.generator*completedIndex I J):ℝ) *
        ∑' H : O, actualCongruenceCoefficient C (completedIndex I J) s hA H *
          paperRadialFourier W (K*elementNorm H/elementNorm (C.generator*completedIndex I J *s))
  else 0

theorem physical_spectral_poisson (hWc : HasCompactSupport W) (hWs : ContDiff ℝ ∞ W)
    (K) (hK : 0<K) (t) (ht : 1<t.re) :
    ∑' m : O, C.residueMonoid m * sexticGauss s (supportedElement_ne_zero s hs) (-m) *
      W (elementNorm m/K) * spectralRow S D (rowCoefficient η C.Xi s hs m) t =
    ∑' p : Ideal O × Ideal O, transformedSpectralTerm η C S D s hs W K t p.1 p.2 := by
  rw [show ∑' m : O, C.residueMonoid m * sexticGauss s (supportedElement_ne_zero s hs) (-m) * W (elementNorm m/K) * spectralRow S D (rowCoefficient η C.Xi s hs m) t = ∑' p : Ideal O × Ideal O, spectralSummand S D (baseRowCoefficient η C.Xi s hs) t p.1 p.2 * ∑' m : O, calibratedNumerator C (completedIndex p.1 p.2) m * sexticGauss s (supportedElement_ne_zero s hs) (-m) * W (elementNorm m/K) by
      let F (m : O) (p : Ideal O × Ideal O) : ℂ :=
        C.residueMonoid m * sexticGauss s (supportedElement_ne_zero s hs) (-m) * W (elementNorm m/K) *
          spectralSummand S D (rowCoefficient η C.Xi s hs m) t p.1 p.2
      have hfin := elementWindow_finite_support W hWc K hK
      have hsum (m : O) : Summable (F m) :=
        (spectralRow_summable S D (rowCoefficient η C.Xi s hs m)
          (rowCoefficient_norm_le_one η C.Xi C.Xi_norm_le_one s hs m) t ht).mul_left _
      have he := finite_support_tsum_comm F hfin.toFinset (show ∀ m, m∉hfin.toFinset → ∀ p, F m p=0 by
          intro m hm p
          have hz : W (elementNorm m/K)=0 := by simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hm
          grind) (fun m _ => hsum m)
      calc
        _ = _ := by
          simp only [F, spectralRow, tsum_mul_left]
        _ = _ := he
        _ = _ := by
          apply tsum_congr
          intro p
          rw [← tsum_mul_left]
          apply tsum_congr
          intro m
          unfold F
          rw [spectralSummand_row_separation]
          unfold calibratedNumerator
          ring]
  apply tsum_congr
  intro p
  unfold transformedSpectralTerm
  by_cases hA : completedIndex p.1 p.2≠0
  · rw [dite_eq_left hA, physical_row_poisson C (completedIndex p.1 p.2) s hA
      (supportedElement_ne_zero s hs) W hWc hWs K hK]
    ring
  · rw [dite_eq_right hA, spectralSummand_zero_completedIndex S D p.1 p.2 _ t (not_ne_iff.mp hA), zero_mul]
