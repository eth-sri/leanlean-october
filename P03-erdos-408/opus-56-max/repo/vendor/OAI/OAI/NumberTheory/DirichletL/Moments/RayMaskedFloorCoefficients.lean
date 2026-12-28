module

public import OAI.NumberTheory.DirichletL.Moments.RayMaskedFloorSlots

public section

namespace OAI.SevenEighths.CenteredMomentRayMaskedFloor

open HeckeFamily HeckePrimeAnnular CenteredMomentCommonMaskEnergy

theorem slot_coefficient_bounds (W) (a b lo hi) (ha : 0<a)
    (hWs : Function.support W⊆Set.Icc a b) (hW : Continuous W) :
    ∃B,0<B ∧ ∀ ν P σ v t,0<P → lo≤σ → σ≤hi →
    ∀I,I≠0 →
      ‖heightCoefficient (fun I=>idealCoeff ν I*annularWeight W P σ v I) t I‖≤B ∧
      (heightCoefficient (fun I=>idealCoeff ν I*annularWeight W P σ v I) t I≠0 →
        I.absNorm ≤b*P) := by
  obtain ⟨B,hB,hprofile⟩ := fixed_profile_norm_bound W hW a b lo hi ha
  refine ⟨B,hB,?_⟩
  intro ν P σ v t hP hσlo hσhi I hI
  rw [heightCoefficient_norm _ _ _ hI]
  constructor
  · apply (show ‖idealCoeff ν I*annularWeight W P σ v I‖≤‖annularWeight W P σ v I‖ by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (idealCoeff_norm_le_one ν I)).trans
    by_cases hz : W (I.absNorm/P)=0
    · simp [annularWeight,hz,hB.le]
    · have hs := hWs hz
      rw [annularWeight,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le hs.1)]
      simpa  using hprofile σ ⟨hσlo,hσhi⟩ _ hs
  · intro hn
    exact (div_le_iff₀ hP).mp (hWs (by
        intro hh
        exact hn (by simp [heightCoefficient,annularWeight,hh]))).2
