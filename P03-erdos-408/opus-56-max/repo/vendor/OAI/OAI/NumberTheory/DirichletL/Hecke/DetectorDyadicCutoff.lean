module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicProfiles
public import OAI.NumberTheory.DirichletL.Hecke.DetectorProfilesCutoffs

@[expose] public noncomputable section

namespace OAI

open Set

open scoped ContDiff

namespace SevenEighths.HeckeDetectorDyadicProfiles

open HeckeDetectorProfiles

lemma exists_positive_annular : ∃ W,
    ContDiff ℝ ∞ W ∧ Function.support W⊆Icc (1/4) (9/4) ∧
    ∀ x, 0≤x → W x=DyadicTransfer.annularCutoff cutoff x := by
  obtain ⟨g,hgc,hgs,hgone,hgsupp,hgzero⟩ :=
    FourierBridge.exists_complex_smooth_cutoff 3 (by norm_num)
  let W : ℝ→ℂ := fun x => g (4*x-5)*DyadicTransfer.annularCutoff cutoff x
  refine ⟨W,(hgs.comp (by fun_prop)).mul ((cutoff.smooth ⊤).sub ((cutoff.smooth ⊤).comp (by fun_prop))),?_,?_⟩
  · intro x hx
    have hh := hgsupp (subset_tsupport g ((mul_ne_zero_iff.mp hx).1))
    grind
  · intro x hx
    by_cases hh : DyadicTransfer.annularCutoff cutoff x=0
    · grind
    have ha := HeckeDetectorPartition.annular_support cutoff cutoff_one cutoff_zero x hx 0
      (by simpa using hh)
    grind

def positiveAnnular  := Classical.choose exists_positive_annular

lemma positiveAnnular_smooth : ContDiff ℝ ∞ positiveAnnular :=
  (Classical.choose_spec exists_positive_annular).1

lemma positiveAnnular_support : Function.support positiveAnnular⊆Icc (1/4) (9/4) :=
  (Classical.choose_spec exists_positive_annular).2.1

section
variable (x : ℝ)

lemma positiveAnnular_eq (hx : 0≤x) :
    positiveAnnular x=DyadicTransfer.annularCutoff cutoff x :=
  (Classical.choose_spec exists_positive_annular).2.2 x hx

lemma positiveAnnular_zero (hx : 2≤x) : positiveAnnular x=0 := by
  rw [positiveAnnular_eq x (by linarith)]
  exact DyadicTransfer.annularCutoff_eq_zero_of_two_le cutoff cutoff_zero hx

end

theorem actual_profile_bounds :
    ∃ C : ℕ→ℝ, (∀ j, 0<C j) ∧
      (∀ j : ℕ, ∀ σ : ℝ, σ∈Icc (-2) 2 → ∀ t : ℝ,
        (1+|t|)^j*‖mellin positiveAnnular (σ +t*Complex.I)‖≤C j) ∧
      ∀ j : ℕ, ∀ Dstar D : ℝ, 0<Dstar → 0≤D → D≤4*Dstar →
        ∀ σ : ℝ, σ∈Icc (-2) 2 → ∀ t : ℝ,
        (1+|t|)^j*‖mellin (HeckeDetectorDyadicBridge.inverseProfile cutoff positiveAnnular Dstar D)
          (σ +t*Complex.I)‖≤C j :=
  exists_profile_bounds cutoff positiveAnnular (cutoff.smooth ⊤) positiveAnnular_smooth
    (1/4) (9/4) (by norm_num) positiveAnnular_support (-2) 2
