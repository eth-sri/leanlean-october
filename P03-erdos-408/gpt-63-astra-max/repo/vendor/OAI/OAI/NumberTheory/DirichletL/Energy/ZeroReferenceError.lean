module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceHomogeneousError

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyZeroReferenceError
open scoped Classical SchwartzMap
open HeckeFamily ConcreteTraceCRT HeckeDyadic QuadraticInitialBound
open CenteredMomentOriginalRadialComparison CenteredMomentEnergyReferenceHomogeneousError

theorem short_energy_bound (b:ℝ):
    ∃C:ℝ,0<C ∧ ∀W:𝒮ℂ,Function.support (W:ℝ→ℂ)⊆Set.Iic b →
      ∀(χ:HeckeO→Character)(t X K:ℝ)(Φ:𝒮ℂ)(keep:HeckeO→Prop),0<X →0<K →
      (∀z:HeckeO,0≤(Φ <| ‖eisEmbedding z‖^2/K).re) →
      radialEnergy (fun z=>polynomial (χ z) false W X 0 t) keep Φ K≤
        C*schwartzSeminormFamily ℝ ℝ ℂ (0,0) W^2*diagonalControl Φ*max 1 K*X:=by
  obtain ⟨C,hC,h⟩:=natural_reference_error_homogeneous (∅:Finset (Fin 0)) b
    (fun _=>0) (fun _=>0) <| by simp
  refine ⟨C,hC,?_⟩
  intro W hs χ t X K Φ keep hX hK hΦ
  have hh:=h ∅ (Finset.Subset.refl _) W hs χ (fun _=>∅) (fun _ _=>0)
    (fun _=>1) t X K Φ keep hX hK (by simp) (by simp) (by simp) (by simp) hΦ
  simpa using hh

end OAI.SevenEighths.CenteredMomentEnergyZeroReferenceError
