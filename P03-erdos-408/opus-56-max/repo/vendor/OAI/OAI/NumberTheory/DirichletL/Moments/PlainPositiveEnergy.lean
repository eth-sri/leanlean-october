module

public import OAI.NumberTheory.DirichletL.Moments.PlainPositiveScale
public import OAI.NumberTheory.DirichletL.Moments.OriginalRadialComparison

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentPlainPositiveEnergy

open HeckeFamily HeckeDyadic CenteredMomentPlainPositiveScale CenteredMomentPlainGlobalEnergy CenteredMomentOriginalRadialComparison

open CenteredMomentRadialEligibleEnergy (Radial)

open QuadraticInitialBound

local notation "O"=>HeckeFamily.O

theorem actual_radial_pair_bound (a b)(ha:0<a):
    ∃S:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧
    ∀(W₁ W₂:SchwartzMap ℝ ℂ),Function.support W₁ ⊆Set.Icc a b→
      Function.support W₂ ⊆Set.Icc a b→
    ∀(χ:O→Character)(r:Radial)(R X₁ X₂ freq₁ freq₂:ℝ),0≤R→0<X₁→0<X₂→
      (∀z,r.keep z→(χ z).residue≠1)→
      (∀z,r.keep z→ (χ z).modulus.absNorm ≤R)→
    radialEnergy (fun z=>polynomial (χ z) false W₁ X₁ 0 freq₁*
      polynomial (χ z) false W₂ X₂ 0 freq₂) r.keep r.profile r.scale≤
      C*diagonalControl r.profile*max 1 r.scale*
        (S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₁ *
         S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₂)^2*R^4*
        (3+|freq₁|)^4*(3+|freq₂|)^4 :=by
  obtain ⟨S,C,hC,hg⟩:=global_positive_scale a b ha
  refine ⟨S,C^4,pow_pos hC _,?_⟩
  intro W₁ W₂ hs₁ hs₂ χ r R X₁ X₂ freq₁ freq₂ hR hX₁ hX₂ hχ hmod
  let B₁:=S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₁
  let B₂:=S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₂
  let B:=C^2*(B₁*B₂)*R^2*(3+|freq₁|)^2*(3+|freq₂|)^2
  have hp (z:O)(hz:r.keep z):
      ‖polynomial (χ z) false W₁ X₁ 0 freq₁*polynomial (χ z) false W₂ X₂ 0 freq₂‖≤B:=by
    rw [norm_mul]
    exact (mul_le_mul (show ‖polynomial (χ z) false W₁ X₁ 0 freq₁‖≤C*B₁*R*(3+|freq₁|)^2 from (hg W₁ hs₁ _ (hχ z hz) X₁ freq₁ hX₁).trans (by gcongr;grind)) (show ‖polynomial (χ z) false W₂ X₂ 0 freq₂‖≤C*B₂*R*(3+|freq₂|)^2 from (hg W₂ hs₂ _ (hχ z hz) X₂ freq₂ hX₂).trans (by gcongr;grind)) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact (radial_bound_on_keep _ r B (by positivity) hp).trans_eq (by ring)
