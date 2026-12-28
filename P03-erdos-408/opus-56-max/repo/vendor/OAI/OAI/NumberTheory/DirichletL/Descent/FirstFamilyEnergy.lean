module

public import OAI.NumberTheory.DirichletL.Descent.FirstBlockEnergy

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open RayFourExpansion JointLogSeparation

noncomputable section

variable {ι κ : Type*} [DecidableEq ι]
  (p : ι → Eis) [∀ i,(Ideal.span {p i}).IsMaximal]
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ Ideal.span {p i})

variable (source : Finset κ) (F : Finset ι) (selector : κ → Finset ι → ℂ)

def firstFamilySeparatedRow (C₁ C₂ : κ → Finset ι → ℂ) (w : κ → ℂ)
    (ω₁ ω₂) (A₁ A₂ C R : κ → ℝ) (d h : κ → Eis)
    (s) (z)  :=
  ∑ x∈source,w x*firstBlockedSeparatedRow p hg F (selector x) (C₁ x) (C₂ x)
    ω₁ ω₂ (A₁ x) (A₂ x) (C x) (R x) (d x) (h x) s z

def firstFamilyEnergy (C : κ → Finset ι → ℂ) (w : κ → ℂ)
    (negative) (ω) (X t) (h : κ → Eis)  :=
  ∑ x∈source,‖w x‖*firstBlockEnergy p hg F (selector x) (C x) negative ω X t (h x)

theorem first_family_cauchy (C₁ C₂) (w)
    (ω₁ ω₂) (A₁ A₂ C R) (d h)
    (s) (z) :
    let H := profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2
    ‖firstFamilySeparatedRow p hg source F selector C₁ C₂ w ω₁ ω₂ A₁ A₂ C R d h s z‖ ≤
      Real.sqrt (firstFamilyEnergy p hg source F selector C₁ w true ω₁ (s 7) (H 7) h)*
      Real.sqrt (firstFamilyEnergy p hg source F selector C₂ w false ω₂ (s 8) (H 8) h) := by
  dsimp only
  let H := profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2
  let weight (j : κ × (RayCharacter × RayCharacter) × Finset ι) : ℂ :=
    w j.1*firstBlockOuterWeight p (selector j.1) j.2.1 j.2.2 (h j.1)*
      firstOuterPhase H (firstCommonOuterLog p (A₁ j.1) (A₂ j.1) (C j.1) (R j.1)
        (d j.1) (h j.1) j.2.2 s)
  have hn (j : κ × (RayCharacter × RayCharacter) × Finset ι) :
      ‖weight j‖ = ‖w j.1‖*‖firstBlockOuterWeight p (selector j.1) j.2.1 j.2.2 (h j.1)‖ := by
    simp only [weight,norm_mul,firstOuterPhase_norm,mul_one]
  have hc := DescentWeightedCauchy.weighted_cauchy
    (source ×ˢ Finset.univ ×ˢ F.powerset) weight
    (fun j => firstCommonColumn p hg F j.2.2 (C₂ j.1) false j.2.1.2 ω₂ (s 8) (H 8) (h j.1))
    (fun j => firstCommonColumn p hg F j.2.2 (C₁ j.1) true j.2.1.1 ω₁ (s 7) (H 7) (h j.1))
  simp only [hn,Finset.sum_product] at hc
  rw [show ∑ x∈source,∑ r : RayCharacter × RayCharacter,∑ D∈F.powerset, weight _*firstCommonColumn p hg F D (C₂ x) false r.2 ω₂ (s 8) (H 8) (h x)* star (firstCommonColumn p hg F D (C₁ x) true r.1 ω₁ (s 7) (H 7) (h x)) = firstFamilySeparatedRow p hg source F selector C₁ C₂ w ω₁ ω₂ A₁ A₂ C R d h s z by
      simp only [firstFamilySeparatedRow,firstBlockedSeparatedRow,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro D hD
      dsimp only [weight,firstBlockOuterWeight,H]
      ring, show ∑ x∈source,∑ r : RayCharacter × RayCharacter,∑ D∈F.powerset, ‖w x‖*‖firstBlockOuterWeight p (selector x) r D (h x)‖* ‖firstCommonColumn p hg F D (C₁ x) true r.1 ω₁ (s 7) (H 7) (h x)‖^2 = firstFamilyEnergy p hg source F selector C₁ w true ω₁ (s 7) (H 7) h by simp only [firstFamilyEnergy,firstBlockEnergy,Finset.mul_sum,mul_assoc,ite_true],show ∑ x∈source,∑ r : RayCharacter × RayCharacter,∑ D∈F.powerset, ‖w x‖*‖firstBlockOuterWeight p (selector x) r D (h x)‖* ‖firstCommonColumn p hg F D (C₂ x) false r.2 ω₂ (s 8) (H 8) (h x)‖^2 = firstFamilyEnergy p hg source F selector C₂ w false ω₂ (s 8) (H 8) h by simp only [firstFamilyEnergy,firstBlockEnergy,Finset.mul_sum,mul_assoc,Bool.false_eq_true,ite_false]] at hc
  linarith
