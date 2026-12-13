module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceFixedEnergy
public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedRadiusLower
public import OAI.NumberTheory.DirichletL.Moments.FirstAnnularMajorant

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstPhysicalSource
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT ConcretePrimeRowBridge HeckeFamily
open CanonicalQuadraticSieve CenteredMomentSecondHeightFamily
open CenteredMomentFirstAmplificationChoice CenteredMomentCanonicalFirst CenteredMomentLogDyadic
open CenteredMomentSecondWindowBudget RayFourExpansion CompletedGauss CenteredMomentMobiusRegroup
open CenteredMomentSecondIdealBlockBound
universe u

theorem fixed_log_block_from_common_energy (W:𝒮ℂ)(decay J₁ J₂:ℕ):
    ∃Cbound:ℝ,0≤Cbound ∧ ∀{ι:Type u}[Fintype ι],∀η:Character,∀s:OriginalData ι,
    ∀t:ℝ,∀(C D:EisIdeal)(hC:Supported C)(hD:Supported D),primeSupport C=primeSupport D→
    ∀(E:Finset <| CommonIndex C D)(rows:Finset Eis),(∀h∈rows,h≠0)→
    ∀K K₀ H₀ A₀ B₀:ℝ,0<K→0<K₀→0<H₀→0<A₀→0<B₀→
    ∀(U:𝒮ℂ)(H:ℝ),0<H→
    (∀h:Eis,0≤(U <| ‖eisEmbedding h‖^2/H).re)→
    (∀h∈rows,1≤(U <| ‖eisEmbedding h‖^2/H).re)→
    ∀E₁ E₂:EisIdeal→ℝ,
    (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 s.columns))
      (⟮element C D hD.1 s.columns ·⟯),0≤E₁ L)→
    (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 s.columns))
      (⟮element C D hD.1 s.columns ·⟯),0≤E₂ L)→
    (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 s.columns))
      (⟮element C D hD.1 s.columns ·⟯),∀χ:RayCharacter,∀v:ℝ,
      (commonEnergy s C hC (fixedPair η C D hC E χ χ).left v L U H).re≤E₁ L*(1+‖v‖)^(2*J₁))→
    (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 s.columns))
      (⟮element C D hD.1 s.columns ·⟯),∀χ:RayCharacter,∀v:ℝ,
      (commonEnergy s D hD (fixedPair η C D hC E χ χ).right v L U H).re≤E₂ L*(1+‖v‖)^(2*J₂))→
    (1+K₀*H₀/(A₀*B₀))^decay*
      ‖block η (fixedBadMask*idealGenerator s.R) 1 t s.columns s.beta C D hC hD E rows W
        (fun _=>logAnnulus) K K₀ H₀ A₀ B₀‖≤
      ‖scalar C D hC E K A₀ B₀‖*Cbound*
        ∑L∈divisorPool (Finset.univ:Finset (columns C D hD.1 s.columns))
          (⟮element C D hD.1 s.columns ·⟯),
          ‖(UniqueFactorizationMonoid.moebius L:ℂ)‖*
            (windowBudget J₁ t (E₁ L)*windowBudget J₂ t (E₂ L)):=by
  obtain ⟨Cb,hCb,hbound⟩:=physical_block_child_bound W (fun _=>logAnnulus) (fun _=>Real.log 4)
    (fun _=>Real.log_nonneg <| by norm_num) (fun _ _ hn=>logAnnulus_enclosure _ hn) decay J₁ J₂
  refine ⟨Cb,hCb,?_⟩
  intro ι inst η s t C D hC hD hCD E rows hrows K K₀ H₀ A₀ B₀ hK hK₀ hH₀ hA₀ hB₀
    U H hH hU hmajor E₁ E₂ hE₁ hE₂ hleft hright
  apply hbound η (fixedBadMask*idealGenerator s.R) t s.columns s.beta C D hC hD hCD E rows hrows
    K K₀ H₀ A₀ B₀ hK hK₀ hH₀ hA₀ hB₀
    (fun _ _=>logAnnulus_norm _) (fun _ _=>logAnnulus_norm _) U H hH hU hmajor
    (fun L=>windowBudget J₁ t <| E₁ L) (fun L=>windowBudget J₂ t <| E₂ L)
    (fun L _=>windowBudget_nonneg _ _ _) fun L _=>windowBudget_nonneg _ _ _
  · intro L hL χ θ
    exact fixedPair η C D hC E χ χ |>.left_window_energy s t θ A₀ hA₀ L U H hH hU J₁ (E₁ L)
      (hE₁ L hL) <| hleft L hL χ
  · intro L hL χ θ
    exact fixedPair η C D hC E χ χ |>.right_window_energy hD hCD s t θ B₀ hB₀ L U H hH hU J₂ (E₂ L)
      (hE₂ L hL) <| hright L hL χ

end OAI.SevenEighths.CenteredMomentFirstPhysicalSource

namespace OAI.SevenEighths.CenteredMomentFirstPhysicalAnnularCommonBound
open scoped Classical SchwartzMap
open ConcretePrimeRowBridge HeckeFamily CanonicalQuadraticSieve CenteredMomentFirstPhysicalSource
open CenteredMomentFirstPhysicalDyadicRows CenteredMomentSecondHeightFamily
open CenteredMomentFirstAmplificationChoice CenteredMomentCanonicalFirst CenteredMomentLogDyadic
open CenteredMomentSecondWindowBudget RayFourExpansion CompletedGauss CenteredMomentMobiusRegroup
open CenteredMomentSectorLocalization
universe u

theorem actual_annular_block_from_common_energy (W : 𝒮ℂ) (decay J₁ J₂ : ℕ) :
    ∃ Cbound : ℝ, 0≤Cbound ∧ ∀ {ι : Type u} [Fintype ι],
    ∀ (η : Character) (s : OriginalData ι) (t : ℝ)
      (C D : HeckeIdeal) (hC : Supported C) (hD : Supported D),
    primeSupport C=primeSupport D → ∀ (E : Finset <| CommonIndex C D)
      (rows : Finset HeckeO) (K : ℝ), 0<K → ∀ n : Fin 4→ℤ,
    ∀ E₁ E₂ : HeckeIdeal→ℝ,
    (∀ L∈divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns))
      (⟮element C D hD.1 s.columns ·⟯), 0≤E₁ L) →
    (∀ L∈divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns))
      (⟮element C D hD.1 s.columns ·⟯), 0≤E₂ L) →
    (∀ L∈divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns))
      (⟮element C D hD.1 s.columns ·⟯), ∀ χ : RayCharacter, ∀ v : ℝ,
      (commonEnergy s C hC (fixedPair η C D hC E χ χ).left v L
        CenteredMomentFirstAnnularMajorant.profile <| dyadicScale <| n 1).re ≤ E₁ L*(1+‖v‖)^(2*J₁)) →
    (∀ L∈divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns))
      (⟮element C D hD.1 s.columns ·⟯), ∀ χ : RayCharacter, ∀ v : ℝ,
      (commonEnergy s D hD (fixedPair η C D hC E χ χ).right v L
        CenteredMomentFirstAnnularMajorant.profile <| dyadicScale <| n 1).re ≤ E₂ L*(1+‖v‖)^(2*J₂)) →
    (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))^decay *
      ‖block η (fixedBadMask*idealGenerator s.R) 1 t s.columns s.beta C D hC hD E rows W
        (fun _=>logAnnulus) K (dyadicScale <| n 0) (dyadicScale <| n 1)
          (dyadicScale <| n 2) <| dyadicScale <| n 3‖ ≤
      ‖scalar C D hC E K (dyadicScale <| n 2) <| dyadicScale <| n 3‖*Cbound*
        ∑ L∈divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns))
          (⟮element C D hD.1 s.columns ·⟯),
          ‖(UniqueFactorizationMonoid.moebius L:ℂ)‖*
            (windowBudget J₁ t (E₁ L)*windowBudget J₂ t (E₂ L)) := by
  obtain ⟨Cb,hCb,hbound⟩:=fixed_log_block_from_common_energy W decay J₁ J₂
  refine ⟨Cb,hCb,?_⟩
  intro ι inst η s t C D hC hD hCD E rows K hK n E₁ E₂ hE₁ hE₂ hleft hright
  rw [block_activeRows η (fixedBadMask*idealGenerator s.R) 1 t s.columns s.beta
    C D hC hD E rows W K n]
  exact hbound η s t C D hC hD hCD E (activeRows rows n)
    (activeRows_nonzero rows n) K (dyadicScale <| n 0) (dyadicScale <| n 1)
    (dyadicScale <| n 2) (dyadicScale <| n 3) hK
    (dyadicScale_pos _) (dyadicScale_pos _) (dyadicScale_pos _) (dyadicScale_pos _)
    CenteredMomentFirstAnnularMajorant.profile (dyadicScale <| n 1) (dyadicScale_pos _) (fun _=>CenteredMomentFirstAnnularMajorant.profile_nonneg _)
    (fun h hh=>by
      have hn:=activeRows_norm rows n h hh
      simpa only [normValue_eq_embedding] using CenteredMomentFirstAnnularMajorant.scaled_majorant
        (dyadicScale <| n 1) (normValue h) (dyadicScale_pos _) hn.2.1.le hn.2.2.le |>.ge)
    E₁ E₂ hE₁ hE₂ hleft hright

end OAI.SevenEighths.CenteredMomentFirstPhysicalAnnularCommonBound
