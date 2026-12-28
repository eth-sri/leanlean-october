module

public import OAI.NumberTheory.DirichletL.Moments.FirstDivisorSupport
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalAnnularCommonBound
public import OAI.NumberTheory.DirichletL.Moments.SecondHarmonicBudget
public import OAI.NumberTheory.DirichletL.Moments.SourceSecondZeroEnergy

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentFirstDivisorCommonBound

open HeckeFamily CanonicalQuadraticSieve ConcreteTraceCRT CompletedGauss ConcretePrimeRowBridge CenteredMomentFirstPhysicalSource CenteredMomentFirstAmplificationChoice CenteredMomentSourceRow CenteredMomentFirstSectors CenteredMomentGaussEnergy CenteredMomentFirstDivisorSupport CenteredMomentCanonicalFirst RayFourExpansion CenteredMomentSecondWindowBudget CenteredMomentSectorLocalization CenteredMomentLogDyadic CenteredMomentMobiusRegroup CenteredMomentSecondHeightFamily

local notation "O"=>ActualEisensteinCubic.O

section
variable {α : Type*} (S : Finset α) (a : α→O) (ha : ∀i,Supported (Ideal.span {a i}))

def pairMajorant (b : α→ℝ) (W : 𝓢(ℝ,ℂ)) (K)  :=
  ∑i∈S,∑j∈S,b i*b j*‖∑'z:O, gaussRow (a i) (ha i) z*star (gaussRow (a j) (ha j) z) *
    W (‖eisEmbedding z‖^2/K)‖

lemma gaussEnergy_pair_bound (c) (b)
    (hc : ∀i∈S,‖c i‖≤b i) (W) (K) (hK : 0<K) :
    (gaussEnergy S a ha c W K).re≤pairMajorant S a ha b W K := by
  apply (Complex.re_le_norm _).trans
  rw [gaussEnergy_expand S a ha c W K hK]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  simp only [norm_mul,norm_star]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hc i hi) (hc j hj) (norm_nonneg _) ((norm_nonneg _).trans (hc i hi)))
    (norm_nonneg _)

end

variable {ι : Type*} [Fintype ι]

section
variable (s : OriginalData ι) (C : Ideal O) (hC : Supported C) (L : Ideal O) (W : 𝓢(ℝ,ℂ)) (K : ℝ)

def coarse  :=
  pairMajorant Finset.univ (sourceGenerator (residualPool C hC.1 s.columns))
    (sourceGenerator_supported _) (fun I =>
      ‖if IsCoprime C I ∧ L∣ I then s.beta (C*I) else 0‖) W K

lemma coarse_nonneg : 0≤coarse s C hC L W K :=
  Finset.sum_nonneg (fun i hi=>Finset.sum_nonneg (fun j hj=>
      mul_nonneg (mul_nonneg ((fun _ _=>norm_nonneg _) i hi) ((fun _ _=>norm_nonneg _) j hj)) (norm_nonneg _)))

lemma commonEnergy_coarse (hK : 0<K) (τ) (v) :
    (commonEnergy s C hC τ v L W K).re≤coarse s C hC L W K := by
  apply gaussEnergy_pair_bound _ _ _ _ _ _ W K hK
  intro I hI
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (CenteredMomentSourceSecondZeroEnergy.heightCoeff_norm_le_one τ v I
      (Finset.mem_filter.mp I.property).2.1)

end

universe u

theorem actual_supported_annular_harmonic (W) (decay J₁ J₂)
    (B δ : ℝ) (hB : 0≤B) (hδ : 0<δ) :
    ∃ Cbound : ℝ, 0<Cbound ∧ ∀ᶠZ : ℝ in atTop,1<Z ∧ ∀ {ι : Type u} [Fintype ι],
    ∀ (η : Character) (s : OriginalData ι) (t : ℝ)
      (C D : Ideal O) (hC : Supported C) (hD : Supported D),
    primeSupport C=primeSupport D → ∀ (E : Finset (CommonIndex C D))
      (rows : Finset O) (K : ℝ), 0<K → ∀ n : Fin 4→ℤ,
    ∀ Hsource : ℝ,(∀I,s.beta I≠0→ I.absNorm ≤Hsource) →
    Hsource/ D.absNorm ≤Z^B → ∀ E₁ E₂ : ℝ,0≤E₁ → 0≤E₂ →
    (∀ L∈divisorPool Finset.univ
      (fun b=>Ideal.span {element C D hD.1 s.columns b}), L.absNorm ≤Hsource/ D.absNorm → Squarefree L → ∀ χ : RayCharacter, ∀ v : ℝ,
      (commonEnergy s C hC (fixedPair η C D hC E χ χ).left v L
        CenteredMomentFirstAnnularMajorant.profile (dyadicScale (n 1))).re ≤ E₁/ L.absNorm *(1+‖v‖)^(2*J₁)) →
    (∀ L∈divisorPool Finset.univ
      (fun b=>Ideal.span {element C D hD.1 s.columns b}), L.absNorm ≤Hsource/ D.absNorm → Squarefree L → ∀ χ : RayCharacter, ∀ v : ℝ,
      (commonEnergy s D hD (fixedPair η C D hC E χ χ).right v L
        CenteredMomentFirstAnnularMajorant.profile (dyadicScale (n 1))).re ≤ E₂/ L.absNorm *(1+‖v‖)^(2*J₂)) →
    (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))^decay *
      ‖block η (fixedBadMask*idealGenerator s.R) 1 t s.columns s.beta C D hC hD E rows W
        (fun _=>logAnnulus) K (dyadicScale (n 0)) (dyadicScale (n 1))
          (dyadicScale (n 2)) (dyadicScale (n 3))‖ ≤
      ‖scalar C D hC E K (dyadicScale (n 2)) (dyadicScale (n 3))‖*Cbound*Z^δ*
        (windowBudget J₁ t E₁*windowBudget J₂ t E₂) := by
  obtain ⟨Cb,hCb,hbound⟩:=show ∃ Cbound : ℝ, 0≤Cbound ∧ ∀ {ι : Type u} [Fintype ι], ∀ (η : Character) (s : OriginalData ι) (t : ℝ) (C D : Ideal O) (hC : Supported C) (hD : Supported D), primeSupport C=primeSupport D → ∀ (E : Finset (CommonIndex C D)) (rows : Finset O) (K : ℝ), 0<K → ∀ n : Fin 4→ℤ, ∀ Hsource : ℝ,(∀I,s.beta I≠0→(I.absNorm:ℝ)≤Hsource) → ∀ E₁ E₂ : ℝ,0≤E₁ → 0≤E₂ → (∀ L∈divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns)) (fun b=>Ideal.span {element C D hD.1 s.columns b}), (L.absNorm:ℝ)≤Hsource/(D.absNorm:ℝ) → Squarefree L → ∀ χ : RayCharacter, ∀ v : ℝ, (commonEnergy s C hC (fixedPair η C D hC E χ χ).left v L CenteredMomentFirstAnnularMajorant.profile (dyadicScale (n 1))).re ≤ E₁/(L.absNorm:ℝ) *(1+‖v‖)^(2*J₁)) → (∀ L∈divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns)) (fun b=>Ideal.span {element C D hD.1 s.columns b}), (L.absNorm:ℝ)≤Hsource/(D.absNorm:ℝ) → Squarefree L → ∀ χ : RayCharacter, ∀ v : ℝ, (commonEnergy s D hD (fixedPair η C D hC E χ χ).right v L CenteredMomentFirstAnnularMajorant.profile (dyadicScale (n 1))).re ≤ E₂/(L.absNorm:ℝ) *(1+‖v‖)^(2*J₂)) → (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))^decay * ‖block η (fixedBadMask*idealGenerator s.R) 1 t s.columns s.beta C D hC hD E rows W (fun _=>logAnnulus) K (dyadicScale (n 0)) (dyadicScale (n 1)) (dyadicScale (n 2)) (dyadicScale (n 3))‖ ≤ ‖scalar C D hC E K (dyadicScale (n 2)) (dyadicScale (n 3))‖*Cbound* (∑ L∈(divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns)) (fun b=>Ideal.span {element C D hD.1 s.columns b})).filter (fun L=>(L.absNorm:ℝ)≤Hsource/(D.absNorm:ℝ)), ‖(UniqueFactorizationMonoid.moebius L:ℂ)‖/(L.absNorm:ℝ))* (windowBudget J₁ t E₁*windowBudget J₂ t E₂) by
      obtain ⟨Cb,hCb,hbound⟩:=show ∃ Cbound : ℝ, 0≤Cbound ∧ ∀ {ι : Type u} [Fintype ι], ∀ (η : Character) (s : OriginalData ι) (t : ℝ) (C D : Ideal O) (hC : Supported C) (hD : Supported D), primeSupport C=primeSupport D → ∀ (E : Finset (CommonIndex C D)) (rows : Finset O) (K : ℝ), 0<K → ∀ n : Fin 4→ℤ, ∀ E₁ E₂ : Ideal O→ℝ, (∀ L∈divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns)) (fun b=>Ideal.span {element C D hD.1 s.columns b}), 0≤E₁ L) → (∀ L∈divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns)) (fun b=>Ideal.span {element C D hD.1 s.columns b}), 0≤E₂ L) → (∀ L∈divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns)) (fun b=>Ideal.span {element C D hD.1 s.columns b}), ∀ χ : RayCharacter, ∀ v : ℝ, (commonEnergy s C hC (fixedPair η C D hC E χ χ).left v L CenteredMomentFirstAnnularMajorant.profile (dyadicScale (n 1))).re ≤ E₁ L*(1+‖v‖)^(2*J₁)) → (∀ L∈divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns)) (fun b=>Ideal.span {element C D hD.1 s.columns b}), ∀ χ : RayCharacter, ∀ v : ℝ, (commonEnergy s D hD (fixedPair η C D hC E χ χ).right v L CenteredMomentFirstAnnularMajorant.profile (dyadicScale (n 1))).re ≤ E₂ L*(1+‖v‖)^(2*J₂)) → (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))^decay * ‖block η (fixedBadMask*idealGenerator s.R) 1 t s.columns s.beta C D hC hD E rows W (fun _=>logAnnulus) K (dyadicScale (n 0)) (dyadicScale (n 1)) (dyadicScale (n 2)) (dyadicScale (n 3))‖ ≤ ‖scalar C D hC E K (dyadicScale (n 2)) (dyadicScale (n 3))‖*Cbound* ∑ L∈divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns)) (fun b=>Ideal.span {element C D hD.1 s.columns b}), ‖(UniqueFactorizationMonoid.moebius L:ℂ)‖* (windowBudget J₁ t (E₁ L)*windowBudget J₂ t (E₂ L)) by
          obtain ⟨Cb,hCb,hbound⟩:=show ∃Cbound:ℝ,0≤Cbound ∧ ∀{ι:Type u}[Fintype ι],∀η:Character,∀s:OriginalData ι, ∀t:ℝ,∀(C D:Ideal O)(hC:Supported C)(hD:Supported D),primeSupport C=primeSupport D→ ∀(E:Finset (CommonIndex C D))(rows:Finset O),(∀h∈rows,h≠0)→ ∀K K₀ H₀ A₀ B₀:ℝ,0<K→0<K₀→0<H₀→0<A₀→0<B₀→ ∀(U:𝓢(ℝ,ℂ))(H:ℝ),0<H→ (∀h:O,0≤(U (‖OAI.ConcreteTraceCRT.eisEmbedding h‖^2/H)).re)→ (∀h∈rows,1≤(U (‖OAI.ConcreteTraceCRT.eisEmbedding h‖^2/H)).re)→ ∀E₁ E₂:Ideal O→ℝ, (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 s.columns)) (fun b=>Ideal.span {element C D hD.1 s.columns b}),0≤E₁ L)→ (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 s.columns)) (fun b=>Ideal.span {element C D hD.1 s.columns b}),0≤E₂ L)→ (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 s.columns)) (fun b=>Ideal.span {element C D hD.1 s.columns b}),∀χ:RayCharacter,∀v:ℝ, (commonEnergy s C hC (fixedPair η C D hC E χ χ).left v L U H).re≤E₁ L*(1+‖v‖)^(2*J₁))→ (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 s.columns)) (fun b=>Ideal.span {element C D hD.1 s.columns b}),∀χ:RayCharacter,∀v:ℝ, (commonEnergy s D hD (fixedPair η C D hC E χ χ).right v L U H).re≤E₂ L*(1+‖v‖)^(2*J₂))→ (1+K₀*H₀/(A₀*B₀))^decay* ‖block η (fixedBadMask*idealGenerator s.R) 1 t s.columns s.beta C D hC hD E rows W (fun _=>logAnnulus) K K₀ H₀ A₀ B₀‖≤ ‖scalar C D hC E K A₀ B₀‖*Cbound* ∑L∈divisorPool (Finset.univ:Finset (columns C D hD.1 s.columns)) (fun b=>Ideal.span {element C D hD.1 s.columns b}), ‖(UniqueFactorizationMonoid.moebius L:ℂ)‖* (windowBudget J₁ t (E₁ L)*windowBudget J₂ t (E₂ L)) by
              obtain ⟨Cb,hCb,hbound⟩:=show ∃Cbound:ℝ,0≤Cbound ∧ ∀(η:Character)(m:O)(t:ℝ)(S:Finset (Ideal O))(c:Ideal O→ℂ) (C D:Ideal O)(hC:Supported C)(hD:Supported D),OAI.IdealMobiusDivisorSum.primeSupport C=OAI.IdealMobiusDivisorSum.primeSupport D→ ∀(E:Finset (CommonIndex C D))(rows:Finset O),(∀h∈rows,h≠0)→ ∀K K₀ H₀ A₀ B₀:ℝ,0<K→0<K₀→0<H₀→0<A₀→0<B₀→ let e:=OAI.ActualEisensteinCubic.primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E; let k:=K/‖OAI.ConcreteTraceCRT.eisEmbedding e‖^2; let r:=activeConductor C D; let ρ:=OAI.ActualEisensteinCubic.finiteSexticRow (activePrime C D) (activeGood C D hC) (OAI.SevenEighths.CenteredMomentCanonicalFirst.activeExponent C D); (∀h∈rows,‖(fun _=>logAnnulus) 0 (Real.log (k/‖OAI.ConcreteTraceCRT.eisEmbedding r‖^2 /K₀))‖≤1)→ (∀h∈rows,‖(fun _=>logAnnulus) 1 (Real.log (‖OAI.ConcreteTraceCRT.eisEmbedding h‖^2/H₀))‖≤1)→ ∀(U:𝓢(ℝ,ℂ))(H:ℝ),0<H→ (∀h:O,0≤(U (‖OAI.ConcreteTraceCRT.eisEmbedding h‖^2/H)).re)→ (∀h∈rows,1≤(U (‖OAI.ConcreteTraceCRT.eisEmbedding h‖^2/H)).re)→ ∀B₁ B₂:Ideal O→ℝ, (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 S)) (fun b=>Ideal.span {element C D hD.1 S b}),0≤B₁ L)→ (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 S)) (fun b=>Ideal.span {element C D hD.1 S b}),0≤B₂ L)→ (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 S)) (fun b=>Ideal.span {element C D hD.1 S b}),∀χ:RayCharacter,∀v:ℝ, (OAI.SevenEighths.CenteredMomentGaussEnergy.gaussEnergy Finset.univ (element C C hC.1 S) (element_supported C C hC.1 S) (fun a=>OAI.SevenEighths.CenteredMomentChildAssembly.divisorCoefficient L (element C C hC.1 S) (fun a=>coefficient η m 1 t c C a*OAI.SevenEighths.CenteredMomentFirstColumns.leftCoefficient e r ρ (element C C hC.1 S a)) χ a* OAI.SevenEighths.CenteredMomentSmooth.columnPhase ((fun _=>logAnnulus) 2) (Real.log (‖OAI.ConcreteTraceCRT.eisEmbedding (element C C hC.1 S a)‖^2/A₀)) v) U H).re ≤(B₁ L*(1+‖v‖)^J₁)^2)→ (∀L∈divisorPool (Finset.univ:Finset (columns C D hD.1 S)) (fun b=>Ideal.span {element C D hD.1 S b}),∀χ:RayCharacter,∀v:ℝ, (OAI.SevenEighths.CenteredMomentGaussEnergy.gaussEnergy Finset.univ (element C D hD.1 S) (element_supported C D hD.1 S) (fun b=>OAI.SevenEighths.CenteredMomentChildAssembly.divisorCoefficient L (element C D hD.1 S) (fun b=>coefficient η m 1 t c D b*OAI.SevenEighths.CenteredMomentFirstColumns.rightCoefficient e r ρ (element C D hD.1 S b)) χ b* star (OAI.SevenEighths.CenteredMomentSmooth.columnPhase ((fun _=>logAnnulus) 3) (Real.log (‖OAI.ConcreteTraceCRT.eisEmbedding (element C D hD.1 S b)‖^2/B₀)) v)) U H).re ≤(B₂ L*(1+‖v‖)^J₂)^2)→ (1+K₀*H₀/(A₀*B₀))^decay*‖block η m 1 t S c C D hC hD E rows W (fun _=>logAnnulus) K K₀ H₀ A₀ B₀‖≤ ‖scalar C D hC E K A₀ B₀‖*Cbound* ∑L∈divisorPool (Finset.univ:Finset (columns C D hD.1 S)) (fun b=>Ideal.span {element C D hD.1 S b}), ‖(UniqueFactorizationMonoid.moebius L:ℂ)‖*(B₁ L*B₂ L) by
                  obtain ⟨Cbound,hCbound,hbound⟩:=OAI.SevenEighths.CenteredMomentFirstChildBound.whole_kernel_first_child_bound.{0,0} W (fun _=>logAnnulus) (fun _=>Real.log 4) (fun _=>Real.log_nonneg (by norm_num)) (fun _ _ hn=>OAI.SevenEighths.CenteredMomentSecondIdealBlockBound.logAnnulus_enclosure _ hn) decay J₁ J₂
                  refine ⟨Cbound,hCbound,?_⟩
                  intro η m t S c C D hC hD hCD E rows hrows K K₀ H₀ A₀ B₀ hK hK₀ hH₀ hA₀ hB₀
                  dsimp only
                  intro hV₀ hV₁ U H hH hU hmajor B₁ B₂ hB₁ hB₂ hleft hright
                  rw [block_eq_whole η m 1 t S c C D hC hD hCD E rows hrows W (fun _=>logAnnulus) K K₀ H₀ A₀ B₀ hK hK₀ hH₀ hA₀ hB₀,
                    norm_mul]
                  convert mul_le_mul_of_nonneg_left (hbound (K₀*H₀/(A₀*B₀)) (div_pos (mul_pos hK₀ hH₀) (mul_pos hA₀ hB₀))
                        rows Finset.univ Finset.univ _ _
                        _ _
                        (element_primary C C hC.1 S) (element_primary C D hD.1 S)
                        _ _
                        _ _
                        _
                        (OAI.ActualEisensteinCubic.finiteSexticRow_mul _ _ _) (QuadraticInitialBound.finiteSexticRow_norm_le_one _ _ _ _)
                        (fun h=>star (OAI.ActualEisensteinCubic.finiteSexticRow (activePrime C D) (activeGood C D hC) (OAI.SevenEighths.CenteredMomentCanonicalFirst.activeExponent C D) h))
                        _
                        _
                        _
                        _
                        (fun h _=>by rw [norm_star];exact QuadraticInitialBound.finiteSexticRow_norm_le_one _ _ _ _)
                        hV₀ hV₁ U H hH hU hmajor B₁ B₂ hB₁ hB₂ hleft hright) (norm_nonneg (scalar C D hC E K A₀ B₀)) using 1 <;> ring
              refine ⟨Cb,hCb,?_⟩
              intro ι inst η s t C D hC hD hCD E rows hrows K K₀ H₀ A₀ B₀ hK hK₀ hH₀ hA₀ hB₀
                U H hH hU hmajor E₁ E₂ hE₁ hE₂ hleft hright
              apply hbound η _ t s.columns s.beta C D hC hD hCD E rows hrows
                K K₀ H₀ A₀ B₀ hK hK₀ hH₀ hA₀ hB₀
                (fun _ _=>logAnnulus_norm _) (fun _ _=>logAnnulus_norm _) U H hH hU hmajor
                _ _
                (fun L _=>windowBudget_nonneg _ _ _) (fun L _=>windowBudget_nonneg _ _ _)
              · intro L hL χ θ
                exact (fixedPair η C D hC E χ χ).left_window_energy s t θ A₀ hA₀ L U H hH hU J₁ (E₁ L)
                  (hE₁ L hL) (hleft L hL χ)
              · intro L hL χ θ
                exact (fixedPair η C D hC E χ χ).right_window_energy hD hCD s t θ B₀ hB₀ L U H hH hU J₂ (E₂ L)
                  (hE₂ L hL) (hright L hL χ)
          refine ⟨Cb,hCb,?_⟩
          intro ι inst η s t C D hC hD hCD E rows K hK n E₁ E₂ hE₁ hE₂ hleft hright
          rw [OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicRows.block_activeRows η (fixedBadMask*idealGenerator s.R) 1 t s.columns s.beta
            C D hC hD E rows W K n]
          exact hbound η s t C D hC hD hCD E (OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicRows.activeRows rows n)
            (OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicRows.activeRows_nonzero rows n) K _ _
            _ _ hK
            (dyadicScale_pos _) (dyadicScale_pos _) (dyadicScale_pos _) (dyadicScale_pos _)
            CenteredMomentFirstAnnularMajorant.profile _ (dyadicScale_pos _) (fun _=>CenteredMomentFirstAnnularMajorant.profile_nonneg _)
            (fun h hh=>by
              have hn:=OAI.SevenEighths.CenteredMomentFirstPhysicalDyadicRows.activeRows_norm rows n h hh
              have hm:=CenteredMomentFirstAnnularMajorant.scaled_majorant
                (dyadicScale (n 1)) (normValue h) (dyadicScale_pos _) hn.2.1.le hn.2.2.le
              simpa only [normValue_eq_embedding] using hm.ge)
            E₁ E₂ hE₁ hE₂ hleft hright
      refine ⟨Cb,hCb,?_⟩
      intro ι inst η s t C D hC hD hCD E rows K hK n Hsource hβ E₁ E₂ hE₁ hE₂ hleft hright
      let live (L : Ideal O) : Prop := (L.absNorm:ℝ)≤Hsource/D.absNorm
      let U := CenteredMomentFirstAnnularMajorant.profile
      let H := dyadicScale (n 1)
      let active (L : Ideal O) : Prop := live L ∧ (UniqueFactorizationMonoid.moebius L:ℂ)≠0
      let F₁ (L : Ideal O) := if active L then E₁/(L.absNorm:ℝ) else coarse s C hC L U H
      let F₂ (L : Ideal O) := if active L then E₂/(L.absNorm:ℝ) else if live L then coarse s D hD L U H else 0
      have hF₁ (L : Ideal O) : 0≤F₁ L := by
        dsimp only [F₁]; split_ifs
        · positivity
        · exact coarse_nonneg _ _ _ _ _ _
      have hF₂ (L : Ideal O) : 0≤F₂ L := by
        dsimp only [F₂]; split_ifs
        · positivity
        · exact coarse_nonneg _ _ _ _ _ _
        · exact le_rfl
      have hh:=hbound η s t C D hC hD hCD E rows K hK n F₁ F₂
        (fun L _=>hF₁ L) (fun L _=>hF₂ L)
        (by
          intro L hL χ v
          by_cases hl:active L
          · simpa only [F₁,ite_eq_left hl] using hleft L hL hl.1 (CenteredMomentWholeDivisorShell.squarefree_of_moebius_ne_zero L hl.2) χ v
          · apply (commonEnergy_coarse s C hC L U H (dyadicScale_pos _) _ v).trans
            rw [show F₁ L=coarse s C hC L U H from ite_eq_right hl]
            exact le_mul_of_one_le_right (coarse_nonneg _ _ _ _ _ _)
              (one_le_pow₀ (by simp)))
        (by
          intro L hL χ v
          by_cases hl:active L
          · simpa only [F₂,ite_eq_left hl] using hright L hL hl.1 (CenteredMomentWholeDivisorShell.squarefree_of_moebius_ne_zero L hl.2) χ v
          · by_cases hc:live L
            · apply (commonEnergy_coarse s D hD L U H (dyadicScale_pos _) _ v).trans
              simp only [F₂,ite_eq_right hl,ite_eq_left hc]
              exact le_mul_of_one_le_right (coarse_nonneg _ _ _ _ _ _) (one_le_pow₀ (by simp))
            · rw [commonEnergy_zero s D hD Hsource hβ L (lt_of_not_ge hc)]
              simp only [F₂,ite_eq_right hl,ite_eq_right hc,Complex.zero_re,zero_mul,le_refl])
      let Ds:=divisorPool Finset.univ
        (fun b=>Ideal.span {element C D hD.1 s.columns b})
      exact hh.trans_eq (by rw [show ∑L∈Ds,‖(UniqueFactorizationMonoid.moebius L:ℂ)‖* (windowBudget J₁ t (F₁ L)*windowBudget J₂ t (F₂ L)) = (∑L∈Ds.filter live,‖(UniqueFactorizationMonoid.moebius L:ℂ)‖/(L.absNorm:ℝ))* (windowBudget J₁ t E₁*windowBudget J₂ t E₂) by
          rw [Finset.sum_mul,Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro L hL
          by_cases hμ:(UniqueFactorizationMonoid.moebius L:ℂ)=0
          · simp only [hμ,norm_zero,zero_mul,zero_div,ite_self]
          · by_cases hl:live L
            · simp only [F₁,F₂,ite_eq_left (show active L from ⟨hl,hμ⟩),live,ite_eq_left hl]
              rw [CenteredMomentSecondHarmonicBudget.paired_divisor J₁ J₂ t E₁ E₂ _ (Nat.cast_nonneg _)]
              ring
            · simp only [F₂,ite_eq_right (show ¬active L from fun hh=>hl hh.1),live,ite_eq_right hl,windowBudget,Real.sqrt_zero,zero_mul,mul_zero]]; ring)
  obtain ⟨Cm,hCm,hmass⟩:=show ∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in atTop,1<Z ∧ ∀(Ds : Finset (Ideal O))(D : Ideal O)(H : ℝ),H/(D.absNorm:ℝ)≤Z^B → ∑L∈Ds.filter (fun L=>(L.absNorm:ℝ)≤H/(D.absNorm:ℝ)), ‖(UniqueFactorizationMonoid.moebius L:ℂ)‖/(L.absNorm:ℝ) ≤C*Z^δ by
      obtain ⟨C,hC,hbound⟩:=CenteredMomentMobiusHarmonicMass.full_mass_subpower B δ hB hδ
      refine ⟨C,hC,?_⟩
      filter_upwards [hbound] with Z hz
      grind
  refine ⟨(Cb+1)*Cm,mul_pos (by linarith) hCm,?_⟩
  filter_upwards [hmass] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro ι inst η s t C D hC hD hCD E rows K hK n Hsource hβ hcap E₁ E₂ hE₁ hE₂ hleft hright
  have hm:=hZ.2 (divisorPool Finset.univ
    (fun b=>Ideal.span {element C D hD.1 s.columns b})) D Hsource hcap
  have hW : 0≤windowBudget J₁ t E₁*windowBudget J₂ t E₂ :=
    mul_nonneg (windowBudget_nonneg _ _ _) (windowBudget_nonneg _ _ _)
  have hz : 0≤Z^δ := Real.rpow_nonneg ((zero_lt_one.trans hZ.1).le) _
  calc
    _ ≤ _ := hbound η s t C D hC hD hCD E rows K hK n Hsource hβ E₁ E₂ hE₁ hE₂ hleft hright
    _ ≤ ‖scalar C D hC E K (dyadicScale (n 2)) (dyadicScale (n 3))‖*Cb*(Cm*Z^δ)*
        (windowBudget J₁ t E₁*windowBudget J₂ t E₂) := by
      gcongr
    _ ≤ _ := by
      have hc : Cb≤Cb+1 := by linarith
      calc
        _ = ‖scalar C D hC E K (dyadicScale (n 2)) (dyadicScale (n 3))‖*Cb*Cm*Z^δ*
          (windowBudget J₁ t E₁*windowBudget J₂ t E₂) := by ring
        _ ≤ ‖scalar C D hC E K (dyadicScale (n 2)) (dyadicScale (n 3))‖*(Cb+1)*Cm*Z^δ*
          (windowBudget J₁ t E₁*windowBudget J₂ t E₂) := by gcongr
        _ = _ := by ring
