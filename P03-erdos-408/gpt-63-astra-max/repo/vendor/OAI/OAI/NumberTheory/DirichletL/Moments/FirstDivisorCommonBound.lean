module

public import OAI.NumberTheory.DirichletL.Moments.SecondDivisorSupport
public import OAI.NumberTheory.DirichletL.Moments.SecondOriginalChildren
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalAnnularCommonBound

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstDivisorSupport
open scoped Classical SchwartzMap
open Filter HeckeFamily CanonicalQuadraticSieve CenteredMomentFirstPhysicalSource
open CenteredMomentFirstAmplificationChoice CenteredMomentSourceRow CenteredMomentFirstSectors
open CenteredMomentGaussEnergy CenteredMomentSecondDivisorSupport CenteredMomentHeckeColumnWindow
variable {ι : Type*} [Fintype ι]

section
variable (s : OriginalData ι) (D : EisIdeal) (hD : Supported D) (H : ℝ)
  (hβ : ∀I,s.beta I≠0→𝒩 I≤H) (L : EisIdeal) (hL : H/𝒩 D<L.absNorm)
  (τ : Character) (t : ℝ)
include hβ hL

lemma common_coefficient_zero (I : supportedColumns <| residualPool D hD.1 s.columns) :
    (if IsCoprime D (I:EisIdeal) ∧ L∣(I:EisIdeal) then s.beta <| D*I else 0)*heightCoeff τ t I=0 := by
  split_ifs with hi
  · have hz : s.beta (D*I)=0 := by
      by_contra hn
      exact not_le_of_gt hL <| live_right_divisor_norm D I L hD.1
        (Finset.mem_filter.mp I.property).2.1 s.beta H hβ hn hi.2
    rw [hz,zero_mul]
  simp

theorem commonEnergy_zero (W : 𝒮ℂ) (K : ℝ) :
    commonEnergy s D hD τ t L W K=0 := by
  unfold commonEnergy gaussEnergy gaussPolynomial
  simp only [common_coefficient_zero s D hD H hβ L hL τ t,zero_mul,
    Finset.sum_const_zero,norm_zero,zero_pow (by decide : 2≠0),Complex.ofReal_zero,tsum_zero]

end

theorem supported_harmonic_mass (B δ : ℝ) (hB : 0≤B) (hδ : 0<δ) :
    ∃C : ℝ,0<C ∧ ∀ᶠZ : ℝ in atTop,1<Z ∧
      ∀(Ds : EisIdeals)(D : EisIdeal)(H : ℝ),H/𝒩 D≤Z^B →
      (∑L∈Ds.filter fun L=>𝒩 L≤H/𝒩 D,
        ‖(UniqueFactorizationMonoid.moebius L:ℂ)‖/𝒩 L)≤C*Z^δ := by
  obtain ⟨C,hC,hbound⟩:=CenteredMomentMobiusHarmonicMass.full_mass_subpower B δ hB hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with Z hz
  refine ⟨hz.1,?_⟩
  grind

end OAI.SevenEighths.CenteredMomentFirstDivisorSupport

namespace OAI.SevenEighths.CenteredMomentFirstDivisorCommonBound
open scoped Classical SchwartzMap
open Filter HeckeFamily CanonicalQuadraticSieve ConcreteTraceCRT CompletedGauss
open ConcretePrimeRowBridge CenteredMomentFirstPhysicalSource
open CenteredMomentFirstAmplificationChoice CenteredMomentSourceRow CenteredMomentFirstSectors
open CenteredMomentGaussEnergy CenteredMomentFirstDivisorSupport CenteredMomentCanonicalFirst
open RayFourExpansion CenteredMomentSecondWindowBudget CenteredMomentSectorLocalization
open CenteredMomentLogDyadic CenteredMomentMobiusRegroup CenteredMomentSecondHeightFamily
open CenteredMomentFirstPhysicalAnnularCommonBound

section
variable {α : Type*} (S : Finset α) (a : α→Eis) (ha : ∀i,Supported ⟮a i⟯)

section
variable (b : α→ℝ) (hb : ∀i∈S,0≤b i) (W : 𝒮ℂ) (K : ℝ)

def pairMajorant : ℝ :=
  ∑i∈S,∑j∈S,b i*b j*‖∑'z:Eis,gaussRow (a i) (ha i) z*star (gaussRow (a j) (ha j) z)*
    W (‖eisEmbedding z‖^2/K)‖

include hb in
lemma pairMajorant_nonneg : 0≤pairMajorant S a ha b W K :=
  Finset.sum_nonneg fun i hi=>Finset.sum_nonneg fun j hj=>
    mul_nonneg (mul_nonneg (hb i hi) <| hb j hj) <| norm_nonneg _

end

lemma gaussEnergy_pair_bound (c : α→ℂ) (b : α→ℝ)
    (hc : ∀i∈S,‖c i‖≤b i) (W : 𝒮ℂ) (K : ℝ) (hK : 0<K) :
    (gaussEnergy S a ha c W K).re≤pairMajorant S a ha b W K := by
  apply Complex.re_le_norm _ |>.trans
  rw [gaussEnergy_expand S a ha c W K hK]
  apply norm_sum_le _ _ |>.trans
  apply Finset.sum_le_sum
  intro i hi
  apply norm_sum_le _ _ |>.trans
  apply Finset.sum_le_sum
  intro j hj
  simp only [norm_mul,norm_star]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hc i hi) (hc j hj) (norm_nonneg _) <| norm_nonneg _ |>.trans <| hc i hi)
    <| norm_nonneg _

end
variable {ι : Type*} [Fintype ι]

section
variable (s : OriginalData ι) (C : EisIdeal) (hC : Supported C) (L : EisIdeal) (W : 𝒮ℂ) (K : ℝ)

def coarse : ℝ :=
  pairMajorant Finset.univ (sourceGenerator <| residualPool C hC.1 s.columns)
    (sourceGenerator_supported _) (fun I:supportedColumns <| residualPool C hC.1 s.columns=>
      ‖if IsCoprime C (I:EisIdeal) ∧ L∣(I:EisIdeal) then s.beta <| C*I else 0‖) W K

lemma coarse_nonneg : 0≤coarse s C hC L W K :=
  pairMajorant_nonneg _ _ _ _ (fun _ _=>norm_nonneg _) _ _

lemma commonEnergy_coarse (hK : 0<K) (τ : Character) (v : ℝ) :
    (commonEnergy s C hC τ v L W K).re≤coarse s C hC L W K := by
  apply gaussEnergy_pair_bound _ _ _ _ _ _ W K hK
  intro I hI
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    <| CenteredMomentSourceSecondZeroEnergy.heightCoeff_norm_le_one τ v I
      (Finset.mem_filter.mp I.property).2.1

end
universe u

variable (W : 𝒮ℂ) (decay J₁ J₂ : ℕ)

theorem actual_supported_annular_block :
    ∃ Cbound : ℝ, 0≤Cbound ∧ ∀ {ι : Type u} [Fintype ι],
    ∀ (η : Character) (s : OriginalData ι) (t : ℝ)
      (C D : EisIdeal) (hC : Supported C) (hD : Supported D),
    primeSupport C=primeSupport D → ∀ (E : Finset <| CommonIndex C D)
      (rows : Finset Eis) (K : ℝ), 0<K → ∀ n : Fin 4→ℤ,
    ∀ Hsource : ℝ,(∀I,s.beta I≠0→𝒩 I≤Hsource) →
    ∀ E₁ E₂ : ℝ,0≤E₁ → 0≤E₂ →
    (∀ L∈divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns))
      (⟮element C D hD.1 s.columns ·⟯), 𝒩 L≤Hsource/𝒩 D → Squarefree L → ∀ χ : RayCharacter, ∀ v : ℝ,
      (commonEnergy s C hC (fixedPair η C D hC E χ χ).left v L
        CenteredMomentFirstAnnularMajorant.profile <| dyadicScale <| n 1).re ≤ E₁/𝒩 L*(1+‖v‖)^(2*J₁)) →
    (∀ L∈divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns))
      (⟮element C D hD.1 s.columns ·⟯), 𝒩 L≤Hsource/𝒩 D → Squarefree L → ∀ χ : RayCharacter, ∀ v : ℝ,
      (commonEnergy s D hD (fixedPair η C D hC E χ χ).right v L
        CenteredMomentFirstAnnularMajorant.profile <| dyadicScale <| n 1).re ≤ E₂/𝒩 L*(1+‖v‖)^(2*J₂)) →
    (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))^decay *
      ‖block η (fixedBadMask*idealGenerator s.R) 1 t s.columns s.beta C D hC hD E rows W
        (fun _=>logAnnulus) K (dyadicScale <| n 0) (dyadicScale <| n 1)
          (dyadicScale <| n 2) <| dyadicScale <| n 3‖ ≤
      ‖scalar C D hC E K (dyadicScale <| n 2) <| dyadicScale <| n 3‖*Cbound*
        (∑ L∈(divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns))
          (⟮element C D hD.1 s.columns ·⟯)).filter
            fun L=>𝒩 L≤Hsource/𝒩 D,
          ‖(UniqueFactorizationMonoid.moebius L:ℂ)‖/𝒩 L)*
            (windowBudget J₁ t E₁*windowBudget J₂ t E₂) := by
  obtain ⟨Cb,hCb,hbound⟩:=actual_annular_block_from_common_energy W decay J₁ J₂
  refine ⟨Cb,hCb,?_⟩
  intro ι inst η s t C D hC hD hCD E rows K hK n Hsource hβ E₁ E₂ hE₁ hE₂ hleft hright
  let live (L : EisIdeal) : Prop := 𝒩 L≤Hsource/𝒩 D
  let U := CenteredMomentFirstAnnularMajorant.profile
  let H := dyadicScale <| n 1
  let active (L : EisIdeal) : Prop := live L ∧ (UniqueFactorizationMonoid.moebius L:ℂ)≠0
  let F₁ (L : EisIdeal) := if active L then E₁/𝒩 L else coarse s C hC L U H
  let F₂ (L : EisIdeal) := if active L then E₂/𝒩 L else if live L then coarse s D hD L U H else 0
  have hF₁ (L : EisIdeal) : 0≤F₁ L := by
    dsimp only [F₁]; split_ifs
    · positivity
    · apply coarse_nonneg
  have hF₂ (L : EisIdeal) : 0≤F₂ L := by
    dsimp only [F₂]; split_ifs
    · positivity
    · apply coarse_nonneg
    · exact le_rfl
  have hh:=hbound η s t C D hC hD hCD E rows K hK n F₁ F₂
    (fun L _=>hF₁ L) (fun L _=>hF₂ L)
    (by
      intro L hL χ v
      by_cases hl:active L
      · simpa only [F₁,ite_eq_left hl] using hleft L hL hl.1 (CenteredMomentWholeDivisorShell.squarefree_of_moebius_ne_zero L hl.2) χ v
      · apply commonEnergy_coarse s C hC L U H (dyadicScale_pos _) _ v |>.trans
        rw [show F₁ L=coarse s C hC L U H from ite_eq_right hl]
        exact le_mul_of_one_le_right (coarse_nonneg _ _ _ _ _ _)
          <| one_le_pow₀ <| by linarith [norm_nonneg v])
    (by
      intro L hL χ v
      by_cases hl:active L
      · simpa only [F₂,ite_eq_left hl] using hright L hL hl.1 (CenteredMomentWholeDivisorShell.squarefree_of_moebius_ne_zero L hl.2) χ v
      · by_cases hc:live L
        · apply commonEnergy_coarse s D hD L U H (dyadicScale_pos _) _ v |>.trans
          simp only [F₂,ite_eq_right hl,ite_eq_left hc]
          exact le_mul_of_one_le_right (coarse_nonneg _ _ _ _ _ _) <| one_le_pow₀ <| by linarith [norm_nonneg v]
        · rw [commonEnergy_zero s D hD Hsource hβ L <| lt_of_not_ge hc]
          simp only [F₂,ite_eq_right hl,ite_eq_right hc,Complex.zero_re,zero_mul,le_refl])
  let Ds:=divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns))
    (⟮element C D hD.1 s.columns ·⟯)
  have he : (∑L∈Ds,‖(UniqueFactorizationMonoid.moebius L:ℂ)‖*
      (windowBudget J₁ t (F₁ L)*windowBudget J₂ t (F₂ L))) =
      (∑L∈Ds.filter live,‖(UniqueFactorizationMonoid.moebius L:ℂ)‖/𝒩 L)*
        (windowBudget J₁ t E₁*windowBudget J₂ t E₂) := by
    rw [Finset.sum_mul,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro L hL
    by_cases hμ:(UniqueFactorizationMonoid.moebius L:ℂ)=0
    · simp [*]
    · by_cases hl:live L
      · have ha:active L:=⟨hl,hμ⟩
        simp only [F₁,F₂,ite_eq_left ha,live,ite_eq_left hl]
        rw [CenteredMomentSecondHarmonicBudget.paired_divisor J₁ J₂ t E₁ E₂ _ <| Nat.cast_nonneg _]
        ring
      · have ha:¬active L:=fun hh=>hl hh.1
        simp only [F₂,ite_eq_right ha,live,ite_eq_right hl,windowBudget,Real.sqrt_zero,zero_mul,mul_zero]
  exact hh.trans_eq <| by rw [he]; ring

theorem actual_supported_annular_harmonic (B δ : ℝ) (hB : 0≤B) (hδ : 0<δ) :
    ∃ Cbound : ℝ, 0<Cbound ∧ ∀ᶠZ : ℝ in atTop,1<Z ∧ ∀ {ι : Type u} [Fintype ι],
    ∀ (η : Character) (s : OriginalData ι) (t : ℝ)
      (C D : EisIdeal) (hC : Supported C) (hD : Supported D),
    primeSupport C=primeSupport D → ∀ (E : Finset <| CommonIndex C D)
      (rows : Finset Eis) (K : ℝ), 0<K → ∀ n : Fin 4→ℤ,
    ∀ Hsource : ℝ,(∀I,s.beta I≠0→𝒩 I≤Hsource) →
    Hsource/𝒩 D≤Z^B → ∀ E₁ E₂ : ℝ,0≤E₁ → 0≤E₂ →
    (∀ L∈divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns))
      (⟮element C D hD.1 s.columns ·⟯), 𝒩 L≤Hsource/𝒩 D → Squarefree L → ∀ χ : RayCharacter, ∀ v : ℝ,
      (commonEnergy s C hC (fixedPair η C D hC E χ χ).left v L
        CenteredMomentFirstAnnularMajorant.profile <| dyadicScale <| n 1).re ≤ (E₁/𝒩 L)*(1+‖v‖)^(2*J₁)) →
    (∀ L∈divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns))
      (⟮element C D hD.1 s.columns ·⟯), 𝒩 L≤Hsource/𝒩 D → Squarefree L → ∀ χ : RayCharacter, ∀ v : ℝ,
      (commonEnergy s D hD (fixedPair η C D hC E χ χ).right v L
        CenteredMomentFirstAnnularMajorant.profile <| dyadicScale <| n 1).re ≤ (E₂/𝒩 L)*(1+‖v‖)^(2*J₂)) →
    (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))^decay *
      ‖block η (fixedBadMask*idealGenerator s.R) 1 t s.columns s.beta C D hC hD E rows W
        (fun _=>logAnnulus) K (dyadicScale <| n 0) (dyadicScale <| n 1)
          (dyadicScale <| n 2) <| dyadicScale <| n 3‖ ≤
      ‖scalar C D hC E K (dyadicScale <| n 2) <| dyadicScale <| n 3‖*Cbound*Z^δ*
        (windowBudget J₁ t E₁*windowBudget J₂ t E₂) := by
  obtain ⟨Cb,hCb,hbound⟩:=actual_supported_annular_block W decay J₁ J₂
  obtain ⟨Cm,hCm,hmass⟩:=supported_harmonic_mass B δ hB hδ
  refine ⟨(Cb+1)*Cm,mul_pos (by linarith) hCm,?_⟩
  filter_upwards [hmass] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro ι inst η s t C D hC hD hCD E rows K hK n Hsource hβ hcap E₁ E₂ hE₁ hE₂ hleft hright
  have hh:=hbound η s t C D hC hD hCD E rows K hK n Hsource hβ E₁ E₂ hE₁ hE₂ hleft hright
  have hm:=hZ.2 (divisorPool (Finset.univ : Finset (columns C D hD.1 s.columns))
    (⟮element C D hD.1 s.columns ·⟯)) D Hsource hcap
  have hW : 0≤windowBudget J₁ t E₁*windowBudget J₂ t E₂ :=
    mul_nonneg (windowBudget_nonneg _ _ _) <| windowBudget_nonneg _ _ _
  have hz : 0≤Z^δ := Real.rpow_nonneg ((zero_lt_one.trans hZ.1).le) _
  calc
    _ ≤ ‖scalar C D hC E K (dyadicScale <| n 2) <| dyadicScale <| n 3‖*Cb*(Cm*Z^δ)*
        (windowBudget J₁ t E₁*windowBudget J₂ t E₂) :=
      le_trans hh <| by
      gcongr
    _ ≤ _ := by
      have hc : Cb≤Cb+1 := by linarith
      calc
        _ = ‖scalar C D hC E K (dyadicScale <| n 2) <| dyadicScale <| n 3‖*Cb*Cm*Z^δ*
          (windowBudget J₁ t E₁*windowBudget J₂ t E₂) := by ring
        _ ≤ ‖scalar C D hC E K (dyadicScale <| n 2) <| dyadicScale <| n 3‖*(Cb+1)*Cm*Z^δ*
          (windowBudget J₁ t E₁*windowBudget J₂ t E₂) := by gcongr
        _ = _ := by ring

end OAI.SevenEighths.CenteredMomentFirstDivisorCommonBound
