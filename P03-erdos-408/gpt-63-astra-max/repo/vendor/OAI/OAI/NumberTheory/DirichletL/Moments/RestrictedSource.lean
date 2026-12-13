module

public import OAI.NumberTheory.DirichletL.Moments.ExceptionalWholeWindow
public import OAI.NumberTheory.DirichletL.Moments.SecondSourcePoisson

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentRestrictedWindow
open scoped Classical SchwartzMap ContDiff
open MeasureTheory CanonicalQuadraticSieve CenteredMomentRowNorm CenteredMomentRestrictedEnergy
open CenteredMomentPlainWindowEnergy CenteredMomentHeckeColumnWindow
open CenteredMomentHeckeWindowEnergy HeckeFamily FourierBridge

variable {α : Type*} (keep : Eis → Prop)

section
variable (S : Finset α) (a : α → Eis) (ha : ∀ i,Supported ⟮a i⟯) (c : α → ℂ)
  (U : 𝒮ℂ) (K : ℝ) (hK : 0<K)
include ha hK

theorem restricted_hasSum_weighted :
    HasSum (fun z : Eis => ‖rowPolynomial S a c z‖^2*
      (if keep z then U (‖ConcreteTraceCRT.eisEmbedding z‖^2/K) |>.re else 0))
      <| restrictedEnergy keep S a c U K := by
  simpa only [mul_ite,mul_zero,restrictedEnergy] using
    restricted_summable keep S a ha c U K hK |>.hasSum

theorem finite_weighted_le_restricted
    (hU : ∀ z : Eis,0≤(U <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) (rows : Finset Eis) :
    (∑ z∈rows,‖rowPolynomial S a c z‖^2*
      (if keep z then U (‖ConcreteTraceCRT.eisEmbedding z‖^2/K) |>.re else 0))≤
      restrictedEnergy keep S a c U K := by
  apply sum_le_hasSum rows _ <| restricted_hasSum_weighted keep S a ha c U K hK
  intro z hz
  apply mul_nonneg <| sq_nonneg _
  split_ifs
  · exact hU z
  · exact le_rfl

end

variable (V : ℝ → ℂ) (hVc : HasCompactSupport V) (hVs : ContDiff ℝ ∞ V) (J : ℕ) (S : Finset α)
  (a : α → Eis) (ha : ∀ i,Supported ⟮a i⟯) (β : α → ℂ) (τ : Character) (t θ X : ℝ)
  (hX : 0<X) (U : 𝒮ℂ) (K : ℝ) (hK : 0<K)
  (hU : ∀ z : Eis,0≤(U <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) (E : ℝ) (hE : 0≤E)
include ha hX hK hU hE

theorem restricted_window_energy_from_shifted
    (henergy : ∀ w : ℝ,restrictedEnergy keep S a
      (fun i => β i*heightCoeff τ (t+2*Real.pi*(w-θ)) ⟮a i⟯) U K≤E*(1+‖w‖)^(2*J)) :
    restrictedEnergy keep S a (fun i => β i*heightCoeff τ t ⟮a i⟯*
      CenteredMomentSmooth.columnPhase V (Real.log <| 𝒩 ⟮a i⟯/X) θ) U K≤
      E*(∫ w : ℝ,(1+‖w‖)^J*‖columnDensity V hVc hVs w‖)^2 := by
  let u := fun z : Eis => if keep z then U (‖ConcreteTraceCRT.eisEmbedding z‖^2/K) |>.re else 0
  have hu (z : Eis) : 0≤u z := by dsimp only [u];split_ifs;exact hU z;exact le_rfl
  let c := fun i => β i*heightCoeff τ t ⟮a i⟯*
    CenteredMomentSmooth.columnPhase V (Real.log <| 𝒩 ⟮a i⟯/X) θ
  have hnorm (z : Eis) (x : ℂ) : ‖(Real.sqrt <| u z:ℂ)*x‖^2=u z*‖x‖^2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg <| Real.sqrt_nonneg _,mul_pow,
      Real.sq_sqrt <| hu z]
  have hfin (rows : Finset Eis) : (∑ z∈rows,‖rowPolynomial S a c z‖^2*u z)≤
      E*(∫ w : ℝ,(1+‖w‖)^J*‖columnDensity V hVc hVs w‖)^2 := by
    let φ := fun z : rows => fun w : ℝ => (Real.sqrt <| u z:ℂ)*
      (logPhase (θ-w) (Real.log X)*rowPolynomial S a
        (fun i => β i*heightCoeff τ (t+2*Real.pi*(w-θ)) ⟮a i⟯) z)
    have hi (z : rows) : Integrable fun w => columnDensity V hVc hVs w*φ z w := by
      convert (plain_column_integrable S a ha β τ t θ X hX V hVc hVs z |>.const_mul (Real.sqrt <| u z:ℂ)) using 1
      funext w
      dsimp only [φ]
      ring
    have hb (w : ℝ) : (∑ z : rows,‖φ z w‖^2)≤E*((1+‖w‖)^J)^2 := by
      simp only [φ]
      simp_rw [hnorm]
      simp only [norm_mul,logPhase_norm,one_mul,← pow_mul]
      rw [Finset.sum_coe_sort rows fun z => u z*‖rowPolynomial S a
        (fun i => β i*heightCoeff τ (t+2*Real.pi*(w-θ)) ⟮a i⟯) z‖^2]
      have hbound :=
        finite_weighted_le_restricted keep S a ha _ U K hK hU rows |>.trans <| henergy w
      rw [Nat.mul_comm 2 J] at hbound
      exact le_of_eq_of_le (by
          apply Finset.sum_congr rfl
          intro z hz
          exact mul_comm _ _)
        hbound
    have hh := finite_weighted_integral_energy (columnDensity V hVc hVs) φ
      (fun w => (1+‖w‖)^J) (by intro w;positivity) E hE (columnDensity_moments V hVc hVs J) hi hb
    have he (z : rows) : (∫ w : ℝ,columnDensity V hVc hVs w*φ z w)=
        (Real.sqrt <| u z:ℂ)*rowPolynomial S a c z := by
      rw [show rowPolynomial S a c z=_ from plain_column_integral S a ha β τ t θ X hX V hVc hVs z,
        ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with w
      dsimp only [φ]
      ring
    simp only [he,hnorm] at hh
    rw [Finset.sum_coe_sort rows fun z => u z*‖rowPolynomial S a c z‖^2] at hh
    exact le_of_eq_of_le (by
        apply Finset.sum_congr rfl
        intro z hz
        exact mul_comm _ _)
      hh
  rw [← restricted_hasSum_weighted keep S a ha c U K hK |>.tsum_eq]
  exact Real.tsum_le_of_sum_le (fun z => mul_nonneg (sq_nonneg _) <| hu z) hfin

theorem restricted_window_energy_from_height
    (henergy : ∀ v : ℝ,restrictedEnergy keep S a
      (fun i => β i*heightCoeff τ v ⟮a i⟯) U K≤E*(1+‖v‖)^(2*J)) :
    restrictedEnergy keep S a (fun i => β i*heightCoeff τ t ⟮a i⟯*
      CenteredMomentSmooth.columnPhase V (Real.log <| 𝒩 ⟮a i⟯/X) θ) U K≤
      E*heightCost t θ^(2*J)*(∫ w : ℝ,(1+‖w‖)^J*‖columnDensity V hVc hVs w‖)^2 := by
  apply restricted_window_energy_from_shifted keep V hVc hVs J S a ha β τ t θ X hX U K hK hU
    (E*heightCost t θ^(2*J)) <| mul_nonneg hE <| pow_nonneg (heightCost_pos t θ).le _
  intro w
  exact le_trans
    (henergy _)
    <| le_of_le_of_eq
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (norm_height_shift t θ w) _) hE)
      <| by rw [mul_pow,mul_assoc]

end OAI.SevenEighths.CenteredMomentRestrictedWindow

namespace OAI.SevenEighths.CenteredMomentRestrictedDomain
open scoped Classical SchwartzMap
open CenteredMomentSourceLiveColumn CenteredMomentSourceMass CenteredMomentAddedZeroUniform
open CenteredMomentCommonAllocationSum CenteredMomentFirstSectors CenteredMomentSourceRow
open CanonicalQuadraticSieve CenteredMomentRowNorm CenteredMomentRestrictedEnergy
open CenteredMomentLiveDomain

theorem source_rowPolynomial (S : EisIdeals) (c : EisIdeal → ℂ) (z : Eis) :
    rowPolynomial Finset.univ (sourceGenerator S)
      (fun I : supportedColumns S => c I) z=
      ∑ I∈supportedColumns S,c I*CanonicalRowCompletion.idealRowHom z I := by
  unfold rowPolynomial
  rw [← Finset.sum_coe_sort (supportedColumns S) fun I => c I*CanonicalRowCompletion.idealRowHom z I]
  apply Finset.sum_congr rfl
  intro I hI
  rw [sourceGenerator,primary_span_supported I (Finset.mem_filter.mp I.property).2]

variable {ι : Type*} [Fintype ι]

local instance : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

variable (S : (ι ⊕ Fin 2) → EisIdeals) (hS : ∀ i,∀ I∈S i,I≠0)
  (hp : ∀ i,∀ I∈S <| Sum.inl i,Prime I) (B : Tuple ι) (hB : ∀ i,B i≠0) (C R : EisIdeal)
  (hC : Supported C) (hlabel : B∈allocationLabels S C) (hprod : finiteTupleProduct B=C)
  (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ) (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ)
  (B₁ B₂ : EisIdeal) (f : EisIdeal → ℂ)
include hS hp hlabel hprod

theorem live_rowPolynomial (z : Eis) :
    let c := finiteColumnCoefficient (liveBox S B hB)
      <| liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂
    let Q := residualPool C hC.1 <| finiteColumns <| Fintype.piFinset S
    let T := finiteColumns <| liveBox S B hB
    rowPolynomial Finset.univ (sourceGenerator Q)
      (fun I : supportedColumns Q => c I*f I) z=
      rowPolynomial Finset.univ (sourceGenerator T)
        (fun I : supportedColumns T => c I*f I) z := by
  let c := finiteColumnCoefficient (liveBox S B hB)
    <| liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂
  let Q := residualPool C hC.1 <| finiteColumns <| Fintype.piFinset S
  let T := finiteColumns <| liveBox S B hB
  refine source_rowPolynomial Q (fun I => c I*f I) z |>.trans ?_
  refine Eq.trans ?_ (source_rowPolynomial T (fun I => c I*f I) z).symm
  simpa only [mul_assoc] using live_column_sum S hS hp B hB C R hC hlabel hprod ν Wslot P W₁ W₂
    X₁ X₂ Y₁ Y₂ B₁ B₂ fun I => f I*CanonicalRowCompletion.idealRowHom z I

theorem live_restrictedEnergy (keep : Eis → Prop) (W : 𝒮ℂ) (K : ℝ) :
    let c := finiteColumnCoefficient (liveBox S B hB)
      <| liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂
    let Q := residualPool C hC.1 <| finiteColumns <| Fintype.piFinset S
    let T := finiteColumns <| liveBox S B hB
    restrictedEnergy keep Finset.univ (sourceGenerator Q)
      (fun I : supportedColumns Q => c I*f I) W K=
      restrictedEnergy keep Finset.univ (sourceGenerator T)
        (fun I : supportedColumns T => c I*f I) W K := by
  dsimp only
  unfold restrictedEnergy
  apply tsum_congr
  intro z
  exact congrArg (fun x => if keep z then ‖x‖^2*(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re else 0)
    <| live_rowPolynomial S hS hp B hB C R hC hlabel hprod ν Wslot P W₁ W₂
      X₁ X₂ Y₁ Y₂ B₁ B₂ f z

end OAI.SevenEighths.CenteredMomentRestrictedDomain

namespace OAI.SevenEighths.CenteredMomentRestrictedSource
open scoped Classical SchwartzMap
open CanonicalQuadraticSieve CenteredMomentSourceRow CenteredMomentRowNorm
open CenteredMomentRestrictedEnergy CenteredMomentRestrictedWindow CenteredMomentRestrictedDomain
open CenteredMomentSourceLiveColumn CenteredMomentSourceProfileMass CenteredMomentSourceMass
open CenteredMomentCommonAllocationSum CenteredMomentFirstSectors CenteredMomentOriginalChildEnergy

theorem rowPolynomial_allocation {α γ : Type*} [Fintype γ]
    (S : Finset α) (a : α → Eis) (b : γ → ℂ) (d : γ → α → ℂ) (z : Eis) :
    rowPolynomial S a (∑ B,b B*d B ·) z=
      ∑ B,b B*rowPolynomial S a (d B) z := by
  simp only [rowPolynomial,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

def sourceRestrictedEnergy (keep : Eis → Prop) (Q : EisIdeals) (c f : EisIdeal → ℂ)
    (W : 𝒮ℂ) (K : ℝ) : ℝ :=
  restrictedEnergy keep Finset.univ (sourceGenerator Q)
    (fun I : supportedColumns Q => c I*f I) W K

theorem smoothed_restricted_allocation {α γ : Type*} [Fintype γ] (keep : Eis → Prop)
    (S : Finset α) (a : α → Eis) (ha : ∀ i,Supported ⟮a i⟯)
    (b : γ → ℂ) (d : γ → α → ℂ)
    (W : 𝒮ℂ) (K : ℝ) (hK : 0<K)
    (hW : ∀ z : Eis,0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) :
    (restrictedEnergy keep S a (∑ B,b B*d B ·) W K)≤
      (Fintype.card γ:ℝ)*∑ B,‖b B‖^2*restrictedEnergy keep S a (d B) W K := by
  let u := fun z : Eis => if keep z then W (‖ConcreteTraceCRT.eisEmbedding z‖^2/K) |>.re else 0
  have hu (z : Eis) : 0≤u z := by dsimp only [u];split_ifs;exact hW z;exact le_rfl
  have hs := restricted_hasSum_weighted keep S a ha (∑ B,b B*d B ·) W K hK
  rw [← hs.tsum_eq]
  apply Real.tsum_le_of_sum_le fun z => mul_nonneg (sq_nonneg _) <| hu z
  intro rows
  calc
    _ ≤ ∑ z∈rows,(Fintype.card γ:ℝ)*∑ B,‖b B‖^2*
        (‖rowPolynomial S a (d B) z‖^2*u z) := by
      apply Finset.sum_le_sum
      intro z hz
      have h := mul_le_mul_of_nonneg_right
        (CubicEisenstein.norm_sum_sq_le_card Finset.univ
          fun B => b B*rowPolynomial S a (d B) z) <| hu z
      rw [rowPolynomial_allocation]
      simpa only [Finset.card_univ,norm_mul,mul_pow,Finset.sum_mul,mul_assoc] using h
    _ = (Fintype.card γ:ℝ)*∑ B,‖b B‖^2*
        ∑ z∈rows,‖rowPolynomial S a (d B) z‖^2*u z := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ <| Nat.cast_nonneg _
      apply Finset.sum_le_sum
      intro B hB
      exact mul_le_mul_of_nonneg_left
        (finite_weighted_le_restricted keep S a ha (d B) W K hK hW rows) <| sq_nonneg _

variable {ι : Type*} [Fintype ι]

local instance : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

theorem original_restricted_child_energy (S : (ι ⊕ Fin 2) → EisIdeals)
    (hS : ∀ i,∀ I∈S i,I≠0) (hp : ∀ i,∀ I∈S <| Sum.inl i,Prime I)
    (C R s : EisIdeal) (hC : Supported C) (hsC : s∣C)
    (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal)
    (f : EisIdeal → ℂ) (keep : Eis → Prop) (W : 𝒮ℂ) (K : ℝ) (hK : 0<K)
    (hW : ∀ z : Eis,0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) :
    sourceRestrictedEnergy keep (residualPool C hC.1 <| finiteColumns <| Fintype.piFinset S)
      (fun I => if IsCoprime C I then finiteColumnCoefficient (Fintype.piFinset S)
        (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) <| C*I else 0) f W K≤
      (actualAllocations S C |>.card:ℝ)*∑ B : actualAllocations S C,
        ‖frozenCoefficient B C R ν Wslot P‖^2*
          sourceRestrictedEnergy keep
            (finiteColumns <| liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
            (finiteColumnCoefficient
              (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
              <| liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) f W K := by
  let Q := residualPool C hC.1 <| finiteColumns <| Fintype.piFinset S
  let b := fun B : actualAllocations S C => frozenCoefficient B C R ν Wslot P
  let d := fun (B : actualAllocations S C) (I : supportedColumns Q) =>
    finiteColumnCoefficient (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
      (liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) I*f I
  have he (I : supportedColumns Q) :
      (if IsCoprime C (I:EisIdeal) then finiteColumnCoefficient (Fintype.piFinset S)
        (profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s) <| C*I else 0)*f I=
      ∑ B,b B*d B I := by
    rw [original_source_punctured_column S hS hp C R s I hC.1
      (Finset.mem_filter.mp I.property).2.1 hsC ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂,Finset.sum_mul]
    simp only [b,d,mul_assoc]
  have h := smoothed_restricted_allocation keep Finset.univ (sourceGenerator Q) (sourceGenerator_supported Q) b d W K hK hW
  have he' := funext he
  change restrictedEnergy keep Finset.univ (sourceGenerator Q) _ W K≤_
  rw [he']
  apply h.trans_eq
  rw [Fintype.card_coe]
  apply congrArg ((actualAllocations S C |>.card:ℝ)*·)
  apply Finset.sum_congr rfl
  intro B hB
  exact congrArg (fun x : ℝ => ‖frozenCoefficient B C R ν Wslot P‖^2*x)
    <| live_restrictedEnergy S hS hp B
    (allocation_data S C B (Finset.mem_filter.mp B.property).1).1 C R hC
    (Finset.mem_filter.mp B.property).1 (Finset.mem_filter.mp B.property).2
    ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ f keep W K

end OAI.SevenEighths.CenteredMomentRestrictedSource
