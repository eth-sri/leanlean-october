module

public import OAI.NumberTheory.DirichletL.Moments.FirstAmplificationChoice
public import OAI.NumberTheory.DirichletL.Moments.CommonRadialData

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentAmplificationChildInput

open HeckeFamily ConcretePrimeRowBridge RayFourExpansion CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredMomentCommonProfile CenteredMomentSourceRectangle CenteredMomentSourceProfileMass CenteredMomentSourceMass CenteredMomentSourceLiveColumn CenteredMomentRemainingBox CenteredMomentAmplificationAllocationScale CenteredMomentHeckeColumnWindow CenteredMomentAmplificationErrorEnergy CenteredMomentAmplificationLiveMask CenteredMomentFirstAmplificationChoice CenteredMomentOriginalChildEnergy CenteredMomentFirstSectors CenteredMomentExtraction

local notation "O" => HeckeFamily.O

variable {ι : Type*} [Fintype ι]

local instance {κ : Type*} : DecidableEq κ := Classical.decEq _

section
variable (s : Input ι)

def original (R seed : Ideal O) : OriginalData ι where
  S := s.pools
  R := R
  s := seed
  nu := s.ν
  slot := s.W
  lengths := s.P
  W₁ := s.W₁
  W₂ := s.W₂
  X₁ := s.X₁
  X₂ := s.X₂
  Y₁ := s.Y₁
  Y₂ := s.Y₂
  B₁ := 1
  B₂ := 1

def volume  := s.X₁*s.X₂*∏i,s.P i

theorem volume_pos : 0<volume s :=
  mul_pos (mul_pos s.X₁_pos s.X₂_pos) (Finset.prod_pos (fun i _=>s.P_pos i))

end

section
variable (S : Finset (Ideal O))

theorem residual_ne (hS : ∀I∈S,I≠0)
    (B : Ideal O) (hB : B≠0) : ∀I∈residualPool B hB S,I≠0 := by
  intro I hI
  exact right_ne_zero_of_mul (hS _ ((mem_residualPool B hB S I).mp hI))

theorem residual_one (h : (1:Ideal O)≠0) :
    residualPool 1 h S=S := by
  ext I
  simp

theorem residual_coverage (W)
    (B : Ideal O) (hB : B≠0) (X Y) (h : PlainCoverage S W 1 X Y) :
    PlainCoverage (residualPool B hB S) W 1 (X/B.absNorm) (Y/B.absNorm) := by
  have he := plainCoverage_residualPool S W 1 B hB X Y h
  intro I hi
  apply he I
  simpa only [one_mul,map_mul,map_one,Nat.cast_mul,Nat.cast_one,mul_one,div_div_eq_mul_div,mul_comm] using hi

end

def child (s : Input ι) (C R : Ideal O) (B : actualAllocations s.pools C)
    (τ : Character) (t : ℝ) : Input (liveIndices B.val) where
  toData := {commonData s C R B with η:=τ,t:=t}
  plain₁ := residualPool (B.val (Sum.inr 0)) (alloc_ne s C B _) s.plain₁
  plain₂ := residualPool (B.val (Sum.inr 1)) (alloc_ne s C B _) s.plain₂
  plain₁_ne := residual_ne s.plain₁ s.plain₁_ne _ _
  plain₂_ne := residual_ne s.plain₂ s.plain₂_ne _ _
  coverage₁ := residual_coverage s.plain₁ s.W₁ _ _ _ _ s.coverage₁
  coverage₂ := residual_coverage s.plain₂ s.W₂ _ _ _ _ s.coverage₂
  ν_bound := fun i=>s.ν_bound i.val
  W_bound := fun i=>s.W_bound i.val
  lower := s.lower
  upper := s.upper
  lower_pos := s.lower_pos
  lower_le := fun i=>s.lower_le i.val
  upper_ge := fun i=>s.upper_ge i.val

theorem child_tuplePool (s : Input ι) (C R : Ideal O) (B : actualAllocations s.pools C)
    (τ) (t) :
    liveBox s.pools B (allocation_data s.pools C B (Finset.mem_filter.mp B.property).1).1 =
      Fintype.piFinset (child s C R B τ t).pools := by
  ext v
  simp only [liveBox,Fintype.mem_piFinset]
  constructor <;> intro h j
  all_goals
    cases j with
    | inl i =>
      simpa only [remainingSets,child,commonData,Input.pools,Sum.elim_inl, (Finset.mem_filter.mp i.property).2,
        residual_one] using h (Sum.inl i)
    | inr j =>
      fin_cases j
      · simpa [remainingSets,child,commonData,Input.pools] using h (Sum.inr 0)
      · simpa [remainingSets,child,commonData,Input.pools] using h (Sum.inr 1)

variable (s : Input ι)

theorem child_volume (Q : Ideal O) (hQ : Q≠0) (k : ℕ)
    (hslot : ∀i,∀I∈s.slots i,IsCoprime Q I) (R : Ideal O)
    (B : actualAllocations s.pools (Q^k)) (τ : Character) (t : ℝ) :
    volume (child s (Q^k) R B τ t)=volume s/(Q.absNorm:ℝ)^k := by
  change s.X₁/(B.val (Sum.inr 0)).absNorm *(s.X₂/(B.val (Sum.inr 1)).absNorm)*
    ∏i:liveIndices B.val,s.P i.val =_
  rw [div_mul_div_comm]
  exact remainingRaw_exact s.pools Q hQ k
    (fun i I hI=>⟨(s.prime i I hI).ne_zero,hslot i I hI⟩) B s.P (s.X₁*s.X₂)

section
variable (C R seed : Ideal O) (B : actualAllocations s.pools C) (τ : Character) (t : ℝ)

theorem child_columns :
    finiteColumns (liveBox s.pools B (allocation_data s.pools C B (Finset.mem_filter.mp B.property).1).1)=
      (original (child s C R B τ t) (R*C) seed).columns ∧
    finiteColumnCoefficient
      (liveBox s.pools B (allocation_data s.pools C B (Finset.mem_filter.mp B.property).1).1)
      (maskedLiveProfile B C R seed s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1)=
      (original (child s C R B τ t) (R*C) seed).beta := by
  rw [child_tuplePool s C R B τ t, show maskedLiveProfile B C R seed s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1 = (original (child s C R B τ t) (R*C) seed).profile by
      funext v
      simp only [maskedLiveProfile,OriginalData.profile,original,child,commonData,
        profileCoefficient,one_mul,idealRectangle_extract]
      rfl]
  dsimp only [original]
  constructor
  · apply congrArg finiteColumns
    grind
  · apply congrArg (fun S => finiteColumnCoefficient S _)
    grind

theorem child_gauss_source (W) (K) :
    sourceGaussEnergy
      (finiteColumns (liveBox s.pools B (allocation_data s.pools C B (Finset.mem_filter.mp B.property).1).1))
      (finiteColumnCoefficient
        (liveBox s.pools B (allocation_data s.pools C B (Finset.mem_filter.mp B.property).1).1)
        (maskedLiveProfile B C R seed s.ν s.W s.P s.W₁ s.W₂ s.X₁ s.X₂ s.Y₁ s.Y₂ 1 1))
      (heightCoeff τ t) W K=
    sourceGaussEnergy (original (child s C R B τ t) (R*C) seed).columns
      (original (child s C R B τ t) (R*C) seed).beta
      (heightCoeff (child s C R B τ t).η (child s C R B τ t).t) W K := by
  obtain ⟨hcols,hcoeff⟩ := child_columns s C R seed B τ t
  rw [hcols,hcoeff]
  rfl

end

def normalizedGaussSource (R seed) (W) (K)  :=
  (sourceGaussEnergy (original s R seed).columns (original s R seed).beta
    (heightCoeff s.η s.t) W K).re / volume s

def childNormalizedGaussSource (C R seed)
    (B) (τ) (t) (W) (K)  :=
  normalizedGaussSource (child s C R B τ t) (R*C) seed W K

theorem original_childEnergy_eq_inputs (R seed)
    (τ) (p : O) (hp : p≠0)
    (hslot : ∀i,∀I∈s.slots i,IsCoprime (Ideal.span {p}) I)
    (n) (t K) :
    (original s R seed).childEnergy τ p n t (volume s) K=
      16*(n+2:ℝ)*localErrorCost p n *
        ∑χ:RayCharacter,∑B:actualAllocations s.pools (Ideal.span {p} ^(n+1)),
          childNormalizedGaussSource s (Ideal.span {p} ^(n+1)) R seed B (τ χ) t ballProfile K := by
  unfold OriginalData.childEnergy
  simp only [original,Finset.sum_div]
  apply congrArg (fun x => 16*(n+2)*localErrorCost p n *x)
  apply Finset.sum_congr rfl
  intro χ hχ
  apply Finset.sum_congr rfl
  intro B hB
  unfold childNormalizedGaussSource normalizedGaussSource
  rw [child_volume s _ (Ideal.span_singleton_eq_bot.not.mpr hp) _ hslot R B _ t,
    child_gauss_source s _ R seed B _ t ballProfile K]
