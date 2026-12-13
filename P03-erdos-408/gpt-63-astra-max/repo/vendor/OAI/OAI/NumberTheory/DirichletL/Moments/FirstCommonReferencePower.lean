module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceFixedEnergy
public import OAI.NumberTheory.DirichletL.Moments.FirstMixedAllowance

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstPhysicalSource
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSourceRow
open CenteredMomentFirstAmplificationChoice CenteredMomentCommonRadialData
open CenteredMomentAmplificationChildInput CenteredMomentCommonAllocationSum
open CenteredMomentSmoothedWindowEnergy
variable {ι : Type*} [Fintype ι]

lemma commonEnergy_real (D : OriginalData ι) (C : EisIdeal) (hC : Supported C)
    (τ : Character) (t : ℝ) (L : EisIdeal) (W : 𝒮ℂ) (K : ℝ) (hK : 0<K) :
    (commonEnergy D C hC τ t L W K).re =
      CenteredMomentFirstAllocationGaussEnergy.commonEnergy D C hC τ t L W K := gaussEnergy_hasSum_re Finset.univ
    (sourceGenerator <| CenteredMomentFirstSectors.residualPool C hC.1 D.columns)
    (sourceGenerator_supported _) _ W K hK |>.tsum_eq.symm

variable (s : Input ι)

lemma original_rawVolume (R seed : EisIdeal) :
    CenteredMomentFirstAllocationGaussEnergy.rawVolume (original s R seed)=volume s := by
  simp [CenteredMomentFirstAllocationGaussEnergy.rawVolume,original,volume]

variable (C R seed L : EisIdeal) (B : actualAllocations s.pools C) (τ : Character) (t : ℝ)

lemma allocated_input_columns :
    (allocatedData (original s R seed) C L B).columns=
      (original (child s C R B τ t) (R*C) L).columns ∧
    (allocatedData (original s R seed) C L B).beta=
      (original (child s C R B τ t) (R*C) L).beta := by
  have hh := child_columns s C R L B τ t
  exact hh

lemma allocated_input_volume :
    CenteredMomentFirstAllocationGaussEnergy.rawVolume (allocatedData (original s R seed) C L B)=
      volume (child s C R B τ t) := by
  simp only [CenteredMomentFirstAllocationGaussEnergy.rawVolume,allocatedData,original,
    volume,child,commonData,one_mul,div_mul_div_comm]

lemma allocated_input_energy (W : 𝒮ℂ) (K : ℝ) :
    CenteredMomentFirstAllocationGaussEnergy.allocatedEnergy (original s R seed) C L B τ t W K /
      CenteredMomentFirstAllocationGaussEnergy.rawVolume (allocatedData (original s R seed) C L B)=
      childNormalizedGaussSource s C R L B τ t W K := by
  obtain ⟨hc,hb⟩ := allocated_input_columns s C R seed L B τ t
  unfold CenteredMomentFirstAllocationGaussEnergy.allocatedEnergy
  rw [hc,hb,allocated_input_volume s C R seed L B τ t]
  rfl

end OAI.SevenEighths.CenteredMomentFirstPhysicalSource

namespace OAI.SevenEighths.CenteredMomentFirstCommonSourceBudget
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CenteredMomentCommonRadialData
open CenteredMomentAmplificationChildInput CenteredMomentFirstPhysicalSource
open CenteredMomentCommonAllocationSum CenteredMomentCommonRawScale CenteredMomentSourceLiveColumn
open CenteredMomentFirstAllocationGaussEnergy
variable {ι:Type*}[Fintype ι]

lemma child_nonneg (s:Input ι)(C R seed:EisIdeal)(B:actualAllocations s.pools C)
    (τ:Character)(t:ℝ)(W:𝒮ℂ)(K:ℝ)(hK:0<K)
    (hW:∀z:Eis,0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re):
    0≤childNormalizedGaussSource s C R seed B τ t W K:=by
  rw [←allocated_input_energy s C R seed seed B τ t W K]
  apply div_nonneg
  · apply allocated_nonneg <;> assumption
  · rw [allocated_input_volume s C R seed seed B τ t]
    exact CenteredMomentAmplificationChildInput.volume_pos _ |>.le

theorem common_energy_live_allocations (N:ℕ)(a b:ℝ)(ha:0<a)
    (s:Input ι)(hcard:Fintype.card ι≤N)(haS:a≤s.lower)(hbS:s.upper≤b)
    (C R seed:EisIdeal)(hC:Supported C)(hseed:seed∣C)
    (τ:Character)(t:ℝ)(L:EisIdeal)(W:𝒮ℂ)(K:ℝ)(hK:0<K)
    (hW:∀z:Eis,0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re):
    (CenteredMomentFirstPhysicalSource.commonEnergy (original s R seed) C hC τ t L W K).re/
      CenteredMomentAmplificationChildInput.volume s≤
    max 1 b^N*(actualAllocations s.pools C |>.card:ℝ)/𝒩 C*
      ∑B:actualAllocations s.pools C,
        if frozenCoefficient B.val C R s.ν s.W s.P≠0 then
          frozenControl B.val s.M^2*childNormalizedGaussSource s C R L B τ t W K
        else 0:=by
  have hh:=normalized_common_energy_allocation (original s R seed) s.pools_ne s.prime C hC hseed
    τ t L W K hK hW s.X₁_pos s.X₂_pos one_ne_zero one_ne_zero s.P_pos
  rw [←commonEnergy_real _ _ _ _ _ _ _ _ hK,original_rawVolume] at hh
  change _ ≤ (actualAllocations s.pools C |>.card:ℝ)*
    ∑B:actualAllocations s.pools C,
      ‖frozenCoefficient B.val C R s.ν s.W s.P‖^2/rawReduction B.val s.P*
        (allocatedEnergy (original s R seed) C L B τ t W K/
          rawVolume (allocatedData (original s R seed) C L B)) at hh
  simp_rw [allocated_input_energy s C R seed L _ τ t W K] at hh
  apply hh.trans
  calc
    _≤(actualAllocations s.pools C |>.card:ℝ)*
      ∑B:actualAllocations s.pools C,
        max 1 b^N/𝒩 C*
          (if frozenCoefficient B.val C R s.ν s.W s.P≠0 then
            frozenControl B.val s.M^2*childNormalizedGaussSource s C R L B τ t W K
          else 0):=by
      apply mul_le_mul_of_nonneg_left _ <| Nat.cast_nonneg _
      apply Finset.sum_le_sum
      intro B hB
      by_cases hz:frozenCoefficient B.val C R s.ν s.W s.P=0
      · simp [*]
      · rw [ite_eq_left hz]
        have hf:=frozen_normalized_bound N a b ha (original s R seed) hcard C hC.1 B s.M
          (fun i=>zero_le_one.trans <| s.M_ge_one i) s.P_pos s.ν_bound s.W_bound
          fun i x hx=>⟨haS.trans (s.slot_support i hx).1,s.slot_support i hx |>.2.trans hbS⟩
        have hn:=child_nonneg s C R L B τ t W K hK hW
        change ‖frozenCoefficient B.val C R s.ν s.W s.P‖^2/rawReduction B.val s.P≤
          max 1 b^N/𝒩 C*frozenControl B.val s.M^2 at hf
        convert mul_le_mul_of_nonneg_right hf hn using 1 ; ring
    _=_:=by rw [←Finset.mul_sum];ring

theorem common_energy_from_live_children (N:ℕ)(a b ε:ℝ)(ha:0<a)(hε:0<ε):
    ∃Cbound:ℝ,0<Cbound ∧ ∀{κ:Type*}[Fintype κ],∀s:Input κ,
    Fintype.card κ≤N → a≤s.lower → s.upper≤b →
    ∀(C R seed:EisIdeal)(hC:Supported C),seed∣C →
    ∀(τ:Character)(t:ℝ)(L:EisIdeal)(W:𝒮ℂ)(K E:ℝ),0<K → 0≤E →
    (∀z:Eis,0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re)→
    (∀B:actualAllocations s.pools C,frozenCoefficient B.val C R s.ν s.W s.P≠0 →
      childNormalizedGaussSource s C R L B τ t W K≤E*(∏i,(child s C R B τ t).M i)^2)→
    (CenteredMomentFirstPhysicalSource.commonEnergy (original s R seed) C hC τ t L W K).re/
      CenteredMomentAmplificationChildInput.volume s≤
        Cbound*𝒩 C^(ε-1)*E*(∏i,s.M i)^2:=by
  obtain ⟨D,hD,hmass⟩:=allocated_control_mass N ε hε
  refine ⟨max 1 b^N*D,mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one <| le_max_left _ _) _) hD,?_⟩
  intro κ _ s hcard haS hbS C R seed hC hseed τ t L W K E hK hE hW hchild
  apply common_energy_live_allocations N a b ha s hcard haS hbS C R seed hC hseed τ t L W K hK hW |>.trans
  have hs:(∑B:actualAllocations s.pools C,
      if frozenCoefficient B.val C R s.ν s.W s.P≠0 then
        frozenControl B.val s.M^2*childNormalizedGaussSource s C R L B τ t W K else 0)≤
      E*∑B:actualAllocations s.pools C,frozenControl B.val s.M^2*(∏i,(child s C R B τ t).M i)^2:=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro B hB
    split_ifs with hb
    · convert mul_le_mul_of_nonneg_left (hchild B hb) <| sq_nonneg <| frozenControl B.val s.M using 1 ; ring
    · positivity
  calc
    _ ≤ max 1 b^N*E*((actualAllocations s.pools C |>.card:ℝ)/𝒩 C*
        ∑B:actualAllocations s.pools C,frozenControl B.val s.M^2*(∏i,(child s C R B τ t).M i)^2) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left hs <| by positivity) <| by ring
    _ ≤ _ := le_of_le_of_eq (mul_le_mul_of_nonneg_left (hmass hcard s C R hC.1 τ t) <| mul_nonneg (by positivity) hE) <| by ring

end OAI.SevenEighths.CenteredMomentFirstCommonSourceBudget

namespace OAI.SevenEighths.CenteredMomentFirstCommonSourcePowerBudget
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CenteredMomentCommonRadialData
open CenteredMomentAmplificationChildInput CenteredMomentCommonAllocationSum
open CenteredMomentSourceLiveColumn CenteredMomentFirstCommonSourceBudget

theorem common_energy_power_budget (N:ℕ)(a b ε:ℝ)(ha:0<a)(hb:1≤b)(hε:0<ε):
    ∃Cbound:ℝ,0<Cbound ∧ ∀{ι:Type*}[Fintype ι],∀s:Input ι,
    Fintype.card ι≤N → a≤s.lower → s.upper≤b →
    ∀(C R seed:EisIdeal)(hC:Supported C),seed∣C →
    ∀(τ:Character)(t:ℝ)(L:EisIdeal)(W:𝒮ℂ)(K:ℝ),0<K →
    (∀z:Eis,0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re)→
    ∀(n:ℕ)(E α:Fin n→ℝ),(∀j,0≤E j)→(∀j,0≤α j)→
    (∀B:actualAllocations s.pools C,frozenCoefficient B.val C R s.ν s.W s.P≠0 →
      childNormalizedGaussSource s C R L B τ t W K≤
        (∑j,E j*(CenteredMomentAmplificationChildInput.volume <| child s C R B τ t)^(α j))*
          (∏i,(child s C R B τ t).M i)^2)→
    (CenteredMomentFirstPhysicalSource.commonEnergy (original s R seed) C hC τ t L W K).re/
      CenteredMomentAmplificationChildInput.volume s≤
        Cbound*𝒩 C^(ε-1)*
          (∑j,E j*(b^N*CenteredMomentAmplificationChildInput.volume s/𝒩 C)^(α j))*
            (∏i,s.M i)^2:=by
  obtain ⟨Cbound,hCbound,hbound⟩:=common_energy_from_live_children N a b ε ha hε
  refine ⟨Cbound,hCbound,?_⟩
  intro ι _ s hcard haS hbS C R seed hC hseed τ t L W K hK hW n E α hE hα hchild
  have hv:=CenteredMomentAmplificationChildInput.volume_pos s
  have hn:=CenteredMomentFirstScale.norm_pos C hC.1
  apply hbound s hcard haS hbS C R seed hC hseed τ t L W K _ hK
    (Finset.sum_nonneg fun j _=>mul_nonneg (hE j) <| Real.rpow_nonneg (by positivity) _) hW
  intro B hB
  apply (hchild B hB).trans
  apply mul_le_mul_of_nonneg_right _ <| sq_nonneg _
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ <| hE j
  exact Real.rpow_le_rpow (CenteredMomentAmplificationChildInput.volume_pos _).le
    (CenteredMomentAmplificationChildSourceCaps.common_volume_le N b hb s hcard hbS C R B τ t hB) <| hα j

end OAI.SevenEighths.CenteredMomentFirstCommonSourcePowerBudget

namespace OAI.SevenEighths.CenteredMomentFirstCommonReferencePower
open scoped Classical SchwartzMap
open HeckeFamily CanonicalQuadraticSieve CenteredMomentCommonRadialData
open CenteredMomentAmplificationChildInput CenteredMomentFirstPhysicalSource
open CenteredMomentCommonAllocationSum CenteredMomentSourceLiveColumn
open CenteredMomentFirstCommonSourcePowerBudget

section
variable (b V C q Z allowance ε E:ℝ) (N:ℕ) (α:ℝ)

def normalizedPower :ℝ:=
  C^ε*(b^N)^α*E/q*(V/C)^(α-1)*Z^(-allowance)

lemma reference_power_identity (hb:0<b)(hV:0<V)(hC:0<C)(hq:0<q)(hZ:0<Z):
    q*(V/C)^2*Z^allowance*normalizedPower b V C q Z allowance ε E N α=
      C^(ε-1)*V*E*(b^N*V/C)^α:=by
  have hx :=div_pos hV hC
  have hprod:Z^allowance*Z^(-allowance)=1:=by
    rw [←Real.rpow_add hZ,add_neg_cancel,Real.rpow_zero]
  unfold normalizedPower
  rw [Real.rpow_sub hx,Real.rpow_one,Real.rpow_sub hC,Real.rpow_one,
    show b^N*V/C=b^N*(V/C) by ring,Real.mul_rpow (pow_pos hb N).le hx.le]
  grind

end

theorem common_energy_reference_powers (N:ℕ)(a b ε:ℝ)(ha:0<a)(hb:1≤b)(hε:0<ε):
    ∃Cb:ℝ,0<Cb ∧ ∀{ι:Type*}[Fintype ι],∀s:Input ι,
    Fintype.card ι≤N→a≤s.lower→s.upper≤b→
    ∀(C R seed:HeckeIdeal)(hC:Supported C),seed∣C→
    ∀(τ:Character)(t:ℝ)(L:HeckeIdeal)(W:𝒮ℂ)(K Z allowance:ℝ),0<K→0<Z→
    (∀z:HeckeO,0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re)→
    ∀(n:ℕ)(E α:Fin n→ℝ),(∀j,0≤E j)→(∀j,0≤α j)→
    (∀B:actualAllocations s.pools C,frozenCoefficient B.val C R s.ν s.W s.P≠0→
      childNormalizedGaussSource s C R L B τ t W K≤
        (∑j,E j*(volume <| child s C R B τ t)^(α j))*(∏i,(child s C R B τ t).M i)^2)→
    (commonEnergy (original s R seed) C hC τ t L W K).re≤
      ((τ.modulus.absNorm:ℝ)*(volume s/𝒩 C)^2*Z^allowance)*
        (Cb*(∏i,s.M i)^2*∑j,normalizedPower b (volume s) 𝒩 C
          (τ.modulus.absNorm:ℝ) Z allowance ε (E j) N (α j)):=by
  obtain ⟨Cb,hCb,hbound⟩:=common_energy_power_budget N a b ε ha hb hε
  refine ⟨Cb,hCb,?_⟩
  intro ι _ s hc hlo hhi C R seed hC hseed τ t L W K Z allowance hK hZ hW n E α hE hα hchild
  have hV:=volume_pos s
  have hNC:=CenteredMomentFirstScale.norm_pos C hC.1
  have hq:=CenteredMomentFirstScale.norm_pos τ.modulus τ.modulus_ne_bot
  have hh':=(div_le_iff₀ hV).mp <| hbound s hc hlo hhi C R seed hC hseed τ t L W K hK hW n E α hE hα hchild
  apply hh'.trans_eq
  calc
    _ = Cb*(∏i,s.M i)^2*∑j,𝒩 C^(ε-1)*volume s*E j*
        (b^N*volume s/𝒩 C)^(α j):=by
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = Cb*(∏i,s.M i)^2*∑j,
        ((τ.modulus.absNorm:ℝ)*(volume s/𝒩 C)^2*Z^allowance)*
          normalizedPower b (volume s) 𝒩 C (τ.modulus.absNorm:ℝ)
            Z allowance ε (E j) N (α j):=by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      exact (reference_power_identity b (volume s) 𝒩 C (τ.modulus.absNorm:ℝ)
        Z allowance ε (E j) N (α j) (zero_lt_one.trans_le hb) hV hNC hq hZ).symm
  rw [←Finset.mul_sum];ring

end OAI.SevenEighths.CenteredMomentFirstCommonReferencePower
