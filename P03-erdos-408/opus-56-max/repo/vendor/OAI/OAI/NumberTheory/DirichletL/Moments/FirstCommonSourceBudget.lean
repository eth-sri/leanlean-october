module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceAllocatedInput
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceAllocationControl

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentFirstCommonSourceBudget

open HeckeFamily CanonicalQuadraticSieve CenteredMomentCommonRadialData CenteredMomentAmplificationChildInput CenteredMomentFirstPhysicalSource CenteredMomentCommonAllocationSum CenteredMomentCommonRawScale CenteredMomentSourceLiveColumn CenteredMomentFirstAllocationGaussEnergy

local notation "O"=>ActualEisensteinCubic.O

variable {ι:Type*}[Fintype ι]

variable (N : ℕ) (a b : ℝ)

theorem common_energy_live_allocations(ha:0<a)
    (s:Input ι)(hcard:Fintype.card ι≤N)(haS:a≤s.lower)(hbS:s.upper≤b)
    (C R seed:Ideal O)(hC:Supported C)(hseed:seed∣C)
    (τ)(t)(L)(W)(K)(hK:0<K)
    (hW:∀z:O,0≤(W (‖ConcreteTraceCRT.eisEmbedding z‖^2/K)).re):
    (CenteredMomentFirstPhysicalSource.commonEnergy (original s R seed) C hC τ t L W K).re/
      CenteredMomentAmplificationChildInput.volume s≤
    max 1 b ^N*((actualAllocations s.pools C).card:ℝ)/(C.absNorm:ℝ)*
      ∑B:actualAllocations s.pools C,
        if frozenCoefficient B.val C R s.ν s.W s.P≠0 then
          frozenControl B.val s.M ^2*childNormalizedGaussSource s C R L B τ t W K
        else 0 :=by
  have hh:=normalized_common_energy_allocation (original s R seed) s.pools_ne s.prime C hC hseed
    τ t L W K hK hW s.X₁_pos s.X₂_pos one_ne_zero one_ne_zero s.P_pos
  rw [← show (OAI.SevenEighths.CenteredMomentFirstPhysicalSource.commonEnergy (OAI.SevenEighths.CenteredMomentAmplificationChildInput.original s R seed) C hC τ t L W K).re = CenteredMomentFirstAllocationGaussEnergy.commonEnergy (OAI.SevenEighths.CenteredMomentAmplificationChildInput.original s R seed) C hC τ t L W K from (OAI.SevenEighths.CenteredMomentSmoothedWindowEnergy.gaussEnergy_hasSum_re Finset.univ
      (OAI.SevenEighths.CenteredMomentSourceRow.sourceGenerator (CenteredMomentFirstSectors.residualPool C hC.1 (OAI.SevenEighths.CenteredMomentAmplificationChildInput.original s R seed).columns))
      (OAI.SevenEighths.CenteredMomentSourceRow.sourceGenerator_supported _) _ W K hK).tsum_eq.symm,original_rawVolume] at hh
  change _ ≤ (actualAllocations s.pools C).card *
    ∑B:actualAllocations s.pools C,
      ‖frozenCoefficient B.val C R s.ν s.W s.P‖^2/rawReduction B.val s.P *
        (allocatedEnergy (original s R seed) C L B τ t W K/
          rawVolume (allocatedData (original s R seed) C L B)) at hh
  simp_rw [allocated_input_energy s C R seed L _ τ t W K] at hh
  apply hh.trans
  calc
    _≤ (actualAllocations s.pools C).card *
      ∑B:actualAllocations s.pools C,
        max 1 b ^N/C.absNorm *
          if frozenCoefficient B.val C R s.ν s.W s.P≠0 then
            frozenControl B.val s.M ^2*childNormalizedGaussSource s C R L B τ t W K
          else 0 :=by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro B hB
      by_cases hz:frozenCoefficient B.val C R s.ν s.W s.P=0
      · simp only [hz,ne_eq,not_true_eq_false,ite_false,norm_zero,zero_pow (by decide:2≠0),zero_div,zero_mul,mul_zero]
        exact le_rfl
      · rw [ite_eq_left hz]
        have hf:=show ‖frozenCoefficient B.val C (original s R seed).R (original s R seed).nu (original s R seed).slot (original s R seed).lengths‖^2/rawReduction B.val (original s R seed).lengths ≤ max 1 b ^N/(Ideal.absNorm C:ℝ)* frozenControl B.val s.M ^2 by
            have hP := s.P_pos
            have hB := (allocation_data (original s R seed).S C B.val (Finset.mem_filter.mp B.property).1).1
            have hR := rawReduction_pos B.val hB (original s R seed).lengths hP
            by_cases hz : frozenCoefficient B.val C (original s R seed).R (original s R seed).nu (original s R seed).slot (original s R seed).lengths=0
            · rw [hz,norm_zero,zero_pow (by decide),zero_div]
              positivity
            · have hh := (actual_reduction_norm B.val hB C (original s R seed).R
                (Finset.mem_filter.mp B.property).2 (original s R seed).nu (original s R seed).slot (original s R seed).lengths hP a b ha (fun i x hx=>⟨haS.trans (s.slot_support i hx).1,(s.slot_support i hx).2.trans hbS⟩) hz).2
              have he : max 1 b ^Fintype.card ι≤ max 1 b ^N :=
                pow_le_pow_right₀ (le_max_left _ _) hcard
              calc
                _ ≤ _ :=
                  div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (show ‖frozenCoefficient B.val C (original s R seed).R (original s R seed).nu (original s R seed).slot (original s R seed).lengths‖≤frozenControl B.val s.M by
                      unfold frozenCoefficient frozenControl
                      rw [norm_mul]
                      apply (mul_le_of_le_one_right (norm_nonneg _) (by split_ifs <;> simp)).trans
                      rw [norm_prod]
                      apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
                      intro i hi
                      rw [norm_mul]
                      exact (mul_le_of_le_one_left (norm_nonneg _) (s.ν_bound i _)).trans (s.W_bound i _)) _) hR.le
                _ = frozenControl B.val s.M ^2*(1/rawReduction B.val (original s R seed).lengths) := by ring
                _ ≤ _ :=
                  mul_le_mul_of_nonneg_left (show 1/rawReduction B.val (original s R seed).lengths ≤ max 1 b ^N/ Ideal.absNorm C by
                      apply (div_le_div_iff₀ hR (CenteredMomentFirstScale.norm_pos C hC.1)).mpr
                      nlinarith) (sq_nonneg _)
                _ = _ := by ring
        change ‖frozenCoefficient B.val C R s.ν s.W s.P‖^2/rawReduction B.val s.P≤
          max 1 b ^N/C.absNorm* frozenControl B.val s.M ^2 at hf
        nlinarith [show 0≤childNormalizedGaussSource s C R L B τ t W K by
            rw [←allocated_input_energy s C R L L B τ t W K]
            apply div_nonneg
            · rw [← (allocated_hasSum (original s R L) C L B τ t W K hK).tsum_eq]
              exact tsum_nonneg (fun z => mul_nonneg (sq_nonneg _) (hW z))
            · rw [allocated_input_volume s C R L L B τ t]
              exact (CenteredMomentAmplificationChildInput.volume_pos _).le]
    _=_:=by rw [←Finset.mul_sum];ring

theorem common_energy_from_live_children (ε : ℝ)(ha:0<a)(hε:0<ε):
    ∃Cbound:ℝ,0<Cbound ∧ ∀{κ:Type*}[Fintype κ],∀s:Input κ,
    Fintype.card κ≤N → a≤s.lower → s.upper≤b →
    ∀(C R seed:Ideal O)(hC:Supported C),seed∣C →
    ∀(τ:Character)(t:ℝ)(L:Ideal O)(W:𝓢(ℝ,ℂ))(K E:ℝ),0<K → 0≤E →
    (∀z:O,0≤(W (‖ConcreteTraceCRT.eisEmbedding z‖^2/K)).re)→
    (∀B:actualAllocations s.pools C,frozenCoefficient B.val C R s.ν s.W s.P≠0 →
      childNormalizedGaussSource s C R L B τ t W K≤E*(∏i,(child s C R B τ t).M i)^2)→
    (CenteredMomentFirstPhysicalSource.commonEnergy (original s R seed) C hC τ t L W K).re/
      CenteredMomentAmplificationChildInput.volume s≤
        Cbound*(C.absNorm:ℝ)^(ε-1)*E*(∏i,s.M i)^2:=by
  obtain ⟨D,hD,hmass⟩:=allocated_control_mass N ε hε
  refine ⟨max 1 b ^N*D,mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _) hD,?_⟩
  intro κ _ s hcard haS hbS C R seed hC hseed τ t L W K E hK hE hW hchild
  apply (common_energy_live_allocations N a b ha s hcard haS hbS C R seed hC hseed τ t L W K hK hW).trans
  have hm:=hmass hcard s C R hC.1 τ t
  calc
    _≤_:=
      mul_le_mul_of_nonneg_left (show (∑B:actualAllocations s.pools C, if frozenCoefficient B.val C R s.ν s.W s.P≠0 then frozenControl B.val s.M ^2*childNormalizedGaussSource s C R L B τ t W K else 0)≤ E*∑B:actualAllocations s.pools C, frozenControl B.val s.M ^2*(∏i,(child s C R B τ t).M i)^2 by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro B hB
          split_ifs with hb
          · convert mul_le_mul_of_nonneg_left (hchild B hb) (sq_nonneg (frozenControl B.val s.M)) using 1 ; ring
          · positivity) (by positivity)
    _= max 1 b ^N*E *((actualAllocations s.pools C).card /C.absNorm*
        ∑B:actualAllocations s.pools C, frozenControl B.val s.M ^2*(∏i,(child s C R B τ t).M i)^2):=by ring
    _≤_:=
      mul_le_mul_of_nonneg_left hm (mul_nonneg (by positivity) hE)
    _=_:=by ring
