module

public import OAI.NumberTheory.DirichletL.Energy.PositiveHighParameters
public import OAI.NumberTheory.DirichletL.Energy.NaturalSourceAdmission

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyPositiveBalancedAdmission
open scoped Classical
open HeckeFamily CenteredMomentEnergyState CenteredMomentEnergyBands
open CenteredMomentEnergyReferenceState CenteredMomentEnergyPositiveHighSource
open CenteredMomentFiniteProfileExceptional
variable {α:Type*}[Fintype α]
variable (M:HeckeIdeal)[NeZero M]

local instance : Finite <| HeckeO⧸M:=Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H:Subgroup (HeckeO⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)
variable (η₀:Character)(θ:α→ RayQuotient.Characters M H)
variable (W:ℝ→ ℂ)(hW:Continuous W)(aslot bslot lo hi:ℝ)(haslot:0<aslot)
variable (hWs:Function.support W⊆Set.Icc aslot bslot)
variable (w σ freq:α→ ℝ)(hσ:∀i,σ i∈Set.Icc lo hi)
variable {Z Bmask bΦ a b:ℝ}(s:NaturalState Z Bmask bΦ)(p:Profiles a b)(ha:0<a)
variable (t X₁ X₂:ℝ)(hX₁:0<X₁)(hX₂:0<X₂)
local notation "balancedSource" => balancedInput M H hH η₀ θ W hW aslot bslot lo hi haslot hWs
  w σ freq hσ s p ha t X₁ X₂ hX₁ hX₂
open CenteredMomentAmplificationChildInput

theorem fixed_lower_product (N:ℕ)(hN:Fintype.card α≤N) :
    0<min 1 aslot^N*a*a ∧
    min 1 aslot^N*a*a≤(∏i,(balancedSource).lo i)*a*a := by
  exact ⟨by positivity,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (CenteredMomentEnergyOriginalProfileControl.lower_product balancedSource N aslot haslot hN
    fun _=>le_rfl) ha.le) ha.le⟩

theorem four_upper_scales (κ L:ℝ)(hZ:1<Z)(hw:∀i,0≤w i)(hκ:3/4≤κ)
    (hcap:length Z X₁+length Z X₂+6*κ*(∑i,w i)≤s.width)(hs:s.width≤L) :
    (balancedSource).X₁≤Z^L ∧ (balancedSource).X₂≤Z^L ∧
    (balancedSource).Y₁≤Z^L ∧ (balancedSource).Y₂≤Z^L := by
  have hp :=zero_lt_one.trans hZ
  have hx:=CenteredMomentEnergyNaturalSourceAdmission.original_scale_caps w hZ hX₁ hX₂ hw
    (by linarith : (1/6:ℝ)≤κ) hcap hs
  have hv:=balanced_volume_bound M H hH η₀ θ W hW aslot bslot lo hi haslot hWs
    w σ freq hσ s p ha t X₁ X₂ hX₁ hX₂ κ L hZ hw hκ hcap hs
  have hxy:X₁*X₂≤volume balancedSource:=by
    change X₁*X₂≤X₁*X₂*(∏i,Z^w i)
    exact le_mul_of_one_le_right (mul_pos hX₁ hX₂).le <| by
      rw [←Real.rpow_sum_of_pos hp]
      exact Real.one_le_rpow hZ.le <| Finset.sum_nonneg fun i _=>hw i
  refine ⟨hx.1,hx.2,?_,?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le hZ.le <| by linarith [s.width_nonneg]
  · exact div_le_self (mul_pos hX₁ hX₂).le (Real.one_le_rpow hZ.le <| div_nonneg s.width_nonneg <| by norm_num) |>.trans <| hxy.trans hv

end OAI.SevenEighths.CenteredMomentEnergyPositiveBalancedAdmission
