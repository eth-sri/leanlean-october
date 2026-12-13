module

public import OAI.NumberTheory.DirichletL.Energy.CapacityRemoval
public import OAI.NumberTheory.DirichletL.Energy.Reindex

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyPaidBands
open scoped Classical
open HeckeFamily CenteredMomentEnergyState CenteredMomentEnergyBands CenteredMomentPrimeSlot
open CenteredMomentRetainedEnergy CenteredMomentInductionEnergy
open CenteredMomentFiniteProfileExceptional CenteredMomentNaturalFixedRaySource
open QuadraticInitialBound
variable {α:Type*}[Fintype α][DecidableEq α]
variable (M:HeckeIdeal)[NeZero M]

local instance : Finite <| HeckeO⧸M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H:Subgroup (HeckeO⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

omit [Fintype α] in
lemma remaining_energy_bound
    (W:ℝ→ℂ)(bslot a b bΦ Bmask L Lslot lo hi Mcap ε κ Z:ℝ)
    (η₀:Character)(Q:HeckeIdeal)(degree:ℕ)(S:Finset (ℕ×ℕ))(C₀ C₁:ℝ)
    (hC₀:0≤C₀)(hC₁:0≤C₁)
    (hzero:ZeroAt (internalQ Q η₀) a b bΦ Bmask L Mcap ε Z degree S C₀)
    (hpositive:PositiveAt (α:=α) M H hH W bslot a b bΦ Bmask L Lslot lo hi
      Mcap ε κ Z η₀ Q degree S C₁)
    (J R:Finset α)(θ:α→RayQuotient.Characters M H)(w σ v:α→ℝ)(t height:ℝ)
    (hw:∀i,0≤w i)(hwL:∀i,w i≤Lslot)(hσlo:∀i,lo≤σ i)(hσhi:∀i,σ i≤hi)
    (hheight:0≤height)(hv:∀i,|v i|≤height)
    (s:NaturalState Z Bmask bΦ)(hQ:s.fixedModulus=internalQ Q η₀)(hs:s.width≤Mcap)
    (p:Profiles a b)(X₁ X₂:ℝ)(hX₁:0<X₁)(hX₂:0<X₂)(hc₁:X₁≤Z^L)(hc₂:X₂≤Z^L)
    (hcapacity:R=J ∨ length Z X₁+length Z X₂+6*κ*(∑i∈J\R,w i)≤s.width):
    energy s.character s.mask 1 t (p.profile 0) (p.profile 1)
      (fun i:↥(J\R)=>primePool M H bslot <| Z^w i)
      (fun (i:↥(J\R)) I=>idealCoeff (relativeCharacter M H hH η₀ <| θ i) I*
        HeckePrimeAnnular.annularWeight W (Z^w i) (σ i) (v i) I)
      (fun i:↥(J\R)=>Z^w i) X₁ X₂ s.radial.keep s.radial.profile s.radial.scale ≤
      (C₀+C₁)*diagonalControl s.radial.profile*p.control S^2*
        (1+|t|+height)^degree*Z^(s.width+ε) := by
  have hd:=diagonalControl_nonneg s.radial.profile
  have hp:=sq_nonneg <| p.control S
  have hz:0≤Z^(s.width+ε):=Real.rpow_nonneg (zero_le_one.trans s.base_ge_one) _
  rcases hcapacity with hR|hcap
  · subst R
    let : IsEmpty ↥(J\J) := ⟨fun i=>by
      have hi:=Finset.mem_sdiff.mp i.property
      exact hi.2 hi.1⟩
    have he:=hzero s hQ hs p t X₁ X₂ hX₁ hX₂ hc₁ hc₂
    have hid : energy s.character s.mask 1 t (p.profile 0) (p.profile 1)
        (fun i:↥(J\J)=>primePool M H bslot <| Z^w i)
        (fun (i:↥(J\J)) I=>idealCoeff (relativeCharacter M H hH η₀ <| θ i) I*
          HeckePrimeAnnular.annularWeight W (Z^w i) (σ i) (v i) I)
        (fun i:↥(J\J)=>Z^w i) X₁ X₂ s.radial.keep s.radial.profile s.radial.scale =
        s.plainEnergy p t X₁ X₂ := by
      simp only [energy,positiveSlotRow,NaturalState.plainEnergy,
        Fintype.prod_empty,mul_one]
    rw [hid]
    apply he.trans
    simp only [Real.norm_eq_abs]
    have hpow:(1+|t|)^degree≤(1+|t|+height)^degree :=
      pow_le_pow_left₀ (by positivity) (by linarith) degree
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁) hd) hp)
      hpow (by positivity) <| mul_nonneg (mul_nonneg (add_nonneg hC₀ hC₁) hd) hp) hz
  · have he:=hpositive (J\R) (fun i=>θ i) (fun i=>w i) (fun i=>σ i) (fun i=>v i)
      t height (fun i=>hw i) (fun i=>hwL i) (fun i=>hσlo i) (fun i=>hσhi i)
      hheight (fun i=>hv i) s hQ hs p X₁ X₂ hX₁ hX₂ hc₁ hc₂
      <| by simpa only [Finset.sum_coe_sort] using hcap
    apply he.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) hd) hp)
        <| pow_nonneg (by positivity) _) hz

end OAI.SevenEighths.CenteredMomentEnergyPaidBands

namespace OAI.SevenEighths.CenteredMomentEnergyPaidRemoval
open scoped Classical ContDiff
open HeckeFamily CenteredMomentEnergyState CenteredMomentEnergyBands CenteredMomentEnergyPaidBands
open CenteredMomentEnergyCapacityRemoval CenteredMomentInductionEnergy
open CenteredMomentFiniteProfileExceptional CenteredMomentNaturalFixedRaySource
open CenteredMomentPrimeSlot QuadraticInitialBound
variable {α:Type*}[Fintype α][DecidableEq α]
variable (M:HeckeIdeal)[NeZero M]

local instance : Finite <| HeckeO⧸M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H:Subgroup (HeckeO⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

theorem actual_paid_bands (W:ℝ→ℂ)(aslot bslot Mcap bΦ Lslot εremove lo hi κ:ℝ)
    (ha:0<aslot)(hWs:Function.support W⊆Set.Icc aslot bslot)(hW:ContDiff ℝ ∞ W)
    (hMcap:0≤Mcap)(hbΦ:0≤bΦ)(hLs:0≤Lslot)(hε:0<εremove)
    (hbeta:(51/100:ℝ)≤HeckeZeroSupremum.beta)(hκ:2*HeckeZeroSupremum.beta-1≤κ):
    ∃dc:ℕ,∃Cc:ℝ,0<Cc ∧ ∀η₀:Character,∀θ:α→RayQuotient.Characters M H,
    ∃Z₀:ℝ,1<Z₀ ∧ ∀Z:ℝ,Z₀≤Z →
    ∀(a b Bmask L εchild:ℝ)(Q:HeckeIdeal),Q≤M →
    ∀(degree:ℕ)(S:Finset (ℕ×ℕ))(C₀ C₁:ℝ),0≤C₀ → 0≤C₁ →
    ZeroAt (internalQ Q η₀) a b bΦ Bmask L Mcap εchild Z degree S C₀ →
    PositiveAt (α:=α) M H hH W bslot a b bΦ Bmask L Lslot lo hi
      Mcap εchild κ Z η₀ Q degree S C₁ →
    ∀(J:Finset α)(w σ v:α→ℝ)(t height mesh:ℝ),
    0≤mesh → (∀i,0≤w i) → (∀i,w i≤mesh) → (∀i,w i≤Lslot) →
    (∀i,lo≤σ i) → (∀i,σ i≤hi) → 0≤height → (∀i,|v i|≤height) →
    ∀s:NaturalState Z Bmask bΦ,s.puncture=1 → s.fixedModulus=internalQ Q η₀ → s.width≤Mcap →
    ∀p:Profiles a b,∀X₁ X₂:ℝ,0<X₁ → 0<X₂ → X₁≤Z^L → X₂≤Z^L →
    energy s.character s.mask 1 t (p.profile 0) (p.profile 1)
      (fun i:J=>primePool M H bslot <| Z^w i)
      (fun (i:J) I=>idealCoeff (relativeCharacter M H hH η₀ <| θ i) I*
        HeckePrimeAnnular.annularWeight W (Z^w i) (σ i) (v i) I)
      (fun i:J=>Z^w i) X₁ X₂ s.radial.keep s.radial.profile s.radial.scale ≤
      Cc*(C₀+C₁)*diagonalControl s.radial.profile*p.control S^2*
        (1+|t|+height)^(dc+degree)*
        Z^(s.width+εchild+εremove+
          CenteredMomentLiveCapacity.excess J w (length Z X₁) (length Z X₂) s.width κ/6+κ*mesh) := by
  obtain ⟨dc,Cc,hCc,hrem⟩:=actual_relative_state_capacity_removal (ι:=α) M H hH
    (fun _=>W) (fun _=>aslot) (fun _=>bslot) (fun _=>ha) (fun _=>hWs) (fun _=>hW)
    Mcap bΦ (2*Mcap+1) Lslot εremove lo hi κ hbΦ (by linarith) hLs hε hbeta hκ
  refine ⟨dc,Cc,hCc,?_⟩
  intro η₀ θ
  obtain ⟨Z₀,hZ₀,hrem⟩:=hrem η₀ θ
  refine ⟨Z₀,hZ₀,?_⟩
  intro Z hZ a b Bmask L εchild Q hQM degree S C₀ C₁ hC₀ hC₁ hzero hpos
    J w σ v t height mesh hmesh hw hwm hwL hσlo hσhi hheight hv s hunit hQ hs p X₁ X₂ hX₁ hX₂ hc₁ hc₂
  obtain ⟨R,hR,hcapacity,hcost,henergy⟩:=hrem J w (length Z X₁) (length Z X₂)
    s.width mesh hmesh hw hwm hwL
  have hrow:s.rowWidth≤Mcap:=by
    have hc:=s.character_nonneg
    dsimp [NaturalState.width] at hs
    linarith
  have he:=henergy Z hZ Bmask s hunit hrow s.characterWidth s.modulus_bound (by
    have hr:=s.row_nonneg
    dsimp [NaturalState.width] at hs
    linarith) Q hQ hQM
    σ v t height hσlo hσhi hheight hv (p.profile 0) (p.profile 1) X₁ X₂ hX₁ hX₂
  dsimp only at he
  have hb:=remaining_energy_bound M H hH W bslot a b bΦ Bmask L Lslot lo hi Mcap εchild κ Z
    η₀ Q degree S C₀ C₁ hC₀ hC₁ hzero hpos J R θ w σ v t height
    hw hwL hσlo hσhi hheight hv s hQ hs p X₁ X₂ hX₁ hX₂ hc₁ hc₂ hcapacity
  have hZp :=zero_lt_one.trans <| hZ₀.trans_le hZ
  apply he.trans <| mul_le_mul_of_nonneg_left hb (by positivity) |>.trans_eq ?_
  simp only [pow_add,Real.rpow_add hZp]
  ring

end OAI.SevenEighths.CenteredMomentEnergyPaidRemoval
