module

public import OAI.NumberTheory.DirichletL.Energy.PaidRemoval
public import OAI.NumberTheory.DirichletL.Moments.AllocatedRayDictionary

@[expose] public noncomputable section

namespace OAI

open scoped ContDiff

namespace SevenEighths.CenteredMomentEnergyAllocatedPaid

open HeckeFamily CenteredMomentEnergyState CenteredMomentEnergyBands CenteredMomentInductionEnergy CenteredMomentFiniteProfileExceptional CenteredMomentNaturalFixedRaySource CenteredMomentCommonRadialData CenteredMomentCommonHeightEnvelope CenteredMomentCommonAllocationSum CenteredMomentDivisorAllocation CenteredMomentAllocatedRayDictionary QuadraticInitialBound

local notation "O" => HeckeFamily.O

variable {α:Type*}[Fintype α][DecidableEq α]

variable (M:Ideal O)[NeZero M]

local instance : Finite (O⧸M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

theorem actual_allocated_paid_bands (W)(aslot bslot Mcap bΦ Lslot εremove lo hi κ)
    (ha:0<aslot)(hWs:Function.support W⊆Set.Icc aslot bslot)(hW:ContDiff ℝ ∞ W)
    (hMcap:0≤Mcap)(hbΦ:0≤bΦ)(hLs:0≤Lslot)(hε:0<εremove)
    (hbeta: 51/100 ≤HeckeZeroSupremum.beta)(hκ:2*HeckeZeroSupremum.beta-1≤κ):
    ∃dc:ℕ,∃Cc:ℝ,0<Cc ∧ ∀η₀:Character,∀θ:α→RayQuotient.Characters M H,
    ∃Z₀:ℝ,1<Z₀ ∧ ∀Z:ℝ,Z₀≤Z →
    ∀(a b Bmask L εchild:ℝ)(Q:Ideal O),Q≤M →
    ∀(degree:ℕ)(S:Finset (ℕ×ℕ))(C₀ C₁:ℝ),0≤C₀ → 0≤C₁ →
    ZeroAt (internalQ Q η₀) a b bΦ Bmask L Mcap εchild Z degree S C₀ →
    PositiveAt (α:=α) M H hH W bslot a b bΦ Bmask L Lslot lo hi
      Mcap εchild κ Z η₀ Q degree S C₁ →
    ∀(w σ freq:α→ℝ)(v height mesh:ℝ),
    0≤mesh → (∀i,0≤w i) → (∀i,w i≤mesh) → (∀i,w i≤Lslot) →
    (∀i,lo≤σ i) → (∀i,σ i≤hi) → 0≤height → (∀i,|freq i|≤height) →
    ∀src:Input α,Matches M H hH src η₀ θ w σ freq W bslot Z →
    ∀(C R:Ideal O)(B:actualAllocations src.pools C)(D:Ideal O)
      (alloc:Allocation D Finset.univ)
      (J:Finset (CenteredMomentCommonProfile.liveIndices B.val)),
    ∀st:NaturalState Z Bmask bΦ,st.puncture=1 → st.fixedModulus=internalQ Q η₀ → st.width≤Mcap →
    ∀p:Profiles a b,∀X₁ X₂:ℝ,0<X₁ → 0<X₂ → X₁≤Z^L → X₂≤Z^L →
    let d:=commonData (withHeight src st.character v) C R B
    energy st.character st.mask 1 0 (p.profile 0) (p.profile 1)
      (fun i:remaining src C B D alloc J=>d.slots i.val)
      (fun i:remaining src C B D alloc J=>CenteredMomentCommonMaskEnergy.heightCoefficient (d.coefficient i.val) v)
      (fun i:remaining src C B D alloc J=>d.P i.val)
      X₁ X₂ st.radial.keep st.radial.profile st.radial.scale ≤
      Cc*(C₀+C₁)*diagonalControl st.radial.profile* p.control S ^2*
        (1+(|v|+height))^(dc+degree)*
        Z^(st.width+εchild+εremove+
          CenteredMomentLiveCapacity.excess (originalImage src C B D alloc J) w
            (length Z X₁) (length Z X₂) st.width κ/6+κ*mesh) := by
  obtain ⟨dc,Cc,hCc,hbound⟩:=show ∃dc:ℕ,∃Cc:ℝ,0<Cc ∧ ∀η₀:Character,∀θ:α→RayQuotient.Characters M H, ∃Z₀:ℝ,1<Z₀ ∧ ∀Z:ℝ,Z₀≤Z → ∀(a b Bmask L εchild:ℝ)(Q:Ideal O),Q≤M → ∀(degree:ℕ)(S:Finset (ℕ×ℕ))(C₀ C₁:ℝ),0≤C₀ → 0≤C₁ → ZeroAt (internalQ Q η₀) a b bΦ Bmask L Mcap εchild Z degree S C₀ → PositiveAt (α:=α) M H hH W bslot a b bΦ Bmask L Lslot lo hi Mcap εchild κ Z η₀ Q degree S C₁ → ∀(J:Finset α)(w σ v:α→ℝ)(t height mesh:ℝ), 0≤mesh → (∀i,0≤w i) → (∀i,w i≤mesh) → (∀i,w i≤Lslot) → (∀i,lo≤σ i) → (∀i,σ i≤hi) → 0≤height → (∀i,|v i|≤height) → ∀s:NaturalState Z Bmask bΦ,s.puncture=1 → s.fixedModulus=internalQ Q η₀ → s.width≤Mcap → ∀p:Profiles a b,∀X₁ X₂:ℝ,0<X₁ → 0<X₂ → X₁≤Z^L → X₂≤Z^L → energy s.character s.mask 1 t (p.profile 0) (p.profile 1) (fun i:J=>OAI.SevenEighths.CenteredMomentPrimeSlot.primePool M H bslot (Z^ w i)) (fun (i:J) I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight W (Z^ w i) (σ i) (v i) I) (fun i:J=>Z^ w i) X₁ X₂ s.radial.keep s.radial.profile s.radial.scale ≤ Cc*(C₀+C₁)*diagonalControl s.radial.profile* p.control S ^2* (1+|t|+height)^(dc+degree)* Z^(s.width+εchild+εremove+ CenteredMomentLiveCapacity.excess J w (length Z X₁) (length Z X₂) s.width κ/6+κ*mesh) by
      obtain ⟨dc,Cc,hCc,hrem⟩:=OAI.SevenEighths.CenteredMomentEnergyCapacityRemoval.actual_relative_state_capacity_removal (ι:=α) M H hH
        (fun _=>W) (fun _=>aslot) (fun _=>bslot) (fun _=>ha) (fun _=>hWs) (fun _=>hW)
        Mcap bΦ (2*Mcap+1) Lslot εremove lo hi κ hbΦ (by linarith) hLs hε hbeta hκ
      refine ⟨dc,Cc,hCc,?_⟩
      intro η₀ θ
      obtain ⟨Z₀,hZ₀,hrem⟩:=hrem η₀ θ
      refine ⟨Z₀,hZ₀,?_⟩
      intro Z hZ a b Bmask L εchild Q hQM degree S C₀ C₁ hC₀ hC₁ hzero hpos
        J w σ v t height mesh hmesh hw hwm hwL hσlo hσhi hheight hv s hunit hQ hs p X₁ X₂ hX₁ hX₂ hc₁ hc₂
      obtain ⟨R,hR,hcapacity,hcost,henergy⟩:=hrem J w (length Z X₁) _
        s.width mesh hmesh hw hwm hwL
      have he:=henergy Z hZ Bmask s hunit (by
          dsimp [NaturalState.width] at hs
          linarith [s.character_nonneg]) s.characterWidth s.modulus_bound (by
          have hr:=s.row_nonneg
          dsimp [NaturalState.width] at hs
          linarith) Q hQ hQM
        σ v t height hσlo hσhi hheight hv (p.profile 0) (p.profile 1) X₁ X₂ hX₁ hX₂
      dsimp only at he
      have hb:=OAI.SevenEighths.CenteredMomentEnergyPaidBands.remaining_energy_bound M H hH W bslot a b bΦ Bmask L Lslot lo hi Mcap εchild κ Z
        η₀ Q degree S C₀ C₁ hC₀ hC₁ hzero hpos J R θ w σ v t height
        hw hwL hσlo hσhi hheight hv s hQ hs p X₁ X₂ hX₁ hX₂ hc₁ hc₂ hcapacity
      have hZp:0<Z:=zero_lt_one.trans (hZ₀.trans_le hZ)
      apply he.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_)
      simp only [pow_add,Real.rpow_add hZp]
      ring
  refine ⟨dc,Cc,hCc,?_⟩
  intro η₀ θ
  obtain ⟨Z₀,hZ₀,hbound⟩:=hbound η₀ θ
  refine ⟨Z₀,hZ₀,?_⟩
  intro Z hZ a b Bmask L εchild Q hQM degree S C₀ C₁ hC₀ hC₁ hzero hpos
    w σ freq v height mesh hmesh hw hwm hwL hσlo hσhi hheight hfreq
    src hmatch C R B D alloc J st hunit hQ hs p X₁ X₂ hX₁ hX₂ hc₁ hc₂
  dsimp only
  rw [common_energy hmatch st.character v C R B D alloc J st.mask 1
    (p.profile 0) (p.profile 1) X₁ X₂ st.radial.keep st.radial.profile st.radial.scale]
  simpa  using hbound Z hZ a b Bmask L εchild Q hQM degree S C₀ C₁ hC₀ hC₁ hzero hpos
        (originalImage src C B D alloc J) w σ (fun i=>v+freq i) 0 (|v|+height) mesh
        hmesh hw hwm hwL hσlo hσhi (add_nonneg (abs_nonneg _) hheight)
        (fun i=>(abs_add_le _ _).trans (add_le_add le_rfl (hfreq i)))
        st hunit hQ hs p X₁ X₂ hX₁ hX₂ hc₁ hc₂
