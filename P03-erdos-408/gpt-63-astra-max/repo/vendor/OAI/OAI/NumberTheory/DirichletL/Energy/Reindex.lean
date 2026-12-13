module

public import OAI.NumberTheory.DirichletL.Energy.Floor
public import OAI.NumberTheory.DirichletL.Moments.RayMaskedFloorState

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyBands
open scoped Classical ContDiff
open Filter HeckeFamily CenteredMomentEnergyState CenteredMomentFiniteProfileExceptional
open CenteredMomentNaturalFixedRaySource CenteredMomentInductionEnergy CenteredMomentPrimeSlot
open QuadraticInitialBound

def length (Z X:ℝ):ℝ:=Real.logb Z <| max 1 X

lemma length_nonneg (Z X:ℝ)(hZ:1<Z):0≤length Z X:=
  Real.logb_nonneg hZ <| le_max_left _ _

def ZeroAt (Q:HeckeIdeal)(a b bΦ Bmask L M ε Z:ℝ)
    (degree:ℕ)(S:Finset (ℕ×ℕ))(C:ℝ):Prop:=
  ∀s:NaturalState Z Bmask bΦ,s.fixedModulus=Q→s.width≤M→
  ∀p:Profiles a b,∀t X₁ X₂:ℝ,0<X₁→0<X₂→X₁≤Z^L→X₂≤Z^L→
    s.plainEnergy p t X₁ X₂≤C*diagonalControl s.radial.profile*p.control S^2*
      (1+‖t‖)^degree*Z^(s.width+ε)

variable {α:Type*}[Fintype α][DecidableEq α]
variable (M:HeckeIdeal)[NeZero M]

local instance : Finite <| HeckeO⧸M:=Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H:Subgroup (HeckeO⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

variable (W:ℝ→ℂ)

def PositiveAt (bslot a b bΦ Bmask L Lslot lo hi Mcap ε κ Z:ℝ)
    (η₀:Character)(Q:HeckeIdeal)(degree:ℕ)(S:Finset (ℕ×ℕ))(C:ℝ):Prop:=
  ∀T:Finset α,∀(θ:T→RayQuotient.Characters M H)(w σ v:T→ℝ)(t height:ℝ),
    (∀i,0≤w i)→(∀i,w i≤Lslot)→(∀i,lo≤σ i)→(∀i,σ i≤hi)→
    0≤height→(∀i,|v i|≤height)→
  ∀s:NaturalState Z Bmask bΦ,s.fixedModulus=internalQ Q η₀→s.width≤Mcap→
  ∀p:Profiles a b,∀X₁ X₂:ℝ,0<X₁→0<X₂→X₁≤Z^L→X₂≤Z^L→
    length Z X₁+length Z X₂+6*κ*(∑i,w i)≤s.width→
    energy s.character s.mask 1 t (p.profile 0) (p.profile 1)
      (fun i=>primePool M H bslot <| Z^w i)
      (fun i I=>idealCoeff (relativeCharacter M H hH η₀ <| θ i) I*
        HeckePrimeAnnular.annularWeight W (Z^w i) (σ i) (v i) I)
      (fun i=>Z^w i) X₁ X₂ s.radial.keep s.radial.profile s.radial.scale≤
      C*diagonalControl s.radial.profile*p.control S^2*
        (1+|t|+height)^degree*Z^(s.width+ε)

theorem exists_positive_bottom (aslot bslot:ℝ)(haslot:0<aslot)
    (hWs:Function.support W⊆Set.Icc aslot bslot)(hW:ContDiff ℝ ∞ W)
    (a b bΦ Bmask L Lslot lo hi ε κ:ℝ)
    (ha:0<a)(hb:0≤b)(hbΦ:0<bΦ)(hmask:0≤Bmask)(hε:0<ε)(hLs:0≤Lslot)
    (hbeta:(51/100:ℝ)≤HeckeZeroSupremum.beta)(hκ:2*HeckeZeroSupremum.beta-1≤κ):
    ∃degree:ℕ,∃S:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧
      ∀η₀:Character,∀ᶠZ:ℝ in atTop,1<Z ∧ ∀Q:HeckeIdeal,Q≤M→
        PositiveAt (α:=α) M H hH W bslot a b bΦ Bmask L Lslot lo hi
          (ε/16) ε κ Z η₀ Q degree S C:=by
  have hs (T:Finset α):=CenteredMomentRayMaskedFloor.exists_positive_floor (α:=T)
    M H hH W aslot bslot haslot hWs hW a b bΦ Bmask ε Lslot lo hi κ
    ha hb hbΦ hmask hε hLs hbeta hκ
  choose J S C hC hbound using hs
  let S₀ :=Finset.univ.biUnion S
  let C₀ :=1+∑T:Finset α,C T
  have hC₀:0<C₀:=by
    have hh:=Finset.sum_nonneg fun T (_:T∈(Finset.univ:Finset (Finset α)))=>hC T |>.le
    dsimp [C₀];linarith
  refine ⟨∑T:Finset α,J T,S₀,C₀,hC₀,?_⟩
  intro η₀
  filter_upwards [(Filter.eventually_all.mpr fun T=>hbound T η₀),eventually_gt_atTop (1:ℝ)] with Z hZ hZ1
  refine ⟨hZ1,?_⟩
  intro Q hQM T θ w σ v t height hw hwL hσlo hσhi hheight hv s hQ hs p X₁ X₂ hX₁ hX₂ hcap₁ hcap₂ hcapacity
  have hh:=hZ T θ w σ v t height hw hwL hσlo hσhi hheight hv Q hQM s hQ hs (by
    linarith [length_nonneg Z X₁ hZ1,length_nonneg Z X₂ hZ1]) p X₁ X₂ hX₁ hX₂
  have hsub:S T⊆S₀:=fun x hx => Finset.mem_biUnion.mpr ⟨T,Finset.mem_univ _,hx⟩
  have hpc:p.control (S T)≤p.control S₀:=by
    unfold Profiles.control
    exact mul_le_mul (Seminorm.le_def.mp (Finset.sup_mono hsub) <| p.profile 0)
      (Seminorm.le_def.mp (Finset.sup_mono hsub) <| p.profile 1)
      (sourceControl_nonneg _ _) <| sourceControl_nonneg _ _
  have hc:C T≤C₀:=by
    have hh:=Finset.single_le_sum (fun T (_:T∈(Finset.univ:Finset (Finset α)))=>hC T |>.le)
      <| Finset.mem_univ T
    dsimp [C₀];linarith
  have hpow:(1+|t|+height)^J T≤(1+|t|+height)^(∑T:Finset α,J T):=
    pow_le_pow_right₀ (by linarith [abs_nonneg t]) <| Finset.single_le_sum (fun _ _=>Nat.zero_le _) <| Finset.mem_univ T
  have hd:=diagonalControl_nonneg s.radial.profile
  have hpt:=p.control_nonneg <| S T
  apply hh.trans
  gcongr

end OAI.SevenEighths.CenteredMomentEnergyBands

namespace OAI.SevenEighths.CenteredMomentEnergySlotHeight
open scoped Classical SchwartzMap
open HeckeFamily CenteredMomentInductionEnergy CenteredMomentRetainedEnergy
open CenteredMomentHeckeSlots CenteredMomentCommonMaskEnergy HeckePrimeAnnular
open CenteredMomentPrimeSlotShift
variable {α:Type*}[Fintype α]

lemma height_coefficient (ν:HeckeIdeal→ℂ)(W:ℝ→ℂ)(P σ freq t:ℝ)(hP:0<P)
    (I:HeckeIdeal)(hI:I≠0):
    heightCoefficient (fun J=>ν J*annularWeight W P σ freq J) t I=
      (P:ℂ)^(Complex.I*t)*(ν I*annularWeight W P σ (t+freq) I):=by
  have hh:=norm_height_split 𝒩 I P σ t freq (by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI) hP
  unfold heightCoefficient annularWeight
  trans ν I*W (𝒩 I/P)*
      (((𝒩 I/P:ℝ):ℂ)^(-HeckeDyadic.shift σ freq)*(I.absNorm:ℂ)^(Complex.I*t))
  · ring
  · rw [show (I.absNorm:ℂ)=(𝒩 I:ℂ) by simp,hh];ring

variable (η:Character)

section
variable (m A z:HeckeO)

lemma row_slot_phase (pool:HeckeIdeals)
    (β γ:HeckeIdeal→ℂ)(phase:ℂ)(t:ℝ)(he:∀I∈pool,β I=phase*γ I):
    rowSlot η m A z pool β t=phase*rowSlot η m A z pool γ t:=by
  unfold rowSlot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  rw [he I hI]
  ring

lemma positive_row_phase (W₁ W₂:ℝ→ℂ)
    (pool:α→HeckeIdeals)(β γ:α→HeckeIdeal→ℂ)(phase:α→ℂ)(P:α→ℝ)
    (t X₁ X₂:ℝ)(he:∀i I,I∈pool i→β i I=phase i*γ i I):
    positiveSlotRow η m A z W₁ W₂ pool β P t X₁ X₂=
      (∏i,phase i)*positiveSlotRow η m A z W₁ W₂ pool γ P t X₁ X₂:=by
  have hs (i:α) :=
    row_slot_phase η m A z (pool i) (β i) (γ i) (phase i) t <| he i
  unfold positiveSlotRow
  simp_rw [hs]
  rw [Finset.prod_mul_distrib]
  ring

end

variable (m A:HeckeO) (W₁ W₂:ℝ→ℂ) (pool:α→HeckeIdeals)

theorem energy_phase (β γ:α→HeckeIdeal→ℂ)(phase:α→ℂ)(P:α→ℝ)
    (t X₁ X₂:ℝ)(keep:HeckeO→Prop)(Φ:𝒮ℂ)(K:ℝ)
    (he:∀i I,I∈pool i→β i I=phase i*γ i I)(hp:∀i,‖phase i‖=1):
    energy η m A t W₁ W₂ pool β P X₁ X₂ keep Φ K=
      energy η m A t W₁ W₂ pool γ P X₁ X₂ keep Φ K:=by
  have hprod:‖∏i,phase i‖=1:=by rw [norm_prod];simp only [hp,Finset.prod_const_one]
  unfold energy
  apply tsum_congr
  intro z
  rw [positive_row_phase η m A z W₁ W₂ pool β γ phase P t X₁ X₂ he]
  simp only [norm_mul,hprod,one_mul]

theorem inherited_height_energy (ν:α→HeckeIdeal→ℂ)(W:α→ℝ→ℂ)
    (P σ freq:α→ℝ)(hP:∀i,0<P i)(hpool:∀i I,I∈pool i→I≠0)
    (t rowt X₁ X₂:ℝ)(keep:HeckeO→Prop)(Φ:𝒮ℂ)(K:ℝ):
    energy η m A rowt W₁ W₂ pool
      (fun i=>heightCoefficient (fun I=>ν i I*annularWeight (W i) (P i) (σ i) (freq i) I) t)
      P X₁ X₂ keep Φ K=
    energy η m A rowt W₁ W₂ pool
      (fun i I=>ν i I*annularWeight (W i) (P i) (σ i) (t+freq i) I)
      P X₁ X₂ keep Φ K:=by
  apply energy_phase η m A W₁ W₂ pool _ _ (fun i=>(P i:ℂ)^(Complex.I*t)) P rowt X₁ X₂ keep Φ K
  · intro i I hi
    exact height_coefficient (ν i) (W i) (P i) (σ i) (freq i) t (hP i) I <| hpool i I hi
  · intro i
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (hP i) <| Complex.I*t

end OAI.SevenEighths.CenteredMomentEnergySlotHeight

namespace OAI.SevenEighths.CenteredMomentEnergyReindex
open scoped Classical SchwartzMap
open HeckeFamily CenteredMomentInductionEnergy CenteredMomentRetainedEnergy
variable {α β:Type*}[Fintype α][Fintype β]

section
variable (e:α≃β) (η:Character)

lemma positive_reindex (m A z:HeckeO)(W₁ W₂:ℝ→ℂ)
    (pool:β→HeckeIdeals)(coeff:β→HeckeIdeal→ℂ)(P:β→ℝ)(t X₁ X₂:ℝ):
    positiveSlotRow η m A z W₁ W₂ (pool∘e) (coeff∘e) (P∘e) t X₁ X₂=
      positiveSlotRow η m A z W₁ W₂ pool coeff P t X₁ X₂:=by
  unfold positiveSlotRow
  simp only [Function.comp_apply,e.prod_comp P,
    e.prod_comp fun i=>CenteredMomentHeckeSlots.rowSlot η m A z (pool i) (coeff i) t]

theorem energy_reindex (m A:HeckeO)(W₁ W₂:ℝ→ℂ)
    (pool:β→HeckeIdeals)(coeff:β→HeckeIdeal→ℂ)(P:β→ℝ)(t X₁ X₂:ℝ)
    (keep:HeckeO→Prop)(Φ:𝒮ℂ)(K:ℝ):
    energy η m A t W₁ W₂ (pool∘e) (coeff∘e) (P∘e) X₁ X₂ keep Φ K=
      energy η m A t W₁ W₂ pool coeff P X₁ X₂ keep Φ K:=by
  unfold energy
  apply tsum_congr
  intro z
  rw [positive_reindex]

end

omit [Fintype α] [Fintype β] in
theorem energy_subset_map (e:α↪β)(T:Finset α)(η:Character)(m A:HeckeO)(W₁ W₂:ℝ→ℂ)
    (pool:β→HeckeIdeals)(coeff:β→HeckeIdeal→ℂ)(P:β→ℝ)(t X₁ X₂:ℝ)
    (keep:HeckeO→Prop)(Φ:𝒮ℂ)(K:ℝ):
    energy η m A t W₁ W₂ (fun i:T=>pool <| e i) (fun i:T=>coeff <| e i)
      (fun i:T=>P <| e i) X₁ X₂ keep Φ K=
    energy η m A t W₁ W₂ (fun i:T.map e=>pool i) (fun i:T.map e=>coeff i)
      (fun i:T.map e=>P i) X₁ X₂ keep Φ K:=
  energy_reindex (Finset.equivMap e T) η m A W₁ W₂
    (fun i:T.map e=>pool i) (fun i:T.map e=>coeff i) (fun i:T.map e=>P i)
    t X₁ X₂ keep Φ K

end OAI.SevenEighths.CenteredMomentEnergyReindex
