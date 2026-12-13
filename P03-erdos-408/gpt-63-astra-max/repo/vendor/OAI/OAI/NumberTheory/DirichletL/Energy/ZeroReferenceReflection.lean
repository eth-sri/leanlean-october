module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowChild
public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowControl
public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowWindow
public import OAI.NumberTheory.DirichletL.Energy.ReferenceHomogeneousError

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyZeroReferenceChild
open scoped Classical SchwartzMap
open HeckeFamily HeckeDyadic QuadraticInitialBound CenteredMomentEnergyProfiles
open CenteredMomentEnergyState CenteredMomentEnergyBands CenteredMomentEnergyReferenceLowBands
open CenteredMomentEnergyReferenceLowChild CenteredMomentEnergyReferenceState
open CenteredMomentEnergyReferenceChild CenteredMomentEnergyReferenceChildProfiles
open CenteredMomentInductionEnergy CenteredMomentOriginalRadialComparison
open CenteredMomentAllocatedNaturalRadial CenteredMomentScaleSupremum
open CenteredMomentSectorLocalization

lemma independent_energy {Z Bmask bΦ a b:ℝ}(s:NaturalState Z Bmask bΦ)
    (hB:0≤Bmask)(ha:0<a)(W₁ W₂:𝒮ℂ)
    (hs₁:Function.support (W₁:ℝ→ℂ)⊆Set.Icc a b)
    (hs₂:Function.support (W₂:ℝ→ℂ)⊆Set.Icc a b)
    (t₁ t₂ X₁ X₂:ℝ)(hX₁:0<X₁)(hX₂:0<X₂):
    radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false W₁ X₁ 0 t₁*
      polynomial (naturalCharacter s.character z) false W₂ X₂ 0 t₂)
      (effectiveState s).radial.keep s.radial.profile s.radial.scale=
    (unitBudgetState s hB).plainEnergy (independentProfiles ha W₁ W₂ hs₁ hs₂ t₁ t₂) 0 X₁ X₂:=by
  have hh:=independent_child_energy s ha W₁ W₂ hs₁ hs₂ (∅:Finset (Fin 0))
    (fun _=>∅) (fun _ _=>0) (fun _=>1) t₁ t₂ X₁ X₂ hX₁ hX₂ <| by simp
  simpa only [Finset.prod_empty,mul_one,energy,NaturalState.plainEnergy,
    CenteredMomentRetainedEnergy.positiveSlotRow,Fintype.prod_empty,
    unitBudgetState,unpuncturedState,NaturalState.mask,effectiveState,effectiveRadial] using hh

variable (a b bΦ Bmask L Mcap ε Z:ℝ) (Q:HeckeIdeal) (degree:ℕ) (S:Finset (ℕ×ℕ)) (C:ℝ)
  (hlow:ZeroLowAt Q a b bΦ Bmask L Mcap ε Z degree S C) (hB:0≤Bmask) (ha:0<a) (hlo:a≤1/4)
  (hhi:1≤b) (s:NaturalState Z Bmask bΦ) (hQ:s.fixedModulus=Q) (hs:s.width≤Mcap)
include hlow hB hQ hs

theorem independent_from_low (W₁ W₂:𝒮ℂ)
    (hs₁:Function.support (W₁:ℝ→ℂ)⊆Set.Icc a b)
    (hs₂:Function.support (W₂:ℝ→ℂ)⊆Set.Icc a b)
    (t₁ t₂ X₁ X₂:ℝ)(hX₁:0<X₁)(hX₂:0<X₂)(hc₁:X₁≤Z^L)(hc₂:X₂≤Z^L)
    (hsmall:length Z X₁+length Z X₂≤5*s.width/6):
    radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false W₁ X₁ 0 t₁*
      polynomial (naturalCharacter s.character z) false W₂ X₂ 0 t₂)
      (effectiveState s).radial.keep s.radial.profile s.radial.scale≤
      C*diagonalControl s.radial.profile*
        ((independentProfiles ha W₁ W₂ hs₁ hs₂ t₁ t₂).control S)^2*Z^(s.width+ε):=by
  rw [independent_energy s hB ha W₁ W₂ hs₁ hs₂ t₁ t₂ X₁ X₂ hX₁ hX₂]
  simpa only [unitBudgetState,unpuncturedState,NaturalState.width,
    norm_zero,add_zero,one_pow,mul_one,effectiveState,effectiveRadial] using (hlow (unitBudgetState s hB) hQ hs
      (independentProfiles ha W₁ W₂ hs₁ hs₂ t₁ t₂) 0 X₁ X₂ hX₁ hX₂ hc₁ hc₂ hsmall)

theorem reflected_from_low
    (Wshort:𝒮ℂ)(hsW:Function.support (Wshort:ℝ→ℂ)⊆Set.Icc a b)
    (j k:Fin 2)(v t X₁ X₂:ℝ)(hX₁:0<X₁)(hX₂:0<X₂)(hc₁:X₁≤Z^L)(hc₂:X₂≤Z^L)
    (hsmall:length Z X₁+length Z X₂≤5*s.width/6):
    radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false
      (scaleTest (fun y:ℝ=>(annulus y:ℂ)) j) X₁ 0 (-2*Real.pi*v)*
      polynomial (naturalCharacter s.character z) false (scaleTest Wshort k) X₂ 0 t)
      (effectiveState s).radial.keep s.radial.profile s.radial.scale≤
      C*diagonalControl s.radial.profile*
        ((reflectionProfiles ha hlo hhi Wshort hsW j k v t).control S)^2*Z^(s.width+ε):=by
  have hh:=independent_from_low a b bΦ Bmask L Mcap ε Z Q degree S C hlow hB ha s hQ hs
    (derivativeChoice (annulusSeed a b hlo hhi).profile j) (derivativeChoice Wshort k)
    (derivativeChoice_support _ _ _ (annulusSeed a b hlo hhi).support j)
    (derivativeChoice_support _ _ _ hsW k) (-2*Real.pi*v) t X₁ X₂ hX₁ hX₂ hc₁ hc₂ hsmall
  have he:((annulusSeed a b hlo hhi).profile:ℝ→ℂ)=(fun y:ℝ=>(annulus y:ℂ)):=
    funext annulusTemplate_apply
  simpa only [derivativeChoice_apply,he,reflectionProfiles] using hh

end OAI.SevenEighths.CenteredMomentEnergyZeroReferenceChild

namespace OAI.SevenEighths.CenteredMomentEnergyZeroReferenceMoments
open scoped Classical SchwartzMap
open HeckeFamily HeckeDyadic QuadraticInitialBound CenteredMomentEnergyState
open CenteredMomentEnergyBands CenteredMomentEnergyReferenceLowBands
open CenteredMomentEnergyReferenceState CenteredMomentEnergyZeroReferenceChild
open CenteredMomentEnergyReferenceLowControl CenteredMomentOriginalRadialComparison
open CenteredMomentAllocatedNaturalRadial CenteredMomentFiniteProfileExceptional
open CenteredMomentScaleSupremum CenteredMomentSectorLocalization

theorem reflected_uniform (a b:ℝ)(ha:0<a)(hlo:a≤1/4)(hhi:1≤b)
    (S:Finset (ℕ×ℕ)):
    ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃D:ℝ,0<D ∧
    ∀(bΦ Bmask L Mcap ε Z:ℝ)(Q:HeckeIdeal)(degree:ℕ)(C:ℝ),0≤C →
    ZeroLowAt Q a b bΦ Bmask L Mcap ε Z degree S C → 0≤Bmask →
    ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=Q → s.width≤Mcap →
    ∀(Wshort:𝒮ℂ)(_hsW:Function.support (Wshort:ℝ→ℂ)⊆Set.Icc a b)
      (j k:Fin 2)(v t X₁ X₂:ℝ),0<X₁ → 0<X₂ → X₁≤Z^L → X₂≤Z^L →
    length Z X₁+length Z X₂≤5*s.width/6 →
    radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false
      (scaleTest (fun y:ℝ=>(annulus y:ℂ)) j) X₁ 0 (-2*Real.pi*v)*
      polynomial (naturalCharacter s.character z) false (scaleTest Wshort k) X₂ 0 t)
      (effectiveState s).radial.keep s.radial.profile s.radial.scale≤
      C*diagonalControl s.radial.profile*D*sourceControl T Wshort^2*
        (1+|t|)^(2*n)*Z^(s.width+ε)*(1+‖v‖)^(2*n):=by
  obtain ⟨n,T,D,hD,hd⟩:=reflected_child_control a b ha hlo hhi S 0
  refine ⟨n,T,D,hD,?_⟩
  intro bΦ Bmask L Mcap ε Z Q degree C hC hlow hB s hQ hs
    Wshort hsW j k v t X₁ X₂ hX₁ hX₂ hc₁ hc₂ hsmall
  have hh:=reflected_from_low a b bΦ Bmask L Mcap ε Z Q degree S C hlow hB ha hlo hhi
    s hQ hs Wshort hsW j k v t X₁ X₂ hX₁ hX₂ hc₁ hc₂ hsmall
  have hb:=hd Wshort hsW j k v t 0 <| le_refl 0
  simp only [add_zero,zero_add,pow_zero,mul_one] at hb
  have hp:0≤C*diagonalControl s.radial.profile:=mul_nonneg hC <| by
    unfold diagonalControl
    positivity
  have hz:0≤Z^(s.width+ε):=Real.rpow_pos_of_pos (zero_lt_one.trans_le s.base_ge_one) _ |>.le
  have hmul:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hp) hz
  apply hh.trans
  convert hmul using 1 ; ring

end OAI.SevenEighths.CenteredMomentEnergyZeroReferenceMoments

namespace OAI.SevenEighths.CenteredMomentEnergyZeroReferenceReflection
open scoped Classical SchwartzMap
open Filter HeckeFamily HeckeDyadic QuadraticInitialBound CenteredMomentEnergyState
open CenteredMomentEnergyBands CenteredMomentEnergyReferenceLowBands
open CenteredMomentEnergyReferenceState CenteredMomentEnergyZeroReferenceMoments
open CenteredMomentEnergyReferenceLowWindow CenteredMomentEnergyReferenceHomogeneous
open CenteredMomentNaturalRowSource CenteredMomentOriginalRadialComparison
open CenteredMomentAllocatedNaturalRadial CenteredMomentFiniteProfileExceptional

theorem reference_from_low
    (a b bΦ epsilon xi saving Lreflect:ℝ)
    (ha:0<a)(hlo:a≤1/4)(hhi:1≤b)(hbΦ:0<bΦ)(hepsilon:0<epsilon)(hxi:0<xi)
    (B:ℕ)(hB:2≤B)(S:Finset (ℕ×ℕ)):
    ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃Dchild:ℝ,0<Dchild ∧
    ∃nlong:ℕ,∃Slong:Finset (ℕ×ℕ),∃C D:ℝ,0<C ∧ 0<D ∧
      ∀ᶠ Z:ℝ in atTop,1<Z ∧
      ∀(Bmask L Mcap ε:ℝ)(Q:HeckeIdeal)(degree:ℕ)(K:ℝ),0≤K →
      ZeroLowAt Q a b bΦ Bmask L Mcap ε Z degree S K → 0≤Bmask →
      ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=Q → s.width≤Mcap →
      ∀(Wlong Wshort:𝒮ℂ),
      Function.support (Wlong:ℝ→ℂ)⊆Set.Icc a b →
      Function.support (Wshort:ℝ→ℂ)⊆Set.Icc a b →
      ∀(t along bshort:ℝ),s.width≤Lreflect+along →
      max 0 (s.width-along+xi)≤L → bshort≤L →
      max 0 (s.width-along+xi)+length Z (Z^bshort)≤5*s.width/6 →
      let E:=K*diagonalControl s.radial.profile*Dchild*(sourceControl T Wshort)^2*
        (1+|t|)^(2*n)*Z^(s.width+ε);
      radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false Wlong (Z^along) 0 t *
        polynomial (naturalCharacter s.character z) false Wshort (Z^bshort) 0 t)
        (effectiveState s).radial.keep s.radial.profile s.radial.scale ≤
        C*(max 1 <| (fixedConductorFactor:ℝ)*bΦ*Z^s.width)^epsilon *
          (sourceControl Slong Wlong)^2*(1+‖t‖)^(2*nlong)*
          (1+2*(max 0 (s.width-along+xi)*Real.log Z))*E +
        D*(max 1 <| (fixedConductorFactor:ℝ)*bΦ*Z^s.width)^(2*epsilon)*
          (sourceControl Slong Wlong)^2*(1+‖t‖)^(2*nlong)*Z^(-2*saving)*
          radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false Wshort (Z^bshort) 0 t)
            (effectiveState s).radial.keep s.radial.profile s.radial.scale:=by
  obtain ⟨n,T,Dchild,hDc,hchild⟩:=reflected_uniform a b ha hlo hhi S
  obtain ⟨nlong,Slong,C,D,hC,hD,href⟩:=natural_reference_reflection_homogeneous
    a b bΦ epsilon xi saving Lreflect ha (by linarith) hbΦ hepsilon hxi B n hB
  refine ⟨n,T,Dchild,hDc,nlong,Slong,C,D,hC,hD,?_⟩
  filter_upwards [href] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro Bmask L Mcap ε Q degree K hK hlow hBmask s hQ hs
    Wlong Wshort hsLong hsShort t along bshort hlength hL hbshort hsmall
  dsimp only
  have hh:=hZ.2 Bmask s Wlong Wshort hsLong hsShort (Fin 0) ∅
    (fun _=>∅) (fun _ _=>0) (fun _=>1) t along bshort
    (K*diagonalControl s.radial.profile*Dchild*(sourceControl T Wshort)^2*
      (1+|t|)^(2*n)*Z^(s.width+ε)) hlength
  simp only [Finset.prod_empty,mul_one] at hh
  apply hh
  · have hz :=zero_lt_one.trans hZ.1
    have hd:0≤diagonalControl s.radial.profile:=by unfold diagonalControl; positivity
    positivity
  · intro v j k x hx
    have hwindow:=reflection_window_length Z (max 0 <| s.width-along+xi) x hZ.1 (le_max_left _ _) hx
    exact hchild bΦ Bmask L Mcap ε Z Q degree K hK hlow hBmask s hQ hs Wshort hsShort
      j k v t (Real.exp x) (Z^bshort) (Real.exp_pos _) (Real.rpow_pos_of_pos (zero_lt_one.trans hZ.1) _)
      (hwindow.2.trans <| Real.rpow_le_rpow_of_exponent_le hZ.1.le hL)
      (Real.rpow_le_rpow_of_exponent_le hZ.1.le hbshort)
      <| by linarith [hwindow.1]

end OAI.SevenEighths.CenteredMomentEnergyZeroReferenceReflection
