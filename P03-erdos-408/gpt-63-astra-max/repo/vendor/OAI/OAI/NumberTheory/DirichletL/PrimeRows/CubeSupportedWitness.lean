module

public import OAI.NumberTheory.DirichletL.PrimeRows.CubeCommonProfile
public import OAI.NumberTheory.DirichletL.Hecke.DetectorSupportedWitness

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

section
open scoped Classical Topology
open Filter UniqueFactorizationMonoid HeckeFamily HeckeInverseAmplification ProbePhysical
open CanonicalQuadraticSieve CanonicalRowCompletion

variable (η : Character)

def targetPrincipalSupport : HeckeIdeals :=
  normalizedFactors (η.modulus*⟮rowMaskElement⟯*⟮(72:HeckeO)⟯) |>.toFinset

lemma targetPrincipalSupport_prime : ∀P∈targetPrincipalSupport η,Prime P := fun P hP => prime_of_normalized_factor P <| Multiset.mem_toFinset.mp hP

lemma inverse_target_elementCoeff (u : FreeRow) (n : HeckeO) :
    elementCoeff (targetRow η u).inverse n=
      rowTwist (HeckeRowClosure.elementHom <| fixedSourcePrincipal ∅ (by simp) |>.product η.inverse)
        rowMaskElement 1 u.val n := by
  rw [elementCoeff_inverse]
  unfold targetRow
  rw [elementCoeff_product,elementCoeff_inverse,mul_inv_rev,inv_inv,rawRow_elementCoeff]
  change elementCoeff (fixedSourcePrincipal ∅ <| by simp) n *
    idealRowHom (rowMaskElement^6*1^4*u.val) ⟮n⟯ * (elementCoeff η n)⁻¹=
    elementCoeff (fixedSourcePrincipal ∅ (by simp) |>.product η.inverse) n *
      idealRowHom (rowMaskElement^6*1^4*u.val) ⟮n⟯
  rw [elementCoeff_product,elementCoeff_inverse]
  ring

theorem principal_target_row_norm_bound (u : FreeRow)
    (hs : Supported ⟮u.val⟯) (hp : (targetRow η u).residue=1) :
    rowNorm u≤(HeckeExceptionalRows.bound <| targetPrincipalSupport η:ℝ) := by
  obtain ⟨v,hv⟩ := exists_supported_primary_unit u.val hs
  let r := (v:HeckeO)*u.val
  have hspan :=
    Ideal.span_singleton_mul_left_unit v.isUnit u.val
  have hr := hspan.symm ▸ hs
  have hx : (1:HeckeO)^4*u.val=(v⁻¹:HeckeOˣ).val*λ₀^0*(2:HeckeO)^0*r := by simp [r]
  let η0 := fixedSourcePrincipal ∅ (by simp) |>.product η.inverse
  have hmod : η0.modulus=η.modulus := by
    change (1:HeckeIdeal)⊓η.modulus=η.modulus
    simp
  have hfixed := HeckeRowNonprincipal.principal_row_fixed_support η0 (targetRow η u).inverse
    rowMaskElement 1 u.val rowMaskElement_ne_zero (dvd_mul_left _ _) (dvd_mul_right _ _)
    v⁻¹ 0 0 r hr hv hx (inverse_target_elementCoeff η u) (by
      change (targetRow η u).residue⁻¹=1
      rw [hp,inv_one]) fun P _=>hspan.symm ▸ u.property.2 P
  rw [hmod] at hfixed
  have hn := HeckeExceptionalRows.row_norm_bound (targetPrincipalSupport η) (targetPrincipalSupport_prime η) hfixed
  rw [hspan] at hn
  unfold rowNorm
  exact_mod_cast hn

theorem excluded_target_nonprincipal_eventually (d : ℝ) (hd : 0<d) :
    ∀ᶠ Z : ℝ in atTop,∀u : FreeRow,Z^d≤rowNorm u →
      Supported ⟮u.val⟯ → ∀S : HeckeIdeals,∀hS : ∀P∈S,Prime P,
      (targetRow η u |>.excludePrimes S hS).residue≠1 := by
  filter_upwards [(tendsto_rpow_atTop hd).eventually
    (eventually_gt_atTop (HeckeExceptionalRows.bound <| targetPrincipalSupport η:ℝ))]
    with Z hZ u hu hs S hS
  intro hp
  exact not_lt_of_ge (principal_target_row_norm_bound η u hs <| HeckeFiniteDeletion.principal_iff_of_mask _ _ (excludePrimes_mask (targetRow η u) S hS) |>.mp hp) <| hZ.trans_le hu

end

section
open scoped Classical Topology
open Filter HeckeFamily HeckeInverseAmplification ProbePhysical
variable (M : HeckeIdeal) [NeZero M]

local instance : Finite <| HeckeO ⧸ M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H : Subgroup (HeckeO ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

variable (S : HeckeIdeals)

def sourceConductorConstant (η : Character) : ℕ :=
  conductorConstant*(∏P∈S,P).absNorm*(η.modulus.absNorm+1)+conductorConstant*M.absNorm

theorem source_ray_conductor (hS : ∀P∈S,Prime P)
    (η : Character) (u : FreeRow) (j : Sum Bool <| RayQuotient.Characters M H) :
    (sourceDetectorFamily S hS η u (rayCubeFamily M H hH u) j).modulus.absNorm≤
      sourceConductorConstant M S η*(⟮u.val⟯:HeckeIdeal).absNorm := by
  cases j with
  | inl b =>
    cases b with
    | false =>
      apply targetRow_excluded_conductor S hS η u |>.trans
      unfold sourceConductorConstant
      ring_nf
      omega
    | true =>
      apply rowCharacter_conductor S hS u |>.trans
      unfold sourceConductorConstant
      ring_nf
      omega
  | inr θ =>
    apply ProbeRayCharacterFamily.raw_twisted_conductor M H hH u θ |>.trans
    unfold sourceConductorConstant
    ring_nf
    omega

theorem source_ray_nonprincipal_eventually (hS : SourceExclusions S)
    (hmax : ∀P∈S,P.IsMaximal) (η : Character) (d : ℝ) (hd : 0<d) :
    ∀ᶠ Z : ℝ in atTop,∀U : ℝ,∀u∈rowBand (Z^d) U,
      (calibrationForSet S hmax).residueMonoid u.val≠0 →
      ∀j,(sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u) j).residue≠1 := by
  filter_upwards [excluded_target_nonprincipal_eventually η d hd,
    ProbeRayCharacterFamily.large_supported_twists_eventually M d hd] with Z htarget hray
  intro U u hu hc j
  have hs := calibration_nonzero_supported S hmax hS.bad u.val hc
  have hnorm := mem_rowBand.mp hu |>.2.1
  cases j with
  | inl b =>
    cases b with
    | false => exact htarget u hnorm hs S hS.prime
    | true => exact calibrated_row_nonprincipal S hS.prime hmax hS.bad u (mem_rowBand.mp hu).1 hc
  | inr θ => apply hray <;> assumption

theorem source_ray_conductor_eventually (hS : ∀P∈S,Prime P)
    (η : Character) (ν : ℝ) (hν : 0<ν) :
    ∀ᶠ Z : ℝ in atTop,∀(u : FreeRow) (d : ℝ),rowNorm u≤Z^(d-ν) →
      ∀j,(sourceDetectorFamily S hS η u (rayCubeFamily M H hH u) j |>.modulus.absNorm:ℝ)≤Z^d := by
  filter_upwards [(HeckeDyadic.constant_absorbed_eventually (sourceConductorConstant M S η:ℝ) ν hν),eventually_gt_atTop (0:ℝ)] with Z hC hZ
  intro u d hu j
  have hq : (sourceDetectorFamily S hS η u (rayCubeFamily M H hH u) j |>.modulus.absNorm:ℝ)≤
      (sourceConductorConstant M S η:ℝ)*rowNorm u := by
    unfold rowNorm
    exact_mod_cast source_ray_conductor M H hH S hS η u j
  apply hq.trans
  exact le_of_le_of_eq (mul_le_mul hC hu (by unfold rowNorm;positivity) <| Real.rpow_nonneg hZ.le _) <| by rw [←Real.rpow_add hZ];simp

end
open scoped Classical Topology
open Filter HeckeFamily HeckeInverseAmplification ProbePhysical HeckeDetectorSupportedWitness
variable (M : HeckeIdeal) [NeZero M]

local instance : Finite <| HeckeO ⧸ M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H : Subgroup (HeckeO ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)
variable (S : HeckeIdeals) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal) (η : Character)

theorem supported_witnesses_from_source_cube (dmin dmax τ ε e κ heightCost margin : ℝ) (I : ℕ)
    (hdmin : 0<dmin) (hdmax : dmin≤dmax) (hτ : 0<τ)
    (hτzero : τ<dmin/2) (hτheight : 4*τ<dmin*heightCost)
    (hε : 0<ε) (he : 0<e) (he' : e<1/1000) (hκ : 0<κ) (hκ' : κ≤1) (hheightCost : 0≤heightCost)
    (hmargin : 0<margin)
    (hbudget : 12*e*((22 : ℝ)+2)+8*κ+2*heightCost≤ε/2) :
    ∀ᶠ Z : ℝ in atTop,∀ d : ℝ,dmin≤d → d≤dmax →
      ∀ (U : ℝ) (rows : Finset FreeRow),rows⊆rowBand (Z ^ᵣ (1/100)) U →
      (∀u∈rows,(calibrationForSet S hmax).residueMonoid u.val≠0) →
      (∀u∈rows,rowNorm u≤Z^(d-margin)) →
      let χ := fun u : rows => sourceDetectorFamily S hS.prime η u.val <| rayCubeFamily M H hH u.val
      ∀(a : ℝ) (i : ℕ),i≤I → 51/100<a → a≤1 →
        (∀u : rows,detectorMaximum (χ u) (3*(i+1 : ℕ)*Z^τ)<a+2*e) →
        (∀u : rows,a≤detectorMaximum (χ u) ((3*i : ℕ)*Z^τ)) →
        ∀ tstar : ℝ,1≤tstar → tstar≤3/2 →
          Nonempty (∀u : rows,SupportedWitness (χ u) (Z^d) a ε tstar (Z^τ)
            ((Z^d)^(τ/(2*dmax))) i) := by
  obtain ⟨Z0,hdet⟩ := actual_supported_witness_family dmin dmax τ ε e κ heightCost I
    hdmin hdmax hτ hτzero hτheight hε he he' hκ hκ' hheightCost hbudget
  filter_upwards [eventually_ge_atTop Z0,
    source_ray_nonprincipal_eventually M H hH S hS hmax η (1/100) (by norm_num),
    source_ray_conductor_eventually M H hH S hS.prime η margin hmargin] with Z hZ hnp hcond
  intro d hd hd' U rows hrows hcal hrow
  dsimp only
  intro a i hi ha ha' hnext hcurrent tstar ht ht'
  let χ := fun u : rows => sourceDetectorFamily S hS.prime η u.val <| rayCubeFamily M H hH u.val
  have hχ : ∀u j,(χ u j).residue≠1 := fun u=>hnp U u.val (hrows u.property) <| hcal u.val u.property
  have heq (u : rows) := detectorMaximum_eq_nonprincipal (χ u) <| hχ u
  exact hdet Z hZ d hd hd' χ hχ a i hi ha ha'
    (fun u=>by rw [←heq u];exact hnext u)
    (fun u=>by rw [←heq u];exact hcurrent u)
    (fun u=>hcond u.val d <| hrow u.val u.property) tstar ht ht'

end OAI.SevenEighths.ProbeHighRowFamily
