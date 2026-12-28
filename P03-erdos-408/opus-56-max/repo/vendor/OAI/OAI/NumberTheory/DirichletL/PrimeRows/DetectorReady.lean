module

public import OAI.NumberTheory.DirichletL.PrimeRows.TargetPrincipal

@[expose] public noncomputable section

namespace OAI

open Filter

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical

variable (M : Ideal O) [NeZero M]

local instance : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

def sourceConductorConstant (S : Finset (Ideal O)) (η : Character)  :=
  conductorConstant*(∏P∈S,P).absNorm*(η.modulus.absNorm+1)+conductorConstant*M.absNorm

theorem source_ray_conductor (S) (hS : ∀P∈S,Prime P)
    (η) (u) (j : Sum Bool (RayQuotient.Characters M H)) :
    (sourceDetectorFamily S hS η u (rayCubeFamily M H hH u) j).modulus.absNorm≤
      sourceConductorConstant M S η*(Ideal.span {u.val}:Ideal O).absNorm := by
  cases j with
  | inl b =>
    cases b with
    | false =>
      apply (targetRow_excluded_conductor S hS η u).trans
      unfold sourceConductorConstant
      ring_nf
      omega
    | true =>
      apply (rowCharacter_conductor S hS u).trans
      unfold sourceConductorConstant
      ring_nf
      omega
  | inr θ =>
    apply (ProbeRayCharacterFamily.raw_twisted_conductor M H hH u θ).trans
    unfold sourceConductorConstant
    ring_nf
    omega

variable (S : Finset (Ideal O))

theorem source_ray_nonprincipal_eventually (hS : SourceExclusions S)
    (hmax : ∀P∈S,P.IsMaximal) (η) (d : ℝ) (hd : 0<d) :
    ∀ᶠ Z : ℝ in atTop,∀U : ℝ,∀u∈rowBand (Z^d) U,
      (calibrationForSet S hmax).residueMonoid u.val≠0 →
      ∀j,(sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u) j).residue≠1 := by
  filter_upwards [show ∀ᶠ Z : ℝ in atTop,∀u : FreeRow,Z^d≤rowNorm u → OAI.CanonicalQuadraticSieve.Supported (Ideal.span {u.val}) → ∀S : Finset (Ideal O),∀hS : ∀P∈S,Prime P, ((targetRow η u).excludePrimes S hS).residue≠1 by
      filter_upwards [(tendsto_rpow_atTop hd).eventually
        (eventually_gt_atTop (HeckeExceptionalRows.bound (targetPrincipalSupport η):ℝ))]
        with Z hZ u hu hs S hS
      intro hp
      have hp' := (HeckeFiniteDeletion.principal_iff_of_mask _ _ (excludePrimes_mask (targetRow η u) S hS)).mp hp
      exact not_lt_of_ge (by
          obtain ⟨v,hv⟩ := OAI.CanonicalRowCompletion.exists_supported_primary_unit u.val hs
          let r : O := v*u.val
          have hspan := Ideal.span_singleton_mul_left_unit v.isUnit u.val
          let η0 := (fixedSourcePrincipal ∅ (by simp)).product η.inverse
          have hfixed := HeckeRowNonprincipal.principal_row_fixed_support η0 (targetRow η u).inverse
            rowMaskElement 1 u.val rowMaskElement_ne_zero (dvd_mul_left _ _) (dvd_mul_right _ _)
            v⁻¹ 0 0 r (hspan.symm ▸ hs) hv (by simp [r]) (by
                intro n
                rw [elementCoeff_inverse]
                unfold targetRow
                rw [elementCoeff_product,elementCoeff_inverse,mul_inv_rev,inv_inv,rawRow_elementCoeff]
                change elementCoeff (fixedSourcePrincipal ∅ (by simp)) n *
                  OAI.CanonicalRowCompletion.idealRowHom (rowMaskElement^6*1^4*u.val) (Ideal.span {n}) * (elementCoeff η n)⁻¹=
                  elementCoeff ((fixedSourcePrincipal ∅ (by simp)).product η.inverse) n *
                    OAI.CanonicalRowCompletion.idealRowHom (rowMaskElement^6*1^4*u.val) (Ideal.span {n})
                rw [elementCoeff_product,elementCoeff_inverse]
                ring) (by
                change (targetRow η u).residue⁻¹=1
                rw [hp',inv_one]) (fun P _=>hspan.symm ▸ u.property.2 P)
          rw [show η0.modulus=η.modulus by
              change 1⊓η.modulus=η.modulus
              simp] at hfixed
          have hn := HeckeExceptionalRows.row_norm_bound (targetPrincipalSupport η) (by
              intro P hP
              exact UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)) hfixed
          rw [hspan] at hn
          unfold rowNorm
          exact_mod_cast hn) (hZ.trans_le hu),
    ProbeRayCharacterFamily.large_supported_twists_eventually M d hd] with Z htarget hray
  intro U u hu hc j
  have hs := calibration_nonzero_supported S hmax hS.bad u.val hc
  have hnorm := (mem_rowBand.mp hu).2.1
  cases j with
  | inl b =>
    cases b with
    | false => exact htarget u hnorm hs S hS.prime
    | true => exact calibrated_row_nonprincipal S hS.prime hmax hS.bad u (mem_rowBand.mp hu).1 hc
  | inr θ => exact hray u hnorm hs H hH θ

theorem source_ray_conductor_eventually (hS : ∀P∈S,Prime P)
    (η) (ν) (hν : 0<ν) :
    ∀ᶠ Z : ℝ in atTop,∀(u : FreeRow) (d : ℝ),rowNorm u≤Z^(d-ν) →
      ∀j, (sourceDetectorFamily S hS η u (rayCubeFamily M H hH u) j).modulus.absNorm ≤Z^d := by
  filter_upwards [HeckeDyadic.constant_absorbed_eventually (sourceConductorConstant M S η) ν hν,eventually_gt_atTop 0] with Z hC hZ
  intro u d hu j
  apply (show (sourceDetectorFamily S hS η u (rayCubeFamily M H hH u) j).modulus.absNorm ≤ sourceConductorConstant M S η *rowNorm u by
      unfold rowNorm
      exact_mod_cast source_ray_conductor M H hH S hS η u j).trans
  calc
    _ ≤ _ := mul_le_mul hC hu (by unfold rowNorm;positivity) (Real.rpow_nonneg hZ.le _)
    _ = _ := by rw [←Real.rpow_add hZ];simp
