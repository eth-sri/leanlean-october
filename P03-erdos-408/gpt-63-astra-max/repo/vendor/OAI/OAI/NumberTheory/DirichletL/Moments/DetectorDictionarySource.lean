module

public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionaryRelativeSlots
public import OAI.NumberTheory.DirichletL.Detector.DetectorMomentData
public import OAI.NumberTheory.DirichletL.Hecke.DetectorFiberPartition
public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionaryUniformTests

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentDetectorDictionary

section
open scoped Classical ComplexConjugate
open HeckeFamily HeckeDyadic HeckeRowClosure HeckeInverseAmplification
open HeckeDetectorCoefficientTransfer CenteredMomentRetainedEnergy CenteredMomentPrimeSlot
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (M : HeckeIdeal) (H : Subgroup (HeckeO⧸M)ˣ)

theorem source_plain_pair_norm (η χ ψ : Character) (m u : HeckeO) (reverse : Bool)
    (hrow : ∀n,elementCoeff ψ n=CanonicalRowCompletion.rowTwist (elementHom η) m 1 (1*u) n)
    (hc : ∀I : HeckeIdeal,idealCoeff χ I=if reverse then conj <| idealCoeff ψ I else idealCoeff ψ I)
    (hmLam : ConcretePrimeRowBridge.goodLambda∣m) (hMm : M≤⟮m⟯)
    (W₁ W₂ : ℝ→ℂ) (V : ι→ℝ→ℂ) (b P : ι→ℝ) (external : ι→ℂ)
    (X₁ X₂ σ t : ℝ) (hX₁ : 0<X₁) (hX₂ : 0<X₂) (hP : ∀i,0<P i)
    (hη : ∀i,∀J∈primePool M H (b i) <| P i,V i (𝒩 J/P i)≠0→IsCoprime J η.modulus) :
    ‖polynomial χ false W₁ X₁ σ t*polynomial χ false W₂ X₂ σ t*
      ∏i,HeckePrimeRow.canonicalPrimeAmplitude M H u (V i) (b i) (P i) (external i)‖ =
    ‖positiveSlotRow η m 1 u
      (twistProfile (orientedProfile reverse W₁) σ <| orientedFrequency reverse t)
      (twistProfile (orientedProfile reverse W₂) σ <| orientedFrequency reverse t)
      (fun i=>primePool M H (b i) <| P i)
      (fun i=>physicalSlotCoefficient η (V i) (P i) <| external i) P 0 X₁ X₂‖ := by
  rw [positiveSlotRow_eq_product η ψ m 1 u hrow _ _ _ _ P _ _ _ _ hX₁ hX₂ hP]
  simp only [norm_mul,norm_prod]
  rw [norm_of_oriented_coefficients χ ψ reverse hc false W₁ X₁ σ t hX₁,
    norm_of_oriented_coefficients χ ψ reverse hc false W₂ X₂ σ t hX₂]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [physical_slot_conj M H η m u hmLam hMm (V i) (b i) (P i) (external i) (hP i) <| hη i,RCLike.norm_conj]

theorem momentData_plain_pair_norm
    (η χ : Character) (u : FreeRow) (reverse : Bool)
    (hc : ∀I : HeckeIdeal,idealCoeff χ I=if reverse then
      conj <| idealCoeff (ProbeHighRowFamily.momentData η |>.character <| ProbeHighRowFamily.momentElement u) I
      else idealCoeff (ProbeHighRowFamily.momentData η |>.character <| ProbeHighRowFamily.momentElement u) I)
    (hMm : M≤⟮ProbeHighRowFamily.rowMaskElement⟯)
    (W₁ W₂ : ℝ→ℂ) (V : ι→ℝ→ℂ) (b P : ι→ℝ) (external : ι→ℂ)
    (X₁ X₂ σ t : ℝ) (hX₁ : 0<X₁) (hX₂ : 0<X₂) (hP : ∀i,0<P i)
    (hη : ∀i,∀J∈primePool M H (b i) <| P i,V i (𝒩 J/P i)≠0→IsCoprime J η.modulus) :
    ‖polynomial χ false W₁ X₁ σ t*polynomial χ false W₂ X₂ σ t*
      ∏i,HeckePrimeRow.canonicalPrimeAmplitude M H u.val (V i) (b i) (P i) (external i)‖ =
    ‖positiveSlotRow η ProbeHighRowFamily.rowMaskElement 1 u.val
      (twistProfile (orientedProfile reverse W₁) σ <| orientedFrequency reverse t)
      (twistProfile (orientedProfile reverse W₂) σ <| orientedFrequency reverse t)
      (fun i=>primePool M H (b i) <| P i)
      (fun i=>physicalSlotCoefficient η (V i) (P i) <| external i) P 0 X₁ X₂‖ := by
  apply source_plain_pair_norm M H η χ
    (ProbeHighRowFamily.momentData η |>.character <| ProbeHighRowFamily.momentElement u)
    ProbeHighRowFamily.rowMaskElement u.val reverse _ hc (dvd_mul_left _ _) hMm
    W₁ W₂ V b P external X₁ X₂ σ t hX₁ hX₂ hP hη
  intro n
  simpa only [ProbeHighRowFamily.momentData,ProbeHighRowFamily.momentElement,one_mul] using
    ProbeHighRowFamily.momentData η |>.character_spec (ProbeHighRowFamily.momentElement u) n

end

section
open scoped Classical ComplexConjugate
open HeckeFamily HeckeDyadic HeckeInverseAmplification HeckeDetectorCoefficientTransfer
open HeckeDetectorRawFiber HeckeDetectorRowwisePolynomial HeckeDetectorDyadicProfiles
open CenteredMomentRetainedEnergy CenteredMomentPrimeSlot ProbeHighRowFamily
variable {M : HeckeIdeal} {H : Subgroup (HeckeO⧸M)ˣ} {Label Slot : Type*}
  {U a ε tstar T allowance : ℝ} {i : ℕ}

variable (F : Fiber M H Label Slot U a ε tstar T allowance i) (η : Character)
  (hdata : F.rowData=momentData η) (hMm : M≤⟮rowMaskElement⟯) (hU : 0<U)
  (selected : Finset Slot) (j k : ℕ) (σ t : ℝ)

def detectorPositiveRow (u : FreeRow) : ℂ :=
  positiveSlotRow η rowMaskElement 1 u.val
    (twistProfile (orientedProfile F.reverse <| (logProfile^[j]) positiveAnnular) σ <| orientedFrequency F.reverse t)
    (twistProfile (orientedProfile F.reverse <| (logProfile^[k]) positiveAnnular) σ <| orientedFrequency F.reverse t)
    (fun s : selected=>primePool M H (F.upper s.val) <| U^F.widths s.val)
    (fun s : selected=>physicalSlotCoefficient η (F.profile s.val) (U^F.widths s.val) <| F.external s.val)
    (fun s : selected=>U^F.widths s.val) 0 (U^F.m) <| U^F.m

include hdata hMm hU in
theorem fiber_plain_energy_eq
    (hη : ∀s∈selected,∀J∈primePool M H (F.upper s) <| U^F.widths s,
      F.profile s (𝒩 J/U^F.widths s)≠0→IsCoprime J η.modulus) :
    (∑u∈F.rows,‖polynomial (F.family u F.label) false ((logProfile^[j]) positiveAnnular) (U^F.m) σ t*
      polynomial (F.family u F.label) false ((logProfile^[k]) positiveAnnular) (U^F.m) σ t*
        F.physicalProduct selected u‖^2)=
      ∑u∈F.rows,‖detectorPositiveRow F η selected j k σ t u‖^2 := by
  apply Finset.sum_congr rfl
  intro u hu
  congr 1
  have hc := F.row_coeff u hu
  rw [hdata] at hc
  have he := momentData_plain_pair_norm M H η (F.family u F.label) u F.reverse hc hMm
    ((logProfile^[j]) positiveAnnular) ((logProfile^[k]) positiveAnnular)
    (fun s : selected=>F.profile s.val) (fun s =>F.upper s.val)
    (fun s =>U^F.widths s.val) (fun s =>F.external s.val)
    (U^F.m) (U^F.m) σ t (Real.rpow_pos_of_pos hU _) (Real.rpow_pos_of_pos hU _)
    (fun s=>Real.rpow_pos_of_pos hU _) fun s=>hη s.val s.property
  rw [Finset.prod_coe_sort selected fun s=>HeckePrimeRow.canonicalPrimeAmplitude M H u.val
    (F.profile s) (F.upper s) (U^F.widths s) <| F.external s] at he
  exact he

end
open scoped Classical Topology
open Filter HeckeFamily ProbeHighRowFamily ProbePhysical CenteredMomentPrimeSlot

lemma source_product_le_rowMask (S : HeckeIdeals)
    (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S) :
    (∏P∈S,P)≤⟮rowMaskElement⟯ := by
  apply Ideal.dvd_iff_le.mp
  have hne : (⟮ConcretePrimeRowBridge.goodLambda⟯:HeckeIdeal)≠⟮(2:HeckeO)⟯ := by
    intro he
    have hh : CanonicalQuadraticSieve.badPrime false=CanonicalQuadraticSieve.badPrime true := he
    cases (CanonicalQuadraticSieve.badPrime_injective hh)
  have hd := Finset.prod_dvd_prod_of_subset CanonicalQuadraticSieve.fixedBadPrimes S (fun P =>P) hbad
  have he : (∏P∈CanonicalQuadraticSieve.fixedBadPrimes,P)=⟮rowMaskElement⟯ := by
    change (∏P∈({⟮ConcretePrimeRowBridge.goodLambda⟯,⟮(2:HeckeO)⟯} : HeckeIdeals),P)=_
    rw [Finset.prod_pair hne]
    unfold rowMaskElement
    rw [←Ideal.span_singleton_mul_span_singleton]
    exact mul_comm _ _
  rwa [he] at hd

variable (M : HeckeIdeal) [NeZero M]

local instance : Finite <| HeckeO⧸M := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne M

variable (H : Subgroup (HeckeO⧸M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

section
variable (S : HeckeIdeals) (hS : ∀P∈S,Prime P) (η : Character)

def sourceMomentBase :
    Sum Bool (RayQuotient.Characters M H)→Character :=
  Sum.elim (fun b=>if b then fixedSourcePrincipal S hS else η.inverse.excludePrimes S hS)
    fun θ=>HeckeRayQuotient.character M H hH θ |>.inverse

lemma sourceMomentData_base (j : Sum Bool <| RayQuotient.Characters M H) :
    sourceMomentData M H hH S hS η j=momentData (sourceMomentBase M H hH S hS η j) := by
  rcases j with b|θ
  · cases b <;> rfl
  · rfl

end

theorem eventually_source_slots_coprime {N : ℕ}
    (S : HeckeIdeals) (hS : ∀P∈S,Prime P) (η : Character)
    (ell : Fin N→ℝ) (hell : ∀i,0<ell i) (a : ℝ) (ha : 0<a) :
    ∀ᶠZ : ℝ in atTop,∀j : Sum Bool <| RayQuotient.Characters M H,∀i : Fin N,
      ∀d : ℝ,d≠0→∀(W : ℝ→ℂ)(b : ℝ),Function.support W⊆Set.Ici a→
      ∀P∈primePool M H b <| (Z^d)^(ell i/d),
        W (𝒩 P/(Z^d)^(ell i/d))≠0→
          IsCoprime P (sourceMomentBase M H hH S hS η j).modulus := by
  have he : ∀ᶠZ : ℝ in atTop,∀j : Sum Bool <| RayQuotient.Characters M H,∀i : Fin N,
      ∀(W : ℝ→ℂ)(b : ℝ),Function.support W⊆Set.Ici a→
      ∀P∈primePool M H b <| Z^ell i,W (𝒩 P/Z^ell i)≠0→
        IsCoprime P (sourceMomentBase M H hH S hS η j).modulus := by
    apply Filter.eventually_all.mpr
    intro j
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [eventually_primePool_power_coprime (sourceMomentBase M H hH S hS η j)
      a (ell i) ha (hell i)] with Z hz
    exact hz M H
  filter_upwards [he,eventually_ge_atTop (0:ℝ)] with Z hz hZ
  intro j i d hd W b hs
  rw [show (Z^d)^(ell i/d)=Z^ell i by
    rw [←Real.rpow_mul hZ,mul_div_cancel₀ _ hd]]
  exact hz j i W b hs

end OAI.SevenEighths.CenteredMomentDetectorDictionary
