module

public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerAllocation
public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerMass

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialEnergyCallerBranch
open scoped Classical
open CompletedGauss SecondPassArithmetic IdealMobiusDivisorSum InverseMoment
open InverseInitialArithmetic InverseInitialProfile InverseInitialEnergyCallerAllocation
open InverseInitialEnergyCallerAssigned InverseInitialQuotientGeometry InverseInitialClippedColumns
variable {ι σ:Type*} [DecidableEq ι] [DecidableEq σ]
  (p:ι→Eis)(hp:∀i,p i≠0) [MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem actual_allocated_mode_bound
    (hinj:Function.Injective <| spans p)
    (hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
    (hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
    (S:Finset <| Source (ι:=ι) 0)(u:Eisˣ)(hdiv:∀x∈S,x.divisor⊆x.common)
    (pool:Finset ι)(Ψ:Eis→*ℂ)(hΨ:∀n,‖Ψ n‖≤1)(j:Eis)
    (slots J₁ J₂:Finset σ)(lists:σ→Finset ι)(a:σ→ι→ℂ)
    (ha₁:∀i∈J₁,∀q∈lists i,‖a i q‖≤1)(ha₂:∀i∈J₂,∀q∈lists i,‖a i q‖≤1)
    (ω₁ ω₂:ℝ→ℂ)(Z D B v θ H:ℝ)(hZ:0<Z)
    (ρ:SecondRayIndex)(z:JointLogSeparation.Frequency×(Fin 6→ℝ))
    (w:Source (ι:=ι) 0→ℂ)(hw:∀x∈S,‖w x‖≤1)
    (labels:EisIdeals)(rows:Finset Eis)
    (hlabels:∀f∈labels,f≠0)(hneg:∀k∈rows,-k∈rows)
    (hchild:∀x∈S,(initialChild <| toTuple p <| sectorSource u x).2.1∈labels ∧
      (initialChild <| toTuple p <| sectorSource u x).2.2∈rows)
    (F B₁ B₂:ℝ)
    (hmoment₁:∀t∈quotientSet p <| assignedSource S J₁ J₂ lists lists,
      normalizedColumnEnergy p hp hcop hg pool (secondRayMinus Ψ ρ) (j*primaryGenerator t)
        (slots\J₁) lists a labels rows (fun f=>(idealDivisors f |>.card:ℝ)^(J₁.card+J₂.card+1))
        (childLogTest ω₁ <| -profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2 4)
        (Z^columnCenter D B v) Z F≤B₁)
    (hmoment₂:∀t∈quotientSet p <| assignedSource S J₁ J₂ lists lists,
      normalizedColumnEnergy p hp hcop hg pool (secondRayPlus Ψ ρ) (j*primaryGenerator t)
        (slots\J₂) lists a labels rows (fun f=>(idealDivisors f |>.card:ℝ)^(J₁.card+J₂.card+1))
        (childLogTest ω₂ <| profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2 5)
        (Z^columnCenter D B v) Z F≤B₂) :
    ‖∑x∈S,w x*allocatedMode p hp hcop hg u pool Ψ j slots J₁ J₂ lists a ω₁ ω₂
      Z D B v θ H x ρ z‖≤
      ‖secondRayCoefficient ρ‖*(Z^F*∑t∈quotientSet p <| assignedSource S J₁ J₂ lists lists,
        (idealDivisors t |>.card:ℝ)^(J₁.card+J₂.card))*(Real.sqrt B₁*Real.sqrt B₂) := by
  let c := fun x=>w x*modeCoefficient p hp hcop hg Ψ j Z D B v θ H x ρ z
  have hcoeff (x:Source (ι:=ι) 0)(hx:x∈S) : ‖c x‖≤‖secondRayCoefficient ρ‖ := by
    dsimp only [c]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw x hx) |>.trans
      <| modeCoefficient_norm_le p hp hcop hg hc Ψ hΨ j Z D B v θ H x ρ z
  have he := InverseInitialEnergyCallerAssignedCanonical.original_assigned_canonical_pair
    p hp hcop hg hinj hpr S u J₁ J₂ lists lists a a ha₁ ha₂ hdiv labels rows hlabels hneg hchild
    c ‖secondRayCoefficient ρ‖ (norm_nonneg _) hcoeff pool (secondRayMinus Ψ ρ) (secondRayPlus Ψ ρ) j
    (slots\J₁) (slots\J₂)
    (childLogTest ω₁ <| -profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2 4)
    (childLogTest ω₂ <| profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2 5)
    (Z^columnCenter D B v) (Z^columnCenter D B v) hZ F B₁ B₂ hmoment₁ hmoment₂
  apply le_trans (le_of_eq ?_) he
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  dsimp only [allocatedMode,c]
  ring

end OAI.SevenEighths.InverseInitialEnergyCallerBranch

namespace OAI.SevenEighths.InverseInitialEnergyCallerAllSlots
open scoped Classical
open CompletedGauss SecondPassArithmetic IdealMobiusDivisorSum InverseMoment
open InverseInitialArithmetic InverseInitialPhysicalMeasure InverseInitialEnergyCallerModes
open InverseInitialEnergyCallerSource InverseInitialProfile InverseInitialEnergyCallerAllocation
open InverseInitialEnergyCallerAssigned InverseInitialQuotientGeometry InverseInitialClippedColumns
open InverseInitialEnergyCallerBranch
variable {ι σ:Type*} [DecidableEq ι] [DecidableEq σ]
  (p:ι→Eis)(hp:∀i,p i≠0) [MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem rowMode_sum_allocations
    (hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
    (S:Finset <| Source (ι:=ι) 0)(hdiv:∀x∈S,x.divisor⊆x.common)(u:Eisˣ)
    (hu:∀x∈S,unitSector p hp hpr (sourcePoint x ∅ ∅)=u)
    (pool:Finset ι)(Ψ:Eis→*ℂ)(j:Eis)(slots:Finset σ)
    (lists:σ→Finset ι)(a:σ→ι→ℂ)(ω₁ ω₂:ℝ→ℂ)(Z D B v θ H:ℝ)
    (ρ:SecondRayIndex)(z:JointLogSeparation.Frequency×(Fin 6→ℝ))(w:Source (ι:=ι) 0→ℂ) :
    (∑x∈S,w x*rowMode p hp hcop hg hpr pool Ψ j slots lists a ω₁ ω₂ Z D B v θ H x ρ z)=
      ∑J₁∈slots.powerset,∑J₂∈slots.powerset,
        ∑x∈S,w x*allocatedMode p hp hcop hg u pool Ψ j slots J₁ J₂ lists a ω₁ ω₂
          Z D B v θ H x ρ z := by
  calc
    _=∑x∈S,∑J₁∈slots.powerset,∑J₂∈slots.powerset,
        w x*allocatedMode p hp hcop hg u pool Ψ j slots J₁ J₂ lists a ω₁ ω₂
          Z D B v θ H x ρ z := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [rowMode_eq_allocations p hp hcop hg hpr x (hdiv x hx) u <| hu x hx]
      simp only [Finset.mul_sum]
    _=_ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro J hJ
      exact Finset.sum_comm

theorem all_slots_bound (N:ℕ)(U π:ℝ)(hU:0≤U)(hπ:0<π) :
    ∃C:ℝ,0<C ∧ ∀{ι σ:Type*}[DecidableEq ι][DecidableEq σ]
      (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
      (hcop:CoprimeSpans p)
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (_hinj:Function.Injective <| spans p)
      (hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
      (_hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (S:Finset <| Source (ι:=ι) 0)(u:Eisˣ)(_hdiv:∀x∈S,x.divisor⊆x.common)
      (_hu:∀x∈S,unitSector p hp hpr (sourcePoint x ∅ ∅)=u)
      (pool:Finset ι)(Ψ:Eis→*ℂ)(_hΨ:∀n,‖Ψ n‖≤1)(j:Eis)
      (slots:Finset σ)(_hslots:slots.card≤N)(lists:σ→Finset ι)(a:σ→ι→ℂ)
      (_ha:∀i∈slots,∀q∈lists i,‖a i q‖≤1)
      (ω₁ ω₂:ℝ→ℂ)(Z D B v θ H R:ℝ)(_hZ:1≤Z)(_hR:R≤U)
      (_hn:∀t∈quotientSet p S,𝒩 t≤Z^R)
      (ρ:SecondRayIndex)(z:JointLogSeparation.Frequency×(Fin 6→ℝ))
      (w:Source (ι:=ι) 0→ℂ)(_hw:∀x∈S,‖w x‖≤1)
      (labels:EisIdeals)(rows:Finset Eis)
      (_hlabels:∀f∈labels,f≠0)(_hneg:∀k∈rows,-k∈rows)
      (_hchild:∀x∈S,(initialChild <| toTuple p <| sectorSource u x).2.1∈labels ∧
        (initialChild <| toTuple p <| sectorSource u x).2.2∈rows)
      (F E:ℝ)(_hE:0≤E)
      (_hmoment:∀J₁∈slots.powerset,∀J₂∈slots.powerset,
        ∀t∈quotientSet p <| assignedSource S J₁ J₂ lists lists,
        normalizedColumnEnergy p hp hcop hg pool (secondRayMinus Ψ ρ) (j*primaryGenerator t)
          (slots\J₁) lists a labels rows (fun f=>(idealDivisors f |>.card:ℝ)^(J₁.card+J₂.card+1))
          (childLogTest ω₁ <| -profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2 4)
          (Z^columnCenter D B v) Z F≤E ∧
        normalizedColumnEnergy p hp hcop hg pool (secondRayPlus Ψ ρ) (j*primaryGenerator t)
          (slots\J₂) lists a labels rows (fun f=>(idealDivisors f |>.card:ℝ)^(J₁.card+J₂.card+1))
          (childLogTest ω₂ <| profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2 5)
          (Z^columnCenter D B v) Z F≤E),
      ‖∑x∈S,w x*rowMode p hp hcop hg hpr pool Ψ j slots lists a ω₁ ω₂
        Z D B v θ H x ρ z‖≤C*‖secondRayCoefficient ρ‖*Z^(F+R+π)*E := by
  obtain ⟨C,hC,hmass⟩ := InverseInitialEnergyCallerMass.assigned_quotient_mass (2*N) U π hU hπ
  refine ⟨C*4^N,by positivity,?_⟩
  intro ι σ _ _ p hp _ hcop hg hinj hpr hc S u hdiv hu pool Ψ hΨ j slots hslots lists a ha ω₁ ω₂
    Z D B v θ H R hZ hR hn ρ z w hw labels rows hlabels hneg hchild F E hE hmoment
  have hZp := zero_lt_one.trans_le hZ
  let bound := C*‖secondRayCoefficient ρ‖*Z^(F+R+π)*E
  have hb (J₁:Finset σ)(hJ₁:J₁∈slots.powerset)(J₂:Finset σ)(hJ₂:J₂∈slots.powerset) :
      ‖∑x∈S,w x*allocatedMode p hp hcop hg u pool Ψ j slots J₁ J₂ lists a ω₁ ω₂
        Z D B v θ H x ρ z‖≤bound := by
    have h₁ := Finset.mem_powerset.mp hJ₁
    have h₂ := Finset.mem_powerset.mp hJ₂
    have he := actual_allocated_mode_bound p hp hcop hg hinj hpr hc S u hdiv pool Ψ hΨ j
      slots J₁ J₂ lists a (fun i hi=>ha i <| h₁ hi) (fun i hi=>ha i <| h₂ hi) ω₁ ω₂
      Z D B v θ H hZp ρ z w hw labels rows hlabels hneg hchild F E E
      (fun t ht=>hmoment J₁ hJ₁ J₂ hJ₂ t ht |>.1)
      fun t ht=>hmoment J₁ hJ₁ J₂ hJ₂ t ht |>.2
    rw [Real.mul_self_sqrt hE] at he
    have hJ : J₁.card+J₂.card≤2*N := by
      have := Finset.card_le_card h₁ |>.trans hslots
      have := Finset.card_le_card h₂ |>.trans hslots
      omega
    have hm := hmass p hp S J₁ J₂ lists lists hJ Z R hZ hR hn
    apply he.trans
    calc
      _≤‖secondRayCoefficient ρ‖*(Z^F*(C*Z^(R+π)))*E := by gcongr
      _=bound := by dsimp only [bound];rw [add_assoc F R π,Real.rpow_add hZp F <| R+π];ring
  rw [rowMode_sum_allocations p hp hcop hg hpr S hdiv u hu]
  calc
    _ ≤ ∑_J₁∈slots.powerset,∑_J₂∈slots.powerset,bound :=
      le_trans (norm_sum_le _ _ |>.trans
      <| Finset.sum_le_sum fun J hJ=>norm_sum_le _ _) <| Finset.sum_le_sum fun J₁ hJ₁=>Finset.sum_le_sum fun J₂ hJ₂=>hb J₁ hJ₁ J₂ hJ₂
    _=(4:ℝ)^slots.card*bound := by
      simp only [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [show (4:ℝ)=2*2 by norm_num,mul_pow]
      ring
    _ ≤ _ :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hslots) <| by dsimp [bound];positivity) <| by dsimp [bound];ring

end OAI.SevenEighths.InverseInitialEnergyCallerAllSlots

namespace OAI.SevenEighths.InverseInitialEnergyCallerUnits
open scoped Classical
open CompletedGauss SecondPassArithmetic IdealMobiusDivisorSum InverseMoment
open InverseInitialArithmetic InverseInitialPhysicalMeasure InverseInitialEnergyCallerModes
open InverseInitialEnergyCallerSource InverseInitialProfile InverseInitialQuotientGeometry
open InverseInitialClippedColumns

local instance initialEnergyUnits : Fintype Eisˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

variable {ι σ:Type*} [DecidableEq ι] [DecidableEq σ]
  (p:ι→Eis)(hp:∀i,p i≠0) [MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

section
variable (hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)

def sourceSector
    (S:Finset <| Source (ι:=ι) 0)(u:Eisˣ) : Finset <| Source (ι:=ι) 0 :=
  S.filter fun x=>unitSector p hp hpr (sourcePoint x ∅ ∅)=u

omit [MaximalSpans p] in
theorem sourceSector_partition
    (S:Finset <| Source (ι:=ι) 0)(f:Source (ι:=ι) 0→ℂ) :
    (∑x∈S,f x)=∑u:Eisˣ,∑x∈sourceSector p hp hpr S u,f x :=
  Finset.sum_fiberwise S (fun x=>unitSector p hp hpr <| sourcePoint x ∅ ∅) f |>.symm

end

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem quotientSet_mono {J:ℕ}{S T:Finset <| Source (ι:=ι) J}(hst:S⊆T) :
    quotientSet p S⊆quotientSet p T := Finset.image_subset_image hst

theorem unit_sector_card : Fintype.card Eisˣ=6 := by
  simpa using PrimaryIdealUnitReindex.card_units_eq_six

theorem all_units_bound (N:ℕ)(U π:ℝ)(hU:0≤U)(hπ:0<π) :
    ∃C:ℝ,0<C ∧ ∀{ι σ:Type*}[DecidableEq ι][DecidableEq σ]
      (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
      (hcop:CoprimeSpans p)
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (_hinj:Function.Injective <| spans p)
      (hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
      (_hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (S:Finset <| Source (ι:=ι) 0)(_hdiv:∀x∈S,x.divisor⊆x.common)
      (pool:Finset ι)(Ψ:Eis→*ℂ)(_hΨ:∀n,‖Ψ n‖≤1)(j:Eis)
      (slots:Finset σ)(_hslots:slots.card≤N)(lists:σ→Finset ι)(a:σ→ι→ℂ)
      (_ha:∀i∈slots,∀q∈lists i,‖a i q‖≤1)
      (ω₁ ω₂:ℝ→ℂ)(Z D B v θ H R:ℝ)(_hZ:1≤Z)(_hR:R≤U)
      (_hn:∀t∈quotientSet p S,𝒩 t≤Z^R)
      (ρ:SecondRayIndex)(z:JointLogSeparation.Frequency×(Fin 6→ℝ))
      (w:Source (ι:=ι) 0→ℂ)(_hw:∀x∈S,‖w x‖≤1)
      (labels:EisIdeals)(rows:Finset Eis)
      (_hlabels:∀f∈labels,f≠0)(_hneg:∀k∈rows,-k∈rows)
      (_hchild:∀x∈S,(initialChild <| toTuple p <| sectorSource (unitSector p hp hpr <| sourcePoint x ∅ ∅) x).2.1∈labels ∧
        (initialChild <| toTuple p <| sectorSource (unitSector p hp hpr <| sourcePoint x ∅ ∅) x).2.2∈rows)
      (F E:ℝ)(_hE:0≤E)
      (_hmoment:∀J₁∈slots.powerset,∀J₂∈slots.powerset,
        ∀t∈quotientSet p S,
        normalizedColumnEnergy p hp hcop hg pool (secondRayMinus Ψ ρ) (j*primaryGenerator t)
          (slots\J₁) lists a labels rows (fun f=>(idealDivisors f |>.card:ℝ)^(J₁.card+J₂.card+1))
          (childLogTest ω₁ <| -profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2 4)
          (Z^columnCenter D B v) Z F≤E ∧
        normalizedColumnEnergy p hp hcop hg pool (secondRayPlus Ψ ρ) (j*primaryGenerator t)
          (slots\J₂) lists a labels rows (fun f=>(idealDivisors f |>.card:ℝ)^(J₁.card+J₂.card+1))
          (childLogTest ω₂ <| profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2 5)
          (Z^columnCenter D B v) Z F≤E),
      ‖∑x∈S,w x*rowMode p hp hcop hg hpr pool Ψ j slots lists a ω₁ ω₂
        Z D B v θ H x ρ z‖≤C*‖secondRayCoefficient ρ‖*Z^(F+R+π)*E := by
  obtain ⟨C,hC,hbound⟩ := InverseInitialEnergyCallerAllSlots.all_slots_bound N U π hU hπ
  refine ⟨6*C,by positivity,?_⟩
  intro ι σ _ _ p hp _ hcop hg hinj hpr hc S hdiv pool Ψ hΨ j slots hslots lists a ha ω₁ ω₂
    Z D B v θ H R hZ hR hn ρ z w hw labels rows hlabels hneg hchild F E hE hmoment
  have hb (u:Eisˣ) :
      ‖∑x∈sourceSector p hp hpr S u,w x*rowMode p hp hcop hg hpr pool Ψ j slots lists a ω₁ ω₂
        Z D B v θ H x ρ z‖≤C*‖secondRayCoefficient ρ‖*Z^(F+R+π)*E := by
    have hs : sourceSector p hp hpr S u⊆S := Finset.filter_subset _ _
    apply hbound p hp hcop hg hinj hpr hc (sourceSector p hp hpr S u) u
      (fun x hx=>hdiv x <| hs hx) (fun x hx=>Finset.mem_filter.mp hx |>.2)
      pool Ψ hΨ j slots hslots lists a ha ω₁ ω₂ Z D B v θ H R hZ hR
      (fun t ht=>hn t <| quotientSet_mono p hs ht) ρ z w
      (fun x hx=>hw x <| hs hx) labels rows hlabels hneg
      (fun x hx=>by
        have hh := hchild x <| hs hx
        rw [Finset.mem_filter.mp hx |>.2] at hh
        exact hh) F E hE
    intro J₁ hJ₁ J₂ hJ₂ t ht
    exact hmoment J₁ hJ₁ J₂ hJ₂ t
      <| quotientSet_mono p hs <| InverseInitialEnergyCallerMass.assigned_quotient_subset
        p (sourceSector p hp hpr S u) J₁ J₂ lists lists ht
  rw [sourceSector_partition p hp hpr S]
  exact le_trans
    (norm_sum_le _ _)
    <| le_of_le_of_eq
      (Finset.sum_le_sum fun u _=>hb u)
      <| by simp only [Finset.sum_const,Finset.card_univ,unit_sector_card,nsmul_eq_mul];norm_num;ring

end OAI.SevenEighths.InverseInitialEnergyCallerUnits

namespace OAI.SevenEighths.InverseInitialEnergyCallerRays
open scoped Classical
open CompletedGauss SecondPassArithmetic IdealMobiusDivisorSum InverseMoment
open InverseInitialArithmetic InverseInitialPhysicalMeasure InverseInitialEnergyCallerModes
open InverseInitialEnergyCallerSource InverseInitialProfile InverseInitialQuotientGeometry
open InverseInitialClippedColumns
variable {ι σ:Type*} [DecidableEq ι] [DecidableEq σ]
  (p:ι→Eis)(hp:∀i,p i≠0) [MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem all_rays_bound (N:ℕ)(U π:ℝ)(hU:0≤U)(hπ:0<π) :
    ∃C:ℝ,0<C ∧ ∀{ι σ:Type*}[DecidableEq ι][DecidableEq σ]
      (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
      (hcop:CoprimeSpans p)
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (_hinj:Function.Injective <| spans p)
      (hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
      (_hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (S:Finset <| Source (ι:=ι) 0)(_hdiv:∀x∈S,x.divisor⊆x.common)
      (pool:Finset ι)(Ψ:Eis→*ℂ)(_hΨ:∀n,‖Ψ n‖≤1)(j:Eis)
      (slots:Finset σ)(_hslots:slots.card≤N)(lists:σ→Finset ι)(a:σ→ι→ℂ)
      (_ha:∀i∈slots,∀q∈lists i,‖a i q‖≤1)
      (ω₁ ω₂:ℝ→ℂ)(Z D B v θ H R:ℝ)(_hZ:1≤Z)(_hR:R≤U)
      (_hn:∀t∈quotientSet p S,𝒩 t≤Z^R)
      (z:JointLogSeparation.Frequency×(Fin 6→ℝ))
      (w:Source (ι:=ι) 0→ℂ)(_hw:∀x∈S,‖w x‖≤1)
      (labels:EisIdeals)(rows:Finset Eis)
      (_hlabels:∀f∈labels,f≠0)(_hneg:∀k∈rows,-k∈rows)
      (_hchild:∀x∈S,(initialChild <| toTuple p <| sectorSource (unitSector p hp hpr <| sourcePoint x ∅ ∅) x).2.1∈labels ∧
        (initialChild <| toTuple p <| sectorSource (unitSector p hp hpr <| sourcePoint x ∅ ∅) x).2.2∈rows)
      (F E:ℝ)(_hE:0≤E)
      (_hmoment:∀ρ:SecondRayIndex,∀J₁∈slots.powerset,∀J₂∈slots.powerset,
        ∀t∈quotientSet p S,
        normalizedColumnEnergy p hp hcop hg pool (secondRayMinus Ψ ρ) (j*primaryGenerator t)
          (slots\J₁) lists a labels rows (fun f=>(idealDivisors f |>.card:ℝ)^(J₁.card+J₂.card+1))
          (childLogTest ω₁ <| -profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2 4)
          (Z^columnCenter D B v) Z F≤E ∧
        normalizedColumnEnergy p hp hcop hg pool (secondRayPlus Ψ ρ) (j*primaryGenerator t)
          (slots\J₂) lists a labels rows (fun f=>(idealDivisors f |>.card:ℝ)^(J₁.card+J₂.card+1))
          (childLogTest ω₂ <| profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2 5)
          (Z^columnCenter D B v) Z F≤E),
      ‖∑x∈S,∑ρ:SecondRayIndex,w x*rowMode p hp hcop hg hpr pool Ψ j slots lists a ω₁ ω₂
        Z D B v θ H x ρ z‖≤C*Z^(F+R+π)*E := by
  obtain ⟨C,hC,hbound⟩ := InverseInitialEnergyCallerUnits.all_units_bound N U π hU hπ
  let A := ∑ρ:SecondRayIndex,‖secondRayCoefficient ρ‖
  have hA : 0≤A := Finset.sum_nonneg fun _ _=>norm_nonneg _
  refine ⟨C*(1+A),mul_pos hC <| by linarith,?_⟩
  intro ι σ _ _ p hp _ hcop hg hinj hpr hc S hdiv pool Ψ hΨ j slots hslots lists a ha ω₁ ω₂
    Z D B v θ H R hZ hR hn z w hw labels rows hlabels hneg hchild F E hE hmoment
  have hb (ρ:SecondRayIndex) := hbound p hp hcop hg hinj hpr hc S hdiv pool Ψ hΨ j
    slots hslots lists a ha ω₁ ω₂ Z D B v θ H R hZ hR hn ρ z w hw labels rows
    hlabels hneg hchild F E hE <| hmoment ρ
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ρ:SecondRayIndex,C*‖secondRayCoefficient ρ‖*Z^(F+R+π)*E :=
      le_trans (norm_sum_le _ _) <| Finset.sum_le_sum fun ρ _=>hb ρ
    _=C*A*Z^(F+R+π)*E := by simp only [←Finset.sum_mul,←Finset.mul_sum,A]
  gcongr;linarith

end OAI.SevenEighths.InverseInitialEnergyCallerRays
