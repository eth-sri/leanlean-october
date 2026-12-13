module

public import OAI.NumberTheory.DirichletL.Descent.FirstDyadicLiveRadius
public import OAI.NumberTheory.DirichletL.Descent.FirstLiveCountBudget
public import OAI.NumberTheory.DirichletL.Descent.FirstDyadicOriginalBranches
public import OAI.NumberTheory.DirichletL.Descent.CommonMeasure

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic InverseFirstGlobalCaps
open InverseMomentFirstOriginalProfile InverseMomentFirstProfileUniform JointLogSeparation
open CompletedHeight
open ConcreteTraceCRT (eisEmbedding)

section
variable (om Φ:𝒮ℂ) (a b:ℝ) (ha:0<a) (hs:Function.support om⊆Set.Icc a b)
include ha hs

theorem original_dyadic_retained_energy :
    ∃(omega₁ omega₂:𝒮ℂ)(lo hi:ℝ),0<lo ∧ lo≤hi ∧
      HasCompactSupport (omega₁:ℝ→ℂ) ∧ HasCompactSupport (omega₂:ℝ→ℂ) ∧
      tsupport (omega₁:ℝ→ℂ)⊆Set.Icc lo hi ∧ tsupport (omega₂:ℝ→ℂ)⊆Set.Icc lo hi ∧
    ∀eps:ℝ,0<eps→∀J:ℕ,∃C:ℝ,0≤C ∧
    ∀{ι:Type}[DecidableEq ι](p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (hinj:Function.Injective <| spans p)
      (hcop:CoprimeSpans p)
      (_hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (_hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
      (pool:Finset ι)(Q:Finset (ι→₀ℕ))(labels:EisIdeals)
      (β:EisIdeal→(ι→₀ℕ)→ℂ)(Ψ:Eis→*ℂ)(m:Eis)(mark:(ι→₀ℕ)→Finset ι→ℂ)
      (Z M r ell V eta tau Fmax Γ K theta Benergy:ℝ)
      (_hZ:1<Z)(_hbin:2≤Z^eta)(_hM:0≤M)(_hF:r+3*ell+V≤Fmax)
      (_hQ:∀v∈Q,‖eisEmbedding <| primeProduct p v.support v‖^2≤Z^(ell+eta))
      (_hΨ:∀u,‖Ψ u‖≤1)(_hΓ:0≤Γ)(_hK:0<K)(_hB:0≤Benergy)
      (_hsf:∀I∈labels,Squarefree I)(_hn:∀I∈labels,I≠0)(_hβ:∀I∈labels,∀v∈Q,‖β I v‖≤Γ),
      let Y:=Z^(2*Fmax+15*eta+tau);
      let cutoff:=fun (q:CubeCoordinates ι) (C:Finset ι) (_I:EisIdeal) (D:Finset ι)=>firstDyadicRadius p q C D Z M r ell V eta tau;
      let W:=fun y=>normTwistedSource om theta <| y/Z^r;
      let source:=firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y;
      let keys:=liveJointKeys p source pool <| sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K;
      (∀k∈keys,∀z:Frequency×(Fin 9→ℝ),
        (Z^(firstKappa M r ell V (dyadicExponent Z <| k.1 3) (dyadicExponent Z <| k.1 0)
          (dyadicExponent Z <| k.1 2) <| dyadicExponent Z <| k.1 4)*Real.exp ((9/2:ℝ)*(eta*Real.log Z)))*
        refinedChildEnergy p hp hg hinj pool Q k.1 k.2.1 (labelGate p k.2.2) true Ψ m mark omega₁
          ((physicalScales (Z^r) k.1 k.2.1) 7)
          (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 7)
          (firstCellRadius Z M r ell V eta tau k.1 k.2.2)≤Benergy*(tripleHeight J z.1*coordinateHeight J z.2))→
      (∀k∈keys,∀z:Frequency×(Fin 9→ℝ),
        (Z^(firstKappa M r ell V (dyadicExponent Z <| k.1 3) (dyadicExponent Z <| k.1 1)
          (dyadicExponent Z <| k.1 2) <| dyadicExponent Z <| k.1 4)*Real.exp ((9/2:ℝ)*(eta*Real.log Z)))*
        refinedChildEnergy p hp hg hinj pool Q k.1 k.2.1 (labelGate p k.2.2) false Ψ m mark omega₂
          ((physicalScales (Z^r) k.1 k.2.1) 8)
          (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 8)
          (firstCellRadius Z M r ell V eta tau k.1 k.2.2)≤Benergy*(tripleHeight J z.1*coordinateHeight J z.2))→
      (Z^(-r-2*ell-V)*Z^M)*‖originalRetainedFamily p hp hcop hg pool Q labels β Ψ m mark W Φ K Y cutoff fun _=>1‖≤
        C*Γ^2*Benergy*(1+‖theta‖)^(2*InverseClippingProfiles.momentOrder J)*
          Z^((2*Fmax+15*eta+tau)*eps)*(keys.card:ℝ):=by
  let g₁:=priorityLogWindow om a b ha hs true
  let g₂:=priorityLogWindow om a b ha hs false
  let M₀:=|Real.log a|+|Real.log b|
  have hm:0≤M₀:=by dsimp [M₀];positivity
  obtain ⟨w₁,w₂,lo,hi,hlo,hlh,hw₁,hw₂,hs₁,hs₂,he⟩:=original_refined_cell_physical_budget
    g₁ g₂ Φ M₀ M₀ hm hm (priorityLogWindow_support om a b ha hs true) <| priorityLogWindow_support om a b ha hs false
  refine ⟨w₁,w₂,lo,hi,hlo,hlh,hw₁,hw₂,hs₁,hs₂,?_⟩
  intro eps heps J
  obtain ⟨Cp,Kp,hCp,hKp,hcell⟩:=he eps heps 0 J
  refine ⟨Cp*Kp,mul_nonneg hCp hKp.le,?_⟩
  intro ι _ p hp _ hg hinj hcop hc hpr pool Q labels β Ψ m mark Z M r ell V eta tau Fmax Γ K theta Benergy
    hZ hbin hM hF hQ hΨ hΓ hK hB hsf hn hβ Y cutoff W source keys hleft hright
  have hz :=zero_lt_one.trans hZ
  have hsum:=original_retained_joint_profile_bound p hp hcop hg pool Q labels β cutoff Ψ m mark
    om a b ha hs Φ K Y (Z^r) theta (Real.rpow_pos_of_pos hz _) (fun _=>1) <| by norm_num
  apply (mul_le_mul_of_nonneg_left hsum (mul_nonneg (Real.rpow_nonneg hz.le _) <| Real.rpow_nonneg hz.le _)).trans
  rw [Finset.mul_sum]
  have hpoint:∀k∈keys,
      (Z^(-r-2*ell-V)*Z^M)*‖refinedCellRows p hp hcop hg pool Q labels β cutoff Ψ m mark k.1 k.2.1 (labelGate p k.2.2)
        (positiveSource g₁ 1 <| -theta) (positiveSource g₂ 1 theta) Φ K Y <| physicalScales (Z^r) k.1 k.2.1‖≤
      (Cp*Kp)*Γ^2*Benergy*(1+‖theta‖)^(2*InverseClippingProfiles.momentOrder J)*Z^((2*Fmax+15*eta+tau)*eps):=by
    intro k hk
    let T₁:=(physicalScales (Z^r) k.1 k.2.1) 7
    let T₂:=(physicalScales (Z^r) k.1 k.2.1) 8
    have hT₁:0<T₁:=physicalScales_pos _ (Real.rpow_pos_of_pos hz _) _ _ 7
    have hT₂:0<T₂:=physicalScales_pos _ (Real.rpow_pos_of_pos hz _) _ _ 8
    have hY:0<firstCellRadius Z M r ell V eta tau k.1 k.2.2:=Real.rpow_pos_of_pos hz _
    have hl:=hleft k hk
    have hr:=hright k hk
    have heta:0≤eta:=by
      apply (Real.rpow_le_rpow_left_iff hZ).mp
      rw [Real.rpow_zero]
      linarith
    have he' := hcell p hp hg hinj hcop hc hpr pool Q labels β cutoff Ψ m mark Γ Y
      (firstCellRadius Z M r ell V eta tau k.1 k.2.2) hΨ hΓ hY hsf hn hβ k.1 k.2.1 (labelGate p k.2.2)
      (fun x hx I _=>first_dyadic_refined_cutoff p pool Q k.1 k.2.2 Z M r ell V eta tau x hx I)
      T₁ T₂ K theta (eta*Real.log Z) hT₁ hT₂ hK (mul_nonneg heta <| Real.log_nonneg hZ.le) Benergy Z M r ell V (dyadicExponent Z <| k.1 3)
      (dyadicExponent Z <| k.1 0) (dyadicExponent Z <| k.1 1) (dyadicExponent Z <| k.1 2)
      (dyadicExponent Z <| k.1 4) (dyadicExponent Z k.2.1) (dyadicExponent Z <| k.1 5) eta
      hB hz (physicalScales_rpow Z r hZ k.1 k.2.1) rfl hl hr
    have hpow:=Real.rpow_le_rpow hY.le (first_live_cell_radius_cap p hp pool Q labels Y _ Z M r ell V eta tau Fmax hZ hbin hM hF hQ k hk) heps.le
    rw [←Real.rpow_mul hz.le] at hpow
    simp only [pow_zero,div_one,norm_neg] at he'
    calc
      _ ≤ (Γ^2*Kp*Z^((2*Fmax+15*eta+tau)*eps)*Benergy)*
          (Cp*((1+‖theta‖)^InverseClippingProfiles.momentOrder J*(1+‖theta‖)^InverseClippingProfiles.momentOrder J)) :=
        le_trans he' <| by
        apply mul_le_mul_of_nonneg_right _ <| by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow <| by positivity) hB
      _=_:=by ring
  calc
    _≤_:=
      Finset.sum_le_sum hpoint
    _=_:=by simp [mul_comm]

theorem original_dyadic_retained_budget (Lcap:ℝ)(hcap:0≤Lcap)(hb:0≤b):
    ∃(omega₁ omega₂:𝒮ℂ)(lo hi:ℝ),0<lo ∧ lo≤hi ∧
      HasCompactSupport (omega₁:ℝ→ℂ) ∧ HasCompactSupport (omega₂:ℝ→ℂ) ∧
      tsupport (omega₁:ℝ→ℂ)⊆Set.Icc lo hi ∧ tsupport (omega₂:ℝ→ℂ)⊆Set.Icc lo hi ∧
    ∀eps:ℝ,0<eps→∀J:ℕ,∃C:ℝ,0≤C ∧
    ∀{ι:Type}[DecidableEq ι](p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (hinj:Function.Injective <| spans p)
      (hcop:CoprimeSpans p)
      (_hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (_hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
      (pool:Finset ι)(Q:Finset (ι→₀ℕ))(labels:EisIdeals)
      (β:EisIdeal→(ι→₀ℕ)→ℂ)(Ψ:Eis→*ℂ)(m:Eis)(mark:(ι→₀ℕ)→Finset ι→ℂ)
      (Z M r ell V eta tau Fmax Γ K theta Benergy:ℝ)
      (_hZ:2≤Z)(_hbin:2≤Z^eta)(_hM:0≤M)(_hF:r+3*ell+V≤Fmax)
      (_hQ:∀v∈Q,‖eisEmbedding <| primeProduct p v.support v‖^2≤Z^(ell+eta))
      (_hrcap:r≤Lcap)(_hellcap:ell≤Lcap)(_hF0:0≤Fmax)(_hFcap:Fmax≤Lcap)
      (_heta:0≤eta)(_heta1:eta≤1)(_htau:0≤tau)(_htau1:tau≤1)
      (_hΨ:∀u,‖Ψ u‖≤1)(_hΓ:0≤Γ)(_hK:0<K)(_hB:0≤Benergy)
      (_hsf:∀I∈labels,Squarefree I)(_hn:∀I∈labels,I≠0)(_hβ:∀I∈labels,∀v∈Q,‖β I v‖≤Γ),
      let Y:=Z^(2*Fmax+15*eta+tau);
      let cutoff:=fun (q:CubeCoordinates ι) (C:Finset ι) (_I:EisIdeal) (D:Finset ι)=>firstDyadicRadius p q C D Z M r ell V eta tau;
      let W:=fun y=>normTwistedSource om theta <| y/Z^r;
      let source:=firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y;
      let keys:=liveJointKeys p source pool <| sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K;
      (∀k∈keys,∀z:Frequency×(Fin 9→ℝ),
        (Z^(firstKappa M r ell V (dyadicExponent Z <| k.1 3) (dyadicExponent Z <| k.1 0)
          (dyadicExponent Z <| k.1 2) <| dyadicExponent Z <| k.1 4)*Real.exp ((9/2:ℝ)*(eta*Real.log Z)))*
        refinedChildEnergy p hp hg hinj pool Q k.1 k.2.1 (labelGate p k.2.2) true Ψ m mark omega₁
          ((physicalScales (Z^r) k.1 k.2.1) 7)
          (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 7)
          (firstCellRadius Z M r ell V eta tau k.1 k.2.2)≤Benergy*(tripleHeight J z.1*coordinateHeight J z.2))→
      (∀k∈keys,∀z:Frequency×(Fin 9→ℝ),
        (Z^(firstKappa M r ell V (dyadicExponent Z <| k.1 3) (dyadicExponent Z <| k.1 1)
          (dyadicExponent Z <| k.1 2) <| dyadicExponent Z <| k.1 4)*Real.exp ((9/2:ℝ)*(eta*Real.log Z)))*
        refinedChildEnergy p hp hg hinj pool Q k.1 k.2.1 (labelGate p k.2.2) false Ψ m mark omega₂
          ((physicalScales (Z^r) k.1 k.2.1) 8)
          (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 8)
          (firstCellRadius Z M r ell V eta tau k.1 k.2.2)≤Benergy*(tripleHeight J z.1*coordinateHeight J z.2))→
      (Z^(-r-2*ell-V)*Z^M)*‖originalRetainedFamily p hp hcop hg pool Q labels β Ψ m mark W Φ K Y cutoff fun _=>1‖≤
        C*Γ^2*Benergy*(1+‖theta‖)^(2*InverseClippingProfiles.momentOrder J)*
          Z^((2*Fmax+15*eta+tau)*eps+eps) :=by
  obtain ⟨w₁,w₂,lo,hi,hlo,hlh,hw₁,hw₂,hs₁,hs₂,he⟩:=original_dyadic_retained_energy om Φ a b ha hs
  refine ⟨w₁,w₂,lo,hi,hlo,hlh,hw₁,hw₂,hs₁,hs₂,?_⟩
  intro eps heps J
  obtain ⟨C,hC,henergy⟩:=he eps heps J
  obtain ⟨Cc,hCc,hcount⟩:=original_live_joint_small_power b Lcap eps hb hcap heps
  refine ⟨C*Cc,mul_nonneg hC hCc.le,?_⟩
  intro ι _ p hp _ hg hinj hcop hc hpr pool Q labels β Ψ m mark Z M r ell V eta tau Fmax Γ K theta Benergy
    hZ hbin hM hF hQ hrcap hellcap hF0 hFcap heta heta1 htau htau1 hΨ hΓ hK hB hsf hn hβ
    Y cutoff W source keys hleft hright
  have hz:0<Z:=by linarith
  have he':=henergy p hp hg hinj hcop hc hpr pool Q labels β Ψ m mark Z M r ell V eta tau Fmax Γ K theta Benergy
    (by linarith) hbin hM hF hQ hΨ hΓ hK hB hsf hn hβ hleft hright
  have hnkey:=hcount p hp hcop hg pool Q labels β cutoff Ψ m mark om Φ K Z r ell Fmax eta tau theta
    hZ hrcap hellcap hF0 hFcap heta heta1 htau htau1 hQ hn fun y hy=>(hs hy).2
  apply he'.trans
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left hnkey <| by positivity) <| by rw [Real.rpow_add hz];ring

end
open InverseMomentFirstChildWindows

theorem original_dyadic_priority_budget
    (om Φ:𝒮ℂ)(a b:ℝ)(ha:0<a)(hs:Function.support om⊆Set.Icc a b) (Lcap:ℝ)(hcap:0≤Lcap)(hb:0≤b):
    ∃(omega₁ omega₂:𝒮ℂ)(lo hi:ℝ),0<lo ∧ lo≤hi ∧
      HasCompactSupport (omega₁:ℝ→ℂ) ∧ HasCompactSupport (omega₂:ℝ→ℂ) ∧
      tsupport (omega₁:ℝ→ℂ)⊆Set.Icc lo hi ∧ tsupport (omega₂:ℝ→ℂ)⊆Set.Icc lo hi ∧
    ∀eps:ℝ,0<eps→∀J:ℕ,∃C:ℝ,0≤C ∧
    ∀{ι σ:Type}[DecidableEq ι][DecidableEq σ](p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (hinj:Function.Injective <| spans p)
      (hcop:CoprimeSpans p)
      (_hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (_hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
      (pool:Finset ι)(Q:Finset (ι→₀ℕ))(labels:EisIdeals)
      (β:EisIdeal→(ι→₀ℕ)→ℂ)(Ψ:Eis→*ℂ)(m:Eis)
      (slots:Finset σ)(lists:σ→Finset ι)(weights:σ→ι→ℂ)
      (Z M r ell V eta tau Fmax Γ K theta Benergy:ℝ)
      (_hZ:2≤Z)(_hbin:2≤Z^eta)(_hM:0≤M)(_hF:r+3*ell+V≤Fmax)
      (_hQ:∀v∈Q,‖eisEmbedding <| primeProduct p v.support v‖^2≤Z^(ell+eta))
      (_hrcap:r≤Lcap)(_hellcap:ell≤Lcap)(_hF0:0≤Fmax)(_hFcap:Fmax≤Lcap)
      (_heta:0≤eta)(_heta1:eta≤1)(_htau:0≤tau)(_htau1:tau≤1)
      (_hΨ:∀u,‖Ψ u‖≤1)(_hΓ:0≤Γ)(_hK:0<K)(_hB:0≤Benergy)
      (_hsf:∀I∈labels,Squarefree I)(_hn:∀I∈labels,I≠0)(_hβ:∀I∈labels,∀v∈Q,‖β I v‖≤Γ),
      let mark:=fun v U=>primeMark slots lists weights <| v.support∪U;
      let Y:=Z^(2*Fmax+15*eta+tau);
      let cutoff:=fun (q:CubeCoordinates ι) (C:Finset ι) (_I:EisIdeal) (D:Finset ι)=>firstDyadicRadius p q C D Z M r ell V eta tau;
      let W:=fun y=>normTwistedSource om theta <| y/Z^r;
      let source:=firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y;
      let keys:=liveJointKeys p source pool <| sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K;
      (∀k∈keys,∀z:Frequency×(Fin 9→ℝ),
        (Z^(firstKappa M r ell V (dyadicExponent Z <| k.1 3) (dyadicExponent Z <| k.1 0)
          (dyadicExponent Z <| k.1 2) <| dyadicExponent Z <| k.1 4)*Real.exp ((9/2:ℝ)*(eta*Real.log Z)))*
        globalPriorityOriginalEnergy p hg hp hinj (fun q=>q.rightExponent.support) pool
          (InverseFirstGlobalCaps.labelParentCell p pool Q (fun _ _=>1) k.1 k.2.1 k.2.2)
          (fun x=>(‖commonSelector p (fun _=>1) k.2.1 x.quotientSupport‖:ℂ))
          true Ψ m slots lists weights omega₁
          ((physicalScales (Z^r) k.1 k.2.1) 7)
          (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 7)
          (firstCellRadius Z M r ell V eta tau k.1 k.2.2)≤Benergy*(tripleHeight J z.1*coordinateHeight J z.2))→
      (∀k∈keys,∀z:Frequency×(Fin 9→ℝ),
        (Z^(firstKappa M r ell V (dyadicExponent Z <| k.1 3) (dyadicExponent Z <| k.1 1)
          (dyadicExponent Z <| k.1 2) <| dyadicExponent Z <| k.1 4)*Real.exp ((9/2:ℝ)*(eta*Real.log Z)))*
        globalPriorityOriginalEnergy p hg hp hinj (fun q=>q.leftExponent.support) pool
          (InverseFirstGlobalCaps.labelParentCell p pool Q (fun _ _=>1) k.1 k.2.1 k.2.2)
          (fun x=>(‖commonSelector p (fun _=>1) k.2.1 x.quotientSupport‖:ℂ))
          false Ψ m slots lists weights omega₂
          ((physicalScales (Z^r) k.1 k.2.1) 8)
          (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 8)
          (firstCellRadius Z M r ell V eta tau k.1 k.2.2)≤Benergy*(tripleHeight J z.1*coordinateHeight J z.2))→
      (Z^(-r-2*ell-V)*Z^M)*‖originalRetainedFamily p hp hcop hg pool Q labels β Ψ m mark W Φ K Y cutoff fun _=>1‖≤
        C*Γ^2*Benergy*(1+‖theta‖)^(2*InverseClippingProfiles.momentOrder J)*
          Z^((2*Fmax+15*eta+tau)*eps+eps) :=by
  obtain ⟨w₁,w₂,lo,hi,hlo,hlh,hw₁,hw₂,hs₁,hs₂,he⟩:=original_dyadic_retained_budget om Φ a b ha hs Lcap hcap hb
  refine ⟨w₁,w₂,lo,hi,hlo,hlh,hw₁,hw₂,hs₁,hs₂,?_⟩
  intro eps heps J
  obtain ⟨C,hC,henergy⟩:=he eps heps J
  refine ⟨C,hC,?_⟩
  intro ι σ _ _ p hp _ hg hinj hcop hc hpr pool Q labels β Ψ m slots lists weights Z M r ell V eta tau Fmax Γ K theta Benergy
    hZ hbin hM hF hQ hrcap hellcap hF0 hFcap heta heta1 htau htau1 hΨ hΓ hK hB hsf hn hβ
    mark Y cutoff W source keys hleft hright
  have hz:0<Z:=by linarith
  apply henergy p hp hg hinj hcop hc hpr pool Q labels β Ψ m mark Z M r ell V eta tau Fmax Γ K theta Benergy
    hZ hbin hM hF hQ hrcap hellcap hF0 hFcap heta heta1 htau htau1 hΨ hΓ hK hB hsf hn hβ
  · intro k hk z
    exact (mul_le_mul_of_nonneg_left (refined_child_priority p hp hg hinj hc pool Q k.1 k.2.1 k.2.2 true Ψ m slots lists weights w₁
      ((physicalScales (Z^r) k.1 k.2.1) 7)
      (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 7)
      (firstCellRadius Z M r ell V eta tau k.1 k.2.2) <| Real.rpow_pos_of_pos hz _) (mul_nonneg (Real.rpow_nonneg hz.le _) (Real.exp_pos _).le)).trans <| hleft k hk z
  · intro k hk z
    exact (mul_le_mul_of_nonneg_left (refined_child_priority p hp hg hinj hc pool Q k.1 k.2.1 k.2.2 false Ψ m slots lists weights w₂
      ((physicalScales (Z^r) k.1 k.2.1) 8)
      (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 8)
      (firstCellRadius Z M r ell V eta tau k.1 k.2.2) <| Real.rpow_pos_of_pos hz _) (mul_nonneg (Real.rpow_nonneg hz.le _) (Real.exp_pos _).le)).trans <| hright k hk z

theorem original_dyadic_full_energy
    (om:𝒮ℂ)(a b:ℝ)(ha:0<a)(hs:Function.support om⊆Set.Icc a b) (Lcap Mmax eta tau saving:ℝ)(hcap:0≤Lcap)(hMmax:0≤Mmax)(hb:0≤b)
    (heta:0≤eta)(heta1:eta≤1)(htau:0<tau)(htau1:tau≤1):
    ∃(omega₁ omega₂:𝒮ℂ)(lo hi:ℝ),0<lo ∧ lo≤hi ∧
      HasCompactSupport (omega₁:ℝ→ℂ) ∧ HasCompactSupport (omega₂:ℝ→ℂ) ∧
      tsupport (omega₁:ℝ→ℂ)⊆Set.Icc lo hi ∧ tsupport (omega₂:ℝ→ℂ)⊆Set.Icc lo hi ∧
    ∀eps:ℝ,0<eps→∀J:ℕ,∃C Czero Ctail:ℝ,0≤C ∧ 0≤Czero ∧ 0≤Ctail ∧
    ∀{ι σ:Type}[DecidableEq ι][DecidableEq σ](p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (hinj:Function.Injective <| spans p)
      (hcop:CoprimeSpans p)
      (_hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (_hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
      (pool:Finset ι)(Q:Finset (ι→₀ℕ))(labels:EisIdeals)
      (β:EisIdeal→(ι→₀ℕ)→ℂ)(Ψ:Eis→*ℂ)(m:Eis)
      (slots:Finset σ)(lists:σ→Finset ι)(weights:σ→ι→ℂ)
      (Z M r ell V Γ theta Benergy:ℝ)
      (_hZ:2≤Z)(_hbin:2≤Z^eta)(_hM:0≤M)(_hF:r+3*ell+V≤Lcap)(_hMcap:M≤Mmax)(_hell:0≤ell)(_hV:0≤V)(_hr: -eta≤r)
      (_hbZ:b≤Z^eta)(_hQpool:∀v∈Q,v.support⊆pool)
      (_hQ:∀v∈Q,‖eisEmbedding <| primeProduct p v.support v‖^2≤Z^(ell+eta))
      (_hrcap:r≤Lcap)(_hellcap:ell≤Lcap)

      (_hΨ:∀u,‖Ψ u‖≤1)(_hΓ:0≤Γ)(_hB:0≤Benergy)
      (_hsf:∀I∈labels,Squarefree I)(_hn:∀I∈labels,I≠0)(_hβ:∀I∈labels,∀v∈Q,‖β I v‖≤Γ)
      (_hlabels:∀I∈labels,𝒩 I≤Z^(V+eta))
      (_hslots:(slots:Set σ).PairwiseDisjoint lists)(_hweights:∀i∈slots,∀q∈lists i,‖weights i q‖≤1),
      let mark:=fun v U=>primeMark slots lists weights <| v.support∪U;
      let Y:=Z^(2*Lcap+15*eta+tau);
      let cutoff:=fun (q:CubeCoordinates ι) (C:Finset ι) (_I:EisIdeal) (D:Finset ι)=>firstDyadicRadius p q C D Z M r ell V eta tau;
      let W:=fun y=>normTwistedSource om theta <| y/Z^r;
      let source:=firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y;
      let keys:=liveJointKeys p source pool <| sourceSummand p hp hcop hg β cutoff Ψ m mark W rowMajorant <| Z^M;
      (∀k∈keys,∀z:Frequency×(Fin 9→ℝ),
        (Z^(firstKappa M r ell V (dyadicExponent Z <| k.1 3) (dyadicExponent Z <| k.1 0)
          (dyadicExponent Z <| k.1 2) <| dyadicExponent Z <| k.1 4)*Real.exp ((9/2:ℝ)*(eta*Real.log Z)))*
        globalPriorityOriginalEnergy p hg hp hinj (fun q=>q.rightExponent.support) pool
          (InverseFirstGlobalCaps.labelParentCell p pool Q (fun _ _=>1) k.1 k.2.1 k.2.2)
          (fun x=>(‖commonSelector p (fun _=>1) k.2.1 x.quotientSupport‖:ℂ))
          true Ψ m slots lists weights omega₁
          ((physicalScales (Z^r) k.1 k.2.1) 7)
          (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 7)
          (firstCellRadius Z M r ell V eta tau k.1 k.2.2)≤Benergy*(tripleHeight J z.1*coordinateHeight J z.2))→
      (∀k∈keys,∀z:Frequency×(Fin 9→ℝ),
        (Z^(firstKappa M r ell V (dyadicExponent Z <| k.1 3) (dyadicExponent Z <| k.1 1)
          (dyadicExponent Z <| k.1 2) <| dyadicExponent Z <| k.1 4)*Real.exp ((9/2:ℝ)*(eta*Real.log Z)))*
        globalPriorityOriginalEnergy p hg hp hinj (fun q=>q.leftExponent.support) pool
          (InverseFirstGlobalCaps.labelParentCell p pool Q (fun _ _=>1) k.1 k.2.1 k.2.2)
          (fun x=>(‖commonSelector p (fun _=>1) k.2.1 x.quotientSupport‖:ℂ))
          false Ψ m slots lists weights omega₂
          ((physicalScales (Z^r) k.1 k.2.1) 8)
          (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 8)
          (firstCellRadius Z M r ell V eta tau k.1 k.2.2)≤Benergy*(tripleHeight J z.1*coordinateHeight J z.2))→
      Z^(-r-2*ell-V)*CanonicalRowCompletion.rowFamilyEnergy labels (fun I z=>
        varyingReopenedRow p hp hcop hg pool Q (β I) Ψ m (ConcretePrimeRowBridge.idealGenerator I)
          (fun v U=>mark v U*W (primeProductNorm p U)) z) (Z^M)≤
        Czero*Γ^2*Z^(M-ell+3*eta+eps*(5*ell+2*r+7*eta))+
        C*Γ^2*Benergy*(1+‖theta‖)^(2*InverseClippingProfiles.momentOrder J)*
          Z^((2*Lcap+15*eta+tau)*eps+eps)+Ctail*Γ^2*Z^(-saving) :=by
  obtain ⟨w₁,w₂,lo,hi,hlo,hlh,hw₁,hw₂,hs₁,hs₂,he⟩:=original_dyadic_priority_budget om rowMajorant a b ha hs Lcap hcap hb
  refine ⟨w₁,w₂,lo,hi,hlo,hlh,hw₁,hw₂,hs₁,hs₂,?_⟩
  intro eps heps J
  obtain ⟨C,hC,hret⟩:=he eps heps J
  obtain ⟨Cz,Ct,hCz,hCt,hbranches⟩:=original_dyadic_zero_tail om b Mmax Lcap eta tau (saving+eta) eps
    (fun y hy=>(hs hy).2) hMmax hcap heta htau heps
  refine ⟨C,Cz,Ct,hC,hCz,hCt,?_⟩
  intro ι σ _ _ p hp _ hg hinj hcop hc hpr pool Q labels β Ψ m slots lists weights Z M r ell V Γ theta Benergy
    hZ hbin hM hF hMcap hell hV hr hbZ hQpool hQ hrcap hellcap hΨ hΓ hB hsf hn hβ hlabels hslots hweights
    mark Y cutoff W source keys hleft hright
  have hz:0<Z:=by linarith
  have hZ1:1<Z:=by linarith
  have hK:0<Z^M:=Real.rpow_pos_of_pos hz _
  have he':=original_global_physical_energy p hp hcop hg hinj hc hpr pool Q hQpool labels hn β Ψ m mark W
    (Z^M) Y hK cutoff (fun _ _ _ _ _ _ _=>Real.rpow_nonneg hz.le _)
    (fun x hx _ _=>first_dyadic_original_cap p hp pool Q Z M r ell V eta tau Lcap hZ1 hbin hM hF hQ x hx)
    (fun _=>1) <| by norm_num
  have hret':=hret p hp hg hinj hcop hc hpr pool Q labels β Ψ m slots lists weights Z M r ell V eta tau Lcap Γ
    (Z^M) theta Benergy hZ hbin hM hF hQ hrcap hellcap hcap le_rfl heta heta1 htau.le htau1 hΨ hΓ hK hB hsf hn hβ hleft hright
  obtain ⟨hz',ht'⟩:=hbranches p hp hcop hg hinj hc pool Q labels β Ψ m slots lists weights Z M r ell V Γ theta
    hZ1 hbin hM hMcap hell hV hr hF hΓ hbZ hΨ hQ hn hlabels hβ hslots hweights
  have hfactor:Z^(-r-2*ell-V)≤Z^eta:=Real.rpow_le_rpow_of_exponent_le hZ1.le <| by linarith
  have htail:Z^(-r-2*ell-V)*‖reopenedPhysicalSourceSum pool Q labels β fun q D I=>
        canonicalCubeDualTail p hp hcop hg pool q D Ψ Ψ m m (ConcretePrimeRowBridge.idealGenerator I)
          (fun U=>mark q.rightExponent U*W (primeProductNorm p U))
          (fun U=>mark q.leftExponent U*W (primeProductNorm p U)) rowMajorant (Z^M)
          <| reopenedPhysicalCutoff p q I <| cutoff q D I‖≤Ct*Γ^2*Z^(-saving):=by
    apply (mul_le_mul hfactor ht' (norm_nonneg _) (Real.rpow_nonneg hz.le _)).trans
    apply le_of_eq
    rw [show Z^eta*(Ct*Γ^2*Z^(-(saving+eta)))=(Ct*Γ^2)*(Z^eta*Z^(-(saving+eta))) by ring,
      ←Real.rpow_add hz]
    congr 2
    ring
  have hall:=mul_le_mul_of_nonneg_left he' <| Real.rpow_nonneg hz.le <| -r-2*ell-V
  linarith

open scoped ContDiff
open CompletedGauss CanonicalRowCompletion ConcretePrimeRowBridge

theorem long_frequency_profile
    {ι:Type*}(p:ι→Eis)(hp:∀i,p i≠0)
    (V:𝒮ℂ)(A:ℝ)(hV:∀s,V s≠0→|s|≤A)
    (Z r ξ:ℝ)(hZ:0<Z)(T:Finset ι) :
    frequencyTwist V ξ (columnLog p (Z^r) T)=
      normTwistedSource (radialFromLog V (V.smooth ⊤) A hV) ξ
        (primeProductNorm p T/Z^r) := by
  rw [normTwistedSource,radialFromLog_column p hp V (V.smooth ⊤) A hV _ <| Real.rpow_pos_of_pos hZ r]
  simp only [frequencyTwist_apply,columnLog]

theorem long_marked_source_eq
    {ι σ:Type*}[DecidableEq ι][DecidableEq σ]
    (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
    (hcop:CoprimeSpans p)
    (hg:∀i,goodLambda∉⟮p i⟯)
    (pool:Finset ι)(Q:Finset (ι→₀ℕ))(β:(ι→₀ℕ)→ℂ)(Ψ:Eis→*ℂ)(m f z:Eis)
    (slots:Finset σ)(lists:σ→Finset ι)(weights:σ→ι→ℂ)
    (V:𝒮ℂ)(A:ℝ)(hV:∀s,V s≠0→|s|≤A)(Z r ξ:ℝ)(hZ:0<Z) :
    varyingReopenedRow p hp hcop hg pool Q β Ψ m f
      (fun v T=>primeMark slots lists weights (T∪v.support)*
        frequencyTwist V ξ (columnLog p (Z^r) T)) z =
    varyingReopenedRow p hp hcop hg pool Q β Ψ m f
      (fun v T=>primeMark slots lists weights (v.support∪T)*
        normTwistedSource (radialFromLog V (V.smooth ⊤) A hV) ξ
          (primeProductNorm p T/Z^r)) z := by
  congr 1
  funext v T
  rw [long_frequency_profile p hp V A hV Z r ξ hZ T,Finset.union_comm T v.support]

theorem marked_long_filter
    {σ:Type*}[DecidableEq σ](S:EisIdeals)(D:ℕ)
    (Q:Finset (primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→₀ℕ))
    (Ψ:Eis→*ℂ)(m f z:Eis)(W:ℝ→ℂ)(X H₀:ℝ)(slots:Finset σ)
    (lists:σ→Finset (primePool <| InitialMeanSquare.outsideSquarefreeIdeals S D))
    (weights:σ→primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→ℂ) :
    markedReopenedCubeBin S D Q Ψ m f z W X H₀ slots lists weights=
      markedReopenedCubeBin S D (progressingCubes S D H₀ Q) Ψ m f z W X H₀ slots lists weights := by
  unfold markedReopenedCubeBin progressingCubes
  dsimp only
  symm
  apply Finset.sum_subset <| Finset.filter_subset _ _
  intro v hv hn
  simp only [show largeCubeCoefficient H₀ (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v)=0 by
    by_contra hh
    exact hn <| Finset.mem_filter.mpr ⟨hv,largeCubeCoefficient_support H₀ _ hh |>.2⟩,zero_mul]

section
variable (S:EisIdeals) (D:ℕ)
  (Q:Finset (primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→₀ℕ))

theorem long_cube_progress (Z cutoff V ell:ℝ)(hZ:1<Z)
    (hne:progressingCubes S D (Z^(cutoff-V)) Q |>.Nonempty)
    (hupper:∀v∈Q,𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v)≤
      Real.exp 1*Z^ell) :
    cutoff-1/Real.log Z≤ell+V := by
  obtain ⟨v,hv⟩:=hne
  obtain ⟨hv,hlower⟩:=Finset.mem_filter.mp hv
  have hz :=zero_lt_one.trans hZ
  have he:=Real.log_le_log (Real.rpow_pos_of_pos hz _) <| hlower.trans <| hupper v hv
  rw [Real.log_rpow hz,Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hz _).ne',
    Real.log_exp,Real.log_rpow hz] at he
  have hlog:=Real.log_pos hZ
  have hd: (cutoff-ell-V)*Real.log Z≤1:=by nlinarith
  have hh :=le_div_iff₀ hlog |>.mpr hd
  linarith

theorem long_cube_progress_with_slack
    (Z cutoff V ell eta:ℝ)(hZ:1<Z)(hlog:1≤eta*Real.log Z)
    (hne:progressingCubes S D (Z^(cutoff-V)) Q |>.Nonempty)
    (hupper:∀v∈Q,𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v)≤
      Real.exp 1*Z^ell) :
    cutoff-eta≤ell+V := by
  have h:=long_cube_progress S D Q Z cutoff V ell hZ hne hupper
  have hh :=div_le_iff₀ (Real.log_pos hZ) |>.mpr <| by simpa only [mul_comm] using hlog
  linarith

end

theorem short_sum_zero_of_label_large
    (Ψ:Eis→*ℂ)(W:ℝ→ℂ)(mark:EisIdeal→ℂ)(X Z cutoff V:ℝ)
    (hZ:1≤Z)(hV:cutoff≤V) :
    markedShortCompletedSum Ψ W X (Z^(cutoff-V)) mark=0 := by
  have ht:Z^(cutoff-V)≤1:=by
    simpa only [Real.rpow_zero] using (Real.rpow_le_rpow_of_exponent_le hZ <| show cutoff-V≤0 by linarith)
  unfold markedShortCompletedSum
  trans ∑' _ : EisIdeal,(0:ℂ)
  · apply tsum_congr
    intro I
    by_cases hi:I=0
    · subst I
      simp
    rw [ite_eq_right <| not_lt.mpr <| ht.trans <| norm_at_least_one I hi]
  · exact tsum_zero

end OAI.SevenEighths.InverseMoment
