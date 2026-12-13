module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationChildSourceCaps
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalPhysicalSaving
public import OAI.NumberTheory.DirichletL.Moments.SourceInputTailUniform

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstChildProfileControl
open scoped Classical
open HeckeFamily CenteredMomentCommonRadialData CenteredMomentCommonProfile
open CenteredMomentCommonAllocationSum CenteredMomentEligibleEnergy
open CenteredMomentAmplificationChildInput CenteredMomentCommonRadialPointwise
open CenteredMomentCommonExceptionalCost CenteredMomentAllocatedDetectorAmplitude
open CenteredMomentFiniteProfileExceptional CenteredMomentFiniteProfileExceptionalPhysical
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable (s : Input ι)

def mass : ℝ := ∏ i,s.M i

omit [DecidableEq ι] in
lemma mass_one : 1≤mass s :=
  Finset.one_le_prod₀ fun i _=>s.M_ge_one i

omit [DecidableEq ι] in
lemma mass_nonneg : 0≤mass s := zero_le_one.trans <| mass_one s

omit [DecidableEq ι] in
lemma child_mass (C R : HeckeIdeal) (B : actualAllocations s.pools C)
    (τ : Character) (t : ℝ) : mass (child s C R B τ t)≤mass s := by
  change (∏i:liveIndices B.val,s.M i.val)≤∏i,s.M i
  rw [Finset.prod_coe_sort]
  exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
    (fun i _=>zero_le_one.trans <| s.M_ge_one i) fun i _ _=>s.M_ge_one i

end

omit [DecidableEq ι] in
lemma child_card (B : CenteredMomentAddedZeroUniform.Tuple ι) :
    Fintype.card (liveIndices B)≤Fintype.card ι := by
  simpa using Finset.card_le_card <| Finset.subset_univ <| liveIndices B

section
variable (s : Input ι)

omit [DecidableEq ι] in
lemma slot_control_bound (b : ℝ) (hb : 1≤b) (hu : s.upper≤b) :
    slotControl s.toData≤(128*b)^Fintype.card ι*mass s^2 := by
  have hpoint (i : ι) : max 1 (128*max 0 (s.hi i)*s.M i)≤128*b*s.M i := by
    apply max_le
    · have hM:=s.M_ge_one i
      nlinarith
    · apply mul_le_mul_of_nonneg_right _ <| zero_le_one.trans <| s.M_ge_one i
      exact mul_le_mul_of_nonneg_left (max_le (by linarith) <| s.upper_ge i |>.trans hu) <| by norm_num
  exact le_of_eq_of_le rfl <| le_of_le_of_eq (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i (_:i∈Finset.univ)=>by positivity)
      fun i (_:i∈Finset.univ)=>hpoint i) <| mass_nonneg s) <| by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
      unfold mass
      ring

variable (N : ℕ) (b A : ℝ) (hb : 1≤b) (hu : s.upper≤b) (hc : Fintype.card ι≤N) (hm : mass s≤A)
include hb hu hc hm

omit [DecidableEq ι] in
lemma profile_cost_bound :
    profileCost s≤2*(max 1 s.b₁*max 1 s.b₂)*b^N*A^2*mass s^2 := by
  have hp :=
    pow_le_pow_left₀ (by positivity) (max_le hb hu) _ |>.trans <| pow_le_pow_right₀ hb hc
  have h:=mul_le_mul (pow_le_pow_left₀ (mass_nonneg s) hm 2) hp (by positivity) <| sq_nonneg A
  convert (mul_le_mul_of_nonneg_right h
    <| show 0≤2*(max 1 s.b₁*max 1 s.b₂)*mass s^2 by positivity) using 1 <;> simp only [profileCost,Data.profileFactor,mass]; ring

omit [DecidableEq ι] in
lemma exceptional_slot_bound :
    slotControl s.toData^2*frozenProfile s^2≤
      ((128*b)^N)^2*(b^N)^2*A^4*mass s^2 := by
  have hp :=
    pow_le_pow_left₀ (by positivity) (max_le hb hu) _ |>.trans <| pow_le_pow_right₀ hb hc
  have h128 : (1:ℝ)≤128*b := by linarith
  have hs :=
    slot_control_bound s b hb hu |>.trans
      <| mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h128 hc) <| sq_nonneg _
  have h:=mul_le_mul (pow_le_pow_left₀ (slotControl_nonneg _) hs 2)
    (pow_le_pow_left₀ (frozenProfile_nonneg s) (mul_le_mul_of_nonneg_left hp <| mass_nonneg s) 2) (sq_nonneg _) <| sq_nonneg _
  calc
    _≤((128*b)^N*mass s^2)^2*(mass s*b^N)^2:=h
    _=((128*b)^N)^2*(b^N)^2*mass s^4*mass s^2:=by ring
    _≤_:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_nonneg s) hm 4) <| by positivity)
      <| sq_nonneg _

end

def exceptionalConstant (N : ℕ) (b : ℝ) (J : ℕ) (Q : HeckeIdeal) (K : ℝ) : ℝ :=
  K*(768*(6:ℝ)^(UniqueFactorizationMonoid.normalizedFactors Q).toFinset.card)*
    (1+2*Real.pi)^(4*J)*
    (∫u:ℝ,(1+‖u‖)^J*‖CenteredMomentHeckeColumnWindow.columnDensity
      CenteredMomentLogDyadic.logAnnulus CenteredMomentLogDyadic.logAnnulus_compact
      CenteredMomentLogDyadic.logAnnulus_smooth u‖)^2*
    ((128*b)^N)^2*(b^N)^2

omit [DecidableEq ι] in
lemma exceptional_factor_bound {wlo whi : ℝ}
    (S : Finset (ℕ×ℕ)) (p : Profiles wlo whi) (J : ℕ) (Q : HeckeIdeal) (K : ℝ)
    (hK : 0≤K) (s : Input ι) (N : ℕ) (b A : ℝ)
    (hb : 1≤b) (hu : s.upper≤b) (hc : Fintype.card ι≤N) (hm : mass s≤A) :
    profileFactor S s p J Q K≤exceptionalConstant N b J Q K*
      p.control S^2*(1+‖s.t‖)^(2*J)*A^4*mass s^2 := by
  have h:=exceptional_slot_bound s N b A hb hu hc hm
  let F:=K*(768*(6:ℝ)^(UniqueFactorizationMonoid.normalizedFactors Q).toFinset.card)*
    (1+2*Real.pi)^(4*J)*p.control S^2*(1+‖s.t‖)^(2*J)*
    (∫u:ℝ,(1+‖u‖)^J*‖CenteredMomentHeckeColumnWindow.columnDensity
      CenteredMomentLogDyadic.logAnnulus CenteredMomentLogDyadic.logAnnulus_compact
      CenteredMomentLogDyadic.logAnnulus_smooth u‖)^2
  have hF : 0≤F := by dsimp [F]; positivity
  convert (mul_le_mul_of_nonneg_left h hF) using 1 <;> simp only [profileFactor,exceptionalConstant,F] <;> ring

end OAI.SevenEighths.CenteredMomentFirstChildProfileControl

namespace OAI.SevenEighths.CenteredMomentSecondChildPowerBudget
open scoped Classical SchwartzMap
open HeckeFamily CenteredMomentCommonRadialData CenteredMomentFirstChildProfileControl
open CenteredMomentCommonRadialPointwise CenteredMomentFiniteProfileExceptional
open CenteredMomentFiniteProfileExceptionalPhysical CenteredMomentOriginalCommonHarmonic
open CenteredMomentSourceInputTailUniform
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable (s : Input ι)

omit [DecidableEq ι] in
lemma endpoint_product (N : ℕ) (b : ℝ) (hb : 1≤b)
    (hu : s.upper≤b) (hc : Fintype.card ι≤N) (hhi : ∀i,0≤s.hi i) :
    0≤∏i,s.hi i ∧ (∏i,s.hi i)≤b^N := by
  refine ⟨Finset.prod_nonneg fun i _=>hhi i,?_⟩
  exact le_trans
    (Finset.prod_le_prod₀ (fun i _=>hhi i) fun i _=>s.upper_ge i |>.trans hu)
    <| le_of_eq_of_le (by simp) <| pow_le_pow_right₀ hb hc

omit [DecidableEq ι] in
lemma main_cost (N : ℕ) (b b₁ b₂ A : ℝ)
    (hb : 1≤b) (h₁ : 1≤b₁) (h₂ : 1≤b₂) (hu : s.upper≤b)
    (hc : Fintype.card ι≤N) (hhi : ∀i,0≤s.hi i)
    (hs₁ : 0≤s.b₁) (hs₂ : 0≤s.b₂) (hb₁ : s.b₁≤b₁) (hb₂ : s.b₂≤b₂)
    (hm : mass s≤A) :
    profileCost s*sourceRadius s≤
      2*(b₁*b₂)*b^N*A^2*(b^N*b₁*b₂)*
        CenteredMomentAmplificationChildInput.volume s*mass s^2 := by
  have hg:=CenteredMomentAmplificationChildSourceCaps.radius_le N b b₁ b₂ hb
    (zero_le_one.trans h₁) (zero_le_one.trans h₂) s hc hhi
    (fun i=>s.upper_ge i |>.trans hu) hs₁ hs₂ hb₁ hb₂
  have hp:=profile_cost_bound s N b A hb hu hc hm
  have he :=
    mul_le_mul (max_le h₁ hb₁) (max_le h₂ hb₂) (by positivity) <| by linarith
  have hp' : profileCost s≤2*(b₁*b₂)*b^N*A^2*mass s^2 := by
    apply hp.trans
    gcongr
  convert (mul_le_mul hp' hg.2 hg.1 <| by positivity) using 1 ; ring

variable (W₁ W₂ : 𝒮ℂ)

omit [DecidableEq ι] in
lemma diagonal_cost (N : ℕ) (b whi ε : ℝ)
    (hb : 1≤b) (hu : s.upper≤b) (hc : Fintype.card ι≤N)
    (hhi : ∀i,0≤s.hi i) (hε : 0≤ε) :
    (2*SchwartzMap.seminorm ℝ 0 0 W₁*SchwartzMap.seminorm ℝ 0 0 W₂*mass s)^2*
      (1+(∏i,s.hi i)*whi*whi)^(1+ε)≤
    4*(SchwartzMap.seminorm ℝ 0 0 W₁*SchwartzMap.seminorm ℝ 0 0 W₂)^2*
      (1+b^N*whi^2)^(1+ε)*mass s^2 := by
  have hp:=endpoint_product s N b hb hu hc hhi
  have hx : 1+(∏i,s.hi i)*whi*whi≤1+b^N*whi^2 := by nlinarith [mul_le_mul_of_nonneg_right hp.2 (sq_nonneg whi)]
  have h:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by nlinarith [mul_nonneg hp.1 (sq_nonneg whi)]) hx (by linarith : 0≤1+ε))
    <| sq_nonneg <| 2*SchwartzMap.seminorm ℝ 0 0 W₁*SchwartzMap.seminorm ℝ 0 0 W₂*mass s
  convert h using 1 ; ring

omit [DecidableEq ι] in
lemma tail_cost :
    plainControl s W₁ W₂^2=
      (SchwartzMap.seminorm ℝ 0 0 W₁*SchwartzMap.seminorm ℝ 0 0 W₂)^2*mass s^2 := by
  unfold plainControl mass
  ring

end

def powers (ε : ℝ) : Fin 4→ℝ := ![1,1/3,ε,0]

lemma powers_nonneg (ε : ℝ) (hε : 0≤ε) : ∀j,0≤powers ε j := by
  intro j
  fin_cases j <;> simp [powers,hε]

variable {wlo whi : ℝ}

section
variable (N : ℕ) (b b₁ b₂ A : ℝ) (s : Input ι) (S : Finset (ℕ×ℕ)) (p : Profiles wlo whi) (J : ℕ)
  (Q : HeckeIdeal)

def coefficients (K t ε seedNorm : ℝ) (a : Fin 4→ℝ) : Fin 4→ℝ :=
  ![a 0*(2*(b₁*b₂)*b^N*A^2)*(b^N*b₁*b₂)/seedNorm,
    a 1*exceptionalConstant N b J Q K*p.control S^2*(1+‖t‖)^(2*J)*A^4/seedNorm,
    a 2*4*(SchwartzMap.seminorm ℝ 0 0 (p.profile 0)*
      SchwartzMap.seminorm ℝ 0 0 (p.profile 1))^2*(1+b^N*whi^2)^(1+ε)/seedNorm,
    a 3*(SchwartzMap.seminorm ℝ 0 0 (p.profile 0)*
      SchwartzMap.seminorm ℝ 0 0 (p.profile 1))^2]

def sourceCost (K ε seedNorm : ℝ)
    (a : Fin 4→ℝ) : ℝ :=
    a 0*profileCost s*sourceRadius s/seedNorm+
    a 1*profileFactor S s p J Q K*(CenteredMomentAmplificationChildInput.volume s) ^ᵣ (1/3)/seedNorm+
    a 2*(2*SchwartzMap.seminorm ℝ 0 0 (p.profile 0)*
      SchwartzMap.seminorm ℝ 0 0 (p.profile 1)*mass s)^2*
      (1+(∏i,s.hi i)*whi*whi)^(1+ε)*CenteredMomentAmplificationChildInput.volume s^ε/seedNorm+
    a 3*plainControl s (p.profile 0) (p.profile 1)^2

end

omit [DecidableEq ι] in
theorem source_rhs (s : Input ι) (N : ℕ) (b b₁ b₂ A : ℝ)
    (hb : 1≤b) (h₁ : 1≤b₁) (h₂ : 1≤b₂) (hu : s.upper≤b)
    (hc : Fintype.card ι≤N) (hhi : ∀i,0≤s.hi i)
    (hs₁ : 0≤s.b₁) (hs₂ : 0≤s.b₂) (hb₁ : s.b₁≤b₁) (hb₂ : s.b₂≤b₂)
    (hm : mass s≤A) (S : Finset (ℕ×ℕ)) (p : Profiles wlo whi)
    (J : ℕ) (Q : HeckeIdeal) (K ε seedNorm : ℝ) (hK : 0≤K) (hε : 0≤ε)
    (hs : 0≤seedNorm) (a : Fin 4→ℝ) (ha : ∀j,0≤a j) :
    sourceCost s S p J Q K ε seedNorm a ≤
      (∑j,coefficients N b b₁ b₂ A S p J Q K s.t ε seedNorm a j*
        CenteredMomentAmplificationChildInput.volume s^powers ε j)*mass s^2 := by
  unfold sourceCost
  have hv := CenteredMomentAmplificationChildInput.volume_pos s |>.le
  have hmain:=div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (main_cost s N b b₁ b₂ A hb h₁ h₂ hu hc hhi hs₁ hs₂ hb₁ hb₂ hm) <| ha 0) hs
  have hexc:=div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exceptional_factor_bound S p J Q K hK s N b A hb hu hc hm) <| ha 1)
      <| Real.rpow_nonneg hv (1/3:ℝ)) hs
  have hdiag:=div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (diagonal_cost s (p.profile 0) (p.profile 1) N b whi ε hb hu hc hhi hε) <| ha 2)
      <| Real.rpow_nonneg hv ε) hs
  have htail:=congrArg (a 3*·) <| tail_cost s (p.profile 0) <| p.profile 1
  have hh:=add_le_add (add_le_add (add_le_add hmain hexc) hdiag) <| le_of_eq htail
  convert hh using 1 <;>
    (try simp only [coefficients,powers,Fin.sum_univ_succ,Fin.sum_univ_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,
      Real.rpow_one,Real.rpow_zero]) <;> ring

end OAI.SevenEighths.CenteredMomentSecondChildPowerBudget
