module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationChildSourceCaps
public import OAI.NumberTheory.DirichletL.Moments.CommonRadialPointwise
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalPhysicalBudget

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstChildProfileControl

open HeckeFamily CenteredMomentCommonRadialData CenteredMomentCommonProfile CenteredMomentCommonAllocationSum CenteredMomentEligibleEnergy CenteredMomentAmplificationChildInput CenteredMomentCommonRadialPointwise CenteredMomentCommonExceptionalCost CenteredMomentAllocatedDetectorAmplitude CenteredMomentFiniteProfileExceptional CenteredMomentFiniteProfileExceptionalPhysical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable (s : Input ι)

def mass  := ∏ i,s.M i

omit [DecidableEq ι] in
lemma mass_nonneg : 0≤mass s := zero_le_one.trans (Finset.one_le_prod₀ (fun i _=>s.M_ge_one i))

omit [DecidableEq ι] in
lemma child_mass (C R) (B)
    (τ) (t) : mass (child s C R B τ t)≤mass s := by
  change ∏i:liveIndices B.val,s.M i.val ≤∏i,s.M i
  rw [Finset.prod_coe_sort]
  exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
    (fun i _=>zero_le_one.trans (s.M_ge_one i)) (fun i _ _=>s.M_ge_one i)

end

omit [DecidableEq ι] in
lemma child_card (B : CenteredMomentAddedZeroUniform.Tuple ι) :
    Fintype.card (liveIndices B)≤Fintype.card ι := by
  simpa using Finset.card_le_card (Finset.subset_univ (liveIndices B))

omit [DecidableEq ι] in
lemma profile_cost_bound (s : Input ι) (N) (b A)
    (hb : 1≤b) (hu : s.upper≤b) (hc : Fintype.card ι≤N) (hm : mass s≤A) :
    profileCost s≤ 2*(max 1 s.b₁*max 1 s.b₂)*b^N*A^2 *mass s^2 := by
  have hb0:0≤b:=zero_le_one.trans hb
  have hp : max 1 s.upper ^Fintype.card ι≤b^N :=
    (pow_le_pow_left₀ (by positivity) (max_le hb hu) _).trans (pow_le_pow_right₀ hb hc)
  have hm2:=pow_le_pow_left₀ (mass_nonneg s) hm 2
  convert mul_le_mul_of_nonneg_right (mul_le_mul hm2 hp (by positivity) (sq_nonneg A))
        (show 0≤2*(max 1 s.b₁*max 1 s.b₂)*mass s^2 by positivity) using 1 <;> simp only [profileCost,Data.profileFactor,mass]; ring

def exceptionalConstant (N) (b) (J) (Q : Ideal O) (K)  :=
  K*(768* 6 ^(UniqueFactorizationMonoid.normalizedFactors Q).toFinset.card)*
    (1+2*Real.pi)^(4*J)*
    (∫u:ℝ,(1+‖u‖)^J*‖CenteredMomentHeckeColumnWindow.columnDensity
      CenteredMomentLogDyadic.logAnnulus CenteredMomentLogDyadic.logAnnulus_compact
      CenteredMomentLogDyadic.logAnnulus_smooth u‖)^2*
    ((128*b)^N)^2*(b^N)^2

omit [DecidableEq ι] in
lemma exceptional_factor_bound {wlo whi : ℝ}
    (S : Finset (ℕ×ℕ)) (p : Profiles wlo whi) (J) (Q) (K)
    (hK : 0≤K) (s : Input ι) (N) (b A)
    (hb : 1≤b) (hu : s.upper≤b) (hc : Fintype.card ι≤N) (hm : mass s≤A) :
    profileFactor S s p J Q K≤exceptionalConstant N b J Q K*
      p.control S^2*(1+‖s.t‖)^(2*J)*A^4*mass s^2 := by
  have h:=show slotControl s.toData^2*frozenProfile s^2≤ ((128*b)^N)^2*(b^N)^2*A^4*mass s^2 by
      calc
        _≤_:= mul_le_mul (pow_le_pow_left₀ (slotControl_nonneg _) ((show slotControl s.toData≤(128*b)^Fintype.card ι*mass s^2 by
            have hpoint (i : ι) : max 1 (128*max 0 (s.hi i)*s.M i)≤ 128*b *s.M i := by
              apply max_le
              · nlinarith [s.M_ge_one i]
              · apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (s.M_ge_one i))
                exact mul_le_mul_of_nonneg_left (max_le (by linarith) ((s.upper_ge i).trans hu)) (by norm_num)
            calc
              _=_:=rfl
              _≤_:=mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i (_:i∈Finset.univ)=>by positivity)
                    (fun i (_:i∈Finset.univ)=>hpoint i)) (mass_nonneg s)
              _=_:=by
                rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
                unfold mass
                ring).trans
                  (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hc) (sq_nonneg _))) 2)
              (pow_le_pow_left₀ (frozenProfile_nonneg s) (show frozenProfile s≤mass s*b^N from mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) (max_le hb hu) _).trans (pow_le_pow_right₀ hb hc)) (mass_nonneg s)) 2) (sq_nonneg _) (sq_nonneg _)
        _=_:=by ring
        _≤_:=mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_nonneg s) hm 4) (by positivity))
          (sq_nonneg _)
  let F:=K*(768*(6:ℝ)^(UniqueFactorizationMonoid.normalizedFactors Q).toFinset.card)*
    (1+2*Real.pi)^(4*J)*p.control S^2*(1+‖s.t‖)^(2*J)*
    (∫u:ℝ,(1+‖u‖)^J*‖CenteredMomentHeckeColumnWindow.columnDensity
      CenteredMomentLogDyadic.logAnnulus CenteredMomentLogDyadic.logAnnulus_compact
      CenteredMomentLogDyadic.logAnnulus_smooth u‖)^2
  convert mul_le_mul_of_nonneg_left h (show 0≤F by positivity) using 1 <;> simp only [profileFactor,exceptionalConstant,F] <;> ring
