module

public import OAI.NumberTheory.DirichletL.Moments.FirstChildProfileControl
public import OAI.NumberTheory.DirichletL.Moments.SourceInputTailUniform

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondChildPowerBudget

open HeckeFamily CenteredMomentCommonRadialData CenteredMomentFirstChildProfileControl CenteredMomentCommonRadialPointwise CenteredMomentFiniteProfileExceptional CenteredMomentFiniteProfileExceptionalPhysical CenteredMomentOriginalCommonHarmonic CenteredMomentSourceInputTailUniform

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma main_cost (s : Input ι) (N) (b b₁ b₂ A)
    (hb : 1≤b) (h₁ : 1≤b₁) (h₂ : 1≤b₂) (hu : s.upper≤b)
    (hc : Fintype.card ι≤N) (hhi : ∀i,0≤s.hi i)
    (hs₁ : 0≤s.b₁) (hs₂ : 0≤s.b₂) (hb₁ : s.b₁≤b₁) (hb₂ : s.b₂≤b₂)
    (hm : mass s≤A) :
    profileCost s*sourceRadius s≤
      2*(b₁*b₂)*b^N*A^2 *(b^N*b₁*b₂)*
        CenteredMomentAmplificationChildInput.volume s*mass s^2 := by
  have hg:=CenteredMomentAmplificationChildSourceCaps.radius_le N b b₁ b₂ hb
    (zero_le_one.trans h₁) (zero_le_one.trans h₂) s hc hhi
    (fun i=>(s.upper_ge i).trans hu) hs₁ hs₂ hb₁ hb₂
  have hp:=profile_cost_bound s N b A hb hu hc hm
  have he : max 1 s.b₁*max 1 s.b₂≤b₁*b₂ :=
    mul_le_mul (max_le h₁ hb₁) (max_le h₂ hb₂) (by positivity) (by linarith)
  have hh:=mul_le_mul (show profileCost s≤ 2*(b₁*b₂)*b^N*A^2 *mass s^2 by
      apply hp.trans
      gcongr) hg.2 hg.1 (by positivity)
  linarith

section
variable (ε : ℝ)

def powers : Fin 4→ℝ := ![1,1/3,ε,0]

lemma powers_nonneg (hε : 0≤ε) : ∀j,0≤powers ε j := by
  intro j
  fin_cases j <;> simp [powers,hε]

end

variable {wlo whi : ℝ}

def coefficients (N : ℕ) (b b₁ b₂ A : ℝ)
    (S : Finset (ℕ×ℕ)) (p : Profiles wlo whi) (J : ℕ) (Q : Ideal O)
    (K t ε seedNorm : ℝ) (a : Fin 4→ℝ) : Fin 4→ℝ :=
  ![a 0*(2*(b₁*b₂)*b^N*A^2)*(b^N*b₁*b₂)/seedNorm,
    a 1*exceptionalConstant N b J Q K*p.control S^2*(1+‖t‖)^(2*J)*A^4/seedNorm,
    a 2*4*(SchwartzMap.seminorm ℝ 0 0 (p.profile 0)*
      SchwartzMap.seminorm ℝ 0 0 (p.profile 1))^2*(1+b^N*whi^2)^(1+ε)/seedNorm,
    a 3*(SchwartzMap.seminorm ℝ 0 0 (p.profile 0)*
      SchwartzMap.seminorm ℝ 0 0 (p.profile 1))^2]

variable (s : Input ι)

def sourceCost (S)
    (p : Profiles wlo whi) (J) (Q) (K ε seedNorm : ℝ)
    (a : Fin 4→ℝ)  :=
    a 0*profileCost s*sourceRadius s/seedNorm+
    a 1*profileFactor S s p J Q K* CenteredMomentAmplificationChildInput.volume s ^(1/3:ℝ)/seedNorm+
    a 2*(2*SchwartzMap.seminorm ℝ 0 0 (p.profile 0)*
      SchwartzMap.seminorm ℝ 0 0 (p.profile 1)*mass s)^2*
      (1+(∏i,s.hi i)*whi*whi)^(1+ε)* CenteredMomentAmplificationChildInput.volume s ^ε/seedNorm+
    a 3*plainControl s (p.profile 0) (p.profile 1)^2

omit [DecidableEq ι] in
theorem source_rhs (N : ℕ) (b b₁ b₂ A)
    (hb : 1≤b) (h₁ : 1≤b₁) (h₂ : 1≤b₂) (hu : s.upper≤b)
    (hc : Fintype.card ι≤N) (hhi : ∀i,0≤s.hi i)
    (hs₁ : 0≤s.b₁) (hs₂ : 0≤s.b₂) (hb₁ : s.b₁≤b₁) (hb₂ : s.b₂≤b₂)
    (hm : mass s≤A) (S : Finset (ℕ×ℕ)) (p : Profiles wlo whi)
    (J) (Q) (K ε seedNorm) (hK : 0≤K) (hε : 0≤ε)
    (hs : 0≤seedNorm) (a) (ha : ∀j,0≤a j) :
    sourceCost s S p J Q K ε seedNorm a ≤
      (∑j,coefficients N b b₁ b₂ A S p J Q K s.t ε seedNorm a j*
        CenteredMomentAmplificationChildInput.volume s ^ powers ε j)*mass s^2 := by
  unfold sourceCost
  have hv := (CenteredMomentAmplificationChildInput.volume_pos s).le
  convert add_le_add (add_le_add (add_le_add (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (main_cost s N b b₁ b₂ A hb h₁ h₂ hu hc hhi hs₁ hs₂ hb₁ hb₂ hm) (ha 0)) hs) (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (exceptional_factor_bound S p J Q K hK s N b A hb hu hc hm) (ha 1))
              (Real.rpow_nonneg hv (1/3))) hs)) (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (show (2*SchwartzMap.seminorm ℝ 0 0 (p.profile 0)*SchwartzMap.seminorm ℝ 0 0 (p.profile 1)*mass s)^2* (1+(∏i,s.hi i)*whi*whi)^(1+ε)≤ 4*(SchwartzMap.seminorm ℝ 0 0 (p.profile 0)*SchwartzMap.seminorm ℝ 0 0 (p.profile 1))^2* (1+b^N*whi^2)^(1+ε) *mass s^2 by
                  have hp:=show 0≤∏i,s.hi i ∧ ∏i,s.hi i ≤b^N by
                      refine ⟨Finset.prod_nonneg (fun i _=>hhi i),?_⟩
                      calc
                        _≤_:=Finset.prod_le_prod₀ (fun i _=>hhi i) (fun i _=>(s.upper_ge i).trans hu)
                        _=_:=by simp
                        _≤_:=pow_le_pow_right₀ hb hc
                  have hx : 1+(∏i,s.hi i)*whi*whi≤1+b^N*whi^2 := by nlinarith
                  have hx0 : 0≤1+(∏i,s.hi i)*whi*whi := by nlinarith
                  have h:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0 hx (by linarith : 0≤1+ε))
                    (sq_nonneg (2*SchwartzMap.seminorm ℝ 0 0 (p.profile 0)*SchwartzMap.seminorm ℝ 0 0 (p.profile 1)*mass s))
                  linarith) (ha 2))
              (Real.rpow_nonneg hv ε)) hs)) (le_of_eq (congrArg (fun x=>a 3*x) (show plainControl s (p.profile 0) (p.profile 1)^2= (SchwartzMap.seminorm ℝ 0 0 (p.profile 0)*SchwartzMap.seminorm ℝ 0 0 (p.profile 1))^2*mass s^2 by
                  unfold plainControl mass
                  ring))) using 1 <;>
    (try simp only [coefficients,powers,Fin.sum_univ_succ,Fin.sum_univ_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,
      Real.rpow_one,Real.rpow_zero]) <;> ring
