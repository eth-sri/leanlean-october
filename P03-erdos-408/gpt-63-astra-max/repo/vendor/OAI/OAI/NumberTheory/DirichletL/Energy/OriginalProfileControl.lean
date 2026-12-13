module

public import OAI.NumberTheory.DirichletL.Moments.AllocatedRayDictionary
public import OAI.NumberTheory.DirichletL.Energy.ZeroComparison
public import OAI.NumberTheory.DirichletL.Moments.FirstReferenceEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyNaturalInputMatches
open scoped Classical
open HeckeFamily HeckePrimeAnnular CenteredMomentPrimeSlot CenteredMomentEnergyState
open CenteredMomentFiniteProfileExceptional CenteredMomentCommonRadialData
open CenteredMomentNaturalFixedRaySource

section
variable (W : ℝ → ℂ)

def profile (σ freq y : ℝ) : ℂ :=
  W y * (y : ℂ)^(-HeckeDyadic.shift σ freq)

section
variable (a b : ℝ) (ha : 0 < a) (hWs : Function.support W ⊆ Set.Icc a b)
include hWs

lemma profile_support (σ freq : ℝ) :
    Function.support (profile W σ freq) ⊆ Set.Icc a b := by
  intro y hy
  apply hWs
  intro hz
  exact hy <| by simp only [profile, hz, zero_mul]

include ha in
lemma profile_norm (σ freq y : ℝ) :
    ‖profile W σ freq y‖ = ‖W y‖ * y^(-σ) := by
  by_cases hz : W y = 0
  · simp only [profile, hz, zero_mul, norm_zero]
  · simp only [profile, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos <| ha.trans_le (hWs hz).1,
      Complex.neg_re, HeckeDyadic.shift_re]

end

variable (hW : Continuous W) (a b lo hi : ℝ) (ha : 0 < a)
  (hWs : Function.support W ⊆ Set.Icc a b)
include hW ha hWs

theorem exists_profile_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ σ ∈ Set.Icc lo hi, ∀ freq y : ℝ,
      ‖profile W σ freq y‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := fixed_profile_norm_bound W hW a b lo hi ha
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro σ hσ freq y
  by_cases hz : W y = 0
  · simpa only [profile, hz, zero_mul, norm_zero] using
      (zero_le_one.trans <| le_max_left 1 C)
  · rw [profile_norm W a b ha hWs]
    bound

def profileBound : ℝ :=
  exists_profile_bound W hW a b lo hi ha hWs |>.choose

lemma profileBound_ge_one :
    1 ≤ profileBound W hW a b lo hi ha hWs :=
  exists_profile_bound W hW a b lo hi ha hWs |>.choose_spec.1

lemma norm_profile_le (σ : ℝ) (hσ : σ ∈ Set.Icc lo hi) (freq y : ℝ) :
    ‖profile W σ freq y‖ ≤ profileBound W hW a b lo hi ha hWs :=
  exists_profile_bound W hW a b lo hi ha hWs |>.choose_spec.2 σ hσ freq y

end

section Input
variable {ι : Type*} [Fintype ι]
variable (Q : HeckeIdeal) [NeZero Q]

local instance : Finite <| HeckeO ⧸ Q := Ring.HasFiniteQuotients.finiteQuotient <| NeZero.ne Q

variable (H : Subgroup (HeckeO ⧸ Q)ˣ) (hH : RayOrthogonality.globalUnits Q ≤ H)
variable (η₀ : Character) (θ : ι → RayQuotient.Characters Q H)
variable (W : ℝ → ℂ) (hW : Continuous W)
variable (aslot bslot lo hi : ℝ) (haslot : 0 < aslot)
variable (hWs : Function.support W ⊆ Set.Icc aslot bslot)
variable (w σ freq : ι → ℝ) (hσ : ∀ i, σ i ∈ Set.Icc lo hi)
variable {Z Bmask bΦ a b : ℝ}
variable (state : NaturalState Z Bmask bΦ) (p : Profiles a b) (ha : 0 < a)
variable (t X₁ X₂ Y₁ Y₂ : ℝ) (hX₁ : 0 < X₁) (hX₂ : 0 < X₂)
variable (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hsame : Y₁ * Y₂ = X₁ * X₂)

def input : Input ι :=
  CenteredMomentEnergyOriginalSource.naturalInput state p ha
    (fun i => primePool Q H bslot <| Z^w i)
    (fun _ _ hI => Finset.mem_filter.mp hI |>.2.1)
    (fun i => relativeCharacter Q H hH η₀ <| θ i)
    (fun i => profile W (σ i) <| freq i) (fun i => Z^w i)
    (fun _ => profileBound W hW aslot bslot lo hi haslot hWs)
    (fun _ => Real.rpow_pos_of_pos (zero_lt_one.trans_le state.base_ge_one) _)
    (fun _ => profileBound_ge_one W hW aslot bslot lo hi haslot hWs)
    aslot bslot haslot (fun i => profile_support W aslot bslot hWs (σ i) <| freq i)
    (fun i => norm_profile_le W hW aslot bslot lo hi haslot hWs (σ i) (hσ i) <| freq i)
    t X₁ X₂ Y₁ Y₂ hX₁ hX₂ hY₁ hY₂ hsame

end Input

end OAI.SevenEighths.CenteredMomentEnergyNaturalInputMatches

namespace OAI.SevenEighths.CenteredMomentEnergyOriginalProfileControl
open scoped Classical
open HeckeFamily CenteredMomentCommonRadialData CenteredMomentFiniteProfileExceptional
open CenteredMomentSourceInputTailUniform CenteredMomentEnergyState
variable {ι:Type*}[Fintype ι][DecidableEq ι]

omit [DecidableEq ι] in
lemma slot_product_le (s:Input ι)(N:ℕ)(C:ℝ)(hC:1≤C)
    (hN:Fintype.card ι≤N)(hM:∀i,s.M i≤C): (∏i,s.M i)≤C^N := le_trans
    (Finset.prod_le_prod₀ (fun i _=>s.M_ge_one i |>.trans' zero_le_one) fun i _=>hM i)
    <| le_of_eq_of_le (by simp) <| pow_le_pow_right₀ hC hN

section
variable {a b:ℝ} (s:Input ι) (p:Profiles a b) (S:Finset (ℕ×ℕ)) (N:ℕ) (C:ℝ) (hC:1≤C)
  (hN:Fintype.card ι≤N) (hM:∀i,s.M i≤C)
include hC hN hM

omit [DecidableEq ι] in
lemma plain_control_le :
    plainControl s (p.profile 0) (p.profile 1)≤C^N*p.control (insert (0,0) S) := by
  have h0 (i:Fin 2):SchwartzMap.seminorm ℝ 0 0 (p.profile i)≤
      sourceControl (insert (0,0) S) (p.profile i):=
    Seminorm.le_finset_sup_apply (p:=schwartzSeminormFamily ℝ ℝ ℂ)
      (s:=insert (0,0) S) (i:=(0,0)) (x:=p.profile i) <| Finset.mem_insert_self _ _
  have hh:=mul_le_mul (slot_product_le s N C hC hN hM) (mul_le_mul (h0 0) (h0 1) (apply_nonneg _ _) <| sourceControl_nonneg _ _)
    (mul_nonneg (apply_nonneg _ _) <| apply_nonneg _ _) <| pow_nonneg (by linarith) _
  simpa only [plainControl,Profiles.control,mul_assoc] using hh

omit [DecidableEq ι] in
lemma plain_control_sq_le :
    (plainControl s (p.profile 0) <| p.profile 1)^2≤C^(2*N)*(p.control <| insert (0,0) S)^2 := by
  simpa only [mul_pow,←pow_mul,Nat.mul_comm N 2] using (pow_le_pow_left₀ (plainControl_nonneg _ _ _) (plain_control_le s p S N C hC hN hM) 2)

end

omit [DecidableEq ι] in
lemma lower_product (s:Input ι)(N:ℕ)(a:ℝ)(ha:0<a)
    (hN:Fintype.card ι≤N)(hlo:∀i,a≤s.lo i):
    min 1 a^N≤∏i,s.lo i := by
  have hm :=le_min zero_le_one ha.le
  exact le_trans
    (pow_le_pow_of_le_one hm (min_le_left _ _) hN)
    <| le_of_eq_of_le
      (by simp)
      <| Finset.prod_le_prod₀ (fun _ _=>hm) fun i _=>min_le_right _ _ |>.trans <| hlo i

end OAI.SevenEighths.CenteredMomentEnergyOriginalProfileControl
