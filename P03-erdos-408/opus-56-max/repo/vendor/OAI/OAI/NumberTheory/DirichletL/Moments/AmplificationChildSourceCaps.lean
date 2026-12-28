module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationChildInput
public import OAI.NumberTheory.DirichletL.Moments.OriginalCommonHarmonic
public import OAI.NumberTheory.DirichletL.Moments.SecondLocalization

@[expose] public noncomputable section

namespace OAI

open Filter

namespace SevenEighths.CenteredMomentAmplificationChildSourceCaps

open ConcretePrimeRowBridge HeckeFamily CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredMomentCommonRawScale CenteredMomentCommonProfile CenteredMomentSourceLiveColumn CenteredMomentAddedZeroUniform CenteredMomentAmplificationChildInput CenteredMomentOriginalCommonHarmonic CenteredMomentSectorLocalization

local notation "O" => HeckeFamily.O

variable {ι : Type*} [Fintype ι]

section
variable (N : ℕ) (b b₁ b₂ : ℝ)

def geometry  := b^(2*N)*b₁*b₂

lemma geometry_ge_one
    (hb : 1≤b) (h₁ : 1≤b₁) (h₂ : 1≤b₂) : 1≤geometry N b b₁ b₂ := by
  unfold geometry
  have hp : 1≤b^(2*N):=one_le_pow₀ hb
  have hp1 : 1≤b^(2*N)*b₁ := by nlinarith
  nlinarith

end

lemma norm_ge_one (I : Ideal O) (hI : I≠0) : (1:ℝ)≤I.absNorm := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)

section
variable (s : Input ι) (C : Ideal O)

section
variable (B : actualAllocations s.pools C)
include B

lemma allocation_product :
    finiteTupleProduct B.val=C := (Finset.mem_filter.mp B.property).2

lemma allocation_ne : C≠0 := by
  rw [←allocation_product s C B]
  exact Finset.prod_ne_zero_iff.mpr (fun i _=>alloc_ne s C B i)

end

theorem common_volume (R) (B)
    (τ) (t) :
    CenteredMomentAmplificationChildInput.volume (child s C R B τ t)=
      CenteredMomentAmplificationChildInput.volume s/rawReduction B.val s.P := by
  have hh:=raw_scale_identity B.val (alloc_ne s C B) (s.X₁*s.X₂) s.P
  apply (eq_div_iff (rawReduction_pos B.val (alloc_ne s C B) s.P s.P_pos).ne').mpr
  change _ = CenteredMomentAmplificationChildInput.volume s at hh
  rw [←hh]
  congr 1
  unfold CenteredMomentAmplificationChildInput.volume child commonData remainingRaw plainNorm
  dsimp only
  ring

end

lemma live_card_le (B : Tuple ι) : Fintype.card (liveIndices B)≤Fintype.card ι := by
  simpa  using Finset.card_le_univ (liveIndices B)

section
variable (N : ℕ) (b : ℝ)

theorem common_volume_le (hb : 1≤b) (s : Input ι)
    (hcard : Fintype.card ι≤N) (hs : s.upper≤b)
    (C R : Ideal O) (B) (τ) (t)
    (hne : frozenCoefficient B.val C R s.ν s.W s.P≠0) :
    CenteredMomentAmplificationChildInput.volume (child s C R B τ t)≤
      b^N*CenteredMomentAmplificationChildInput.volume s/(C.absNorm:ℝ) := by
  have hr:=rawReduction_pos B.val (alloc_ne s C B) s.P s.P_pos
  have hn:=(actual_reduction_norm B.val (alloc_ne s C B) C R (allocation_product s C B)
    s.ν s.W s.P s.P_pos s.lower b s.lower_pos
    (fun i x hx=>⟨(s.slot_support i hx).1,((s.slot_support i hx).2).trans hs⟩) hne).2
  rw [max_eq_right hb] at hn
  rw [common_volume]
  apply (div_le_div_iff₀ hr (zero_lt_one.trans_le (norm_ge_one C (allocation_ne s C B)))).mpr
  nlinarith [CenteredMomentAmplificationChildInput.volume_pos s, hn.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hcard) hr.le)]

theorem radius_le (b₁ b₂) (hb : 1≤b) (h₁ : 0≤b₁) (_h₂ : 0≤b₂)
    (s : Input ι) (hc : Fintype.card ι≤N) (hhi : ∀i,0≤s.hi i) (hhib : ∀i,s.hi i≤b)
    (hs₁ : 0≤s.b₁) (hs₂ : 0≤s.b₂) (hb₁ : s.b₁≤b₁) (hb₂ : s.b₂≤b₂) :
    0≤CenteredMomentOriginalCommonHarmonic.sourceRadius s ∧ CenteredMomentOriginalCommonHarmonic.sourceRadius s≤ b^N*b₁*b₂ *CenteredMomentAmplificationChildInput.volume s := by
  rw [show CenteredMomentOriginalCommonHarmonic.sourceRadius s= (∏i,s.hi i)*s.b₁*s.b₂ *CenteredMomentAmplificationChildInput.volume s by
      unfold CenteredMomentOriginalCommonHarmonic.sourceRadius CenteredMomentAmplificationChildInput.volume
      ring]
  exact ⟨mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg (fun i _=>hhi i)) hs₁) hs₂)
    (CenteredMomentAmplificationChildInput.volume_pos s).le,
    mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (by
            calc
              _ ≤ ∏i:ι,b := Finset.prod_le_prod₀ (fun i _=>hhi i) (fun i _=>hhib i)
              _ = b^Fintype.card ι := by simp
              _ ≤ _ := pow_le_pow_right₀ hb hc) hb₁ hs₁ (pow_nonneg (zero_le_one.trans hb) _)) hb₂ hs₂
          (mul_nonneg (pow_nonneg (zero_le_one.trans hb) _) h₁)) (CenteredMomentAmplificationChildInput.volume_pos s).le⟩

end

section
variable (s : Input ι)

theorem original_beta (R seed) :
    (original s R seed).beta=coefficient s R seed := rfl

section
variable (K : ℝ)

def nominal  := CenteredMomentAmplificationChildInput.volume s^2/K

lemma nominal_pos (hK : 0<K) : 0<nominal s K :=
  div_pos (sq_pos_of_pos (CenteredMomentAmplificationChildInput.volume_pos s)) hK

end

end

section
variable (b b₁ b₂ : ℝ) (s : Input ι)

def Endpoints  :=
  s.upper≤b ∧ (∀i,0≤s.hi i) ∧ 0≤s.b₁ ∧ s.b₁≤b₁ ∧ 0≤s.b₂ ∧ s.b₂≤b₂

lemma endpoints_child (h : Endpoints b b₁ b₂ s)
    (C R) (B) (τ) (t) :
    Endpoints b b₁ b₂ (child s C R B τ t) :=
  ⟨h.1,fun i=>h.2.1 i.val,h.2.2⟩

end

lemma radius_bound (N) (b b₁ b₂ : ℝ) (hb : 1≤b) (h₁ : 1≤b₁) (h₂ : 1≤b₂)
    (s : Input ι) (hc : Fintype.card ι≤N) (he : Endpoints b b₁ b₂ s) :
    0≤CenteredMomentOriginalCommonHarmonic.sourceRadius s ∧
    CenteredMomentOriginalCommonHarmonic.sourceRadius s≤
      b^N*b₁*b₂ *CenteredMomentAmplificationChildInput.volume s :=
  radius_le N b b₁ b₂ hb (zero_le_one.trans h₁) (zero_le_one.trans h₂) s hc he.2.1
    (fun i=>(s.upper_ge i).trans he.1) he.2.2.1 he.2.2.2.2.1 he.2.2.2.1 he.2.2.2.2.2

def twiceChild (s : Input ι) (C R) (B)
    (τ) (t) (Q) (k : ℕ)
    (Bp) (υ) (v) :=
  child (child s C R B τ t) (Q^k) (R*C) Bp υ v

theorem puncture_norm (R C Q : Ideal O) (k : ℕ) :
    ((R*C * Q^k).absNorm:ℝ)=(R.absNorm:ℝ)*(C.absNorm:ℝ)*(Q.absNorm:ℝ)^k := by
  simp

theorem eventual_geometry (G ε : ℝ) (hG : 1≤G) (hε : 0<ε) :
    ∀ᶠZ:ℝ in atTop,1<Z ∧ G≤Z^ε ∧ G^2≤Z^ε := by
  filter_upwards [eventually_gt_atTop 1, (Filter.tendsto_atTop.1 (tendsto_rpow_atTop hε)) (G^2)] with Z hZ hpow
  exact ⟨hZ,(by nlinarith : G≤G^2).trans hpow,hpow⟩

theorem polynomial_caps (G V X H K Z A D ε ξ)
    (hG : 1≤G) (hZ : 1<Z) (hGp : G^2≤Z^ε)
    (hV : 0<V) (hX : 0<X) (_hH : 0≤H) (hK : 0<K)
    (hXV : X≤G*V) (hHV : H≤G*V) (hVp : V≤Z^A) (hKp : K⁻¹≤Z^D) :
    X≤Z^(A+ε) ∧ H≤Z^(A+ε) ∧ X^2/K≤Z^(2*A+D+ε) ∧
    0<frequencyRadius (X^2/K) Z ξ ∧
    frequencyRadius (X^2/K) Z ξ≤Z^(2*A+D+ε+ξ/2) := by
  have hz:=hZ.trans' zero_lt_one
  have hgp:G≤Z^ε := by nlinarith
  have hvpow:0<Z^A:=Real.rpow_pos_of_pos hz A
  have hrpow:0<Z^ε:=Real.rpow_pos_of_pos hz ε
  have hcap:G*V≤Z^(A+ε) := by
    rw [Real.rpow_add hz]
    nlinarith
  have ht:X^2/K≤Z^(2*A+D+ε) := by
    have hm:=mul_le_mul (show X^2≤G^2*(Z^A)^2 by nlinarith [mul_le_mul_of_nonneg_left hVp (by linarith : 0≤G)]) hKp (inv_nonneg.mpr hK.le)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hg:=mul_le_mul_of_nonneg_right hGp (mul_nonneg (sq_nonneg (Z^A)) (Real.rpow_nonneg hz.le D))
    calc
      _ ≤ G^2*(Z^A)^2 *Z^D := by grind
      _ ≤ Z^ε*(Z^A)^2 *Z^D := by nlinarith
      _ = _ := by rw [pow_two,←Real.rpow_add hz,←Real.rpow_add hz,←Real.rpow_add hz];ring
  refine ⟨hXV.trans hcap,hHV.trans hcap,ht,?_,?_⟩
  · exact mul_pos (div_pos (sq_pos_of_pos hX) hK) (Real.rpow_pos_of_pos hz _)
  · unfold frequencyRadius
    rw [Real.rpow_add hz]
    gcongr
