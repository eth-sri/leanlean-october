module

public import OAI.NumberTheory.DirichletL.Moments.FirstSecondInputGates
public import OAI.NumberTheory.DirichletL.Moments.FirstAnnularActiveInput

@[expose] public noncomputable section

namespace OAI

open Filter

namespace SevenEighths.CenteredMomentFirstSecondActiveErrorGates

open HeckeFamily CenteredMomentCommonRadialData CenteredMomentAmplificationChildInput CenteredMomentAmplificationChildSourceCaps CenteredMomentCommonAllocationSum CenteredMomentCommonProfile CenteredMomentSourceLiveColumn CenteredMomentFirstSecondInputGates CenteredMomentFirstAnnularInput CenteredMomentOriginalCommonHarmonic

variable {ι : Type*} [Fintype ι]

def errorInput (s : Input ι) (C R) (B)
    (τ) (t) (Q) (k : ℕ)
    (Bp)
    (υ) (v)  :=
  child (activeInput (child s C R B τ t)) (Q^k) (R*C) Bp υ v

theorem eventually_active_error_ready (N) (b b₁ b₂ ε)
    (hb : 1≤b) (h₁ : 1≤b₁) (h₂ : 1≤b₂) (hε : 0<ε) :
    ∀ᶠZ : ℝ in atTop,1<Z ∧ ∀{ι : Type*}[Fintype ι],∀s : Input ι,
    Fintype.card ι≤N → Endpoints b b₁ b₂ s →
    ∀(C R seed : Ideal O)(B : actualAllocations s.pools C)(τ : Character)(t : ℝ),
    R≠0 → frozenCoefficient B.val C R s.ν s.W s.P≠0 →
    ∀(Q : Ideal O),Q≠0 → ∀k : ℕ,
    (∀i,∀I∈(activeInput (child s C R B τ t)).slots i,IsCoprime Q I) →
    ∀(Bp : actualAllocations (activeInput (child s C R B τ t)).pools (Q^k))
      (υ : Character)(v K A D P q ξ : ℝ),
    0<K → 0≤ξ → s.W₁ 0=0 → s.W₂ 0=0 →
    volume s≤Z^A → K⁻¹≤Z^D → R.absNorm ≤Z^P → υ.modulus.absNorm ≤Z^q →
    (∃I : Ideal O,(original (errorInput s C R B τ t Q k Bp υ v) (R*C * Q^k) seed).beta I≠0) →
    Ready (errorInput s C R B τ t Q k Bp υ v) (R*C * Q^k) K Z ξ
      (exponent A D P q ε ξ) := by
  filter_upwards [eventual_geometry (geometry N b b₁ b₂) ε
    (geometry_ge_one N b b₁ b₂ hb h₁ h₂) hε] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro ι _ s hc he C R seed B τ t hR hB Q hQ k hslot Bp υ v K A D P q ξ
    hK hξ hz₁ hz₂ hVp hKi hRN hυ hlive
  let d := errorInput s C R B τ t Q k Bp υ v
  let G := geometry N b b₁ b₂
  have hg : 1≤G := geometry_ge_one N b b₁ b₂ hb h₁ h₂
  have hcap := show let d := errorInput s C R B τ t Q k Bp υ v; let H := volume s/((C.absNorm:ℝ)*(Q.absNorm:ℝ)^k); 0<H ∧ 0≤sourceRadius d ∧ volume d≤geometry N b b₁ b₂*H ∧ sourceRadius d≤geometry N b b₁ b₂*H by
      dsimp only
      have hNp := pow_pos (zero_lt_one.trans_le (norm_ge_one Q hQ)) k
      have hH := div_pos (volume_pos s) (mul_pos (zero_lt_one.trans_le (norm_ge_one C (allocation_ne s C B))) hNp)
      have hv : volume (errorInput s C R B τ t Q k Bp υ v)≤
          b^N*(volume s/(C.absNorm*Q.absNorm^k)) := by
        rw [errorInput,child_volume _ Q hQ k hslot,active_volume]
        exact (div_le_div_of_nonneg_right (common_volume_le N b hb s hc he.1 C R B τ t hB)
          hNp.le).trans_eq (by ring)
      have hr := radius_bound N b b₁ b₂ hb h₁ h₂ _ ((live_card_le Bp.val).trans ((live_card_le B.val).trans hc)) (endpoints_child b b₁ b₂ _
            (show Endpoints b b₁ b₂ (activeInput (OAI.SevenEighths.CenteredMomentAmplificationChildInput.child s C R B τ t)) from (endpoints_child b b₁ b₂ s he C R B τ t))
            (Q^k) (R*C) Bp υ v)
      refine ⟨hH,hr.1,hv.trans (mul_le_mul_of_nonneg_right (by
          have hp : 1≤b^N := one_le_pow₀ hb
          unfold geometry
          rw [show 2*N=N+N by omega,pow_add]
          have hh : 1≤b₁*b₂ := by nlinarith
          nlinarith) hH.le),?_⟩
      exact hr.2.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by
        unfold geometry;rw [show 2*N=N+N by omega,pow_add];ring))
  have hm := mul_le_mul_of_nonneg_left (show volume s/(C.absNorm*Q.absNorm^k)≤volume s from div_le_self (volume_pos s).le (by
          have hc := norm_ge_one C (allocation_ne s C B)
          have hq : 1 ≤ (Q.absNorm : ℝ)^k := one_le_pow₀ (norm_ge_one Q hQ)
          nlinarith)) (zero_le_one.trans hg)
  have hpoly := polynomial_caps G (volume s) (volume d) (sourceRadius d) K Z A D ε ξ
    hg hZ.1 hZ.2.2 (volume_pos s) (volume_pos d) hcap.2.1 hK
    (hcap.2.2.1.trans hm) (hcap.2.2.2.trans hm) hVp hKi
  obtain ⟨I,hI⟩ := hlive
  have hi := show I≠0 ∧ seed∣I ∧ (I.absNorm:ℝ)≤CenteredMomentOriginalCommonHarmonic.sourceRadius (child (activeInput (child s C R B τ t)) (Q^k) (R*C) Bp υ v) by
      rw [original_beta] at hI
      have hn:=original_column_norm (child (activeInput (child s C R B τ t)) (Q^k) (R*C) Bp υ v) (R*C * Q^k) seed I hz₁ hz₂ hI
      exact ⟨hn.1,original_column_mask _ _ _ I hI,hn.2⟩
  have hone := (norm_ge_one I hi.1).trans (hi.2.2.trans hcap.2.2.2)
  rw [←mul_div_assoc] at hone
  have h₁ : A+ε≤exponent A D P q ε ξ := le_max_left _ _
  have h₂ : 2*A+D+ε+ξ/2≤exponent A D P q ε ξ :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hpow {x y : ℝ} (h : x≤y) : Z^x≤Z^y := Real.rpow_le_rpow_of_exponent_le hZ.1.le h
  exact ⟨mul_ne_zero (mul_ne_zero hR (allocation_ne s C B)) (pow_ne_zero k hQ),hK,
    hpoly.1.trans (hpow h₁),hcap.2.1,hpoly.2.1.trans (hpow h₁),
    hυ.trans (hpow ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),(show (R*C * Q^k).absNorm ≤Z^(A+P+ε) by
        rw [puncture_norm]
        calc
          _≤_ := by nlinarith [mul_le_mul_of_nonneg_left (by
              simpa  using (le_div_iff₀ (mul_pos
                    (zero_lt_one.trans_le (norm_ge_one C (allocation_ne s C B)))
                    (pow_pos (zero_lt_one.trans_le (norm_ge_one Q hQ)) k))).mp hone) (Nat.cast_nonneg R.absNorm)]
          _≤_ := mul_le_mul hRN
            (mul_le_mul hZ.2.1 hVp (volume_pos s).le (Real.rpow_nonneg (zero_lt_one.trans hZ.1).le _))
            (mul_nonneg (zero_le_one.trans hg) (volume_pos s).le)
            (Real.rpow_nonneg (zero_lt_one.trans hZ.1).le _)
          _=_ := by rw [←Real.rpow_add (zero_lt_one.trans hZ.1),←Real.rpow_add (zero_lt_one.trans hZ.1)];ring).trans (hpow ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),nominal_pos d K hK,
    hpoly.2.2.1.trans (hpow ((by linarith : 2*A+D+ε≤2*A+D+ε+ξ/2).trans h₂)),
    hpoly.2.2.2.1,hpoly.2.2.2.2.trans (hpow h₂)⟩
