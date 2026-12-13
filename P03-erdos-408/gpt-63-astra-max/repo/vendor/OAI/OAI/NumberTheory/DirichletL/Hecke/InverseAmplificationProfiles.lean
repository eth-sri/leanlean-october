module

public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationRaw
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationConjugation

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeInverseAmplification
open scoped Classical ContDiff
open Set Filter HeckeFamily HeckeDyadic

theorem no_slot_endpoint
    (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)
    (hH : RayOrthogonality.globalUnits M≤H) (S : Finset <| Ideal O)
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφp : tsupport φ⊆Ioi 0) (hφ0 : ∀ y, 0≤φ y) (hφne : φ≠0)
    (a b B : ℝ) (ha : 0<a) (hab : a≤b) (hB : 0<B)
    (hφs : Function.support φ⊆Ioo a b) (hφB : ∀ y, φ y≤B)
    (R ε : ℝ) (hR : 0≤R) (hε : 0<ε) :
    ∃ c κ K : ℝ, 0<c ∧ c≤1 ∧ 0<κ ∧ 0≤K ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (r : ℝ) (data : RowData) (rows : Finset FreeRow) (W : ℝ→ℂ)
        (wa wb C : ℝ),
      0≤r → r≤R → 0≤C →
      0<wa → 0≤wb → Function.support W⊆Icc wa wb → ContDiff ℝ ∞ W →
      (∀ u∈rows, 𝒩 ⟮u.val⟯≤U) →
      RawMoment data W c κ C → RawMoment data (scaleProfile W) c κ C →
      (∑ u∈rows, ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W (U^r) 0 0‖^2)≤
        C*K*U^(sourceExponent r+ε) := by
  obtain ⟨c,κ,hc,hc1,hκ,hbudget⟩ := exists_amplification_budget R ε hR hε
  obtain ⟨d,hd,havg⟩ := eventually_fixed_ray_amplification M H hH S φ hφ hφc hφp
    hφ0 hφne a b B ha hab hB hφs hφB
  obtain ⟨x0,hx0⟩ := eventually_atTop.mp havg
  let A := max 1 <| max x0 <| 1/b
  have hb := ha.trans_le hab
  have hA : 1≤A := le_max_left _ _
  have hAp := zero_lt_one.trans_le hA
  have hAx0 : x0≤A := le_max_left _ _ |>.trans <| le_max_right _ _
  have hbA : 1≤b*A := by
    have hh : 1/b≤A := le_max_right _ _ |>.trans <| le_max_right _ _
    have hh' := div_le_iff₀ hb |>.mp hh
    nlinarith
  obtain ⟨Klog,hKlog,hlog⟩ := logarithmic_cost_eventually A b (R/3) (ε/2)
    hA hbA (by positivity) <| by positivity
  let F := (b*A)^6*((b*A)^6)^κ/A
  let K := 4/d*F*Klog
  have hK : 0≤K := by dsimp [K]; positivity
  refine ⟨c,κ,K,hc,hc1,hκ,hK,?_⟩
  filter_upwards [hlog,eventually_ge_atTop (1 : ℝ)] with U hlog hU
  intro r data rows W wa wb C hr hrR hC hwa hwb hWs hW hrows hraw0 hraw1
  let p := amplificationPower c r
  let x := A*U^p
  let D := U^r
  let V := b*x
  let N := U*V^6
  have hUp := zero_lt_one.trans_le hU
  have hp := amplificationPower_nonneg c r
  have hxA := fixed_multiplier_lower U A p hU hAp.le hp
  have hV : 1≤V := by
    change 1≤b*(A*U^p)
    rw [←mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hbA <| Real.one_le_rpow hU hp
  have hD := Real.one_le_rpow hU hr
  have hDp := zero_lt_one.trans_le hD
  have hN : 1≤N := one_le_mul_of_one_le_of_one_le hU <| one_le_pow₀ hV
  have hDN := amplified_norm_dominates U A b c r hU hbA
  have hxb := mul_comm x b
  have hav := hx0 x (hAx0.trans hxA) data rows W wa wb D U
    (C*N*(N*D)^κ) hwa hwb hWs hW hDp hrows
    (by rw [hxb]; exact hraw0.scaleEnergy hc.le hκ.le hC U D V hD hN hDN)
    <| by rw [hxb]; exact hraw1.scaleEnergy hc.le hκ.le hC U D V hD hN hDN
  have hlog' := hlog p hp <| amplificationPower_upper c r R hc1 hr hrR
  have hnorm :=
    amplified_energy_power U A b p r κ hUp
  have hexp := hbudget r hr hrR
  have hpow : U^(1+5*p+κ*(1+6*p+r)+ε/2)≤U^(sourceExponent r+ε) :=
    Real.rpow_le_rpow_of_exponent_le hU <| by linarith
  calc
    _ ≤ C*(4/d)*(N*(N*D)^κ/x)*((1+2*Real.log (b*x))*Real.log x) :=
      le_of_le_of_eq hav <| by
      ring
    _ = C*(4/d)*F*((1+2*Real.log (b*x))*Real.log x)*
        U^(1+5*p+κ*(1+6*p+r)) := by rw [hnorm]; ring
    _ ≤ C*(4/d)*F*(Klog*U^(ε/2))*U^(1+5*p+κ*(1+6*p+r)) := by
      gcongr <;> linarith
    _ ≤ _ :=
      le_of_eq_of_le (by
      rw [Real.rpow_add hUp (1+5*p+κ*(1+6*p+r)) <| ε/2]
      ring) <| mul_le_mul_of_nonneg_left hpow <| mul_nonneg hC hK

open scoped Topology

section
variable (W : ℝ→ℂ)

def twistProfile (σ freq x : ℝ) : ℂ := W x*(x : ℂ)^(-shift σ freq)

theorem twistProfile_support (σ freq : ℝ) :
    Function.support (twistProfile W σ freq)⊆Function.support W := fun x hx hw => hx <| by simp [twistProfile,hw]

end

theorem polynomial_twistProfile (χ : Character) (inv : Bool) (W : ℝ→ℂ)
    (D σ freq : ℝ) :
    polynomial χ inv (twistProfile W σ freq) D 0 0=polynomial χ inv W D σ freq := by
  unfold polynomial
  congr 1
  apply tsum_congr
  intro J
  simp [summand,twistProfile,HeckeDyadic.shift,mul_assoc]

theorem twistProfile_smooth (W : ℝ→ℂ) (σ freq a b : ℝ) (ha : 0<a)
    (hs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ <| twistProfile W σ freq := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0<x
  · apply ContDiffAt.congr_of_eventuallyEq _ <| by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        unfold twistProfile
        rw [Complex.cpow_def_of_ne_zero <| Complex.ofReal_ne_zero.mpr hy.ne',
          ←Complex.ofReal_log hy.le]
    apply hW.contDiffAt.mul
    apply Complex.contDiff_exp.contDiffAt.comp x
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiffAt_log.mpr hx.ne') |>.mul contDiffAt_const
  · have he : twistProfile W σ freq =ᶠ[nhds x] (fun _ => 0) := by
      filter_upwards [isOpen_Iio.mem_nhds (lt_of_le_of_lt (le_of_not_gt hx) ha)] with y hy
      simp [twistProfile,show W y=0 by
        by_contra hn
        exact not_le_of_gt hy (hs hn).1]
    exact contDiffAt_const.congr_of_eventuallyEq he

end OAI.SevenEighths.HeckeInverseAmplification
