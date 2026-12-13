module

public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationAggregate
public import OAI.NumberTheory.DirichletL.Moments.PrimePool

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeInverseAmplification
open scoped Classical ContDiff
open Set Filter HeckeFamily HeckeDyadic

def RawScaleEnergy (data : RowData) (W : ℝ→ℂ) (U D V E : ℝ) : Prop :=
  ∀ R : Finset NonzeroElement,
    (∀ v∈R, 𝒩 ⟮v.val⟯≤U*V^6) →
    ∀ l∈Icc (Real.log D-Real.log V) <| Real.log D,
      ∑ v∈R, ‖polynomial (data.character v) true W (Real.exp l) 0 0‖^2≤E

section
variable (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)

section
variable (S : Finset <| Ideal O) (a b x : ℝ)

def typedPrimePool : Finset PrimeIdeal :=
  CenteredMomentPrimePool.primePool M H S a b x |>.subtype Prime

theorem typedPrimePool_card :
    (typedPrimePool M H S a b x).card=
      (CenteredMomentPrimePool.primePool M H S a b x).card := by
  rw [typedPrimePool,Finset.card_subtype]
  congr 1
  apply Finset.filter_eq_self.mpr
  intro P hP
  exact PNT.AnnularPrimeMass.mem_annularPrimeIdeals _ _ _ _ _ |>.mp
    (Finset.mem_sdiff.mp hP).1 |>.2.1

theorem typedPrimePool_norm (ha : 0≤a) (hab : a≤b) (hx : 0<x)
    (P : PrimeIdeal) (hP : P∈typedPrimePool M H S a b x) :
    (P.val.absNorm : ℝ)≤x*b := by
  exact PNT.AnnularPrimeMass.norm_bounds_of_mem_annularPrimeIdeals ha hab hx
    (Finset.mem_sdiff.mp <| Finset.mem_subtype.mp hP).1 |>.2

end

theorem eventually_fixed_ray_amplification
    (hH : RayOrthogonality.globalUnits M≤H) (S : Finset <| Ideal O)
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφp : tsupport φ⊆Ioi 0) (hφ0 : ∀ y, 0≤φ y) (hφne : φ≠0)
    (a b B : ℝ) (ha : 0<a) (hab : a≤b) (hB : 0<B)
    (hφs : Function.support φ⊆Ioo a b) (hφB : ∀ y, φ y≤B) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (data : RowData) (rows : Finset FreeRow) (W : ℝ→ℂ)
        (wa wb D U E : ℝ),
      0<wa → 0≤wb → Function.support W⊆Icc wa wb → ContDiff ℝ ∞ W →
      0<D → (∀ u∈rows, 𝒩 ⟮u.val⟯≤U) →
      RawScaleEnergy data W U D (x*b) E →
      RawScaleEnergy data (scaleProfile W) U D (x*b) E →
      (∑ u∈rows, ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W D 0 0‖^2)≤
        4*(1+2*Real.log (x*b))*E*Real.log x/(c*x) := by
  obtain ⟨c,hc,hcard⟩ := CenteredMomentPrimePool.eventually_primePool_card M H hH S
    φ hφ hφc hφp hφ0 hφne a b B ha hab hB hφs hφB
  have hb := ha.trans_le hab
  refine ⟨c,hc,?_⟩
  filter_upwards [hcard,eventually_gt_atTop (1 : ℝ),eventually_ge_atTop (1/b)] with x hcard hx hxB
  intro data rows W wa wb D U E hwa hwb hWs hW hD hrows hraw0 hraw1
  have hx0 := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have hc' : c*x/Real.log x≤(typedPrimePool M H S a b x |>.card : ℝ) := by
    rw [typedPrimePool_card]
    exact hcard
  have havg := averaged_energy data rows (typedPrimePool M H S a b x) W wa wb hwa hwb
    hWs hW D U (x*b) E hD (div_le_iff₀ hb |>.mp hxB) hrows
    (typedPrimePool_norm M H S a b x ha.le hab hx0) hraw0 hraw1
  have hh := mul_le_mul_of_nonneg_right hc' (Finset.sum_nonneg fun _ _ => sq_nonneg _) |>.trans havg
  apply le_div_iff₀ (mul_pos hc hx0) |>.mpr
  calc
    _ = c*x/Real.log x*(∑ u∈rows,
      ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W D 0 0‖^2)*Real.log x := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hh hlog.le

end

def amplificationPower (c r : ℝ) : ℝ := max 0 <| ((1+c)*r-1)/6
def sourceExponent (r : ℝ) : ℝ := max 1 <| (1+5*r)/6
theorem amplificationPower_nonneg (c r : ℝ) : 0≤amplificationPower c r := le_max_left _ _

theorem amplificationPower_upper (c r R : ℝ) (hc : c≤1) (hr : 0≤r)
    (hrR : r≤R) : amplificationPower c r≤R/3 := by
  apply max_le <| by linarith
  nlinarith

theorem amplified_exponent (c r : ℝ) :
    1+5*amplificationPower c r=max 1 ((1+5*(1+c)*r)/6) := by
  unfold amplificationPower
  by_cases h : 0≤((1+c)*r-1)/6
  · grind
  grind

theorem amplified_exponent_le (c r R : ℝ) (hc : 0≤c) (hrR : r≤R)
    (hR : 0≤R) : 1+5*amplificationPower c r≤sourceExponent r+5*c*R/6 := by
  rw [amplified_exponent]
  apply max_le
  · have hh := le_max_left 1 <| (1+5*r)/6
    unfold sourceExponent
    nlinarith [mul_nonneg hc hR]
  · have hh := le_max_right 1 <| (1+5*r)/6
    have hh' := mul_le_mul_of_nonneg_left hrR hc
    unfold sourceExponent
    nlinarith

theorem exists_amplification_budget (R ε : ℝ) (hR : 0≤R) (hε : 0<ε) :
    ∃ c κ : ℝ, 0<c ∧ c≤1 ∧ 0<κ ∧
      ∀ r : ℝ, 0≤r → r≤R →
      1+5*amplificationPower c r+κ*(1+6*amplificationPower c r+r)≤
        sourceExponent r+ε/2 := by
  let c := min 1 <| ε/(4*(R+1))
  let κ := ε/(4*(1+3*R))
  have hc : 0<c := lt_min zero_lt_one <| div_pos hε <| by positivity
  have hκ : 0<κ := div_pos hε <| by positivity
  have hc1 : c≤1 := min_le_left _ _
  have hcb : c*(4*(R+1))≤ε := le_div_iff₀ (by positivity) |>.mp <| min_le_right _ _
  have hκb : κ*(4*(1+3*R))=ε := by dsimp [κ]; field_simp
  refine ⟨c,κ,hc,hc1,hκ,?_⟩
  intro r hr hrR
  have hp := amplificationPower_upper c r R hc1 hr hrR
  have he := amplified_exponent_le c r R hc.le hrR hR
  have hraw : κ*(1+6*amplificationPower c r+r)≤κ*(1+3*R) := by
    apply mul_le_mul_of_nonneg_left _ hκ.le
    linarith
  nlinarith

theorem logarithmic_cost_eventually (A b P η : ℝ) (hA : 1≤A)
    (hbA : 1≤b*A) (hP : 0≤P) (hη : 0<η) :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ U : ℝ in atTop, ∀ p : ℝ, 0≤p → p≤P →
      (1+2*Real.log (b*(A*U^p)))*Real.log (A*U^p)≤K*U^η := by
  let K := (1+2*Real.log (b*A)+2*P)*(Real.log A+P)
  have hLA := Real.log_nonneg hA
  have hLB := Real.log_nonneg hbA
  have hK : 0≤K := mul_nonneg (by positivity) <| by positivity
  have hlog := isLittleO_log_rpow_rpow_atTop (2 : ℝ) hη |>.bound (by norm_num : (0 : ℝ)<1)
  refine ⟨K,hK,?_⟩
  filter_upwards [hlog,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℝ)] with U hlog hLU hU
  intro p hp hpP
  have hUp := zero_lt_one.trans_le hU
  have hpow : 0<U^p := Real.rpow_pos_of_pos hUp _
  have hlogx : Real.log (A*U^p)=Real.log A+p*Real.log U := by
    rw [Real.log_mul (ne_of_gt <| zero_lt_one.trans_le hA) hpow.ne',Real.log_rpow hUp]
  have hlogbx : Real.log (b*(A*U^p))=Real.log (b*A)+p*Real.log U := by
    rw [show b*(A*U^p)=b*A*U^p by ring,
      Real.log_mul (ne_of_gt <| zero_lt_one.trans_le hbA) hpow.ne',Real.log_rpow hUp]
  have hfirst : 1+2*Real.log (b*(A*U^p))≤(1+2*Real.log (b*A)+2*P)*Real.log U := by
    rw [hlogbx]
    nlinarith [mul_le_mul_of_nonneg_right hpP (by linarith : 0≤Real.log U),
      mul_le_mul_of_nonneg_left hLU hLB]
  have hsecond : Real.log (A*U^p)≤(Real.log A+P)*Real.log U := by
    rw [hlogx]
    nlinarith [mul_le_mul_of_nonneg_right hpP (by linarith : 0≤Real.log U),
      mul_le_mul_of_nonneg_left hLU hLA]
  have hsq : Real.log U^2≤U^η := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg <| sq_nonneg <| Real.log U,
      abs_of_nonneg <| Real.rpow_nonneg hUp.le _,one_mul] using hlog
  exact le_trans
    (mul_le_mul hfirst hsecond (Real.log_nonneg <| one_le_mul_of_one_le_of_one_le hA <| Real.one_le_rpow hU hp) <| by positivity)
    <| le_of_eq_of_le (by dsimp [K]; ring) <| mul_le_mul_of_nonneg_left hsq hK

theorem amplified_norm_power (U A b p : ℝ) (hU : 0<U) :
    U*(b*(A*U^p))^6=(b*A)^6*U^(1+6*p) := by
  calc
    _ = (b*A)^6*(U ^ᵣ 1*U^(6*p)) := by
      rw [show b*(A*U^p)=b*A*U^p by ring,mul_pow,show (U^p)^6=U^(6*p) by
        rw [←Real.rpow_natCast,←Real.rpow_mul hU.le]
        congr 1
        norm_num
        ring,Real.rpow_one]
      ring
    _ = _ := by rw [←Real.rpow_add hU]

theorem amplified_energy_power (U A b p r κ : ℝ) (hU : 0<U) :
    U*(b*(A*U^p))^6*(U*(b*(A*U^p))^6*U^r)^κ/(A*U^p)=
      (b*A)^6*((b*A)^6)^κ/A*U^(1+5*p+κ*(1+6*p+r)) := by
  rw [amplified_norm_power U A b p hU]
  rw [show (b*A)^6*U^(1+6*p)*U^r=(b*A)^6*U^(1+6*p+r) by
    rw [mul_assoc,←Real.rpow_add hU],Real.mul_rpow (by positivity) <| Real.rpow_nonneg hU.le _,
    ←Real.rpow_mul hU.le]
  calc
    _ = (b*A)^6*((b*A)^6)^κ/A*
        (U^(1+6*p)*U^((1+6*p+r)*κ)/U^p) := by ring
    _ = (b*A)^6*((b*A)^6)^κ/A*U^(1+6*p+(1+6*p+r)*κ-p) := by
      rw [←Real.rpow_add hU,←Real.rpow_sub hU]
  ring

theorem fixed_multiplier_lower (U A p : ℝ) (hU : 1≤U) (hA : 0≤A) (hp : 0≤p) :
    A≤A*U^p := by
  simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow hU hp) hA

theorem amplified_norm_dominates (U A b c r : ℝ) (hU : 1≤U) (hbA : 1≤b*A) :
    (U^r)^(1+c)≤U*(b*(A*U^amplificationPower c r))^6 := by
  have hUp := zero_lt_one.trans_le hU
  rw [amplified_norm_power U A b _ hUp,←Real.rpow_mul hUp.le]
  have he : r*(1+c)≤1+6*amplificationPower c r := by
    have hh := le_max_right 0 <| ((1+c)*r-1)/6
    unfold amplificationPower
    nlinarith
  have hp := Real.rpow_le_rpow_of_exponent_le hU he
  exact hp.trans <| le_mul_of_one_le_left (Real.rpow_nonneg hUp.le _) <| one_le_pow₀ hbA

def RawMoment (data : RowData) (W : ℝ→ℂ) (c κ C : ℝ) : Prop :=
  ∀ H D : ℝ, 1≤H → 0<D → D^(1+c)≤H →
    ∀ rows : Finset NonzeroElement,
      (∀ v∈rows, 𝒩 ⟮v.val⟯≤H) →
      ∑ v∈rows, ‖polynomial (data.character v) true W D 0 0‖^2≤
        C*H*(H*max 1 D)^κ

theorem RawMoment.scaleEnergy {data : RowData} {W : ℝ→ℂ} {c κ C : ℝ}
    (hraw : RawMoment data W c κ C) (hc : 0≤c) (hκ : 0≤κ) (hC : 0≤C)
    (U D V : ℝ) (hD : 1≤D) (hH : 1≤U*V^6) (hHD : D^(1+c)≤U*V^6) :
    RawScaleEnergy data W U D V <| C*(U*V^6)*(U*V^6*D)^κ := by
  intro rows hrows l hl
  have hDp := zero_lt_one.trans_le hD
  have hHp := zero_lt_one.trans_le hH
  have hexp : Real.exp l≤D := by
    rw [←Real.exp_log hDp]
    exact Real.exp_le_exp.mpr hl.2
  have hh := hraw (U*V^6) (Real.exp l) hH (Real.exp_pos l) (Real.rpow_le_rpow (Real.exp_pos l).le hexp (by linarith) |>.trans hHD) rows hrows
  refine hh.trans ?_
  apply mul_le_mul_of_nonneg_left _ <| mul_nonneg hC hHp.le
  bound

end OAI.SevenEighths.HeckeInverseAmplification
