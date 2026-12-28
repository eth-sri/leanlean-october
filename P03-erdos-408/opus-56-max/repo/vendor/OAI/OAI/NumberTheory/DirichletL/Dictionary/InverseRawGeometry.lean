module

public import OAI.NumberTheory.DirichletL.Inversion.InitialCanonicalState
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationRaw

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseRawGeometry

section
variable (c : ℝ)

def capacityGap :=c/(1+c)

section
variable (hc : 0<c)
include hc

theorem capacityGap_pos : 0<capacityGap c :=
  div_pos hc (by linarith)

theorem capacityGap_lt_one : capacityGap c<1 := by
  apply (div_lt_one (by linarith)).mpr
  linarith

end

end

theorem raw_log_capacity (H D c) (hH : 1<H) (hD : 1≤D) (hc : 0<c)
    (hcap : D^(1+c)≤H) :
    0≤Real.logb H D ∧ Real.logb H D≤1-capacityGap c ∧
    2*Real.logb H D≤3-capacityGap c ∧ H^ Real.logb H D =D := by
  have hDp := zero_lt_one.trans_le hD
  have hlogH := Real.log_pos hH
  have hh:=Real.log_le_log (Real.rpow_pos_of_pos hDp (1+c)) hcap
  rw [Real.log_rpow hDp] at hh
  have hr : Real.logb H D≤1/(1+c) := by
    unfold Real.logb
    apply (le_div_iff₀ (by linarith)).mpr
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hlogH).mpr
    linarith
  have he : 1/(1+c)=1-capacityGap c := by
    unfold capacityGap
    field_simp
    ring
  have hg:=(capacityGap_pos c hc).le
  exact ⟨div_nonneg (Real.log_nonneg hD) hlogH.le,hr.trans_eq he,
    by linarith,Real.rpow_logb (zero_lt_one.trans hH) (ne_of_gt hH) hDp⟩

theorem raw_fixed_reserves (c κ) (hc : 0<c) (hκ : 0<κ) :
    ∃η τ π ε,0<η ∧ 0<τ ∧ 0<π ∧ 0<ε ∧
      η≤1 ∧ η≤capacityGap c/200 ∧ τ≤capacityGap c/200 ∧
      40*η+π+ε≤κ := by
  let η:=min (capacityGap c/200) (min (κ/100) (1/100))
  have hg:=capacityGap_pos c hc
  have hη : 0<η:=by positivity
  have hηg : η≤capacityGap c/200:=min_le_left _ _
  have hηκ : η≤κ/100:=by grind
  have hη1 : η≤1/100:=by grind
  refine ⟨η,η,κ/4,κ/4,hη,hη,by positivity,by positivity,by linarith,hηg,hηg,?_⟩
  linarith

theorem raw_output_budget (H D κ e : ℝ) (hH : 1≤H) (hκ : 0≤κ) (he : e≤κ) :
    H^(1+e)≤H*(H*max 1 D)^κ := by
  have hHp := zero_lt_one.trans_le hH
  rw [Real.rpow_add hHp,Real.rpow_one]
  apply mul_le_mul_of_nonneg_left _ hHp.le
  calc
    _≤_:=Real.rpow_le_rpow_of_exponent_le hH he
    _≤_:=Real.rpow_le_rpow hHp.le (by nlinarith [le_max_left 1 D]) hκ
