module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorSimultaneous

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorRowCount

section
variable (x : ℝ)

def denominator  := 3-17*x/9

def primeWeight  := (2-8*x/9)*(1-x)

def crossing (t)  := ((2-8*x/9)*t-5*x/9)/denominator x

end

def inverseExponent (δ x r : ℝ)  := 1-δ*(x+(1-x)*r)

def plainExponent (δ x t r : ℝ)  := 1-δ*(4*x/9+(2-8*x/9)*(t-r))

def shortExponent (δ x t)  := 1-δ+δ*primeWeight x/denominator x*(3/2-t)

def longExponent (δ t : ℝ)  := 1-δ+(5/6-δ)*(t-1)

lemma denominator_lower {x } (hx : x≤1/2) : 37/18≤denominator x := by
  unfold denominator
  linarith

theorem crossing_bounds {x t } (hx : 0≤x) (hx' : x≤1/2)
    (ht : 1≤t) (ht' : t≤3/2) :
    23/37≤crossing x t ∧ crossing x t≤1 ∧
      1/3≤t-crossing x t ∧ t-crossing x t≤1/2 := by
  have hd : 0<denominator x := lt_of_lt_of_le (by norm_num) (denominator_lower hx')
  have hp : 0≤2-8*x/9 := by linarith
  have hpt := mul_le_mul_of_nonneg_left ht hp
  have hpt' := mul_le_mul_of_nonneg_left ht' hp
  have hm : 0≤1-x := by linarith
  have hmt := mul_le_mul_of_nonneg_left ht hm
  have hmt' := mul_le_mul_of_nonneg_left ht' hm
  have he : t-crossing x t=((1-x)*t+5*x/9)/denominator x := by
    unfold crossing
    apply (eq_div_iff hd.ne').mpr
    rw [sub_mul,div_mul_cancel₀ _ hd.ne']
    unfold denominator
    ring
  refine ⟨(le_div_iff₀ hd).mpr ?_,(div_le_iff₀ hd).mpr ?_,?_,?_⟩
  · unfold denominator
    nlinarith
  · unfold denominator
    nlinarith
  · rw [he]
    apply (le_div_iff₀ hd).mpr
    unfold denominator
    nlinarith
  · rw [he]
    apply (div_le_iff₀ hd).mpr
    unfold denominator
    nlinarith

theorem plain_capacity_comparison {δ x Δ t r m γ }
    (hδ : 0≤δ) (hδ' : δ≤1) (hx : 0≤x) (hx' : x≤1/2)
    (hΔ : 0≤Δ) (hΔ' : Δ≤1/8) (hm : 1/3-γ≤m) (hm' : m≤1/2)
    (hγ : 0≤γ) (hlength : t-r-γ≤m) :
    1-2*δ*m-2*(δ*x)*(1-2*m)/(9/2+12*Δ)≤plainExponent δ x t r+Δ/4+4*γ := by
  have hq : 0≤δ*x := mul_nonneg hδ hx
  have hq' : δ*x≤1/2 := by nlinarith
  have hloss := show 2*(δ * x)*(1-2*m)*(2/9-1/(9/2+12*Δ))≤Δ/4+2*γ by
      have he : 2*(δ * x)*(1-2*m)*(2/9-1/(9/2+12*Δ)) =
          24*(δ * x)*(1-2*m)*Δ/(9/2 *(9/2+12*Δ)) := by field_simp; ring
      rw [he]
      apply (div_le_iff₀ (show 0< 9/2 *(9/2+12*Δ) by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_right (show δ * x *(1-2*m)≤ 1/2 *(1/3+2*γ) from mul_le_mul hq' (by linarith) (by linarith) (by norm_num)) (show 0≤24*Δ by positivity)]
  have hc : 0≤δ*(2-8*x/9) := by nlinarith
  have hc' : δ*(2-8*x/9)≤2 := by
    grind
  have hlinear := mul_le_mul_of_nonneg_left (show t-r-m≤γ by linarith) hc
  have herror := mul_le_mul_of_nonneg_right hc' hγ
  have hid : 1-2*δ*m-2*(δ*x)*(1-2*m)*(2/9) -plainExponent δ x t r =
      δ*(2-8*x/9)*(t-r-m) := by unfold plainExponent; ring
  grind
