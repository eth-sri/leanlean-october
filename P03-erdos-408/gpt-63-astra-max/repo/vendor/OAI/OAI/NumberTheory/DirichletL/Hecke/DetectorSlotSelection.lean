module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicGeometry
public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicLengths

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorRowCount

def denominator (x : ℝ) : ℝ := 3-17*x/9
def primeWeight (x : ℝ) : ℝ := (2-8*x/9)*(1-x)
def crossing (x t : ℝ) : ℝ := ((2-8*x/9)*t-5*x/9)/denominator x
def inverseExponent (δ x r : ℝ) : ℝ := 1-δ*(x+(1-x)*r)
def plainExponent (δ x t r : ℝ) : ℝ := 1-δ*(4*x/9+(2-8*x/9)*(t-r))
def shortExponent (δ x t : ℝ) : ℝ := 1-δ+δ*primeWeight x/denominator x*(3/2-t)
def longExponent (δ t : ℝ) : ℝ := 1-δ+(5/6-δ)*(t-1)

lemma denominator_lower {x : ℝ} (hx : x≤1/2) : 37/18≤denominator x := by
  unfold denominator
  linarith

theorem crossing_bounds {x t : ℝ} (hx : 0≤x) (hx' : x≤1/2)
    (ht : 1≤t) (ht' : t≤3/2) :
    23/37≤crossing x t ∧ crossing x t≤1 ∧
      1/3≤t-crossing x t ∧ t-crossing x t≤1/2 := by
  have hd : 0<denominator x := lt_of_lt_of_le (by norm_num) <| denominator_lower hx'
  have hp : 0≤2-8*x/9 := by linarith
  have hpt := mul_le_mul_of_nonneg_left ht hp
  have hpt' := mul_le_mul_of_nonneg_left ht' hp
  have hm : 0≤1-x := by linarith
  have hmt := mul_le_mul_of_nonneg_left ht hm
  have hmt' := mul_le_mul_of_nonneg_left ht' hm
  have he : t-crossing x t=((1-x)*t+5*x/9)/denominator x := by
    unfold crossing
    apply eq_div_iff hd.ne' |>.mpr
    rw [sub_mul,div_mul_cancel₀ _ hd.ne']
    unfold denominator
    ring
  refine ⟨le_div_iff₀ hd |>.mpr ?_,div_le_iff₀ hd |>.mpr ?_,?_,?_⟩
  · unfold denominator
    nlinarith
  · unfold denominator
    nlinarith
  · rw [he]
    apply le_div_iff₀ hd |>.mpr
    unfold denominator
    nlinarith
  · rw [he]
    apply div_le_iff₀ hd |>.mpr
    unfold denominator
    nlinarith

section
variable (δ x t : ℝ) (hd : denominator x≠0)
include hd

lemma inverse_at_crossing :
    inverseExponent δ x (crossing x t)=shortExponent δ x t := by
  unfold inverseExponent crossing shortExponent primeWeight
  field_simp
  unfold denominator
  ring

lemma plain_at_crossing :
    plainExponent δ x t (crossing x t)=shortExponent δ x t := by
  unfold plainExponent crossing shortExponent primeWeight
  field_simp
  unfold denominator
  ring

end

theorem selected_short_bound {δ x t r : ℝ} (hδ : 0≤δ) (_hx : 0≤x) (hx' : x≤1/2) :
    (r≤crossing x t → plainExponent δ x t r≤shortExponent δ x t) ∧
      (crossing x t≤r → inverseExponent δ x r≤shortExponent δ x t) := by
  have hd : denominator x≠0 := ne_of_gt <| lt_of_lt_of_le (by norm_num) <| denominator_lower hx'
  constructor
  · intro hr
    rw [←plain_at_crossing δ x t hd]
    unfold plainExponent
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr <| mul_le_mul_of_nonneg_left hr <| show 0≤2-8*x/9 by linarith)]
  · intro hr
    rw [←inverse_at_crossing δ x t hd]
    unfold inverseExponent
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr <| mul_le_mul_of_nonneg_left hr <| show 0≤1-x by linarith)]

lemma short_ge_base {δ x t : ℝ} (hδ : 0≤δ) (_hx : 0≤x) (hx' : x≤1/2)
    (ht : t≤3/2) : 1-δ≤shortExponent δ x t := by
  exact le_add_of_nonneg_right <| mul_nonneg (div_nonneg (mul_nonneg hδ <| mul_nonneg (by linarith) <| by linarith) (lt_of_lt_of_le (by norm_num) <| denominator_lower hx').le) <| by linarith

theorem capacity_loss {q m Δ γ : ℝ} (_hq : 0≤q) (hq' : q≤1/2)
    (hm : 1/3-γ≤m) (hm' : m≤1/2) (hΔ : 0≤Δ) (hΔ' : Δ≤1/8) (hγ : 0≤γ) :
    2*q*(1-2*m)*(2/9-1/(9/2+12*Δ))≤Δ/4+2*γ := by
  have hd : 0<9/2+12*Δ := by linarith
  have hden : (16 : ℝ)≤9/2*(9/2+12*Δ) := by nlinarith
  have hqmul :=
    mul_le_mul hq' (by linarith) (by linarith) <| by norm_num
  have hn := mul_le_mul_of_nonneg_right hqmul <| show 0≤24*Δ by positivity
  have hg := mul_le_mul_of_nonneg_left hΔ' <| show 0≤24*γ by positivity
  have he : 2*q*(1-2*m)*(2/9-1/(9/2+12*Δ)) =
      24*q*(1-2*m)*Δ/(9/2*(9/2+12*Δ)) := by field_simp; ring
  rw [he]
  apply div_le_iff₀ (show 0<9/2*(9/2+12*Δ) by positivity) |>.mpr
  have hb := mul_le_mul_of_nonneg_left hden <| show 0≤Δ/4+2*γ by positivity
  nlinarith

theorem plain_capacity_comparison {δ x Δ t r m γ : ℝ}
    (hδ : 0≤δ) (hδ' : δ≤1) (hx : 0≤x) (hx' : x≤1/2)
    (hΔ : 0≤Δ) (hΔ' : Δ≤1/8) (hm : 1/3-γ≤m) (hm' : m≤1/2)
    (hγ : 0≤γ) (hlength : t-r-γ≤m) :
    1-2*δ*m-2*(δ*x)*(1-2*m)/(9/2+12*Δ)≤plainExponent δ x t r+Δ/4+4*γ := by
  have hloss := capacity_loss (mul_nonneg hδ hx) (mul_le_mul hδ' hx' hx (by norm_num) |>.trans_eq <| by ring) hm hm' hΔ hΔ' hγ
  have hc : 0≤δ*(2-8*x/9) := mul_nonneg hδ <| by linarith
  have hc' : δ*(2-8*x/9)≤2 := by
    have hh := mul_le_mul_of_nonneg_right hδ' <| show 0≤2-8*x/9 by linarith
    nlinarith
  have hlinear := mul_le_mul_of_nonneg_left (show t-r-m≤γ by linarith) hc
  have herror := mul_le_mul_of_nonneg_right hc' hγ
  have hid : 1-2*δ*m-2*(δ*x)*(1-2*m)*(2/9)-plainExponent δ x t r =
      δ*(2-8*x/9)*(t-r-m) := by unfold plainExponent; ring
  grind

lemma inverse_zero_capacity {δ r ν : ℝ} (hδ : 0≤δ)
    (hcap : (1-r)/2≤ν) : 1-δ*r≤1-δ+2*δ*ν := by
  nlinarith

lemma plain_zero_capacity {δ m κ ν : ℝ} (hδ : 0≤δ) (hκ : 0<κ)
    (hκ' : κ≤1) (hν : 0≤ν) (hcap : (1-2*m)/(6*κ)≤ν) :
    1-2*δ*m≤1-δ+6*δ*ν := by
  have hh := div_le_iff₀ (show 0<6*κ by positivity) |>.mp hcap
  have hk := mul_le_mul_of_nonneg_right hκ' hν
  nlinarith

lemma long_count_bound {δ r t γ : ℝ} (hδ : δ≤5/6) (_hγ : 0≤γ)
    (hr : r≤t+γ) :
    1-5/6+(5/6-δ)*r≤longExponent δ t+(5/6-δ)*γ := by
  have hh := mul_le_mul_of_nonneg_left hr <| show 0≤5/6-δ by linarith
  unfold longExponent
  nlinarith

end OAI.SevenEighths.HeckeDetectorRowCount

namespace OAI.SevenEighths.HeckeDetectorSlotSelection
open scoped Classical

variable {α : Type*} (s : Finset α) (w g : α→ℝ)

section
variable (G mesh : ℝ) (hG : 0≤G) (hmesh : 0≤mesh) (hw : ∀ i∈s, 0≤w i) (hwm : ∀ i∈s, w i≤mesh)
  (hg : ∀ i∈s, 0≤g i) (hgG : ∀ i∈s, g i≤G) (q z : ℝ) (hq : 0≤q) (hqG : q≤G) (hz : 0≤z)
  (hzs : z≤∑ i∈s, w i)
include hG hmesh hw hwm hgG hq hqG hz hzs

include hg in
theorem whole_slots (hmean : q*(∑ i∈s, w i)≤∑ i∈s, w i*g i) :
    ∃ T : Finset α, T⊆s ∧ (∑ i∈T, w i)≤z ∧ q*z-G*mesh≤∑ i∈T, w i*g i := by
  classical
  induction s using Finset.strongInductionOn generalizing q z with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a,ha,hmax⟩ := s.exists_max_image g hs
      by_cases hza : z≤w a
      · refine ⟨∅,Finset.empty_subset _,by simpa using hz,?_⟩
        have hprod := mul_le_mul hqG (hza.trans <| hwm a ha) hz hG
        exact (sub_nonpos.mpr hprod)
      have haz := lt_of_not_ge hza
      let s' := s.erase a
      have hss := Finset.erase_ssubset ha
      have hsub := Finset.erase_subset a s
      have hsum : ∑ i∈s, w i=w a+∑ i∈s', w i := by
        simpa [s',add_comm] using Finset.sum_erase_add s w ha |>.symm
      have hgain : ∑ i∈s, w i*g i=w a*g a+∑ i∈s', w i*g i := by
        simpa [s',add_comm] using Finset.sum_erase_add s (fun i => w i*g i) ha |>.symm
      let W := ∑ i∈s', w i
      let A := ∑ i∈s', w i*g i
      have hW : 0<W := by rw [hsum] at hzs; dsimp [W]; linarith
      have hA := Finset.sum_nonneg fun i hi => mul_nonneg (hw i <| hsub hi) <| hg i <| hsub hi
      have hAg : A≤W*g a := le_of_le_of_eq (Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (hmax i <| hsub hi) <| hw i <| hsub hi) <| by rw [Finset.sum_mul]
      let q' := A/W
      have hq' := div_nonneg hA hW.le
      have hq'a := div_le_iff₀ hW |>.mpr <| by simpa [mul_comm] using hAg
      have hq'G := hq'a.trans <| hgG a ha
      have he := div_mul_cancel₀ A hW.ne'
      obtain ⟨T,hTs,hTz,hTgain⟩ := ih s' hss
        (fun i hi => hw i <| hsub hi) (fun i hi => hwm i <| hsub hi)
        (fun i hi => hg i <| hsub hi) (fun i hi => hgG i <| hsub hi)
        q' (z-w a) hq' hq'G (sub_nonneg.mpr haz.le) (by rw [hsum] at hzs; linarith) he.le
      have haT := fun h => Finset.mem_erase.mp (hTs h) |>.1 rfl
      refine ⟨insert a T,Finset.insert_subset_iff.mpr ⟨ha,hTs.trans hsub⟩,?_,?_⟩
      · rw [Finset.sum_insert haT]
        linarith
      · rw [Finset.sum_insert haT]
        have hprefix : q*z≤w a*g a+q'*(z-w a) := by
          rw [hsum,hgain] at hmean
          change q*(w a+W)≤w a*g a+A at hmean
          rw [←he] at hmean
          by_cases hqq : q≤q'
          · have h1 := mul_le_mul_of_nonneg_right hqq hz
            have h2 := mul_le_mul_of_nonneg_left hq'a <| hw a ha
            nlinarith
          · have hqq' : 0≤q-q' := by linarith
            have h1 := mul_le_mul_of_nonneg_left hzs hqq'
            rw [hsum] at h1
            linarith
        linarith
    · have he := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      have hz0 : z=0 := by simpa using le_antisymm hzs hz
      refine ⟨∅,Finset.empty_subset _,by simpa using hz,?_⟩
      simp only [Finset.sum_empty,hz0,mul_zero,zero_sub]
      exact neg_nonpos.mpr <| mul_nonneg hG hmesh

theorem whole_positive_slots (hmean : q*(∑ i∈s, w i)≤∑ i∈s, w i*max (g i) 0) :
    ∃ T : Finset α, T⊆s ∧ (∀ i∈T, 0<g i) ∧
      (∑ i∈T, w i)≤z ∧ q*z-G*mesh≤∑ i∈T, w i*g i := by
  classical
  obtain ⟨T,hTs,hTz,hTgain⟩ := whole_slots s w (fun i => max (g i) 0) G mesh hG hmesh
    hw hwm (fun i hi => le_max_right _ _) (fun i hi => max_le (hgG i hi) hG)
    q z hq hqG hz hzs hmean
  let P := T.filter (0<g ·)
  have hPT : P⊆T := Finset.filter_subset _ _
  refine ⟨P,hPT.trans hTs,fun i hi => Finset.mem_filter.mp hi |>.2,?_,?_⟩
  · exact Finset.sum_le_sum_of_subset_of_nonneg hPT (fun i hi _ => hw i <| hTs hi) |>.trans hTz
  · have he : (∑ i∈T, w i*max (g i) 0)=∑ i∈P, w i*g i := Eq.trans (by
          symm
          apply Finset.sum_subset hPT
          intro i hi hn
          grind)
        <| Finset.sum_congr rfl fun i hi => by
          rw [max_eq_left (Finset.mem_filter.mp hi).2.le]
    rwa [he] at hTgain

end

theorem selected_product_spike
    (U δ mesh q z : ℝ) (hU : 1≤U) (hδ : 0≤δ) (hmesh : 0≤mesh)
    (hw : ∀ i∈s, 0≤w i) (hwm : ∀ i∈s, w i≤mesh)
    (hg : ∀ i∈s, g i≤δ/2) (hq : 0≤q) (hqδ : q≤δ/2) (hz : 0≤z)
    (hzs : z≤∑ i∈s, w i) (hmean : q*(∑ i∈s, w i)≤∑ i∈s, w i*max (g i) 0)
    : ∃ T : Finset α, T⊆s ∧ (∀ i∈T, 0<g i) ∧ (∑ i∈T, w i)≤z ∧
      ∀ Q : α→ℂ, (∀ i∈s, 0<g i → U^(2*w i*g i)≤‖Q i‖^2) →
        U^(2*q*z-δ*mesh)≤‖∏ i∈T, Q i‖^2 := by
  obtain ⟨T,hTs,hTpos,hTz,hgain⟩ := whole_positive_slots s w g (δ/2) mesh
    (by positivity) hmesh hw hwm hg q z hq hqδ hz hzs hmean
  refine ⟨T,hTs,hTpos,hTz,?_⟩
  intro Q hQ
  have hUp : 0<U := by linarith
  exact le_trans
    (le_of_le_of_eq
      (Real.rpow_le_rpow_of_exponent_le hU <| by
      have he : (∑ i∈T, 2*w i*g i)=2*(∑ i∈T, w i*g i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      linarith)
      <| Real.rpow_sum_of_pos hUp _ _)
    <| le_of_le_of_eq
      (Finset.prod_le_prod₀ (fun i hi => Real.rpow_nonneg hUp.le _)
      fun i hi => hQ i (hTs hi) <| hTpos i hi)
      <| by rw [norm_prod,Finset.prod_pow]

end OAI.SevenEighths.HeckeDetectorSlotSelection
