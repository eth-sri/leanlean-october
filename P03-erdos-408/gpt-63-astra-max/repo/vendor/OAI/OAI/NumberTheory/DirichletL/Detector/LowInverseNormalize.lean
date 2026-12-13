module

public import OAI.NumberTheory.DirichletL.Detector.LowSlotScales
public import OAI.NumberTheory.DirichletL.Detector.RayPhaseAmplitude

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

section
open scoped Classical

section
variable {K : ℕ} (ell : Fin K→ℝ)

section
variable (J : Finset <| Fin K)

def lowUnselectedLength : ℝ := ∑i∈J,ell i
def lowSelectedLength : ℝ := ∑i : SelectedSlot J,ell i.val

lemma lowLength_sum :
    lowUnselectedLength ell J+lowSelectedLength ell J=∑i,ell i := by
  rw [lowUnselectedLength,lowSelectedLength,Finset.sum_coe_sort]
  exact Finset.sum_add_sum_compl J ell

end

lemma lowLength_bounds (hell : ∀i,0≤ell i)
    (hsum : ∑i,ell i≤1/6) (J : Finset <| Fin K) :
    0≤lowUnselectedLength ell J ∧ lowUnselectedLength ell J≤1/6 ∧
    0≤lowSelectedLength ell J ∧ lowSelectedLength ell J≤1/6-lowUnselectedLength ell J := by
  have hs : 0≤lowSelectedLength ell J := Finset.sum_nonneg fun i _=>hell i.val
  have he := lowLength_sum ell J
  exact ⟨(Finset.sum_nonneg fun i _=>hell i),by linarith,hs,by linarith⟩

lemma lowUnselectedProduct_norm_lower
    (a Z : ℝ) (ha : 0<a) (hZ : 0<Z) (slots : Fin K→Finset Eis)
    (hslots : ∀i x,x∈slots i→a*Z^ell i≤elementNorm x)
    (J : Finset <| Fin K) (p : LowUnselectedTuple slots J) :
    min 1 a^K*Z^lowUnselectedLength ell J≤elementNorm (∏i : J,(p i).val) := by
  have hc : J.card≤K := by simpa using Finset.card_le_card <| Finset.subset_univ J
  rw [elementNorm_finset_prod]
  calc
    _≤a^J.card*Z^lowUnselectedLength ell J := by
      apply mul_le_mul_of_nonneg_right _ <| by positivity
      exact pow_le_pow_of_le_one (le_of_lt <| lt_min zero_lt_one ha) (min_le_left _ _) hc |>.trans
        <| pow_le_pow_left₀ (by positivity) (min_le_right _ _) _
    _ ≤ _ :=
      le_of_eq_of_le (by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,
        ←Real.rpow_sum_of_pos hZ,Finset.sum_coe_sort]
      rfl) <| Finset.prod_le_prod₀ (fun _ _=>by positivity) fun i _=>hslots i.val _ (p i).property

end

lemma lowPhysicalScale_source (C : CalibrationData) (Z L : ℝ) (hZ : 0<Z) :
    lowPhysicalScale C (Z ^ᵣ (17/48)/L) (Z ^ᵣ (23/48)/L)=
      elementNorm C.generator*Z ^ᵣ (5/6)/L^2 := by
  unfold lowPhysicalScale
  rw [←show Z ^ᵣ (17/48)*Z ^ᵣ (23/48)=Z ^ᵣ (5/6) by rw [←Real.rpow_add hZ];norm_num]
  ring

lemma lowPhysicalScale_nominal_bound (C : CalibrationData) (Z L c d : ℝ)
    (hZ : 0<Z) (hc : 0<c) (hL : c*Z^d≤L) :
    lowPhysicalScale C (Z ^ᵣ (17/48)/L) (Z ^ᵣ (23/48)/L)≤
      elementNorm C.generator/c^2*Z ^ᵣ (5/6-2*d) := by
  rw [lowPhysicalScale_source C Z L hZ]
  exact le_of_le_of_eq (div_le_div_of_nonneg_left (by unfold elementNorm;positivity) (by positivity)
        <| pow_le_pow_left₀ (by positivity) hL 2) <| by
      rw [mul_pow,show (Z^d)^2=Z^(2*d) by
        rw [←Real.rpow_natCast,←Real.rpow_mul hZ.le]
        congr 1
        push_cast
        ring,Real.rpow_sub hZ]
      ring

variable {K : ℕ} (ell : Fin K→ℝ) (hell : ∀i,0≤ell i) (J : Finset <| Fin K)

lemma lowSelectedScale_product (Z : ℝ) (hZ : 0<Z) :
    (∏i∈Finset.univ\J,Z^ell i)=Z^lowSelectedLength ell J := by
  rw [lowSelectedLength,Finset.sum_coe_sort,Real.rpow_sum_of_pos hZ]

include hell in
lemma lowSelectedCaps_product (Z b : ℝ) (hZ : 1≤Z) :
    (∏i : SelectedSlot J,max 1 (b*Z^ell i.val))≤
      max 1 b^K*Z^lowSelectedLength ell J := by
  have hc : Fintype.card (SelectedSlot J)≤K := by
    simpa only [Fintype.card_coe,Finset.card_univ,Fintype.card_fin] using Finset.card_le_card <| Finset.subset_univ (Finset.univ\J)
  calc
    _≤∏i : SelectedSlot J,max 1 b*Z^ell i.val := by
      apply Finset.prod_le_prod₀ fun _ _=>le_trans zero_le_one <| le_max_left _ _
      intro i hi
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) <| Real.one_le_rpow hZ <| hell i.val
      · bound
    _ ≤ _ :=
      le_of_eq_of_le (by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
        ←Real.rpow_sum_of_pos <| lt_of_lt_of_le zero_lt_one hZ]
      rfl) <| mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left _ _) hc) <| by positivity

end
open scoped Classical

section
variable {K : ℕ} (ell : Fin K→ℝ)

lemma lowUnselectedProduct_norm_upper_nominal
    (b Z : ℝ) (hZ : 0<Z) (slots : Fin K→Finset ActualEisensteinCubic.O)
    (hslots : ∀i x,x∈slots i→elementNorm x≤b*Z^ell i)
    (J : Finset <| Fin K) (p : LowUnselectedTuple slots J) :
    elementNorm (∏i : J,(p i).val)≤max 1 b^K*Z^lowUnselectedLength ell J := by
  have hc : J.card≤K := by simpa using Finset.card_le_card <| Finset.subset_univ J
  rw [elementNorm_finset_prod]
  calc
    _ ≤ max 1 b^J.card*Z^lowUnselectedLength ell J :=
      le_of_le_of_eq (Finset.prod_le_prod₀
      (fun _ _=>by unfold elementNorm;positivity)
      fun i _=>hslots i.val _ (p i).property |>.trans
        <| mul_le_mul_of_nonneg_right (le_max_right _ _) <| by positivity) <| by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,
        ←Real.rpow_sum_of_pos hZ,Finset.sum_coe_sort]
      rfl
    _≤_ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_left _ _) hc) <| by positivity

theorem eventually_low_selected_caps (hell : ∀i,0≤ell i)
    (b ε : ℝ) (hε : 0<ε) :
    ∀ᶠZ : ℝ in Filter.atTop,1<Z ∧ ∀J : Finset <| Fin K,
      (∏i : SelectedSlot J,max 1 (b*Z^ell i.val))≤Z^(lowSelectedLength ell J+ε/2) := by
  have hp : 0<ε/2 := by linarith
  filter_upwards [Filter.eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hp).eventually (Filter.eventually_ge_atTop <| max 1 b^K)] with Z hZ hc
  refine ⟨hZ,?_⟩
  intro J
  apply lowSelectedCaps_product ell hell J Z b hZ.le |>.trans
  calc
    _≤Z^(ε/2)*Z^lowSelectedLength ell J := mul_le_mul_of_nonneg_right hc <| by positivity
    _=_ := by rw [←Real.rpow_add <| lt_trans zero_lt_one hZ];congr 1;ring

end

section
variable (Z T ell0 : ℝ)

def lowCentralShift : ℝ := Real.logb Z T-1-ell0

lemma lowCentralShift_scale (hZ : 1<Z) (hT : 0<T) :
    Z^(1+ell0+lowCentralShift Z T ell0)=T := by
  rw [lowCentralShift,show 1+ell0+(Real.logb Z T-1-ell0)=Real.logb Z T by ring]
  exact Real.rpow_logb (lt_trans zero_lt_one hZ) (ne_of_gt hZ) hT

end

section
variable (Z T ell ε : ℝ)

lemma lowCentralShift_bound (hZ : 1<Z) (hT : 0<T) (hε : 0≤ε)
    (hlo : Z^(1+ell-ε/2)≤T) (hhi : T≤Z^(1+ell+ε/2)) :
    |lowCentralShift Z T <| ell+ε/2|≤ε := by
  rw [←lowCentralShift_scale Z T (ell+ε/2) hZ hT,Real.rpow_le_rpow_left_iff hZ] at hlo hhi
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma lowCentral_ratio_bounds (hZ : 0<Z)
    (hlo : Z^(-ε/2)≤T/Z^(1+ell)) (hhi : T/Z^(1+ell)≤Z^(ε/2)) :
    Z^(1+ell-ε/2)≤T ∧ T≤Z^(1+ell+ε/2) := by
  constructor
  · convert (le_div_iff₀ (Real.rpow_pos_of_pos hZ <| 1+ell) |>.mp hlo) using 1
    rw [←Real.rpow_add hZ]
    congr 1
    ring
  · convert (div_le_iff₀ (Real.rpow_pos_of_pos hZ <| 1+ell) |>.mp hhi) using 1
    rw [←Real.rpow_add hZ]
    congr 1
    ring

end

lemma low_inverse_power_cancel (Z d α : ℝ) (hZ : 0<Z) :
    Z^(5/6-2*d+α)*(Z^d)^2/Z ^ᵣ (5/6)=Z^α := by
  rw [show (Z^d)^2=Z^(2*d) by
    rw [←Real.rpow_natCast,←Real.rpow_mul hZ.le]
    congr 1
    push_cast
    ring,←Real.rpow_add hZ,←Real.rpow_sub hZ]
  congr 1
  ring

lemma low_inverse_sqrt_normalized (q C B Z L d α H E : ℝ) (n : ℕ)
    (hq : 0<q) (hC : 0≤C) (_hB : 0≤B) (hZ : 0<Z) (hL : 0<L) (hH : 1≤H)
    (hE : 0≤E) (hEL : E≤C*H^n*Z^(5/6-2*d+α)) (hLB : L≤B*Z^d) :
    Real.sqrt E/Real.sqrt (q*Z ^ᵣ (5/6)/L^2)≤
      Real.sqrt (C*B^2/q)*H^n*Z^(α/2) := by
  have hratio : E/(q*Z ^ᵣ (5/6)/L^2)≤C*B^2/q*H^n*Z^α := by
    calc
      _ ≤ C*H^n*Z^(5/6-2*d+α)*L^2/(q*Z ^ᵣ (5/6)) :=
        le_of_le_of_eq (div_le_div_of_nonneg_right hEL <| by positivity) <| by field_simp
      _≤C*H^n*Z^(5/6-2*d+α)*(B*Z^d)^2/(q*Z ^ᵣ (5/6)) := by
        gcongr
      _=C*B^2/q*H^n*(Z^(5/6-2*d+α)*(Z^d)^2/Z ^ᵣ (5/6)) := by ring
    rw [low_inverse_power_cancel Z d α hZ]
  rw [←Real.sqrt_div hE]
  apply Real.sqrt_le_sqrt hratio |>.trans
  rw [Real.sqrt_mul <| by positivity,Real.sqrt_mul <| by positivity]
  rw [show Real.sqrt (Z^α)=Z^(α/2) by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hZ.le]
    congr 1
    ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr <| Or.inr <| one_le_pow₀ hH) <| by positivity) <| by positivity

end OAI.SevenEighths.ProbePhysical
