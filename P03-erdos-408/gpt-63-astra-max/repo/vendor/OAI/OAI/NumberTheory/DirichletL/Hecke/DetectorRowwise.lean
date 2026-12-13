module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicGeometry
public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicLengths

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorRowCount
open scoped Classical
open HeckeFamily HeckeDyadic

variable {α : Type*} (rows : Finset α)

lemma card_of_energy (F : α→ℂ)
    (U p b C : ℝ) (hU : 0<U)
    (hspike : ∀ u∈rows, U^p≤‖F u‖^2)
    (henergy : ∑ u∈rows, ‖F u‖^2≤C*U^b) :
    (rows.card : ℝ)≤C*U^(b-p) := by
  have hs : (rows.card : ℝ)*U^p≤C*U^b := le_of_eq_of_le (by simp) <| le_trans (Finset.sum_le_sum hspike) henergy
  apply mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hU p) |>.mp
  exact le_of_le_of_eq hs <| by rw [mul_assoc,←Real.rpow_add hU]; simp

variable (χ : α→Character) (W : ℝ→ℂ) (D : ℝ) (N : ℝ) (σ freq : α→ℝ) (P : α→ℂ)

theorem inverse_count (U δ r q z εw εp εm C : ℝ) (hU : 0<U)
    (hM : ∀ u∈rows, U^(δ*r-εw)≤‖polynomial (χ u) true W D (σ u) <| freq u‖^2)
    (hP : ∀ u∈rows, U^(2*q*z-εp)≤‖P u‖^2)
    (henergy : ∑ u∈rows,
      ‖polynomial (χ u) true W D (σ u) (freq u)*P u‖^2≤C*U^(1+εm)) :
    (rows.card : ℝ)≤C*U^(1-δ*r-2*q*z+εw+εp+εm) := by
  have hs (u : α) (hu : u∈rows) :
      U^(δ*r-εw+(2*q*z-εp))≤‖polynomial (χ u) true W D (σ u) (freq u)*P u‖^2 := by
    rw [Real.rpow_add hU,norm_mul,mul_pow]
    exact mul_le_mul (hM u hu) (hP u hu) (Real.rpow_nonneg hU.le _) <| sq_nonneg _
  convert (card_of_energy rows _ U _ (1+εm) C hU hs henergy) using 1; congr 2; ring

theorem plain_count (U δ m q z εw εp εm C : ℝ) (hU : 0<U)
    (hS : ∀ u∈rows, U^(δ*m-εw)≤‖polynomial (χ u) false W N (σ u) <| freq u‖^2)
    (hP : ∀ u∈rows, U^(2*q*z-εp)≤‖P u‖^2)
    (henergy : ∑ u∈rows,
      ‖polynomial (χ u) false W N (σ u) (freq u)*
        polynomial (χ u) false W N (σ u) (freq u)*P u‖^2≤C*U^(1+εm)) :
    (rows.card : ℝ)≤C*U^(1-2*δ*m-2*q*z+2*εw+εp+εm) := by
  have hs (u : α) (hu : u∈rows) :
      U^(δ*m-εw+(δ*m-εw)+(2*q*z-εp))≤
        ‖polynomial (χ u) false W N (σ u) (freq u)*
          polynomial (χ u) false W N (σ u) (freq u)*P u‖^2 := by
    rw [Real.rpow_add hU,Real.rpow_add hU,norm_mul,norm_mul,mul_pow,mul_pow]
    exact mul_le_mul (mul_le_mul (hS u hu) (hS u hu) (Real.rpow_nonneg hU.le _) <| sq_nonneg _)
      (hP u hu) (Real.rpow_nonneg hU.le _) <| mul_nonneg (sq_nonneg _) <| sq_nonneg _
  convert (card_of_energy rows _ U _ (1+εm) C hU hs henergy) using 1; congr 2; ring

end OAI.SevenEighths.HeckeDetectorRowCount

namespace OAI.SevenEighths.HeckeDetectorRowwise
open scoped Classical
open MeasureTheory Set

theorem norm_sq_le_anchor_integral (F F' : ℝ→ℂ)
    (hF : Continuous F) (hF' : Continuous F')
    (hd : ∀ x, HasDerivAt F (F' x) x) {a b x : ℝ} (hx : x∈Icc a b) :
    ‖F x‖^2≤‖F a‖^2+∫ t in a..b, (‖F t‖^2+‖F' t‖^2) := by
  let G := fun t => ‖F t‖^2+‖F' t‖^2
  have hG : Continuous G := hF.norm.pow 2 |>.add <| hF'.norm.pow 2
  have hh := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hx.1
    (hF.norm.pow 2).continuousOn
    (fun t ht => hd t |>.norm_sq.hasDerivWithinAt)
    hG.continuousOn.integrableOn_Icc
    fun t ht => show 2*inner (𝕜:=ℝ) (F t) (F' t)≤G t by
      dsimp [G]
      have hc := real_inner_le_norm (F t) <| F' t
      change (F' t * starRingEnd ℂ (F t)).re ≤ ‖F t‖*‖F' t‖ at hc
      nlinarith [sq_nonneg (‖F t‖-‖F' t‖)]
  simp only [Pi.pow_apply] at hh
  have hm := intervalIntegral.integral_mono_interval (μ:=volume) (le_refl a) hx.1 hx.2
    (Filter.Eventually.of_forall fun t => show 0≤G t by dsimp [G]; positivity)
    <| hG.intervalIntegrable a b
  change ‖F x‖^2≤‖F a‖^2+∫ t in a..b, G t
  linarith

variable {ι : Type*} (rows : Finset ι)

theorem rowwise_energy (F F' : ι→ℝ→ℂ)
    (hF : ∀ i∈rows, Continuous (F i)) (hF' : ∀ i∈rows, Continuous (F' i))
    (hd : ∀ i∈rows, ∀ x, HasDerivAt (F i) (F' i x) x)
    (a b E : ℝ) (hab : a≤b) (choice : ι→ℝ)
    (hc : ∀ i∈rows, choice i∈Icc a b)
    (henergy : ∀ t∈Icc a b, ∑ i∈rows, ‖F i t‖^2≤E)
    (henergy' : ∀ t∈Icc a b, ∑ i∈rows, ‖F' i t‖^2≤E) :
    ∑ i∈rows, ‖F i <| choice i‖^2≤(1+2*(b-a))*E := by
  have hg (i : ι) (hi : i∈rows) :
      Continuous fun t => ‖F i t‖^2+‖F' i t‖^2 :=
    hF i hi |>.norm.pow 2 |>.add <| hF' i hi |>.norm.pow 2
  have hs := Finset.sum_le_sum fun i hi =>
    norm_sq_le_anchor_integral (F i) (F' i) (hF i hi) (hF' i hi) (hd i hi) <| hc i hi
  rw [Finset.sum_add_distrib,←intervalIntegral.integral_finsetSum
    fun i hi => hg i hi |>.intervalIntegrable a b] at hs
  have hm : (∫ t in a..b, ∑ i∈rows, (‖F i t‖^2+‖F' i t‖^2))≤(b-a)*(2*E) := by
    have hh := intervalIntegral.integral_mono_on (μ:=volume) hab
      (continuous_finsetSum rows hg |>.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b)
      fun t ht => show (∑ i∈rows, (‖F i t‖^2+‖F' i t‖^2))≤2*E by
        rw [Finset.sum_add_distrib]
        linarith [henergy t ht,henergy' t ht]
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using hh
  have ha := henergy a ⟨le_refl a,hab⟩
  nlinarith

theorem rowwise_energy_two (F : Fin 2→Fin 2→ι→ℝ→ℝ→ℂ)
    (hcont : ∀ j k i, i∈rows → Continuous (Function.uncurry <| F j k i))
    (hdx : ∀ k i, i∈rows → ∀ x y,
      HasDerivAt (F 0 k i · y) (F 1 k i x y) x)
    (hdy : ∀ j i, i∈rows → ∀ x y,
      HasDerivAt (F j 0 i x) (F j 1 i x y) y)
    (a b c d E : ℝ) (hab : a≤b) (hcd : c≤d) (px py : ι→ℝ)
    (hpx : ∀ i∈rows, px i∈Icc a b) (hpy : ∀ i∈rows, py i∈Icc c d)
    (henergy : ∀ j k x, x∈Icc a b → ∀ y, y∈Icc c d →
      ∑ i∈rows, ‖F j k i x y‖^2≤E) :
    ∑ i∈rows, ‖F 0 0 i (px i) <| py i‖^2≤
      (1+2*(b-a))*((1+2*(d-c))*E) := by
  have cx (j k : Fin 2) (i : ι) (hi : i∈rows) (y : ℝ) :
      Continuous (F j k i · y) :=
    hcont j k i hi |>.comp <| continuous_id.prodMk continuous_const
  have cy (j k : Fin 2) (i : ι) (hi : i∈rows) (x : ℝ) :
      Continuous <| F j k i x :=
    hcont j k i hi |>.comp <| continuous_const.prodMk continuous_id
  have he (j : Fin 2) (x : ℝ) (hx : x∈Icc a b) :=
    rowwise_energy rows (F j 0 · x) (F j 1 · x)
      (fun i hi => cy j 0 i hi x) (fun i hi => cy j 1 i hi x)
      (fun i hi y => hdy j i hi x y) c d E hcd py hpy
      (henergy j 0 x hx) <| henergy j 1 x hx
  exact rowwise_energy rows (fun i x => F 0 0 i x <| py i)
    (fun i x => F 1 0 i x <| py i)
    (fun i hi => cx 0 0 i hi <| py i) (fun i hi => cx 1 0 i hi <| py i)
    (fun i hi x => hdx 0 i hi x <| py i) a b ((1+2*(d-c))*E) hab px hpx
    (he 0) <| he 1

end OAI.SevenEighths.HeckeDetectorRowwise
