module

public import OAI.NumberTheory.DirichletL.Hecke.LogarithmicInput
public import OAI.NumberTheory.DirichletL.Hecke.EulerLog
public import OAI.NumberTheory.DirichletL.Hecke.DeletionReciprocal

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeLogarithmic
open scoped Classical Topology
open Set Metric HeckeFamily HeckeLogarithmicInput

section
variable (η : Character)

def complexity (t : ℝ) : ℝ :=
  2*(η.modulus.absNorm : ℝ)*(3+|t|)^2

theorem complexity_ge_exp (t : ℝ) : Real.exp 1 ≤ complexity η t :=
  LogarithmicControl.conductor_height_scale_ge_exp _ t <| modulus_norm_ge_one η

theorem regular_disk_differentiable {a e t : ℝ}
    (ha : (1/2 : ℝ) ≤ a) (he : 0 < e) :
    DifferentiableOn ℂ (regular η) <| ball ((2 : ℂ)+t*Complex.I) <| 2-a-2*e := fun z hz => regular_differentiableAt η (by
    have hr := LogarithmicControl.disk_re_gt hz
    linarith) |>.differentiableWithinAt

end

theorem exists_uniform_polynomial_exponent :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (η : Character), FiniteFourier.IsPrimitiveOnIdeals η.residue →
      ∀ a e t : ℝ, 1/2 ≤ a → 0 < e → ∀ z ∈ ball ((2 : ℂ)+t*Complex.I) <| 2-a-3*e,
        ‖regular η z‖ ≤ complexity η t^M := by
  obtain ⟨M, hM, hb⟩ := LogarithmicControl.absorb_polynomial_constant
    (K := 2*uniformConstant) (p := 1) <| by norm_num
  refine ⟨M, hM, ?_⟩
  intro η hp a e t ha he z hz
  have h := regular_disk_growth η hp a e t ha he.le <| ball_subset_closedBall.trans (closedBall_subset_closedBall <| by linarith) hz
  have hQ : (η.modulus.absNorm : ℝ) ^ᵣ (3/5) ≤ (η.modulus.absNorm : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (modulus_norm_ge_one η)
      <| show (3/5 : ℝ)≤1 by norm_num
  apply h.trans
  calc
    _ ≤ 4*uniformConstant*(η.modulus.absNorm : ℝ)*(3+|t|)^2 := by
      gcongr
      exact mul_nonneg (by norm_num) uniformConstant_nonneg
    _ = 2*uniformConstant*complexity η t := by unfold complexity; ring
  simpa using hb _ <| complexity_ge_exp η t

theorem disk_control_of_euler_log (e A ε : ℝ)
    (he : 0 < e) (he' : e < 1/1000) (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ D B : ℝ, 0 < D ∧ 0 ≤ B ∧ ∀ (η : Character),
      FiniteFourier.IsPrimitiveOnIdeals η.residue → ∀ (a t : ℝ) (E : ℂ → ℂ),
      1/2 ≤ a → a ≤ 1 →
      (∀ z ∈ ball ((2 : ℂ)+t*Complex.I) <| 2-a-2*e, regular η z ≠ 0) →
      DifferentiableOn ℂ E (ball ((2 : ℂ)+t*Complex.I) <| 1/2) →
      EqOn (Complex.exp ∘ E) (regular η) (ball ((2 : ℂ)+t*Complex.I) <| 1/2) →
      (∀ z ∈ closedBall ((2 : ℂ)+t*Complex.I) <| 49/100, ‖E z‖ ≤ A) →
      (∀ z ∈ closedBall ((2 : ℂ)+t*Complex.I) <| 2-a-6*e,
        ‖regular η z‖ + ‖(regular η z)⁻¹‖ ≤ D*complexity η t^ε) ∧
      (∀ z ∈ closedBall ((2 : ℂ)+t*Complex.I) <| 2-a-8*e,
        ‖deriv (regular η) z / regular η z‖ ≤ B*Real.log (complexity η t)) := by
  obtain ⟨M,hM,hpoly⟩ := exists_uniform_polynomial_exponent
  obtain ⟨D,hD,hb⟩ := LogarithmicControl.logarithmic_control he he' hA hM hε
  refine ⟨D, LogarithmicControl.outerConstant e A M/(2*e), hD, ?_, ?_⟩
  · have hB := LogarithmicControl.outerConstant_ge_one he he' hA hM
    positivity
  · intro η hp a t E ha ha' hzero hE hEL hEb
    exact hb a (complexity η t) (regular η) E ((2 : ℂ)+t*Complex.I) ha ha'
      (complexity_ge_exp η t) (regular_disk_differentiable η ha he) hzero
      (hpoly η hp a e t ha he) hE hEL hEb

end OAI.SevenEighths.HeckeLogarithmic

namespace OAI.SevenEighths.HeckeLogarithmicActual
open scoped Classical Topology
open Set Metric HeckeFamily HeckeLogarithmicInput HeckeLogarithmic

def eulerLog (η : Character) : ℂ → ℂ :=
  if η.residue = 1 then HeckeEulerLog.principalEulerLog <| idealCoeff η
  else HeckeEulerLog.eulerLog <| idealCoeff η

def innerBound : ℝ := 3+HeckeEulerLog.eulerLogBound

theorem innerBound_ge_one : 1 ≤ innerBound := by
  unfold innerBound
  linarith [HeckeEulerLog.eulerLogBound_ge_one]

theorem actual_inner_log (η : Character) (t : ℝ) :
    DifferentiableOn ℂ (eulerLog η) (ball ((2 : ℂ)+t*Complex.I) <| 1/2) ∧
    EqOn (Complex.exp ∘ eulerLog η) (regular η) (ball ((2 : ℂ)+t*Complex.I) <| 1/2) ∧
    ∀ z ∈ closedBall ((2 : ℂ)+t*Complex.I) <| 49/100, ‖eulerLog η z‖ ≤ innerBound := by
  by_cases hη : η.residue = 1
  · have hright (s : ℂ) (hs : 1<s.re) : regular η s =
        (s-1)/(s+1)*IdealEuler.series (idealCoeff η) s := by
      have h0 : s ≠ 0 := by intro h; norm_num [h] at hs
      have h1 : s ≠ 1 := by intro h; norm_num [h] at hs
      simp only [regular, ite_eq_left hη, HeckePrincipalStrip.sourceNormalized]
      rw [HeckeOrigin.poleRemoved_eq η h0 h1, LFunction_eq_series η hs]
      ring
    simpa only [eulerLog, ite_eq_left hη, innerBound] using
      HeckeEulerLog.principal_continued_inner_disk (idealCoeff η) (idealCoeff_norm_le_one η)
        (regular η) hright t
  · have hright (s : ℂ) (hs : 1<s.re) : regular η s = IdealEuler.series (idealCoeff η) s := by
      rw [regular_eq_nonprincipal η hη]
      exact LFunction_eq_series η hs
    obtain ⟨hd,he,hb⟩ := HeckeEulerLog.continued_inner_disk (idealCoeff η)
      (idealCoeff_norm_le_one η) (regular η) hright t
    simp only [eulerLog, ite_eq_right hη]
    refine ⟨hd,he,?_⟩
    intro z hz
    have h := hb z hz
    unfold innerBound
    linarith

variable (e ε : ℝ) (he : 0<e) (he' : e<1/1000) (hε : 0<ε)
include he he' hε

theorem disk_control :
    ∃ D B : ℝ, 0<D ∧ 0≤B ∧ ∀ (η : Character),
      FiniteFourier.IsPrimitiveOnIdeals η.residue → ∀ a t : ℝ,
      1/2≤a → a≤1 →
      (∀ z ∈ ball ((2 : ℂ)+t*Complex.I) <| 2-a-2*e, regular η z ≠ 0) →
      (∀ z ∈ closedBall ((2 : ℂ)+t*Complex.I) <| 2-a-6*e,
        ‖regular η z‖ + ‖(regular η z)⁻¹‖ ≤ D*complexity η t^ε) ∧
      (∀ z ∈ closedBall ((2 : ℂ)+t*Complex.I) <| 2-a-8*e,
        ‖deriv (regular η) z / regular η z‖ ≤ B*Real.log (complexity η t)) := by
  obtain ⟨D,B,hD,hB,hb⟩ := disk_control_of_euler_log e innerBound ε he he' innerBound_ge_one hε
  refine ⟨D,B,hD,hB,?_⟩
  intro η hp a t ha ha' hzero
  obtain ⟨hE,hEL,hEb⟩ := actual_inner_log η t
  apply hb <;> assumption

theorem primitive_reciprocal_subpower :
    ∃ D : ℝ, 0<D ∧ ∀ (η : Character), FiniteFourier.IsPrimitiveOnIdeals η.residue →
      ∀ s : ℂ, HeckeZeroSupremum.beta+8*e ≤ s.re →
        ‖HeckeReciprocal.reciprocal η s‖ ≤ D*complexity η s.im^ε := by
  obtain ⟨D,B,hD,_,hb⟩ := disk_control e ε he he' hε
  have hEuler : 0 ≤ HeckeReciprocalBound.bound 2 := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨D+HeckeReciprocalBound.bound 2, by linarith, ?_⟩
  intro η hp s hs
  have hcomp := Real.one_le_rpow
    (Real.one_le_exp (by norm_num : (0 : ℝ)≤1) |>.trans <| complexity_ge_exp η s.im) hε.le
  by_cases hs2 : s.re ≤ 2
  · have hbound := hb η hp HeckeZeroSupremum.beta s.im HeckeZeroSupremum.half_le_beta
      HeckeZeroSupremum.beta_le_one (fun z hz => regular_ne_zero_on_disk η HeckeZeroSupremum.beta e s.im le_rfl he hz) |>.1
    have hz := hbound s <| by
      have h := LogarithmicControl.same_height_mem_disk (a := HeckeZeroSupremum.beta)
        (e := e) (t := s.im) (v := 8*e) le_rfl hs hs2
      rw [Complex.re_add_im] at h
      exact closedBall_subset_closedBall (by linarith) h
    have hr := reciprocal_norm_le_regular_inverse η (by linarith : HeckeZeroSupremum.beta<s.re)
    nlinarith [norm_nonneg (regular η s)]
  · have hr := HeckeReciprocalBound.reciprocal_norm_le η (by norm_num : (1 : ℝ)<2)
      <| le_of_not_ge hs2
    nlinarith

end OAI.SevenEighths.HeckeLogarithmicActual

namespace OAI.SevenEighths.HeckeReciprocalGrowth
open scoped Classical
open HeckeFamily HeckeLogarithmic HeckeDeletionBounds

def presentationComplexity (χ : Character) (t : ℝ) : ℝ :=
  𝒩 (radical χ.modulus)*complexity χ t

theorem reciprocal_subpower (e ε : ℝ)
    (he : 0<e) (he' : e<1/1000) (hε : 0<ε) :
    ∃ D : ℝ, 0<D ∧ ∀ (χ : Character) (s : ℂ),
      HeckeZeroSupremum.beta+8*e ≤ s.re →
      ‖HeckeReciprocal.reciprocal χ s‖ ≤ D*presentationComplexity χ s.im^ε := by
  obtain ⟨Dp,hDp,hpbound⟩ := HeckeLogarithmicActual.primitive_reciprocal_subpower e ε he he' hε
  obtain ⟨Cd,hCd,hreduce⟩ := HeckeDeletionReciprocal.exists_primitive_reciprocal_reduction
    (HeckeZeroSupremum.beta+8*e) ε (by linarith [HeckeZeroSupremum.half_le_beta]) hε
  refine ⟨Cd*Dp, mul_pos hCd hDp, ?_⟩
  intro χ s hs
  obtain ⟨ψ,hp,hn,_,hr⟩ := hreduce χ
  have hc : complexity ψ s.im ≤ complexity χ s.im := by
    unfold complexity
    have hn' : (ψ.modulus.absNorm : ℝ) ≤ χ.modulus.absNorm := by exact_mod_cast hn
    gcongr
  have hc0 :=
    Real.exp_pos 1 |>.le.trans <| complexity_ge_exp ψ s.im
  have hr0 : 0 ≤ 𝒩 (radical χ.modulus) := by positivity
  apply hr s hs |>.trans
  exact le_trans
    (mul_le_mul_of_nonneg_left (hpbound ψ hp s hs) <| by positivity)
    <| le_of_eq_of_le
      (by
      rw [Real.mul_rpow hr0 hc0]
      ring)
      <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg hr0 hc0) (mul_le_mul_of_nonneg_left hc hr0) hε.le)
      (mul_pos hCd hDp).le

theorem polynomial_reciprocal_bound (χ : Character) (a : ℝ)
    (hβ : HeckeZeroSupremum.beta < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re →
      ‖HeckeReciprocal.reciprocal χ s‖ ≤ C*(1+|s.im|^2) := by
  let e := min (1/2000) <| (a-HeckeZeroSupremum.beta)/16
  have he : 0<e := lt_min (by norm_num) <| by linarith
  have hmargin : HeckeZeroSupremum.beta+8*e ≤ a := by
    have hh := min_le_right (1/2000 : ℝ) <| (a-HeckeZeroSupremum.beta)/16
    change e ≤ (a-HeckeZeroSupremum.beta)/16 at hh
    linarith
  obtain ⟨C,hC,hbound⟩ := reciprocal_subpower e 1 he (lt_of_le_of_lt (min_le_left _ _) <| by norm_num) <| by norm_num
  let K := C*𝒩 (radical χ.modulus)*(2*(χ.modulus.absNorm : ℝ))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨18*K, by positivity, ?_⟩
  intro s hs
  have h := hbound χ s <| hmargin.trans hs
  have hheight : (3+|s.im|)^2 ≤ 18*(1+|s.im|^2) := by
    nlinarith [sq_nonneg (|s.im|-1), sq_nonneg |s.im|]
  rw [Real.rpow_one] at h
  exact le_trans (by
      convert h using 1 ; unfold K presentationComplexity complexity ; ring) <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hheight hK) <| by ring

end OAI.SevenEighths.HeckeReciprocalGrowth
