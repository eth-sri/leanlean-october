module

public import OAI.NumberTheory.DirichletL.Hecke.DeletionDerivative
public import OAI.NumberTheory.DirichletL.Hecke.PrimeDyadicContour
public import OAI.NumberTheory.DirichletL.Hecke.DyadicScale
public import OAI.NumberTheory.DirichletL.PrimeLogProfile
public import OAI.NumberTheory.DirichletL.Hecke.DyadicTailBudget

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckePrimeDyadicControl
open scoped Classical Topology
open Metric Complex HeckeFamily HeckeLogarithmicInput HeckeLogarithmic HeckeFiniteDeletion
open HeckeDeletionBounds

theorem logDeriv_eq_of_mask (χ ψ : Character)
    (hmask : ∀ I : Ideal O, idealCoeff χ I =
      if IsCoprime I χ.modulus then idealCoeff ψ I else 0)
    (hχ : χ.residue ≠ 1) {s : ℂ} (hs : 0 < s.re)
    (hψs : LFunction ψ s ≠ 0) :
    logDeriv (LFunction χ) s = logDeriv (LFunction ψ) s +
      logDeriv (factors χ.modulus ψ) s := by
  have hψ := fun h => hχ <| principal_iff_of_mask χ ψ hmask |>.mpr h
  rw [logDeriv_congr_nhds (by
    filter_upwards [(Complex.isOpen_re_gt 0).mem_nhds hs] with z hz
    exact LFunction_eq_of_mask_nonprincipal χ ψ hmask hχ hz) |>.self_of_nhds]
  exact logDeriv_fun_mul s hψs (factors_ne_zero _ _ hs)
    (LFunction_entire_nonprincipal ψ hψ s) <| factors_differentiable _ _ s

variable (e : ℝ) (he : 0<e) (he' : e<1/1000)
include he he'

theorem original_disk_control :
    ∃ B : ℝ, 0≤B ∧ ∀ (χ : Character), χ.residue ≠ 1 → ∀ a t : ℝ,
      1/2≤a → a≤1 →
      (∀ z ∈ ball ((2 : ℂ)+t*Complex.I) <| 2-a-2*e, LFunction χ z ≠ 0) →
      ∀ z ∈ closedBall ((2 : ℂ)+t*Complex.I) <| 2-a-8*e,
        ‖logDeriv (LFunction χ) z‖ ≤ B*Real.log (complexity χ t) +
          localBound (1/2)*Real.log 𝒩 (radical χ.modulus) := by
  obtain ⟨Dp,B,_,hB,hprimitive⟩ := HeckeLogarithmicActual.disk_control e 1 he he' <| by norm_num
  refine ⟨B,hB,?_⟩
  intro χ hχ a t ha ha' hzero z hz
  obtain ⟨ψ,_,hp,hn,hmask⟩ := exists_primitive_character χ
  have hregular := regular_eq_nonprincipal ψ fun h => hχ <| principal_iff_of_mask χ ψ hmask |>.mpr h
  have hzeroψ : ∀ w ∈ ball ((2 : ℂ)+t*Complex.I) <| 2-a-2*e, regular ψ w ≠ 0 := by
    intro w hw
    rw [hregular]
    have hwp : 0 < w.re := by
      have hr := LogarithmicControl.disk_re_gt hw
      linarith
    intro hh
    apply hzero w hw
    rw [LFunction_eq_of_mask_nonprincipal χ ψ hmask hχ hwp, hh, zero_mul]
  have hbound := hprimitive ψ hp a t ha ha' hzeroψ |>.2 z hz
  rw [hregular] at hbound
  have hz2 : z ∈ ball ((2 : ℂ)+t*Complex.I) (2-a-2*e) :=
    closedBall_subset_ball (by linarith) hz
  have hzre : (1/2 : ℝ) ≤ z.re := by
    have hr := LogarithmicControl.disk_re_gt hz2
    linarith
  have hzpos : 0 < z.re := by linarith
  have hdel := HeckeDeletionDerivative.factors_logDeriv_norm (1/2) (by norm_num)
    χ.modulus ψ hzre
  have hQ : complexity ψ t ≤ complexity χ t := by
    unfold complexity
    have hn' : (ψ.modulus.absNorm : ℝ) ≤ χ.modulus.absNorm := by exact_mod_cast hn
    gcongr
  rw [logDeriv_eq_of_mask χ ψ hmask hχ hzpos <| by simpa [hregular] using hzeroψ z hz2]
  apply norm_add_le _ _ |>.trans
  exact add_le_add (hbound.trans <| mul_le_mul_of_nonneg_left (Real.log_le_log (Real.exp_pos 1 |>.trans_le <| complexity_ge_exp ψ t) hQ) hB) hdel

theorem buffered_original_control :
    ∃ B : ℝ, 0≤B ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (hχ : ∀ j, (χ j).residue ≠ 1) (T a : ℝ) (i : ℕ),
      2<T → 51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*T) < a+2*e →
      ∀ (j : ι) (t : ℝ), |t| ≤ (3*i+2 : ℕ)*T →
      ∀ z ∈ closedBall ((2 : ℂ)+t*Complex.I) <| 2-a-8*e,
        ‖logDeriv (LFunction <| χ j) z‖ ≤ B*Real.log (complexity (χ j) t) +
          localBound (1/2)*Real.log 𝒩 (radical (χ j).modulus) := by
  obtain ⟨B,hB,hbound⟩ := original_disk_control e he he'
  refine ⟨B,hB,?_⟩
  intro ι _ χ hχ T a i hT ha ha' hmax j t ht z hz
  exact hbound (χ j) (hχ j) a t (by linarith) ha'
    (fun w hw => HeckeDetectorZeros.nonzero_on_buffered_disk χ hχ T a e i hT ha he
      hmax j t ht <| ball_subset_closedBall hw) z hz

theorem buffered_rectangle_control :
    ∃ B : ℝ, 0≤B ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (hχ : ∀ j, (χ j).residue≠1) (T a : ℝ) (i : ℕ),
      2<T → 51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*T)<a+2*e →
      ∀ (j : ι) (z : ℂ), a+8*e≤z.re → z.re≤2 →
      |z.im|≤(3*i+2 : ℕ)*T →
      LFunction (χ j) z≠0 ∧
      ‖logDeriv (LFunction <| χ j) z‖≤
        B*Real.log (complexity (χ j) <| (3*i+2 : ℕ)*T) +
          localBound (1/2)*Real.log 𝒩 (radical (χ j).modulus) := by
  obtain ⟨B,hB,hbound⟩ := buffered_original_control e he he'
  refine ⟨B,hB,?_⟩
  intro ι _ χ hχ T a i hT ha ha' hmax j z hzl hzr hzi
  have hz6 : z ∈ closedBall ((2 : ℂ)+z.im*I) (2-a-8*e) := by
    rw [mem_closedBall,dist_eq_norm]
    rw [show z-((2 : ℂ)+z.im*I)=((z.re-2 : ℝ) : ℂ) by
      apply Complex.ext <;> simp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith : z.re-2≤0)]
    linarith
  refine ⟨HeckeDetectorZeros.nonzero_on_buffered_disk χ hχ T a e i hT ha he
    hmax j z.im hzi <| closedBall_subset_closedBall (by linarith) hz6, ?_⟩
  apply hbound χ hχ T a i hT ha ha' hmax j z.im hzi z hz6 |>.trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ hB
  apply Real.log_le_log <| Real.exp_pos 1 |>.trans_le <| complexity_ge_exp _ _
  unfold complexity
  rw [abs_of_nonneg <| abs_nonneg z.im |>.trans hzi]
  gcongr

end OAI.SevenEighths.HeckePrimeDyadicControl

namespace OAI.SevenEighths.HeckePrimeDyadic
open scoped Classical Topology ContDiff
open MeasureTheory Set Complex HeckeFamily HeckeDyadic

section
variable (χ : Character)

section
variable (W : ℝ → ℂ)

theorem absolute_tail_bound
    (D r σ freq C T : ℝ) (n : ℕ) (hD : 0<D) (hr : 1<r+σ) (hC : 0≤C) (hT : 0≤T)
    (hm : ∀ t : ℝ, (1+|t|)^(n+2)*‖mellin W <| (r : ℂ)+t*I‖≤C) :
    ‖∫ t : ℝ in (Icc (-T) T)ᶜ, integrand χ W D σ freq ((r : ℂ)+t*I)‖ ≤
      C*D^(r+σ-1/2)*eulerBound (r+σ)/(1+T)^n*Real.pi := by
  apply rapid_tail_bound _ _ T n
  · exact mul_nonneg (mul_nonneg hC <| Real.rpow_nonneg hD.le _)
      <| tsum_nonneg fun I => mul_nonneg (IdealMangoldt.value_nonneg _) <| Real.rpow_nonneg (norm_pos I).le _
  · exact hT
  · intro t
    rw [integrand_norm χ W D σ freq hD]
    have hb := series_norm_le χ hr (s := (r : ℂ)+t*I+shift σ freq) <| by simp
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, zero_mul,
      sub_self, add_zero]
    exact le_of_eq_of_le (by ring)
      <| mul_le_mul (mul_le_mul_of_nonneg_right (hm t) <| Real.rpow_nonneg hD.le _)
        hb (norm_nonneg _) <| mul_nonneg hC <| Real.rpow_nonneg hD.le _

theorem central_segment_bound
    (D l σ freq C K T : ℝ) (hD : 0<D) (hC : 0≤C) (hK : 0≤K) (hT : 0≤T)
    (hm : ∀ t : ℝ, (1+|t|)^2*‖mellin W <| (l : ℂ)+t*I‖≤C)
    (hs : ∀ t ∈ Icc (-T) T, ‖series χ <| (l : ℂ)+t*I+shift σ freq‖≤K) :
    ‖∫ t : ℝ in -T..T, integrand χ W D σ freq ((l : ℂ)+t*I)‖ ≤
      C*D^(l+σ-1/2)*K*Real.pi := by
  rw [intervalIntegral.integral_of_le (by linarith : -T≤T)]
  have hint := integrable_inv_one_add_sq.const_mul <| C*D^(l+σ-1/2)*K
  calc
    _ ≤ ∫ t : ℝ, C*D^(l+σ-1/2)*K*(1+t^2)⁻¹ :=
      le_trans (by
      apply norm_integral_le_of_norm_le hint.integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [integrand_norm χ W D σ freq hD]
      have hb := CubicReflectionKernel.weighted_two_to_cauchy (norm_nonneg _) t <| hm t
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, zero_mul,
        sub_self, add_zero]
      exact le_of_le_of_eq (mul_le_mul (mul_le_mul_of_nonneg_right hb <| Real.rpow_nonneg hD.le _)
            (hs t ⟨ht.1.le,ht.2⟩) (norm_nonneg _) <| by positivity) <| by ring) <| integral_mono_measure Measure.restrict_le_self (by filter_upwards [] with t; positivity) hint
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]

theorem horizontal_join_bound (D σ freq l r y C K : ℝ) (n : ℕ)
    (hD : 1≤D) (hlr : l≤r) (hC : 0≤C) (_hK : 0≤K)
    (hm : ∀ x ∈ Icc l r, (1+|y|)^n*‖mellin W <| (x : ℂ)+y*I‖≤C)
    (hs : ∀ x ∈ Icc l r, ‖series χ <| (x : ℂ)+y*I+shift σ freq‖≤K) :
    ‖∫ x : ℝ in l..r, integrand χ W D σ freq ((x : ℂ)+y*I)‖ ≤
      C*D^(r+σ-1/2)*K/(1+|y|)^n*|r-l| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hx' : x ∈ Icc l r := by simpa [uIcc_of_le hlr] using uIoc_subset_uIcc hx
  have hb : ‖mellin W <| (x : ℂ)+y*I‖≤C/(1+|y|)^n := by
    apply le_div_iff₀ (by positivity : 0<(1+|y|)^n) |>.mpr
    simpa [mul_comm] using hm x hx'
  have hpow : D^(x+σ-1/2)≤D^(r+σ-1/2) :=
    Real.rpow_le_rpow_of_exponent_le hD <| by linarith [hx'.2]
  rw [integrand_norm χ W D σ freq <| by linarith]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, zero_mul,
    sub_self, add_zero]
  calc
    _ ≤ _ :=
      mul_le_mul (mul_le_mul hb hpow (by positivity) <| by positivity)
        (hs x hx') (norm_nonneg _) <| by positivity
    _ = _ := by ring

end

theorem polynomial_bound_of_rectangle (hχ : χ.residue≠1)
    (W : ℝ → ℂ) (a b : ℝ) (ha : 0<a)
    (hWs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (D σ freq l r T C₂ Cn K : ℝ) (n : ℕ)
    (hD : 1≤D) (hlr : l≤r) (hr : 1<r+σ) (hT : 0≤T)
    (hC₂ : 0≤C₂) (hCn : 0≤Cn) (hK : 0≤K)
    (hm₂ : ∀ t : ℝ, (1+|t|)^2*‖mellin W <| (l : ℂ)+t*I‖≤C₂)
    (hmn : ∀ x ∈ Icc l r, ∀ t : ℝ,
      (1+|t|)^(n+2)*‖mellin W <| (x : ℂ)+t*I‖≤Cn)
    (hz : ∀ s ∈ (uIcc l r ×ℂ uIcc (-T) T), LFunction χ (s+shift σ freq)≠0)
    (hs : ∀ s ∈ (uIcc l r ×ℂ uIcc (-T) T),
      ‖series χ <| s+shift σ freq‖≤K) :
    ‖polynomial χ W D σ freq‖≤1/(2*Real.pi)*
      (C₂*D^(l+σ-1/2)*K*Real.pi +
       2*(Cn*D^(r+σ-1/2)*K/(1+T)^n)*|r-l| +
       Cn*D^(r+σ-1/2)*eulerBound (r+σ)/(1+T)^n*Real.pi) := by
  have hDp : 0<D := by linarith
  have hmem (x t : ℝ) (hx : x∈Icc l r) (ht : t∈Icc (-T) T) :
      (x : ℂ)+t*I ∈ (uIcc l r ×ℂ uIcc (-T) T) := by
    change ((x : ℂ)+t*I).re∈uIcc l r ∧ ((x : ℂ)+t*I).im∈uIcc (-T) T
    simpa [uIcc_of_le hlr,uIcc_of_le (by linarith : -T≤T)] using And.intro hx ht
  have hcentral := central_segment_bound χ W D l σ freq C₂ K T hDp hC₂ hK hT
    hm₂ fun t ht => hs _ <| hmem l t ⟨le_rfl,hlr⟩ ht
  have hm (x : ℝ) (hx : x∈Icc l r) (t : ℝ) :
      (1+|t|)^n*‖mellin W <| (x : ℂ)+t*I‖≤Cn := by
    apply le_trans _ <| hmn x hx t
    gcongr
    · simp
    · omega
  have hbottom := horizontal_join_bound χ W D σ freq l r (-T) Cn K n hD hlr hCn hK
    (fun x hx => hm x hx <| -T) fun x hx => hs _ <| hmem x (-T) hx ⟨le_rfl,by linarith⟩
  have htop := horizontal_join_bound χ W D σ freq l r T Cn K n hD hlr hCn hK
    (fun x hx => hm x hx T) fun x hx => hs _ <| hmem x T hx ⟨by linarith,le_rfl⟩
  simp only [abs_neg,abs_of_nonneg hT,ofReal_neg] at hbottom htop
  have htail := absolute_tail_bound χ W D r σ freq Cn T n hDp hr hCn hT
    <| hmn r ⟨hlr,le_rfl⟩
  rw [polynomial_finite_shift χ hχ W a b ha hWs hW D σ freq l r T hDp hr hT hz,
    norm_mul]
  rw [show ‖(1/(2*Real.pi) : ℂ)‖=(1/(2*Real.pi) : ℝ) by
    simp [Real.norm_eq_abs,abs_of_pos Real.pi_pos]]
  apply mul_le_mul_of_nonneg_left _ <| by positivity
  exact norm_four_sides _ _ _ _ |>.trans <| by linarith

end
open HeckeLogarithmic HeckeDeletionBounds

def binCost (B : ℝ) (χ : Character) (H : ℝ) : ℝ :=
  B*Real.log (complexity χ H) + localBound (1/2)*Real.log 𝒩 (radical χ.modulus)

theorem binCost_nonneg {B : ℝ} (hB : 0≤B) (χ : Character) (H : ℝ) : 0≤binCost B χ H := by
  have hc :=
    Real.one_le_exp (by norm_num : (0 : ℝ)≤1) |>.trans <| complexity_ge_exp χ H
  exact add_nonneg (mul_nonneg hB <| Real.log_nonneg hc)
    <| mul_nonneg (localBound_pos (by norm_num : (0 : ℝ)<1/2)).le <| Real.log_nonneg <| by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        <| Ideal.absNorm_eq_zero_iff.not.mpr <| radical_ne_zero χ.modulus

theorem polynomial_bound_in_bin (e : ℝ) (he : 0<e) (he' : e<1/1000) :
    ∃ B : ℝ, 0≤B ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι→Character)
      (hχ : ∀ j, (χ j).residue≠1) (T a : ℝ) (i : ℕ),
      2<T → 51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*T)<a+2*e →
      ∀ (j : ι) (W : ℝ→ℂ) (α β : ℝ), 0<α → Function.support W⊆Icc α β →
      ContDiff ℝ ∞ W → ∀ D σ freq L C₂ Cn : ℝ, ∀ n : ℕ,
      1≤D → 0≤L → 0≤C₂ → 0≤Cn → |freq|+L≤(3*i+2 : ℕ)*T →
      (∀ t : ℝ, (1+|t|)^2*‖mellin W <| ((a+8*e-σ : ℝ) : ℂ)+t*I‖≤C₂) →
      (∀ x∈Icc (a+8*e-σ) <| 2-σ, ∀ t : ℝ,
        (1+|t|)^(n+2)*‖mellin W <| (x : ℂ)+t*I‖≤Cn) →
      ‖polynomial (χ j) W D σ freq‖ ≤ 1/(2*Real.pi)*
        (C₂*D^(a+8*e-1/2)*binCost B (χ j) ((3*i+2 : ℕ)*T)*Real.pi +
          2*(Cn*D ^ᵣ (3/2)*binCost B (χ j) ((3*i+2 : ℕ)*T)/(1+L)^n)*|2-a-8*e| +
          Cn*D ^ᵣ (3/2)*eulerBound 2/(1+L)^n*Real.pi) := by
  obtain ⟨B,hB,hbound⟩ := HeckePrimeDyadicControl.buffered_rectangle_control e he he'
  refine ⟨B,hB,?_⟩
  intro ι _ χ hχ T a i hT ha ha' hmax j W α β hα hWs hW D σ freq L C₂ Cn n
    hD hL hC₂ hCn hfreq hm₂ hmn
  have hlr : a+8*e-σ≤2-σ := by linarith
  have hmem (s : ℂ) (hs : s ∈ (uIcc (a+8*e-σ) (2-σ) ×ℂ uIcc (-L) L)) :
      a+8*e≤(s+HeckeDyadic.shift σ freq).re ∧ (s+HeckeDyadic.shift σ freq).re≤2 ∧
        |(s+HeckeDyadic.shift σ freq).im|≤(3*i+2 : ℕ)*T := by
    convert HeckeDyadic.translated_rectangle_mem (a := a+2*e) (e := e)
      (by linarith) (by linarith) hlr hL hfreq hs using 1 ; ring_nf
  have hs (s : ℂ) (hs : s ∈ (uIcc (a+8*e-σ) (2-σ) ×ℂ uIcc (-L) L)) :=
    hbound χ hχ T a i hT ha ha' hmax j (s+HeckeDyadic.shift σ freq)
      (hmem s hs).1 (hmem s hs).2.1 (hmem s hs).2.2
  have hh := polynomial_bound_of_rectangle (χ j) (hχ j) W α β hα hWs hW
    D σ freq (a+8*e-σ) (2-σ) L C₂ Cn (binCost B (χ j) <| (3*i+2 : ℕ)*T) n
    hD hlr (by linarith) hL hC₂ hCn (binCost_nonneg hB _ _)
    hm₂ hmn (fun s h => hs s h |>.1) fun s h => by
      simpa only [series, neg_div, norm_neg, logDeriv_apply, binCost] using hs s h |>.2
  convert hh using 1 ; congr 1 ; ring_nf

theorem binCost_le_log (χ : Character) (B U H η : ℝ)
    (hB : 0≤B) (hU : 2≤U) (hQ : (χ.modulus.absNorm : ℝ)≤U)
    (hheight : (3+|H|)^2≤U^η) :
    binCost B χ H ≤ (B*(2+η)+localBound (1/2))*Real.log U := by
  have hUp : 0<U := by linarith
  have hcomplex : complexity χ H ≤ 2*U^(1+η) := by
    unfold complexity
    calc
      _ ≤ 2*U*U^η := by gcongr
      _ = _ := by rw [Real.rpow_add hUp, Real.rpow_one]; ring
  have hlog : Real.log (complexity χ H) ≤ (2+η)*Real.log U := by
    apply Real.log_le_log (Real.exp_pos 1 |>.trans_le <| complexity_ge_exp χ H) hcomplex |>.trans
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hUp _).ne', Real.log_rpow hUp]
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ)<2) hU
    nlinarith
  have hrlog := Real.log_le_log (by
    exact_mod_cast Nat.pos_iff_ne_zero.mpr
      <| Ideal.absNorm_eq_zero_iff.not.mpr <| radical_ne_zero χ.modulus) <| radical_norm_le_modulus χ |>.trans hQ
  unfold binCost
  exact le_of_le_of_eq (add_le_add (mul_le_mul_of_nonneg_left hlog hB)
        <| mul_le_mul_of_nonneg_left hrlog (localBound_pos (by norm_num : (0 : ℝ)<1/2)).le) <| by ring

theorem binCost_le_power (χ : Character) (B U H η ε : ℝ)
    (hB : 0≤B) (hU : 2≤U) (hQ : (χ.modulus.absNorm : ℝ)≤U)
    (hη : 0≤η) (hε : 0<ε) (hheight : (3+|H|)^2≤U^η) :
    binCost B χ H ≤ (B*(2+η)+localBound (1/2))/ε*U^ε := by
  apply binCost_le_log χ B U H η hB hU hQ hheight |>.trans
  have hc : 0≤B*(2+η)+localBound (1/2) := add_nonneg (mul_nonneg hB <| by linarith)
      (localBound_pos (by norm_num : (0 : ℝ)<1/2)).le
  convert (mul_le_mul_of_nonneg_left
    (Real.log_le_rpow_div (by linarith : 0≤U) hε) hc) using 1 ; ring

theorem scaled_direct_bound (e κ η : ℝ) (he : 0<e) (he' : e<1/1000)
    (hκ : 0<κ) (hη : 0≤η) :
    ∃ C : ℝ, 0<C ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (hχ : ∀ j, (χ j).residue≠1) (T a : ℝ) (i : ℕ),
      2<T → 51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*T)<a+2*e →
      ∀ (j : ι) (W : ℝ → ℂ) (A B : ℝ),
      0<A → Function.support W⊆Icc A B → ContDiff ℝ ∞ W →
      ∀ (U r R σ freq V C₂ Cn : ℝ) (n : ℕ),
      2≤U → (χ j).modulus.absNorm≤U → 0≤r → r≤R → 0≤V →
      |freq|+V≤(3*i+2 : ℕ)*T → (3+(3*i+2 : ℕ)*T)^2≤U^η → 0≤C₂ → 0≤Cn →
      (∀ t : ℝ, (1+|t|)^2*‖mellin W <| ((a+8*e-σ : ℝ) : ℂ)+t*I‖≤C₂) →
      (∀ x ∈ Icc (a+8*e-σ) <| 2-σ, ∀ t : ℝ,
        (1+|t|)^(n+2)*‖mellin W <| (x : ℂ)+t*I‖≤Cn) →
      ‖polynomial (χ j) W (U^r) σ freq‖≤
        C*C₂*U^((a-1/2+8*e)*r+κ)+C*Cn*U^(2*R+κ)/(1+V)^n := by
  obtain ⟨B,hB,hbound⟩ := polynomial_bound_in_bin e he he'
  let Cb := (B*(2+η)+localBound (1/2))/κ
  have hCb : 0<Cb := div_pos
    (add_pos_of_nonneg_of_pos (mul_nonneg hB <| by linarith)
      <| localBound_pos (by norm_num : (0 : ℝ)<1/2)) hκ
  let E := eulerBound 2
  have hE : 0≤E := tsum_nonneg fun I => mul_nonneg (IdealMangoldt.value_nonneg _) <| Real.rpow_nonneg (norm_pos I).le _
  let C := 1+Cb*Real.pi+4*Cb+E*Real.pi
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro ι _ χ hχ T a i hT ha ha' hmax j W A B' hA hWs hW
    U r R σ freq V C₂ Cn n hU2 hQ hr hrR hV hfreq hheight hC₂ hCn hm₂ hmn
  let H := (3*i+2 : ℕ)*T
  have hH : 0≤H := by dsimp [H]; positivity
  have hU := HeckeLogarithmicInput.modulus_norm_ge_one (χ j) |>.trans hQ
  have hUp := lt_of_lt_of_le zero_lt_one hU
  have hb := hbound χ hχ T a i hT ha ha' hmax j W A B' hA hWs hW
    (U^r) σ freq V C₂ Cn n (Real.one_le_rpow hU hr) hV hC₂ hCn hfreq hm₂ hmn
  have hcost :=
    binCost_le_power (χ j) B U H η κ hB hU2 hQ hη hκ <| by rw [abs_of_nonneg hH]; exact hheight
  have hcentral : (U^r)^(a+8*e-1/2)*binCost B (χ j) H ≤
      Cb*U^((a-1/2+8*e)*r+κ) := le_of_le_of_eq (mul_le_mul_of_nonneg_left hcost <| Real.rpow_nonneg (Real.rpow_nonneg hUp.le _) _) <| by rw [←Real.rpow_mul hUp.le, mul_left_comm, ←Real.rpow_add hUp]; congr 2; ring
  have hexternal : (U^r) ^ᵣ (3/2)*binCost B (χ j) H ≤ Cb*U^(2*R+κ) := le_trans
      (mul_le_mul_of_nonneg_left hcost <| Real.rpow_nonneg (Real.rpow_nonneg hUp.le _) _)
      <| le_of_eq_of_le
        (by rw [←Real.rpow_mul hUp.le, mul_left_comm, ←Real.rpow_add hUp])
        <| mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU <| by nlinarith) hCb.le
  have hpow : (U^r) ^ᵣ (3/2)≤U^(2*R+κ) := by
    rw [←Real.rpow_mul hUp.le]
    exact Real.rpow_le_rpow_of_exponent_le hU <| by nlinarith
  have hwidth : |2-a-8*e|≤2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hc : C₂*(U^r)^(a+8*e-1/2)*binCost B (χ j) H*Real.pi≤
      Cb*Real.pi*C₂*U^((a-1/2+8*e)*r+κ) := by
    calc
      _ ≤ C₂*Real.pi*(Cb*U^((a-1/2+8*e)*r+κ)) :=
        le_of_eq_of_le (by ring) <| mul_le_mul_of_nonneg_left hcentral <| by positivity
      _ = _ := by ring
  have hj : 2*(Cn*(U^r) ^ᵣ (3/2)*binCost B (χ j) H/(1+V)^n)*|2-a-8*e|≤
      4*Cb*Cn*U^(2*R+κ)/(1+V)^n := by
    calc
      _ = 2*Cn*((U^r) ^ᵣ (3/2)*binCost B (χ j) H)/(1+V)^n*|2-a-8*e| := by ring
      _ ≤ 2*Cn*(Cb*U^(2*R+κ))/(1+V)^n*2 := by gcongr
      _ = _ := by ring
  have ht : Cn*(U^r) ^ᵣ (3/2)*E/(1+V)^n*Real.pi≤
      E*Real.pi*Cn*U^(2*R+κ)/(1+V)^n := by
    calc
      _ ≤ Cn*U^(2*R+κ)*E/(1+V)^n*Real.pi := by gcongr
      _ = _ := by ring
  have hfac : 1/(2*Real.pi)≤(1 : ℝ) := by
    apply div_le_one (by positivity) |>.mpr
    linarith [Real.pi_gt_three]
  have hcomp : 0≤binCost B (χ j) H := binCost_nonneg hB _ _
  apply hb.trans (mul_le_of_le_one_left (by positivity) hfac) |>.trans
  change _ ≤ _ at hc hj ht
  have hcC : Cb*Real.pi≤C := by dsimp [C]; nlinarith only [hCb, mul_nonneg hE Real.pi_pos.le]
  have heC : 4*Cb+E*Real.pi≤C := by dsimp [C]; nlinarith only [mul_nonneg hCb.le Real.pi_pos.le]
  calc
    _ ≤ Cb*Real.pi*C₂*U^((a-1/2+8*e)*r+κ)+
        4*Cb*Cn*U^(2*R+κ)/(1+V)^n+E*Real.pi*Cn*U^(2*R+κ)/(1+V)^n := by
      gcongr
    _ = Cb*Real.pi*C₂*U^((a-1/2+8*e)*r+κ)+
        (4*Cb+E*Real.pi)*Cn*U^(2*R+κ)/(1+V)^n := by ring
  gcongr

theorem source_log_profile_bound (W : ℝ→ℂ) (A B : ℝ) (hA : 0<A)
    (hWs : Function.support W⊆Icc A B) (hW : ContDiff ℝ ∞ W)
    (R dmax τ ε e κ η σmin σmax : ℝ)
    (hR : 0≤R) (hdmax : 0≤dmax) (hτ : 0<τ) (he : 0<e)
    (he' : e<1/1000) (hκ : 0<κ) (hη : 0≤η)
    (hbudget : 8*e*R+κ≤ε) :
    ∃ C : ℝ, 0<C ∧ ∀ Z d : ℝ, 1≤Z → 0≤d → d≤dmax → 2≤Z^d → 2<Z^τ →
    ∀ {ι : Type*} [Fintype ι] (χ : ι→Character) (hχ : ∀ j, (χ j).residue≠1)
      (a : ℝ) (i : ℕ), 51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*Z^τ)<a+2*e →
    ∀ r σ freq L : ℝ,
      0≤r → r≤R → σmin≤σ → σ≤σmax → L∈Icc (0 : ℝ) 1 →
      ∀ k : ι, (χ k).modulus.absNorm≤Z^d →
      |freq|+Z^τ/2≤(3*i+2 : ℕ)*Z^τ →
      (3+(3*i+2 : ℕ)*Z^τ)^2≤(Z^d)^η →
      ‖polynomial (χ k) (PrimeLogProfile.profile W L) ((Z^d)^r) σ freq‖≤
        C*(Z^d)^((a-1/2)*r+ε) := by
  obtain ⟨Cd,hCd,hdirect⟩ := scaled_direct_bound e κ η he he' hκ hη
  obtain ⟨n,htail⟩ := uniform_external_tail_order τ dmax (2*R+κ) 0
    hτ hdmax (by positivity) <| by norm_num
  obtain ⟨C₂,hC₂,hm₂⟩ := PrimeLogProfile.uniform_mellin_decay W A B hA hWs hW
    (-σmax) (2-σmin) 2
  obtain ⟨Cn,hCn,hmn⟩ := PrimeLogProfile.uniform_mellin_decay W A B hA hWs hW
    (-σmax) (2-σmin) <| n+2
  refine ⟨Cd*C₂+Cd*Cn*(2 : ℝ)^n,by positivity,?_⟩
  intro Z d hZ hd hd' hU2 hT ι _ χ hχ a i ha ha' hmax r σ freq L
    hr hrR hσmin hσmax hL k hQ hfreq hheight
  let U := Z^d
  have hU := Real.one_le_rpow hZ hd
  have hs : Icc (a+8*e-σ) (2-σ)⊆Icc (-σmax) (2-σmin) := fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hb := hdirect χ hχ (Z^τ) a i hT ha ha' hmax k
    (PrimeLogProfile.profile W L) A B hA
    (PrimeLogProfile.profile_support W L |>.trans hWs)
    (PrimeLogProfile.profile_smooth W A B hA hWs hW L)
    U r R σ freq (Z^τ/2) C₂ Cn n hU2 hQ hr hrR (by positivity)
    hfreq hheight hC₂.le hCn.le (hm₂ L hL _ <| by
      constructor <;> linarith) fun x hx => hmn L hL x <| hs hx
  have htail' := htail Z d 0 hZ hd hd' <| by norm_num
  simp only [Real.rpow_zero,mul_one] at htail'
  have hexp : (a-1/2+8*e)*r+κ≤(a-1/2)*r+ε := by
    nlinarith [mul_le_mul_of_nonneg_left hrR (by positivity : 0≤8*e)]
  calc
    _ ≤ Cd*C₂*U^((a-1/2)*r+ε)+Cd*Cn*(2 : ℝ)^n := by
      apply hb.trans
      apply add_le_add
      · gcongr
      · calc
          _ = _ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left htail' <| by positivity
    _ ≤ _ := by
      rw [add_mul]
      apply add_le_add <| le_refl _
      exact le_mul_of_one_le_right (by positivity) <| Real.one_le_rpow hU <| by
        have : 0≤8*e*R := by positivity
        nlinarith [mul_nonneg (show 0≤a-1/2 by linarith) hr]

end OAI.SevenEighths.HeckePrimeDyadic
