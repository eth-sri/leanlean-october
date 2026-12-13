module

public import OAI.NumberTheory.DirichletL.Hecke.ReciprocalGrowth
public import OAI.NumberTheory.DirichletL.Hecke.DetectorZeros
public import OAI.NumberTheory.DirichletL.Hecke.DyadicJoins

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDyadicControl
open scoped Classical Topology
open Metric HeckeFamily HeckeLogarithmicInput HeckeLogarithmic HeckeFiniteDeletion
open HeckeDeletionBounds HeckeReciprocalGrowth

variable (e ε : ℝ) (he : 0<e) (he' : e<1/1000) (hε : 0<ε)
include he he' hε

theorem original_disk_control :
    ∃ C : ℝ, 0<C ∧ ∀ (χ : Character), χ.residue ≠ 1 → ∀ a t : ℝ,
      1/2≤a → a≤1 →
      (∀ z ∈ ball ((2 : ℂ)+t*Complex.I) <| 2-a-2*e, LFunction χ z ≠ 0) →
      ∀ z ∈ closedBall ((2 : ℂ)+t*Complex.I) <| 2-a-6*e,
        ‖LFunction χ z‖ + ‖HeckeReciprocal.reciprocal χ z‖ ≤
          C*presentationComplexity χ t^ε := by
  obtain ⟨Dp,B,hDp,_,hprimitive⟩ := HeckeLogarithmicActual.disk_control e ε he he' hε
  obtain ⟨Cd,hCd,hdelete⟩ := factors_radical_subpower_bound (1/2) ε (by norm_num) hε
  refine ⟨Dp*Cd,mul_pos hDp hCd,?_⟩
  intro χ hχ a t ha ha' hzero z hz
  obtain ⟨ψ,_,hp,hn,hmask⟩ := exists_primitive_character χ
  have hψ := fun h => hχ <| principal_iff_of_mask χ ψ hmask |>.mpr h
  have hregular := regular_eq_nonprincipal ψ hψ
  have hbound := hprimitive ψ hp a t ha ha' (by
    intro w hw
    rw [hregular]
    have hwp : 0 < w.re := by
      have hr := LogarithmicControl.disk_re_gt hw
      linarith
    intro hh
    apply hzero w hw
    rw [LFunction_eq_of_mask_nonprincipal χ ψ hmask hχ hwp, hh, zero_mul]) |>.1 z hz
  rw [hregular] at hbound
  have hz2 : z ∈ ball ((2 : ℂ)+t*Complex.I) (2-a-2*e) :=
    closedBall_subset_ball (by linarith) hz
  have hzre : (1/2 : ℝ) ≤ z.re := by
    have hr := LogarithmicControl.disk_re_gt hz2
    linarith
  have hzpos : 0 < z.re := by linarith
  have hdel := hdelete χ.modulus ψ z hzre
  have hR : HeckeReciprocal.reciprocal χ z =
      (LFunction ψ z)⁻¹*(factors χ.modulus ψ z)⁻¹ := by
    rw [HeckeDeletionReciprocal.reciprocal_eq_of_mask χ ψ hmask hzpos]
    simp only [HeckeReciprocal.reciprocal, ite_eq_right hψ]
  have hdel1 : ‖factors χ.modulus ψ z‖ ≤ Cd*𝒩 (radical χ.modulus)^ε := by
    linarith [norm_nonneg ((factors χ.modulus ψ z)⁻¹)]
  have hdel2 : ‖(factors χ.modulus ψ z)⁻¹‖ ≤ Cd*𝒩 (radical χ.modulus)^ε := by
    linarith [norm_nonneg (factors χ.modulus ψ z)]
  have hQ : complexity ψ t ≤ complexity χ t := by
    unfold complexity
    have hn' : (ψ.modulus.absNorm : ℝ) ≤ χ.modulus.absNorm := by exact_mod_cast hn
    gcongr
  have hc0 := Real.exp_pos 1 |>.le.trans <| complexity_ge_exp ψ t
  have hr0 : 0 ≤ 𝒩 (radical χ.modulus) := by positivity
  rw [LFunction_eq_of_mask_nonprincipal χ ψ hmask hχ hzpos,hR,norm_mul,norm_mul]
  calc
    _ ≤ Dp*complexity ψ t^ε*(Cd*𝒩 (radical χ.modulus)^ε) :=
      le_trans (by
      have h1 := mul_le_mul_of_nonneg_left hdel1 <| norm_nonneg <| LFunction ψ z
      have h2 := mul_le_mul_of_nonneg_left hdel2 <| norm_nonneg <| (LFunction ψ z)⁻¹
      nlinarith) <| mul_le_mul_of_nonneg_right hbound <| by positivity
    _ ≤ _ :=
      le_of_eq_of_le (by
      rw [Real.mul_rpow hr0 hc0]
      ring) <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg hr0 hc0) (mul_le_mul_of_nonneg_left hQ hr0) hε.le)
      (mul_pos hDp hCd).le

theorem buffered_original_control :
    ∃ C : ℝ, 0<C ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (hχ : ∀ j, (χ j).residue ≠ 1) (T a : ℝ) (i : ℕ),
      2<T → 51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*T) < a+2*e →
      ∀ (j : ι) (t : ℝ), |t| ≤ (3*i+2 : ℕ)*T →
      ∀ z ∈ closedBall ((2 : ℂ)+t*Complex.I) <| 2-a-6*e,
        ‖LFunction (χ j) z‖+‖HeckeReciprocal.reciprocal (χ j) z‖ ≤
          C*presentationComplexity (χ j) t^ε := by
  obtain ⟨C,hC,hbound⟩ := original_disk_control e ε he he' hε
  refine ⟨C,hC,?_⟩
  intro ι _ χ hχ T a i hT ha ha' hmax j t ht z hz
  exact hbound (χ j) (hχ j) a t (by linarith) ha'
    (fun w hw => HeckeDetectorZeros.nonzero_on_buffered_disk χ hχ T a e i hT ha he
      hmax j t ht <| ball_subset_closedBall hw) z hz

end OAI.SevenEighths.HeckeDyadicControl

namespace OAI.SevenEighths.HeckeDyadic
open scoped Classical Topology
open Set Metric Complex HeckeFamily HeckeLogarithmic HeckeReciprocalGrowth

theorem presentationComplexity_mono_height (χ : Character) {t H : ℝ}
    (ht : |t|≤H) : presentationComplexity χ t≤presentationComplexity χ H := by
  unfold presentationComplexity complexity
  rw [abs_of_nonneg <| abs_nonneg t |>.trans ht]
  gcongr

theorem buffered_rectangle_control (e ε : ℝ)
    (he : 0<e) (he' : e<1/1000) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (hχ : ∀ j, (χ j).residue≠1) (T a : ℝ) (i : ℕ),
      2<T → 51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*T)<a+2*e →
      ∀ (j : ι) (z : ℂ), a+6*e≤z.re → z.re≤2 →
      |z.im|≤(3*i+2 : ℕ)*T →
      LFunction (χ j) z≠0 ∧
      ‖LFunction (χ j) z‖+‖HeckeReciprocal.reciprocal (χ j) z‖≤
        C*(presentationComplexity (χ j) <| (3*i+2 : ℕ)*T)^ε := by
  obtain ⟨C,hC,hbound⟩ := HeckeDyadicControl.buffered_original_control e ε he he' hε
  refine ⟨C,hC,?_⟩
  intro ι _ χ hχ T a i hT ha ha' hmax j z hzl hzr hzi
  have hz6 : z ∈ closedBall ((2 : ℂ)+z.im*I) (2-a-6*e) := by
    rw [mem_closedBall,dist_eq_norm]
    rw [show z-((2 : ℂ)+z.im*I)=((z.re-2 : ℝ) : ℂ) by
      apply Complex.ext <;> simp,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith : z.re-2≤0)]
    linarith
  refine ⟨HeckeDetectorZeros.nonzero_on_buffered_disk χ hχ T a e i hT ha he
    hmax j z.im hzi <| closedBall_subset_closedBall (by linarith) hz6, ?_⟩
  apply (hbound χ hχ T a i hT ha ha' hmax j z.im hzi z hz6).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow
  · unfold presentationComplexity complexity
    positivity
  · exact presentationComplexity_mono_height _ hzi
  · exact hε.le

theorem translated_rectangle_mem {a e σ freq l r H T : ℝ}
    (hl : a+6*e≤l+σ) (hr : r+σ≤2) (hlr : l≤r) (hT : 0≤T)
    (hfreq : |freq|+T≤H) {s : ℂ} (hs : s ∈ (uIcc l r ×ℂ uIcc (-T) T)) :
    a+6*e≤(s+shift σ freq).re ∧ (s+shift σ freq).re≤2 ∧
      |(s+shift σ freq).im|≤H := by
  have hs' : s.re ∈ Icc l r ∧ s.im ∈ Icc (-T) T := by
    change s.re ∈ uIcc l r ∧ s.im ∈ uIcc (-T) T at hs
    simpa [uIcc_of_le hlr,uIcc_of_le (by linarith : -T≤T)] using hs
  have hsi := abs_le.mpr hs'.2
  constructor
  · simp only [add_re,shift_re]
    linarith [hs'.1.1]
  constructor
  · simp only [add_re,shift_re]
    linarith [hs'.1.2]
  · have hi : (s+shift σ freq).im=s.im-freq := by simp [shift,sub_eq_add_neg]
    grind

open scoped ContDiff

theorem norm_four_sides (A B C D : ℂ) :
    ‖A+I*(B-C)+D‖≤‖A‖+‖B‖+‖C‖+‖D‖ := by
  have h₁ := norm_add_le (A+I*(B-C)) D
  have h₂ := norm_add_le A <| I*(B-C)
  have h₃ := norm_sub_le B C
  simp only [norm_mul,norm_I,one_mul] at h₂
  linarith

section
variable (χ : Character) (hχ : χ.residue≠1) (inverse : Bool) (W : ℝ → ℂ) (a b : ℝ) (ha : 0<a)
  (hWs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
include hχ ha hWs hW

theorem polynomial_bound_of_rectangle (D σ freq l r T C₂ Cn K : ℝ) (n : ℕ)
    (hD : 1≤D) (hlr : l≤r) (hr : 1<r+σ) (hT : 0≤T)
    (hC₂ : 0≤C₂) (hCn : 0≤Cn) (hK : 0≤K)
    (hm₂ : ∀ t : ℝ, (1+|t|)^2*‖mellin W <| (l : ℂ)+t*I‖≤C₂)
    (hmn : ∀ x ∈ Icc l r, ∀ t : ℝ,
      (1+|t|)^(n+2)*‖mellin W <| (x : ℂ)+t*I‖≤Cn)
    (hz : ∀ s ∈ (uIcc l r ×ℂ uIcc (-T) T), inverse=true →
      LFunction χ (s+shift σ freq)≠0)
    (hs : ∀ s ∈ (uIcc l r ×ℂ uIcc (-T) T),
      ‖series χ inverse <| s+shift σ freq‖≤K) :
    ‖polynomial χ inverse W D σ freq‖≤1/(2*Real.pi)*
      (C₂*D^(l+σ-1/2)*K*Real.pi +
       2*(Cn*D^(r+σ-1/2)*K/(1+T)^n)*|r-l| +
       Cn*D^(r+σ-1/2)*HeckeReciprocalBound.bound (r+σ)/(1+T)^n*Real.pi) := by
  have hDp : 0<D := by linarith
  have hmem (x t : ℝ) (hx : x∈Icc l r) (ht : t∈Icc (-T) T) :
      (x : ℂ)+t*I ∈ (uIcc l r ×ℂ uIcc (-T) T) := by
    change ((x : ℂ)+t*I).re∈uIcc l r ∧ ((x : ℂ)+t*I).im∈uIcc (-T) T
    simpa [uIcc_of_le hlr,uIcc_of_le (by linarith : -T≤T)] using And.intro hx ht
  have hcentral := central_segment_bound χ inverse W D l σ freq C₂ K T hDp hC₂ hK hT
    hm₂ fun t ht => hs _ <| hmem l t ⟨le_rfl,hlr⟩ ht
  have hm (x : ℝ) (hx : x∈Icc l r) (t : ℝ) :
      (1+|t|)^n*‖mellin W <| (x : ℂ)+t*I‖≤Cn := by
    apply le_trans _ <| hmn x hx t
    gcongr
    · simp
    · omega
  have hbottom := horizontal_join_bound χ inverse W D σ freq l r (-T) Cn K n hD hlr hCn hK
    (fun x hx => hm x hx <| -T) fun x hx => hs _ <| hmem x (-T) hx ⟨le_rfl,by linarith⟩
  have htop := horizontal_join_bound χ inverse W D σ freq l r T Cn K n hD hlr hCn hK
    (fun x hx => hm x hx T) fun x hx => hs _ <| hmem x T hx ⟨by linarith,le_rfl⟩
  simp only [abs_neg,abs_of_nonneg hT,ofReal_neg] at hbottom htop
  have htail := absolute_tail_bound χ inverse W D r σ freq Cn T n hDp hr hCn hT
    <| hmn r ⟨hlr,le_rfl⟩
  rw [polynomial_finite_shift χ hχ inverse W a b ha hWs hW D σ freq l r T hDp hr hT hz,
    norm_mul]
  rw [show ‖(1/(2*Real.pi) : ℂ)‖=(1/(2*Real.pi) : ℝ) by
    simp [Real.norm_eq_abs,abs_of_pos Real.pi_pos]]
  apply mul_le_mul_of_nonneg_left _ <| by positivity
  exact norm_four_sides _ _ _ _ |>.trans <| by linarith

theorem polynomial_bound_of_rectangle_split
    (D σ freq l r T C₂ Cn K Kc : ℝ) (n : ℕ)
    (hD : 1≤D) (hlr : l≤r) (hr : 1<r+σ) (hT : 0≤T)
    (hC₂ : 0≤C₂) (hCn : 0≤Cn) (hK : 0≤K) (hKc : 0≤Kc)
    (hm₂ : ∀ t : ℝ, (1+|t|)^2*‖mellin W <| (l : ℂ)+t*I‖≤C₂)
    (hmn : ∀ x ∈ Icc l r, ∀ t : ℝ,
      (1+|t|)^(n+2)*‖mellin W <| (x : ℂ)+t*I‖≤Cn)
    (hcentralSeries : ∀ t ∈ Icc (-T) T, ‖series χ inverse <| (l : ℂ)+t*I+shift σ freq‖≤Kc)
    (hz : ∀ s ∈ (uIcc l r ×ℂ uIcc (-T) T), inverse=true →
      LFunction χ (s+shift σ freq)≠0)
    (hs : ∀ s ∈ (uIcc l r ×ℂ uIcc (-T) T),
      ‖series χ inverse <| s+shift σ freq‖≤K) :
    ‖polynomial χ inverse W D σ freq‖≤1/(2*Real.pi)*
      (C₂*D^(l+σ-1/2)*Kc*Real.pi +
       2*(Cn*D^(r+σ-1/2)*K/(1+T)^n)*|r-l| +
       Cn*D^(r+σ-1/2)*HeckeReciprocalBound.bound (r+σ)/(1+T)^n*Real.pi) := by
  have hDp : 0<D := by linarith
  have hmem (x t : ℝ) (hx : x∈Icc l r) (ht : t∈Icc (-T) T) :
      (x : ℂ)+t*I ∈ (uIcc l r ×ℂ uIcc (-T) T) := by
    change ((x : ℂ)+t*I).re∈uIcc l r ∧ ((x : ℂ)+t*I).im∈uIcc (-T) T
    simpa [uIcc_of_le hlr,uIcc_of_le (by linarith : -T≤T)] using And.intro hx ht
  have hcentral := central_segment_bound χ inverse W D l σ freq C₂ Kc T hDp hC₂ hKc hT
    hm₂ hcentralSeries
  have hm (x : ℝ) (hx : x∈Icc l r) (t : ℝ) :
      (1+|t|)^n*‖mellin W <| (x : ℂ)+t*I‖≤Cn := by
    apply le_trans _ <| hmn x hx t
    gcongr
    · simp
    · omega
  have hbottom := horizontal_join_bound χ inverse W D σ freq l r (-T) Cn K n hD hlr hCn hK
    (fun x hx => hm x hx <| -T) fun x hx => hs _ <| hmem x (-T) hx ⟨le_rfl,by linarith⟩
  have htop := horizontal_join_bound χ inverse W D σ freq l r T Cn K n hD hlr hCn hK
    (fun x hx => hm x hx T) fun x hx => hs _ <| hmem x T hx ⟨by linarith,le_rfl⟩
  simp only [abs_neg,abs_of_nonneg hT,ofReal_neg] at hbottom htop
  have htail := absolute_tail_bound χ inverse W D r σ freq Cn T n hDp hr hCn hT
    <| hmn r ⟨hlr,le_rfl⟩
  rw [polynomial_finite_shift χ hχ inverse W a b ha hWs hW D σ freq l r T hDp hr hT hz,
    norm_mul]
  rw [show ‖(1/(2*Real.pi) : ℂ)‖=(1/(2*Real.pi) : ℝ) by
    simp [Real.norm_eq_abs,abs_of_pos Real.pi_pos]]
  apply mul_le_mul_of_nonneg_left _ <| by positivity
  exact norm_four_sides _ _ _ _ |>.trans <| by linarith

end

theorem buffered_polynomial_bound (e ε : ℝ)
    (he : 0<e) (he' : e<1/1000) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (hχ : ∀ j, (χ j).residue≠1) (T a : ℝ) (i : ℕ),
      2<T → 51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*T)<a+2*e →
      ∀ (j : ι) (inverse : Bool) (W : ℝ → ℂ) (A B : ℝ),
      0<A → Function.support W⊆Icc A B → ContDiff ℝ ∞ W →
      ∀ (D σ freq V C₂ Cn : ℝ) (n : ℕ), 1≤D → 0≤V →
      |freq|+V≤(3*i+2 : ℕ)*T → 0≤C₂ → 0≤Cn →
      (∀ t : ℝ, (1+|t|)^2*‖mellin W <| ((a+6*e-σ : ℝ) : ℂ)+t*I‖≤C₂) →
      (∀ x ∈ Icc (a+6*e-σ) <| 2-σ, ∀ t : ℝ,
        (1+|t|)^(n+2)*‖mellin W <| (x : ℂ)+t*I‖≤Cn) →
      let K := C*(presentationComplexity (χ j) <| (3*i+2 : ℕ)*T)^ε
      ‖polynomial (χ j) inverse W D σ freq‖≤(1/(2*Real.pi))*
        (C₂*D^(a+6*e-1/2)*K*Real.pi +
         2*(Cn*D ^ᵣ (3/2)*K/(1+V)^n)*|2-a-6*e| +
         (Cn*D ^ᵣ (3/2)*HeckeReciprocalBound.bound 2)/(1+V)^n*Real.pi) := by
  obtain ⟨C,hC,hrect⟩ := buffered_rectangle_control e ε he he' hε
  refine ⟨C,hC,?_⟩
  intro ι _ χ hχ T a i hT ha ha' hmax j inverse W A B hA hWs hW
    D σ freq V C₂ Cn n hD hV hfreq hC₂ hCn hm₂ hmn
  dsimp only
  let K := C*(presentationComplexity (χ j) <| (3*i+2 : ℕ)*T)^ε
  have hK : 0≤K := mul_nonneg hC.le <| Real.rpow_nonneg (by
    unfold presentationComplexity HeckeLogarithmic.complexity
    positivity) _
  have hlr : a+6*e-σ≤2-σ := by linarith
  have hmem {s : ℂ} (hs : s ∈ (uIcc (a+6*e-σ) (2-σ) ×ℂ uIcc (-V) V)) :=
    translated_rectangle_mem (a:=a) (e:=e) (σ:=σ) (freq:=freq)
      (by linarith : a+6*e≤a+6*e-σ+σ) (by linarith : 2-σ+σ≤2) hlr hV hfreq hs
  have hz {s : ℂ} (hs : s ∈ (uIcc (a+6*e-σ) (2-σ) ×ℂ uIcc (-V) V)) :=
    hrect χ hχ T a i hT ha ha' hmax j (s+shift σ freq) (hmem hs).1 (hmem hs).2.1 (hmem hs).2.2
  have hseries (s : ℂ) (hs : s ∈ (uIcc (a+6*e-σ) (2-σ) ×ℂ uIcc (-V) V)) :
      ‖series (χ j) inverse <| s+shift σ freq‖≤K := by
    have hb := (hz hs).2
    cases inverse
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans hb
    · exact (le_add_of_nonneg_left (norm_nonneg _)).trans hb
  have hbound := polynomial_bound_of_rectangle (χ j) (hχ j) inverse W A B hA hWs hW
    D σ freq (a+6*e-σ) (2-σ) V C₂ Cn K n hD hlr (by linarith) hV hC₂ hCn hK hm₂ hmn
    (fun _ hs _ => (hz hs).1) hseries
  dsimp only [K] at hbound
  convert hbound using 1 ; congr 2 <;> ring_nf

end OAI.SevenEighths.HeckeDyadic
