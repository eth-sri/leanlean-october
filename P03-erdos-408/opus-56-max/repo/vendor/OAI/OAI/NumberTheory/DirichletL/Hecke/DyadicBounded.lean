module

public import OAI.NumberTheory.DirichletL.Hecke.DyadicPointwise

public section

namespace OAI

open Set Complex

open scoped ContDiff

namespace SevenEighths.HeckeDyadic

open HeckeFamily HeckeReciprocalGrowth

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
      (∀ t : ℝ, (1+|t|)^2*‖mellin W ((a+6*e-σ : ℝ) +t*I)‖≤C₂) →
      (∀ x ∈ Icc (a+6*e-σ) (2-σ), ∀ t : ℝ,
        (1+|t|)^(n+2)*‖mellin W (x +t*I)‖≤Cn) →
      let K := C* presentationComplexity (χ j) ((3*i+2 : ℕ)*T) ^ε
      ‖polynomial (χ j) inverse W D σ freq‖≤ 1/(2*Real.pi) *
        (C₂*D^(a+6*e-1/2)*K*Real.pi +
         2*(Cn*D^(3/2 : ℝ)*K/(1+V)^n)*|2-a-6*e| +
         Cn*D^(3/2 : ℝ)*HeckeReciprocalBound.bound 2 /(1+V)^n*Real.pi) := by
  obtain ⟨C,hC,hrect⟩ := buffered_rectangle_control e ε he he' hε
  refine ⟨C,hC,?_⟩
  intro ι _ χ hχ T a i hT ha ha' hmax j inverse W A B hA hWs hW
    D σ freq V C₂ Cn n hD hV hfreq hC₂ hCn hm₂ hmn
  dsimp only
  let K := C* presentationComplexity (χ j) ((3*i+2 : ℕ)*T) ^ε
  have hlr : a+6*e-σ≤2-σ := by linarith
  have hmem {s : ℂ} (hs : s ∈ uIcc (a+6*e-σ) (2-σ) ×ℂ uIcc (-V) V) :=
    translated_rectangle_mem (a:=a) (e:=e) (σ:=σ) (freq:=freq)
      (by linarith) (by linarith : 2-σ+σ≤2) hlr hV hfreq hs
  have hz {s : ℂ} (hs : s ∈ uIcc (a+6*e-σ) (2-σ) ×ℂ uIcc (-V) V) :=
    hrect χ hχ T a i hT ha ha' hmax j (s+shift σ freq) (hmem hs).1 (hmem hs).2.1 (hmem hs).2.2
  have hseries (s : ℂ) (hs : s ∈ uIcc (a+6*e-σ) (2-σ) ×ℂ uIcc (-V) V) :
      ‖series (χ j) inverse (s+shift σ freq)‖≤K := by
    have hb := (hz hs).2
    cases inverse
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans hb
    · exact (le_add_of_nonneg_left (norm_nonneg _)).trans hb
  have hbound := show ‖polynomial (χ j) inverse W D σ freq‖≤ 1/(2*Real.pi) * (C₂*D^(a+6*e-σ +σ-1/2)*K*Real.pi + 2*(Cn*D^(2-σ +σ-1/2)*K/(1+V)^n)*|(2-σ)-(a+6*e-σ)| + Cn*D^(2-σ +σ-1/2)*HeckeReciprocalBound.bound (2-σ +σ) /(1+V)^n*Real.pi) by
      have hr : 1< 2-σ +σ := (by linarith)
      have hK : 0≤K := (mul_nonneg hC.le (Real.rpow_nonneg (by
              unfold presentationComplexity HeckeLogarithmic.complexity
              positivity) _))
      have hDp : 0<D := by linarith
      have hmem (x t : ℝ) (hx : x∈Icc (a+6*e-σ) (2-σ)) (ht : t∈Icc (-V) V) :
          (x : ℂ)+t*I ∈ uIcc (a+6*e-σ) (2-σ) ×ℂ uIcc (-V) V := by
        change ((x : ℂ)+t*I).re∈uIcc (a+6*e-σ) (2-σ) ∧ ((x : ℂ)+t*I).im∈uIcc (-V) V
        simpa [uIcc_of_le hlr,uIcc_of_le (by linarith : -V≤V)] using And.intro hx ht
      have hcentral := central_segment_bound (χ j) inverse W D (a+6*e-σ) σ freq C₂ K V hDp hC₂ hK hV
        hm₂ (fun t ht => hseries _ (hmem (a+6*e-σ) t ⟨le_rfl,hlr⟩ ht))
      have hm (x : ℝ) (hx : x∈Icc (a+6*e-σ) (2-σ)) (t : ℝ) :
          (1+|t|)^n*‖mellin W ((x : ℂ)+t*I)‖≤Cn := by
        apply le_trans _ (hmn x hx t)
        gcongr
        · simp
        · omega
      have hbottom := horizontal_join_bound (χ j) inverse W D σ freq (a+6*e-σ) (2-σ) (-V) Cn K n hD hlr hCn hK
        (fun x hx => hm x hx (-V)) (fun x hx => hseries _ (hmem x (-V) hx ⟨le_rfl,by linarith⟩))
      have htop := horizontal_join_bound (χ j) inverse W D σ freq (a+6*e-σ) (2-σ) V Cn K n hD hlr hCn hK
        (fun x hx => hm x hx V) (fun x hx => hseries _ (hmem x V hx ⟨by linarith,le_rfl⟩))
      simp only [abs_neg,abs_of_nonneg hV,ofReal_neg] at hbottom htop
      have htail := absolute_tail_bound (χ j) inverse W D (2-σ) σ freq Cn V n hDp hr hCn hV
        (hmn (2-σ) ⟨hlr,le_rfl⟩)
      rw [polynomial_finite_shift (χ j) (hχ j) inverse W A B hA hWs hW D σ freq (a+6*e-σ) (2-σ) V hDp hr hV (fun _ hs _ => (hz hs).1),
        norm_mul, show ‖(1/(2*Real.pi) : ℂ)‖= 1/(2*Real.pi) by simp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_four_sides _ _ _ _).trans (by linarith)
  dsimp only [K] at hbound
  convert hbound using 1 ; congr 2 <;> ring_nf
