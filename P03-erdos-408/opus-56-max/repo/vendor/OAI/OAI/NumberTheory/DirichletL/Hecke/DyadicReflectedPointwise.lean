module

public import OAI.NumberTheory.DirichletL.Hecke.DyadicReflectedControl

public section

namespace OAI

open Set Complex

open scoped ContDiff

namespace SevenEighths.HeckeDyadic

open HeckeFamily HeckeReciprocalGrowth HeckeDeletionBounds

theorem reflected_polynomial_bound (e ε)
    (he : 0<e) (he' : e<1/1000) (hε : 0<ε) :
    ∃ Cg Cr : ℝ, 0<Cg ∧ 0<Cr ∧
    ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (hχ : ∀ j, (χ j).residue≠1) (T a : ℝ) (i : ℕ),
      2<T → 51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*T)<a+2*e →
      ∀ (j : ι) (W : ℝ → ℂ) (A B : ℝ),
      0<A → Function.support W⊆Icc A B → ContDiff ℝ ∞ W →
      ∀ (D σ freq V C₂ Cn : ℝ) (n : ℕ), 1≤D → 0≤V →
      |freq|+V≤(3*i+2 : ℕ)*T → 0≤C₂ → 0≤Cn →
      (∀ t : ℝ, (1+|t|)^2*‖mellin W ((1-a-6*e-σ : ℝ) +t*I)‖≤C₂) →
      (∀ x ∈ Icc (1-a-6*e-σ) (2-σ), ∀ t : ℝ,
        (1+|t|)^(n+2)*‖mellin W (x +t*I)‖≤Cn) →
      let H := (3*i+2 : ℕ)*T
      let Q := ((χ j).modulus.absNorm : ℝ)
      let R := ((radical (χ j).modulus).absNorm : ℝ)
      let Kg := Cg*Q^(3/5 : ℝ)*R^(1/10+ε)*(3+H)^2
      let Kr := Cr*Q^(a-1/2+6*e)*R^(6*e+2*ε)*(3+H)^2*
        presentationComplexity (χ j) H ^ε
      ‖polynomial (χ j) false W D σ freq‖≤ 1/(2*Real.pi) *
        (C₂*D^(1/2-a-6*e)*Kr*Real.pi +
         2*(Cn*D^(3/2 : ℝ)*Kg/(1+V)^n)*|1+a+6*e| +
         Cn*D^(3/2 : ℝ)*HeckeReciprocalBound.bound 2 /(1+V)^n*Real.pi) := by
  obtain ⟨Cg,hCg,hglobal⟩ := original_upper_strip ε hε
  obtain ⟨Cr,hCr,hreflect⟩ := buffered_reflected_line_control e ε he he' hε
  refine ⟨Cg,Cr,hCg,hCr,?_⟩
  intro ι _ χ hχ T a i hT ha ha' hmax j W A B hA hWs hW
    D σ freq V C₂ Cn n hD hV hfreq hC₂ hCn hm₂ hmn
  dsimp only
  let H : ℝ := (3*i+2 : ℕ)*T
  let Q : ℝ := (χ j).modulus.absNorm
  let R : ℝ := (radical (χ j).modulus).absNorm
  let Kg := Cg*Q^(3/5 : ℝ)*R^(1/10+ε)*(3+H)^2
  let Kr := Cr*Q^(a-1/2+6*e)*R^(6*e+2*ε)*(3+H)^2*
    presentationComplexity (χ j) H ^ε
  have hlr : 1-a-6*e-σ≤2-σ := by linarith
  have hmem {s : ℂ} (hs : s ∈ uIcc (1-a-6*e-σ) (2-σ) ×ℂ uIcc (-V) V) :
      1-a-6*e≤(s+shift σ freq).re ∧ (s+shift σ freq).re≤2 ∧ |(s+shift σ freq).im|≤H := by
    have h := translated_rectangle_mem (a:=1-a-12*e) (e:=e) (σ:=σ) (freq:=freq)
      (by linarith : 1-a-12*e+6*e≤1-a-6*e-σ+σ)
      (by linarith : 2-σ+σ≤2) hlr hV hfreq hs
    constructor
    · linarith
    · exact h.2
  have hseries (s : ℂ) (hs : s ∈ uIcc (1-a-6*e-σ) (2-σ) ×ℂ uIcc (-V) V) :
      ‖series (χ j) false (s+shift σ freq)‖≤Kg := by
    apply (hglobal (χ j) (hχ j) (s+shift σ freq) (by linarith [(hmem hs).1])).trans
    dsimp [Kg,Q,R]
    gcongr
    exact (hmem hs).2.2
  have hcentral (t : ℝ) (ht : t∈Icc (-V) V) :
      ‖series (χ j) false ((1-a-6*e-σ : ℝ)+t*I+shift σ freq)‖≤Kr := by
    apply hreflect χ hχ T a i hT ha ha' hmax j
    · simp
    · simpa [shift,sub_eq_add_neg,H] using show |t-freq|≤H from (abs_sub _ _).trans (by
          linarith [abs_le.mpr ht])
  have hb := show ‖polynomial (χ j) false W D σ freq‖≤ 1/(2*Real.pi) * (C₂*D^(1-a-6*e-σ +σ-1/2)*Kr*Real.pi + 2*(Cn*D^(2-σ +σ-1/2)*Kg/(1+V)^n)*|(2-σ)-(1-a-6*e-σ)| + Cn*D^(2-σ +σ-1/2)*HeckeReciprocalBound.bound (2-σ +σ) /(1+V)^n*Real.pi) by
      have hr : 1< 2-σ +σ := (by linarith)
      have hK : 0≤Kg := (by positivity)
      have hDp : 0<D := by linarith
      have hmem (x t : ℝ) (hx : x∈Icc (1-a-6*e-σ) (2-σ)) (ht : t∈Icc (-V) V) :
          (x : ℂ)+t*I ∈ uIcc (1-a-6*e-σ) (2-σ) ×ℂ uIcc (-V) V := by
        change ((x : ℂ)+t*I).re∈uIcc (1-a-6*e-σ) (2-σ) ∧ ((x : ℂ)+t*I).im∈uIcc (-V) V
        simpa [uIcc_of_le hlr,uIcc_of_le (by linarith : -V≤V)] using And.intro hx ht
      have hcentral := central_segment_bound (χ j) false W D (1-a-6*e-σ) σ freq C₂ Kr V hDp hC₂ (by
            dsimp [Kr,Q,R,presentationComplexity,HeckeLogarithmic.complexity]
            positivity) hV
        hm₂ hcentral
      have hm (x : ℝ) (hx : x∈Icc (1-a-6*e-σ) (2-σ)) (t : ℝ) :
          (1+|t|)^n*‖mellin W ((x : ℂ)+t*I)‖≤Cn := by
        apply le_trans _ (hmn x hx t)
        gcongr
        · simp
        · omega
      have hbottom := horizontal_join_bound (χ j) false W D σ freq (1-a-6*e-σ) (2-σ) (-V) Cn Kg n hD hlr hCn hK
        (fun x hx => hm x hx (-V)) (fun x hx => hseries _ (hmem x (-V) hx ⟨le_rfl,by linarith⟩))
      have htop := horizontal_join_bound (χ j) false W D σ freq (1-a-6*e-σ) (2-σ) V Cn Kg n hD hlr hCn hK
        (fun x hx => hm x hx V) (fun x hx => hseries _ (hmem x V hx ⟨by linarith,le_rfl⟩))
      simp only [abs_neg,abs_of_nonneg hV,ofReal_neg] at hbottom htop
      have htail := absolute_tail_bound (χ j) false W D (2-σ) σ freq Cn V n hDp hr hCn hV
        (hmn (2-σ) ⟨hlr,le_rfl⟩)
      rw [polynomial_finite_shift (χ j) (hχ j) false W A B hA hWs hW D σ freq (1-a-6*e-σ) (2-σ) V hDp hr hV (fun _ _ h => Bool.false_ne_true h |>.elim),
        norm_mul, show ‖(1/(2*Real.pi) : ℂ)‖= 1/(2*Real.pi) by simp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_four_sides _ _ _ _).trans (by linarith)
  dsimp only [Kg,Kr,Q,R,H] at hb
  convert hb using 1 ; congr 2 <;> ring_nf
