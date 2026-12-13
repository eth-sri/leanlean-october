module

public import OAI.NumberTheory.DirichletL.Arithmetic.EisensteinEmbedding
public import OAI.NumberTheory.DirichletL.Cusp.MatrixPhases

@[expose] public noncomputable section

namespace OAI
open MulChar AddChar Filter Asymptotics MeasureTheory
open scoped Topology
open Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical

namespace ActualEisensteinCubic

section
open ConcreteTraceCRT PrimitiveTrace

theorem cubicGauss_normalized_cube_breveE
    (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (p : O) (hP : P = ⟮p⟯)
    (hp : p ≠ 0) (hprimary : lambda ^ 2 ∣ p - 1) :
    (gaussSum (cubicChar P hgood |>.ringHomComp eisEmbedding)
      (hP.symm ▸ eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates p hp) /
      (‖eisEmbedding p‖ : ℂ)) ^ 3 =
      -(eisEmbedding p) / (‖eisEmbedding p‖ : ℂ) := by
  subst P
  exact cubicGauss_normalized_cube_eis ⟮p⟯ hgood p rfl hprimary
    (eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp)
    <| eisTraceModChar_breveE_primitive ⟮p⟯ p rfl hp

end
open ConcreteTraceCRT

variable (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P)

noncomputable def breveGamma2 (p : O) (hP : P = ⟮p⟯)
    (hp : p ≠ 0) : ℂ :=
  gaussSum (canonicalSextic P hgood ^ 2)
    (hP.symm ▸ eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp) /
      (‖eisEmbedding p‖ : ℂ)

theorem canonicalSextic_pow_two :
    canonicalSextic P hgood ^ 2 =
      (cubicChar P hgood).ringHomComp eisEmbedding := by
  change ((sexticChar P hgood).ringHomComp eisEmbedding) ^ 2 = _
  rw [MulChar.ringHomComp_pow, (sexticChar_powers P hgood).1]

theorem breveGamma2_cube (p : O) (hP : P = ⟮p⟯)
    (hp : p ≠ 0) (hprimary : lambda ^ 2 ∣ p - 1) :
    breveGamma2 P hgood p hP hp ^ 3 =
      -(eisEmbedding p) / (‖eisEmbedding p‖ : ℂ) := by
  unfold breveGamma2
  rw [canonicalSextic_pow_two]
  apply cubicGauss_normalized_cube_breveE <;> assumption

end ActualEisensteinCubic

namespace ShortDraftLocal

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (χ : MulChar F ℂ) (ψ : AddChar F ℂ)
  (j : ℕ)

theorem general_inversion_gauss (a : F) :
    (∑ h : Fˣ, (((χ ^ j)⁻¹ * (χ⁻¹) ^ 2) h) *
      ψ (a * ((h⁻¹ : Fˣ) : F))) =
      gaussSum (χ ^ (j + 2)) (ψ.mulShift a) := by
  classical
  calc
    _ =
        ∑ y : Fˣ, (((χ ^ j)⁻¹ * (χ⁻¹) ^ 2) <| y⁻¹) *
          ψ (a * (y : F)) := by
            apply Fintype.sum_equiv <| Equiv.inv Fˣ
            intro y
            simp
    _ = ∑ y : Fˣ, (χ ^ (j + 2)) y * ψ (a * (y : F)) := by
      congr 1
      funext y
      congr 1
      rw [← show (((χ ^ j)⁻¹ * (χ⁻¹) ^ 2)⁻¹) = χ ^ (j + 2) by group, MulChar.inv_apply']
    _ = _ := by
      rw [gaussSum_eq_units_sum]
      rfl

theorem sextic_fourier_theta_row_general
    (hχj : χ ^ j ≠ 1) (hχj2 : χ ^ (j + 2) ≠ 1)
    (σ : Fˣ) (ε x : F) :
    (Fintype.card F : ℂ)⁻¹ *
      (∑ h : Fˣ,
        (∑ t : F, (χ ^ j) t * ψ (-(h * t))) *
          (((χ⁻¹) ^ 2) <| σ * h) *
          ψ ((ε * x) * ((h⁻¹ : Fˣ) : F))) =
      ((χ⁻¹) ^ 2) σ *
      ((Fintype.card F : ℂ)⁻¹ *
        gaussSum (χ ^ j) (ψ.mulShift <| -1) *
        gaussSum (χ ^ (j + 2)) ψ * (χ ^ (j + 2))⁻¹ ε) *
      (χ ^ (j + 2))⁻¹ x := by
  classical
  have hsum :
      (∑ h : Fˣ,
        (∑ t : F, (χ ^ j) t * ψ (-(h * t))) *
          (((χ⁻¹) ^ 2) <| σ * h) *
          ψ ((ε * x) * ((h⁻¹ : Fˣ) : F))) =
      ((χ⁻¹) ^ 2) σ * gaussSum (χ ^ j) (ψ.mulShift <| -1) *
        (∑ h : Fˣ,
          (((χ ^ j)⁻¹ * (χ⁻¹) ^ 2) h) *
            ψ ((ε * x) * ((h⁻¹ : Fˣ) : F))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [nontrivial_fourier_coefficient (χ ^ j) ψ hχj h, map_mul]
    simp only [MulChar.mul_apply]
    ring
  rw [hsum, general_inversion_gauss χ ψ j <| ε * x,
    gaussSum_mulShift_any (χ ^ (j + 2)) ψ hχj2 <| ε * x, map_mul]
  ring

end ShortDraftLocal

namespace ActualEisensteinCubic

section

theorem canonical_A5_nonexceptional (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (ψ : AddChar (O ⧸ P) ℂ) (j : ℕ)
    (hj0 : j ≠ 0) (hj6 : j < 6) (hj4 : j ≠ 4)
    (σ : (O ⧸ P)ˣ) (ε x : O ⧸ P) :
    let χ := canonicalSextic P hgood
    (Nat.card <| O ⧸ P : ℂ)⁻¹ *
      (∑ h : (O ⧸ P)ˣ,
        (∑ t : O ⧸ P, (χ ^ j) t * ψ (-(h * t))) *
          (((χ⁻¹) ^ 2) <| σ * h) *
          ψ ((ε * x) * ((h⁻¹ : (O ⧸ P)ˣ) : O ⧸ P))) =
      ((χ⁻¹) ^ 2) σ *
      ((Nat.card <| O ⧸ P : ℂ)⁻¹ *
        gaussSum (χ ^ j) (ψ.mulShift <| -1) *
        gaussSum (χ ^ (j + 2)) ψ * (χ ^ (j + 2))⁻¹ ε) *
      (χ ^ (j + 2))⁻¹ x := by
  let := Ideal.Quotient.field P
  let : Fintype <| O ⧸ P := Fintype.ofFinite _
  let χ := canonicalSextic P hgood
  have hχj :=
    canonicalSextic_pow_ne_one P hgood hchar hj0 hj6
  have hχj2 : χ ^ (j + 2) ≠ 1 := by
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact canonicalSextic_pow_ne_one P hgood hchar
        (by decide : (3:ℕ) ≠ 0) (by decide : (3:ℕ) < 6)
    · exact canonicalSextic_pow_ne_one P hgood hchar
        (by decide : (4:ℕ) ≠ 0) (by decide : (4:ℕ) < 6)
    · exact canonicalSextic_pow_ne_one P hgood hchar
        (by decide : (5:ℕ) ≠ 0) (by decide : (5:ℕ) < 6)
    · have hχ1 : χ ≠ 1 := by
        simpa only [pow_one, χ] using canonicalSextic_pow_ne_one P hgood hchar
          (by decide : (1:ℕ) ≠ 0) (by decide : (1:ℕ) < 6)
      have hχ7 := calc
          _ = χ ^ (6 + 1) := by congr 1
          _ = χ ^ 6 * χ := rfl
          _ = χ := by rw [canonicalSextic_pow_six P hgood, one_mul]
      rw [hχ7]
      exact hχ1
  dsimp
  rw [Nat.card_eq_fintype_card]
  apply ShortDraftLocal.sextic_fourier_theta_row_general <;> assumption

end

end ActualEisensteinCubic

namespace AnalyticBridge

theorem schwartz_fourier_one_plus_integrable
    (g : 𝒮ℂ) (J : ℕ) :
    Integrable (fun t : ℝ =>
      (1 + ‖t‖) ^ J * ‖𝓕 g t‖) volume := by
  let b := 𝓕 g
  have hI0 : Integrable (‖b ·‖) volume := by
    simpa [b] using b.integrable_pow_mul volume 0
  have hIJ :=
    b.integrable_pow_mul volume J
  have hpoint (t : ℝ) :
      (1 + ‖t‖) ^ J * ‖b t‖ ≤
        (2 : ℝ) ^ J * (‖b t‖ + ‖t‖ ^ J * ‖b t‖) := by
    have hp := add_pow_le (show (0 : ℝ) ≤ 1 by norm_num)
      (norm_nonneg t) J
    have htwo : (2 : ℝ) ^ (J - 1) ≤ (2 : ℝ) ^ J :=
      pow_le_pow_right₀ (by norm_num) <| Nat.sub_le J 1
    calc
      _ ≤ (2 : ℝ) ^ J * (1 ^ J + ‖t‖ ^ J) * ‖b t‖ :=
        le_trans (mul_le_mul_of_nonneg_right hp <| norm_nonneg _) <| by
        gcongr
      _ = _ := by
        simp; ring
  have hcont : Continuous
      fun t : ℝ => (1 + ‖t‖) ^ J * ‖b t‖ := by
    fun_prop
  exact hI0.add hIJ |>.const_mul _ |>.mono_nonneg hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall <| by intro t; positivity)
    <| Filter.Eventually.of_forall hpoint

end AnalyticBridge

namespace JacobiQuadratic
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private def affineDouble (hchar : ringChar F ≠ 2) : F ≃ F where
  toFun x := 2 * x - 1
  invFun t := (t + 1) / 2
  left_inv := by
    intro x
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
    field_simp
    ring
  right_inv := by
    intro t
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
    field_simp
    ring

private def oneSub : F ≃ F where
  toFun y := 1 - y
  invFun y := 1 - y
  left_inv := by intro y; ring
  right_inv := by intro y; ring

variable (χ : MulChar F ℂ)

private theorem square_fiber (hchar : ringChar F ≠ 2) :
    (∑ t : F, χ (1 - t ^ 2)) =
      ∑ y : F, ((quadraticChar F y : ℂ) + 1) * χ (1 - y) := by
  classical
  have hfiber : (∑ t : F, χ (1 - t ^ 2)) =
      ∑ y : F, (#{t : F | t ^ 2 = y}.toFinset : ℂ) * χ (1 - y) := by
    rw [← Finset.sum_fiberwise (s := Finset.univ)
      (g := fun t : F => t ^ 2) (f := fun t : F => χ <| 1 - t ^ 2)]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_congr rfl fun t ht => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [ht]]
    simp
  rw [hfiber]
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  exact_mod_cast quadraticChar_card_sqrts hchar y

theorem jacobi_quadratic (hchar : ringChar F ≠ 2) (hχ : χ ≠ 1) :
    jacobiSum χ (quadraticChar F |>.ringHomComp <| Int.castRingHom ℂ) =
      χ (4 : F) * jacobiSum χ χ := by
  classical
  let q := quadraticChar F |>.ringHomComp <| Int.castRingHom ℂ
  have hsum0 : (∑ y : F, χ (1 - y)) = 0 := by
    have ht := Equiv.sum_comp (oneSub (F := F)) χ
    change (∑ y : F, χ (oneSub (F := F) y)) = 0
    exact ht.trans <| MulChar.sum_eq_zero_of_ne_one hχ
  have hsq : (∑ t : F, χ (1 - t ^ 2)) = jacobiSum χ q := by
    rw [square_fiber χ hchar]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    simp only [one_mul, hsum0, add_zero]
    exact jacobiSum_comm q χ
  have hchange : (∑ t : F, χ (1 - t ^ 2)) =
      ∑ x : F, χ (4 * x * (1 - x)) := by
    have ht := Equiv.sum_comp (affineDouble (F := F) hchar)
      fun t => χ <| 1 - t ^ 2
    convert ht.symm using 1
    · apply Finset.sum_congr rfl
      intro x _
      congr 1
      change 4 * x * (1 - x) = 1 - (2 * x - 1) ^ 2
      ring
  exact Eq.trans (hsq.symm.trans hchange) <| by
      rw [jacobiSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [ map_mul]
      ring

variable (ψ : AddChar F ℂ) (hchar : ringChar F ≠ 2) (hψ : ψ.IsPrimitive) (hχ1 : χ ≠ 1)
  (hχ2 : χ ^ 2 ≠ 1) (hχ4 : χ ^ 4 ≠ 1)
  (hχ3 : χ ^ 3 = (quadraticChar F).ringHomComp (Int.castRingHom ℂ)) (hχ6 : χ ^ 6 = 1)
include hchar hψ hχ1 hχ2 hχ4 hχ3 hχ6

theorem gauss_sextic_relation :
    χ (4 : F) * gaussSum χ ψ * (Fintype.card F : ℂ) =
      gaussSum (χ ^ 3) ψ * gaussSum (χ ^ 2) ψ ^ 2 := by

  let g1 := gaussSum χ ψ
  let g2 := gaussSum (χ ^ 2) ψ
  let g3 := gaussSum (χ ^ 3) ψ
  let g4 := gaussSum (χ ^ 4) ψ
  let J11 := jacobiSum χ χ
  let J13 := jacobiSum χ <| χ ^ 3
  have hprod2 := pow_two χ |>.symm
  have hprod4 : χ * χ ^ 3 = χ ^ 4 := by group
  have hJ12 : g2 * J11 = g1 * g1 := by
    have h := jacobiSum_mul_nontrivial (by rw [hprod2]; exact hχ2) ψ
      (χ := χ) (φ := χ)
    rw [hprod2] at h
    exact h
  have hJ13 : g4 * J13 = g1 * g3 := by
    have h := jacobiSum_mul_nontrivial (by rw [hprod4]; exact hχ4) ψ
      (χ := χ) (φ := χ ^ 3)
    rw [hprod4] at h
    exact h
  have hJquad : J13 = χ (4 : F) * J11 := by
    simpa only [J13, J11, hχ3] using jacobi_quadratic χ hchar hχ1
  have hg1ne : g1 ≠ 0 := by
    apply gaussSum_ne_zero_of_nontrivial
    · exact_mod_cast Fintype.card_pos.ne'
    · exact hχ1
    · exact hψ
  have h4inv : χ ^ 4 = (χ ^ 2)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right ?_ |>.symm
    exact Eq.trans (by group) hχ6
  have h4minus : (χ ^ 4) (-1 : F) = 1 := by
    rw [χ.pow_apply' (by decide : (4 : ℕ) ≠ 0), ← map_pow,
      show (-1 : F) ^ 4 = 1 by ring, map_one]
  have hG24 : g2 * g4 = (Fintype.card F : ℂ) := by
    have h := gaussSum_mul_gaussSum_eq_card hχ2 hψ
    rw [← h4inv, show gaussSum (χ ^ 4) ψ⁻¹ = g4 by
      have h := mul_gaussSum_inv_eq_gaussSum (χ ^ 4) ψ
      rw [h4minus, one_mul] at h
      exact h] at h
    exact h
  grind

theorem normalized_gauss_sextic_relation
    (s : ℂ) (hs : s ^ 2 = (Fintype.card F : ℂ)) (hs0 : s ≠ 0) :
    χ (4 : F) * (gaussSum χ ψ / s) * (gaussSum (χ ^ 2) ψ / s) =
      gaussSum (χ ^ 3) ψ / s * (gaussSum (χ ^ 2) ψ / s) ^ 3 := by
  have hraw := gauss_sextic_relation χ ψ hchar hψ hχ1 hχ2 hχ4 hχ3 hχ6
  grind

end JacobiQuadratic

namespace ActualEisensteinCubic

section
open EisensteinEmbedding ConcreteTraceCRT PrimitiveTrace

variable (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P)

section
variable (p : O) (hP : P = ⟮p⟯) (hp : p ≠ 0)

noncomputable def breveGamma1 : ℂ :=
  gaussSum (canonicalSextic P hgood)
    (hP.symm ▸ eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp) /
      (‖eisEmbedding p‖ : ℂ)

noncomputable def breveGamma3 : ℂ :=
  gaussSum (canonicalSextic P hgood ^ 3)
    (hP.symm ▸ eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp) /
      (‖eisEmbedding p‖ : ℂ)

end

theorem canonicalSextic_pow_three_quadratic :
    canonicalSextic P hgood ^ 3 =
      (quadraticChar <| O ⧸ P).ringHomComp (Int.castRingHom ℂ) := by
  change ((sexticChar P hgood).ringHomComp eisEmbedding) ^ 3 = _
  rw [MulChar.ringHomComp_pow, (sexticChar_powers P hgood).2.1]
  ext x
  change eisEmbedding ((quadraticChar (O ⧸ P) x : ℤ) : O) =
    ((quadraticChar (O ⧸ P) x : ℤ) : ℂ)
  simp

theorem breveGamma1_gamma2_relation (hchar : ringChar (O ⧸ P) ≠ 2)
    (p : O) (hP : P = ⟮p⟯) (hp : p ≠ 0)
    (hprimary : lambda ^ 2 ∣ p - 1) :
    breveGamma1 P hgood p hP hp * breveGamma2 P hgood p hP hp =
      (canonicalSextic P hgood
        <| Ideal.Quotient.mk P (4 : O))⁻¹ *
      breveGamma3 P hgood p hP hp *
        breveGamma2 P hgood p hP hp ^ 3 := by
  subst P
  let χ := canonicalSextic ⟮p⟯ hgood
  let ψ := eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates p hp
  let s : ℂ := ‖eisEmbedding p‖
  have hψ :=
    eisTraceModChar_breveE_primitive ⟮p⟯ p rfl hp
  have hχ1 : χ ≠ 1 := by
    simpa only [pow_one] using
      (canonicalSextic_pow_ne_one ⟮p⟯ hgood hchar
        (by decide : (1 : ℕ) ≠ 0) (by decide : (1 : ℕ) < 6))
  have hχ2 := canonicalSextic_pow_ne_one ⟮p⟯ hgood hchar
    (by decide : (2 : ℕ) ≠ 0) (by decide : (2 : ℕ) < 6)
  have hχ4 := canonicalSextic_pow_ne_one ⟮p⟯ hgood hchar
    (by decide : (4 : ℕ) ≠ 0) (by decide : (4 : ℕ) < 6)
  have hχ3 := canonicalSextic_pow_three_quadratic ⟮p⟯ hgood
  have hs : s ^ 2 = (Fintype.card <| O ⧸ ⟮p⟯ : ℂ) := by
    have hnormC := congrArg eisEmbedding <| primary_generator_mul_conj_eq_card
      ⟮p⟯ hgood p rfl hprimary
    rw [map_mul, eisEmbedding_conjO, map_natCast] at hnormC
    simpa only [s, ← starRingEnd_apply, Complex.mul_conj',
      Nat.card_eq_fintype_card] using hnormC
  have hmul := JacobiQuadratic.normalized_gauss_sextic_relation
    χ ψ hchar hψ hχ1 hχ2 hχ4 hχ3 (canonicalSextic_pow_six ⟮p⟯ hgood) s hs <| by
      dsimp [s]
      exact_mod_cast (norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero hp)
  have hfour : (4 : O ⧸ ⟮p⟯) ≠ 0 := by
    convert pow_ne_zero 2 <| Ring.two_ne_zero hchar using 1 ; norm_num
  have hχfour :=
    χ.apply_ne_zero_iff.mpr <| isUnit_iff_ne_zero.mpr hfour
  change χ 4 * breveGamma1 ⟮p⟯ hgood p rfl hp *
    breveGamma2 ⟮p⟯ hgood p rfl hp =
    breveGamma3 ⟮p⟯ hgood p rfl hp *
      breveGamma2 ⟮p⟯ hgood p rfl hp ^ 3 at hmul
  change breveGamma1 ⟮p⟯ hgood p rfl hp *
    breveGamma2 ⟮p⟯ hgood p rfl hp =
    (χ 4)⁻¹ * breveGamma3 ⟮p⟯ hgood p rfl hp *
      breveGamma2 ⟮p⟯ hgood p rfl hp ^ 3
  grind

end

section
open EisensteinEmbedding ConcreteTraceCRT PrimitiveTrace

variable (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2) (p : O)
  (hP : P = ⟮p⟯) (hp : p ≠ 0)

noncomputable def breveLocalG : ℂ :=
  (canonicalSextic P hgood <| Ideal.Quotient.mk P (4 : O))⁻¹ *
    breveGamma3 P hgood p hP hp

include hchar in
theorem breveGamma1_gamma2_eq_neg_alpha_G (hprimary : lambda ^ 2 ∣ p - 1) :
    breveGamma1 P hgood p hP hp * breveGamma2 P hgood p hP hp =
      -(eisEmbedding p) / (‖eisEmbedding p‖ : ℂ) *
        breveLocalG P hgood p hP hp := by
  rw [breveGamma1_gamma2_relation P hgood hchar p hP hp hprimary,
    breveGamma2_cube P hgood p hP hp hprimary]
  unfold breveLocalG
  ring

end

end ActualEisensteinCubic

namespace ConcreteBreveE
open EisensteinEmbedding ConcreteTraceCRT

noncomputable def normalizedTraceGauss
    (a : O) (ha : a ≠ 0) (χ : MulChar (O ⧸ ⟮a⟯) ℂ) : ℂ := by
  letI : Finite <| O ⧸ ⟮a⟯ := finite_quotient_span ha
  letI : Fintype <| O ⧸ ⟮a⟯ := Fintype.ofFinite _
  exact gaussSum χ (eisTraceModChar ShortDraftTrace.breveE
    breveE_period_coordinates a ha) / (‖eisEmbedding a‖ : ℂ)

end ConcreteBreveE

namespace ActualEisensteinCubic
open EisensteinEmbedding ConcreteTraceCRT PrimitiveTrace

variable (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P)

noncomputable def breveGammaMinus1 (p : O) (hP : P = ⟮p⟯)
    (hp : p ≠ 0) : ℂ :=
  gaussSum (canonicalSextic P hgood)⁻¹
    (hP.symm ▸ eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp) /
      (‖eisEmbedding p‖ : ℂ)

variable (hchar : ringChar (O ⧸ P) ≠ 2)
include hchar

private theorem canonicalSextic_order_six :
    orderOf (canonicalSextic P hgood) = 6 := by
  let Φ : MulChar (O ⧸ P) O →* MulChar (O ⧸ P) ℂ :=
    MulChar.ringHomCompHom eisEmbedding
  have hΦ : Function.Injective Φ := by
    intro x y h
    apply MulChar.ext
    intro t
    apply eisEmbedding_injective
    exact congrArg (fun f : MulChar (O ⧸ P) ℂ => f t) h
  change orderOf (Φ <| sexticChar P hgood) = 6
  rw [orderOf_injective Φ hΦ, sexticChar_order P hgood hchar]

theorem breveGamma1_gammaMinus1 (p : O) (hP : P = ⟮p⟯) (hp : p ≠ 0)
    (hprimary : lambda ^ 2 ∣ p - 1) :
    breveGamma1 P hgood p hP hp * breveGammaMinus1 P hgood p hP hp =
      canonicalSextic P hgood (Ideal.Quotient.mk P (-1 : O)) := by
  subst P
  let χ := canonicalSextic ⟮p⟯ hgood
  let ψ := eisTraceModChar ShortDraftTrace.breveE
    ConcreteBreveE.breveE_period_coordinates p hp
  let s : ℂ := ‖eisEmbedding p‖
  have hψ :=
    eisTraceModChar_breveE_primitive ⟮p⟯ p rfl hp
  have hχ1 : χ ≠ 1 := by
    simpa only [pow_one] using
      (canonicalSextic_pow_ne_one ⟮p⟯ hgood hchar
        (by decide : (1 : ℕ) ≠ 0) (by decide : (1 : ℕ) < 6))
  have hχ6 := canonicalSextic_pow_six ⟮p⟯ hgood
  have hχ5 : χ ^ 5 = χ⁻¹ := by
    apply inv_eq_of_mul_eq_one_right ?_ |>.symm
    calc
      _ = χ ^ 6 := by group
      _ = 1 := hχ6
  have hprod := gaussSum_mul_gaussSum_pow_orderOf_sub_one hχ1 hψ
  rw [canonicalSextic_order_six ⟮p⟯ hgood hchar, show 6 - 1 = 5 by decide, hχ5] at hprod
  have hs : s ^ 2 = (Fintype.card <| O ⧸ ⟮p⟯ : ℂ) := by
    have hnormC := congrArg eisEmbedding <| primary_generator_mul_conj_eq_card
      ⟮p⟯ hgood p rfl hprimary
    rw [map_mul, eisEmbedding_conjO, map_natCast] at hnormC
    simpa only [s, ← starRingEnd_apply, Complex.mul_conj',
      Nat.card_eq_fintype_card] using hnormC
  have hs0 : s ≠ 0 := by
    dsimp [s]
    exact_mod_cast (norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero hp)
  change gaussSum χ ψ / s * (gaussSum χ⁻¹ ψ / s) = χ (-1)
  field_simp
  rw [hs]
  simpa only [mul_comm] using hprod

end ActualEisensteinCubic

namespace ActualEisensteinCubic
open scoped ComplexConjugate

theorem canonicalSextic_inverse_eq_conj_on_units (P : Ideal O)
    [P.IsMaximal] (hgood : lambda ∉ P) (u : (O ⧸ P)ˣ) :
    (canonicalSextic P hgood (u : O ⧸ P))⁻¹ =
      star (canonicalSextic P hgood (u : O ⧸ P)) := by
  let χ := canonicalSextic P hgood
  have hχ6 := canonicalSextic_pow_six P hgood
  exact Complex.inv_eq_conj <| Complex.norm_eq_one_of_pow_eq_one (by
    rw [← χ.pow_apply_coe 6 u, hχ6, MulChar.one_apply_coe]) <| by decide

end ActualEisensteinCubic

namespace FourierBridge

theorem logPhase_norm (t y : ℝ) : ‖logPhase t y‖ = 1 := Complex.norm_exp_ofReal_mul_I <| 2 * Real.pi * t * y

theorem logPhase_continuous_left (y : ℝ) :
    Continuous (logPhase · y) := by
  unfold logPhase
  fun_prop

end FourierBridge

namespace ActualEisensteinCubic

theorem canonicalSextic_sixth_power_mask (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (a : O) :
    canonicalSextic P hgood (Ideal.Quotient.mk P <| a ^ 6) =
      if a ∈ P then 0 else 1 := by
  let := Ideal.Quotient.field P
  rw [map_pow, ShortDraftSextic.sextic_power_is_unit_mask
    (canonicalSextic P hgood) <| canonicalSextic_pow_six P hgood]
  by_cases ha : a ∈ P
  · simp [ha, isUnit_iff_ne_zero, Ideal.Quotient.eq_zero_iff_mem]
  · simp [ha, isUnit_iff_ne_zero, Ideal.Quotient.eq_zero_iff_mem]

end ActualEisensteinCubic

namespace TraceLambdaPhase
open EisensteinEmbedding ConcreteTraceCRT
open scoped ComplexConjugate

theorem eisLam_sq : eisLam ^ 2 = (-3 : ℂ) := by
  change (1 + 2 * omega3) ^ 2 = -3
  linear_combination 4 * omega3_sq

theorem exp_minus_four_pi_div_three :
    Complex.exp (-(4 : ℂ) * Real.pi * Complex.I / 3) = omega3 := by
  rw [show Complex.exp (-(4 : ℂ) * Real.pi * Complex.I / 3) =
      Complex.exp ((2 : ℂ) * Real.pi * Complex.I / 3) by
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨-1, ?_⟩
    push_cast
    ring]
  rw [show (2 : ℂ) * Real.pi * Complex.I / 3 =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by
    push_cast
    ring, Complex.exp_ofReal_mul_I]
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  unfold omega3
  push_cast
  ring

end TraceLambdaPhase

namespace ActualEisensteinCubic

variable {ι : Type*} (P : ι → Ideal O) [∀ i, P i |>.IsMaximal] (hgood : ∀ i, lambda ∉ P i)
  (S : Finset ι)

noncomputable def finiteSquarefreeRow (u : O) : ℂ :=
  ∏ i ∈ S, canonicalSextic (P i) (hgood i) (Ideal.Quotient.mk (P i) u)

theorem finiteSquarefreeRow_sixth_power (a : O) :
    finiteSquarefreeRow P hgood S (a ^ 6) =
      if ∃ i ∈ S, a ∈ P i then 0 else 1 := by
  classical
  simp only [finiteSquarefreeRow]
  by_cases hex : ∃ i ∈ S, a ∈ P i
  · obtain ⟨i, hi, hai⟩ := hex
    rw [ite_eq_left ⟨i, hi, hai⟩]
    apply Finset.prod_eq_zero hi
    rw [canonicalSextic_sixth_power_mask]
    simp [hai]
  · rw [ite_eq_right hex]
    apply Finset.prod_eq_one
    intro i hi
    rw [canonicalSextic_sixth_power_mask]
    grind

end ActualEisensteinCubic

namespace ActualEisensteinCubic
open EisensteinEmbedding ConcreteTraceCRT

variable (a b : ℤ)

theorem breveE_quarter_trace :
    ShortDraftTrace.breveE
      ((((a : ℂ) + (b : ℂ) * omega3) / eisLam) / 4) =
      Complex.I ^ b := by
  have htrace := ShortDraftTrace.trace_div_lam omega3 omega3_sq
    ShortDraftTrace.omega_conj a b
  have hconj : ∀ z : ℂ, star (z / 4) = star z / 4 := by
    intro z
    simp
  change Complex.exp (2 * Real.pi * Complex.I *
    (((((a : ℂ) + (b : ℂ) * omega3) / eisLam) / 4) +
      star (((((a : ℂ) + (b : ℂ) * omega3) / eisLam) / 4)))) = _
  rw [hconj]
  have harg : 2 * Real.pi * Complex.I *
      (((((a : ℂ) + (b : ℂ) * omega3) / eisLam) / 4) +
        (star <| ((a : ℂ) + (b : ℂ) * omega3) / eisLam) / 4) =
      (b : ℂ) * (Real.pi / 2 * Complex.I) := by
    rw [← add_div, show ((a : ℂ) + (b : ℂ) * omega3) / eisLam +
      star (((a : ℂ) + (b : ℂ) * omega3) / eisLam) = (b : ℂ) by
      simpa only [eisLam, Complex.star_def] using htrace]
    ring
  rw [harg, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]

noncomputable def breveGaussianFourTerms : ℂ :=
  let c : ℂ := (a : ℂ) + (b : ℂ) * omega3
  (ShortDraftTrace.breveE (0 : ℂ) +
      ShortDraftTrace.breveE ((-c) / eisLam / 4) +
      ShortDraftTrace.breveE (-c * omega3 ^ 2 / eisLam / 4) +
      ShortDraftTrace.breveE (-c * (1 + omega3) ^ 2 / eisLam / 4)) / 2

theorem breveGaussianFourTerms_formula :
    breveGaussianFourTerms a b =
      (1 + Complex.I ^ (-b) + Complex.I ^ a + Complex.I ^ (b-a)) / 2 := by
  let c := (a : ℂ) + (b : ℂ) * omega3
  have hfirst : ShortDraftTrace.breveE ((-c) / eisLam / 4) =
      Complex.I ^ (-b) := by
    rw [show -c = ((-a : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * omega3 by
      dsimp [c]
      push_cast
      ring]
    exact breveE_quarter_trace (-a) <| -b
  have hsecond : ShortDraftTrace.breveE
      (-c * omega3 ^ 2 / eisLam / 4) = Complex.I ^ a := by
    rw [show -c * omega3 ^ 2 = ((a-b : ℤ) : ℂ) + (a : ℂ) * omega3 by
      dsimp [c]
      push_cast
      linear_combination -(a : ℂ) * omega3_sq -
        (b : ℂ) * (omega3 - 1) * omega3_sq]
    exact breveE_quarter_trace (a-b) a
  have hthird : ShortDraftTrace.breveE
      (-c * (1 + omega3) ^ 2 / eisLam / 4) =
      Complex.I ^ (b-a) := by
    have hc : -c * (1 + omega3) ^ 2 =
        (b : ℂ) + ((b-a : ℤ) : ℂ) * omega3 := by
      rw [show (1 + omega3) ^ 2 = omega3 by
        linear_combination omega3_sq]
      dsimp [c]
      push_cast
      linear_combination -(b : ℂ) * omega3_sq
    rw [hc]
    exact breveE_quarter_trace b <| b-a
  dsimp [breveGaussianFourTerms]
  rw [hfirst, hsecond, hthird]
  simp

end ActualEisensteinCubic

end OAI
