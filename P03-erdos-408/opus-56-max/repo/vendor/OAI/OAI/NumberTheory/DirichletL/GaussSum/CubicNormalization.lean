module

public import OAI.NumberTheory.DirichletL.Arithmetic.EisensteinEmbedding

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter Asymptotics MeasureTheory Real Finset Complex

open scoped FourierTransform SchwartzMap Classical

namespace ActualEisensteinCubic

open EisensteinEmbedding ConcreteTraceCRT

variable (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P)

noncomputable def breveGamma2 (p) (hP : P = Ideal.span {p})
    (hp : p ≠ 0)  :=
  gaussSum (canonicalSextic P hgood ^ 2)
    (hP.symm ▸ eisTraceModChar ShortDraftTrace.breveE
      ConcreteBreveE.breveE_period_coordinates p hp) /
      (‖eisEmbedding p‖ : ℂ)

theorem canonicalSextic_pow_two :
    canonicalSextic P hgood ^ 2 =
      (cubicChar P hgood).ringHomComp eisEmbedding := by
  change (sexticChar P hgood).ringHomComp eisEmbedding ^ 2 = _
  rw [MulChar.ringHomComp_pow, (sexticChar_powers P hgood).1]

end ActualEisensteinCubic

namespace ActualEisensteinCubic

theorem canonical_A5_nonexceptional (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (ψ : AddChar (O ⧸ P) ℂ) (j : ℕ)
    (hj0 : j ≠ 0) (hj6 : j < 6) (hj4 : j ≠ 4)
    (σ : (O ⧸ P)ˣ) (ε x : O ⧸ P) :
    let χ := canonicalSextic P hgood
    (Nat.card (O ⧸ P) : ℂ)⁻¹ *
      ∑ h : (O ⧸ P)ˣ,
        (∑ t : O ⧸ P, (χ ^ j) t * ψ (-(h * t))) *
          (χ⁻¹ ^ 2) (σ * h) *
          ψ (ε * x * ((h⁻¹ : (O ⧸ P)ˣ) : O ⧸ P)) =
      (χ⁻¹ ^ 2) σ *
      ((Nat.card (O ⧸ P) : ℂ)⁻¹ *
        gaussSum (χ ^ j) (ψ.mulShift (-1)) *
        gaussSum (χ ^ (j + 2)) ψ * (χ ^ (j + 2))⁻¹ ε) *
      (χ ^ (j + 2))⁻¹ x := by
  let : Field (O ⧸ P) := Ideal.Quotient.field P
  let : Fintype (O ⧸ P) := Fintype.ofFinite _
  let χ := canonicalSextic P hgood
  dsimp
  rw [Nat.card_eq_fintype_card]
  classical
  rw [show ∑ h : (Eis ⧸ P)ˣ, (∑ t : Eis ⧸ P, (χ ^ j) t * ψ _) * (χ⁻¹ ^ 2) (σ * h) * ψ _ = (χ⁻¹ ^ 2) σ * gaussSum (χ ^ j) (ψ.mulShift (-1)) * ∑ h : (Eis ⧸ P)ˣ, ((χ ^ j)⁻¹ * χ⁻¹ ^ 2) h * ψ _ by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [OAI.ShortDraftLocal.nontrivial_fourier_coefficient (χ ^ j) ψ (canonicalSextic_pow_ne_one P hgood hchar hj0 hj6) h, map_mul]
      simp only [MulChar.mul_apply]
      ring, show ∑ h : (Eis ⧸ P)ˣ, ((χ ^ j)⁻¹ * χ⁻¹ ^ 2) h * ψ (ε * x * ((h⁻¹ : (Eis ⧸ P)ˣ) : Eis ⧸ P)) = gaussSum (χ ^ (j + 2)) (ψ.mulShift (ε * x)) by
          classical
          calc
            _ =
                ∑ y : (Eis ⧸ P)ˣ, ((χ ^ j)⁻¹ * χ⁻¹ ^ 2) y⁻¹ *
                  ψ (ε * x * y) := by
                    apply Fintype.sum_equiv (Equiv.inv (Eis ⧸ P)ˣ)
                    intro y
                    simp
            _ = ∑ y : (Eis ⧸ P)ˣ, (χ ^ (j + 2)) y * ψ (ε * x * y) := by
              congr 1
              funext y
              congr 1
              rw [← show ((χ ^ j)⁻¹ * χ⁻¹ ^ 2)⁻¹ = χ ^ (j + 2) by group, MulChar.inv_apply']
            _ = gaussSum (χ ^ (j + 2)) (ψ.mulShift (ε * x)) := by
              rw [OAI.ShortDraftLocal.gaussSum_eq_units_sum]
              simp,
    OAI.ShortDraftLocal.gaussSum_mulShift_any (χ ^ (j + 2)) ψ (by
          rcases show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5 by omega with rfl | rfl | rfl | rfl
          · exact canonicalSextic_pow_ne_one P hgood hchar
              (by decide) (by decide)
          · exact canonicalSextic_pow_ne_one P hgood hchar
              (by decide) (by decide)
          · exact canonicalSextic_pow_ne_one P hgood hchar
              (by decide) (by decide)
          · have hχ1 : χ ≠ 1 := by
              simpa  using canonicalSextic_pow_ne_one P hgood hchar
                (by decide : (1:ℕ) ≠ 0) (by decide : (1:ℕ) < 6)
            have hχ7 : χ ^ (5 + 2) = χ := by
              calc
                _ = χ ^ (6 + 1) := by congr 1
                _ = χ ^ 6 * χ := by rw [pow_add, pow_one]
                _ = χ := by rw [canonicalSextic_pow_six P hgood, one_mul]
            grind) (ε * x), map_mul]
  ring

end ActualEisensteinCubic

namespace AnalyticBridge

theorem schwartz_fourier_one_plus_integrable
    (g : 𝓢(ℝ, ℂ)) (J) :
    Integrable (fun t : ℝ =>
      (1 + ‖t‖) ^ J * ‖(𝓕 g) t‖) volume := by
  let b := 𝓕 g
  have hIJ : Integrable
      (fun t => ‖t‖ ^ J * ‖b t‖) volume :=
    b.integrable_pow_mul volume J
  have hpoint (t : ℝ) :
      (1 + ‖t‖) ^ J * ‖b t‖ ≤
        2 ^ J * (‖b t‖ + ‖t‖ ^ J * ‖b t‖) := by
    have htwo : 2 ^ (J - 1) ≤ (2 : ℝ) ^ J :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le J 1)
    calc
      (1 + ‖t‖) ^ J * ‖b t‖ ≤
          (2 : ℝ) ^ (J - 1) * (1 ^ J + ‖t‖ ^ J) * ‖b t‖ :=
        mul_le_mul_of_nonneg_right (add_pow_le (show (0 : ℝ) ≤ 1 by norm_num)
              (norm_nonneg t) J) (norm_nonneg _)
      _ ≤ (2 : ℝ) ^ J * (1 ^ J + ‖t‖ ^ J) * ‖b t‖ := by
        gcongr
      _ = (2 : ℝ) ^ J * (‖b t‖ + ‖t‖ ^ J * ‖b t‖) := by
        simp; ring
  exact (show Integrable (fun t => (2 : ℝ) ^ J * (‖b t‖ + ‖t‖ ^ J * ‖b t‖)) volume by fun_prop).mono_nonneg (show Continuous (fun t => (1 + ‖t‖) ^ J * ‖b t‖) by fun_prop).aestronglyMeasurable
    (Filter.Eventually.of_forall (by intro t; positivity))
    (Filter.Eventually.of_forall hpoint)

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
  left_inv := by grind
  right_inv := by grind

variable (χ : MulChar F ℂ)

theorem jacobi_quadratic
    (hchar : ringChar F ≠ 2) (hχ : χ ≠ 1) :
    jacobiSum χ ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) =
      χ 4 * jacobiSum χ χ := by
  classical
  let q : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  calc
    _ = _ := (show ∑ t : F, χ _ = jacobiSum χ q by
        rw [show ∑ t : F, χ (1 - t ^ 2) = ∑ y : F, ((quadraticChar F y : ℂ) + 1) * χ (1 - y) by
            classical
            rw [show ∑ t : F, χ (1 - t ^ 2) = ∑ y : F, (#{t : F | t ^ 2 = y}.toFinset : ℂ) * χ (1 - y) by
                rw [← Finset.sum_fiberwise (s := Finset.univ)
                  (g := fun t => t ^ 2) (f := fun t => χ _)]
                apply Finset.sum_congr rfl
                intro y _
                rw [Finset.sum_congr rfl (fun t ht => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                  rw [ht])]
                simp]
            apply Finset.sum_congr rfl
            intro y _
            congr 1
            exact_mod_cast quadraticChar_card_sqrts hchar y]
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib]
        simp only [one_mul, show ∑ y : F, χ (1 - y) = 0 by
            change ∑ y : F, χ _ = 0
            exact (Equiv.sum_comp (oneSub (F := F)) χ).trans (MulChar.sum_eq_zero_of_ne_one hχ), add_zero]
        exact jacobiSum_comm q χ).symm.trans (show ∑ t : F, χ _ = ∑ x : F, χ (4 * x * (1 - x)) by
        convert (Equiv.sum_comp (affineDouble (F := F) hchar)
              (fun t => χ (1 - t ^ 2))).symm using 1
        · apply Finset.sum_congr rfl
          intro x _
          congr 1
          change 4 * x * (1 - x) = 1 - (2 * x - 1) ^ 2
          ring)
    _ = _ := by
      rw [jacobiSum, Finset.mul_sum]
      grind

variable (ψ : AddChar F ℂ) (hchar : ringChar F ≠ 2) (hψ : ψ.IsPrimitive) (hχ1 : χ ≠ 1) (hχ2 : χ ^ 2 ≠ 1) (hχ4 : χ ^ 4 ≠ 1) (hχ3 : χ ^ 3 = (quadraticChar F).ringHomComp (Int.castRingHom ℂ)) (hχ6 : χ ^ 6 = 1)
include hchar hψ hχ1 hχ2 hχ4 hχ3 hχ6

theorem gauss_sextic_relation :
    χ 4 * gaussSum χ ψ * Fintype.card F =
      gaussSum (χ ^ 3) ψ * gaussSum (χ ^ 2) ψ ^ 2 := by

  let g1 := gaussSum χ ψ
  let g2 := gaussSum (χ ^ 2) ψ
  let g3 := gaussSum (χ ^ 3) ψ
  let g4 := gaussSum (χ ^ 4) ψ
  let J11 := jacobiSum χ χ
  let J13 := jacobiSum χ (χ ^ 3)
  have hprod2 : χ * χ = χ ^ 2 := (pow_two χ).symm
  have hprod4 : χ * χ ^ 3 = χ ^ 4 := by group
  have hJ12 : g2 * J11 = g1 * g1 := by
    have h := jacobiSum_mul_nontrivial (by grind) ψ
      (χ := χ) (φ := χ)
    grind
  have hJ13 : g4 * J13 = g1 * g3 := by
    have h := jacobiSum_mul_nontrivial (by grind) ψ
      (χ := χ) (φ := χ ^ 3)
    grind
  have hJquad : J13 = χ 4 * J11 := by
    grind [jacobi_quadratic]
  have hg1ne : g1 ≠ 0 := by
    apply gaussSum_ne_zero_of_nontrivial
    · exact_mod_cast Fintype.card_pos.ne'
    · exact hχ1
    · exact hψ
  have h4inv : χ ^ 4 = (χ ^ 2)⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    calc
      _ = _ := by group
      _ = 1 := hχ6
  have h4minus : (χ ^ 4) (-1 : F) = 1 := by
    rw [χ.pow_apply' (by decide), ← map_pow,
      show (-1 : F) ^ 4 = 1 by ring, map_one]
  have hG4inv : gaussSum (χ ^ 4) ψ⁻¹ = g4 := by
    have h := mul_gaussSum_inv_eq_gaussSum (χ ^ 4) ψ
    grind
  have hG24 : g2 * g4 = Fintype.card F := by
    have h := gaussSum_mul_gaussSum_eq_card hχ2 hψ
    grind
  grind

theorem normalized_gauss_sextic_relation
    (s : ℂ) (hs : s ^ 2 = (Fintype.card F : ℂ)) (hs0 : s ≠ 0) :
    χ (4 : F) * (gaussSum χ ψ / s) * (gaussSum (χ ^ 2) ψ / s) =
      gaussSum (χ ^ 3) ψ / s * (gaussSum (χ ^ 2) ψ / s) ^ 3 := by
  grind [gauss_sextic_relation]
