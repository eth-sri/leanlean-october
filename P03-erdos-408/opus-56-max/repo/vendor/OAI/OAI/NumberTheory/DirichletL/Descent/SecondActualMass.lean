module

public import OAI.NumberTheory.DirichletL.Descent.SecondTripleBounds

public section

namespace OAI.SevenEighths.InverseMoment

open InverseSecondFibers ActualEisensteinCubic FirstPassCubeLabels

open scoped Classical

open InverseInitialArithmetic (sourceIdeal)

open ConcreteTraceCRT (eisEmbedding)

noncomputable section

lemma nonzero_ideal_norm_one (I : Ideal Eis) (hI : I ≠ 0) : 1 ≤ (Ideal.absNorm I : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)

theorem actual_second_normalized_mass (K) (ε) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [DecidableEq ι] (p : ι → Eis)
      (_hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
      {Jo Jn : ℕ} (source : Finset (MarkedSecondSource ι Jo Jn)) (u v : Eisˣ)
      (Z ell R j t g theta eta : ℝ), 0 < Z →
      (∀ x ∈ source, x.quotient ≠ 0) →
      (∀ x ∈ source, x.second.divisor ⊆ x.second.sourceCommon) →
      (∀ x ∈ source, ‖eisEmbedding (primeProduct p x.cube.support x.cube.leftExponent)‖^2 ≤ Z^(ell+eta)) →
      (∀ x ∈ source, ‖eisEmbedding (primeProduct p x.cube.support x.cube.rightExponent)‖^2 ≤ Z^(ell+eta)) →
      (∀ x ∈ source, primeProductNorm p (cubeActiveSupport x.cube.support
        (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit) ≤ Z^(R+eta)) →
      (∀ x ∈ source, Z^(j-eta) ≤ ‖eisEmbedding (jLabel p x.cube.support
        (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit)‖^2) →
      (∀ x ∈ source, Ideal.absNorm x.quotient ≤ Z^(t+eta)) →
      (∀ x ∈ source, primeProductNorm p x.second.sourceCommon ≤ Z^(g+eta)) →
      (∀ x ∈ source, Z^(theta-eta) ≤ primeProductNorm p x.second.divisor) →
      Z^(-(ell+R/2-j+t+g-theta+11*eta/2)) *
        ∑ γ ∈ actualSecondTriples p u v source,tripleDivisorWeight K γ ≤
        C*Z^((ell+R/2-j+t+g-theta+11*eta/2)*ε) := by
  obtain ⟨C,hC,hb⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ (Γ : Finset OuterTriple) (B T R : ℝ), 0 < B → 0 < T → 0 < R → (∀ γ ∈ Γ, γ.q0 ≠ 0 ∧ γ.quotient ≠ 0 ∧ γ.residual ≠ 0) → (∀ γ ∈ Γ, (Ideal.absNorm γ.q0 : ℝ) ≤ B ∧ (Ideal.absNorm γ.quotient : ℝ) ≤ T ∧ (Ideal.absNorm γ.residual : ℝ) ≤ R) → (B*T*R)⁻¹ * ∑ γ ∈ Γ, tripleDivisorWeight K γ ≤ C*(B*T*R)^ε by
      obtain ⟨C,hC,hb⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ (Γ : Finset OuterTriple) (B T R : ℝ), 1 ≤ B → 1 ≤ T → 1 ≤ R → (∀ γ ∈ Γ, γ.q0 ≠ 0 ∧ γ.quotient ≠ 0 ∧ γ.residual ≠ 0) → (∀ γ ∈ Γ, (Ideal.absNorm γ.q0 : ℝ) ≤ B ∧ (Ideal.absNorm γ.quotient : ℝ) ≤ T ∧ (Ideal.absNorm γ.residual : ℝ) ≤ R) → (B*T*R)⁻¹ * ∑ γ ∈ Γ, tripleDivisorWeight K γ ≤ C*(B*T*R)^ε by
          obtain ⟨C,hC,hb⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ γ : OuterTriple, γ.q0 ≠ 0 → γ.quotient ≠ 0 → γ.residual ≠ 0 → tripleDivisorWeight K γ ≤ C*((Ideal.absNorm γ.q0 : ℝ)*Ideal.absNorm γ.quotient*Ideal.absNorm γ.residual)^ε by
              obtain ⟨Cq,hCq,hq⟩ := ideal_divisor_power_small (5+2*K) ε hε
              obtain ⟨Ct,hCt,ht⟩ := ideal_divisor_power_small (2*K) ε hε
              refine ⟨Cq*Ct*Ct, by positivity, ?_⟩
              intro γ hq0 ht0 hr0
              unfold tripleDivisorWeight
              calc
                _ ≤ Cq* Ideal.absNorm γ.q0 ^ε *
                    (Ct* Ideal.absNorm γ.quotient ^ε) *
                    (Ct* Ideal.absNorm γ.residual ^ε) := by
                  gcongr
                  · grind
                  · grind
                  grind
                _ = _ := by
                  rw [Real.mul_rpow (by positivity)
                    (by positivity), Real.mul_rpow (by positivity) (by positivity)]
                  ring
          refine ⟨128^3*C, by positivity, ?_⟩
          intro Γ B T R hB hT hR hz hn
          apply (mul_le_mul_of_nonneg_left (by
              calc
                _ ≤ _ := Finset.sum_le_sum (show ∀ γ ∈ Γ, tripleDivisorWeight K γ ≤ C*(B*T*R)^ε by
                    intro γ hγ
                    obtain ⟨hq,ht,hr⟩ := hz γ hγ
                    apply (hb γ hq ht hr).trans
                    gcongr
                    · grind
                    · grind
                    grind)
                _ = Γ.card*(C*(B*T*R)^ε) := by simp
                _ ≤ _ := mul_le_mul_of_nonneg_right (by
                    let f : OuterTriple → Ideal Eis × Ideal Eis × Ideal Eis := fun γ => (γ.q0,γ.quotient,γ.residual)
                    have hc := DescentFiberCost.fixed_triple_count (Γ.image f) B T R hB hT hR
                      (fun x hx => by obtain ⟨γ,hγ,rfl⟩ := Finset.mem_image.mp hx; exact hz γ hγ)
                      (fun x hx => by grind)
                    simpa only [Finset.card_image_of_injective _ (show Function.Injective f by
                        intro γ δ h
                        exact OuterTriple.ext (congrArg Prod.fst h)
                          (congrArg (fun z => z.2.1) h) (congrArg (fun z => z.2.2) h))] using hc) (by positivity)) (inv_nonneg.mpr (show 0 < B*T*R by positivity).le)).trans_eq
          field_simp
      refine ⟨C,hC,?_⟩
      intro Γ B T R hB hT hR hz hn
      rcases Γ.eq_empty_or_nonempty with he|⟨γ,hγ⟩
      · subst Γ
        simp only [Finset.sum_empty,mul_zero]
        positivity
      grind [nonzero_ideal_norm_one]
  refine ⟨C,hC,?_⟩
  intro ι _ p hp _ Jo Jn source u v Z ell R j t g theta eta hZ ht hE h1 h2 ha hJ hT hG hD
  have hm := hb _
    _ _ _
    (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hZ _) (Real.rpow_pos_of_pos hZ _) (show ∀ γ ∈ actualSecondTriples p u v source, γ.q0 ≠ 0 ∧ γ.quotient ≠ 0 ∧ γ.residual ≠ 0 by
        intro γ hγ
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hγ
        exact (actualSecondChild_nonzero p hp u v x (ht x hx)).2) (by
        intro γ hγ
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hγ
        refine ⟨actual_second_q0_power_bound p hp x u v Z ell R j eta hZ
          (h1 x hx) (h2 x hx) (ha x hx) (hJ x hx),hT x hx,?_⟩
        have hr := second_residual_norm_power_bound p hp _ _ (hE x hx) Z g theta eta hZ (hG x hx) (hD x hx)
        change (Ideal.absNorm (sourceIdeal p (x.second.sourceCommon\x.second.divisor)) : ℝ) ≤ _
        simpa only [sourceIdeal,←eisEmbedding_norm_sq_eq_absNorm_span,primeProductNorm] using hr)
  rwa [show Z^(ell+R/2-j+5*eta/2)*Z^(t+eta)*Z^(g-theta+2*eta) = Z^(ell+R/2-j+t+g-theta+11*eta/2) by
      rw [←Real.rpow_add hZ,←Real.rpow_add hZ]
      congr 1
      ring,←Real.rpow_mul hZ.le,←Real.rpow_neg hZ.le] at hm
