/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.Gluing.Coefficient
public import DOZZ.ShiftEquations.Strip.CoulombLimit

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal

/-! The inversion representative: a global representative of an inversion germ with prescribed
physical values. The inversion germ is an explicit input; this module does not assert its
construction. -/

/-- Reflection about a real point preserves globally codiscrete properties. -/
theorem codiscrete_reflect {p : ℂ → Prop}
    (hp : ∀ᶠ z in codiscrete ℂ, p z) (q : ℝ) :
    ∀ᶠ z in codiscrete ℂ, p (q - z) := by
  let e : ℂ ≃ₜ ℂ :=
    { toFun := fun z => q - z
      invFun := fun z => q - z
      left_inv := fun z => sub_sub_cancel _ _
      right_inv := fun z => sub_sub_cancel _ _
      continuous_toFun := continuous_const.sub continuous_id
      continuous_invFun := continuous_const.sub continuous_id }
  apply eventually_codiscrete_iff_forall_eventually_nhdsNE.mpr
  intro z
  have ht : Tendsto e (𝓝[≠] z) (𝓝[≠] (e z)) := by
    rw [Tendsto, e.map_punctured_nhds_eq]
  exact ht.eventually (eventually_codiscrete_iff_forall_eventually_nhdsNE.mp hp (e z))

/-- An inversion germ admits a global representative with prescribed physical values.
Outside the smaller strip both factors are one. The smaller strip also makes all
physical-value corrections globally codiscrete. -/
theorem exists_physical_inversion_representative
    (F : ℂ → ℂ) (v : ℝ → ℂ) (q H h lo hi : ℝ)
    (hh : 0 < h) (hhH : h < H)
    (hF : MeromorphicOn F (horizontalStrip H))
    (hinv : ∀ᶠ z in codiscreteWithin (horizontalStrip H),
      F z * F (q - z) = 1)
    (hphysical : ∀ᶠ z in codiscreteWithin (horizontalStrip H),
      z.im = 0 → lo < z.re → z.re < hi → F z = v z.re) :
    ∃ R : ℂ → ℂ, MeromorphicOn R (horizontalStrip h) ∧
      (∀ α : ℝ, lo < α → α < hi → R α = v α) ∧
      ∀ᶠ z in codiscrete ℂ, R z * R (q - z) = 1 := by
  classical
  have hclosure : closure (horizontalStrip h) ⊆ horizontalStrip H := by
    exact fun z hz => (closure_minimal
      (show horizontalStrip h ⊆ {z : ℂ | |z.im| ≤ h} from
        fun z hz => (show |z.im| < h from hz).le) (isClosed_le Complex.continuous_im.abs continuous_const) hz).trans_lt hhH
  let R₀ : ℂ → ℂ := fun z => if z ∈ horizontalStrip h then F z else 1
  let R : ℂ → ℂ := fun z =>
    if z.im = 0 ∧ lo < z.re ∧ z.re < hi then v z.re else R₀ z
  have hreal (z : ℂ) (hz : z.im = 0) : z ∈ horizontalStrip h := by
    simpa [horizontalStrip, mem_ofPred_eq, hz, abs_zero] using hh
  have heq : R₀ =ᶠ[codiscrete ℂ] R := by
    filter_upwards [(codiscreteWithin_restrict_closure
      (isOpen_horizontalStrip H) hclosure hphysical)] with z hz
    by_cases hi' : z.im = 0 ∧ lo < z.re ∧ z.re < hi
    · simp only [R, ite_eq_left hi', R₀, ite_eq_left (hreal z hi'.1)]
      exact hz (hreal z hi'.1) hi'.1 hi'.2.1 hi'.2.2
    · simp [R, ite_eq_right hi']
  refine ⟨R, MeromorphicOn.congr_codiscreteWithin ?_
    (heq.filter_mono ((codiscreteWithin_le_codiscrete_inf_principal _).trans inf_le_left))
    (isOpen_horizontalStrip h), ?_, ?_⟩
  · apply (show MeromorphicOn F (horizontalStrip h) from
      fun z hz => hF z (hz.trans hhH)).congr _ (isOpen_horizontalStrip h)
    intro z hz
    simp only [R₀, ite_eq_left hz]
  · intro α hlo hhi
    simp only [R, Complex.ofReal_im, Complex.ofReal_re, hlo, hhi,
      and_self, ite_true]
  · filter_upwards [(codiscreteWithin_restrict_closure
      (isOpen_horizontalStrip H) hclosure hinv), heq, codiscrete_reflect heq q] with z hz he he'
    rw [← he, ← he']
    have href : q - z ∈ horizontalStrip h ↔ z ∈ horizontalStrip h := by
      simp [horizontalStrip, mem_ofPred_eq, Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg]
    grind

/-! Inversion of a nonzero meromorphic three-point germ by applying gluing twice. This uses the
literal gluing equation in `DOZZ.structureConstant_reflected_shift_and_gluing`, hence needs no
independent dual seed. -/

/-- Nonzero physical values on a real interval rule out the identically zero germ,
even when the representative has arbitrary isolated point values. -/
theorem order_ne_top_of_real_nonzero
    (C : ℂ → ℂ) (lo hi x : ℝ) (hx : lo < x ∧ x < hi)
    (hreal : ∀ y : ℝ, lo < y → y < hi → C y ≠ 0) :
    meromorphicOrderAt C x ≠ ⊤ := by
  intro htop
  have hz := (tendsto_ofReal_nhdsNE x).eventually
    (meromorphicOrderAt_eq_top_iff.mp htop)
  have hI : ∀ᶠ y : ℝ in 𝓝[≠] x, y ∈ Ioo lo hi :=
    nhdsWithin_le_nhds (Ioo_mem_nhds hx.1 hx.2)
  obtain ⟨y, hyI, hyz⟩ := (hI.and hz).exists
  grind

/-- Applying the gluing equation of `DOZZ.structureConstant_reflected_shift_and_gluing` twice
cancels the three-point germ away from its discrete zeros. The resulting inversion identity is on
the entire strip. -/
theorem inversion_of_gluing
    (C R : ℂ → ℂ) (q H lo hi : ℝ) (hH : 0 < H) (hlohi : lo < hi)
    (hC : MeromorphicOn C (horizontalStrip H))
    (hreal : ∀ y : ℝ, lo < y → y < hi → C y ≠ 0)
    (hglue : ∀ᶠ z in codiscrete ℂ, C z = R z * C (q - z)) :
    ∀ᶠ z in codiscreteWithin (horizontalStrip H), R z * R (q - z) = 1 := by
  obtain ⟨x, hxlo, hxhi⟩ := exists_between hlohi
  have hle := (codiscreteWithin_le_codiscrete_inf_principal (horizontalStrip H)).trans
    inf_le_left
  filter_upwards [hglue.filter_mono hle,
    (codiscrete_reflect hglue q).filter_mono hle, (MeromorphicAt.MeromorphicOn.codiscreteWithin_setOfPred_ne_zero hC
      (fun z hz => hC.meromorphicOrderAt_ne_top_of_isPreconnected
        (isPreconnected_horizontalStrip H) (by
          simpa [horizontalStrip, mem_ofPred_eq, Complex.ofReal_im, abs_zero] using hH) hz (order_ne_top_of_real_nonzero C lo hi x ⟨hxlo, hxhi⟩ hreal)))] with z hz hzr hzn
  grind

/-! Nonvanishing of a physical three-point value for the cancellation in the gluing equation of
`DOZZ.structureConstant_reflected_shift_and_gluing`. Finite positive Coulomb moments and inverse
moments justify both positivity and the `toReal` totalization in the moment definition. -/

/-- Positivity of the full physical three-point constant, including the moment
normalization, for a positive zero-mode exponent. -/
theorem structureConstant_pos
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ a b c : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hμ : 0 < μ) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (ha : a < Q γ) (hb : b < Q γ) (hc : c < Q γ)
    (hs : 0 < sExp γ a b c) :
    0 < structureConstant P M γ μ a b c := by
  /- The unit-volume three-point value is positive when all charges are below `Q`
and the zero-mode exponent is positive. -/
  have unitVolume_pos_of_positive_sExp : 0 < unitVolumeStructureConstant P M γ a b c := by
    let _ : IsProbabilityMeasure P := hX.1
    let Z : Ω → ℝ≥0∞ := fun ω => coulombMass γ (M ω) ![a, b] ![0, 1] c
    have hZm : AEMeasurable Z P :=
      gmc_coulombMass_aemeasurable P X hX γ hγ hγ2 M hM _ _ _
    let T := min (4 / γ ^ 2)
      (min (2 / γ * (Q γ - a)) (min (2 / γ * (Q γ - b)) (2 / γ * (Q γ - c))))
    have hT : 0 < T := lt_min (by positivity)
      (lt_min (mul_pos (by positivity) (sub_pos.mpr ha))
        (lt_min (mul_pos (by positivity) (sub_pos.mpr hb))
          (mul_pos (by positivity) (sub_pos.mpr hc))))
    obtain ⟨t, ht, htT⟩ := exists_between hT
    have hz : Function.Injective (![0, 1] : Fin 2 → ℂ) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have htf : ∫⁻ ω, Z ω ^ t ∂P < ⊤ := by
      apply coulombMass_moment_lt_top_of_pos P X hX γ hγ hγ2 M hM
        ![0, 1] hz ![a, b] c t ht (htT.trans_le (min_le_left _ _))
      · intro k
        fin_cases k
        · exact htT.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        · exact htT.trans_le ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _)))
      · grind
    obtain ⟨K, hK, hKb⟩ := coulombMass_moment_uniform_nonpos P X hX γ hγ hγ2 M hM
      2 3 (by norm_num) (|a| + |b| + |c|) (-sExp γ a b c) (neg_nonpos.mpr hs.le)
    have hnf : ∫⁻ ω, Z ω ^ (-sExp γ a b c) ∂P < ⊤ := by
      apply lt_of_le_of_lt (hKb _ ![a, b] c _ ?_ ?_ ?_
        le_rfl (neg_nonpos.mpr hs.le)) hK
      · intro j
        fin_cases j <;> norm_num
      · intro j
        fin_cases j
        · change |a| ≤ _
          grind
        · change |b| ≤ _
          grind
      · bound
    have hnpos : ∀ᵐ ω ∂P, 0 < Z ω ^ (-sExp γ a b c) := by
      filter_upwards [(ae_pos_of_lintegral_rpow_neg_lt_top hZm hs hnf), (ae_lt_top_of_lintegral_rpow_lt_top hZm ht htf)] with ω hωp hωf
      exact ENNReal.rpow_pos hωp hωf.ne
    have hne : (∫⁻ ω, Z ω ^ (-sExp γ a b c) ∂P) ≠ 0 := by
      intro hzero
      obtain ⟨ω, hωp, hωz⟩ := (hnpos.and ((lintegral_eq_zero_iff' (hZm.pow_const _)).mp hzero)).exists
      exact hωp.ne' hωz
    unfold unitVolumeStructureConstant
    change 0 < 2 / γ * (∫⁻ ω, ENNReal.rpow (rho γ (M ω) a b c)
      (-sExp γ a b c) ∂P).toReal
    rw [rho_moment_eq_coulomb_moment P X hX γ hγ hγ2 M hM a b c]
    have he : (2 * Q γ - ((∑ k : Fin 2, (![a, b]) k) + c)) / γ =
        -sExp γ a b c := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sExp]
      ring
    exact he ▸ mul_pos (by positivity) (ENNReal.toReal_pos hne hnf.ne)
  rw [residue_structureConstant_eq_unitVolume]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hμ _) (Real.Gamma_pos_of_pos hs))
    (unitVolume_pos_of_positive_sExp)

/-! The inversion `DOZZ.reflectionR_inversion_meromorphic` from the literal conclusion of
`DOZZ.structureConstant_reflected_shift_and_gluing`. Double gluing gives inversion in the
meromorphic strip; the representative construction with exterior value one
(`exists_physical_inversion_representative`) gives the whole-plane representative with every
supplied-space physical value. -/

/-- The conclusion of `DOZZ.structureConstant_reflected_shift_and_gluing` alone implies
`DOZZ.reflectionR_inversion_meromorphic`: its gluing equation and physical three-point values supply
a nonzero germ, while its reflection germ supplies the physical values on the given probability
space. No dual crossing is assumed. -/
theorem reflectionR_inversion_meromorphic_of_reflected_shift_and_gluing
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hShiftGluing : ∀ η : ℝ, 0 < η ∧ Q γ - 2 * η > γ →
      ∀ α₂ α₃ : ℝ, Q γ - η < α₂ ∧ α₂ < Q γ →
        Q γ - η < α₃ ∧ α₃ < Q γ →
∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, 2 * η < α → α < Q γ →
                C (α : ℂ) =
                  (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ,
                C z = R z * C (2 * Q γ - z)) ∧
              (∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2))) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ R : ℂ → ℂ,
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              ∀ᶠ z in codiscrete ℂ, R z * R (2 * Q γ - z) = 1 := by
  have hhalf : γ / 2 < 2 / γ := (lt_div_iff₀ hγ).mpr (by nlinarith)
  have hγQ : γ < Q γ := by unfold Q; linarith
  obtain ⟨η, hηpos, hηlt⟩ := exists_between
    (div_pos (sub_pos.mpr hγQ) (show 0 < 4 by norm_num))
  let a := Q γ - η / 2
  have ha : Q γ - η < a ∧ a < Q γ := by dsimp [a]; constructor <;> linarith
  obtain ⟨B, Z, hSLP, hRD, H, hH, C, F, hC, hF, hCr, hFr, hglue, -⟩ :=
    hShiftGluing η ⟨hηpos, by linarith⟩ a a ha ha
  have hinv := inversion_of_gluing C F (2 * Q γ) H (2 * η) (Q γ)
    hH (by linarith) hC (by
      intro y hylo hyhi
      rw [hCr y hylo hyhi, Complex.ofReal_ne_zero]
      apply (structureConstant_pos P X M γ μ y a a hγ hγ2 hμ hX hM
        hyhi ha.2 ha.2 ?_).ne'
      apply div_pos _ hγ
      linarith) (by simpa using hglue)
  obtain ⟨R, hRm, hRr, hRi⟩ := exists_physical_inversion_representative F
    (fun α => (reflectionR P γ μ α (B α) Z : ℂ)) (2 * Q γ) H (H / 2)
    (γ / 2) (Q γ) (half_pos hH) (half_lt_self hH) hF hinv (by
      apply Eventually.of_forall
      intro z hzim hlo hhi
      have hzreal : z = z.re := by
        apply Complex.ext
        · rfl
        · assumption
      exact hzreal ▸ hFr z.re hlo hhi)
  refine ⟨B, Z, hSLP, hRD, H / 2, half_pos hH, R, hRm, hRr, ?_⟩
  simpa using hRi

end DOZZ.Proofs
