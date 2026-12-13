/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.FourPoint.Dual.WilliamsCutLimit
public import DOZZ.FourPoint.Reflected.SourceInnerAsymptotic

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Independent copies on distinct source spaces preserve the exterior past mark. -/

/-- Independent source copies push forward to the product of their actual marginal laws. -/
theorem dual_independent_copy_map_law
    {Ω Λ α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace α] [MeasurableSpace β]
    (Q : Measure Λ) (P : Measure Ω) [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (F : Λ → α) (G : Ω → β)
    (hF : AEMeasurable F Q) (hG : AEMeasurable G P) :
    (Q.prod P).map (fun ω : Λ × Ω => (F ω.1, G ω.2)) = (Q.map F).prod (P.map G) := by
  have he : (fun ω : Λ × Ω => (F ω.1, G ω.2)) =ᵐ[Q.prod P]
      Prod.map (hF.mk F) (hG.mk G) := by
    filter_upwards [(measurePreserving_fst.quasiMeasurePreserving.ae hF.ae_eq_mk), (measurePreserving_snd.quasiMeasurePreserving.ae hG.ae_eq_mk)] with ω hω hω'
    exact Prod.ext hω hω'
  rw [Measure.map_congr he, ← Measure.map_prod_map Q P hF.measurable_mk hG.measurable_mk,
    ← Measure.map_congr hF.ae_eq_mk, ← Measure.map_congr hG.ae_eq_mk]

/-! Transport an independent inner input while retaining the entire exterior radial mark. -/

/-! Align the inner/outer independent-copy ordering with the source full-path carrier. -/

/-- The independent radial-law/inner/outer model equals the source radial/outer/inner
model. Tonelli and product symmetry apply before converting either expectation to real. -/
theorem dual_radial_copy_lintegral_regroup
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → α) (hA : AEMeasurable A P)
    (F : α × (Ω × Ω) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ v, F v ∂(P.map A).prod (P.prod P)) =
      ∫⁻ v : (Ω × Ω) × Ω, F (A v.1.1,(v.2,v.1.2)) ∂(P.prod P).prod P := by
  let G : Ω × (Ω × Ω) → ℝ≥0∞ := fun v => F (A v.1,(v.2.2,v.2.1))
  have hG : AEMeasurable G (P.prod (P.prod P)) := hF.comp_aemeasurable
    (hA.comp_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.comp measurable_snd)).aemeasurable)
  have he := (measurePreserving_prodAssoc P P P).lintegral_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding G
  change (∫⁻ v : (Ω × Ω) × Ω, F (A v.1.1,(v.2,v.1.2)) ∂(P.prod P).prod P) =
    _ at he
  rw [he, lintegral_prod _ hG, lintegral_prod _ hF.aemeasurable,
    lintegral_map' hF.lintegral_prod_right'.aemeasurable hA]
  apply lintegral_congr
  intro ω
  exact (lintegral_prod_swap (fun v => F (A ω,v))).symm

/-! Signed expectations under the joint source Williams law. -/

/-- The translated restarted polar mass is measurable, including extended values. -/
theorem dual_translated_polar_mass_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → BrownianPath)
    (hD : AEMeasurable D P) (γ ν : ℝ) (Z : Ω → Measure ℝ)
    (hZ : IsLateralGMCOf P γ Z) (hDZ : IndepFun D Z P) (T : ℝ≥0) :
    AEMeasurable (fun ω => ∫⁻ t,
      (if 0 < t then ENNReal.ofReal (Real.exp (γ*(D ω.1 (Real.toNNReal t)-ν*t))) else 0)
        ∂(Z ω.2).map (·-(T : ℝ))) (P.prod P) := by
  let _ : IsProbabilityMeasure P := hZ.2.2.1
  let ZT := fun ω => (Z ω).map (fun s => s-(T : ℝ))
  have ht := lateralGMC_random_translation P γ Z hZ D hD hDZ
    (fun _ => -(T : ℝ)) measurable_const
  have hZT : AEMeasurable ZT P := by measurability
  have hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, ZT ω (Icc a b) < ⊤ := by
    filter_upwards [hZ.2.2.2.2.1] with ω hω a b
    have he : (·-(T : ℝ)) ⁻¹' Icc a b = Icc (a+T) (b+T) := by
      ext s
      simp only [mem_preimage, mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add]
    simp [ZT, Measure.map_apply (show Measurable (fun s : ℝ => s-(T : ℝ)) from
          measurable_id.sub_const _) measurableSet_Icc,
      he]
    exact hω _ _
  apply ((reflected_measurable_inwardPolarMassCode γ ν).comp_aemeasurable (hD.comp_fst.prodMk hZT.comp_snd)).congr
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hfin] with ω hω
  exact reflected_inwardPolarMassCode_eq γ ν _ _ hω

/-- A measurable signed expectation is transported by the joint law, with both source
and reference observables explicitly measurable. -/
theorem dual_copied_joint_law_integral
    {Ω Λ ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace ζ]
    (P : Measure Ω) (R : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (Y : Ω → ζ) (hY : AEMeasurable Y P) (V : Ω × Ω → ℝ≥0∞)
    (hV : AEMeasurable V (P.prod P)) (J : Λ → ℝ≥0∞) (hJ : AEMeasurable J R)
    (hLaw : (P.prod P).map (fun ω => (Y ω.1,V ω)) = (P.map Y).prod (R.map J))
    (G : ζ × ℝ≥0∞ → ℝ) (hG : Measurable G) :
    (∫ ω : Ω × Ω, G (Y ω.1,V ω) ∂P.prod P) =
      ∫ ω : Ω × Λ, G (Y ω.1,J ω.2) ∂P.prod R := by
  rw [← dual_independent_copy_map_law P R Y J hY hJ] at hLaw
  rw [← integral_map (hY.comp_fst.prodMk hV) hG.aestronglyMeasurable,
    ← integral_map (hY.comp_fst.prodMk hJ.comp_snd) hG.aestronglyMeasurable, hLaw]

/-! Transfer genuine retained inverse integrability through the full radial-path joint law. -/

/-- The copied exterior inherits positive real mass and its integrable inverse power
from the actual source exterior, with exact expectation equality. -/
theorem dual_joint_law_outer_inverse_data
    {Ω Λ α : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace α]
    (P : Measure Ω) (R : Measure Λ) (A : Ω → α) (A' : Λ → α)
    (O : Ω → ℝ≥0∞) (O' : Λ → ℝ≥0∞)
    (hA : AEMeasurable A P) (hA' : AEMeasurable A' R)
    (hO : AEMeasurable O P) (hO' : AEMeasurable O' R)
    (hlaw : P.map (fun ω => (A ω,O ω)) = R.map (fun ω => (A' ω,O' ω)))
    (p : ℝ) (hpos : ∀ᵐ ω ∂P, 0 < (O ω).toReal)
    (hInv : Integrable (fun ω => (O ω).toReal^(-p)) P) :
    (∀ᵐ ω ∂R, 0 < (O' ω).toReal) ∧
    Integrable (fun ω => (O' ω).toReal^(-p)) R ∧
    (∫ ω, (O ω).toReal^(-p) ∂P) = ∫ ω, (O' ω).toReal^(-p) ∂R := by
  have hpair := hA.prodMk hO
  have hpair' := hA'.prodMk hO'
  have hs : MeasurableSet {v : α × ℝ≥0∞ | 0 < v.2.toReal} :=
    measurableSet_lt measurable_const measurable_snd.ennreal_toReal
  have hp := (ae_map_iff hpair hs).mpr hpos
  rw [hlaw] at hp
  let H : α × ℝ≥0∞ → ℝ := (·.2.toReal^(-p))
  have hHm : Measurable H := measurable_snd.ennreal_toReal.pow_const _
  have hi :=
    (integrable_map_measure hHm.aestronglyMeasurable hpair).mpr hInv
  rw [hlaw] at hi
  refine ⟨(ae_map_iff hpair' hs).mp hp, (integrable_map_measure hHm.aestronglyMeasurable hpair').mp hi, ?_⟩
  rw [← integral_map hpair hHm.aestronglyMeasurable,
    ← integral_map hpair' hHm.aestronglyMeasurable, hlaw]

/-! The literal copied inverse expectation in source radial/outer/inner coordinates. -/

/-- Reorder the actual independently reinserted kernel masses before converting their
inverse expectation to real. All parameterized masses are measurable on the lateral carrier. -/
theorem dual_copied_inverse_moment_triple
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Xc : Ω → ℂ → ℝ → ℝ) (hA : AEMeasurable (originRadialPath Xc) P)
    (N : Ω → Measure ℂ) (hN : Measurable N)
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (γ α₁ α₂ α₃ p s r : ℝ) (z : ℂ) :
    dualCopiedSeparatedInverseMoment P Xc N γ α₁ α₂ α₃ p z s r =
      ∫⁻ v : (Ω × Ω) × Ω,
        ((∫⁻ x in reflected_innerRegion s,
          ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
            ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc v.1.1) x) ∂N v.2)+
         (∫⁻ x in reflected_outerRegion r,
          ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
            ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc v.1.1) x) ∂N v.1.2))^(-p)
          ∂(P.prod P).prod P := by
  let J := fun U a ω => ∫⁻ x in U,
    ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
      ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω
  have hm (U : Set ℂ) (hU : IsOpen U) (hU0 : U ⊆ ({0})ᶜ) :
      Measurable (fun v : TwoSidedPath × Ω => J U v.1 v.2) :=
    reflected_chart_parameter_mass_measurable U hU N hN
      (fun ω K hK hKU => hfin ω K hK (hKU.trans hU0))
      (fun v : TwoSidedPath × ℂ => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z v.2)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ v.1 v.2))
      (((dual_kernel_measurable γ α₁ α₂ α₃ z).comp measurable_snd).ennreal_ofReal.mul
        (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal)
  have hi : Measurable (fun v : TwoSidedPath × Ω => J (reflected_innerRegion s) v.1 v.2) := by
    apply hm _ ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
    intro x hx hx0
    have he : x = 0 := mem_singleton_iff.mp hx0
    have hxpos : 0 < ‖x‖ := hx.1
    simp only [he, norm_zero, lt_self_iff_false] at hxpos
  have ho : Measurable (fun v : TwoSidedPath × Ω => J (reflected_outerRegion r) v.1 v.2) := by
    apply hm _ ((isOpen_lt continuous_const continuous_norm).inter
      (Set.toFinite ({0,1})).isClosed.isOpen_compl)
    intro x hx hx0
    exact hx.2 (by simp [mem_singleton_iff.mp hx0])
  let F : TwoSidedPath × (Ω × Ω) → ℝ≥0∞ := fun v =>
    (J (reflected_innerRegion s) v.1 v.2.1+J (reflected_outerRegion r) v.1 v.2.2)^(-p)
  exact dual_radial_copy_lintegral_regroup P (originRadialPath Xc) hA F (((hi.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
    (ho.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).pow_const (-p))

/-! Finiteness transfers through the joint Williams law, with the source witness retained. -/

/-- The random maximum/cut Williams mass is finite on the supplied reflection witness. -/
theorem dual_williams_cut_mass_finite_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (γ α : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (hα : α < Q γ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α B Z) :
    ∀ᵐ q : ℝ × Ω ∂(brownianMaximumReferenceLaw (Q γ-α)).prod P,
      ENNReal.ofReal (Real.exp (γ*q.1))*twoSidedReflectionCutMass γ q.1 B Z q.2 ≠ ⊤ := by
  let _ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα)
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae
    (reflected_reflection_mass_positive_finite_ae P γ α B Z hγ hγ₂ hα hData)] with q hq
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top hq.2.ne (twoSidedReflectionCutMass_le_mass γ _ B Z _))

/-- Finiteness of the reference inner mass transfers to the actual copied polar integral
through its joint exterior law. -/
theorem dual_copied_joint_law_finite
    {Ω Λ ζ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace ζ]
    (P : Measure Ω) (R : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (Y : Ω → ζ) (hY : AEMeasurable Y P) (V : Ω × Ω → ℝ≥0∞)
    (hV : AEMeasurable V (P.prod P)) (J : Λ → ℝ≥0∞) (hJ : AEMeasurable J R)
    (hLaw : (P.prod P).map (fun ω => (Y ω.1,V ω)) = (P.map Y).prod (R.map J))
    (hfinite : ∀ᵐ ω ∂R, J ω ≠ ⊤) : ∀ᵐ ω ∂P.prod P, V ω ≠ ⊤ := by
  have hset : MeasurableSet {v : ζ × ℝ≥0∞ | v.2 ≠ ⊤} :=
    (measurable_snd (measurableSet_singleton ⊤)).compl
  have hm := (ae_map_iff (hY.comp_fst.prodMk hJ.comp_snd) hset).mpr (measurePreserving_snd.quasiMeasurePreserving.ae hfinite)
  rw [dual_independent_copy_map_law P R Y J hY hJ, ← hLaw] at hm
  exact (ae_map_iff (hY.comp_fst.prodMk hV) hset).mp hm

/-! The full radial-path/exterior law transports the actual independent restarted polar mass. -/

/-- Transport a restarted polar increment with its full radial path and exterior mass.
Local finiteness discharges the measurable polar-code identification on both source spaces. -/
theorem dual_path_outer_polar_integral_transport
    {Ω Λ Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Ξ]
    (P : Measure Ω) (R : Measure Λ) (S : Measure Ξ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (A : Ω → TwoSidedPath) (A' : Λ → TwoSidedPath)
    (O : Ω → ℝ≥0∞) (O' : Λ → ℝ≥0∞) (Z : Ξ → Measure ℝ)
    (hA : AEMeasurable A P) (hA' : AEMeasurable A' R)
    (hO : AEMeasurable O P) (hO' : AEMeasurable O' R)
    (hZ : AEMeasurable Z S) (hfin : ∀ᵐ ω ∂S, ∀ a b : ℝ, Z ω (Icc a b) < ⊤)
    (hlaw : P.map (fun ω => (A ω,O ω)) = R.map (fun ω => (A' ω,O' ω)))
    (γ ν h p : ℝ) (z : ℂ) (T : ℝ≥0) :
    (∫ ω : Ω × Ξ,
      ((O ω.1).toReal + dualPathRadialScale γ ν h z (A ω.1)*
        (∫⁻ t, (if 0 < t then ENNReal.ofReal (Real.exp (γ*
          (brownianShiftPath T (radialPositiveHalf (A ω.1)) (Real.toNNReal t)-ν*t))) else 0)
          ∂Z ω.2).toReal)^(-p)-(O ω.1).toReal^(-p) ∂P.prod S) =
    ∫ ω : Λ × Ξ,
      ((O' ω.1).toReal + dualPathRadialScale γ ν h z (A' ω.1)*
        (∫⁻ t, (if 0 < t then ENNReal.ofReal (Real.exp (γ*
          (brownianShiftPath T (radialPositiveHalf (A' ω.1)) (Real.toNNReal t)-ν*t))) else 0)
          ∂Z ω.2).toReal)^(-p)-(O' ω.1).toReal^(-p) ∂R.prod S := by
  /- Equality of the full exterior/path laws remains valid after adding an independent
inner carrier and applying any measurable signed observable. -/
  have dual_joint_law_independent_inner_integral (F : Ω → (TwoSidedPath × ℝ≥0∞))
      (G : Λ → (TwoSidedPath × ℝ≥0∞)) (Z : Ξ → (Measure ℝ)) (hF : AEMeasurable F P)
      (hG : AEMeasurable G R) (hZ : AEMeasurable Z S) (hlaw : P.map F = R.map G)
      (H : (TwoSidedPath × ℝ≥0∞) × (Measure ℝ) → ℝ) (hH : Measurable H) :
      (∫ ω : Ω × Ξ, H (F ω.1,Z ω.2) ∂P.prod S) =
        ∫ ω : Λ × Ξ, H (G ω.1,Z ω.2) ∂R.prod S := by
    rw [← integral_map (hF.comp_fst.prodMk hZ.comp_snd) hH.aestronglyMeasurable,
      ← integral_map (hG.comp_fst.prodMk hZ.comp_snd) hH.aestronglyMeasurable,
      dual_independent_copy_map_law P S F Z hF hZ,
      dual_independent_copy_map_law R S G Z hG hZ, hlaw]
  let D : TwoSidedPath → BrownianPath := fun a => brownianShiftPath T (radialPositiveHalf a)
  have hD : Measurable D := continuous_brownianShiftPath.measurable.comp
    (measurable_const.prodMk continuous_radialPositiveHalf.measurable)
  let H : (TwoSidedPath × ℝ≥0∞) × Measure ℝ → ℝ := fun v =>
    (v.1.2.toReal + dualPathRadialScale γ ν h z v.1.1*
      (reflectedInwardPolarMassCode γ ν (D v.1.1,v.2)).toReal)^(-p)-v.1.2.toReal^(-p)
  have he := dual_joint_law_independent_inner_integral
    (fun ω => (A ω,O ω)) (fun ω => (A' ω,O' ω)) Z
    (hA.prodMk hO) (hA'.prodMk hO') hZ hlaw H ((((measurable_snd.comp measurable_fst).ennreal_toReal.add
      (((dual_path_radial_scale_measurable γ ν h z).comp
        (measurable_fst.comp measurable_fst)).mul ((reflected_measurable_inwardPolarMassCode γ ν).comp
        ((hD.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).ennreal_toReal)).pow_const (-p)).sub
        ((measurable_snd.comp measurable_fst).ennreal_toReal.pow_const _))
  have hidP : (∫ ω : Ω × Ξ, H ((A ω.1,O ω.1),Z ω.2) ∂P.prod S) =
      ∫ ω : Ω × Ξ,
        ((O ω.1).toReal + dualPathRadialScale γ ν h z (A ω.1)*
          (∫⁻ t, (if 0 < t then ENNReal.ofReal (Real.exp (γ*
            (brownianShiftPath T (radialPositiveHalf (A ω.1)) (Real.toNNReal t)-ν*t))) else 0)
            ∂Z ω.2).toReal)^(-p)-(O ω.1).toReal^(-p) ∂P.prod S := by
    apply integral_congr_ae
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hfin] with ω hω
    dsimp only [H]
    rw [reflected_inwardPolarMassCode_eq γ ν (D (A ω.1)) (Z ω.2) hω]
  rw [hidP] at he
  convert he using 1
  symm
  apply integral_congr_ae
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hfin] with ω hω
  dsimp only [H]
  rw [reflected_inwardPolarMassCode_eq γ ν (D (A' ω.1)) (Z ω.2) hω]

/-- Finiteness of the actual polar mass transfers under the full-path/exterior law,
using the locally finite measurable polar code before taking real values. -/
theorem dual_path_outer_polar_finite_transport
    {Ω Λ Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Ξ]
    (P : Measure Ω) (R : Measure Λ) (S : Measure Ξ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (A : Ω → TwoSidedPath) (A' : Λ → TwoSidedPath)
    (O : Ω → ℝ≥0∞) (O' : Λ → ℝ≥0∞) (Z : Ξ → Measure ℝ)
    (hA : AEMeasurable A P) (hA' : AEMeasurable A' R)
    (hO : AEMeasurable O P) (hO' : AEMeasurable O' R)
    (hZ : AEMeasurable Z S) (hfin : ∀ᵐ ω ∂S, ∀ a b : ℝ, Z ω (Icc a b) < ⊤)
    (hlaw : P.map (fun ω => (A ω,O ω)) = R.map (fun ω => (A' ω,O' ω)))
    (γ ν : ℝ) (T : ℝ≥0) :
    (∀ᵐ ω : Ω × Ξ ∂P.prod S, (∫⁻ t,
      (if 0 < t then ENNReal.ofReal (Real.exp (γ*
        (brownianShiftPath T (radialPositiveHalf (A ω.1)) (Real.toNNReal t)-ν*t))) else 0)
        ∂Z ω.2) ≠ ⊤) ↔
    ∀ᵐ ω : Λ × Ξ ∂R.prod S, (∫⁻ t,
      (if 0 < t then ENNReal.ofReal (Real.exp (γ*
        (brownianShiftPath T (radialPositiveHalf (A' ω.1)) (Real.toNNReal t)-ν*t))) else 0)
        ∂Z ω.2) ≠ ⊤ := by
  /- Almost-sure properties also survive addition of an independent inner carrier.
This transports finiteness before any real-valued mass conversion. -/
  have dual_joint_law_independent_inner_ae (F : Ω → (TwoSidedPath × ℝ≥0∞))
      (G : Λ → (TwoSidedPath × ℝ≥0∞)) (Z : Ξ → (Measure ℝ)) (hF : AEMeasurable F P)
      (hG : AEMeasurable G R) (hZ : AEMeasurable Z S) (hlaw : P.map F = R.map G)
      (E : (TwoSidedPath × ℝ≥0∞) × (Measure ℝ) → Prop) (hE : MeasurableSet {v | E v}) :
      (∀ᵐ ω : Ω × Ξ ∂P.prod S, E (F ω.1,Z ω.2)) ↔
        ∀ᵐ ω : Λ × Ξ ∂R.prod S, E (G ω.1,Z ω.2) := by
    rw [← ae_map_iff (hF.comp_fst.prodMk hZ.comp_snd) hE, ← ae_map_iff (hG.comp_fst.prodMk hZ.comp_snd) hE,
      dual_independent_copy_map_law P S F Z hF hZ,
      dual_independent_copy_map_law R S G Z hG hZ, hlaw]
  let D : TwoSidedPath → BrownianPath := fun a => brownianShiftPath T (radialPositiveHalf a)
  let K : (TwoSidedPath × ℝ≥0∞) × Measure ℝ → ℝ≥0∞ := fun v =>
    reflectedInwardPolarMassCode γ ν (D v.1.1,v.2)
  have he := dual_joint_law_independent_inner_ae
    (fun ω => (A ω,O ω)) (fun ω => (A' ω,O' ω)) Z
    (hA.prodMk hO) (hA'.prodMk hO') hZ hlaw (fun v => K v ≠ ⊤)
    ((reflected_measurable_inwardPolarMassCode γ ν).comp
      (((continuous_brownianShiftPath.measurable.comp
        (measurable_const.prodMk continuous_radialPositiveHalf.measurable)).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd) (measurableSet_singleton ⊤)).compl
  constructor
  · intro hf
    have hc : ∀ᵐ ω : Ω × Ξ ∂P.prod S, K ((A ω.1,O ω.1),Z ω.2) ≠ ⊤ := by
      filter_upwards [hf, measurePreserving_snd.quasiMeasurePreserving.ae hfin] with ω hω hloc
      simp only [K, reflected_inwardPolarMassCode_eq γ ν (D (A ω.1)) (Z ω.2) hloc]
      exact hω
    filter_upwards [he.mp hc, measurePreserving_snd.quasiMeasurePreserving.ae hfin] with ω hω hloc
    dsimp only [K] at hω
    rw [reflected_inwardPolarMassCode_eq γ ν (D (A' ω.1)) (Z ω.2) hloc] at hω
    exact hω
  · intro hf
    filter_upwards [he.mpr (by
      filter_upwards [hf, measurePreserving_snd.quasiMeasurePreserving.ae hfin] with ω hω hloc
      simp only [K, reflected_inwardPolarMassCode_eq γ ν (D (A' ω.1)) (Z ω.2) hloc]
      exact hω), measurePreserving_snd.quasiMeasurePreserving.ae hfin] with ω hω hloc
    dsimp only [K] at hω
    rw [reflected_inwardPolarMassCode_eq γ ν (D (A ω.1)) (Z ω.2) hloc] at hω
    exact hω

/-! Exact source-to-copied polar expectation transport on the common full-path carrier. -/

/-- The original source outer/restart polar increment equals the copied exterior/path
increment, with an independent translated inner lateral copy. The full path law preserves
both terminal likelihood and future Brownian increments. -/
theorem dual_source_copied_polar_increment_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ) (hNm : Measurable N)
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z)
    (α₁ α₂ α₃ ξ h p : ℝ) (z : ℂ) (T : ℝ≥0)
    (hlaw : P.map (fun ω => (originRadialPath Xc ω,dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ)) =
      (P.prod P).map (fun ω => (originRadialPath Xc ω.1,
        ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)),
          ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
            ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2))) :
    let A := originRadialPath Xc
    let O := fun ω => dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ
    let O' := fun ω => ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)),
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω.1) x) ∂N ω.2
    let V := fun a ω => ∫⁻ t,
      (if 0 < t then ENNReal.ofReal (Real.exp (γ*
        (brownianShiftPath T (radialPositiveHalf a) (Real.toNNReal t)-(Q γ-α₁)*t))) else 0)
        ∂(Z ω).map (fun s => s-(T : ℝ))
    (∫ ω : Ω × Ω, ((O ω.1).toReal+dual_radial_scale γ (Q γ-α₁) h Xc z ω.1*
      (V (A ω.1) ω.2).toReal)^(-p)-(O ω.1).toReal^(-p) ∂P.prod P) =
    ∫ ω : (Ω × Ω) × Ω,
      ((O' ω.1).toReal+dualPathRadialScale γ (Q γ-α₁) h z (A ω.1.1)*
        (V (A ω.1.1) ω.2).toReal)^(-p)-(O' ω.1).toReal^(-p) ∂(P.prod P).prod P := by
  let _ : IsProbabilityMeasure P := hX.1
  let A := originRadialPath Xc
  let U := reflected_outerRegion (‖z‖^(1-ξ))
  let O' := fun ω : Ω × Ω => ∫⁻ x in U,
    ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
      ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω.1) x) ∂N ω.2
  have hA := originRadialPath_aemeasurable P X Xc hc hcont
  have hF := reflected_chart_parameter_mass_measurable U ((isOpen_lt continuous_const continuous_norm).inter (Set.toFinite ({0,1})).isClosed.isOpen_compl) N hNm (by
    intro ω K hK hKU
    apply hfin ω K hK
    intro x hx hx0
    exact (hKU hx).2 (by simp [mem_singleton_iff.mp hx0]))
    (fun v => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z v.2)*
      ENNReal.ofReal (reflected_global_reinsertionWeight γ v.1 v.2))
    (((dual_kernel_measurable γ α₁ α₂ α₃ z).comp measurable_snd).ennreal_ofReal.mul
      (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal)
  let ZT := fun ω => (Z ω).map (·-(T : ℝ))
  have hZTfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, ZT ω (Icc a b) < ⊤ := by
    filter_upwards [hZ.2.2.2.2.1] with ω hω a b
    have he : (·-(T : ℝ)) ⁻¹' Icc a b = Icc (a+T) (b+T) := by
      ext s
      simp only [mem_preimage, mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add]
    simp [ZT, Measure.map_apply (show Measurable (·-(T : ℝ)) from measurable_id.sub_const _)
          measurableSet_Icc,
      he]
    exact hω _ _
  have he := dual_path_outer_polar_integral_transport P (P.prod P) P A (fun ω => A ω.1)
    (fun ω => dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ) O' ZT hA hA.comp_fst ((dual_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)) (hF.comp_aemeasurable (hA.comp_fst.prodMk measurable_snd.aemeasurable)) ((Measure.measurable_map _ (measurable_id.sub_const _)).comp_aemeasurable hZ.2.2.2.1) hZTfin hlaw γ (Q γ-α₁) h p z T
  apply Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (dual_source_radial_scale_eq_path_ae P Xc hcont γ (Q γ-α₁) h z)] with ω hω
  rw [hω]

/-! The actual source restarted polar integral is finite by its proved Williams joint law. -/

/-! Exact source-to-copied polar expectation transport on the common full-path carrier. -/

/-- The copied exterior/path model has a finite actual polar mass by the source joint law. -/
theorem dual_source_copied_polar_finite_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun v : Ω × (ℂ × ℝ) => Xc v.1 v.2.1 v.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ) (hNm : Measurable N)
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z)
    (α₁ α₂ α₃ ξ h : ℝ) (hα₁ : α₁ < Q γ) (z : ℂ) (hz0 : z ≠ 0)
    (hz : ‖z‖ < ‖z‖^(1-ξ)) (T : ℝ≥0) (hT : T = -Real.log ‖z‖+h)
    (hr : Real.exp (-T) ≤ ‖z‖^(1-ξ))
    (hiZ : IndepFun (originRadialPath Xc) Z P)
    (B : Ω → BrownianPath × BrownianPath) (Z₀ : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z₀)
    (hlaw : P.map (fun ω => (originRadialPath Xc ω,dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ)) =
      (P.prod P).map (fun ω => (originRadialPath Xc ω.1,
        ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)),
          ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
            ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2))) :
    ∀ᵐ ω : (Ω × Ω) × Ω ∂(P.prod P).prod P, (∫⁻ t,
      (if 0 < t then ENNReal.ofReal (Real.exp (γ*
        (brownianShiftPath T (radialPositiveHalf (originRadialPath Xc ω.1.1))
          (Real.toNNReal t)-(Q γ-α₁)*t))) else 0)
        ∂(Z ω.2).map (fun s => s-(T : ℝ))) ≠ ⊤ := by
  /- Finiteness of the actual translated restarted polar mass, rather than an assumed
real representative, follows from the supplied source chaos and reflection witness. -/
  have dual_source_restarted_polar_finite_ae :
      ∀ᵐ ω : Ω × Ω ∂P.prod P, (∫⁻ t,
        (if 0 < t then ENNReal.ofReal (Real.exp (γ*
          (brownianShiftPath T (radialPositiveHalf (originRadialPath Xc ω.1))
            (Real.toNNReal t)-(Q γ-α₁)*t))) else 0)
          ∂(Z ω.2).map (fun s => s-(T : ℝ))) ≠ ⊤ := by
    let _ : IsProbabilityMeasure P := hX.1
    let ν := Q γ-α₁
    let A := originRadialPath Xc
    have hA := originRadialPath_aemeasurable P X Xc hc hcont
    let R := (brownianMaximumReferenceLaw ν).prod P
    let _ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
    let D := fun ω => brownianShiftPath T (radialPositiveHalf (A ω))
    have hs : Measurable (fun a => brownianShiftPath T (radialPositiveHalf a)) :=
      continuous_brownianShiftPath.measurable.comp
        (measurable_const.prodMk continuous_radialPositiveHalf.measurable)
    let Y := fun ω => (dual_radial_scale γ ν h Xc z ω,
      (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal)
    have hcoord := (hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable
    let V := fun ω : Ω × Ω => ∫⁻ t,
      (if 0 < t then ENNReal.ofReal (Real.exp (γ*(D ω.1 (Real.toNNReal t)-ν*t))) else 0)
        ∂(Z ω.2).map (fun s => s-(T : ℝ))
    let J := fun q : ℝ × Ω => ENNReal.ofReal (Real.exp (γ*q.1))*twoSidedReflectionCutMass γ q.1 B Z₀ q.2
    exact dual_copied_joint_law_finite P R Y ((((hcoord.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp).prodMk
      (((dual_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
        (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)).ennreal_toReal)) V (dual_translated_polar_mass_aemeasurable P D (hs.comp_aemeasurable hA) γ ν Z hZ (hiZ.comp₀ hA hZ.2.2.2.1 hs.aemeasurable measurable_id.aemeasurable) T) J ((measurable_fst.aemeasurable.const_mul γ).exp.ennreal_ofReal.mul
      (actual_cut_mass_joint_aemeasurable P _ γ B Z₀
        (aemeasurable_of_twoSidedConditioned hData.1) hData.2.1.2.2.2.1 hData.2.1.2.2.2.2.1)) (dual_source_restart_outer_williams_law P X Xc hX hc hm hcont γ hγ hγ₂ M hM
      h α₁ α₂ α₃ ξ hα₁ z hz0 hz T hT hr Z hZ hiZ B Z₀ hData)
      (dual_williams_cut_mass_finite_ae P γ α₁ hγ hγ₂ hα₁ B Z₀ hData)
  let _ : IsProbabilityMeasure P := hX.1
  let A := originRadialPath Xc
  let O := fun ω => dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ
  let U := reflected_outerRegion (‖z‖^(1-ξ))
  let O' := fun ω : Ω × Ω => ∫⁻ x in U,
    ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
      ENNReal.ofReal (reflected_global_reinsertionWeight γ (A ω.1) x) ∂N ω.2
  have hA := originRadialPath_aemeasurable P X Xc hc hcont
  have hF := reflected_chart_parameter_mass_measurable U ((isOpen_lt continuous_const continuous_norm).inter (Set.toFinite ({0,1})).isClosed.isOpen_compl) N hNm (by
    intro ω K hK hKU
    apply hfin ω K hK
    intro x hx hx0
    exact (hKU hx).2 (by simp [mem_singleton_iff.mp hx0]))
    (fun v => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z v.2)*
      ENNReal.ofReal (reflected_global_reinsertionWeight γ v.1 v.2))
    (((dual_kernel_measurable γ α₁ α₂ α₃ z).comp measurable_snd).ennreal_ofReal.mul
      (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal)
  let ZT := fun ω => (Z ω).map (·-(T : ℝ))
  refine (dual_path_outer_polar_finite_transport P (P.prod P) P A (fun ω => A ω.1)
    O O' ZT hA hA.comp_fst ((dual_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)) (hF.comp_aemeasurable (hA.comp_fst.prodMk measurable_snd.aemeasurable)) ((Measure.measurable_map _ (measurable_id.sub_const _)).comp_aemeasurable hZ.2.2.2.1) ?_ hlaw γ (Q γ-α₁) T).mp (dual_source_restarted_polar_finite_ae)
  filter_upwards [hZ.2.2.2.2.1] with ω hω a b
  have he : (·-(T : ℝ)) ⁻¹' Icc a b = Icc (a+T) (b+T) := by
    ext s
    simp only [mem_preimage, mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add]
  simp [ZT, Measure.map_apply (show Measurable (·-(T : ℝ)) from measurable_id.sub_const _)
        measurableSet_Icc,
    he]
  exact hω _ _

/-! The actual copied kernel inverse expectation is controlled by the same-source polar loss. -/

/-- All measurability, positivity, inverse integrability and polar finiteness inputs to the
copied-kernel relative error are discharged on the supplied source and common plane carrier. -/
theorem dual_source_copied_kernel_inverse_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun v : Ω × (ℂ × ℝ) => Xc v.1 v.2.1 v.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (N : Ω → Measure ℂ) (hNm : Measurable N)
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (heN : N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (originRadialPath Xc ω))))
    (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z)
    (heZ : Z =ᵐ[P] (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)))
    (α₁ α₂ α₃ ξ h p : ℝ) (hp : 0 < p) (hh : 0 < h)
    (hα₁ : α₁ < Q γ) (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hξ : 0 < ξ) (hξ1 : ξ < 1) (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hznorm : ‖z‖ ≤ 1)
    (hz : ‖z‖ < ‖z‖^(1-ξ)) (T : ℝ≥0) (hT : T = -Real.log ‖z‖+h)
    (hη : Real.exp (-T) < 1)
    (hr : Real.exp (-T) ≤ ‖z‖^(1-ξ))
    (hiZ : IndepFun (originRadialPath Xc) Z P)
    (B : Ω → BrownianPath × BrownianPath) (Z₀ : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z₀)
    (hlaw : P.map (fun ω => (originRadialPath Xc ω,dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ)) =
      (P.prod P).map (fun ω => (originRadialPath Xc ω.1,
        ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)),
          ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
            ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2))) :
    let A := originRadialPath Xc
    let η := Real.exp (-(T : ℝ))
    let R := Real.exp (-h)
    let θlo := (1-R)^(2 : ℝ)*(1-η)⁻¹^(-|γ*α₂|)
    let θhi := (1+R)^(2 : ℝ)*(1-η)⁻¹^|γ*α₂|
    let O := fun v : Ω × Ω => ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)),
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ (A v.1) x) ∂N v.2
    let D := ∫ v : (Ω × Ω) × Ω,
      ((O v.1).toReal+dualPathRadialScale γ (Q γ-α₁) h z (A v.1.1)*
        (∫⁻ t, (if 0 < t then ENNReal.ofReal (Real.exp (γ*
          (brownianShiftPath T (radialPositiveHalf (A v.1.1)) (Real.toNNReal t)-(Q γ-α₁)*t))) else 0)
            ∂(Z v.2).map (fun s => s-(T : ℝ))).toReal)^(-p)-(O v.1).toReal^(-p)
        ∂(P.prod P).prod P
    |(dualCopiedSeparatedInverseMoment P Xc N γ α₁ α₂ α₃ p z η (‖z‖^(1-ξ))).toReal-
      (∫⁻ ω, dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ^(-p) ∂P).toReal-D| ≤
      max |θlo-1| |θhi-1| * (-D) := by
  /- The extended-valued retained inverse expectation is preserved before real conversion. -/
  have dual_joint_law_outer_inverse_lintegral (R : Measure (Ω × Ω)) (A : Ω → TwoSidedPath)
      (A' : (Ω × Ω) → TwoSidedPath) (O : Ω → ℝ≥0∞) (O' : (Ω × Ω) → ℝ≥0∞) (hA : AEMeasurable A P)
      (hA' : AEMeasurable A' R) (hO : AEMeasurable O P) (hO' : AEMeasurable O' R)
      (hlaw : P.map (fun ω => (A ω,O ω)) = R.map (fun ω => (A' ω,O' ω))) (p : ℝ) :
      (∫⁻ ω, O ω^(-p) ∂P) = ∫⁻ ω, O' ω^(-p) ∂R := by
    let H : TwoSidedPath × ℝ≥0∞ → ℝ≥0∞ := (·.2^(-p))
    have hH : Measurable H := measurable_snd.pow_const _
    rw [← lintegral_map' hH.aemeasurable (hA.prodMk hO),
      ← lintegral_map' hH.aemeasurable (hA'.prodMk hO'), hlaw]
  let _ : IsProbabilityMeasure P := hX.1
  let A := originRadialPath Xc
  let η := Real.exp (-(T : ℝ))
  let R := Real.exp (-h)
  let θlo := (1-R)^(2 : ℝ)*(1-η)⁻¹^(-|γ*α₂|)
  let θhi := (1+R)^(2 : ℝ)*(1-η)⁻¹^|γ*α₂|
  let J := fun U a ω => ∫⁻ x in U,
    ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
      ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω
  let O₀ := fun ω => dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ
  let O := fun v : Ω × Ω => J (reflected_outerRegion (‖z‖^(1-ξ))) (A v.1) v.2
  let I := fun v : (Ω × Ω) × Ω => J (reflected_innerRegion η) (A v.1.1) v.2
  let β := fun v : (Ω × Ω) × Ω => dualPathRadialScale γ (Q γ-α₁) h z (A v.1.1)
  let V := fun v : (Ω × Ω) × Ω => ∫⁻ t,
    (if 0 < t then ENNReal.ofReal (Real.exp (γ*
      (brownianShiftPath T (radialPositiveHalf (A v.1.1)) (Real.toNNReal t)-(Q γ-α₁)*t))) else 0)
        ∂(Z v.2).map (fun s => s-(T : ℝ))
  let QP := (P.prod P).prod P
  have hA := originRadialPath_aemeasurable P X Xc hc hcont
  have hmRegion (U : Set ℂ) (hU : IsOpen U) (hU0 : U ⊆ ({0})ᶜ) :
      Measurable (fun v : TwoSidedPath × Ω => J U v.1 v.2) :=
    reflected_chart_parameter_mass_measurable U hU N hNm
      (fun ω K hK hKU => hfin ω K hK (hKU.trans hU0))
      (fun v : TwoSidedPath × ℂ => ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z v.2)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ v.1 v.2))
      (((dual_kernel_measurable γ α₁ α₂ α₃ z).comp measurable_snd).ennreal_ofReal.mul
        (reflected_global_reinsertionWeight_measurable γ).ennreal_ofReal)
  have hi : Measurable (fun v : TwoSidedPath × Ω => J (reflected_innerRegion η) v.1 v.2) := by
    apply hmRegion _ ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
    intro x hx hx0
    have he : x = 0 := mem_singleton_iff.mp hx0
    have hxpos : 0 < ‖x‖ := hx.1
    simp only [he, norm_zero, lt_self_iff_false] at hxpos
  have ho : Measurable (fun v : TwoSidedPath × Ω => J (reflected_outerRegion (‖z‖^(1-ξ))) v.1 v.2) := by
    apply hmRegion _ ((isOpen_lt continuous_const continuous_norm).inter
      (Set.toFinite ({0,1})).isClosed.isOpen_compl)
    intro x hx hx0
    have he := mem_singleton_iff.mp hx0
    exact hx.2 (by simp [he])
  have hOm : AEMeasurable O (P.prod P) :=
    ho.comp_aemeasurable (hA.comp_fst.prodMk measurable_snd.aemeasurable)
  have hO₀m := (dual_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
    (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)
  have hrnorm : ‖z‖^(1-ξ) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (norm_nonneg z) hznorm
      (sub_nonneg.mpr hξ1.le)
  have hdata := dual_joint_law_outer_inverse_data P (P.prod P) A (A ·.1) O₀ O
    hA hA.comp_fst hO₀m hOm hlaw p ((dual_source_outerMass_positive_finite_ae P X hX γ hγ hγ₂ M hM
      α₁ α₂ α₃ ξ hα₁ hα₂ hα₃ z hz0 hz1 hznorm hrnorm).mono
      (fun ω hω => ENNReal.toReal_pos hω.1.ne' hω.2.ne)) (by
      have ht := (dual_radial_scale_real_expectation P X hX γ hγ hγ₂ M hM Xc hc
        (Q γ-α₁) h 0 α₁ α₂ α₃ ξ p hh.le hξ hξ1 hp.le z hz0 hznorm).1
      simpa only [Real.rpow_zero, one_mul] using ht)
  obtain ⟨C, _, hC⟩ := dual_outerMass_inverse_moment_uniform P X hX γ hγ hγ₂ M hM
    α₁ α₂ α₃ p hp.le
  have hInv₀ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hC z ξ hznorm hrnorm)
  have hInvEq := dual_joint_law_outer_inverse_lintegral (P.prod P) A (fun v => A v.1)
    O₀ O hA hA.comp_fst hO₀m hOm hlaw p
  let ZT := fun ω => (Z ω).map (·-(T : ℝ))
  have hZT : AEMeasurable ZT P := (Measure.measurable_map _ (measurable_id.sub_const _)).comp_aemeasurable hZ.2.2.2.1
  have hZTfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, ZT ω (Icc a b) < ⊤ := by
    filter_upwards [hZ.2.2.2.2.1] with ω hω a b
    have he : (·-(T : ℝ)) ⁻¹' Icc a b = Icc (a+T) (b+T) := by
      ext s
      simp only [mem_preimage, mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add]
    simp [ZT, Measure.map_apply (show Measurable (·-(T : ℝ)) from measurable_id.sub_const _)
          measurableSet_Icc,
      he]
    exact hω _ _
  have hDm : Measurable (fun a => brownianShiftPath T (radialPositiveHalf a)) :=
    continuous_brownianShiftPath.measurable.comp
      (measurable_const.prodMk continuous_radialPositiveHalf.measurable)
  have hVm : AEMeasurable V QP := by
    have hZTp : AEMeasurable (ZT ·.2) QP := hZT.comp_snd
    have ht := (reflected_measurable_inwardPolarMassCode γ (Q γ-α₁)).comp_aemeasurable
      ((hDm.comp_aemeasurable hA.comp_fst.comp_fst).prodMk hZTp)
    apply ht.congr
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hZTfin] with v hv
    exact reflected_inwardPolarMassCode_eq γ _
      _ _ hv
  have hVfin := dual_source_copied_polar_finite_ae
    P X Xc hX hc hm hcont γ hγ hγ₂ M hM N hNm hfin Z hZ α₁ α₂ α₃ ξ h hα₁
    z hz0 hz T hT hr hiZ B Z₀ hData hlaw
  have hR0 : 0 ≤ R := (Real.exp_pos _).le
  have hR1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have hηEq : η = R*‖z‖ := by
    simp only [η, R, hT]
    conv_lhs => arg 1; equals -h+Real.log ‖z‖ => ring
    rw [Real.exp_add, Real.exp_log (norm_pos_iff.mpr hz0)]
  have hb := dual_ennreal_kernel_inverse_expectation_error QP (O ·.1) I V β p θlo θhi
    hp (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hR1.le) _)
      (Real.rpow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hη.le)) _)) (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hη.le)) _)) hOm.comp_fst (hi.comp_aemeasurable
      (hA.comp_fst.comp_fst.prodMk measurable_snd.aemeasurable)) hVm ((dual_path_radial_scale_measurable γ (Q γ-α₁) h z).comp_aemeasurable hA.comp_fst.comp_fst) (ae_of_all _ (fun v => (Real.exp_pos _).le)) (measurePreserving_fst.quasiMeasurePreserving.ae hdata.1) hVfin (by
      rw [lintegral_prod _ (hOm.comp_fst.pow_const (-p))]
      simp only [lintegral_const, measure_univ, mul_one]
      exact hInvEq.symm ▸ hInv₀) (by
      /- The copied plane carrier's projection is the original lateral source. This identifies
the actual kernel bounds simultaneously for every copied radial path. -/
      have ht :
          ∀ᵐ ω ∂P, ∀ a : TwoSidedPath,
            let η := Real.exp (-T)
            let V := ∫⁻ u, (if 0 < u then ENNReal.ofReal (Real.exp
              (γ*(brownianShiftPath T (radialPositiveHalf a) (Real.toNNReal u)-(Q γ-α₁)*u))) else 0)
              ∂(Z ω).map (·-(T : ℝ))
            let β := dualPathRadialScale γ (Q γ-α₁) h z a
            let I := ∫⁻ x in reflected_innerRegion η,
              ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
                ENNReal.ofReal (reflected_global_reinsertionWeight γ a x) ∂N ω
            ENNReal.ofReal ((1-R)^(2 : ℝ)*(1-η)⁻¹^(-|γ*α₂|)*β)*V ≤ I ∧
              I ≤ ENNReal.ofReal ((1+R)^(2 : ℝ)*(1-η)⁻¹^|γ*α₂| *β)*V := by
        filter_upwards [reflected_removed_carrier_projection P γ A M N heN, heZ] with ω hNω hZω a
        have heβ : dualPathRadialScale γ (Q γ-α₁) h z a =
            ‖z‖^(2 : ℝ)*Real.exp (γ*(a T-(Q γ-α₁)*T)) := by
          have he := dual_radial_scale_eq_restart γ (Q γ-α₁) h
            (fun (_ : Unit) (_ : ℂ) t => a t) z hz0 ()
          change dualPathRadialScale γ _ h z a =
            _ at he
          simpa only [← hT] using he
        have hb := dual_copied_inner_mass_squeeze γ α₁ α₂ α₃ R hγ.ne' z a _ hNω.1 T
          hR0 hR1 (norm_pos_iff.mpr hz0) hη hηEq.le
        dsimp only at hb ⊢
        rw [hNω.2, ← hZω] at hb
        exact heβ ▸ hb
      filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae ht] with v hv
      exact hv _)
  conv at hb => lhs; rhs; lhs; lhs; rhs; equals dualCopiedSeparatedInverseMoment P Xc N γ α₁ α₂ α₃ p z η (‖z‖^(1-ξ)) =>
    symm
    rw [dual_copied_inverse_moment_triple P Xc hA N hNm hfin γ α₁ α₂ α₃ p η (‖z‖^(1-ξ)) z]
    apply lintegral_congr
    intro v
    exact congrArg (·^(-p)) (add_comm _ _)
  conv at hb => lhs; rhs; lhs; rhs; rhs; equals ∫⁻ ω, O₀ ω^(-p) ∂P =>
    rw [lintegral_prod _ (hOm.comp_fst.pow_const (-p))]
    simpa using hInvEq.symm
  convert hb using 2
  symm
  rw [← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ (fun v => by ring)

/-! The actual translated restarted polar mass has the same-witness dual leading coefficient. -/

/-! # The copied exterior/path polar increment limit

The full-path joint law transports the exact source polar expectation to the copied carrier.
Its leading coefficient retains the supplied reflection witness and the fixed radial buffer.
-/

/-- Exact copied-carrier transport of the proved source polar increment limit. -/
theorem dual_source_copied_polar_increment_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (N : Ω → Measure ℂ) (hNm : Measurable N)
    (hfin : ∀ ω K, IsCompact K → K ⊆ ({0})ᶜ → N ω K < ⊤)
    (hlaw : ∀ β₁ β₂ β₃ ξ' : ℝ, ∀ z : ℂ, ‖z‖ < ‖z‖^(1-ξ') →
      P.map (fun ω => (originRadialPath Xc ω,dualOuterMass γ β₁ β₂ β₃ (M ω) z ξ')) =
        (P.prod P).map (fun ω => (originRadialPath Xc ω.1,
          ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ')),
            ENNReal.ofReal (dualFusionKernel γ β₁ β₂ β₃ z x)*
              ENNReal.ofReal (reflected_global_reinsertionWeight γ (originRadialPath Xc ω.1) x) ∂N ω.2)))
    (α₁ α₂ α₃ ξ h : ℝ) (hα₁ : α₁ < Q γ) (hreflect : Q γ-α₁ < γ/2)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hh : 0 ≤ h)
    (hs : 2*Q γ+2/γ < α₁+α₂+α₃)
    (hshifted : 2*Q γ-α₁-2/γ < Q γ)
    (hslack : (4/γ)*(Q γ-α₁) < 2+γ*(Q γ-α₁)-γ^2/2) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z)
    (hiZ : IndepFun (originRadialPath Xc) Z P) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
    let T := fun z => Real.toNNReal (-Real.log ‖z‖+h)
    let A := originRadialPath Xc
    let O := fun z v => ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)),
      ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
        ENNReal.ofReal (reflected_global_reinsertionWeight γ (A v.1) x) ∂N v.2
    let D := fun z : ℂ => ∫ v : (Ω × Ω) × Ω,
      (((O z v.1).toReal+dualPathRadialScale γ ν h z (A v.1.1)*
        (∫⁻ t, (if 0 < t then ENNReal.ofReal (Real.exp (γ*
          (brownianShiftPath (T z) (radialPositiveHalf (A v.1.1)) (Real.toNNReal t)-ν*t))) else 0)
            ∂(Z v.2).map (·-(T z : ℝ))).toReal)^(-p)-(O z v.1).toReal^(-p))
          ∂(P.prod P).prod P
    Tendsto (fun z => D z/‖z‖^((4/γ)*ν)) (𝓝[≠] 0)
      (𝓝 ((a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal)) := by
  /- The actual independent Pareto maximum, full reflection mass, retained source mass and
radial restart scale give the required leading coefficient for each fixed radial buffer. -/
  have dual_source_restarted_polar_increment_tendsto :
      let ν := Q γ-α₁
        let a := 2*ν/γ
        let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
        let T := fun z => Real.toNNReal (-Real.log ‖z‖+h)
        let D := fun z : ℂ => ∫ v : Ω × Ω,
          (((dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal+
            dual_radial_scale γ ν h Xc z v.1*(∫⁻ t,
              (if 0 < t then ENNReal.ofReal (Real.exp (γ*
                (brownianShiftPath (T z) (radialPositiveHalf (originRadialPath Xc v.1)) (Real.toNNReal t)-ν*t))) else 0)
                  ∂(Z v.2).map (fun s => s-(T z : ℝ))).toReal)^(-p)-
            (dualOuterMass γ α₁ α₂ α₃ (M v.1) z ξ).toReal^(-p)) ∂P.prod P
        Tendsto (fun z => D z/‖z‖^((4/γ)*ν)) (𝓝[≠] (0 : ℂ))
          (𝓝 ((a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
            (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃ ^(-(p+a)) ∂P).toReal*
            (∫⁻ ω, twoSidedReflectionMass γ B Z ω ^a ∂P).toReal)) := by
    let _ : IsProbabilityMeasure P := hX.1
    let ν := Q γ-α₁
    let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
    let A := originRadialPath Xc
    have hA := originRadialPath_aemeasurable P X Xc hc hcont
    have hZ := hData.2.1
    let R := (brownianMaximumReferenceLaw ν).prod P
    let _ := isProbabilityMeasure_brownianMaximumReferenceLaw (sub_pos.mpr hα₁)
    apply (dual_source_williams_cut_increment_tendsto P X hX γ hγ hγ₂ M hM Xc hc
      α₁ α₂ α₃ ξ h hα₁ hreflect hα₂ hα₃ hh hs hshifted hslack hξ hξ1 B Z hData).congr'
    filter_upwards [self_mem_nhdsWithin, ((continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))]
      with z hz0 hz
    have hn0 := norm_pos_iff.mpr hz0
    have htime : 0 ≤ -Real.log ‖z‖+h := by
      linarith only [(Real.log_nonpos hn0.le hz.le), hh]
    let T := Real.toNNReal (-Real.log ‖z‖+h)
    have hT := Real.coe_toNNReal _ htime
    have hstrict := Real.rpow_lt_rpow_of_exponent_gt hn0 hz
      (by linarith : 1-ξ < 1)
    simp only [Real.rpow_one] at hstrict
    have hr : Real.exp (-T) ≤ ‖z‖^(1-ξ) := by
      apply le_trans ?_ hstrict.le
      rw [hT]
      have he : -(-Real.log ‖z‖+h) ≤ Real.log ‖z‖ := by linarith
      simpa only [Real.exp_log hn0] using Real.exp_le_exp.mpr he
    let D := fun ω => brownianShiftPath T (radialPositiveHalf (A ω))
    have hDm : AEMeasurable D P :=
      (continuous_brownianShiftPath.measurable.comp
        (measurable_const.prodMk continuous_radialPositiveHalf.measurable)).comp_aemeasurable hA
    have hDZ : IndepFun D Z P := hiZ.comp₀ hA hZ.2.2.2.1
      (continuous_brownianShiftPath.measurable.comp
        (measurable_const.prodMk continuous_radialPositiveHalf.measurable)).aemeasurable measurable_id.aemeasurable
    let Y := fun ω => (dual_radial_scale γ ν h Xc z ω,
      (dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ).toReal)
    have hcoord := (hc.2.1 0 (-Real.log ‖z‖+h)).aemeasurable
    let V := fun ω : Ω × Ω => ∫⁻ t,
      (if 0 < t then ENNReal.ofReal (Real.exp (γ*(D ω.1 (Real.toNNReal t)-ν*t))) else 0)
        ∂(Z ω.2).map (fun s => s-(T : ℝ))
    let J := fun q : ℝ × Ω => ENNReal.ofReal (Real.exp (γ*q.1))*twoSidedReflectionCutMass γ q.1 B Z q.2
    let G : (ℝ × ℝ) × ℝ≥0∞ → ℝ := fun v => (v.1.2+v.1.1*v.2.toReal)^(-p)-v.1.2^(-p)
    have he := dual_copied_joint_law_integral P R Y ((((hcoord.const_mul γ).sub aemeasurable_const).sub aemeasurable_const |>.exp).prodMk
      (((dual_outerMass_measure_measurable γ α₁ α₂ α₃ ξ z).comp_aemeasurable
        (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ₂ M hM)).ennreal_toReal)) V (dual_translated_polar_mass_aemeasurable P D hDm γ ν Z hZ hDZ T) J ((measurable_fst.aemeasurable.const_mul γ).exp.ennreal_ofReal.mul
      (actual_cut_mass_joint_aemeasurable P _ γ B Z
        (aemeasurable_of_twoSidedConditioned hData.1) hZ.2.2.2.1 hZ.2.2.2.2.1)) (dual_source_restart_outer_williams_law P X Xc hX hc hm hcont γ hγ hγ₂ M hM
      h α₁ α₂ α₃ ξ hα₁ z hz0 hstrict T hT hr Z hZ hiZ B Z hData) G (by fun_prop)
    simp only [G, Y, J, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at he
    exact congrArg (·/‖z‖^((4/γ)*ν)) he.symm
  apply (dual_source_restarted_polar_increment_tendsto).congr'
  filter_upwards [self_mem_nhdsWithin,
    ((continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))] with z hz0 hz
  have he := dual_source_copied_polar_increment_eq P X Xc hX hc hcont γ hγ hγ₂ M hM
    N hNm hfin Z hData.2.1 α₁ α₂ α₃ ξ h
    ((α₁+α₂+α₃-2/γ-2*Q γ)/γ) z (Real.toNNReal (-Real.log ‖z‖+h))
    (hlaw α₁ α₂ α₃ ξ z (by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt
        (norm_pos_iff.mpr hz0) hz (by linarith : 1-ξ < 1)))
  exact congrArg (·/‖z‖^((4/γ)*(Q γ-α₁))) he

/-! The actual full dual inverse expectation has the same-witness stochastic fusion coefficient. -/

/-- Assemble the actual full-to-copied error, retained outer correction, copied polar limit
and literal kernel squeeze, then remove the radial buffer after the spatial limit. -/
theorem dual_source_full_inverse_increment_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (α₁ α₂ α₃ ξ : ℝ) (hα₁ : α₁ < Q γ) (hreflect : Q γ-α₁ < γ/2)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2*Q γ+2/γ < α₁+α₂+α₃)
    (hshifted : 2*Q γ-α₁-2/γ < Q γ)
    (hslack : (4/γ)*(Q γ-α₁) < 2+γ*(Q γ-α₁)-γ^2/2) (hξ : 0 < ξ) (hξ1 : ξ < 1)
    (hβ : γ*α₁ < 4)
    (hκξ : (4/γ)*(Q γ-α₁) < ξ)
    (hspatial : (4/γ)*(Q γ-α₁) < (1-ξ)*(4-γ*α₁))
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : IsReflectionData P γ α₁ B Z)
    (hiZ : IndepFun (originRadialPath Xc) Z P)
    (heZ : Z =ᵐ[P] (fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω))) :
    let ν := Q γ-α₁
    let a := 2*ν/γ
    let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
    Tendsto (fun z =>
      ((∫⁻ ω, (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-p) ∂P).toReal-
        (∫⁻ ω, coulombMass γ (M ω) ![-2/γ,α₁,α₂] ![0,0,1] α₃^(-p) ∂P).toReal)/
          ‖z‖^((4/γ)*ν)) (𝓝[≠] (0 : ℂ))
      (𝓝 ((a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
        (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃^(-(p+a)) ∂P).toReal*
        (∫⁻ ω, twoSidedReflectionMass γ B Z ω^a ∂P).toReal)) := by
  let _ : IsProbabilityMeasure P := hX.1
  let ν := Q γ-α₁
  let a := 2*ν/γ
  let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
  let κ := (4/γ)*ν
  have hp : 0 < p := div_pos (by linarith) hγ
  have hαshift : α₁-2/γ < Q γ := by linarith
  let W := fun h : ℝ => dual_full_copied_path_law_carrier P X Xc hX hc hm hcont γ hγ hγ₂ M hM
    α₁ α₂ α₃ p h ξ κ hp hα₁ hα₂ hα₃ hβ hspatial hξ hξ1 hκξ
  let N := fun h => Classical.choose (W h)
  have hN (h : ℝ) := Classical.choose_spec (W h)
  let A := originRadialPath Xc
  let T := fun h (z : ℂ) => Real.toNNReal (-Real.log ‖z‖+h)
  let O := fun h z (v : Ω × Ω) => ∫⁻ x in reflected_outerRegion (‖z‖^(1-ξ)),
    ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x)*
      ENNReal.ofReal (reflected_global_reinsertionWeight γ (A v.1) x) ∂N h v.2
  let D := fun h z => ∫ v : (Ω × Ω) × Ω,
    ((O h z v.1).toReal+dualPathRadialScale γ ν h z (A v.1.1)*
      (∫⁻ t, (if 0 < t then ENNReal.ofReal (Real.exp (γ*
        (brownianShiftPath (T h z) (radialPositiveHalf (A v.1.1)) (Real.toNNReal t)-ν*t))) else 0)
          ∂(Z v.2).map (·-(T h z : ℝ))).toReal)^(-p)-(O h z v.1).toReal^(-p)
      ∂(P.prod P).prod P
  let full := fun z => (∫⁻ ω, (∫⁻ x,
    ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-p) ∂P).toReal
  let outer := fun z => (∫⁻ ω, dualOuterMass γ α₁ α₂ α₃ (M ω) z ξ^(-p) ∂P).toReal
  let zero := (∫⁻ ω, coulombMass γ (M ω) ![-2/γ,α₁,α₂] ![0,0,1] α₃^(-p) ∂P).toReal
  let copied := fun h z => (dualCopiedSeparatedInverseMoment P Xc (N h) γ α₁ α₂ α₃ p z
    (Real.exp (-h)*‖z‖) (‖z‖^(1-ξ))).toReal
  let f := fun z => (full z-zero)/‖z‖^κ
  let g := fun h z => D h z/‖z‖^κ
  let d := fun h z => |(full z-copied h z)/‖z‖^κ|+|(outer z-zero)/‖z‖^κ|
  let e := fun h (z : ℂ) => max
    |(1-Real.exp (-h))^(2 : ℝ)*(1-Real.exp (-h)*‖z‖)⁻¹^(-|γ*α₂|)-1|
    |(1+Real.exp (-h))^(2 : ℝ)*(1-Real.exp (-h)*‖z‖)⁻¹^|γ*α₂|-1|
  let C := fun h => max |(1-Real.exp (-h))^(2 : ℝ)-1| |(1+Real.exp (-h))^(2 : ℝ)-1|
  let L := (a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
    (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃^(-(p+a)) ∂P).toReal*
    (∫⁻ ω, twoSidedReflectionMass γ B Z ω^a ∂P).toReal
  have hg (h : ℝ) (hh : 0 < h) :=
    dual_source_copied_polar_increment_tendsto P X hX γ hγ hγ₂ M hM Xc hc hm hcont
      (N h) (hN h).1 (hN h).2.2.1 (hN h).2.2.2.2.1 α₁ α₂ α₃ ξ h
      hα₁ hreflect hα₂ hα₃ hh.le hs hshifted hslack hξ hξ1 B Z hData hiZ
  have htOuter : Tendsto (fun z => (outer z-zero)/‖z‖^κ) (𝓝[≠] 0) (𝓝 0) :=
    dual_outer_inverse_moment_littleO P X M γ α₁ α₂ α₃ p ξ κ hγ hγ₂ hp
      hαshift hα₂ hα₃ hβ hξ hξ1 hκξ hspatial hX hM
  have hd (h : ℝ) (_hh : 0 < h) : Tendsto (d h) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [abs_zero, zero_add] using ((hN h).2.2.2.2.2.abs).add htOuter.abs
  have he (h : ℝ) (_hh : 0 < h) :=
    dual_inner_kernel_relative_error_spatial_tendsto γ α₂ h
  apply dual_buffer_relative_squeeze_tendsto _ f g d e C L hg hd he
    dual_inner_kernel_relative_error_buffer_tendsto
  intro h hh
  have hn : Tendsto (‖·‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with z hz0 hz
  have hzpos := norm_pos_iff.mpr hz0
  have hstrict : ‖z‖ < ‖z‖^(1-ξ) := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hzpos hz
      (by linarith : 1-ξ < 1)
  have htime : 0 ≤ -Real.log ‖z‖+h := by
    linarith only [(Real.log_nonpos hzpos.le hz.le), hh]
  have hT := Real.coe_toNNReal _ htime
  have hηEq : Real.exp (-T h z) = Real.exp (-h)*‖z‖ := by
    rw [hT]
    have he : -(-Real.log ‖z‖+h) = -h+Real.log ‖z‖ := by ring
    rw [he, Real.exp_add, Real.exp_log hzpos]
  have hR := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have hη : Real.exp (-T h z) < 1 := by
    exact hηEq ▸ (mul_lt_mul_of_pos_left hz (Real.exp_pos _)).trans_le (by simpa using hR.le)
  have hr : Real.exp (-T h z) ≤ ‖z‖^(1-ξ) := by
    exact hηEq ▸ (mul_le_of_le_one_left hzpos.le hR.le).trans hstrict.le
  have hb := dual_source_copied_kernel_inverse_bound P X Xc hX hc hm hcont γ hγ hγ₂ M hM
    (N h) (hN h).1 (hN h).2.2.1 (hN h).2.2.2.1 Z hData.2.1 heZ
    α₁ α₂ α₃ ξ h p hp hh hα₁ hα₂ hα₃ hξ hξ1 z hz0 (by intro he; simp only [he, norm_one, lt_self_iff_false] at hz) hz.le hstrict
    (T h z) hT hη hr hiZ B Z hData ((hN h).2.2.2.2.1 α₁ α₂ α₃ ξ z hstrict)
  dsimp only at hb
  rw [hηEq] at hb
  have hκpos : 0 < ‖z‖^κ := Real.rpow_pos_of_pos hzpos _
  have hdecomp : f z-g h z = (full z-copied h z)/‖z‖^κ+
      (outer z-zero)/‖z‖^κ+(copied h z-outer z-D h z)/‖z‖^κ := by
    ring
  refine hdecomp ▸ (abs_add_le _ _).trans (add_le_add
    (abs_add_le _ _) ?_)
  rw [abs_div, abs_of_pos hκpos]
  apply (div_le_div_of_nonneg_right hb hκpos.le).trans_eq
  ring

/-! The corrected near-Q window has a common source witness for actual full fusion. -/

/-! The corrected dual full fusion formula and same-source asymptotic. -/

/-- The actual stochastic full-kernel limit and the physical classification give the
literal dual fusion conclusions on one source reflection family. -/
theorem dual_full_fusion_and_asymptotic {Ω : Type*} [MeasurableSpace Ω]
    {H : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hH : IsGaussHypergeometricFamily H)
    (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
    (γ μ α₁ α₂ α₃ η ξ : ℝ)
    (hγ : 0 < γ) (hγ₂ : γ < 2) (hμ : 0 < μ)
    (hη : 0 < η) (hη₂ : η < γ / 2) (hξ : 0 < ξ) (hξ₂ : ξ < 1)
    (hαlo : Q γ - η < α₁) (hαhi : α₁ < Q γ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃)
    (hslack₁ : (4 / γ) * (Q γ - α₁) < ξ)
    (hslack₂ : (4 / γ) * (Q γ - α₁) <
      (1 - ξ) * (4 - γ * α₁ - 2 * γ * η))
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ α₁ (B α₁) Z ∧
        let a := gaussParameterA γ (2 / γ) α₁ α₂ α₃
        let b := gaussParameterB γ (2 / γ) α₁ α₂ α₃
        let c := gaussParameterC γ (2 / γ) α₁
        let κ := (4 / γ) * (Q γ - α₁)
        (∃ r : ℂ → ℝ,
          (∀ z, fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
            structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ +
              reflectionR P γ μ α₁ (B α₁) Z *
                structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ *
                  (‖z‖ ^ κ : ℝ) + r z) ∧
            Tendsto (fun z => r z / ‖z‖ ^ κ)
              (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0)) ∧
          (∀ z ∈ gaussCutPlane,
            fourPointT P M γ μ (-2 / γ) α₁ α₂ α₃ z =
              structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
                  ‖gaussFMinus H a b c z‖ ^ 2 +
                reflectionR P γ μ α₁ (B α₁) Z *
                  structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ *
                    ‖gaussFPlus H a b c z‖ ^ 2) := by
  /- Choose the complete reflection family and original source lateral projection before
specializing the parameter; the actual full stochastic fusion limit holds on that witness. -/
  have dual_source_full_inverse_fusion_witness :
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧ IsReflectionData P γ α₁ (B α₁) Z ∧
          let ν := Q γ-α₁
          let a := 2*ν/γ
          let p := (α₁+α₂+α₃-2/γ-2*Q γ)/γ
          Tendsto (fun z =>
            ((∫⁻ ω, (∫⁻ x, ENNReal.ofReal (dualFusionKernel γ α₁ α₂ α₃ z x) ∂M ω)^(-p) ∂P).toReal-
              (∫⁻ ω, coulombMass γ (M ω) ![-2/γ,α₁,α₂] ![0,0,1] α₃^(-p) ∂P).toReal)/
                ‖z‖^((4/γ)*ν)) (𝓝[≠] 0)
            (𝓝 ((a*Real.Gamma (-a)*Real.Gamma (p+a)/Real.Gamma p)*
              (∫⁻ ω, rho γ (M ω) (2*Q γ-α₁-2/γ) α₂ α₃^(-(p+a)) ∂P).toReal*
              (∫⁻ ω, twoSidedReflectionMass γ (B α₁) Z ω^a ∂P).toReal)) := by
    obtain ⟨Xc, B, hc, hm, hcont, hSource, hZ, hB⟩ :=
      reflected_regular_source_reflection_family P X hX γ hγ hγ₂ M hM
    let Z := fun ω => lateralProjectedGMC γ (originRadialPath Xc ω) (M ω)
    have hData := hB α₁ hαhi
    obtain ⟨hν, hreflect, hκ, hκ1, houter, hα2, hαup, hβ, hν2, hfirst⟩ :=
      dual_window_margins γ α₁ η ξ hγ hγ₂ hη hη₂ hξ₂ hαlo hαhi hslack₁ hslack₂
    refine ⟨B, Z, hSource, hData, ?_⟩
    exact dual_source_full_inverse_increment_tendsto P X hX γ hγ hγ₂ M hM Xc hc hm hcont
      α₁ α₂ α₃ ξ hαhi hreflect hα₂ hα₃ hs (dual_window_reflected_triple γ α₁ α₂ α₃ η hγ hγ₂ hη₂ hαlo
        hαhi hα₂ hα₃ hs).1 (by linarith) hξ hξ₂
      (sub_pos.mp hβ) hslack₁ houter (B α₁) Z hData (lateralProjectedGMC_indep P X Xc hX hc hm hcont γ hγ hγ₂ M hM) (Filter.Eventually.of_forall (fun _ => rfl))
  obtain ⟨B, Z, hSource, hData, hLimit⟩ := dual_source_full_inverse_fusion_witness
  refine ⟨B, Z, hSource, hData, ?_⟩
  exact dual_full_fusion_of_normalized_inverse_limit hH P M X γ μ α₁ α₂ α₃ η ξ
    hγ hγ₂ hμ hη hη₂ hξ hξ₂ hαlo hαhi hα₂ hα₃ hs hslack₁ hslack₂ hX hM B Z hData hLimit

end DOZZ.Proofs
