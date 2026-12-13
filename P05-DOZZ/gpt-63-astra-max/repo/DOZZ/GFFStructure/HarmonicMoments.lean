/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFFStructure.MarkovCommonEvents
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Set TopologicalSpace
open scoped _root_.ENNReal _root_.InnerProductSpace _root_.NNReal Topology

/-!
# Finite Dirichlet block Gaussianity and independence

All disk completions and their Poisson limits stay in the shared original Gaussian
Hilbert span. Separated collars give zero cross-disk covariance, preserved by both
harmonic integration and restriction completion. Coordinatewise distribution versions
retain the Gaussian block independence, with the literal finite complement included.
-/

/-- Inclusion of generators into a closed Gaussian span includes their whole closed span. -/
theorem gaussianHilbertSpan_le_of_mem {Ω I J : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : I → Lp ℝ 2 P) (Z : J → Lp ℝ 2 P)
    (hZ : ∀ j, Z j ∈ gaussianHilbertSpan Y) : gaussianHilbertSpan Z ≤ gaussianHilbertSpan Y := by
  apply Submodule.topologicalClosure_minimal
  · exact Submodule.span_le.mpr (fun u hu => by obtain ⟨j,rfl⟩ := hu; exact hZ j)
  · exact Submodule.isClosed_topologicalClosure _

/-- Every actual exterior-pinned test is in the original circle-and-test Gaussian span. -/
theorem exteriorPinnedTestL2_mem_original_gaussianHilbertSpan {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R) (f : TestFn) :
    exteriorPinnedTestL2 P X Xc hX hc R hR f ∈ gaussianHilbertSpan (gffStructureL2Family X Xc hX hc) := by
  let Z := gffStructureL2Family X Xc hX hc
  have he : exteriorPinnedTestL2 P X Xc hX hc R hR f =
      Z (Sum.inr f)-(∫ z : ℂ, f z) • Z (Sum.inl (0,-Real.log R)) := by
    apply Lp.ext
    filter_upwards [exteriorPinnedTestL2_ae_eq P X Xc hX hc R hR f,
      gffStructureL2Family_ae_eq X Xc hX hc (Sum.inr f),
      gffStructureL2Family_ae_eq X Xc hX hc (Sum.inl (0,-Real.log R)),
      Lp.coeFn_smul (∫ z : ℂ, f z) (Z (Sum.inl (0,-Real.log R))),
      Lp.coeFn_sub (Z (Sum.inr f)) _] with ω hy hf hp hs hsub
    rw [hsub,Pi.sub_apply,hs,Pi.smul_apply,smul_eq_mul]
    rw [hf,hp,hy]
    unfold exteriorPinnedEvaluation
    simp only [Sum.elim_inl,Sum.elim_inr]
    ring
  exact he ▸ Submodule.sub_mem _ (mem_gaussianHilbertSpan Z _)
    (Submodule.smul_mem _ _ (mem_gaussianHilbertSpan Z _))

/-- The actual pointwise Poisson limit stays in the original circle-and-test Gaussian span. -/
theorem poissonFamilyL2_mem_original_gaussianHilbertSpan {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R hR ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (z : ℂ) : poissonFamilyL2 P c ρ V hV z ∈ gaussianHilbertSpan (gffStructureL2Family X Xc hX hc) := by
  by_cases hz : z ∈ ball c ρ
  · rw [poissonFamilyL2,dite_eq_left hz]
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (tendsto_toLp_of_eLpNorm_sub
      (fun k => exteriorPinnedEvaluation_memLp X Xc hX hc R hR _)
      _ (hlim z hz))
    exact Eventually.of_forall (fun k => exteriorPinnedTestL2_mem_original_gaussianHilbertSpan P X Xc hX hc R hR _)
  · simp only [poissonFamilyL2,dite_eq_right hz]
    exact Submodule.zero_mem _

/-- All single-disk harmonic and original test generators belong to the shared original span. -/
theorem poissonTestFamilyL2_gaussianHilbertSpan_le_original {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hε : 0 < ε)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R hR ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0)) :
    gaussianHilbertSpan (poissonTestFamilyL2 P X Xc hX hc c R ρ hR V hV) ≤
      gaussianHilbertSpan (gffStructureL2Family X Xc hX hc) := by
  apply gaussianHilbertSpan_le_of_mem P
  intro t
  cases t with
  | inl z => exact poissonFamilyL2_mem_original_gaussianHilbertSpan P X Xc hX hc c R ρ ε hR hρ hε V hV hlim _
  | inr f => exact exteriorPinnedTestL2_mem_original_gaussianHilbertSpan P X Xc hX hc R hR f

/-- All completed disk variables share the original circle-and-test Gaussian span. -/
theorem dirichletCompletedL2Map_mem_original_gaussianHilbertSpan {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (u : Lp ℝ 2 (volume.restrict (ball c ρ))) :
    dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU u ∈ gaussianHilbertSpan (gffStructureL2Family X Xc hX hc) :=
  poissonTestFamilyL2_gaussianHilbertSpan_le_original P X Xc hX hc c R ρ ε (by linarith) hρ hε V hV hlim
    (dirichletCompletedL2Map_mem_gaussianHilbertSpan P X Xc hX hc c R ρ ε hR hρ hε hpin V hV hmean hU hcov hlim u)

/-- Finite test processes with a literal global complementary block, in random L². -/
def finiteMarkovTestL2Family {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (Y : TestFn → Lp ℝ 2 P) (D : Fin n → TestFn → Lp ℝ 2 P) :
    Option (Fin n) → TestFn → Lp ℝ 2 P :=
  fun j f => match j with
    | none => Y f-∑ i, D i f
    | some i => D i f

/-- Exact Green mixed covariance and zero cross-disk covariance make each block orthogonal to the complement. -/
theorem finiteMarkovTestL2Family_covariance_complement_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : TestFn → Lp ℝ 2 P)
    (D : Fin n → TestFn → Lp ℝ 2 P)
    (hself : ∀ i f g, covariance (D i f) (Y g) P = covariance (D i f) (D i g) P)
    (hcross : ∀ i j, i ≠ j → ∀ f g, covariance (D i f) (D j g) P = 0)
    (i : Fin n) (f g : TestFn) :
    covariance (D i f) (finiteMarkovTestL2Family P Y D none g) P = 0 := by
  classical
  change covariance (D i f) (⇑(Y g-∑ j, D j g)) P = 0
  rw [covariance_L2_sub_right]
  conv_lhs => rhs; equals ∑ j, covariance (D i f) (D j g) P =>
    rw [covariance_L2_eq]
    simp_rw [covariance_L2_eq]
    rw [inner_sum]
    conv_lhs => arg 2; arg 2; equals ∑ j, ∫ ω, D j g ω ∂P =>
      rw [integral_congr_ae (Lp.coeFn_fun_finsetSum Finset.univ (fun j => D j g))]
      exact integral_finsetSum Finset.univ (fun j _ => (Lp.memLp (D j g)).integrable (by norm_num))
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · rw [hself,sub_self]
  · grind
  · grind

/-- A covariance vanishes at an L² limit if it vanishes throughout the approximating sequence. -/
theorem covariance_L2_limit_right_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U V : Lp ℝ 2 P) (W : ℕ → Lp ℝ 2 P)
    (hW : Tendsto W atTop (𝓝 V)) (hzero : ∀ k, covariance U (W k) P = 0) :
    covariance U V P = 0 := by
  have ht := tendsto_covariance_of_tendsto_L2 (U := fun _ : ℕ => U) tendsto_const_nhds hW
  rw [funext hzero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- A collar about one center avoids the closed disk of a separated center. -/
theorem tsupport_canonicalPoissonCollarTest_exterior_other (c d z : ℂ) (ρ ε δ : ℝ)
    (hρ : 0 < ρ) (hε : 0 < ε) (hεδ : ε < δ)
    (hsep : 2*ρ+δ ≤ dist c d) (hz : z ∈ ball d ρ) (k : ℕ) :
    tsupport (canonicalPoissonCollarTest d z ρ ε hρ hε hz k) ⊆ (closedBall c ρ)ᶜ := by
  intro w hw hc
  have hd : dist w d < ρ+ε := by
    simpa [dist_eq_norm] using (tsupport_poissonCollarValue_annulus d z ρ (ε/(k+1)) hρ hz
      (poissonCollarDensity ε hε k) (tsupport_poissonCollarDensity_subset ε hε k) hw).2.trans_le (add_le_add_right (poissonCollarWidth_le ε hε k) ρ)
  have hc' : dist w c ≤ ρ := hc
  have ht := dist_triangle c w d
  rw [dist_comm c w] at ht
  linarith

/-- Vanishing on a dense family of interior restrictions makes every completed test orthogonal. -/
theorem covariance_completed_disk_map_zero_of_interior {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (T : Lp ℝ 2 (volume.restrict (ball c ρ)) →L[ℝ] Lp ℝ 2 P) (W : Lp ℝ 2 P)
    (hzero : ∀ g : TestFn, tsupport g ⊆ ball c ρ → covariance W (T (diskTestRestrictionL2 c ρ g)) P = 0)
    (f : TestFn) : covariance W (T (diskTestRestrictionL2 c ρ f)) P = 0 := by
  obtain ⟨g,hg,hlim⟩ := exists_interior_test_restriction_approx c ρ hρ f
  exact covariance_L2_limit_right_eq_zero P W _ (fun k => T (diskTestRestrictionL2 c ρ (g k)))
    (T.continuous.tendsto _ |>.comp hlim) (fun k => hzero (g k) (hg k))

/-- Orthogonality to every point of a harmonic family passes through compact test integration. -/
theorem covariance_poissonTestIntegralL2_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℂ) (ρ : ℝ)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (W : Lp ℝ 2 P) (hzero : ∀ z, covariance W (poissonFamilyL2 P c ρ V hV z) P = 0)
    (f : TestFn) (hf : tsupport f ⊆ ball c ρ) :
    covariance W (poissonTestIntegralL2 P c ρ V hV f) P = 0 := by
  rw [covariance_comm,poissonTestIntegralL2_covariance P c ρ V hV hmean hU f hf]
  simp [← covariance_comm,hzero,mul_zero,integral_zero]

/-- Completed Dirichlet tests on separated disks have exactly zero cross covariance. -/
theorem dirichletCompletedL2Map_separated_covariance_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℂ) (R ρ ε : ℝ) (hR : 1 < R) (hρ : 0 < ρ) (hε : 0 < ε) (hpin : ‖c‖+ρ ≤ R)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hmean : ∀ z ∈ ball c ρ, (∫ ω, V ω z ∂P) = 0)
    (hU : ContinuousOn (poissonFamilyL2 P c ρ V hV) (ball c ρ))
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (hlim : ∀ z (hz : z ∈ ball c ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest c z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
    (d : ℂ) (hpinD : ‖d‖+ρ ≤ R) (δ : ℝ) (hδ : 0 < δ) (hεδ : ε < δ)
    (hsep : 2*ρ+δ ≤ dist c d)
    (W : Ω → ℂ → ℝ) (hW : ∀ z ∈ ball d ρ, MemLp (W · z) 2 P)
    (hmeanW : ∀ z ∈ ball d ρ, (∫ ω, W ω z ∂P) = 0)
    (hUW : ContinuousOn (poissonFamilyL2 P d ρ W hW) (ball d ρ))
    (hcovW : ∀ z w, z ∈ ball d ρ → w ∈ ball d ρ →
      covariance (W · z) (W · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-d)*star (w-d)‖)
    (hlimW : ∀ z (hz : z ∈ ball d ρ), Tendsto (fun k => eLpNorm
      (fun ω => exteriorPinnedEvaluation X Xc R (by linarith) ω
        (canonicalPoissonCollarTest d z ρ ε hρ hε hz k)-W ω z) 2 P) atTop (𝓝 0))
    (f g : TestFn) :
    covariance
      (dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU (diskTestRestrictionL2 c ρ f))
      (dirichletCompletedL2Map P X Xc hX hc d R ρ (by linarith) W hW hUW (diskTestRestrictionL2 d ρ g)) P = 0 := by
  /- A pointwise harmonic collar limit is orthogonal to any variable orthogonal to exterior tests. -/
  have covariance_poissonFamilyL2_zero_of_exterior_tests (hR : 0 < R) (hρ : 0 < ρ) (hε : 0 < ε)
      (hεδ : ε < δ) (hsep : 2*ρ+δ ≤ dist c d) (V : Ω → ℂ → ℝ)
      (hV : ∀ z ∈ ball d ρ, MemLp (V · z) 2 P)
      (hlim : ∀ z (hz : z ∈ ball d ρ), Tendsto (fun k => eLpNorm
        (fun ω => exteriorPinnedEvaluation X Xc R hR ω
          (canonicalPoissonCollarTest d z ρ ε hρ hε hz k)-V ω z) 2 P) atTop (𝓝 0))
      (W : Lp ℝ 2 P)
      (hzero : ∀ f : TestFn, tsupport f ⊆ (closedBall c ρ)ᶜ →
        covariance W (exteriorPinnedTestL2 P X Xc hX hc R hR f) P = 0) (z : ℂ) :
      covariance W (poissonFamilyL2 P d ρ V hV z) P = 0 := by
    let _ := hX.1
    by_cases hz : z ∈ ball d ρ
    · rw [poissonFamilyL2,dite_eq_left hz]
      apply covariance_L2_limit_right_eq_zero P W _
        (fun k => exteriorPinnedTestL2 P X Xc hX hc R hR (canonicalPoissonCollarTest d z ρ ε hρ hε hz k))
      · exact tendsto_toLp_of_eLpNorm_sub
          _
          _ (hlim z hz)
      · intro k
        exact hzero _ (tsupport_canonicalPoissonCollarTest_exterior_other c d z ρ ε δ hρ hε hεδ hsep hz k)
    · simp only [poissonFamilyL2, dite_eq_right hz, covariance_L2_eq, inner_zero_right]
      simp
  let _ := hX.1
  let T := dirichletCompletedL2Map P X Xc hX hc c R ρ (by linarith) V hV hU
  have hext : ∀ t : TestFn, tsupport t ⊆ (closedBall c ρ)ᶜ →
      covariance (T (diskTestRestrictionL2 c ρ f))
        (exteriorPinnedTestL2 P X Xc hX hc R (by linarith) t) P = 0 := by
    intro t ht
    exact dirichletCompletedL2Map_exterior_covariance_zero P X Xc hX hc c R ρ ε hR hρ hε hpin
      V hV hmean hU hcov hlim f t ht
  apply covariance_completed_disk_map_zero_of_interior P d ρ hρ (dirichletCompletedL2Map P X Xc hX hc d R ρ (by linarith) W hW hUW) (T _) _ g
  intro t ht
  rw [dirichletCompletedL2Map_apply_interior P X Xc hX hc d R ρ ε hR hρ hε hpinD
      W hW hmeanW hUW hcovW hlimW t ht,
    dirichletResidualL2, covariance_L2_sub_right, hext t (by
      intro z hz
      exact interior_disk_subset_exterior_closed_disk d c ρ δ hδ (by simpa [dist_comm] using hsep) (ht hz)), covariance_poissonTestIntegralL2_zero P d ρ W hW hmeanW hUW _ (covariance_poissonFamilyL2_zero_of_exterior_tests
      (by linarith) hρ hε hεδ hsep W hW hlimW _ hext) t ht,
    sub_self]

/-- Coordinatewise versions of the finite Gaussian family retain joint Gaussianity. -/
theorem finiteMarkovVersion_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (Y : TestFn → Lp ℝ 2 P) (D : Fin n → TestFn → Lp ℝ 2 P)
    (U : Option (Fin n) → TestFn → Ω → ℝ)
    (hG : IsGaussianProcess (fun p : (_j : Option (Fin n)) × TestFn =>
      ⇑(finiteMarkovTestL2Family P Y D p.1 p.2)) P)
    (hU : ∀ j f, U j f =ᵐ[P] ⇑(finiteMarkovTestL2Family P Y D j f)) :
    IsGaussianProcess (fun p : (_j : Option (Fin n)) × TestFn => U p.1 p.2) P :=
  hG.congr (fun p => (hU p.1 _).symm)

/-- Exact coordinatewise versions of the orthogonal blocks are mutually independent. -/
theorem finiteMarkovVersion_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : TestFn → Lp ℝ 2 P)
    (D : Fin n → TestFn → Lp ℝ 2 P) (U : Option (Fin n) → TestFn → Ω → ℝ)
    (hG : IsGaussianProcess (fun p : (_j : Option (Fin n)) × TestFn =>
      ⇑(finiteMarkovTestL2Family P Y D p.1 p.2)) P)
    (hU : ∀ j f, U j f =ᵐ[P] ⇑(finiteMarkovTestL2Family P Y D j f))
    (hself : ∀ i f g, covariance (D i f) (Y g) P = covariance (D i f) (D i g) P)
    (hcross : ∀ i j, i ≠ j → ∀ f g, covariance (D i f) (D j g) P = 0) :
    iIndepFun (fun j ω f => U j f ω) P := by
  apply (finiteMarkovVersion_isGaussianProcess P Y D U hG hU).iIndepFun_of_covariance_eq_zero
    (fun j f => ((Lp.memLp (finiteMarkovTestL2Family P Y D j f)).ae_eq (hU j f).symm).aemeasurable)
  intro j k hjk f g
  rw [covariance_congr_ae (hU j f) (hU k g)]
  cases j with
  | none =>
    cases k with
    | none => exact (hjk rfl).elim
    | some i =>
      rw [covariance_comm]
      exact finiteMarkovTestL2Family_covariance_complement_zero P Y D hself hcross i g f
  | some i =>
    cases k with
    | none => exact finiteMarkovTestL2Family_covariance_complement_zero P Y D hself hcross i f g
    | some j => exact hcross i j (fun he => hjk (congrArg some he)) f g

/-- Open-union exterior tests have zero disk Green pairing, including boundary contact. -/
theorem diskGreenCovariance_eq_zero_of_exterior_union {n : ℕ} (c : Fin n → ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (i : Fin n) (f g : TestFn)
    (hg : tsupport g ⊆ (⋃ j, ball (c j) ρ)ᶜ) : diskGreenCovariance (c i) ρ hρ f g = 0 := by
  rw [diskGreenCovariance_symm]
  exact diskGreenCovariance_eq_zero_of_eqOn_zero _ ρ hρ g f
    (by
        intro z hz
        by_contra hne
        exact hg (subset_closure hne) (mem_iUnion.mpr ⟨i,hz⟩))

/-- A finite family of Dirichlet versions is independent of any orthogonal original test family. -/
theorem finiteDirichletVersion_indep_pinned {Ω I J : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : I → Lp ℝ 2 P)
    (hZ : IsGaussianProcess (fun i => ⇑(Z i)) P)
    (D : Fin n → TestFn → Lp ℝ 2 P) (Y : J → Lp ℝ 2 P)
    (hD : ∀ i f, D i f ∈ gaussianHilbertSpan Z) (hY : ∀ j, Y j ∈ gaussianHilbertSpan Z)
    (U : Fin n → TestFn → Ω → ℝ) (V : J → Ω → ℝ)
    (hU : ∀ i f, U i f =ᵐ[P] ⇑(D i f)) (hV : ∀ j, V j =ᵐ[P] ⇑(Y j))
    (hzero : ∀ i f j, covariance (D i f) (Y j) P = 0) :
    IndepFun (fun ω (p : Fin n × TestFn) => U p.1 p.2 ω) (fun ω j => V j ω) P := by
  let W : (Fin n × TestFn) ⊕ J → Lp ℝ 2 P := Sum.elim (fun p => D p.1 p.2) Y
  have hW : IsGaussianProcess (fun t => ⇑(W t)) P := by
    apply isGaussianProcess_of_mem_gaussianHilbertSpan hZ
    intro t
    cases t with
    | inl p => grind
    | inr j => exact hY j
  have hraw : IsGaussianProcess (Sum.elim (fun p : Fin n × TestFn => U p.1 p.2) V) P := by
    apply hW.congr
    intro t
    cases t with
    | inl p => exact (hU _ _).symm
    | inr j => exact (hV j).symm
  apply hraw.indepFun_of_covariance_eq_zero
    (fun p => ((Lp.memLp (D p.1 p.2)).ae_eq (hU _ _).symm).aemeasurable)
    (fun j => ((Lp.memLp (Y j)).ae_eq (hV j).symm).aemeasurable)
  intro p j
  exact covariance_congr_ae (hU p.1 p.2) (hV j) ▸ hzero _ _ j

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal Topology

/-!
# Uniform harmonic exponential moments

Inner-circle Poisson averaging and Jensen's inequality bound compact harmonic
exponentials by boundary moments. A quadratic inequality handles correlated
restoration and harmonic variables using only their centered Gaussian marginal
laws. The explicit constant depends on the fixed radii and moment order, before
any realization or center choice, and applies to the actual Poisson family.
-/

/-- The two signed exponentials dominate the exponential of an absolute value. -/
theorem exp_mul_abs_le_exp_add (l x : ℝ) :
    Real.exp (l*|x|) ≤ Real.exp (l*x)+Real.exp (-l*x) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    bound
  · rw [abs_of_neg (lt_of_not_ge hx)]
    conv_lhs => rhs; equals -l*x => ring
    bound

/-- Centered scalar Gaussian exponential moments with their actual variance. -/
theorem gaussian_centered_mgf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Ω → ℝ) (hU : HasGaussianLaw U P) (hmean : (∫ ω, U ω ∂P) = 0) (l : ℝ) :
    (∫ ω, Real.exp (l*U ω) ∂P) = Real.exp (variance U P*l^2/2) := by
  have hm := mgf_gaussianReal ⟨hU.aemeasurable,hU.map_eq_gaussianReal⟩ l
  rw [hmean,zero_mul,zero_add,Real.coe_toNNReal _ (variance_nonneg U P)] at hm
  exact hm

/-- Both signed scalar Gaussian exponential moments are integrable. -/
theorem gaussian_integrable_exp_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Ω → ℝ) (hU : HasGaussianLaw U P) (l : ℝ) :
    Integrable (fun ω => Real.exp (l*U ω)) P := by
  let _ := hU.isProbabilityMeasure
  apply mgf_pos_iff.mp
  rw [mgf_gaussianReal (⟨hU.aemeasurable,hU.map_eq_gaussianReal⟩ :
    HasLaw U (gaussianReal (∫ ω, U ω ∂P) (variance U P).toNNReal) P)]
  positivity

/-- Continuous functions on an almost surely compact support are integrable under finite laws. -/
theorem integrable_of_continuousOn_ae_compact {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ] (K : Set E)
    (hK : IsCompact K) (f : E → ℝ) (hf : Measurable f) (hcont : ContinuousOn f K)
    (hmem : ∀ᵐ x ∂μ, x ∈ K) : Integrable f μ := by
  obtain ⟨C,hC⟩ := (hK.image_of_continuousOn hcont).isBounded.exists_norm_le
  apply (integrable_const C).mono' hf.aestronglyMeasurable
  filter_upwards [hmem] with x hx
  exact hC _ (mem_image_of_mem f hx)
/-- Pullback of an interior continuous function to a smaller circle is continuous. -/
theorem continuousOn_innerCircle_pullback (c : ℂ) (ρ b : ℝ) (hb : 0 < b) (hbρ : b < ρ)
    (f : ℂ → ℝ) (hf : ContinuousOn f (ball c ρ)) :
    ContinuousOn (fun u => f (c+b • u)) (sphere 0 1) := by
  apply hf.comp (by fun_prop)
  intro u hu
  rw [mem_ball_iff_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hb]
  rw [show ‖u‖ = 1 by simpa using hu, mul_one]
  exact hbρ

/-- Every measurable observable continuous near the smaller circle is integrable for its Poisson law. -/
theorem integrable_innerCircle_unitPoissonMeasure (c z : ℂ) (ρ b : ℝ)
    (hb : 0 < b) (hbρ : b < ρ) (hz : z ∈ ball c b)
    (f : ℂ → ℝ) (hfm : Measurable f) (hfc : ContinuousOn f (ball c ρ)) :
    Integrable (fun u => f (c+b • u)) (unitPoissonMeasure c b z) := by
  /- The angular Poisson probability stays on the unit circle. -/
  have ae_norm_unitPoissonMeasure : ∀ᵐ u ∂unitPoissonMeasure c b z, ‖u‖ = 1 := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_norm_sub_center_circleMeasure 0 0] with u hu
    simpa using hu
  let _ := unitPoissonMeasure_isProbability c z b hb hz
  apply integrable_of_continuousOn_ae_compact _ _
    (isCompact_sphere 0 1) _ (hfm.comp (by fun_prop))
    (continuousOn_innerCircle_pullback c ρ b hb hbρ f hfc)
  filter_upwards [ae_norm_unitPoissonMeasure] with u hu
  simpa using hu

/-- Jensen's inequality for a literal inner-circle Poisson law. -/
theorem exp_mul_poisson_average_le (c z : ℂ) (ρ b : ℝ)
    (hb : 0 < b) (hbρ : b < ρ) (hz : z ∈ ball c b)
    (f : ℂ → ℝ) (hfm : Measurable f) (hfc : ContinuousOn f (ball c ρ)) (l : ℝ) :
    Real.exp (l*(∫ u, f (c+b • u) ∂unitPoissonMeasure c b z)) ≤
      ∫ u, Real.exp (l*f (c+b • u)) ∂unitPoissonMeasure c b z := by
  let _ := unitPoissonMeasure_isProbability c z b hb hz
  have hconv : ConvexOn ℝ univ (fun x => Real.exp (l*x)) := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ α β hα hβ hsum
    change Real.exp (l*(α*x+β*y)) ≤ α*Real.exp (l*x)+β*Real.exp (l*y)
    conv_lhs => arg 1; equals α*(l*x)+β*(l*y) => ring
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) hα hβ hsum
  exact hconv.map_integral_le (by fun_prop) isClosed_univ (ae_of_all _ (fun _ => mem_univ _))
    (integrable_innerCircle_unitPoissonMeasure c z ρ b hb hbρ hz f hfm hfc)
    (integrable_innerCircle_unitPoissonMeasure c z ρ b hb hbρ hz
      (fun v => Real.exp (l*f v)) (by fun_prop) (by fun_prop))

/-- Continuous inner-circle observables are integrable under unweighted angular probability. -/
theorem integrable_innerCircle_circleMeasure (c : ℂ) (ρ b : ℝ) (hb : 0 < b) (hbρ : b < ρ)
    (f : ℂ → ℝ) (hfm : Measurable f) (hfc : ContinuousOn f (ball c ρ)) :
    Integrable (fun u => f (c+b • u)) (circleMeasure 0 0) := by
  let _ := circleMeasure_isProbability 0 0
  apply integrable_of_continuousOn_ae_compact _ _
    (isCompact_sphere 0 1) _ (hfm.comp (by fun_prop))
    (continuousOn_innerCircle_pullback c ρ b hb hbρ f hfc)
  filter_upwards [ae_norm_sub_center_circleMeasure 0 0] with u hu
  simpa using hu

/-- A signed exponential on the boundary is bounded by the absolute exponential times the uniform weight. -/
theorem integral_unitPoisson_exp_le_uniform (c z : ℂ) (ρ b a : ℝ)
    (hb : 0 < b) (hbρ : b < ρ) (hab : a < b) (hz : z ∈ closedBall c a)
    (f : ℂ → ℝ) (hfm : Measurable f) (hfc : ContinuousOn f (ball c ρ))
    (l t : ℝ) (ht : |t| ≤ l) :
    (∫ u, Real.exp (t*f (c+b • u)) ∂unitPoissonMeasure c b z) ≤
      b^2/(b-a)^2*(∫ u, Real.exp (l*|f (c+b • u)|) ∂circleMeasure 0 0) := by
  let _ := circleMeasure_isProbability 0 0
  have hz' := closedBall_subset_ball hab hz
  rw [integral_unitPoissonMeasure c z b hb hz',← integral_const_mul]
  apply integral_mono_ae
  · have hi := integrable_innerCircle_unitPoissonMeasure c z ρ b hb hbρ hz'
      (fun v => Real.exp (t*f v)) (by fun_prop) (by fun_prop)
    rw [unitPoissonMeasure,integrable_withDensity_iff_integrable_smul'
      (measurable_unitPoissonWeight c z b).ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at hi
    simpa [ENNReal.toReal_ofReal (unitPoissonWeight_nonneg c z _ b hb hz'),smul_eq_mul] using hi
  · exact (integrable_innerCircle_circleMeasure c ρ b hb hbρ
      (fun v => Real.exp (l*|f v|)) (by fun_prop) (by fun_prop)).const_mul _
  · filter_upwards [ae_norm_sub_center_circleMeasure 0 0] with u hu
    exact mul_le_mul (unitPoissonWeight_le c z u b a hb hab (mem_closedBall_iff_norm.mp hz) (by simpa using hu))
      (Real.exp_le_exp.mpr (calc
        _ ≤ |t*f (c+b • u)| := le_abs_self _
        _ = |t| * |f (c+b • u)| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right ht (abs_nonneg _))) (Real.exp_pos _).le (div_nonneg (sq_nonneg _) (sq_nonneg _))

/-- An inner-circle boundary exponential controls the harmonic exponential uniformly on compact disks. -/
theorem exp_abs_harmonic_le_innerCircle (c z : ℂ) (ρ b a : ℝ)
    (hb : 0 < b) (hbρ : b < ρ) (hab : a < b) (hz : z ∈ closedBall c a)
    (f : ℂ → ℝ) (hfm : Measurable f)
    (hfh : InnerProductSpace.HarmonicOnNhd f (ball c ρ)) (hfc : ContinuousOn f (ball c ρ))
    (l : ℝ) (hl : 0 ≤ l) :
    Real.exp (l*|f z|) ≤ 2*(b^2/(b-a)^2)*
      (∫ u, Real.exp (l*|f (c+b • u)|) ∂circleMeasure 0 0) := by
  have hz' := closedBall_subset_ball hab hz
  have hj t := exp_mul_poisson_average_le c z ρ b hb hbρ hz' f hfm hfc t
  rw [show (∫ u, f (c+b • u) ∂unitPoissonMeasure c b z) = f z by
      rw [integral_unitPoissonMeasure c z b hb hz',
        integral_unitPoissonWeight_mul_eq_circleAverage c z b hb f hfm]
      exact (hfh.mono (closedBall_subset_ball hbρ)).circleAverage_poissonKernel_smul hz'] at hj
  have ht := (exp_mul_abs_le_exp_add l _).trans (add_le_add ((hj l).trans (integral_unitPoisson_exp_le_uniform c z ρ b a hb hbρ hab hz f hfm hfc l l (by rw [abs_of_nonneg hl]))) ((hj (-l)).trans (integral_unitPoisson_exp_le_uniform c z ρ b a hb hbρ hab hz f hfm hfc l _ (by rw [abs_neg,abs_of_nonneg hl]))))
  linarith

/-- A deterministic variance upper bound gives a realization-independent absolute moment bound. -/
theorem gaussian_lintegral_exp_abs_le_of_variance_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Ω → ℝ) (hU : HasGaussianLaw U P)
    (hmean : (∫ ω, U ω ∂P) = 0) (v : ℝ) (hv : variance U P ≤ v) (l : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (l*|U ω|)) ∂P) ≤ ENNReal.ofReal (2*Real.exp (v*l^2/2)) := by
  /- Exponential absolute Gaussian moments have an explicit finite bound. -/
  have gaussian_lintegral_exp_abs_le :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (l*|U ω|)) ∂P) ≤
        ENNReal.ofReal (2*Real.exp (variance U P*l^2/2)) := by
    refine le_of_le_of_eq (b := ENNReal.ofReal (∫ ω, Real.exp (l*U ω)+Real.exp (-l*U ω) ∂P)) ?_ ?_
    · exact le_of_le_of_eq (lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal (exp_mul_abs_le_exp_add l (U ω)))) (ofReal_integral_eq_lintegral_ofReal ((gaussian_integrable_exp_mul P U hU l).add (gaussian_integrable_exp_mul P U hU (-l))) (ae_of_all _ (fun ω => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))).symm
    rw [integral_add (gaussian_integrable_exp_mul P U hU l) (gaussian_integrable_exp_mul P U hU (-l)),
      gaussian_centered_mgf P U hU hmean l,gaussian_centered_mgf P U hU hmean (-l),neg_sq]
    congr 1
    ring
  apply (gaussian_lintegral_exp_abs_le).trans
  gcongr

/-- A quadratic estimate controls correlated positive exponential factors. -/
theorem exp_mul_exp_le_doubled_add (x y : ℝ) :
    Real.exp x*Real.exp y ≤ Real.exp (2*x)+Real.exp (2*y) := by
  have he (t : ℝ) : Real.exp (2*t) = Real.exp t^2 := by
    rw [two_mul,Real.exp_add,pow_two]
  rw [he,he]
  nlinarith

/-- Two centered Gaussian marginal laws suffice to bound their correlated absolute exponential product. -/
theorem gaussian_product_lintegral_exp_abs_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U V : Ω → ℝ) (hU : HasGaussianLaw U P) (hV : HasGaussianLaw V P)
    (hmeanU : (∫ ω, U ω ∂P) = 0) (hmeanV : (∫ ω, V ω ∂P) = 0)
    (u v : ℝ) (hu : variance U P ≤ u) (hv : variance V P ≤ v) (l : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (l*|U ω|))*ENNReal.ofReal (Real.exp (l*|V ω|)) ∂P) ≤
      ENNReal.ofReal (2*(Real.exp (u*(2*l)^2/2)+Real.exp (v*(2*l)^2/2))) := by
  trans ∫⁻ ω, ENNReal.ofReal (Real.exp ((2*l)*|U ω|))+ENNReal.ofReal (Real.exp ((2*l)*|V ω|)) ∂P
  · apply lintegral_mono
    intro ω
    simp [← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    simpa [mul_assoc] using exp_mul_exp_le_doubled_add _ _
  refine le_of_eq_of_le (lintegral_add_left' ((continuous_abs.measurable.comp_aemeasurable hU.aemeasurable).const_mul (2*l) |>.exp.ennreal_ofReal) _) ?_
  refine le_of_le_of_eq (add_le_add (gaussian_lintegral_exp_abs_le_of_variance_le P U hU hmeanU u hu _)
    (gaussian_lintegral_exp_abs_le_of_variance_le P V hV hmeanV v hv _)) ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The absolute exponential of a measurable real observable is measurable. -/
theorem measurable_ofReal_exp_mul_abs {E : Type*} [MeasurableSpace E]
    (U : E → ℝ) (hU : Measurable U) (l : ℝ) :
    Measurable (fun x => ENNReal.ofReal (Real.exp (l*|U x|))) := by
  fun_prop

/-- Explicit compact harmonic moment constant from two marginal variances. -/
def harmonicMomentBound (b a u v l : ℝ) : ℝ :=
  4*(b^2/(b-a)^2)*(Real.exp (u*(2*l)^2/2)+Real.exp (v*(2*l)^2/2))

/-- The deterministic harmonic moment constant is strictly positive. -/
theorem harmonicMomentBound_pos (b a u v l : ℝ) (hb : 0 < b) (hab : a < b) :
    0 < harmonicMomentBound b a u v l := by
  unfold harmonicMomentBound
  positivity

/-- Uniform exponential compact supremum moments need only centered Gaussian marginal boundary laws. -/
theorem harmonic_lintegral_exp_sup_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (c : ℂ) (ρ b a : ℝ)
    (hb : 0 < b) (hbρ : b < ρ) (hab : a < b)
    (U : Ω → ℝ) (hUm : Measurable U) (hUg : HasGaussianLaw U P)
    (hUmean : (∫ ω, U ω ∂P) = 0) (u : ℝ) (hUvar : variance U P ≤ u)
    (V : Ω → ℂ → ℝ) (hVm : Measurable (fun p : Ω × ℂ => V p.1 p.2))
    (hVh : ∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (V ω) (ball c ρ) ∧ ContinuousOn (V ω) (ball c ρ))
    (v : ℝ) (hVboundary : ∀ w : ℂ, ‖w‖ = 1 →
      HasGaussianLaw (V · (c+b • w)) P ∧
      (∫ ω, V ω (c+b • w) ∂P) = 0 ∧ variance (V · (c+b • w)) P ≤ v)
    (l : ℝ) (hl : 0 < l) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (l*|U ω|))*
      ⨆ z ∈ closedBall c a, ENNReal.ofReal (Real.exp (l*|V ω z|)) ∂P) ≤
      ENNReal.ofReal (harmonicMomentBound b a u v l) := by
  let _ := circleMeasure_isProbability 0 0
  let K := 2*(b^2/(b-a)^2)
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (sq_nonneg _))
  let F : Ω → ℂ → ℝ≥0∞ := fun ω w =>
    ENNReal.ofReal (Real.exp (l*|U ω|))*ENNReal.ofReal (Real.exp (l*|V ω (c+b • w)|))
  have hsup : ∀ᵐ ω ∂P, (⨆ z ∈ closedBall c a, ENNReal.ofReal (Real.exp (l*|V ω z|))) ≤
      ENNReal.ofReal K*(∫⁻ w, ENNReal.ofReal (Real.exp (l*|V ω (c+b • w)|)) ∂circleMeasure 0 0) := by
    filter_upwards [hVh] with ω hω
    have hm : Measurable (V ω) := hVm.comp (measurable_const.prodMk measurable_id)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_innerCircle_circleMeasure c ρ b hb hbρ
      (fun z => Real.exp (l*|V ω z|)) (by fun_prop) (Real.continuous_exp.comp_continuousOn (hω.2.abs.const_mul l))) (ae_of_all _ (fun _ => (Real.exp_pos _).le)),
      ← ENNReal.ofReal_mul hK]
    apply iSup_le
    intro z
    apply iSup_le
    intro hz
    exact ENNReal.ofReal_le_ofReal
      (exp_abs_harmonic_le_innerCircle c z ρ b a hb hbρ hab hz _ hm hω.1 hω.2 l hl.le)
  have hboundary : (∫⁻ w, ∫⁻ ω, F ω w ∂P ∂circleMeasure 0 0) ≤
      ENNReal.ofReal (2*(Real.exp (u*(2*l)^2/2)+Real.exp (v*(2*l)^2/2))) := by
    calc
      _ ≤ ∫⁻ _w, ENNReal.ofReal (2*(Real.exp (u*(2*l)^2/2)+Real.exp (v*(2*l)^2/2))) ∂circleMeasure 0 0 := by
        apply lintegral_mono_ae
        filter_upwards [ae_norm_sub_center_circleMeasure 0 0] with w hw
        obtain ⟨hg,hm,hvar⟩ := hVboundary w (by simpa using hw)
        exact gaussian_product_lintegral_exp_abs_le P U _
          hUg hg hUmean hm u v hUvar hvar l
      _ = _ := by simp
  trans ∫⁻ ω, ENNReal.ofReal K*(∫⁻ w, F ω w ∂circleMeasure 0 0) ∂P
  · apply lintegral_mono_ae
    filter_upwards [hsup] with ω hω
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_right hω _).trans_eq (by ac_rfl)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_lintegral_swap ((measurable_ofReal_exp_mul_abs (fun p : Ω × ℂ => U p.1)
    (hUm.comp measurable_fst) l).mul (measurable_ofReal_exp_mul_abs (fun p : Ω × ℂ => V p.1 (c+b • p.2))
    (by fun_prop) l)).aemeasurable]
  refine le_of_le_of_eq (mul_le_mul_right hboundary _) ?_
  rw [← ENNReal.ofReal_mul hK]
  congr 1
  unfold K harmonicMomentBound
  ring

/-- The actual restoration scalar is centered Gaussian with exterior pin variance. -/
theorem equatorRestorationScalar_gaussian_mean_variance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 1 < R) :
    HasGaussianLaw (equatorRestorationScalar Xc R (by linarith)) P ∧
    (∫ ω, equatorRestorationScalar Xc R (by linarith) ω ∂P) = 0 ∧
    variance (equatorRestorationScalar Xc R (by linarith)) P = Real.log R := by
  let _ := hX.1
  obtain ⟨hg,hm⟩ := circleAverage_isGaussianProcess P X Xc hX hc
  have hae := equatorRestorationScalar_ae_eq_neg_circle X Xc hc R (by linarith)
  refine ⟨(hg.hasGaussianLaw_eval (0,-Real.log R)).fun_neg.congr hae.symm,?_,?_⟩
  · rw [integral_congr_ae hae,integral_neg,hm,neg_zero]
  · rw [variance_congr hae,variance_fun_neg,← covariance_self (hc.2.1 0 (-Real.log R)).aemeasurable,
      circleAverage_covariance_self X Xc hX hc,circleSelfEnergy_exterior_origin R hR]

/-- The exact closed harmonic covariance gives one variance on every concentric boundary circle. -/
theorem poisson_harmonic_boundary_variance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (c : ℂ) (R ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b) (hbρ : b < ρ)
    (V : Ω → ℂ → ℝ) (hV : ∀ z ∈ ball c ρ, MemLp (V · z) 2 P)
    (hcov : ∀ z w, z ∈ ball c ρ → w ∈ ball c ρ →
      covariance (V · z) (V · w) P = Real.log R+Real.log ρ-
        Real.log ‖ρ^2-(z-c)*star (w-c)‖)
    (w : ℂ) (hw : ‖w‖ = 1) :
    variance (V · (c+b • w)) P = Real.log R+Real.log ρ-Real.log (ρ^2-b^2) := by
  have hn : ‖c+b • w-c‖ = b := by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hb,hw,mul_one]
  have hz := mem_ball_iff_norm.mpr (hn.trans_lt hbρ)
  rw [← covariance_self (hV _ hz).aemeasurable,hcov _ _ hz hz,
    norm_diskGreen_numerator_self c _ ρ hρ hz,hn]

/-- A deterministic inner radius accommodates every compact target radius, including negative targets. -/
def harmonicMomentRadius (ρ a : ℝ) : ℝ := (max a 0+ρ)/2

/-- The chosen inner radius is positive and lies strictly between the target and the disk boundary. -/
theorem harmonicMomentRadius_bounds (ρ a : ℝ) (hρ : 0 < ρ) (haρ : a < ρ) :
    0 < harmonicMomentRadius ρ a ∧ a < harmonicMomentRadius ρ a ∧ harmonicMomentRadius ρ a < ρ := by
  unfold harmonicMomentRadius
  grind

/-- A moment bound preceding all realizations and disk-center choices. -/
def exteriorPinnedHarmonicMomentBound (R ρ a l : ℝ) : ℝ :=
  harmonicMomentBound (harmonicMomentRadius ρ a) a (Real.log R)
    (Real.log R+Real.log ρ-Real.log (ρ^2-(harmonicMomentRadius ρ a)^2)) l

end DOZZ.Proofs

section

/-!
# Raw circle versions and interior Banach limits

Raw evaluation L² limits have measurable coordinate versions. Continuous candidates
and countably many finite-valued parameter approximations give a jointly measurable
version in the same raw sigma algebra, with a common agreement event. Smooth annular
tests retain the original cubic energy contract and eventually lie inside the disk.
The scalar annular transport extends to Banach observables by separating duals;
radial concentration and uniform smoothing give norm convergence of circle averages.
-/

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set _root_.Metric TopologicalSpace
open scoped Topology _root_.ENNReal _root_.NNReal
namespace DOZZ.Proofs
/-- Continuous sample fields with coordinate versions in a raw sigma algebra have a joint raw version. -/
theorem exists_raw_joint_continuous_modification {Ω T : Type*} [MeasurableSpace Ω]
    [MetricSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
    (P : Measure Ω) (m0 : MeasurableSpace Ω) (F : Ω → T → ℝ)
    (hF : ∀ᵐ ω ∂P, Continuous (F ω))
    (hversion : ∀ t, ∃ g : Ω → ℝ, Measurable[m0] g ∧ g =ᵐ[P] (F · t)) :
    ∃ G : Ω → T → ℝ, Measurable[m0.prod inferInstance] (fun p : Ω × T => G p.1 p.2) ∧
      (∀ᵐ ω ∂P, ∀ t, G ω t = F ω t) := by
  choose g hgm hge using hversion
  let s : ℕ → SimpleFunc T T := stronglyMeasurable_id.approx
  let U (n : ℕ) (p : Ω × T) := g (s n p.2) p.1
  have hUm (n : ℕ) : Measurable[m0.prod inferInstance] (U n) := by
    let : MeasurableSpace Ω := m0
    have hfin : Measurable (fun p : Ω × (s n).range => g p.2.1 p.1) :=
      measurable_from_prod_countable_left (fun t => hgm t.1)
    have hm : Measurable (fun p : Ω × T =>
        (⟨s n p.2,SimpleFunc.mem_range_self _ _⟩ : (s n).range)) :=
      ((s n).measurable.comp measurable_snd).subtype_mk
    exact hfin.comp (measurable_fst.prodMk hm)
  refine ⟨(fun ω t => limUnder atTop (U · (ω,t))),?_,?_⟩
  · exact (StronglyMeasurable.limUnder (fun n => (hUm n).stronglyMeasurable)).measurable
  · have hmatch : ∀ᵐ ω ∂P, ∀ j : (n : ℕ) × (s n).range, g j.2.1 ω = F ω j.2.1 :=
      ae_all_iff.mpr (fun j => hge _)
    filter_upwards [hF,hmatch] with ω hc hm
    intro t
    apply Tendsto.limUnder_eq
    have he : (U · (ω,t)) = fun n => F ω (s n t) := by
      funext n
      exact hm ⟨n,⟨s n t,SimpleFunc.mem_range_self _ _⟩⟩
    exact he ▸ (hc.tendsto t).comp (stronglyMeasurable_id.tendsto_approx t)
/-- A literal random L² limit of raw-sigma-measurable variables has a raw measurable coordinate version. -/
theorem exists_raw_measurable_version_of_L2_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (m0 : MeasurableSpace Ω) (U : ℕ → Ω → ℝ) (V : Ω → ℝ)
    (hUm : ∀ n, Measurable[m0] (U n)) (hU : ∀ n, MemLp (U n) 2 P) (hV : MemLp V 2 P)
    (hlim : Tendsto (fun n => eLpNorm (fun ω => U n ω-V ω) 2 P) atTop (𝓝 0)) :
    ∃ g : Ω → ℝ, Measurable[m0] g ∧ g =ᵐ[P] V := by
  let : MeasurableSpace Ω := mΩ
  obtain ⟨s,_hs,hAE⟩ := (tendstoInMeasure_of_tendsto_Lp (tendsto_toLp_of_eLpNorm_sub hU hV hlim)).exists_seq_tendsto_ae'
  let g : Ω → ℝ := fun ω => limUnder atTop (fun n => U (s n) ω)
  refine ⟨g,(by
    let : MeasurableSpace Ω := m0
    exact (StronglyMeasurable.limUnder (fun n => (hUm (s n)).stronglyMeasurable)).measurable),?_⟩
  filter_upwards [hAE,(ae_all_iff.mpr (fun n => (hU (s n)).coeFn_toLp)),hV.coeFn_toLp] with ω htω hu hv
  apply Tendsto.limUnder_eq
  rw [hv] at htω
  exact htω.congr hu

/-- Every distribution test evaluation is measurable for its literal raw evaluation sigma algebra. -/
theorem measurable_raw_distribution_eval {Ω : Type*} (D : Ω → Distr) (f : TestFn) :
    Measurable[MeasurableSpace.comap (fun ω => fun g => D ω g) MeasurableSpace.pi]
      (D · f) :=
  (measurable_pi_apply f).comp (comap_measurable _)

/-- Raw evaluation approximants produce a raw coordinate version of their literal L² limit. -/
theorem exists_raw_distribution_limit_version {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → Distr) (f : ℕ → TestFn) (V : Ω → ℝ)
    (hD : ∀ n, MemLp (D · (f n)) 2 P) (hV : MemLp V 2 P)
    (hlim : Tendsto (fun n => eLpNorm (fun ω => D ω (f n)-V ω) 2 P) atTop (𝓝 0)) :
    ∃ g : Ω → ℝ,
      Measurable[MeasurableSpace.comap (fun ω => fun t => D ω t) MeasurableSpace.pi] g ∧
      g =ᵐ[P] V :=
  exists_raw_measurable_version_of_L2_limit P _ _ V
    (fun n => measurable_raw_distribution_eval D (f n)) hD hV hlim

/-- A translated annular probability stays within its explicit shrinking outer radius. -/
theorem circleAnnularDensity_radius_le (x : ℂ) (r : ℝ) (n : ℕ) (z : ℂ)
    (hz : circleAnnularDensity x r n z ≠ 0) :
    ‖z-x‖ ≤ Real.exp (-r)+Real.exp (-r)/(n+2) := by
  have hnear := DOZZ.annularProbabilityDensity_radius_bound n _ (by
    intro h
    exact hz (by rw [circleAnnularDensity,h,mul_zero]))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Real.exp_pos _))] at hnear
  have hup : (Real.exp (-r))⁻¹*‖z-x‖ ≤ 1+1/(n+2) := by
    grind
  have hm := mul_le_mul_of_nonneg_left hup (Real.exp_pos (-r)).le
  rw [← mul_assoc,mul_inv_cancel₀ (Real.exp_ne_zero _),one_mul] at hm
  grind

/-- The closed support of each annular density obeys the shrinking radius bound. -/
theorem tsupport_circleAnnularDensity_radius_subset (x : ℂ) (r : ℝ) (n : ℕ) :
    tsupport (circleAnnularDensity x r n) ⊆
      closedBall x (Real.exp (-r)+Real.exp (-r)/(n+2)) := by
  apply closure_minimal
  · intro z hz
    exact mem_closedBall_iff_norm.mpr (circleAnnularDensity_radius_le x r n z hz)
  · exact isClosed_closedBall

/-- Smooth circle approximants can retain the exact cubic energy contract and eventually lie inside their disk. -/
theorem exists_circleAnnular_testFn_eventually_interior (c x : ℂ) (ρ r : ℝ)
    (hx : ‖x-c‖+Real.exp (-r) < ρ) :
    ∃ f : ℕ → TestFn,
      (∀ n, tsupport (f n) ⊆ closedBall 0 (‖x‖+2*Real.exp (-r)+1)) ∧
      (∀ n z, |f n z-circleAnnularDensity x r n z| < 1/(n+2)^3) ∧
      (∀ᶠ n in atTop, tsupport (f n) ⊆ ball c ρ) := by
  classical
  obtain ⟨b,hxb,hbρ⟩ := exists_between hx
  obtain ⟨d,hbd,hdρ⟩ := exists_between hbρ
  have hb := (add_pos_of_nonneg_of_pos (norm_nonneg _) (Real.exp_pos _)).trans hxb
  let φ : ContDiffBump c := ⟨b,d,hb,hbd⟩
  obtain ⟨g,hg⟩ := exists_testFn_circleAnnular_approx x r (fun n => 1/((n : ℝ)+2)^3)
    (fun n => by positivity)
  let A : TestFn →L[ℝ] TestFn := TestFunction.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ) φ.contDiff
  let f (n : ℕ) := if tsupport (circleAnnularDensity x r n) ⊆ closedBall c b then A (g n) else g n
  have hsupport n : tsupport (A (g n)) ⊆ tsupport (g n) := by
    exact tsupport_mul_subset_left
  have hcut n : tsupport (A (g n)) ⊆ ball c ρ := tsupport_mul_subset_right.trans (φ.tsupport_eq.subset.trans (closedBall_subset_ball hdρ))
  refine ⟨f,fun n => ?_,fun n z => ?_,?_⟩
  · grind
  · by_cases hn : tsupport (circleAnnularDensity x r n) ⊆ closedBall c b
    · simp only [f,ite_eq_left hn]
      change |g n z*φ z-circleAnnularDensity x r n z| < _
      conv_lhs => arg 1; arg 2; equals circleAnnularDensity x r n z*φ z =>
        symm
        by_cases hz : circleAnnularDensity x r n z = 0
        · rw [hz,zero_mul]
        · rw [φ.one_of_mem_closedBall (hn (subset_closure hz)),mul_one]
      rw [← sub_mul, abs_mul, abs_of_nonneg φ.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg _) φ.le_one).trans_lt ((hg n).2 z)
    · simp only [f,ite_eq_right hn]
      exact (hg n).2 z
  · have eventually_circleAnnularDensity_support_inner :
        ∀ᶠ n : ℕ in atTop, tsupport (circleAnnularDensity x r n) ⊆ closedBall c b := by
      have ht : Tendsto (fun n : ℕ => Real.exp (-r)/(n+2)) atTop (𝓝 0) := by
        convert (tendsto_const_div_atTop_nhds_zero_nat (Real.exp (-r))).comp
          (tendsto_add_atTop_nat 2) using 1
        ext n
        simp only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat]
      filter_upwards [ht.eventually_lt_const (by linarith : 0 < b-(‖x-c‖+Real.exp (-r)))] with n hn
      intro z hz
      have hz' := mem_closedBall_iff_norm.mp (tsupport_circleAnnularDensity_radius_subset x r n hz)
      have htri : ‖z-c‖ ≤ ‖z-x‖+‖x-c‖ := by simpa using norm_add_le (z-x) (x-c)
      exact mem_closedBall_iff_norm.mpr (by linarith)
    filter_upwards [eventually_circleAnnularDensity_support_inner] with n hn
    simp only [f,ite_eq_left hn]
    exact hcut n

/-- Coordinate raw-sigma versions and a continuous candidate yield a literal raw joint circle version. -/
theorem exists_raw_joint_circle_modification {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (m0 : MeasurableSpace Ω) (c : ℂ) (ρ : ℝ) (F : Ω → ℂ → ℝ → ℝ)
    (hF : ∀ᵐ ω ∂P, Continuous (fun p : {p : ℂ × ℝ // ‖p.1-c‖+Real.exp (-p.2) < ρ} => F ω p.1.1 p.1.2))
    (hcoord : ∀ p : {p : ℂ × ℝ // ‖p.1-c‖+Real.exp (-p.2) < ρ},
      ∃ g : Ω → ℝ, Measurable[m0] g ∧ g =ᵐ[P] (F · p.1.1 p.1.2)) :
    ∃ Dc : Ω → ℂ → ℝ → ℝ, Measurable[m0.prod inferInstance]
      (fun p : Ω × (ℂ × ℝ) => Dc p.1 p.2.1 p.2.2) ∧
      (∀ᵐ ω ∂P, ∀ x r, ‖x-c‖+Real.exp (-r) < ρ → Dc ω x r = F ω x r) := by
  classical
  let : MeasurableSpace Ω := mΩ
  obtain ⟨G,hG,hGe⟩ := exists_raw_joint_continuous_modification P m0
    _ hF hcoord
  let Dc (ω : Ω) (x : ℂ) (r : ℝ) := if h : ‖x-c‖+Real.exp (-r) < ρ then G ω ⟨(x,r),h⟩ else 0
  refine ⟨Dc,?_,?_⟩
  · let : MeasurableSpace Ω := m0
    /- A jointly measurable field on interior circle parameters extends measurably by zero elsewhere. -/
    classical
    let S : Set (Ω × (ℂ × ℝ)) := {p | ‖p.2.1-c‖+Real.exp (-p.2.2) < ρ}
    have hbranch : Measurable (fun p : S => G p.1.1 ⟨p.1.2,p.2⟩) := hG.comp ((measurable_fst.comp measurable_subtype_coe).prodMk (measurable_snd.comp measurable_subtype_coe).subtype_mk)
    exact Measurable.dite hbranch measurable_const (by measurability)
  · filter_upwards [hGe] with ω hω
    grind

section Vector
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
/-- Bounded continuous Banach observables have circle averages continuous in radius. -/
theorem continuous_circleAverage_radius_vector (h : ℂ → E) (hh : Continuous h)
    {M : ℝ} (hb : ∀ z, ‖h z‖ ≤ M) : Continuous (fun t : ℝ => Real.circleAverage h 0 t) := by
  fun_prop

/-- Banach annular averages have the same literal radial mixture as scalar averages. -/
theorem integral_annular_smul_eq_radial_average (n : ℕ) (h : ℂ → E) (hh : Continuous h)
    {M : ℝ} (hb : ∀ z, ‖h z‖ ≤ M) :
    (∫ z, DOZZ.annularProbabilityDensity n z • h z) =
      ∫ t in Ioi (0 : ℝ), DOZZ.annularRadiusLaw n t • Real.circleAverage h 0 t := by
  have hi : Integrable (fun z => DOZZ.annularProbabilityDensity n z • h z) :=
    ((DOZZ.continuous_annularProbabilityDensity n).smul hh).integrable_of_hasCompactSupport
      (DOZZ.hasCompactSupport_annularProbabilityDensity n).smul_right
  have ha := continuous_circleAverage_radius_vector h hh hb
  have hj : Integrable (fun t => DOZZ.annularRadiusLaw n t • Real.circleAverage h 0 t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (((DOZZ.continuous_annularRadiusLaw n).smul ha).integrable_of_hasCompactSupport
      (DOZZ.hasCompactSupport_annularRadiusLaw n).smul_right).restrict
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro L
  simp [← L.integral_comp_comm hi, ← L.integral_comp_comm hj, map_smul, smul_eq_mul]
  have hc t : L (Real.circleAverage h 0 t) = Real.circleAverage (L ∘ h) 0 t := by
    exact (L.circleAverage_comp_comm hh.continuousOn.circleIntegrable').symm
  simp_rw [hc]
  exact integral_annular_mul_eq_radial_average n _ (L.continuous.comp hh)

/-- Radial annular probabilities concentrate in norm for continuous Banach observables. -/
theorem tendsto_integral_annularRadiusLaw_smul (a : ℝ → E) (ha : Continuous a) :
    Tendsto (fun n => ∫ t in Ioi (0 : ℝ), DOZZ.annularRadiusLaw n t • a t)
      atTop (𝓝 (a 1)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim := tendsto_integral_annularRadiusLaw_mul (fun t => ‖a t-a 1‖) (by fun_prop)
  simp only [sub_self,norm_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · intro n
    positivity
  · intro n
    have hsub : (∫ t in Ioi (0 : ℝ), DOZZ.annularRadiusLaw n t • a t)-a 1 =
        ∫ t in Ioi (0 : ℝ), DOZZ.annularRadiusLaw n t • (a t-a 1) := by
      calc
        _ = (∫ t in Ioi (0 : ℝ), DOZZ.annularRadiusLaw n t • a t)-
            (∫ t in Ioi (0 : ℝ), DOZZ.annularRadiusLaw n t • a 1) := by rw [integral_smul_const, DOZZ.integral_annularRadiusLaw, one_smul]
        _ = ∫ t in Ioi (0 : ℝ), DOZZ.annularRadiusLaw n t • a t-DOZZ.annularRadiusLaw n t • a 1 :=
          (integral_sub (((DOZZ.continuous_annularRadiusLaw n).smul ha).integrable_of_hasCompactSupport
            (DOZZ.hasCompactSupport_annularRadiusLaw n).smul_right).restrict ((DOZZ.integrable_annularRadiusLawOn n).smul_const (a 1))).symm
      apply integral_congr_ae
      exact ae_of_all _ (fun t => (smul_sub _ _ _).symm)
    simp only [hsub]
    apply (norm_integral_le_integral_norm _).trans_eq
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (DOZZ.annularRadiusLaw_nonneg n ht)]

/-- Unit annular averages converge in Banach norm to their circle average. -/
theorem tendsto_integral_annular_smul (h : ℂ → E) (hh : Continuous h)
    {M : ℝ} (hb : ∀ z, ‖h z‖ ≤ M) :
    Tendsto (fun n => ∫ z, DOZZ.annularProbabilityDensity n z • h z)
      atTop (𝓝 (Real.circleAverage h 0 1)) := by
  simp_rw [integral_annular_smul_eq_radial_average _ h hh hb]
  exact tendsto_integral_annularRadiusLaw_smul _ (continuous_circleAverage_radius_vector h hh hb)
/-- Translated annular Banach integrals obey the literal scalar transport formula. -/
theorem integral_circleAnnularDensity_smul (x : ℂ) (r : ℝ) (n : ℕ)
    (h : ℂ → E) (hh : Continuous h) :
    (∫ z, circleAnnularDensity x r n z • h z) =
      ∫ z, DOZZ.annularProbabilityDensity n z • h (Real.exp (-r) • z+x) := by
  have hi : Integrable (fun z => circleAnnularDensity x r n z • h z) :=
    ((continuous_circleAnnularDensity x r n).smul hh).integrable_of_hasCompactSupport
      (hasCompactSupport_circleAnnularDensity x r n).smul_right
  have hj : Integrable (fun z => DOZZ.annularProbabilityDensity n z • h (Real.exp (-r) • z+x)) :=
    ((DOZZ.continuous_annularProbabilityDensity n).smul (by fun_prop)).integrable_of_hasCompactSupport
      (DOZZ.hasCompactSupport_annularProbabilityDensity n).smul_right
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro L
  rw [← L.integral_comp_comm hi,← L.integral_comp_comm hj]
  simpa using integral_circleAnnularDensity_mul x r n _

omit [CompleteSpace E] in
/-- Affine transport of a unit-circle Banach average gives the literal translated circle average. -/
theorem circleAverage_affine_unit_vector (x : ℂ) (r : ℝ) (h : ℂ → E) :
    Real.circleAverage (fun z => h (Real.exp (-r) • z+x)) 0 1 = Real.circleAverage h x (Real.exp (-r)) := by
  unfold Real.circleAverage
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [circleMap,zero_add,Complex.ofReal_one,one_mul,Complex.real_smul]
  congr 1
  ring

/-- Common-support scalar smoothing preserves Banach-norm circle convergence. -/
theorem tendsto_integral_testFn_smul_of_circleAnnular_approx
    (x : ℂ) (r : ℝ) (f : ℕ → TestFn) (ε : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    {R : ℝ} (hR : 0 < R) (hs : ∀ n, Function.support (f n) ⊆ closedBall 0 R)
    (hρs : ∀ n, Function.support (circleAnnularDensity x r n) ⊆ closedBall 0 R)
    (he : ∀ n z, |f n z-circleAnnularDensity x r n z| ≤ ε n)
    (h : ℂ → E) (hh : Continuous h) {M : ℝ} (hb : ∀ z, ‖h z‖ ≤ M) :
    Tendsto (fun n => ∫ z, f n z • h z) atTop (𝓝 (Real.circleAverage h x (Real.exp (-r)))) := by
  /- Translated annuli converge in Banach norm for bounded continuous observables. -/
  have tendsto_integral_circleAnnular_smul :
      Tendsto (fun n => ∫ z, circleAnnularDensity x r n z • h z) atTop
        (𝓝 (Real.circleAverage h x (Real.exp (-r)))) := by
    simp_rw [integral_circleAnnularDensity_smul x r _ h hh]
    have ht := tendsto_integral_annular_smul (fun z => h (Real.exp (-r) • z+x)) (by fun_prop) (fun z => hb _)
    rw [circleAverage_affine_unit_vector] at ht
    exact ht
  let b : ContDiffBump (0 : ℂ) := ⟨R,R+1,hR,lt_add_one R⟩
  let B := ∫ z, b z*‖h z‖
  have hbi : Integrable (fun z => b z*‖h z‖) :=
    (b.continuous.mul hh.norm).integrable_of_hasCompactSupport b.hasCompactSupport.mul_right
  have hi n : Integrable (fun z => f n z • h z) :=
    ((f n).continuous.smul hh).integrable_of_hasCompactSupport (f n).hasCompactSupport.smul_right
  have hj n : Integrable (fun z => circleAnnularDensity x r n z • h z) :=
    ((continuous_circleAnnularDensity x r n).smul hh).integrable_of_hasCompactSupport
      (hasCompactSupport_circleAnnularDensity x r n).smul_right
  have hbound n : ‖(∫ z, f n z • h z)-(∫ z, circleAnnularDensity x r n z • h z)‖ ≤ ε n*B := by
    let e : ℂ → ℝ := fun z => f n z-circleAnnularDensity x r n z
    conv_lhs => rhs; equals ∫ z, e z • h z =>
      rw [← integral_sub (hi n) (hj n)]
      congr 1
      funext z
      exact (sub_smul _ _ _).symm
    refine le_trans (norm_integral_le_integral_norm _) ?_
    rw [← integral_const_mul _ _]
    apply integral_mono_ae (Integrable.norm (by
      convert (hi n).sub (hj n) using 1
      funext z
      exact sub_smul _ _ _)) (hbi.const_mul _)
    apply ae_of_all
    intro z
    simp [norm_smul, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (abs_le_bump_of_support hR (hε n) e (by
        intro z hz
        by_contra hnot
        have hf0 : f n z = 0 := by
          by_contra hne
          exact hnot (hs n hne)
        have hρ0 : circleAnnularDensity x r n z = 0 := by
          by_contra hne
          exact hnot (hρs n hne)
        exact hz (by grind)) (he n) z) (norm_nonneg _)
  have hzero : Tendsto (fun n => (∫ z, f n z • h z)-(∫ z, circleAnnularDensity x r n z • h z)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => norm_nonneg _) hbound
    simpa using hεlim.mul_const B
  simpa using hzero.add (tendsto_integral_circleAnnular_smul)

end Vector
end DOZZ.Proofs

end
