module

public import RequestProject.LocalDirichletNormalBootstrap
public import RequestProject.LocalDirichletGenuineChart
public import RequestProject.LocalDirichletRectangularSobolev
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open Set Metric Filter Complex MeasureTheory
open scoped Topology ContDiff

local notation "HB" => smoothDirichletHalfBox
local notation "CHB" => smoothDirichletClosedHalfBox
local notation "RC" => rectangularComplexCoord

private theorem closed_horiz_mem {a b x y : ℝ} (hx : x ∈ Icc (-a) a) (hy : y ∈ Icc (0 : ℝ) b) : RC (x, y) ∈ CHB a b := by
  simpa [rectangularComplexCoord, smoothDirichletClosedHalfBox] using (⟨abs_le.mpr hx, hy⟩ : |x| ≤ a ∧ 0 ≤ y ∧ y ≤ b)

private theorem vertical_limit {a b : ℝ} (hb : 0 < b) {U : ℂ → ℂ} (hU : ContinuousOn U (CHB a b)) {x : ℝ} (hx : |x| ≤ a) :
    Tendsto (fun y : ℝ => U (RC (x, y))) (𝓝[>] (0 : ℝ)) (𝓝 (U (x : ℂ))) := by
  have hx0 : (x : ℂ) ∈ CHB a b := by simpa [rectangularComplexCoord] using closed_horiz_mem (abs_le.mp hx) ⟨le_rfl, hb.le⟩
  have ht : Tendsto (fun y : ℝ => RC (x, y)) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
    have h0 : RC (x, 0) = (x : ℂ) := by simp [rectangularComplexCoord]
    exact h0 ▸ ((continuous_rectangularComplexCoord.comp (continuous_const.prodMk continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
  exact (hU.continuousWithinAt hx0).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with y hy hyb
    exact closed_horiz_mem (abs_le.mp hx) ⟨hy.le, hyb.le⟩⟩)

theorem dirichlet_boundary_horizontal_hasDerivAt {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {U Q : ℂ → ℂ} (hU : ContinuousOn U (CHB a b)) (hQ : ContinuousOn Q (CHB a b))
    (hd : ∀ x ∈ Ioo (-a) a, ∀ y ∈ Ioo (0 : ℝ) b, HasDerivAt (fun s : ℝ => U (RC (s, y))) (Q (RC (x, y))) x)
    {x : ℝ} (hx : x ∈ Ioo (-a) a) : HasDerivAt (fun s : ℝ => U (s : ℂ)) (Q (x : ℂ)) x := by
  have hftc_le {s t : ℝ} (hs : s ∈ Ioo (-a) a) (ht : t ∈ Ioo (-a) a) (hst : s ≤ t) :
      (∫ u in s..t, Q (u : ℂ)) = U (t : ℂ) - U (s : ℂ) := by
    let μ := volume.restrict (Ioc s t)
    have hI : Icc s t ⊆ Ioo (-a) a := fun _ hu => ⟨hs.1.trans_le hu.1, hu.2.trans_lt ht.2⟩
    have hrow (V : ℂ → ℂ) (hV : ContinuousOn V (CHB a b)) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) b) :
        ContinuousOn (fun u : ℝ => V (RC (u, y))) (Icc s t) :=
      hV.comp (continuous_rectangularComplexCoord.comp (continuous_id.prodMk continuous_const)).continuousOn fun _ hu =>
        closed_horiz_mem ⟨(hI hu).1.le, (hI hu).2.le⟩ hy
    obtain ⟨B, hB⟩ := (isCompact_smoothDirichletClosedHalfBox a b).exists_bound_of_continuousOn hQ
    have hint : Tendsto (fun y : ℝ => ∫ u in s..t, Q (RC (u, y))) (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in s..t, Q (u : ℂ))) := by
      simpa only [intervalIntegral.integral_of_le hst] using tendsto_integral_filter_of_dominated_convergence
        (F := fun y u => Q (RC (u, y))) (f := fun u => Q (u : ℂ)) (fun _ : ℝ => B)
        (by filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with y hy hyb
            exact ((hrow Q hQ y ⟨hy.le, hyb.le⟩).aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono_set volume Ioc_subset_Icc_self))
        (by filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with y hy hyb
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            exact hB _ (closed_horiz_mem ⟨(hI ⟨hu.1.le, hu.2⟩).1.le, (hI ⟨hu.1.le, hu.2⟩).2.le⟩ ⟨hy.le, hyb.le⟩))
        (integrable_const B)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            exact vertical_limit hb hQ (abs_le.mpr ⟨(hI ⟨hu.1.le, hu.2⟩).1.le, (hI ⟨hu.1.le, hu.2⟩).2.le⟩))
    exact tendsto_nhds_unique_of_eventuallyEq hint
      ((vertical_limit hb hU (abs_lt.mpr ht).le).sub (vertical_limit hb hU (abs_lt.mpr hs).le)) (by
        filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with y hy hyb
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst (hrow U hU y ⟨hy.le, hyb.le⟩)
          (fun u hu => hd u (hI ⟨hu.1.le, hu.2.le⟩) y ⟨hy, hyb⟩) ((hrow Q hQ y ⟨hy.le, hyb.le⟩).intervalIntegrable_of_Icc hst))
  let clamp : ℝ → ℝ := fun t => max (-a) (min a t)
  let q : ℝ → ℂ := fun s => Q ((clamp s : ℝ) : ℂ)
  have hqc : Continuous q := continuousOn_univ.mp (hQ.comp (Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id))).continuousOn
    fun t _ => by simpa [rectangularComplexCoord] using closed_horiz_mem ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩ ⟨le_rfl, hb.le⟩)
  have hP : HasDerivAt (fun s : ℝ => U (0 : ℂ) + ∫ t in (0 : ℝ)..s, q t) (Q (x : ℂ)) x := by
    rw [show Q (x : ℂ) = q x by simp [q, clamp, min_eq_right hx.2.le, max_eq_right hx.1.le]]
    exact (intervalIntegral.integral_hasDerivAt_right (hqc.intervalIntegrable 0 x) hqc.aestronglyMeasurable.stronglyMeasurableAtFilter hqc.continuousAt).const_add (U 0)
  refine hP.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
  have hI : uIcc (0 : ℝ) s ⊆ Icc (-a) a := uIcc_subset_Icc ⟨by linarith, ha.le⟩ ⟨hs.1.le, hs.2.le⟩
  have hi : (∫ t in (0 : ℝ)..s, q t) = ∫ t in (0 : ℝ)..s, Q (t : ℂ) :=
    intervalIntegral.integral_congr fun t ht => by simp [q, clamp, min_eq_right (hI ht).2, max_eq_right (hI ht).1]
  have hftc : (∫ t in (0 : ℝ)..s, Q (t : ℂ)) = U (s : ℂ) - U (0 : ℂ) := by
    by_cases h0s : 0 ≤ s
    · simpa using hftc_le ⟨by linarith, ha⟩ hs h0s
    · rw [intervalIntegral.integral_symm, hftc_le hs ⟨by linarith, ha⟩ (le_of_not_ge h0s)]; simp
  rw [hi, hftc]; abel

private theorem ext_hasDerivAt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u U Q : ℂ → ℂ}
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) u (HB a b)) (hU : ContinuousOn U (CHB a b)) (hUu : EqOn U u (HB a b))
    (hQ : ContinuousOn Q (CHB a b)) (hQu : EqOn Q (dirD u 1) (HB a b)) {x : ℝ} (hx : x ∈ Ioo (-a) a) :
    HasDerivAt (fun s : ℝ => U (s : ℂ)) (Q (x : ℂ)) x :=
  dirichlet_boundary_horizontal_hasDerivAt ha hb hU hQ (fun t ht y hy => by
    rw [hQu (rectangularComplexCoord_mem_halfBox ⟨ht, hy⟩)]
    exact (rectangular_halfBox_horizontal_hasDerivAt hs ht hy).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs' => hUu (rectangularComplexCoord_mem_halfBox ⟨hs', hy⟩))) hx

theorem dirichlet_zero_boundary_horizontal_extension {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u Q : ℂ → ℂ}
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) u (HB a b)) (hc : ContinuousOn u (CHB a b))
    (hz : ∀ x ∈ Ioo (-a) a, u (x : ℂ) = 0) (hQ : ContinuousOn Q (CHB a b))
    (hQu : EqOn Q (dirD u 1) (HB a b)) {x : ℝ} (hx : x ∈ Ioo (-a) a) : Q (x : ℂ) = 0 :=
  (ext_hasDerivAt ha hb hs hc (fun _ _ => rfl) hQ hQu hx).unique
    ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun s hs' => hz s hs'))

private theorem mixed_ext {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u : ℂ → ℂ} (hs : ContDiffOn ℝ (⊤ : ℕ∞) u (HB a b))
    (N p q : ℕ) (hm : ∀ j k : ℕ, j + k ≤ N → MemLp (dirichletMixedDerivative j k u) 2 (volume.restrict (HB a b)))
    (horder : p + q + 2 ≤ N) : ∃ U : ℂ → ℂ, ContinuousOn U (CHB a b) ∧ EqOn U (dirichletMixedDerivative p q u) (HB a b) := by
  have hW := isOpen_smoothDirichletHalfBox a b
  have hy (j k : ℕ) (hjk : j + k + 1 ≤ N) : MemLp (dirD (dirichletMixedDerivative j k u) Complex.I) 2 (volume.restrict (HB a b)) :=
    (hm j (k + 1) (by omega)).ae_eq (by filter_upwards [ae_restrict_mem hW.measurableSet] with z hz; exact (dirD_dirichletMixedDerivative_I_eqOn hW hs j k hz).symm)
  exact dirichlet_halfBox_exists_continuous_extension ha hb (dirichletMixedDerivative_contDiffOn hW hs p q)
    (hm p q (by omega)) (by rw [dirD_dirichletMixedDerivative_one]; exact hm (p + 1) q (by omega))
    (hy p q (by omega)) (by rw [dirD_dirichletMixedDerivative_one]; exact hy (p + 1) q (by omega))

theorem exists_riemannMapping_genuine_gradient_smooth_boundary_fields {Ω : Set ℂ}
    (hb : Bornology.IsBounded Ω) (hS : IsSmoothDomain Ω) (hsc : SimplyConnectedSpace Ω)
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1))
    (hinj : InjOn F (ball (0 : ℂ) 1)) (himage : F '' ball (0 : ℂ) 1 = Ω)
    {p : ℂ} (hp : p ∈ frontier Ω) :
    ∃ (d : smoothTraceTests) (c : ℂ) (hc : c ≠ 0)
      (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (K : NNReal) (A b ρ : ℝ) (X Y : ℂ → ℂ),
      ‖c‖ = 1 ∧ LipschitzWith K f ∧ f 0 = 0 ∧ 0 < A ∧ 0 < b ∧ 0 < ρ ∧ ρ < A / 2 ∧ ρ < b ∧
      (let Ψ := smoothDirichletGraphChart p c hc f hf.continuous
       let u := riemannMappingDirichletRemainder F d ∘ Ψ
       let U := HB A b
       (∀ z : ℂ, |z.re| < A → |z.im| < b → (Ψ z ∈ Ω ↔ 0 < z.im)) ∧
       MapsTo Ψ (CHB A b) (closure Ω) ∧ MapsTo Ψ U Ω ∧ ContinuousOn u (CHB A b) ∧
       ContDiffOn ℝ (⊤ : ℕ∞) u U ∧ (∀ x : ℝ, |x| < A → u (x : ℂ) = 0) ∧
       ContinuousOn X (CHB ρ ρ) ∧ ContinuousOn Y (CHB ρ ρ) ∧
       EqOn X (dirD u 1) (HB ρ ρ) ∧ EqOn Y (dirD u Complex.I) (HB ρ ρ) ∧
       ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => X (x : ℂ)) 0 ∧ ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => Y (x : ℂ)) 0) := by
  obtain ⟨d, c, hc, f, hf, K, A, b, hc₁, hLip, hf₀, hA, hb₀, hchart, hclosed, hmap, hu, hs, hz, _, _, hhigh⟩ :=
    exists_riemannMapping_flattened_genuine_chart_all_mixed_orders hb hS hsc F hF hinj himage hp
  let u := riemannMappingDirichletRemainder F d ∘ smoothDirichletGraphChart p c hc f hf.continuous
  have hchain : ∀ {s : Set ℝ}, IsOpen s → ∀ (n : ℕ) (v : ℕ → ℝ → ℂ),
      (∀ j ≤ n, ContinuousOn (v j) s) → (∀ j < n, ∀ x ∈ s, HasDerivAt (v j) (v (j + 1) x) x) →
      ContDiffOn ℝ (n : WithTop ℕ∞) (v 0) s := fun hso n => by
    induction n with
    | zero => exact fun v hc' _ => contDiffOn_zero.mpr (hc' 0 le_rfl)
    | succ n ih =>
      intro v hc' hd'
      have hsucc : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) (v 0) _ := (contDiffOn_succ_iff_deriv_of_isOpen hso).mpr
        ⟨fun x hx => (hd' 0 (by omega) x hx).differentiableAt.differentiableWithinAt, by simp,
          (ih (fun j => v (j + 1)) (fun j hj => hc' (j + 1) (by omega)) (fun j hj => hd' (j + 1) (by omega))).congr
            fun x hx => (hd' 0 (by omega) x hx).deriv⟩
      simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one] using hsucc
  have hsmooth {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) {U : ℂ → ℂ} (p q : ℕ)
      (hU : ContinuousOn U (CHB a β)) (hUu : EqOn U (dirichletMixedDerivative p q u) (HB a β)) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => U (x : ℂ)) 0 := contDiffAt_infty.mpr fun n => by
    obtain ⟨ρ, hρ, hρA, hρb, hm⟩ := hhigh (p + q + n + 2)
    have hWU : HB ρ ρ ⊆ HB A b := fun _ hz' => ⟨hz'.1.trans (by linarith), hz'.2.1, hz'.2.2.trans hρb⟩
    have hex (j : ℕ) : ∃ W : ℂ → ℂ, j ≤ n → ContinuousOn W (CHB ρ ρ) ∧ EqOn W (dirichletMixedDerivative (p + j) q u) (HB ρ ρ) :=
      if hj : j ≤ n then let ⟨W, hWc, hWu⟩ := mixed_ext hρ hρ (hs.mono hWU) (p + q + n + 2) (p + j) q hm (by omega); ⟨W, fun _ => ⟨hWc, hWu⟩⟩
      else ⟨0, fun hj' => (hj hj').elim⟩
    choose V hV using hex
    have hd : ∀ j < n, ∀ x ∈ Ioo (-ρ) ρ, HasDerivAt (fun s : ℝ => V j (s : ℂ)) (V (j + 1) (x : ℂ)) x := fun j hj x hx =>
      ext_hasDerivAt hρ hρ (dirichletMixedDerivative_contDiffOn (isOpen_smoothDirichletHalfBox ρ ρ) (hs.mono hWU) (p + j) q)
        (hV j (by omega)).1 (hV j (by omega)).2 (hV (j + 1) (by omega)).1
        (by rw [dirD_dirichletMixedDerivative_one]; simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (hV (j + 1) (by omega)).2) hx
    have hVc := hchain isOpen_Ioo n (fun j x => V j (x : ℂ))
      (fun j hj => (hV j hj).1.comp Complex.continuous_ofReal.continuousOn fun x hx => by
        simpa [rectangularComplexCoord] using closed_horiz_mem ⟨hx.1.le, hx.2.le⟩ ⟨le_rfl, hρ.le⟩) hd
    refine (hVc.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hρ⟩)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-a) a from ⟨by linarith, ha⟩),
      isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-ρ) ρ from ⟨by linarith, hρ⟩)] with x hx hxρ
    exact tendsto_nhds_unique_of_eventuallyEq (vertical_limit hβ hU (abs_lt.mpr hx).le)
      (vertical_limit hρ (hV 0 (by omega)).1 (abs_lt.mpr hxρ).le) (by
        filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hβ).filter_mono nhdsWithin_le_nhds,
          (eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds] with y hy hyβ hyρ
        rw [hUu (rectangularComplexCoord_mem_halfBox (p := (x, y)) ⟨hx, hy, hyβ⟩),
          (by simpa only [Nat.add_zero] using (hV 0 (by omega)).2 : EqOn (V 0) (dirichletMixedDerivative p q u) (HB ρ ρ))
            (rectangularComplexCoord_mem_halfBox (p := (x, y)) ⟨hxρ, hy, hyρ⟩)])
  obtain ⟨ρ, hρ, hρA, hρb, hm⟩ := hhigh 3
  have hWU : HB ρ ρ ⊆ HB A b := fun _ hz' => ⟨hz'.1.trans (by linarith), hz'.2.1, hz'.2.2.trans hρb⟩
  obtain ⟨X, hXc, hXu⟩ := mixed_ext hρ hρ (hs.mono hWU) 3 1 0 hm (by omega)
  obtain ⟨Y, hYc, hYu⟩ := mixed_ext hρ hρ (hs.mono hWU) 3 0 1 hm (by omega)
  exact ⟨d, c, hc, f, hf, K, A, b, ρ, X, Y, hc₁, hLip, hf₀, hA, hb₀, hρ, hρA, hρb, hchart, hclosed, hmap, hu, hs, hz,
    hXc, hYc, hXu, hYu, hsmooth hρ hρ 1 0 hXc hXu, hsmooth hρ hρ 0 1 hYc hYu⟩

end PolyaNeumann

end
