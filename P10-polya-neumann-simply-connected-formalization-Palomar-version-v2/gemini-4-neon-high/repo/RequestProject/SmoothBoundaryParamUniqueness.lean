module

public import RequestProject.ArcLength
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Algebra.Group.Int.Units

/-!
# Actual lifts between physical boundary parametrizations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace PolyaNeumann

open MeasureTheory Set Filter
open scoped Real ComplexConjugate Topology

local instance boundaryParamPeriod_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The original bounded-domain geometry itself supplies positive finite
area.  Thus a smooth regular physical boundary parameter synchronizes with
every original physical boundary parameter by an actual cyclic shift. -/
theorem exists_boundaryParam_shift_of_bounded_domain {Ω : Set ℂ} {β γ : ℝ → ℂ}
    (hb : Bornology.IsBounded Ω) (hΩ : IsDomain Ω)
    (hβ : IsBoundaryParam Ω β) (hβC1 : ContDiff ℝ 1 β)
    (hnz : ∀ θ, deriv β θ ≠ 0) (hγ : IsBoundaryParam Ω γ) :
    ∃ t ∈ Icc 0 (2 * Real.pi), ∀ θ : ℝ, γ θ = β (θ + t) := by
  -- Descend any `IsBoundaryParam` to a homeomorphism `AddCircle (2π) ≃ₜ frontier Ω`
  have mkHomeo {δ : ℝ → ℂ} (hδ : IsBoundaryParam Ω δ) :
      Σ' e : AddCircle (2 * Real.pi) ≃ₜ frontier Ω, ∀ θ : ℝ, (e (θ : AddCircle (2 * Real.pi)) : ℂ) = δ θ := by
    let m : AddCircle (2 * Real.pi) → ℂ := AddCircle.liftIco (2 * Real.pi) 0 δ
    have mcoe (θ : ℝ) : m (θ : AddCircle (2 * Real.pi)) = δ θ := by
      change δ (toIcoMod Real.two_pi_pos 0 θ) = δ θ; rw [toIcoMod, hδ.periodic.sub_zsmul_eq]
    have mc : Continuous m := AddCircle.liftIco_zero_continuous
      (by simpa only [zero_add] using (hδ.periodic 0).symm) (Classical.choose_spec hδ.lipschitz).continuous.continuousOn
    have minj : Function.Injective m := fun q r hqr => (AddCircle.equivIco (2 * Real.pi) 0).injective (Subtype.ext <|
      hδ.injOn (by simpa only [zero_add] using (AddCircle.equivIco (2 * Real.pi) 0 q).property)
        (by simpa only [zero_add] using (AddCircle.equivIco (2 * Real.pi) 0 r).property) hqr)
    let f : AddCircle (2 * Real.pi) → frontier Ω := fun q => ⟨m q, by
      rw [← hδ.image]; exact ⟨(AddCircle.equivIco (2 * Real.pi) 0 q : ℝ), Ico_subset_Icc_self (by simpa only [zero_add] using (AddCircle.equivIco (2 * Real.pi) 0 q).property), rfl⟩⟩
    have fbij : Function.Bijective f := ⟨fun _ _ h => minj (congrArg Subtype.val h), fun z => by
      have hz : (z : ℂ) ∈ δ '' Icc 0 (2 * Real.pi) := by rw [hδ.image]; exact z.property
      obtain ⟨θ, _, hθ⟩ := hz; exact ⟨(θ : AddCircle (2 * Real.pi)), Subtype.ext ((mcoe θ).trans hθ)⟩⟩
    exact ⟨(Equiv.ofBijective f fbij).toHomeomorphOfContinuousClosed (mc.subtype_mk _) (mc.subtype_mk _).isClosedMap, mcoe⟩
  obtain ⟨eβ, heβ⟩ := mkHomeo hβ; obtain ⟨eγ, heγ⟩ := mkHomeo hγ
  have eq_iff {δ : ℝ → ℂ} (eδ : AddCircle (2 * Real.pi) ≃ₜ frontier Ω) (heδ : ∀ θ : ℝ, (eδ (θ : AddCircle (2 * Real.pi)) : ℂ) = δ θ)
      (x y : ℝ) : δ x = δ y ↔ (x : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi)) :=
    ⟨fun h => eδ.injective (Subtype.ext (by rw [heδ, heδ, h])), fun h => by rw [← heδ, ← heδ, h]⟩
  let e : AddCircle (2 * Real.pi) ≃ₜ AddCircle (2 * Real.pi) := eγ.trans eβ.symm
  -- Lift `e` and `e.symm` to a homeomorphism `T : ℝ ≃ₜ ℝ`
  haveI : LocallyPathConnectedSpace ℝ := LocallyPathConnectedSpace.of_bases
    (fun x : ℝ => nhds_basis_Ioo x) (fun x b hx => (convex_Ioo (𝕜 := ℝ) b.1 b.2).isPathConnected ⟨x, hx⟩)
  let t : ℝ := AddCircle.equivIco (2 * Real.pi) 0 (e 0)
  have ht : t ∈ Ico 0 (2 * Real.pi) := by simpa only [zero_add] using (AddCircle.equivIco (2 * Real.pi) 0 (e 0)).property
  have htcoe : (t : AddCircle (2 * Real.pi)) = e 0 := (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply (e 0)
  obtain ⟨Tfun, hT, _⟩ := (AddCircle.isCoveringMap_coe (2 * Real.pi)).existsUnique_continuousMap_lifts
    (⟨fun θ => e (θ : AddCircle (2 * Real.pi)), e.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))⟩ : C(ℝ, AddCircle (2 * Real.pi))) 0 t
    (by simpa only [ContinuousMap.coe_mk, QuotientAddGroup.mk_zero] using htcoe)
  obtain ⟨Sfun, hS, _⟩ := (AddCircle.isCoveringMap_coe (2 * Real.pi)).existsUnique_continuousMap_lifts
    (⟨fun θ => e.symm (θ : AddCircle (2 * Real.pi)), e.symm.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))⟩ : C(ℝ, AddCircle (2 * Real.pi))) t 0
    (by change (0 : AddCircle (2 * Real.pi)) = e.symm (t : AddCircle (2 * Real.pi)); rw [htcoe, e.symm_apply_apply])
  have hTcoe (θ : ℝ) : (Tfun θ : AddCircle (2 * Real.pi)) = e (θ : AddCircle (2 * Real.pi)) := congrFun hT.2 θ
  have hScoe (θ : ℝ) : (Sfun θ : AddCircle (2 * Real.pi)) = e.symm (θ : AddCircle (2 * Real.pi)) := congrFun hS.2 θ
  have hST : (fun θ : ℝ => Sfun (Tfun θ)) = fun θ : ℝ => θ :=
    (AddCircle.isCoveringMap_coe (2 * Real.pi)).eq_of_comp_eq (Sfun.continuous.comp Tfun.continuous) continuous_id
      (funext fun θ => by change ((Sfun (Tfun θ) : ℝ) : AddCircle (2 * Real.pi)) = (θ : AddCircle (2 * Real.pi)); rw [hScoe, hTcoe, e.symm_apply_apply]) 0 (by change Sfun (Tfun 0) = 0; rw [hT.1, hS.1])
  have hTS : (fun θ : ℝ => Tfun (Sfun θ)) = fun θ : ℝ => θ :=
    (AddCircle.isCoveringMap_coe (2 * Real.pi)).eq_of_comp_eq (Tfun.continuous.comp Sfun.continuous) continuous_id
      (funext fun θ => by change ((Tfun (Sfun θ) : ℝ) : AddCircle (2 * Real.pi)) = (θ : AddCircle (2 * Real.pi)); rw [hTcoe, hScoe, e.apply_symm_apply]) t (by change Tfun (Sfun t) = t; rw [hS.1, hT.1])
  let T : ℝ ≃ₜ ℝ := ⟨⟨Tfun, Sfun, congrFun hST, congrFun hTS⟩, Tfun.continuous, Sfun.continuous⟩
  have hcomp (θ : ℝ) : γ θ = β (T θ) := by
    rw [← heγ θ, ← heβ (T θ)]; change (eγ _ : ℂ) = (eβ (Tfun θ : AddCircle _) : ℂ)
    rw [hTcoe]; exact (congrArg Subtype.val (eβ.apply_symm_apply (eγ _))).symm
  -- `T` is locally Lipschitz via local inverse chord bound on `β`
  obtain ⟨Kγ, hKγ⟩ := hγ.lipschitz
  have hLip : LocallyLipschitz (T : ℝ → ℝ) := fun θ => by
    let c : ℂ := conj (deriv β (T θ)); let D : ℝ := Complex.normSq (deriv β (T θ))
    have hD : 0 < D := Complex.normSq_pos.mpr (hnz (T θ))
    have hdt : (c * deriv β (T θ)).re = D := by dsimp only [c, D]; rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    have hdc : Continuous fun x : ℝ => (c * deriv β x).re := Complex.continuous_re.comp (continuous_const.mul hβC1.continuous_deriv_one)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const hdc).mem_nhds (show D / 2 < (c * deriv β (T θ)).re by rw [hdt]; linarith))
    let f : ℝ → ℝ := fun x => (c * β x).re
    have hfc : Continuous f := Complex.continuous_re.comp (continuous_const.mul hβC1.continuous)
    have hdf (x : ℝ) : HasDerivAt f (c * deriv β x).re x := by
      simpa only [f, Function.comp_def, Complex.reCLM_apply] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (((hβC1.differentiable_one x).hasDerivAt).const_mul c)
    have hgrow := (convex_Ioo (𝕜 := ℝ) (T θ - r) (T θ + r)).mul_sub_le_image_sub_of_le_deriv
      hfc.continuousOn (fun x _ => (hdf x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hdf x).deriv]; exact (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; have := interior_subset hx; constructor <;> linarith [this.1, this.2])).le)
    let C := ‖c‖ / (D / 2)
    have hC : 0 ≤ C := by positivity
    refine ⟨Real.toNNReal (C * Kγ), T ⁻¹' Ioo (T θ - r) (T θ + r),
      T.continuous.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)),
      LipschitzOnWith.of_dist_le' fun x hx y hy => ?_⟩
    have hbound : |T x - T y| ≤ C * ‖β (T x) - β (T y)‖ := by
      have hp : D / 2 * |T x - T y| ≤ |f (T x) - f (T y)| := by
        rcases le_total (T x) (T y) with hxy | hyx
        · rw [abs_of_nonpos (sub_nonpos.mpr hxy), abs_sub_comm]; linarith [hgrow (T x) hx (T y) hy hxy, le_abs_self (f (T y) - f (T x))]
        · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; linarith [hgrow (T y) hy (T x) hx hyx, le_abs_self (f (T x) - f (T y))]
      have hpn : D / 2 * |T x - T y| ≤ ‖c‖ * ‖β (T x) - β (T y)‖ :=
        hp.trans (by rw [show f (T x) - f (T y) = (c * (β (T x) - β (T y))).re by simp [f, mul_sub]]; exact (Complex.abs_re_le_norm _).trans_eq (norm_mul _ _))
      rw [show C * ‖β (T x) - β (T y)‖ = ‖c‖ * ‖β (T x) - β (T y)‖ / (D / 2) by ring]; exact (le_div_iff₀ (half_pos hD)).mpr (by linarith)
    calc dist (T x) (T y) = |T x - T y| := Real.dist_eq _ _
      _ ≤ C * ‖β (T x) - β (T y)‖ := hbound
      _ = C * dist (γ x) (γ y) := by rw [← hcomp x, ← hcomp y, dist_eq_norm]
      _ ≤ C * ((Kγ : ℝ) * dist x y) := mul_le_mul_of_nonneg_left (hKγ.dist_le_mul x y) hC
      _ = (C * Kγ) * dist x y := by ring
  -- Constant speeds force `T` to be affine with slope `a = ±1`
  obtain ⟨cβ, hcβ, hβsp⟩ := hβ.const_speed
  have hβs (θ : ℝ) : ‖deriv β θ‖ = cβ := congrFun (Measure.eq_of_ae_eq hβsp hβC1.continuous_deriv_one.norm continuous_const) θ
  obtain ⟨cγ, hcγ, hγsp⟩ := hγ.const_speed
  have hTae : ∀ᵐ θ : ℝ ∂volume, DifferentiableAt ℝ (T : ℝ → ℝ) θ := by
    rcases T.continuous.strictMono_of_inj T.injective with hT | hT
    · exact hT.monotone.ae_differentiableAt
    · filter_upwards [(show Monotone (fun θ : ℝ => -T θ) from fun _ _ h => neg_le_neg (hT.antitone h)).ae_differentiableAt] with θ hθ
      have hθ' := hθ.neg; change DifferentiableAt ℝ (fun x => -(-T x)) θ at hθ'; simpa only [neg_neg] using hθ'
  have habs : ∀ᵐ θ : ℝ ∂volume, |deriv (T : ℝ → ℝ) θ| = cγ / cβ := by
    filter_upwards [hγsp, hTae] with θ hθ hTd
    have hch : deriv γ θ = deriv (T : ℝ → ℝ) θ • deriv β (T θ) := by
      rw [show γ = β ∘ T from funext hcomp]; exact ((hβC1.differentiable_one (T θ)).hasDerivAt.scomp θ hTd.hasDerivAt).deriv
    exact (eq_div_iff hcβ.ne').mpr (by rw [← hθ, hch, norm_smul, Real.norm_eq_abs, hβs])
  have haff (a : ℝ) (hd : ∀ᵐ θ : ℝ ∂volume, deriv (T : ℝ → ℝ) θ = a) (θ : ℝ) : T θ = a * θ + t := by
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (s := uIcc 0 θ) isCompact_uIcc hLip.locallyLipschitzOn
    have hFTC := hK.absolutelyContinuousOnInterval.integral_deriv_eq_sub
    rw [intervalIntegral.integral_congr_ae (by filter_upwards [hd] with s hs _ using hs), intervalIntegral.integral_const] at hFTC
    simp only [sub_zero, smul_eq_mul] at hFTC; linarith [show T 0 = t from hT.1]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ θ : ℝ, T θ = a * θ + t := by
    rcases T.continuous.strictMono_of_inj T.injective with hm | hm
    · exact ⟨cγ / cβ, haff _ (by filter_upwards [habs] with θ hθ; rwa [abs_of_nonneg hm.monotone.deriv_nonneg] at hθ)⟩
    · exact ⟨-(cγ / cβ), haff _ (by filter_upwards [habs] with θ hθ; rw [abs_of_nonpos hm.antitone.deriv_nonpos] at hθ; linarith)⟩
  have ha_unit : a = 1 ∨ a = -1 := by
    have hperne : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    have hβsame : β (T (2 * Real.pi)) = β (T 0) :=
      (hcomp (2 * Real.pi)).symm.trans ((by simpa only [zero_add] using hγ.periodic 0 : γ (2 * Real.pi) = γ 0).trans (hcomp 0))
    have hco := (eq_iff eβ heβ _ _).mp hβsame
    have hz : ((a * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      have hsub : ((T (2 * Real.pi) - T 0 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by rw [AddCircle.coe_sub, hco, sub_self]
      simpa only [ha (2 * Real.pi), ha 0, mul_zero, zero_add, add_sub_cancel_right] using hsub
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hz
    have hmR : (m : ℝ) = a := mul_right_cancel₀ hperne (by rwa [zsmul_eq_mul] at hm)
    let x := T.symm (T 0 + 2 * Real.pi)
    have hTx : T x = T 0 + 2 * Real.pi := T.apply_symm_apply _
    have hxz : (x : AddCircle (2 * Real.pi)) = 0 := by
      simpa only [AddCircle.coe_zero] using (eq_iff eγ heγ x 0).mp (by rw [hcomp x, hTx, hβ.periodic (T 0), ← hcomp 0])
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hxz
    have hmn : m * n = 1 := by
      exact_mod_cast (mul_right_cancel₀ hperne (show ((m : ℝ) * (n : ℝ)) * (2 * Real.pi) = 1 * (2 * Real.pi) by
        rw [hmR, show a * (n : ℝ) * (2 * Real.pi) = a * x by rw [← hn, zsmul_eq_mul]; ring]; linarith [ha x, ha 0]))
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hmn with h | h <;> [left; right] <;> simp [← hmR, h]
  rcases ha_unit with rfl | rfl
  · exact ⟨t, Ico_subset_Icc_self ht, fun θ => by rw [hcomp θ, ha θ, one_mul]⟩
  · -- Reverse orientation contradicts positive signed area
    exfalso
    have hfun : γ = fun θ => β (-θ + t) := funext fun θ => by rw [hcomp θ, ha θ, neg_one_mul]
    let δ : ℝ → ℂ := fun θ => β (θ + t)
    have hδp : Function.Periodic δ (2 * Real.pi) := fun θ => by
      change β ((θ + 2 * Real.pi) + t) = β (θ + t); rw [show (θ + 2 * Real.pi) + t = (θ + t) + 2 * Real.pi by ring, hβ.periodic]
    have hrev : (∫ θ in (0 : ℝ)..(2 * Real.pi), signedAreaDensity γ θ) = -(∫ θ in (0 : ℝ)..(2 * Real.pi), signedAreaDensity β θ) := by
      rw [hfun]
      have hd (θ : ℝ) : signedAreaDensity (fun θ => β (-θ + t)) θ = -signedAreaDensity δ (-θ) := by
        change signedAreaDensity (fun θ => δ (-θ)) θ = _; simp only [signedAreaDensity, deriv_comp_neg, mul_neg, Complex.neg_im]
      simp_rw [hd]; rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (signedAreaDensity δ), neg_zero]
      have hs := integral_signedAreaDensity_shift hδp (-(2 * Real.pi)); rw [neg_add_cancel] at hs; rw [hs]; congr 1
      calc (∫ θ in (0 : ℝ)..(2 * Real.pi), signedAreaDensity δ θ)
          = ∫ θ in (0 : ℝ)..(2 * Real.pi), signedAreaDensity β (θ + t) := intervalIntegral.integral_congr fun θ _ => by simp only [signedAreaDensity, δ, deriv_comp_add_const]
        _ = ∫ θ in t..t + 2 * Real.pi, signedAreaDensity β θ := by rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) t]
        _ = _ := integral_signedAreaDensity_shift hβ.periodic t
    have hvolpos : 0 < (volume Ω).toReal := ENNReal.toReal_pos (hΩ.1.measure_pos volume hΩ.2.nonempty).ne' hb.measure_lt_top.ne
    have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), signedAreaDensity γ θ) = 2 * (volume Ω).toReal := hγ.area
    have h2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), signedAreaDensity β θ) = 2 * (volume Ω).toReal := hβ.area
    rw [hrev, h2] at h1; linarith

end PolyaNeumann

end
