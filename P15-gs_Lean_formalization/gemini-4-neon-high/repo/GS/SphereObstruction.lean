module

public import GS.Brouwer
public import GS.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.TietzeExtension

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Function Filter Matrix
open scoped BigOperators Topology ContDiff unitInterval

namespace GS.SphereObstruction

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev UnitSphere (F : Type*) [NormedAddCommGroup F] := sphere (0 : F) 1
abbrev UnitBall (F : Type*) [NormedAddCommGroup F] := closedBall (0 : F) 1

/-! ### 1. Sphere noncontractibility from Milnor's no-retraction theorem -/

private lemma norm_smul_unit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ} (hc : 0 ≤ c) (u : UnitSphere F) : ‖c • (u : F)‖ = c := by
  rw [norm_smul, Real.norm_of_nonneg hc, mem_sphere_zero_iff_norm.mp u.2, mul_one]

private def sphereConeMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(unitInterval × UnitSphere F, UnitBall F) where
  toFun p := ⟨(p.1 : ℝ) • (p.2 : F), by rw [mem_closedBall_zero_iff, norm_smul_unit p.1.2.1]; exact p.1.2.2⟩
  continuous_toFun := by fun_prop

theorem sphere_id_not_nullhomotopic (n : ℕ) :
    ¬ (ContinuousMap.id (UnitSphere (E n))).Nullhomotopic := by
  rintro ⟨u, ⟨h⟩⟩
  have hsurj : Surjective (sphereConeMap (F := E n)) := fun x => by
    by_cases hx : (x : E n) = 0
    · exact ⟨(0, u), Subtype.ext (by simpa [sphereConeMap] using hx.symm)⟩
    · have hn : ‖(x : E n)‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      exact ⟨(⟨‖(x : E n)‖, norm_nonneg _, mem_closedBall_zero_iff.mp x.2⟩,
        ⟨‖(x : E n)‖⁻¹ • (x : E n), by simp [norm_smul, inv_mul_cancel₀ hn]⟩),
        Subtype.ext (by simp [sphereConeMap, smul_smul, mul_inv_cancel₀ hn])⟩
  have hq : _root_.Topology.IsQuotientMap (sphereConeMap (F := E n)) :=
    sphereConeMap.continuous.isClosedMap.isQuotientMap sphereConeMap.continuous hsurj
  have hfac : FactorsThrough h.symm.toContinuousMap (sphereConeMap (F := E n)) := fun a b hab => by
    have ht : a.1 = b.1 := Subtype.ext <| by
      simpa only [sphereConeMap, ContinuousMap.coe_mk, norm_smul_unit a.1.2.1, norm_smul_unit b.1.2.1] using
        congrArg (fun z : UnitBall (E n) => ‖(z : E n)‖) hab
    by_cases hz : (a.1 : ℝ) = 0
    · have ha : a.1 = 0 := Subtype.ext hz
      change h.symm (a.1, a.2) = h.symm (b.1, b.2)
      rw [ha, ht.symm.trans ha]
      exact (h.symm.map_zero_left a.2).trans (h.symm.map_zero_left b.2).symm
    · have hu : a.2 = b.2 := Subtype.ext <| by
        have he : (a.1 : ℝ) • (a.2 : E n) = (a.1 : ℝ) • (b.2 : E n) := by
          simpa only [sphereConeMap, ContinuousMap.coe_mk, ht] using congrArg Subtype.val hab
        simpa [smul_smul, inv_mul_cancel₀ hz] using congrArg ((a.1 : ℝ)⁻¹ • ·) he
      exact congrArg h.symm (Prod.ext ht hu)
  refine GS.Brouwer.no_sphere_retraction n ⟨hq.lift h.symm.toContinuousMap hfac, fun v => ?_⟩
  rw [← (Subtype.ext (one_smul ℝ (v : E n)) : sphereConeMap (1, v) = ⟨v.1, sphere_subset_closedBall v.2⟩)]
  exact (ContinuousMap.congr_fun (hq.lift_comp h.symm.toContinuousMap hfac) (1, v)).trans (h.symm.map_one_left v)

/-! ### 2. Maps from smaller spheres to larger spheres are nullhomotopic -/

private def sphereNormalize {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : C(X, F)) (hg : ∀ x, g x ≠ 0) : C(X, UnitSphere F) :=
  ⟨fun x => ⟨‖g x‖⁻¹ • g x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hg x))]⟩,
    ((g.continuous.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hg x)).smul g.continuous).subtype_mk _⟩

private theorem sphereMap_nullhomotopic_of_lt {m n : ℕ} (hmn : m < n)
    (f : C(UnitSphere (E m), UnitSphere (E n))) : f.Nullhomotopic := by
  have hdim : Module.finrank ℝ (E m) < Module.finrank ℝ (E n) := by simpa [finrank_euclideanSpace_fin] using hmn
  let e : E n ≃L[ℝ] (Fin (Module.finrank ℝ (E n)) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let : TietzeExtension (E n) := TietzeExtension.of_homeo e.toHomeomorph
  obtain ⟨f₀, hf₀⟩ := (⟨fun x => (f x : E n), continuous_subtype_val.comp f.continuous⟩ : C(_, _)).exists_restrict_eq isClosed_sphere
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_sphere (0 : E m) 1).cthickening.uniformContinuousOn_of_continuous f₀.continuous.continuousOn) (1 / 4) (by norm_num)
  obtain ⟨g₀, hg₀c, hg₀⟩ := f₀.continuous.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hδ)
  obtain ⟨y, hy, hyε⟩ :=
    (Differentiable.dense_compl_range_of_finrank_lt_finrank (hg₀c.differentiable (by simp)) hdim).exists_dist_lt 0 (by norm_num : (0 : ℝ) < 1 / 2)
  let gC : C(E m, E n) := ⟨fun x => g₀ x - y, (hg₀c.sub contDiff_const).continuous⟩
  have hg0 : ∀ x, gC x ≠ 0 := fun x h => hy ⟨x, sub_eq_zero.mp h⟩
  have hclose : ∀ x : UnitSphere (E m), dist (gC x.1) (f x : E n) < 1 := fun x => by
    have heq : f₀ x.1 = (f x : E n) := congrArg (fun h : C(UnitSphere (E m), E n) => h x) hf₀
    have hg0x : dist (g₀ x.1) (f₀ x.1) ≤ 1 / 4 := hg₀ x.1 (1 / 4) fun z hz => by
      rw [mem_ball, lt_min_iff] at hz
      exact (hfδ _ (mem_cthickening_of_dist_le _ _ _ _ x.2 hz.1.le) _ (self_subset_cthickening _ x.2) hz.2).le
    have h1 : dist (g₀ x.1 - y) (g₀ x.1) < 1 / 2 := by simpa using hyε
    change dist (g₀ x.1 - y) (f x : E n) < 1
    rw [← heq]; linarith [dist_triangle (g₀ x.1 - y) (g₀ x.1) (f₀ x.1)]
  have hfg : f.Homotopic (sphereNormalize (gC.restrict _) fun x => hg0 x.1) := by
    let a : C(unitInterval × UnitSphere (E m), E n) :=
      ⟨fun z => (1 - (z.1 : ℝ)) • (f z.2 : E n) + (z.1 : ℝ) • gC z.2.1, by fun_prop⟩
    have ha : ∀ z, a z ≠ 0 := fun z h0 => by
      have hball : a z ∈ ball (f z.2 : E n) 1 := (convex_ball (f z.2 : E n) 1) (mem_ball_self zero_lt_one) (hclose z.2)
        (sub_nonneg.mpr z.1.2.2) z.1.2.1 (sub_add_cancel 1 (z.1 : ℝ))
      simp [h0, mem_sphere_zero_iff_norm.mp (f z.2).2] at hball
    exact ⟨{ toContinuousMap := sphereNormalize a ha
             map_zero_left := fun x => Subtype.ext <| by simp [sphereNormalize, a, mem_sphere_zero_iff_norm.mp (f x).2]
             map_one_left := fun x => Subtype.ext (by simp [sphereNormalize, a]) }⟩
  have hn : (sphereNormalize gC hg0).Nullhomotopic := by
    simpa using (id_nullhomotopic (E m)).comp_right (sphereNormalize gC hg0)
  obtain ⟨c, hc⟩ := hn.comp_left (⟨Subtype.val, continuous_subtype_val⟩ : C(UnitSphere (E m), E m))
  exact ⟨c, hfg.trans hc⟩

/-! ### 3. Master ball-retraction dimension bound -/

private theorem ball_retract_le {D m : ℕ} {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (sec : C(closedBall (0 : E m) δ, closedBall (0 : E D) r))
    (ret : C(closedBall (0 : E D) r, E m))
    (hret_sec : ∀ v, ret (sec v) = v.1) (hret0 : ∀ y, ret y = 0 ↔ y.1 = 0) : D ≤ m := by
  by_contra hlt; push Not at hlt
  have hδu : ∀ u : UnitSphere (E m), δ • u.1 ∈ closedBall (0 : E m) δ := fun u => by
    rw [mem_closedBall_zero_iff, norm_smul_unit hδ.le]
  have hrw : ∀ w : UnitSphere (E D), r • w.1 ∈ closedBall (0 : E D) r := fun w => by
    rw [mem_closedBall_zero_iff, norm_smul_unit hr.le]
  have hsec_ne : ∀ u : UnitSphere (E m), (sec ⟨δ • u.1, hδu u⟩).1 ≠ 0 := fun u h0 => by
    have h2 : δ • u.1 = 0 := by rw [← show ret (sec ⟨δ • u.1, hδu u⟩) = δ • u.1 from hret_sec _]; exact (hret0 _).mpr h0
    have := congrArg norm h2; rw [norm_smul_unit hδ.le, norm_zero] at this; linarith
  let secS : C(UnitSphere (E m), E D) := ⟨fun u => (sec ⟨δ • u.1, hδu u⟩).1, by fun_prop⟩
  let f := sphereNormalize secS hsec_ne
  have hret_ne : ∀ w : UnitSphere (E D), ret ⟨r • w.1, hrw w⟩ ≠ 0 := fun w h0 => by
    have := congrArg norm ((hret0 _).mp h0); rw [norm_smul_unit hr.le, norm_zero] at this; linarith
  let retS : C(UnitSphere (E D), E m) := ⟨fun w => ret ⟨r • w.1, hrw w⟩, by fun_prop⟩
  let g := sphereNormalize retS hret_ne
  let γ : C(unitInterval × UnitSphere (E m), closedBall (0 : E D) r) :=
    ⟨fun z => ⟨((1 - (z.1 : ℝ)) * ‖secS z.2‖ + (z.1 : ℝ) * r) • (f z.2 : E D), by
      have hle : ‖secS z.2‖ ≤ r := mem_closedBall_zero_iff.mp (sec ⟨δ • z.2.1, hδu z.2⟩).2
      have hpos : 0 ≤ (1 - (z.1 : ℝ)) * ‖secS z.2‖ + (z.1 : ℝ) * r := by
        nlinarith [z.1.2.1, z.1.2.2, norm_nonneg (secS z.2)]
      rw [mem_closedBall_zero_iff, norm_smul_unit hpos]; nlinarith [z.1.2.1, z.1.2.2]⟩, by fun_prop⟩
  have hγ_ne : ∀ z, ret (γ z) ≠ 0 := fun z h0 => by
    have hpos : 0 < (1 - (z.1 : ℝ)) * ‖secS z.2‖ + (z.1 : ℝ) * r := by
      have hs : 0 < ‖secS z.2‖ := norm_pos_iff.mpr (hsec_ne z.2)
      by_cases h : (z.1 : ℝ) = 0
      · rw [h]; linarith
      · nlinarith [lt_of_le_of_ne z.1.2.1 (Ne.symm h), z.1.2.2]
    have h1 : ((1 - (z.1 : ℝ)) * ‖secS z.2‖ + (z.1 : ℝ) * r) • (f z.2 : E D) = 0 := (hret0 _).mp h0
    have := congrArg norm h1; rw [norm_smul_unit hpos.le, norm_zero] at this; linarith
  have hhom : (ContinuousMap.id (UnitSphere (E m))).Homotopic (g.comp f) :=
    ⟨{ toContinuousMap := sphereNormalize (ret.comp γ) hγ_ne
       map_zero_left := fun u => Subtype.ext <| by
         have hγ0 : γ (0, u) = sec ⟨δ • u.1, hδu u⟩ := Subtype.ext <| by
           have hsn : ‖secS u‖ ≠ 0 := norm_ne_zero_iff.mpr (hsec_ne u)
           change ((1 - (0 : ℝ)) * ‖secS u‖ + (0 : ℝ) * r) • (‖secS u‖⁻¹ • secS u) = secS u
           rw [sub_zero, one_mul, zero_mul, add_zero, smul_smul, mul_inv_cancel₀ hsn, one_smul]
         change ‖ret (γ (0, u))‖⁻¹ • ret (γ (0, u)) = u.1
         rw [hγ0, hret_sec, norm_smul_unit hδ.le, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
       map_one_left := fun u => Subtype.ext <| by
         change ‖ret (γ (1, u))‖⁻¹ • ret (γ (1, u)) = ‖retS (f u)‖⁻¹ • retS (f u)
         rw [show γ (1, u) = ⟨r • (f u : E D), hrw (f u)⟩ from Subtype.ext (by simp [γ])]; rfl }⟩
  obtain ⟨c, hc⟩ := (sphereMap_nullhomotopic_of_lt hlt f).comp_right g
  exact sphere_id_not_nullhomotopic m ⟨c, hhom.trans hc⟩

/-! ### 4. Open restriction of homeomorphisms, centered charts, and dimension bounds -/

lemma homeo_restrict_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (h : ↥A ≃ₜ ↥B) {U : Set X} (hU : IsOpen U) :
    ∃ (V : Set Y) (_ : IsOpen V) (e : ↥(A ∩ U) ≃ₜ ↥(B ∩ V)),
      (∀ p : ↥(A ∩ U), (e p).1 = (h ⟨p.1, p.2.1⟩).1) ∧
      (∀ y : ↥B, y.1 ∈ V ↔ (h.symm y).1 ∈ U) := by
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp ((hU.preimage continuous_subtype_val).preimage h.symm.continuous)
  have hiff : ∀ y : ↥B, y.1 ∈ V ↔ (h.symm y).1 ∈ U := fun y => by
    change y ∈ Subtype.val ⁻¹' V ↔ _; rw [hVeq]; rfl
  refine ⟨V, hV,
    { toFun := fun p => ⟨(h ⟨p.1, p.2.1⟩).1, (h _).2, (hiff _).mpr (by simpa using p.2.2)⟩
      invFun := fun q => ⟨(h.symm ⟨q.1, q.2.1⟩).1, (h.symm _).2, (hiff ⟨q.1, q.2.1⟩).mp q.2.2⟩
      left_inv := fun p => Subtype.ext <| by change (h.symm (h ⟨p.1, p.2.1⟩)).1 = p.1; rw [h.symm_apply_apply]
      right_inv := fun q => Subtype.ext <| by change (h (h.symm ⟨q.1, q.2.1⟩)).1 = q.1; rw [h.apply_symm_apply]
      continuous_toFun := (continuous_subtype_val.comp (h.continuous.comp (continuous_subtype_val.subtype_mk fun p => p.2.1))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (h.symm.continuous.comp (continuous_subtype_val.subtype_mk fun q => q.2.1))).subtype_mk _ },
    fun _ => rfl, hiff⟩

private def ballTranslateScale {D : ℕ} (y₀ : E D) {ρ : ℝ} (hρ : 0 < ρ) :
    ↥(ball y₀ ρ) ≃ₜ ↥(ball (0 : E D) 1) where
  toFun z := ⟨ρ⁻¹ • (z.1 - y₀), by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
    exact (inv_mul_lt_iff₀ hρ).mpr (by simpa [dist_eq_norm] using mem_ball.mp z.2)⟩
  invFun z := ⟨y₀ + ρ • z.1, by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
    nlinarith [mem_ball_zero_iff.mp z.2]⟩
  left_inv _ := Subtype.ext <| by simp [smul_smul, mul_inv_cancel₀ hρ.ne']
  right_inv _ := Subtype.ext <| by simp [smul_smul, inv_mul_cancel₀ hρ.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma center_chart_at {X : Type*} [TopologicalSpace X] {S : Set X} {x₀ : X}
    {D : ℕ} {U₀ : Set X} (hU₀ : IsOpen U₀) (hxU₀ : x₀ ∈ U₀) (hxS : x₀ ∈ S)
    {V : Set (E D)} (hV : IsOpen V) (φ : ↥(S ∩ U₀) ≃ₜ ↥V) :
    ∃ (U : Set X) (_ : IsOpen U) (hxU : x₀ ∈ U) (e : ↥(S ∩ U) ≃ₜ ↥(ball (0 : E D) 1)),
      e ⟨x₀, hxS, hxU⟩ = ⟨0, mem_ball_self zero_lt_one⟩ := by
  let y₀ : E D := (φ ⟨x₀, hxS, hxU₀⟩).1
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hV y₀ (φ ⟨x₀, hxS, hxU₀⟩).2
  obtain ⟨U₁, hU₁, e₁, he₁, hU₁iff⟩ := homeo_restrict_open φ.symm (U := ball y₀ ρ) isOpen_ball
  have hxU : x₀ ∈ U₀ ∩ U₁ :=
    ⟨hxU₀, (hU₁iff ⟨x₀, hxS, hxU₀⟩).mpr (by simpa [Homeomorph.symm_symm, y₀] using mem_ball_self (x := y₀) hρ)⟩
  refine ⟨U₀ ∩ U₁, hU₀.inter hU₁, hxU,
    ((Homeomorph.setCongr (by ext; simp [and_assoc])).trans e₁.symm).trans
      ((Homeomorph.setCongr (inter_eq_right.mpr hball)).trans (ballTranslateScale y₀ hρ)), Subtype.ext ?_⟩
  have h1 : (e₁.symm ⟨x₀, ⟨hxS, hxU₀⟩, hxU.2⟩).1 = y₀ := by
    have h2 : e₁ ⟨y₀, (φ ⟨x₀, hxS, hxU₀⟩).2, mem_ball_self hρ⟩ = ⟨x₀, ⟨hxS, hxU₀⟩, hxU.2⟩ :=
      Subtype.ext (by rw [he₁]; exact congrArg Subtype.val (φ.symm_apply_apply _))
    rw [← h2, e₁.symm_apply_apply]
  change ρ⁻¹ • ((e₁.symm ⟨x₀, ⟨hxS, hxU₀⟩, hxU.2⟩).1 - y₀) = 0; rw [h1, sub_self, smul_zero]

private lemma euclidean_dim_le_of_retract {X : Type*} [TopologicalSpace X] {S : Set X} {x₀ : X}
    {D m : ℕ} {U : Set X} (hU : IsOpen U) (hxU : x₀ ∈ U) (hxS : x₀ ∈ S)
    (e : ↥(S ∩ U) ≃ₜ ↥(ball (0 : E D) 1)) (he0 : e ⟨x₀, hxS, hxU⟩ = ⟨0, mem_ball_self zero_lt_one⟩)
    (sec₀ : C(E m, S)) (ret₀ : C(S, E m))
    (hsec0 : (sec₀ 0).1 = x₀) (hret_sec : ∀ v, ret₀ (sec₀ v) = v)
    (hret0 : ∀ p : S, ret₀ p = 0 ↔ p.1 = x₀) : D ≤ m := by
  obtain ⟨O, hO, _, _, hOiff⟩ := homeo_restrict_open e.symm (U := ball (0 : E D) (1 / 2)) isOpen_ball
  have h0_mem : (0 : E m) ∈ (fun v => (sec₀ v).1) ⁻¹' (U ∩ O) :=
    ⟨by simpa [hsec0] using hxU, by
      have : (⟨(sec₀ 0).1, (sec₀ 0).2, by simpa [hsec0] using hxU⟩ : ↥(S ∩ U)) = ⟨x₀, hxS, hxU⟩ := Subtype.ext hsec0
      rw [hOiff ⟨(sec₀ 0).1, (sec₀ 0).2, by simpa [hsec0] using hxU⟩, Homeomorph.symm_symm, this, he0]
      exact mem_ball_self (by norm_num)⟩
  obtain ⟨δ', hδ', hδ'sub⟩ := Metric.isOpen_iff.mp ((hU.inter hO).preimage (continuous_subtype_val.comp sec₀.continuous)) 0 h0_mem
  have hsec_in : ∀ v ∈ closedBall (0 : E m) (δ' / 2), (sec₀ v).1 ∈ U ∩ O := fun v hv =>
    hδ'sub (by rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hv])
  have hball_sub : ∀ y : closedBall (0 : E D) (1 / 2), y.1 ∈ ball (0 : E D) 1 := fun y => by
    rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp y.2]
  let sec : C(closedBall (0 : E m) (δ' / 2), closedBall (0 : E D) (1 / 2)) :=
    ⟨fun v => ⟨(e ⟨(sec₀ v.1).1, (sec₀ v.1).2, (hsec_in v.1 v.2).1⟩).1,
      ball_subset_closedBall ((hOiff ⟨(sec₀ v.1).1, (sec₀ v.1).2, (hsec_in v.1 v.2).1⟩).mp (hsec_in v.1 v.2).2)⟩,
      (continuous_subtype_val.comp (e.continuous.comp
        ((continuous_subtype_val.comp (sec₀.continuous.comp continuous_subtype_val)).subtype_mk _))).subtype_mk _⟩
  let ret : C(closedBall (0 : E D) (1 / 2), E m) :=
    ⟨fun y => ret₀ ⟨(e.symm ⟨y.1, hball_sub y⟩).1, (e.symm ⟨y.1, hball_sub y⟩).2.1⟩,
      ret₀.continuous.comp ((continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _)⟩
  refine ball_retract_le (half_pos hδ') (by norm_num : (0 : ℝ) < 1 / 2) sec ret (fun v => ?_) (fun y => ?_)
  · have h2 : (⟨(e.symm ⟨(sec v).1, hball_sub (sec v)⟩).1, (e.symm _).2.1⟩ : S) = sec₀ v.1 := Subtype.ext <| by
      change (e.symm (e ⟨(sec₀ v.1).1, (sec₀ v.1).2, (hsec_in v.1 v.2).1⟩)).1 = (sec₀ v.1).1; rw [e.symm_apply_apply]
    show ret₀ _ = v.1; rw [h2, hret_sec]
  · change ret₀ _ = 0 ↔ y.1 = 0; rw [hret0]
    refine ⟨fun h0 => by simpa [he0] using congrArg (fun p => (e p).1) (Subtype.ext h0 : e.symm ⟨y.1, hball_sub y⟩ = ⟨x₀, hxS, hxU⟩),
      fun h0 => by rw [show (⟨y.1, hball_sub y⟩ : ↥(ball (0 : E D) 1)) = e ⟨x₀, hxS, hxU⟩ from Subtype.ext (by rw [h0, he0]),
        e.symm_apply_apply]⟩

private lemma euclidean_dim_ge_of_chart {X : Type*} [TopologicalSpace X] {S : Set X}
    {D N : ℕ} {U W : Set X} {V : Set (E N)} {y : X} (hyS : y ∈ S)
    (hU : IsOpen U) (hyU : y ∈ U) (e₀ : ↥(S ∩ U) ≃ₜ ↥(ball (0 : E D) 1))
    (hW : IsOpen W) (hyW : y ∈ W) (hV : IsOpen V) (ψ₀ : ↥(S ∩ W) ≃ₜ ↥V) : N ≤ D := by
  obtain ⟨U₁, hU₁, hyU₁, e, he0⟩ := center_chart_at hU hyU hyS isOpen_ball e₀
  obtain ⟨W₁, hW₁, hyW₁, ψ, hψ0⟩ := center_chart_at hW hyW hyS hV ψ₀
  obtain ⟨Ω', hΩ', e₁, he₁, hΩ'iff⟩ := homeo_restrict_open e hW₁
  obtain ⟨B', hB', e₂, he₂, hB'iff⟩ := homeo_restrict_open ψ hU₁
  let g : ↥(ball (0 : E D) 1 ∩ Ω') ≃ₜ ↥(ball (0 : E N) 1 ∩ B') :=
    e₁.symm.trans ((Homeomorph.setCongr (by ext; simp; tauto)).trans e₂)
  have h0Ω : (0 : E D) ∈ ball (0 : E D) 1 ∩ Ω' :=
    ⟨mem_ball_self zero_lt_one, (hΩ'iff ⟨0, mem_ball_self zero_lt_one⟩).mpr (by rw [← he0, e.symm_apply_apply]; exact hyW₁)⟩
  have h0B : (0 : E N) ∈ ball (0 : E N) 1 ∩ B' :=
    ⟨mem_ball_self zero_lt_one, (hB'iff ⟨0, mem_ball_self zero_lt_one⟩).mpr (by rw [← hψ0, ψ.symm_apply_apply]; exact hyU₁)⟩
  have hg0 : g ⟨0, h0Ω⟩ = ⟨0, h0B⟩ := Subtype.ext <| by
    have h1 : (e₁.symm ⟨0, h0Ω⟩).1 = y := by
      have : e₁ ⟨y, ⟨hyS, hyU₁⟩, hyW₁⟩ = ⟨0, h0Ω⟩ := Subtype.ext ((he₁ _).trans (congrArg Subtype.val he0))
      rw [← this, e₁.symm_apply_apply]
    change (e₂ ⟨(e₁.symm ⟨0, h0Ω⟩).1, _⟩).1 = 0
    rw [he₂]
    exact congrArg Subtype.val ((congrArg ψ (Subtype.ext h1 : (⟨(e₁.symm ⟨0, h0Ω⟩).1, _⟩ : ↥(S ∩ W₁)) = ⟨y, hyS, hyW₁⟩)).trans hψ0)
  obtain ⟨r', hr', hr'sub⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter hB') 0 h0B
  obtain ⟨O', hO', _, _, hO'iff⟩ := homeo_restrict_open g.symm (U := ball (0 : E N) (r' / 2)) isOpen_ball
  have h0O' : (0 : E D) ∈ (ball (0 : E D) 1 ∩ Ω') ∩ O' :=
    ⟨h0Ω, (hO'iff ⟨0, h0Ω⟩).mpr (by rw [Homeomorph.symm_symm, hg0]; exact mem_ball_self (half_pos hr'))⟩
  obtain ⟨δ', hδ', hδ'sub⟩ := Metric.isOpen_iff.mp ((isOpen_ball.inter hΩ').inter hO') 0 h0O'
  have hδ_in : ∀ v ∈ closedBall (0 : E D) (δ' / 2), v ∈ (ball (0 : E D) 1 ∩ Ω') ∩ O' := fun v hv =>
    hδ'sub (by rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hv])
  have hr_in : ∀ w ∈ closedBall (0 : E N) (r' / 2), w ∈ ball (0 : E N) 1 ∩ B' := fun w hw =>
    hr'sub (by rw [mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hw])
  let sec : C(closedBall (0 : E D) (δ' / 2), closedBall (0 : E N) (r' / 2)) :=
    ⟨fun v => ⟨(g ⟨v.1, (hδ_in v.1 v.2).1⟩).1, ball_subset_closedBall ((hO'iff ⟨v.1, (hδ_in v.1 v.2).1⟩).mp (hδ_in v.1 v.2).2)⟩,
      (continuous_subtype_val.comp (g.continuous.comp (continuous_subtype_val.subtype_mk fun v => (hδ_in v.1 v.2).1))).subtype_mk _⟩
  let ret : C(closedBall (0 : E N) (r' / 2), E D) :=
    ⟨fun w => (g.symm ⟨w.1, hr_in w.1 w.2⟩).1,
      continuous_subtype_val.comp (g.symm.continuous.comp (continuous_subtype_val.subtype_mk fun w => hr_in w.1 w.2))⟩
  refine ball_retract_le (half_pos hδ') (half_pos hr') sec ret
    (fun v => by change (g.symm (g ⟨v.1, _⟩)).1 = v.1; rw [g.symm_apply_apply]) (fun w => ?_)
  change (g.symm ⟨w.1, hr_in w.1 w.2⟩).1 = 0 ↔ w.1 = 0
  refine ⟨fun h0 => by simpa [hg0] using congrArg (fun p => (g p).1) (Subtype.ext h0 : g.symm ⟨w.1, hr_in w.1 w.2⟩ = ⟨0, h0Ω⟩),
    fun h0 => by rw [show (⟨w.1, hr_in w.1 w.2⟩ : ↥(ball (0 : E N) 1 ∩ B')) = g ⟨0, h0Ω⟩ from Subtype.ext (by rw [h0, hg0]),
      g.symm_apply_apply]⟩

/-! ### 5. Unified general cone singularity theorem -/

lemma matrix_rank_le_one_iff {r d : ℕ} (M : Matrix (Fin r) (Fin d) ℝ) :
    M.rank ≤ 1 ↔ ∃ (u : Fin r → ℝ) (w : Fin d → ℝ), ∀ i j, M i j = u i * w j := by
  constructor
  · intro hrank
    by_cases hM : M = 0
    · exact ⟨0, 0, fun _ _ => by simp [hM]⟩
    · obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀, M i₀ j₀ ≠ 0 := by by_contra hall; push Not at hall; exact hM (Matrix.ext hall)
      let u : Fin r → ℝ := fun i => M i j₀
      have heq : Submodule.span ℝ {u} = LinearMap.range M.mulVecLin :=
        Submodule.eq_of_le_of_finrank_le
          (Submodule.span_singleton_le_iff_mem _ _ |>.mpr ⟨Pi.single j₀ 1, by ext i; simp [Matrix.mulVec_single, u]⟩)
          (by rw [finrank_span_singleton (fun h => hij (congrFun h i₀))]; exact hrank)
      have hcol : ∀ j : Fin d, ∃ c : ℝ, (fun i => M i j) = c • u := fun j =>
        let ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (heq.symm ▸ ⟨Pi.single j 1, by ext i; simp [Matrix.mulVec_single]⟩)
        ⟨c, hc.symm⟩
      choose w hw using hcol
      exact ⟨u, w, fun i j => by simpa [mul_comm] using congrFun (hw j) i⟩
  · rintro ⟨u, w, hM⟩
    have hsub : LinearMap.range M.mulVecLin ≤ Submodule.span ℝ {u} := by
      rintro _ ⟨v, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨∑ j, w j * v j, funext fun i => ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hM, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    refine (Submodule.finrank_mono hsub).trans ?_
    by_cases hu : u = 0
    · rw [show Submodule.span ℝ {u} = ⊥ by simp [hu], finrank_bot]; exact Nat.zero_le 1
    · rw [finrank_span_singleton hu]

abbrev RankOneCone (e r d : ℕ) : Set ((Fin e → ℝ) × Matrix (Fin r) (Fin d) ℝ) := {p | p.2.rank ≤ 1}

private lemma cone_regular_chart (e r d : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d) :
    let W : Set ((Fin e → ℝ) × Matrix (Fin r) (Fin d) ℝ) := {p | 0 < p.2 ⟨0, hr⟩ ⟨0, hd⟩}
    let V : Set (E (e + 1 + (r - 1) + (d - 1))) := {z | 0 < z.ofLp ⟨e, by omega⟩}
    IsOpen W ∧ IsOpen V ∧ Nonempty (↥(RankOneCone e r d ∩ W) ≃ₜ ↥V) := by
  set N := e + 1 + (r - 1) + (d - 1)
  let i0 : Fin r := ⟨0, hr⟩; let j0 : Fin d := ⟨0, hd⟩
  let toCoord : (Fin e → ℝ) × Matrix (Fin r) (Fin d) ℝ → E N := fun p =>
    WithLp.toLp 2 fun k : Fin N =>
      if h1 : k.1 < e then p.1 ⟨k.1, h1⟩
      else if h2 : k.1 < e + 1 then p.2 i0 j0
      else if h3 : k.1 < e + 1 + (r - 1) then p.2 ⟨k.1 - (e + 1) + 1, by omega⟩ j0
      else p.2 i0 ⟨k.1 - (e + 1 + (r - 1)) + 1, by omega⟩
  let fromCoord : E N → (Fin e → ℝ) × Matrix (Fin r) (Fin d) ℝ := fun z =>
    let a : ℝ := z.ofLp ⟨e, by omega⟩
    (fun l => z.ofLp ⟨l.1, by omega⟩,
     fun i j => (if hi : i.1 = 0 then a else z.ofLp ⟨e + 1 + (i.1 - 1), by omega⟩) *
                (if hj : j.1 = 0 then a else z.ofLp ⟨e + 1 + (r - 1) + (j.1 - 1), by omega⟩) / a)
  have hto_cont : Continuous toCoord := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by split_ifs <;> fun_prop)
  have hfrom_cont : ContinuousOn fromCoord {z : E N | 0 < z.ofLp ⟨e, by omega⟩} :=
    ContinuousOn.prodMk (continuousOn_pi.mpr fun _ => (PiLp.continuous_apply 2 _ _).continuousOn)
      (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
        ((by split_ifs <;> exact (PiLp.continuous_apply 2 _ _).continuousOn : ContinuousOn _ _).mul
          (by split_ifs <;> exact (PiLp.continuous_apply 2 _ _).continuousOn)).div
          (PiLp.continuous_apply 2 _ _).continuousOn fun _ hz => hz.ne')
  have hright : ∀ z : E N, 0 < z.ofLp ⟨e, by omega⟩ → toCoord (fromCoord z) = z := fun z hz => by
    ext k; simp only [toCoord, fromCoord]
    by_cases h1 : k.1 < e
    · simp only [h1, dite_true]
    · by_cases h2 : k.1 < e + 1
      · simp only [h1, h2, dite_false, dite_true, i0, j0, mul_div_cancel_right₀ _ hz.ne']
        exact congrArg z.ofLp (Fin.ext (by dsimp; omega))
      · by_cases h3 : k.1 < e + 1 + (r - 1)
        · simp only [h1, h2, h3, dite_false, dite_true, j0, show ¬ (k.1 - (e + 1) + 1 = 0) by omega,
            mul_div_cancel_right₀ _ hz.ne']
          exact congrArg z.ofLp (Fin.ext (by dsimp; omega))
        · simp only [h1, h2, h3, dite_false, dite_true, i0, show ¬ (k.1 - (e + 1 + (r - 1)) + 1 = 0) by omega]
          rw [mul_div_cancel_left₀ _ hz.ne']; exact congrArg z.ofLp (Fin.ext (by dsimp; omega))
  refine ⟨isOpen_lt continuous_const (by fun_prop), isOpen_lt continuous_const (PiLp.continuous_apply 2 _ _),
    ⟨{ toFun := fun p => ⟨toCoord p.1, by simpa [toCoord] using p.2.2⟩
       invFun := fun z => ⟨fromCoord z.1,
         (matrix_rank_le_one_iff _).mpr ⟨_, _, fun _ _ => by dsimp only [fromCoord]; rw [mul_div_assoc]⟩,
         by have hz : 0 < z.1.ofLp ⟨e, by omega⟩ := z.2
            show 0 < (fromCoord z.1).2 i0 j0; simp [fromCoord, i0, j0, mul_div_cancel_right₀ _ hz.ne', hz]⟩
       left_inv := fun ⟨⟨v, M⟩, hM, hM00⟩ => Subtype.ext <| by
         obtain ⟨u, w, hMw⟩ := (matrix_rank_le_one_iff M).mp hM
         have ha : (toCoord (v, M)).ofLp ⟨e, by omega⟩ = M i0 j0 := by simp [toCoord]
         refine Prod.ext (funext fun _ => by simp [fromCoord, toCoord]) (Matrix.ext fun i j => ?_)
         simp only [fromCoord, ha]
         have hcol : (if hi : i.1 = 0 then M i0 j0 else (toCoord (v, M)).ofLp ⟨e + 1 + (i.1 - 1), by omega⟩) = M i j0 := by
           split_ifs with hi
           · rw [show i = i0 from Fin.ext hi]
           · simp only [toCoord, show ¬ (e + 1 + (i.1 - 1) < e) by omega, show ¬ (e + 1 + (i.1 - 1) < e + 1) by omega,
               show e + 1 + (i.1 - 1) < e + 1 + (r - 1) by omega, dite_false, dite_true]
             exact congrArg (fun x => M x j0) (Fin.ext (by dsimp; omega))
         have hrow : (if hj : j.1 = 0 then M i0 j0 else (toCoord (v, M)).ofLp ⟨e + 1 + (r - 1) + (j.1 - 1), by omega⟩) = M i0 j := by
           split_ifs with hj
           · rw [show j = j0 from Fin.ext hj]
           · simp only [toCoord, show ¬ (e + 1 + (r - 1) + (j.1 - 1) < e) by omega,
               show ¬ (e + 1 + (r - 1) + (j.1 - 1) < e + 1) by omega,
               show ¬ (e + 1 + (r - 1) + (j.1 - 1) < e + 1 + (r - 1)) by omega, dite_false]
             exact congrArg (fun x => M i0 x) (Fin.ext (by dsimp; omega))
         rw [hcol, hrow, hMw i j0, hMw i0 j, hMw i0 j0, hMw i j]
         have huw : u i0 * w j0 ≠ 0 := by rw [← hMw]; exact hM00.ne'
         rw [← mul_div_cancel_right₀ (u i * w j) huw]; ring
       right_inv := fun z => Subtype.ext (hright z.1 z.2)
       continuous_toFun := (hto_cont.comp continuous_subtype_val).subtype_mk fun p => by simpa [toCoord] using p.2.2
       continuous_invFun := (hfrom_cont.comp_continuous continuous_subtype_val fun z => z.2).subtype_mk _ }⟩⟩

private theorem cone_not_euclidean {e r d m : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (hlt : m < e + r + d - 1)
    (sec : C(E m, RankOneCone e r d)) (ret : C(RankOneCone e r d, E m))
    (hsec0 : (sec 0).1 = (0, 0)) (hret_sec : ∀ v, ret (sec v) = v) (hret0 : ∀ p, ret p = 0 ↔ p.1 = (0, 0)) :
    ¬ EuclideanAtSubset (RankOneCone e r d) (0, 0) := by
  rintro ⟨hxS, U₀, hU₀, h0U₀, D, V₀, hV₀, ⟨φ₀⟩⟩
  obtain ⟨U, hU, h0U, φ, hφ0⟩ := center_chart_at hU₀ h0U₀ hxS hV₀ φ₀
  have hDm : D ≤ m := euclidean_dim_le_of_retract hU h0U hxS φ hφ0 sec ret hsec0 hret_sec hret0
  let ray : ℝ → (Fin e → ℝ) × Matrix (Fin r) (Fin d) ℝ :=
    fun ε => (0, fun i j => if i = ⟨0, hr⟩ ∧ j = ⟨0, hd⟩ then ε else 0)
  have hray_cont : Continuous ray := continuous_const.prodMk (continuous_pi fun _ => continuous_pi fun _ => by split_ifs <;> fun_prop)
  obtain ⟨η, hη, hηsub⟩ := Metric.isOpen_iff.mp (hU.preimage hray_cont) 0
    (by show ray 0 ∈ U; rwa [show ray 0 = (0, 0) by ext <;> simp [ray]])
  have hε : 0 < η / 2 := half_pos hη
  have hmemC : ray (η / 2) ∈ RankOneCone e r d := (matrix_rank_le_one_iff _).mpr
    ⟨fun i => if i = ⟨0, hr⟩ then η / 2 else 0, fun j => if j = ⟨0, hd⟩ then 1 else 0,
     fun i j => by by_cases hi : i = ⟨0, hr⟩ <;> by_cases hj : j = ⟨0, hd⟩ <;> simp [ray, hi, hj]⟩
  obtain ⟨hW, hV, ⟨ψ⟩⟩ := cone_regular_chart e r d hr hd
  have hND := euclidean_dim_ge_of_chart hmemC hU (hηsub (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]; linarith))
    φ hW (by simpa [ray] using hε) hV ψ
  omega

/-! ### 6. Real rank-one cone singularity (Theorem 9: `r = 2, d ≥ 2`) -/

theorem rank_one_cone_singularity_thm (d e : ℕ) (hd : 2 ≤ d) :
    ¬ EuclideanAtSubset {p : (Fin e → ℝ) × Matrix (Fin 2) (Fin d) ℝ | p.2.rank ≤ 1} (0, 0) := by
  let i0 : Fin d := ⟨0, by omega⟩; let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by simpa [i0, i1] using congrArg Fin.val h
  let S : Matrix (Fin 2) (Fin d) ℝ → ℝ := fun M => (∑ j, M 0 j ^ 2) + (∑ j, M 1 j ^ 2)
  let retM : Matrix (Fin 2) (Fin d) ℝ → ℝ × ℝ := fun M =>
    let d0 := 2 * Real.sqrt (S M)
    (((∑ j, M 0 j ^ 2) - (∑ j, M 1 j ^ 2)) / d0, (2 * ∑ j, M 0 j * M 1 j) / d0)
  have hretM_cont : Continuous retM := by
    have hS_cont : Continuous S := by fun_prop
    have h1_cont : Continuous (fun M : Matrix (Fin 2) (Fin d) ℝ => (∑ j, M 0 j ^ 2) - (∑ j, M 1 j ^ 2)) := by fun_prop
    have h2_cont : Continuous (fun M : Matrix (Fin 2) (Fin d) ℝ => 2 * ∑ j, M 0 j * M 1 j) := by fun_prop
    have hcomp : ∀ (num : Matrix (Fin 2) (Fin d) ℝ → ℝ), Continuous num → (∀ M, |num M| ≤ S M) →
        Continuous (fun M => num M / (2 * Real.sqrt (S M))) := fun num hnum hbd =>
      continuous_iff_continuousAt.mpr fun M => by
        by_cases hSM : S M = 0
        · rw [ContinuousAt, show num M / (2 * Real.sqrt (S M)) = 0 by simp [hSM]]
          refine squeeze_zero_norm (fun N => ?_) (by simpa [hSM] using ((Continuous.sqrt hS_cont).continuousAt (x := M)).tendsto)
          rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (S N))]
          by_cases hSN : S N = 0
          · simp [hSN]
          · have hpos : 0 < S N := lt_of_le_of_ne (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Ne.symm hSN)
            calc |num N| / (2 * Real.sqrt (S N)) ≤ S N / (2 * Real.sqrt (S N)) := div_le_div_of_nonneg_right (hbd N) (by positivity)
              _ ≤ S N / Real.sqrt (S N) := div_le_div_of_nonneg_left hpos.le (Real.sqrt_pos.mpr hpos) (by linarith [Real.sqrt_pos.mpr hpos])
              _ = Real.sqrt (S N) := Real.div_sqrt
        · have hpos : 0 < S M := lt_of_le_of_ne (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Ne.symm hSM)
          exact hnum.continuousAt.div (continuous_const.mul (Continuous.sqrt hS_cont)).continuousAt (by positivity)
    refine Continuous.prodMk (hcomp _ h1_cont fun M => abs_le.mpr ⟨by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (M 0 j)],
        by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (M 1 j)]⟩)
      (hcomp _ h2_cont fun M => by
        have hcs : ∀ j : Fin d, 2 * (M 0 j * M 1 j) ≤ M 0 j ^ 2 + M 1 j ^ 2 ∧ -(M 0 j ^ 2 + M 1 j ^ 2) ≤ 2 * (M 0 j * M 1 j) :=
          fun j => ⟨by nlinarith [sq_nonneg (M 0 j - M 1 j)], by nlinarith [sq_nonneg (M 0 j + M 1 j)]⟩
        rw [abs_le, Finset.mul_sum]
        refine ⟨?_, ?_⟩
        · have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hcs j).2
          simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib] at this; exact this
        · have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hcs j).1
          simp only [Finset.sum_add_distrib] at this; exact this)
  let matSec : ℝ → ℝ → Matrix (Fin 2) (Fin d) ℝ := fun a b i j =>
    let ρ := Real.sqrt (a ^ 2 + b ^ 2)
    if j = i0 then (if i = 0 then ρ + a else b)
    else if j = i1 then (if i = 0 then b else ρ - a)
    else 0
  have hmatSec_rank : ∀ a b, (matSec a b).rank ≤ 1 := fun a b => by
    rw [matrix_rank_le_one_iff]; set ρ := Real.sqrt (a ^ 2 + b ^ 2)
    have hρsq : ρ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    by_cases hpa : ρ + a = 0
    · have ha : a = -ρ := by linarith
      have hb : b = 0 := by rw [ha] at hρsq; nlinarith
      refine ⟨fun i => if i = 0 then 0 else 2 * ρ, fun j => if j = i1 then 1 else 0, fun i j => ?_⟩
      change (if j = i0 then (if i = 0 then ρ + a else b) else if j = i1 then (if i = 0 then b else ρ - a) else 0) = _
      fin_cases i <;> by_cases hj0 : j = i0 <;> by_cases hj1 : j = i1 <;>
        first | exact (h01 (hj0.symm.trans hj1)).elim | simp [ha, hb, hj0, hj1, h01, h01.symm] <;> ring
    · refine ⟨fun i => if i = 0 then ρ + a else b,
        fun j => if j = i0 then 1 else if j = i1 then b / (ρ + a) else 0, fun i j => ?_⟩
      change (if j = i0 then (if i = 0 then ρ + a else b) else if j = i1 then (if i = 0 then b else ρ - a) else 0) = _
      fin_cases i <;> by_cases hj0 : j = i0 <;> by_cases hj1 : j = i1 <;>
        first | exact (h01 (hj0.symm.trans hj1)).elim | simp [hj0, hj1, h01.symm] <;> field_simp [hpa]
      nlinarith
  have hmatSec_cont : Continuous (fun p : ℝ × ℝ => matSec p.1 p.2) :=
    continuous_pi fun i => continuous_pi fun j => by dsimp only [matSec]; split_ifs <;> fun_prop
  let sec : C(E (e + 2), RankOneCone e 2 d) :=
    ⟨fun v => ⟨(fun l => v.ofLp ⟨l.1, by omega⟩, matSec (v.ofLp ⟨e, by omega⟩) (v.ofLp ⟨e + 1, by omega⟩)), hmatSec_rank _ _⟩,
      ((continuous_pi fun _ => PiLp.continuous_apply 2 (fun _ : Fin (e + 2) => ℝ) _).prodMk
        (hmatSec_cont.comp ((PiLp.continuous_apply 2 (fun _ : Fin (e + 2) => ℝ) _).prodMk
          (PiLp.continuous_apply 2 (fun _ : Fin (e + 2) => ℝ) _)))).subtype_mk _⟩
  let retFn : (Fin e → ℝ) × Matrix (Fin 2) (Fin d) ℝ → E (e + 2) := fun p =>
    WithLp.toLp 2 fun k : Fin (e + 2) =>
      if h : k.1 < e then p.1 ⟨k.1, h⟩ else if k.1 = e then (retM p.2).1 else (retM p.2).2
  have hretFn_cont : Continuous retFn := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => by
    split_ifs
    · exact (continuous_apply _).comp continuous_fst
    · exact continuous_fst.comp (hretM_cont.comp continuous_snd)
    · exact continuous_snd.comp (hretM_cont.comp continuous_snd))
  let ret : C(RankOneCone e 2 d, E (e + 2)) := ⟨fun p => retFn p.1, hretFn_cont.comp continuous_subtype_val⟩
  refine cone_not_euclidean (e := e) (r := 2) (d := d) (m := e + 2) (by omega) (by omega) (by omega)
    sec ret (by ext <;> simp [sec, matSec]) (fun v => ?_) (fun ⟨⟨v, M⟩, hM⟩ => ?_)
  · ext k; simp only [ret, sec, retFn, ContinuousMap.coe_mk, WithLp.ofLp_toLp]
    set a := v.ofLp ⟨e, by omega⟩; set b := v.ofLp ⟨e + 1, by omega⟩; set ρ := Real.sqrt (a ^ 2 + b ^ 2)
    have hsum2 : ∀ f : Fin d → ℝ, (∀ j, j ≠ i0 → j ≠ i1 → f j = 0) → ∑ j, f j = f i0 + f i1 := fun f hf => by
      rw [← Finset.sum_subset (Finset.subset_univ {i0, i1}), Finset.sum_pair h01]
      intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; exact hf j hj.1 hj.2
    have hρsq : ρ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hS_eq : S (matSec a b) = 4 * ρ ^ 2 := by
      simp only [S]
      rw [hsum2 _ (fun j h0 h1 => by simp [matSec, h0, h1]), hsum2 _ (fun j h0 h1 => by simp [matSec, h0, h1])]
      simp only [matSec, ite_true, ite_false, h01.symm, Fin.isValue, Fin.reduceEq]
      change ((ρ + a) ^ 2 + b ^ 2) + (b ^ 2 + (ρ - a) ^ 2) = 4 * ρ ^ 2; linear_combination -2 * hρsq
    have hsqrtS : Real.sqrt (S (matSec a b)) = 2 * ρ := by
      rw [hS_eq, show 4 * ρ ^ 2 = (2 * ρ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    split_ifs with h1 h2
    · rfl
    · rw [show k = ⟨e, by omega⟩ from Fin.ext h2]; change (retM (matSec a b)).1 = a
      by_cases hρ : ρ = 0
      · simp only [retM, hsqrtS, hρ, mul_zero, div_zero]; exact (show a = 0 by nlinarith).symm
      · simp only [retM, hsqrtS]
        rw [hsum2 _ (fun j h0 h1 => by simp [matSec, h0, h1]), hsum2 _ (fun j h0 h1 => by simp [matSec, h0, h1])]
        simp only [matSec, ite_true, ite_false, h01.symm, Fin.isValue, Fin.reduceEq]
        change ((ρ + a) ^ 2 + b ^ 2 - (b ^ 2 + (ρ - a) ^ 2)) / (2 * (2 * ρ)) = a; field_simp [hρ]; ring
    · rw [show k = ⟨e + 1, by omega⟩ from Fin.ext (by dsimp; omega)]; change (retM (matSec a b)).2 = b
      by_cases hρ : ρ = 0
      · simp only [retM, hsqrtS, hρ, mul_zero, div_zero]; exact (show b = 0 by nlinarith).symm
      · simp only [retM, hsqrtS]
        rw [hsum2 _ (fun j h0 h1 => by simp [matSec, h0, h1])]
        simp only [matSec, ite_true, ite_false, h01.symm, Fin.isValue, Fin.reduceEq]
        change 2 * ((ρ + a) * b + b * (ρ - a)) / (2 * (2 * ρ)) = b; field_simp [hρ]; ring
  · constructor
    · intro h0
      have hv : v = 0 := funext fun l => by
        simpa [ret, retFn] using congrArg (fun z : E (e + 2) => z.ofLp ⟨l.1, by omega⟩) h0
      refine Prod.ext hv ?_; change M = 0
      by_cases hSM : S M = 0
      · have h0' : ∑ j, M 0 j ^ 2 = 0 := by
          linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (M 0 j),
            Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (M 1 j)]
        have h1' : ∑ j, M 1 j ^ 2 = 0 := by linarith
        ext i j; fin_cases i
        · exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (M 0 k)).mp h0' j (Finset.mem_univ j))
        · exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (M 1 k)).mp h1' j (Finset.mem_univ j))
      · have hd0 : 2 * Real.sqrt (S M) ≠ 0 := by
          have : 0 < S M := lt_of_le_of_ne (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Ne.symm hSM)
          positivity
        have he0 : (∑ j, M 0 j ^ 2) - (∑ j, M 1 j ^ 2) = 0 := (div_eq_zero_iff.mp (by
          simpa [ret, retFn, retM] using congrArg (fun z : E (e + 2) => z.ofLp ⟨e, by omega⟩) h0)).resolve_right hd0
        have he1 : 2 * ∑ j, M 0 j * M 1 j = 0 := (div_eq_zero_iff.mp (by
          simpa [ret, retFn, retM, show ¬ (e + 1 < e) by omega, show ¬ (e + 1 = e) by omega] using
            congrArg (fun z : E (e + 2) => z.ofLp ⟨e + 1, by omega⟩) h0)).resolve_right hd0
        obtain ⟨u, w, hMw⟩ := (matrix_rank_le_one_iff M).mp hM
        set s := ∑ j : Fin d, w j ^ 2
        have h0' : (u 0 ^ 2 - u 1 ^ 2) * s = 0 := by rw [← he0]; simp only [hMw, s, mul_pow, ← Finset.mul_sum]; ring
        have h1' : (2 * u 0 * u 1) * s = 0 := by
          have : ∑ j, u 0 * w j * (u 1 * w j) = (u 0 * u 1) * s := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          simp only [hMw] at he1; linarith
        have hzero : (u 0 ^ 2 + u 1 ^ 2) * s = 0 := sq_eq_zero_iff.mp (by linear_combination (u 0 ^ 2 - u 1 ^ 2) * s * h0' + (2 * u 0 * u 1) * s * h1')
        rcases mul_eq_zero.mp hzero with hu | hs
        · ext i j; rw [hMw, Matrix.zero_apply]; fin_cases i <;> simp [show u 0 = 0 by nlinarith, show u 1 = 0 by nlinarith]
        · ext i j; rw [hMw, sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (w k)).mp hs j (Finset.mem_univ j)), mul_zero]; rfl
    · intro h0; rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      ext k; simp only [ret, retFn, retM, S, ContinuousMap.coe_mk, WithLp.ofLp_toLp, PiLp.zero_apply]; split_ifs <;> simp

/-! ### 7. Unitary rank-one cone singularity (`r = 3, d = 4 * k, k ≥ 1`) -/

theorem unitary_cone_singularity (e k : ℕ) (hk : 1 ≤ k) :
    ¬ EuclideanAtSubset (RankOneCone e 3 (k * 4)) (0, 0) := by
  let eqv : Fin k × Fin 4 ≃ Fin (k * 4) := finProdFinEquiv
  let qRet : Matrix (Fin 3) (Fin (k * 4)) ℝ → (Fin (k * 4) → ℝ) := fun W l =>
    let p := eqv.symm l
    ![W 0 (eqv (p.1, 0)) - W 1 (eqv (p.1, 1)) - W 2 (eqv (p.1, 2)),
      W 0 (eqv (p.1, 1)) + W 1 (eqv (p.1, 0)) + W 2 (eqv (p.1, 3)),
      W 0 (eqv (p.1, 2)) - W 1 (eqv (p.1, 3)) + W 2 (eqv (p.1, 0)),
      W 0 (eqv (p.1, 3)) + W 1 (eqv (p.1, 2)) - W 2 (eqv (p.1, 1))] p.2
  have hqRet_cont : Continuous qRet := continuous_pi fun l => by
    dsimp only [qRet]; generalize (eqv.symm l).2 = a; fin_cases a <;> simp <;> fun_prop
  let retFn : (Fin e → ℝ) × Matrix (Fin 3) (Fin (k * 4)) ℝ → E (e + k * 4) := fun p =>
    WithLp.toLp 2 fun l : Fin (e + k * 4) => if h : l.1 < e then p.1 ⟨l.1, h⟩ else qRet p.2 ⟨l.1 - e, by omega⟩
  let secFn : E (e + k * 4) → (Fin e → ℝ) × Matrix (Fin 3) (Fin (k * 4)) ℝ := fun v =>
    (fun l => v.ofLp ⟨l.1, by omega⟩, fun i j => if i = 0 then v.ofLp ⟨e + j.1, by omega⟩ else 0)
  let sec : C(E (e + k * 4), RankOneCone e 3 (k * 4)) :=
    ⟨fun v => ⟨secFn v, (matrix_rank_le_one_iff _).mpr ⟨fun i => if i = 0 then 1 else 0, fun j => v.ofLp ⟨e + j.1, by omega⟩,
        fun _ _ => by dsimp [secFn]; split_ifs <;> simp⟩⟩,
      ((continuous_pi fun _ => PiLp.continuous_apply 2 _ _).prodMk
        (continuous_pi fun _ => continuous_pi fun _ => by dsimp [secFn]; split_ifs; exact PiLp.continuous_apply 2 _ _; exact continuous_const)).subtype_mk _⟩
  have hretFn_cont : Continuous retFn := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l : Fin (e + k * 4) => by
    by_cases h : l.1 < e <;> simp only [h, dite_true, dite_false]
    · exact (continuous_apply (⟨l.1, h⟩ : Fin e)).comp continuous_fst
    · exact (continuous_apply (⟨l.1 - e, by omega⟩ : Fin (k * 4))).comp (hqRet_cont.comp continuous_snd))
  let ret : C(RankOneCone e 3 (k * 4), E (e + k * 4)) := ⟨fun p => retFn p.1, hretFn_cont.comp continuous_subtype_val⟩
  refine cone_not_euclidean (e := e) (r := 3) (d := k * 4) (m := e + k * 4)
    (by omega) (by omega) (by omega) sec ret (by ext <;> simp [sec, secFn]) (fun v => ?_) (fun ⟨⟨v, M⟩, hM⟩ => ?_)
  · ext l; simp only [ret, sec, retFn, ContinuousMap.coe_mk, WithLp.ofLp_toLp]
    split_ifs with h1
    · rfl
    · set j : Fin (k * 4) := ⟨l.1 - e, by omega⟩
      rw [← show (⟨e + j.1, by omega⟩ : Fin (e + k * 4)) = l from Fin.ext (by dsimp [j]; omega)]
      simp only [qRet]; generalize hp : eqv.symm j = p; rcases p with ⟨a, b⟩
      have heq : eqv (a, b) = j := by rw [← hp, eqv.apply_symm_apply]
      fin_cases b <;> dsimp at heq <;> simp [secFn, show (2 : Fin 3) ≠ 0 by decide, heq]
  · constructor
    · intro h0
      have hv : v = 0 := funext fun l => by
        simpa [ret, retFn] using congrArg (fun z : E (e + k * 4) => z.ofLp ⟨l.1, by omega⟩) h0
      have hq0 : ∀ j : Fin (k * 4), qRet M j = 0 := fun j => by
        simpa [ret, retFn, show ¬ (e + j.1 < e) by omega] using congrArg (fun z : E (e + k * 4) => z.ofLp ⟨e + j.1, by omega⟩) h0
      obtain ⟨u, w, hMw⟩ := (matrix_rank_le_one_iff M).mp hM
      have hsum_all : (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (∑ a : Fin k, ∑ b : Fin 4, w (eqv (a, b)) ^ 2) = 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun a _ => ?_
        have hsum : ∑ b : Fin 4, qRet M (eqv (a, b)) ^ 2 = 0 := Finset.sum_eq_zero fun b _ => by rw [hq0, zero_pow two_ne_zero]
        have halg : ∑ b : Fin 4, qRet M (eqv (a, b)) ^ 2 = (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (∑ b : Fin 4, w (eqv (a, b)) ^ 2) := by
          norm_num [qRet, hMw, Fin.sum_univ_four]; ring
        linarith
      refine Prod.ext hv ?_; change M = 0
      rcases mul_eq_zero.mp hsum_all with hu | hw
      · ext i j; rw [hMw, Matrix.zero_apply]; fin_cases i <;> simp [show u 0 = 0 by nlinarith, show u 1 = 0 by nlinarith, show u 2 = 0 by nlinarith]
      · ext i j; rw [hMw]
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (w (eqv (a, b)))).mp
          hw (eqv.symm j).1 (Finset.mem_univ _)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp h1 (eqv.symm j).2 (Finset.mem_univ _)
        rw [eqv.apply_symm_apply] at h2; rw [sq_eq_zero_iff.mp h2, mul_zero]; rfl
    · intro h0; rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      ext l; simp only [ret, retFn, ContinuousMap.coe_mk, WithLp.ofLp_toLp, PiLp.zero_apply]
      split_ifs
      · rfl
      · simp only [qRet]; rcases eqv.symm _ with ⟨a, b⟩; fin_cases b <;> simp

/-! ### 8. Pointed local homeomorphism transport of `¬ EuclideanAtSubset` -/

theorem not_euclidean_of_local_homeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {x₀ : X} {T : Set Y} {y₀ : Y} (hxS : x₀ ∈ S) (hyT : y₀ ∈ T)
    (U : Set X) (hU : IsOpen U) (hxU : x₀ ∈ U) (V : Set Y) (hV : IsOpen V) (hyV : y₀ ∈ V)
    (φ : ↥(S ∩ U) ≃ₜ ↥(T ∩ V)) (hφ0 : φ ⟨x₀, hxS, hxU⟩ = ⟨y₀, hyT, hyV⟩)
    (hT : ¬ EuclideanAtSubset T y₀) : ¬ EuclideanAtSubset S x₀ := by
  intro ⟨_, U', hU', hxU', d, W, hW, ⟨ψ⟩⟩
  obtain ⟨O, hO, e₁, _, hOiff⟩ := homeo_restrict_open φ hU'
  obtain ⟨W₀, hW₀, e₂, _, _⟩ := homeo_restrict_open ψ hU
  have hyV' : y₀ ∈ V ∩ O := ⟨hyV, (hOiff ⟨y₀, hyT, hyV⟩).mpr (by rw [← hφ0, φ.symm_apply_apply]; exact hxU')⟩
  exact hT ⟨hyT, V ∩ O, hV.inter hO, hyV', d, W ∩ W₀, hW.inter hW₀,
    ⟨((Homeomorph.setCongr (by ext; simp [and_assoc])).trans e₁.symm).trans
      ((Homeomorph.setCongr (by ext; simp; tauto)).trans e₂)⟩⟩

end GS.SphereObstruction
