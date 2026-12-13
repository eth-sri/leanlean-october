module

public import GS.SingularityModels
public import Mathlib.Analysis.Calculus.Implicit

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Metric Set Function
open scoped BigOperators Topology Matrix ContDiff

namespace GS.SingularityCharts

open GS GS.UnitaryGeometry GS.SingularityModels
open GS.SharedOrbit hiding M

lemma not_euclidean_top_congr {X : Type*} {t₁ t₂ : TopologicalSpace X}
    (ht : t₁ = t₂) {S : Set X} {x₀ : X}
    (h : ¬ @EuclideanAtSubset X t₁ S x₀) : ¬ @EuclideanAtSubset X t₂ S x₀ := by
  subst ht; exact h

def normedEquivFin (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d : ℕ) (h : Module.finrank ℝ E = d) : E ≃L[ℝ] (Fin d → ℝ) :=
  (LinearEquiv.ofFinrankEq E (Fin d → ℝ) (by simpa using h)).toContinuousLinearEquiv

section Normed
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-! ### 1. Unified `[RCLike 𝕜]` Cayley local chart and 2×2 diagonal conjugation -/

def SkewSub (n : ℕ) (𝕜 : Type) [RCLike 𝕜] : Submodule ℝ (M n 𝕜) where
  carrier := {X : M n 𝕜 | Xᴴ = -X}
  add_mem' hX hY := by simp only [Set.mem_ofPred_eq] at *; simp [hX, hY, add_comm]
  zero_mem' := by simp
  smul_mem' _ _ hX := by simp only [Set.mem_ofPred_eq] at *; simp [hX]

lemma cay_local_chart (n : ℕ) (𝕜 : Type) [RCLike 𝕜] :
    ∃ φ : (Fin (Module.finrank ℝ (SkewSub n 𝕜)) → ℝ) → UGrp n 𝕜,
      Continuous φ ∧ Function.Injective φ ∧ (φ 0).1 = 1 ∧
      ∀ ρ > 0, ∃ ε > 0, ∀ U : UGrp n 𝕜, dist U.1 1 < ε →
        ∃ x ∈ closedBall (0 : Fin (Module.finrank ℝ (SkewSub n 𝕜)) → ℝ) ρ, φ x = U := by
  let m := Module.finrank ℝ (SkewSub n 𝕜)
  let e : SkewSub n 𝕜 ≃L[ℝ] (Fin m → ℝ) := normedEquivFin (SkewSub n 𝕜) m rfl
  let φ : (Fin m → ℝ) → UGrp n 𝕜 := fun x => ⟨cay (e.symm x).1, cay_isU (e.symm x).2⟩
  refine ⟨φ, Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun x =>
      ContinuousAt.comp (f := fun y : Fin m → ℝ => (e.symm y).1)
        (contDiffAt_cay (isUnit_one_sub_skew (e.symm x).2)).continuousAt
        (continuous_subtype_val.comp e.symm.continuous).continuousAt) _,
    fun x y hxy => e.symm.injective <| Subtype.ext <| by
      rw [← icay_cay (e.symm x).2, ← icay_cay (e.symm y).2,
        show cay (e.symm x).1 = cay (e.symm y).1 from congrArg Subtype.val hxy],
    by change cay (e.symm 0).1 = 1; simp [cay_zero], fun ρ hρ => ?_⟩
  have hdet1 : IsUnit ((1 : M n 𝕜) + 1).det := isUnit_one_add_one
  let C : ℝ := ‖(e : SkewSub n 𝕜 →L[ℝ] (Fin m → ℝ))‖ + 1
  have hC : 0 < C := by positivity
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp <| Filter.inter_mem
    ((isOpen_ne.preimage (contDiff_matDet.continuous.comp (continuous_id.add continuous_const))).mem_nhds hdet1.ne_zero)
    ((contDiffAt_icay hdet1).continuousAt.preimage_mem_nhds (ball_mem_nhds (icay (1 : M n 𝕜)) (div_pos hρ hC)))
  refine ⟨ε, hε, fun U hU => ?_⟩
  have ⟨hdetU', hK_lt⟩ := hball hU
  have hdetU : IsUnit (U.1 + 1).det := isUnit_iff_ne_zero.mpr hdetU'
  let K : SkewSub n 𝕜 := ⟨icay U.1, icay_skew U.2 hdetU⟩
  refine ⟨e K, mem_closedBall_zero_iff.mpr ?_, Subtype.ext ?_⟩
  · have hKn : ‖K‖ < ρ / C := by change dist (icay U.1) (icay 1) < ρ / C at hK_lt; simpa [icay_one, K, dist_eq_norm] using hK_lt
    calc ‖e K‖ ≤ ‖(e : SkewSub n 𝕜 →L[ℝ] (Fin m → ℝ))‖ * ‖K‖ := e.toContinuousLinearMap.le_opNorm K
      _ ≤ C * (ρ / C) := mul_le_mul (by linarith [norm_nonneg (e : SkewSub n 𝕜 →L[ℝ] (Fin m → ℝ))]) hKn.le (norm_nonneg _) hC.le
      _ = ρ := mul_div_cancel₀ _ hC.ne'
  · change cay (e.symm (e K)).1 = U.1; rw [e.symm_apply_apply]; exact cay_icay U.2 hdetU

lemma conj_diag2_props {𝕜 : Type} [RCLike 𝕜] (U : UGrp 2 𝕜) :
    let T : M 2 𝕜 := U.1ᴴ * Matrix.diagonal ![(1 : 𝕜), -1] * U.1
    Tᴴ = T ∧ T.trace = 0 ∧ T * T = 1 := by
  let D : M 2 𝕜 := Matrix.diagonal ![(1 : 𝕜), -1]
  have hD : Dᴴ = D := by ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hD2 : D * D = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨by simp [D, Matrix.conjTranspose_mul, hD, Matrix.mul_assoc], ?_, ?_⟩
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, U.2.2, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · calc (U.1ᴴ * D * U.1) * (U.1ᴴ * D * U.1) = U.1ᴴ * D * (U.1 * U.1ᴴ) * D * U.1 := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [U.2.2, Matrix.mul_one]; simp only [Matrix.mul_assoc, hD2, Matrix.one_mul, U.2.1]

lemma exists_unitary_conj_diag2 {𝕜 : Type} [RCLike 𝕜] {a : ℝ} {w : 𝕜}
    (hws : star w * w = ((1 - a ^ 2 : ℝ) : 𝕜)) :
    ∃ U : UGrp 2 𝕜, U.1ᴴ * Matrix.diagonal ![(1 : 𝕜), -1] * U.1 = !![(a : 𝕜), star w; w, -(a : 𝕜)] := by
  have hre : ‖w‖ ^ 2 = 1 - a ^ 2 := by
    have h := congrArg RCLike.re hws
    rwa [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.ofReal_re] at h
  by_cases ha : a = -1
  · subst ha
    have hw : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
    refine ⟨⟨!![0, 1; 1, 0], isU_of_left <| by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [hw, Matrix.mul_apply, Fin.sum_univ_two]
  · have h1a : 0 < 1 + a := by by_contra h; exact ha (by nlinarith [sq_nonneg ‖w‖])
    set c : 𝕜 := (Real.sqrt ((1 + a) / 2) : 𝕜)
    have hc_ne : c ≠ 0 := RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hcs : (starRingEnd 𝕜) c = c := by simp [c]
    have hc2 : c * c = (((1 + a) / 2 : ℝ) : 𝕜) := by rw [← RCLike.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
    set z : 𝕜 := w / (2 * c)
    have hzs : (starRingEnd 𝕜) z * z = (((1 - a) / 2 : ℝ) : 𝕜) := by
      have hsz : (starRingEnd 𝕜) z = star w / (2 * c) := by
        simp only [z, c, RCLike.star_def, map_div₀, map_mul, map_ofNat, RCLike.conj_ofReal]
      have h1 : (starRingEnd 𝕜) z * z = (star w * w) / (4 * (c * c)) := by rw [hsz]; dsimp only [z]; field_simp [hc_ne]; ring
      rw [h1, hws, hc2]
      have h1ac : (1 : 𝕜) + (a : 𝕜) ≠ 0 := by exact_mod_cast h1a.ne'
      push_cast; field_simp [h1ac]; ring
    have h2cz : 2 * c * z = w := by simp only [z]; field_simp [hc_ne]
    have h2csz : 2 * c * (starRingEnd 𝕜) z = (starRingEnd 𝕜) w := by
      simpa [hcs, mul_assoc, map_ofNat] using congrArg (starRingEnd 𝕜) h2cz
    let U : M 2 𝕜 := !![c, star z; -z, c]
    refine ⟨⟨U, isU_of_left <| by
      ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two, hcs]
      · rw [hc2, hzs]; push_cast; ring
      · ring
      · ring
      · rw [hc2, mul_comm, hzs]; push_cast; ring⟩, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two, hcs]
    · rw [hc2, hzs]; push_cast; ring
    · rw [show c * (starRingEnd 𝕜) z + (starRingEnd 𝕜) z * c = 2 * c * (starRingEnd 𝕜) z by ring, h2csz]
    · rw [show z * c + c * z = 2 * c * z by ring, h2cz]
    · rw [hc2, mul_comm, hzs]; push_cast; ring

lemma local_model_of_dephased_chart {𝕜 : Type} [RCLike 𝕜] {q r d : ℕ}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (Q₀ : UGrp q 𝕜) (hne : ∀ i j, Q₀.1 i j ≠ 0) (ax : AxisSpec 𝕜 r)
    (δ : ℝ) (hδ : 0 < δ) (ψ : (Fin d → ℝ) → UGrp q 𝕜)
    (hψ_cont : ContinuousOn ψ (closedBall 0 (2 * δ))) (hψ_inj : Set.InjOn ψ (closedBall 0 (2 * δ)))
    (hψ_zero : ψ 0 = Q₀) (hψ_pos : ∀ x ∈ closedBall (0 : Fin d → ℝ) (2 * δ), PosAnchor hq Q₀.1 (ψ x).1)
    (ε_ψ : ℝ) (hε_ψ : 0 < ε_ψ)
    (hψ_surj : ∀ A : UGrp q 𝕜, PosAnchor hq Q₀.1 A.1 → dist A.1 Q₀.1 < ε_ψ →
      ∃ x ∈ closedBall (0 : Fin d → ℝ) δ, ψ x = A)
    (hcone : ¬ @EuclideanAtSubset _ (@instTopologicalSpaceProd (Fin ((2 * q - 1) * Module.finrank ℝ (SkewSub 2 𝕜) + d) → ℝ)
      (Matrix (Fin r) (Fin d) ℝ) _ Pi.topologicalSpace)
      (GS.SphereObstruction.RankOneCone ((2 * q - 1) * Module.finrank ℝ (SkewSub 2 𝕜) + d) r d) (0, 0)) :
    ¬ EuclideanAtSubset (Family q 𝕜) (basePointK Q₀.1) := by
  obtain ⟨φ_U, hφ_U_cont, hφ_U_inj, hφ_U_zero, hφ_U_surj⟩ := cay_local_chart 2 𝕜
  obtain ⟨ε_U, hε_U, hφ_U_surj1⟩ := hφ_U_surj 1 one_pos
  exact local_model_not_euclidean hq hr Q₀ hne ax 1 one_pos φ_U hφ_U_cont.continuousOn hφ_U_inj.injOn hφ_U_zero
    ε_U hε_U hφ_U_surj1 δ hδ ψ hψ_cont hψ_inj hψ_zero hψ_pos ε_ψ hε_ψ hψ_surj
    (not_euclidean_top_congr
      (congrArg (fun t => @instTopologicalSpaceProd (Fin ((2 * q - 1) * Module.finrank ℝ (SkewSub 2 𝕜) + d) → ℝ)
        (Matrix (Fin r) (Fin d) ℝ) _ t) (matrix_normed_top_eq_pi r d ℝ).symm) hcone)

/-! ### 2. Real AxisSpec, reflection base, and real 3-factor singularity -/

def realAxisSpec : AxisSpec ℝ 2 where
  S u := !![u 0, u 1; u 1, -u 0]
  cont := continuous_rect_mk fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  trace_zero u := by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  neg u := by ext i j; fin_cases i <;> fin_cases j <;> simp
  inj {u₁ u₂} h := funext fun a => by
    fin_cases a
    · simpa using congrArg (fun T : M 2 ℝ => T 0 0) h
    · simpa using congrArg (fun T : M 2 ℝ => T 0 1) h
  of_unitary U := by
    obtain ⟨hT_herm, hT_tr, hT_sq⟩ := conj_diag2_props U
    set T := U.1ᴴ * Matrix.diagonal ![(1 : ℝ), -1] * U.1
    have h10 : T 1 0 = T 0 1 := by simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hT_herm 1) 0).symm
    have h11 : T 1 1 = -T 0 0 := by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hT_tr; linarith
    refine ⟨![T 0 0, T 0 1], ?_, ?_⟩
    · have h00 := congrFun (congrFun hT_sq 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, h10] at h00
      simpa [Fin.sum_univ_two, sq] using h00
    · ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h11]
  diag_surj {u} hu := by
    simp only [Fin.sum_univ_two] at hu
    simpa using exists_unitary_conj_diag2 (𝕜 := ℝ) (a := u 0) (w := u 1) (by simp; linarith)

lemma two_le_finrank_skew_real {q : ℕ} (hq : 3 ≤ q) :
    2 ≤ Module.finrank ℝ (SkewSub q ℝ) := by
  let i0 : Fin q := ⟨0, by omega⟩; let i1 : Fin q := ⟨1, by omega⟩; let i2 : Fin q := ⟨2, by omega⟩
  let mkE : Fin q → SkewSub q ℝ := fun k => ⟨Matrix.of fun i j =>
    (if i = i0 ∧ j = k then 1 else 0) - (if i = k ∧ j = i0 then 1 else 0), by
    change _ᴴ = -_; ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply, star_trivial,
      show (j = i0 ∧ i = k) ↔ (i = k ∧ j = i0) from and_comm,
      show (j = k ∧ i = i0) ↔ (i = i0 ∧ j = k) from and_comm]; ring⟩
  have hli : LinearIndependent ℝ ![mkE i1, mkE i2] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h01 := congrArg (fun X : SkewSub q ℝ => X.1 i0 i1) hg
    have h02 := congrArg (fun X : SkewSub q ℝ => X.1 i0 i2) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ZeroMemClass.coe_zero, Matrix.zero_apply, mkE, i0, i1, i2] at h01 h02
    intro a; fin_cases a <;> simp_all
  simpa using hli.fintype_card_le_finrank

lemma real_three_factor_singularity_normed {q : ℕ} (hq : 3 ≤ q)
    (Q : Mat q) (hQ : Orthogonal Q) (hne : ∀ i j, Q i j ≠ 0) :
    ¬ EuclideanAtSubset (Family q ℝ) (basePointK Q) := by
  have hq1 : 1 ≤ q := by omega
  let o : Fin q := ⟨0, hq1⟩; let Q₀ : UGrp q ℝ := ⟨Q, isU_real_iff.mpr hQ⟩
  obtain ⟨φ_q, hφ_q_cont, hφ_q_inj, hφ_q_zero, hφ_q_surj⟩ := cay_local_chart q ℝ
  let d := Module.finrank ℝ (SkewSub q ℝ)
  let ψ : (Fin d → ℝ) → UGrp q ℝ := fun x => ⟨Q₀.1 * (φ_q x).1, Q₀.2.mul (φ_q x).2⟩
  have hψ_cont : Continuous ψ :=
    ((GS.SharedOrbit.contDiff_matMul contDiff_const contDiff_id).continuous.comp
      (continuous_subtype_val.comp hφ_q_cont)).subtype_mk _
  have hψ_inj : Function.Injective ψ := fun x y hxy => hφ_q_inj <| Subtype.ext <| by
    have h1 : Q₀.1 * (φ_q x).1 = Q₀.1 * (φ_q y).1 := congrArg Subtype.val hxy
    simpa only [← Matrix.mul_assoc, Q₀.2.1, Matrix.one_mul] using congrArg (Q₀.1ᴴ * ·) h1
  have hψ_zero : ψ 0 = Q₀ := Subtype.ext <| by change Q₀.1 * (φ_q 0).1 = Q₀.1; rw [hφ_q_zero, Matrix.mul_one]
  have hpos : ∀ᶠ x : Fin d → ℝ in 𝓝 0,
      (∀ i, 0 < (ψ x).1 i o / Q₀.1 i o) ∧ (∀ j, 0 < (ψ x).1 o j / Q₀.1 o j) := by
    have h1 : ∀ i j, ∀ᶠ x : Fin d → ℝ in 𝓝 0, 0 < (ψ x).1 i j / Q₀.1 i j := fun i j =>
      (((rectEntry_cont i j).comp (continuous_subtype_val.comp hψ_cont)).div_const _).continuousAt.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (by simp [hψ_zero, Q₀, div_self (hne i j)]))
    exact (eventually_all.mpr fun i => h1 i o).and (eventually_all.mpr fun j => h1 o j)
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.eventually_nhds_iff.mp hpos
  set δ : ℝ := r₀ / 4 with hδ_def
  have hδ : 0 < δ := by positivity
  have hψ_pos : ∀ x ∈ closedBall (0 : Fin d → ℝ) (2 * δ), PosAnchor hq1 Q₀.1 (ψ x).1 := fun x hx => by
    have ⟨hc, hr⟩ := hr₀_sub (closedBall_subset_ball (by linarith [hδ_def]) hx)
    exact ⟨fun i => ⟨_, hc i, by simpa [o] using (div_mul_cancel₀ ((ψ x).1 i o) (hne i o)).symm⟩,
           fun j => ⟨_, hr j, by simpa [o] using (div_mul_cancel₀ ((ψ x).1 o j) (hne o j)).symm⟩⟩
  obtain ⟨ε_q, hε_q, hφ_q_surjδ⟩ := hφ_q_surj δ hδ
  obtain ⟨ε_ψ, hε_ψ, hball_ψ⟩ := Metric.continuousAt_iff.mp
    ((GS.SharedOrbit.contDiff_matMul contDiff_const contDiff_id).continuous.continuousAt (x := Q₀.1)
      (f := fun A : M q ℝ => Q₀.1ᴴ * A)) ε_q hε_q
  exact local_model_of_dephased_chart hq1 (by norm_num) Q₀ hne realAxisSpec δ hδ ψ
    hψ_cont.continuousOn hψ_inj.injOn hψ_zero hψ_pos ε_ψ hε_ψ
    (fun A _ hA => by
      obtain ⟨x, hx_mem, hx_eq⟩ := hφ_q_surjδ ⟨Q₀.1ᴴ * A.1, Q₀.2.conjTranspose.mul A.2⟩
        (by simpa only [Q₀.2.1] using hball_ψ hA)
      exact ⟨x, hx_mem, Subtype.ext <| by change Q₀.1 * (φ_q x).1 = A.1; rw [congrArg Subtype.val hx_eq, ← Matrix.mul_assoc, Q₀.2.2, Matrix.one_mul]⟩)
    (GS.SphereObstruction.rank_one_cone_singularity_thm d _ (two_le_finrank_skew_real hq))

def reflectionBase (q : ℕ) : Mat q :=
  1 - (2 / (q : ℝ)) • Matrix.of fun _ _ => (1 : ℝ)

lemma reflectionBase_orthogonal {q : ℕ} (hq : 3 ≤ q) : Orthogonal (reflectionBase q) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let J : Mat q := Matrix.of fun _ _ => (1 : ℝ)
  have hJ2 : J * J = (q : ℝ) • J := by ext i j; simp [J, Matrix.mul_apply]
  have hsym : (reflectionBase q)ᵀ = reflectionBase q := by ext i j; simp [reflectionBase, Matrix.one_apply, eq_comm]
  have hsq : reflectionBase q * reflectionBase q = 1 := by
    change (1 - (2 / (q : ℝ)) • J) * (1 - (2 / (q : ℝ)) • J) = 1
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hJ2, smul_smul]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, J, Matrix.of_apply]
    field_simp [hq0]; ring
  exact ⟨by rw [hsym, hsq], by rw [hsym, hsq]⟩

lemma reflectionBase_ne_zero {q : ℕ} (hq : 3 ≤ q) (i j : Fin q) :
    reflectionBase q i j ≠ 0 := by
  have hq_ge : (3 : ℝ) ≤ q := by exact_mod_cast hq
  simp only [reflectionBase, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  split_ifs
  · have : 2 / (q : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith); linarith
  · linarith [show (0 : ℝ) < 2 / q by positivity]

/-! ### 3. Complex AxisSpec, unitary skew dimension, implicit dephased chart, and unitary singularity -/

def complexAxisSpec : AxisSpec ℂ 3 where
  S u := !![(u 0 : ℂ), (u 1 : ℂ) - Complex.I * (u 2 : ℂ);
            (u 1 : ℂ) + Complex.I * (u 2 : ℂ), -(u 0 : ℂ)]
  cont := continuous_rect_mk fun i j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  trace_zero u := by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  neg u := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  inj {u₁ u₂} h := funext fun a => by
    fin_cases a
    · simpa using congrArg (fun T : M 2 ℂ => (T 0 0).re) h
    · simpa using congrArg (fun T : M 2 ℂ => (T 1 0).re) h
    · simpa using congrArg (fun T : M 2 ℂ => (T 1 0).im) h
  of_unitary U := by
    obtain ⟨hT_herm, hT_tr, hT_sq⟩ := conj_diag2_props U
    set T := U.1ᴴ * Matrix.diagonal ![(1 : ℂ), -1] * U.1
    have h00_eq : T 0 0 = ((T 0 0).re : ℂ) := Complex.ext rfl <| by
      have := congrArg Complex.im (congrFun (congrFun hT_herm 0) 0); simp [Matrix.conjTranspose_apply] at this ⊢; linarith
    have h11_eq : T 1 1 = -((T 0 0).re : ℂ) := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hT_tr
      rw [← h00_eq]; exact eq_neg_of_add_eq_zero_right hT_tr
    have h10_eq : T 1 0 = ((T 1 0).re : ℂ) + Complex.I * ((T 1 0).im : ℂ) := Complex.ext (by simp) (by simp)
    have h01_eq : T 0 1 = ((T 1 0).re : ℂ) - Complex.I * ((T 1 0).im : ℂ) := by
      rw [show T 0 1 = star (T 1 0) by simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hT_herm 0) 1).symm, h10_eq]
      apply Complex.ext <;> simp
    refine ⟨![(T 0 0).re, (T 1 0).re, (T 1 0).im], ?_, ?_⟩
    · have h00 := congrArg Complex.re (congrFun (congrFun hT_sq 0) 0)
      rw [Matrix.mul_apply, Fin.sum_univ_two, h00_eq, h01_eq, h10_eq] at h00
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      simp only [Matrix.one_apply_eq, Complex.add_re, Complex.mul_re, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
        Complex.sub_im, Complex.mul_im, Complex.one_re] at h00
      nlinarith
    · ext i j; fin_cases i <;> fin_cases j
      · exact h00_eq
      · exact h01_eq
      · exact h10_eq
      · exact h11_eq
  diag_surj {u} hu := by
    simp only [Fin.sum_univ_three] at hu
    set w : ℂ := (u 1 : ℂ) + Complex.I * (u 2 : ℂ)
    have hws : star w * w = ((1 - u 0 ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [w, -Complex.ofReal_pow] <;> nlinarith
    have hsw : star w = (u 1 : ℂ) - Complex.I * (u 2 : ℂ) := Complex.ext (by simp [w]) (by simp [w])
    simpa [hsw] using exists_unitary_conj_diag2 (𝕜 := ℂ) (a := u 0) (w := w) hws

lemma finrank_skew_complex (q : ℕ) : Module.finrank ℝ (SkewSub q ℂ) = q * q := by
  let e : (SkewSub q ℂ × SkewSub q ℂ) ≃ₗ[ℝ] M q ℂ :=
    { toFun := fun p => p.1.1 + Complex.I • p.2.1
      map_add' := fun _ _ => by simp [smul_add]; abel
      map_smul' := fun r p => by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_add]
        congr 1; ext i j; simp [RCLike.real_smul_eq_coe_mul]; ring
      invFun := fun A =>
        (⟨(2 : ℝ)⁻¹ • (A - Aᴴ), (SkewSub q ℂ).smul_mem _ <| by change (A - Aᴴ)ᴴ = _; simp [Matrix.conjTranspose_sub]⟩,
         ⟨(2 : ℝ)⁻¹ • ((-Complex.I) • (A + Aᴴ)), (SkewSub q ℂ).smul_mem _ <| by
            change ((-Complex.I) • (A + Aᴴ))ᴴ = _; simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_add]⟩)
      left_inv := fun ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ => by
        change Xᴴ = -X at hX; change Yᴴ = -Y at hY
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (2 : ℝ)⁻¹ • ((X + Complex.I • Y) - (X + Complex.I • Y)ᴴ) = X
          rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX, hY]
          ext i j; simp [RCLike.real_smul_eq_coe_mul]; ring
        · change (2 : ℝ)⁻¹ • ((-Complex.I) • ((X + Complex.I • Y) + (X + Complex.I • Y)ᴴ)) = Y
          rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX, hY]
          ext i j; simp [RCLike.real_smul_eq_coe_mul]; ring_nf; rw [Complex.I_sq]; ring
      right_inv := fun A => by
        ext i j; simp [RCLike.real_smul_eq_coe_mul]; ring_nf; rw [Complex.I_sq]; ring }
  have h1 := e.finrank_eq
  rw [Module.finrank_prod] at h1
  have hC : Module.finrank ℝ ℂ = 2 := by simpa using Module.finrank_eq_card_basis Complex.basisOneI
  have h3 : Module.finrank ℝ (M q ℂ) = q * (q * 2) := by
    simp only [M, Matrix, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hC]
  rw [h3] at h1; nlinarith

lemma unitary_singular_point_normed (q : ℕ) (hq : 3 ≤ q) (hodd : Odd q) :
    ∃ A : CMat (q * 2), A ∈ Family q ℂ ∧ ¬ EuclideanAtSubset (Family q ℂ) A := by
  have hq1 : 1 ≤ q := by omega
  let o : Fin q := ⟨0, hq1⟩
  let Qr : Mat q := reflectionBase q
  let Q₀M : M q ℂ := Qr.map Complex.ofRealHom
  have hQ₀_isU : IsU Q₀M := isU_of_left <| by
    have hH : Q₀Mᴴ = Qrᵀ.map Complex.ofRealHom := by ext i j; simp [Q₀M]
    rw [hH, ← Matrix.map_mul, (reflectionBase_orthogonal hq).1, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
  let Q₀ : UGrp q ℂ := ⟨Q₀M, hQ₀_isU⟩
  have hne : ∀ i j, Q₀.1 i j ≠ 0 := fun i j => Complex.ofReal_ne_zero.mpr (reflectionBase_ne_zero hq i j)
  refine ⟨basePointK Q₀.1, (mem_family_iff_assemble hq1 _).mpr ⟨fun _ => ⟨1, isU_one⟩, fun _ => ⟨1, isU_one⟩, Q₀, Q₀, rfl⟩, ?_⟩
  let E := SkewSub q ℂ
  let F := (Fin q → ℝ) × ({j : Fin q // j ≠ o} → ℝ)
  let anchorLin : M q ℂ →L[ℝ] F :=
    ({ toFun := fun A => (fun i => ((Q₀.1 * A) i o / Q₀.1 i o).im, fun j => ((Q₀.1 * A) o j.1 / Q₀.1 o j.1).im)
       map_add' := fun _ _ => Prod.ext (funext fun _ => by simp [mul_add, add_div]; rfl) (funext fun _ => by simp [mul_add, add_div]; rfl)
       map_smul' := fun _ _ => Prod.ext (funext fun _ => by simp [Complex.real_smul, mul_div_assoc]; rfl) (funext fun _ => by simp [Complex.real_smul, mul_div_assoc]; rfl) } : M q ℂ →ₗ[ℝ] F).toContinuousLinearMap
  let f : E → F := fun X => anchorLin (cay X.1)
  let f' : E →L[ℝ] F := anchorLin.comp (((2 : ℝ) • ContinuousLinearMap.id ℝ (M q ℂ)).comp E.subtypeL)
  have hf_zero : f 0 = 0 := by ext i <;> simp [f, anchorLin, cay_zero, div_self (hne _ _)]
  have hf_strict : HasStrictFDerivAt f f' 0 :=
    anchorLin.hasStrictFDerivAt.comp 0
      (((contDiffAt_cay (n := q) (𝕜 := ℂ) (K := 0) (by simp)).hasStrictFDerivAt' hasFDerivAt_cay_zero (by simp)).comp 0
        E.subtypeL.hasStrictFDerivAt)
  have hf'_surj : Function.Surjective f' := fun ⟨α, β⟩ => by
    let β' : Fin q → ℝ := fun j => if hj : j = o then 0 else β ⟨j, hj⟩ - α o
    let Dα : M q ℂ := Matrix.diagonal fun i => (α i : ℂ)
    let Dβ : M q ℂ := Matrix.diagonal fun j => (β' j : ℂ)
    let H : M q ℂ := Q₀.1ᴴ * Dα * Q₀.1 + Dβ
    have hD_herm : ∀ g : Fin q → ℝ, (Matrix.diagonal fun i => (g i : ℂ))ᴴ = Matrix.diagonal fun i => (g i : ℂ) := fun g => by
      ext i j; by_cases h : i = j <;> simp [h, Ne.symm]
    have hH_herm : Hᴴ = H := by simp [H, Dα, Dβ, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hD_herm, Matrix.mul_assoc]
    let Xm : M q ℂ := (2 : ℝ)⁻¹ • (Complex.I • H)
    refine ⟨⟨Xm, (SkewSub q ℂ).smul_mem _ <| by change (Complex.I • H)ᴴ = _; simp [Matrix.conjTranspose_smul, hH_herm]⟩, ?_⟩
    have hQX : Q₀.1 * ((2 : ℝ) • Xm) = Complex.I • (Dα * Q₀.1 + Q₀.1 * Dβ) := by
      rw [show (2 : ℝ) • Xm = Complex.I • H by simp [Xm, smul_smul], Matrix.mul_smul]
      congr 1; simp only [H, mul_add, ← Matrix.mul_assoc, Q₀.2.2, Matrix.one_mul]
    have hentry : ∀ i j, ((Q₀.1 * ((2 : ℝ) • Xm)) i j / Q₀.1 i j).im = α i + β' j := fun i j => by
      rw [hQX, show (Complex.I • (Dα * Q₀.1 + Q₀.1 * Dβ)) i j = Complex.I * (((α i + β' j : ℝ) : ℂ) * Q₀.1 i j) by
        simp [Dα, Dβ, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring, ← mul_assoc, mul_div_cancel_right₀ _ (hne i j)]
      simp
    exact Prod.ext (funext fun i => by change ((Q₀.1 * ((2 : ℝ) • Xm)) i o / Q₀.1 i o).im = _; rw [hentry]; simp [β'])
      (funext fun j => by change ((Q₀.1 * ((2 : ℝ) • Xm)) o j.1 / Q₀.1 o j.1).im = _; rw [hentry]; simp [β', j.2])
  have hf'_range : f'.range = ⊤ := LinearMap.range_eq_top.mpr hf'_surj
  obtain ⟨t, ht⟩ := hodd
  have hker_dim : Module.finrank ℝ f'.ker = t ^ 2 * 4 := by
    have hF_dim : Module.finrank ℝ F = q + (q - 1) := by
      simp [F, Module.finrank_prod, Fintype.card_subtype_compl]
    have hrk := LinearMap.finrank_range_add_finrank_ker f'.toLinearMap
    rw [show LinearMap.range f'.toLinearMap = ⊤ from hf'_range, finrank_top, hF_dim, finrank_skew_complex] at hrk
    have : q * q - (q + (q - 1)) = t ^ 2 * 4 := by subst ht; ring_nf; omega
    omega
  let d := t ^ 2 * 4
  let e_ker : f'.ker ≃L[ℝ] (Fin d → ℝ) := normedEquivFin f'.ker d hker_dim
  let Φ := hf_strict.implicitToOpenPartialHomeomorph f f' hf'_range
  have h0_src : (0 : E) ∈ Φ.source := hf_strict.mem_implicitToOpenPartialHomeomorph_source hf'_range
  have h0_tgt : ((0 : F), (0 : f'.ker)) ∈ Φ.target := by
    simpa only [hf_zero] using hf_strict.mem_implicitToOpenPartialHomeomorph_target hf'_range
  have hΦ0 : Φ 0 = (0, 0) := by simpa only [hf_zero] using hf_strict.implicitToOpenPartialHomeomorph_self hf'_range
  have hΦsymm0 : Φ.symm (0, 0) = 0 := by rw [← hΦ0]; exact Φ.left_inv h0_src
  let ψ : (Fin d → ℝ) → UGrp q ℂ := fun x =>
    ⟨Q₀.1 * cay (Φ.symm (0, e_ker.symm x)).1, Q₀.2.mul (cay_isU (Φ.symm (0, e_ker.symm x)).2)⟩
  have hψ_zero : ψ 0 = Q₀ := Subtype.ext <| by
    change Q₀.1 * cay (Φ.symm (0, e_ker.symm 0)).1 = Q₀.1; rw [map_zero, hΦsymm0]; simp [cay_zero]
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp
    (Φ.open_target.preimage (continuous_const.prodMk e_ker.symm.continuous)) 0 (by simpa using h0_tgt)
  have hψ_contOn_ball : ContinuousOn ψ (ball (0 : Fin d → ℝ) r₁) :=
    continuousOn_iff_continuous_domRestrict.mpr ((continuousOn_iff_continuous_domRestrict.mp fun x hx =>
      ContinuousAt.comp_continuousWithinAt (g := fun A : M q ℂ => Q₀.1 * cay A)
        (f := fun y : Fin d → ℝ => (Φ.symm (0, e_ker.symm y)).1)
        ((GS.SharedOrbit.contDiff_matMul contDiff_const contDiff_id).continuous.continuousAt.comp
          (contDiffAt_cay (isUnit_one_sub_skew (Φ.symm (0, e_ker.symm x)).2)).continuousAt)
        ((continuous_subtype_val.comp_continuousOn
          (Φ.continuousOn_symm.comp (continuous_const.prodMk e_ker.symm.continuous).continuousOn fun _ hy => hr₁_sub hy)) x hx)).subtype_mk _)
  have hre_pos : ∀ᶠ x : Fin d → ℝ in 𝓝 0,
      (∀ i, 0 < ((ψ x).1 i o / Q₀.1 i o).re) ∧ (∀ j, 0 < ((ψ x).1 o j / Q₀.1 o j).re) := by
    have h1 : ∀ i j, ∀ᶠ x : Fin d → ℝ in 𝓝 0, 0 < ((ψ x).1 i j / Q₀.1 i j).re := fun i j =>
      (Complex.continuous_re.continuousAt.comp (((rectEntry_cont i j).continuousAt.comp
        (continuous_subtype_val.continuousAt.comp (hψ_contOn_ball.continuousAt (ball_mem_nhds 0 hr₁)))).div_const _)).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (by simp [hψ_zero, div_self (hne i j)]))
    exact (eventually_all.mpr fun i => h1 i o).and (eventually_all.mpr fun j => h1 o j)
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.eventually_nhds_iff.mp hre_pos
  set δ : ℝ := min r₁ r₂ / 4 with hδ_def
  have hδ : 0 < δ := by positivity
  have h2δ_sub1 : closedBall (0 : Fin d → ℝ) (2 * δ) ⊆ ball 0 r₁ :=
    closedBall_subset_ball (by linarith [min_le_left r₁ r₂, hδ_def])
  have h2δ_sub2 : closedBall (0 : Fin d → ℝ) (2 * δ) ⊆ ball 0 r₂ :=
    closedBall_subset_ball (by linarith [min_le_right r₁ r₂, hδ_def])
  have hψ_inj : Set.InjOn ψ (closedBall 0 (2 * δ)) := fun x hx y hy hxy => by
    have h1 : Q₀.1 * cay (Φ.symm (0, e_ker.symm x)).1 = Q₀.1 * cay (Φ.symm (0, e_ker.symm y)).1 :=
      congrArg Subtype.val hxy
    have h2 : cay (Φ.symm (0, e_ker.symm x)).1 = cay (Φ.symm (0, e_ker.symm y)).1 := by
      simpa only [← Matrix.mul_assoc, Q₀.2.1, Matrix.one_mul] using congrArg (Q₀.1ᴴ * ·) h1
    have h3 : Φ.symm (0, e_ker.symm x) = Φ.symm (0, e_ker.symm y) := Subtype.ext <| by
      rw [← icay_cay (Φ.symm (0, e_ker.symm x)).2, ← icay_cay (Φ.symm (0, e_ker.symm y)).2, h2]
    exact e_ker.symm.injective (congrArg Prod.snd (Φ.symm.injOn (hr₁_sub (h2δ_sub1 hx)) (hr₁_sub (h2δ_sub1 hy)) h3))
  have hψ_pos : ∀ x ∈ closedBall (0 : Fin d → ℝ) (2 * δ), PosAnchor hq1 Q₀.1 (ψ x).1 := fun x hx => by
    have hre := hr₂_sub (h2δ_sub2 hx)
    have hf0 : f (Φ.symm (0, e_ker.symm x)) = 0 := by
      simpa only [Φ, HasStrictFDerivAt.implicitToOpenPartialHomeomorph_fst] using
        congrArg Prod.fst (Φ.right_inv (hr₁_sub (h2δ_sub1 hx)))
    have hmk : ∀ i j, 0 < ((ψ x).1 i j / Q₀.1 i j).re → ((ψ x).1 i j / Q₀.1 i j).im = 0 →
        ∃ t : ℝ, 0 < t ∧ (ψ x).1 i j = (t : ℂ) * Q₀.1 i j := fun i j hpos him =>
      ⟨_, hpos, by
        have hqeq : (ψ x).1 i j / Q₀.1 i j = (((ψ x).1 i j / Q₀.1 i j).re : ℂ) := Complex.ext rfl (by simp [him])
        rw [← hqeq, div_mul_cancel₀ _ (hne i j)]⟩
    refine ⟨fun i => hmk i o (hre.1 i) (by simpa [f, anchorLin, ψ] using congrFun (congrArg Prod.fst hf0) i),
      fun j => hmk o j (hre.2 j) ?_⟩
    by_cases hj : j = o
    · subst hj; simpa [f, anchorLin, ψ] using congrFun (congrArg Prod.fst hf0) o
    · simpa [f, anchorLin, ψ] using congrFun (congrArg Prod.snd hf0) ⟨j, hj⟩
  have hdet1 : IsUnit ((1 : M q ℂ) + 1).det := isUnit_one_add_one
  obtain ⟨rE, hrE, hrE_sub⟩ := Metric.eventually_nhds_iff.mp <| Filter.inter_mem
    (Φ.open_source.mem_nhds h0_src)
    ((e_ker.continuous.continuousAt.comp
      (continuous_snd.continuousAt.comp (Φ.continuousOn.continuousAt (Φ.open_source.mem_nhds h0_src)))).preimage_mem_nhds
      (ball_mem_nhds (e_ker (Φ 0).2) hδ))
  have hicayQ_cont : ContinuousAt (fun A : M q ℂ => icay (Q₀.1ᴴ * A)) Q₀.1 :=
    (by rw [Q₀.2.1]; exact (contDiffAt_icay hdet1).continuousAt : ContinuousAt icay (Q₀.1ᴴ * Q₀.1)).comp
      (GS.SharedOrbit.contDiff_matMul contDiff_const contDiff_id).continuous.continuousAt
  obtain ⟨ε_ψ, hε_ψ, hε_ψ_sub⟩ := Metric.eventually_nhds_iff.mp <| Filter.inter_mem
    ((isOpen_ne.preimage (contDiff_matDet.continuous.comp
      (((GS.SharedOrbit.contDiff_matMul (A := fun _ : M q ℂ => Q₀.1ᴴ) contDiff_const contDiff_id).continuous).add continuous_const))).mem_nhds
      (by show (Q₀.1ᴴ * Q₀.1 + 1).det ≠ 0; rw [Q₀.2.1]; exact hdet1.ne_zero))
    (hicayQ_cont.preimage_mem_nhds (ball_mem_nhds (icay (Q₀.1ᴴ * Q₀.1)) hrE))
  have hψ_surj : ∀ A : UGrp q ℂ, PosAnchor hq1 Q₀.1 A.1 → dist A.1 Q₀.1 < ε_ψ →
      ∃ x ∈ closedBall (0 : Fin d → ℝ) δ, ψ x = A := fun A hPA hA => by
    have ⟨hdetA', hX_ball⟩ := hε_ψ_sub hA
    have hdetA : IsUnit (Q₀.1ᴴ * A.1 + 1).det := isUnit_iff_ne_zero.mpr hdetA'
    let X : E := ⟨icay (Q₀.1ᴴ * A.1), icay_skew (Q₀.2.conjTranspose.mul A.2) hdetA⟩
    have hAX : Q₀.1 * cay X.1 = A.1 := by
      change Q₀.1 * cay (icay (Q₀.1ᴴ * A.1)) = A.1
      rw [cay_icay (Q₀.2.conjTranspose.mul A.2) hdetA, ← Matrix.mul_assoc, Q₀.2.2, Matrix.one_mul]
    have ⟨hX_src, hX_ker⟩ := hrE_sub (y := X) (by
      change dist (icay (Q₀.1ᴴ * A.1)) (icay (Q₀.1ᴴ * Q₀.1)) < rE at hX_ball
      rw [Subtype.dist_eq]; simpa only [Q₀.2.1, icay_one, ZeroMemClass.coe_zero, X] using hX_ball)
    have hfX : f X = 0 := Prod.ext
      (funext fun i => by obtain ⟨t, _, ht⟩ := hPA.1 i; change ((Q₀.1 * cay X.1) i o / Q₀.1 i o).im = 0; rw [hAX, ht, mul_div_cancel_right₀ _ (hne i o)]; simp)
      (funext fun j => by obtain ⟨t, _, ht⟩ := hPA.2 j.1; change ((Q₀.1 * cay X.1) o j.1 / Q₀.1 o j.1).im = 0; rw [hAX, ht, mul_div_cancel_right₀ _ (hne o j.1)]; simp)
    refine ⟨e_ker (Φ X).2, mem_closedBall_zero_iff.mpr (by
      change dist (e_ker (Φ X).2) (e_ker (Φ 0).2) < δ at hX_ker; simpa [hΦ0] using hX_ker.le), Subtype.ext ?_⟩
    change Q₀.1 * cay (Φ.symm (0, e_ker.symm (e_ker (Φ X).2))).1 = A.1
    rw [e_ker.symm_apply_apply, show ((0 : F), (Φ X).2) = Φ X from Prod.ext (by
        change 0 = (Φ X).1; rw [show (Φ X).1 = f X from HasStrictFDerivAt.implicitToOpenPartialHomeomorph_fst .., hfX]) rfl,
      Φ.left_inv hX_src, hAX]
  exact local_model_of_dephased_chart hq1 (by norm_num) Q₀ hne complexAxisSpec δ hδ ψ
    (hψ_contOn_ball.mono h2δ_sub1) hψ_inj hψ_zero hψ_pos ε_ψ hε_ψ hψ_surj
    (GS.SphereObstruction.unitary_cone_singularity _ (t ^ 2) (by have ht1 : 1 ≤ t := (by omega); nlinarith))

/-! ### 4. Public protected theorems in `Matrix.normedAddCommGroup` topology -/

lemma localFamily_eq_Family (q : ℕ) : localFamily q = Family q ℝ := by
  have hp : permMatrix (scalarShuffle q 2) = pMat (scalarShuffle q 2) := by ext i j; simp [permMatrix, pMat]
  ext X; simp only [localFamily, Family, Set.mem_ofPred_eq, InA3Orth, BlockDiagonal, Supported, product3,
    Supp, isU_real_iff, hp, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma basePoint_eq_basePointK {q : ℕ} (Q : Mat q) : basePoint Q = basePointK Q := by
  ext i j; simp only [basePoint, basePointK, assemble, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · generalize (finProdFinEquiv.symm i).2 = a; fin_cases a <;> simp
  · simp

lemma unitaryFamily_eq_Family (q : ℕ) :
    {A : CMat (q * 2) | CInA3Unitary 2 q 2 (cPermMatrix (scalarShuffle q 2))
      (cPermMatrix (scalarShuffle q 2))ᴴ A} = Family q ℂ := by
  have hp : cPermMatrix (scalarShuffle q 2) = pMat (scalarShuffle q 2) := by ext i j; simp [cPermMatrix, pMat]
  ext X; simp only [Family, Set.mem_ofPred_eq, CInA3Unitary, CBlockDiagonal, CSupported,
    UnitaryGeometry.product3, Supp, hp, show ∀ A : CMat (q * 2), Unitary A ↔ IsU A from fun _ => Iff.rfl]

theorem real_three_factor_singularity_thm {q : ℕ} (hq : 3 ≤ q)
    (Q : Mat q) (hQ : Orthogonal Q) (hne : ∀ i j, Q i j ≠ 0) :
    ¬ EuclideanAtSubset (localFamily q) (basePoint Q) := by
  rw [localFamily_eq_Family, basePoint_eq_basePointK]
  exact real_three_factor_singularity_normed hq Q hQ hne

theorem real_singular_point_thm (q : ℕ) (hq : 3 ≤ q) :
    ∃ A : Mat (q * 2), A ∈ localFamily q ∧ ¬ EuclideanAtSubset (localFamily q) A := by
  refine ⟨basePoint (reflectionBase q), ?_,
    real_three_factor_singularity_thm hq (reflectionBase q)
      (reflectionBase_orthogonal hq) (reflectionBase_ne_zero hq)⟩
  rw [localFamily_eq_Family, basePoint_eq_basePointK]
  exact (mem_family_iff_assemble (by omega) _).mpr
    ⟨fun _ => ⟨1, isU_one⟩, fun _ => ⟨1, isU_one⟩,
      ⟨reflectionBase q, isU_real_iff.mpr (reflectionBase_orthogonal hq)⟩,
      ⟨reflectionBase q, isU_real_iff.mpr (reflectionBase_orthogonal hq)⟩, rfl⟩

theorem unitary_singular_point_thm (q : ℕ) (hq : 3 ≤ q) (hodd : Odd q) :
    let P := cPermMatrix (scalarShuffle q 2)
    let S : Set (CMat (q * 2)) := {A | CInA3Unitary 2 q 2 P Pᴴ A}
    ∃ A : CMat (q * 2), A ∈ S ∧ ¬ EuclideanAtSubset S A := by
  intro P S; rw [show S = Family q ℂ from unitaryFamily_eq_Family q]
  exact unitary_singular_point_normed q hq hodd

end Normed

end GS.SingularityCharts
