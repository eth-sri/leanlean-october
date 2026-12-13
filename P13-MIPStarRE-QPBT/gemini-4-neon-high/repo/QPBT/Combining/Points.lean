module

public import QPBT.Combining.Points.Closeness

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum

noncomputable section

abbrev ExtendedPointQuestion (P : AdmissibleParams) :=
  ((Fin P.m -> PauliScalar P) × (Fin P.m -> PauliScalar P)) × (PauliScalar P × PauliScalar P)

def CombinedPointsWitness.extendedQ {P : AdmissibleParams} {ε δ : ℝ}
    {S : ProjectiveSetting P ε} (points : CombinedPointsWitness S δ)
    (side : PlayerSide) (x z : Fin P.m -> PauliScalar P) (alpha beta : PauliScalar P) :
    Measurement (PauliScalar P) (S.ExpandedLocalSpace side) :=
  (points.Q side x z).postprocess fun ab => alpha * ab.1 + beta * ab.2

theorem affine_collision_average {K : Type*} [Field K] [Fintype K] [DecidableEq K] (p p' : K × K) :
    avgOver (uniformDistribution (K × K)) (fun c =>
      if c.1 * p.1 + c.2 * p.2 = c.1 * p'.1 + c.2 * p'.2 then (1 : ℝ) else 0) =
      if p = p' then 1 else (Fintype.card K : ℝ)⁻¹ := by
  classical
  have hind (x : K) : avgOver (uniformDistribution K) (fun y => if y = x then (1 : ℝ) else 0) = (Fintype.card K : ℝ)⁻¹ := by
    rw [avgOver_uniform_eq_inv_card_mul_sum]; simp
  rw [avgOver_uniform_prod (f := fun (a b : K) => if a * p.1 + b * p.2 = a * p'.1 + b * p'.2 then (1 : ℝ) else 0)]
  by_cases hp : p = p'
  · subst p'; simp [avgOver_uniform_const]
  · rw [if_neg hp]
    by_cases h1 : p.1 = p'.1
    · have hd : p.2 - p'.2 ≠ 0 := sub_ne_zero.mpr fun h => hp (Prod.ext h1 h)
      have heq (a b : K) : (a * p.1 + b * p.2 = a * p'.1 + b * p'.2) ↔ b = 0 :=
        ⟨fun h => (mul_eq_zero.mp (by rw [h1] at h; linear_combination h)).resolve_right hd,
         fun h => by subst h; simp [h1]⟩
      simp_rw [heq, hind, avgOver_uniform_const]
    · have hd : p.1 - p'.1 ≠ 0 := sub_ne_zero.mpr h1
      rw [avgOver_uniform_comm]
      have heq (b a : K) : (a * p.1 + b * p.2 = a * p'.1 + b * p'.2) ↔ a = b * (p'.2 - p.2) / (p.1 - p'.1) :=
        ⟨fun h => (eq_div_iff hd).mpr (by linear_combination h),
         fun h => by have := (eq_div_iff hd).mp h; linear_combination this⟩
      simp_rw [heq, hind, avgOver_uniform_const]

theorem exists_combined_points_witness_explicit :
    ∀ (P : AdmissibleParams) (ε : ℝ) (S : ProjectiveSetting P ε),
      Nonempty (CombinedPointsWitness S (pauliBaselinePointConstant * Real.rpow ε (1 / 8 : ℝ))) := by
  intro P ε S
  let C₀ : ℝ := 344 + 3 * pauliBaselineTwistedConstant
  let C₁ : ℝ := pauliBaselineTwistedConstant
  have hC₀ : (1 : ℝ) ≤ C₀ := by
    dsimp [C₀, pauliBaselineTwistedConstant, pauliBaselineCommutatorConstant]; nlinarith [Real.sqrt_nonneg (344 : ℝ)]
  have hC₁ : (1 : ℝ) ≤ C₁ := by
    dsimp [C₁, pauliBaselineTwistedConstant, pauliBaselineCommutatorConstant]; nlinarith [Real.sqrt_nonneg (344 : ℝ)]
  set K : ℝ := pauliBaselinePointConstant with hK
  have hKf : K = 12 * (440 * (2 * C₀)) + 20 * C₁ + 16 * 688 + 4 * C₁ := by
    rw [hK]; dsimp [C₀, C₁]; unfold pauliBaselinePointConstant; ring
  have hε : 0 ≤ ε := by linarith [WinImplications.strategy_value_le_one S.toStrategy, S.win]
  obtain ⟨Qa, hQa, hQaR⟩ := S.exists_projective_close_sandwich_alice
  obtain ⟨Qb, hQb, hQbR⟩ := S.exists_projective_close_sandwich_bob
  let Q : (side : PlayerSide) → PointPair P → Measurement (PauliScalar P × PauliScalar P) (S.ExpandedLocalSpace side) :=
    fun side => match side with | .alice => Qa | .bob => Qb
  set η : ℝ := 440 * Real.rpow (C₀ * (ε + Real.sqrt ε)) (1 / 4 : ℝ) with hη
  have hbd (p₁ p₂ : Placement) (hop : p₁.IsOpposite p₂) :
      220 * Real.rpow (avgOver (uniformDistribution (PointPair P)) (S.sandwichDefectBound p₁ p₂)) (1 / 4 : ℝ) ≤ η := by
    have hr : Real.rpow (avgOver (uniformDistribution (PointPair P)) (S.sandwichDefectBound p₁ p₂)) (1 / 4 : ℝ) ≤
        Real.rpow (C₀ * (ε + Real.sqrt ε)) (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (avgOver_nonneg _ _ (S.sandwichDefectBound_nonneg p₁ p₂))
        (ProjectiveSetting.avg_sandwich_defect_bound_le_explicit P ε S p₁ p₂ hop) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [hη]
    have hr0 : (0 : ℝ) ≤ Real.rpow (C₀ * (ε + Real.sqrt ε)) (1 / 4 : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    nlinarith
  have hQR (p : Placement) : opFamilyDistSq (uniformDistribution (PointPair P))
      (fun xz (ab : PauliScalar P × PauliScalar P) => S.place p ((Q p.side xz).effect ab))
      (fun xz ab => S.place p ((S.sandwichPoint p.side xz.1 xz.2).effect ab)) S.psiHat ≤ η := by
    cases p
    · exact hQaR.trans (hbd .AA' .BA'' trivial)
    · exact hQbR.trans (hbd .BA'' .AA' trivial)
    · rw [ProjectiveSetting.opFamilyDistSq_place_BB'_eq_BA'']; exact hQbR.trans (hbd .BA'' .AA' trivial)
    · rw [ProjectiveSetting.opFamilyDistSq_place_AB''_eq_AA']; exact hQaR.trans (hbd .AA' .BA'' trivial)
  have hchain := fun p₁ p₂ hop => S.chain_bounds Q η C₁ C₁ 688 hQR
    (ProjectiveSetting.sandwich_point_ordered_dist_le_explicit P ε S)
    (ProjectiveSetting.exp_point_comm_explicit P ε S)
    (ProjectiveSetting.ordered_cross_dist_le_explicit P ε S) p₁ p₂ hop
  have hη0 : 0 ≤ η := by rw [hη]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
  have hs : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have htot : 12 * η + 20 * (C₁ * Real.sqrt ε) + 16 * (688 * ε) + 4 * (C₁ * Real.sqrt ε) ≤ K * Real.rpow ε (1 / 8 : ℝ) ∨ 1 < ε := by
    by_cases h1 : ε ≤ 1
    · left; obtain ⟨h8, hs8, hq8⟩ := error_terms_le_rpow_eighth hε h1 hC₀
      rw [hη, hKf]; nlinarith [mul_le_mul_of_nonneg_left hq8 (by norm_num : (0 : ℝ) ≤ 440),
        mul_le_mul_of_nonneg_left hs8 (by linarith : (0 : ℝ) ≤ C₁)]
    · exact Or.inr (lt_of_not_ge h1)
  have hK8 (h1 : 1 < ε) : (4 : ℝ) ≤ K * Real.rpow ε (1 / 8 : ℝ) := by
    have : (1 : ℝ) ≤ Real.rpow ε (1 / 8 : ℝ) := Real.one_le_rpow h1.le (by norm_num)
    nlinarith
  have hsqQ (p : Placement) (xz : PointPair P) :=
    measurement_sum_adjoint_mul_le_one (S.placedMeasurement p (Q p.side xz))
  have hsqO (p : Placement) (xz : PointPair P) :
      (∑ ab : PauliScalar P × PauliScalar P, (S.place p ((S.pointMeasExp p.side .X xz.1).effect ab.1 *
        (S.pointMeasExp p.side .Z xz.2).effect ab.2))ᴴ * S.place p ((S.pointMeasExp p.side .X xz.1).effect ab.1 *
        (S.pointMeasExp p.side .Z xz.2).effect ab.2)) ≤ 1 ∧
      (∑ ab : PauliScalar P × PauliScalar P, (S.place p ((S.pointMeasExp p.side .Z xz.2).effect ab.2 *
        (S.pointMeasExp p.side .X xz.1).effect ab.1))ᴴ * S.place p ((S.pointMeasExp p.side .Z xz.2).effect ab.2 *
        (S.pointMeasExp p.side .X xz.1).effect ab.1)) ≤ 1 := by
    simp only [ProjectiveSetting.place_mul]
    exact ⟨le_of_eq (sum_mul_conjTranspose_mul_self_eq_one
      (S.placedMeasurement p (S.pointMeasExp p.side .X xz.1)) (S.placedMeasurement p (S.pointMeasExp p.side .Z xz.2))
      (S.placedMeasurement_isProjective p _ (S.pointMeasExp_isProjective _ _ _))
      (S.placedMeasurement_isProjective p _ (S.pointMeasExp_isProjective _ _ _))),
      le_of_eq (sum_mul_conjTranspose_mul_self_eq_one'
      (S.placedMeasurement p (S.pointMeasExp p.side .X xz.1)) (S.placedMeasurement p (S.pointMeasExp p.side .Z xz.2))
      (S.placedMeasurement_isProjective p _ (S.pointMeasExp_isProjective _ _ _))
      (S.placedMeasurement_isProjective p _ (S.pointMeasExp_isProjective _ _ _)))⟩
  refine ⟨⟨fun side x z => Q side (x, z), fun side x z => by cases side; exacts [hQa _, hQb _], ?_, ?_, ?_⟩⟩
  · intro p₁ p₂ hop; rcases htot with h | h1
    · exact (hchain p₁ p₂ hop).2.2.trans h
    · exact (opFamilyDistSq_uniform_le_four _ _ S.psiHat S.psiHat_norm (hsqQ p₁) (hsqQ p₂)).trans (hK8 h1)
  · intro p₁ p₂ hop; rcases htot with h | h1
    · exact (hchain p₁ p₂ hop).1.trans (by nlinarith)
    · exact (opFamilyDistSq_uniform_le_four _ _ S.psiHat S.psiHat_norm (hsqQ p₁) (fun xz => (hsqO p₂ xz).1)).trans (hK8 h1)
  · intro p₁ p₂ hop; rcases htot with h | h1
    · exact (hchain p₁ p₂ hop).2.1.trans (by nlinarith)
    · exact (opFamilyDistSq_uniform_le_four _ _ S.psiHat S.psiHat_norm (hsqQ p₁) (fun xz => (hsqO p₂ xz).2)).trans (hK8 h1)

theorem exists_combinedPointsWitness :
    ∃ deltaQ : ℝ -> ℝ, IsPolyErr deltaQ ∧
      ∀ (P : AdmissibleParams) (ε : ℝ) (S : ProjectiveSetting P ε),
        Nonempty (CombinedPointsWitness S (deltaQ ε)) :=
  ⟨fun ε => pauliBaselinePointConstant * Real.rpow ε (1 / 8 : ℝ),
    ⟨pauliBaselinePointConstant, 1 / 8, by
      simp only [pauliBaselinePointConstant, pauliBaselineTwistedConstant, pauliBaselineCommutatorConstant]
      nlinarith [Real.sqrt_nonneg (344 : ℝ)],
      by norm_num, fun ε hε => ⟨mul_nonneg (by
        simp only [pauliBaselinePointConstant, pauliBaselineTwistedConstant, pauliBaselineCommutatorConstant]
        nlinarith [Real.sqrt_nonneg (344 : ℝ)]) (Real.rpow_nonneg hε _), le_rfl⟩⟩,
    exists_combined_points_witness_explicit⟩

private theorem opFamilyDistSq_uniform_affine_postprocess_le
    {X K ι : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (A B : X → K × K → Op ι) (ψ : EuclideanSpace ℂ ι) (hsum : ∀ x, ∑ p, A x p = ∑ p, B x p) :
    opFamilyDistSq (uniformDistribution (X × (K × K)))
      (fun q c => ∑ p ∈ Finset.univ.filter (fun p => q.2.1 * p.1 + q.2.2 * p.2 = c), A q.1 p)
      (fun q c => ∑ p ∈ Finset.univ.filter (fun p => q.2.1 * p.1 + q.2.2 * p.2 = c), B q.1 p) ψ ≤
      opFamilyDistSq (uniformDistribution X) A B ψ := by
  classical
  have hfib (f : K × K → K) (v : K × K → EuclideanSpace ℂ ι) :
      (∑ r : K, ‖∑ g ∈ Finset.univ.filter (fun g => f g = r), v g‖ ^ 2) =
        ∑ g, ∑ g', if f g = f g' then (inner ℂ (v g) (v g')).re else 0 := by
    calc _ = ∑ r, ∑ g ∈ Finset.univ.filter (fun g => f g = r),
              ∑ g' ∈ Finset.univ.filter (fun g' => f g' = r), (inner ℂ (v g) (v g')).re :=
            Finset.sum_congr rfl fun r _ => by
              simp only [@norm_sq_eq_re_inner ℂ, sum_inner, inner_sum, map_sum]
              exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => inner_re_symm _ _
      _ = ∑ r, ∑ g, ∑ g', if f g = r ∧ f g' = r then (inner ℂ (v g) (v g')).re else 0 :=
            Finset.sum_congr rfl fun r _ => by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun g _ => ?_
              by_cases hg : f g = r
              · rw [if_pos hg, Finset.sum_filter]; exact Finset.sum_congr rfl fun g' _ => by by_cases hg' : f g' = r <;> simp [hg, hg']
              · simp [hg]
      _ = ∑ g, ∑ g', ∑ r, if f g = r ∧ f g' = r then (inner ℂ (v g) (v g')).re else 0 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => by
            by_cases h : f g = f g'
            · rw [if_pos h, Fintype.sum_eq_single (f g)]
              · simp [h]
              · intro r hr; simp [Ne.symm hr]
            · rw [if_neg h]; exact Finset.sum_eq_zero fun r _ => by simp only [ite_eq_right_iff]; exact fun hr => (h (hr.1.trans hr.2.symm)).elim
  unfold opFamilyDistSq; dsimp only
  rw [avgOver_uniform_prod (f := fun (x : X) (c : K × K) => ∑ r : K, ‖applyOperatorToState
    ((∑ p ∈ Finset.univ.filter (fun p => c.1 * p.1 + c.2 * p.2 = r), A x p) -
      ∑ p ∈ Finset.univ.filter (fun p => c.1 * p.1 + c.2 * p.2 = r), B x p) ψ‖ ^ 2)]
  refine avgOver_mono _ _ _ fun x => ?_
  let v (p : K × K) := applyOperatorToState (A x p - B x p) ψ
  have hvsum : ∑ p, v p = 0 := by
    rw [← MagicSquareRigidity.applyOperatorToState_sum, Finset.sum_sub_distrib, hsum x, sub_self]; simp [applyOperatorToState]
  have heq (c : K × K) : (∑ r : K, ‖applyOperatorToState
      ((∑ p ∈ Finset.univ.filter (fun p => c.1 * p.1 + c.2 * p.2 = r), A x p) -
        ∑ p ∈ Finset.univ.filter (fun p => c.1 * p.1 + c.2 * p.2 = r), B x p) ψ‖ ^ 2) =
      ∑ p, ∑ p', if c.1 * p.1 + c.2 * p.2 = c.1 * p'.1 + c.2 * p'.2 then (inner ℂ (v p) (v p')).re else 0 :=
    (Finset.sum_congr rfl fun r _ => by
      congr 2; simp only [v, applyOperatorToState, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, Finset.sum_sub_distrib]).trans
      (hfib _ v)
  rw [avgOver_congr _ _ _ heq, avgOver_sum]
  simp_rw [avgOver_sum]
  let w (p p' : K × K) := (inner ℂ (v p) (v p')).re
  let qinv : ℝ := (Fintype.card K : ℝ)⁻¹
  have hstep : (∑ p, ∑ p', avgOver (uniformDistribution (K × K)) (fun c =>
      if c.1 * p.1 + c.2 * p.2 = c.1 * p'.1 + c.2 * p'.2 then w p p' else 0)) =
      ∑ p, ∑ p', (qinv * w p p' + if p = p' then (1 - qinv) * w p p' else 0) :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => by
      have h1 : avgOver (uniformDistribution (K × K)) (fun c =>
          if c.1 * p.1 + c.2 * p.2 = c.1 * p'.1 + c.2 * p'.2 then w p p' else 0) =
          avgOver (uniformDistribution (K × K)) (fun c =>
          (if c.1 * p.1 + c.2 * p.2 = c.1 * p'.1 + c.2 * p'.2 then (1 : ℝ) else 0) * w p p') :=
        avgOver_congr _ _ _ fun c => by split_ifs <;> simp
      rw [h1, avgOver_mul_const, affine_collision_average]
      by_cases h : p = p' <;> simp [h, qinv] <;> ring
  have hall : (∑ p, ∑ p', w p p') = 0 := by
    have h : (∑ p, ∑ p', w p p') = (inner ℂ (∑ p, v p) (∑ p', v p')).re := by
      simp only [sum_inner, inner_sum, Complex.re_sum, w]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => inner_re_symm (𝕜 := ℂ) _ _
    rw [h, hvsum, inner_zero_left]; rfl
  have hdiag : (∑ p, w p p) = ∑ p, ‖v p‖ ^ 2 := Finset.sum_congr rfl fun p _ => (@norm_sq_eq_re_inner ℂ _ _ _ _ (v p)).symm
  rw [hstep]
  have htot : (∑ p, ∑ p', (qinv * w p p' + if p = p' then (1 - qinv) * w p p' else 0)) = (1 - qinv) * ∑ p, ‖v p‖ ^ 2 := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum]
    rw [hall, hdiag]; ring
  rw [htot]; nlinarith [show 0 ≤ qinv by positivity, show 0 ≤ ∑ p, ‖v p‖ ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _]

theorem extendedQ_spec {P : AdmissibleParams} {ε δ : ℝ} {S : ProjectiveSetting P ε}
    (points : CombinedPointsWitness S δ) :
    (∀ side x z alpha beta, Measurement.IsProjective (points.extendedQ side x z alpha beta)) ∧
    (∀ p1 p2 : Placement, p1.IsOpposite p2 ->
      opFamilyDistSq (uniformDistribution (ExtendedPointQuestion P))
        (fun q c => S.place p1 ((points.extendedQ p1.side q.1.1 q.1.2 q.2.1 q.2.2).effect c))
        (fun q c => S.place p2 ((points.extendedQ p2.side q.1.1 q.1.2 q.2.1 q.2.2).effect c)) S.psiHat <= δ) ∧
    (∀ p1 p2 : Placement, p1.IsOpposite p2 ->
      opFamilyDistSq (uniformDistribution (ExtendedPointQuestion P))
        (fun q c => S.place p1 ((points.extendedQ p1.side q.1.1 q.1.2 q.2.1 q.2.2).effect c))
        (fun q c => S.place p2 (∑ ab ∈ Finset.univ.filter (fun ab : PauliScalar P × PauliScalar P =>
          q.2.1 * ab.1 + q.2.2 * ab.2 = c), (S.pointMeasExp p2.side .X q.1.1).effect ab.1 *
          (S.pointMeasExp p2.side .Z q.1.2).effect ab.2)) S.psiHat <= δ) ∧
    ∀ p1 p2 : Placement, p1.IsOpposite p2 ->
      opFamilyDistSq (uniformDistribution (ExtendedPointQuestion P))
        (fun q c => S.place p1 ((points.extendedQ p1.side q.1.1 q.1.2 q.2.1 q.2.2).effect c))
        (fun q c => S.place p2 (∑ ab ∈ Finset.univ.filter (fun ab : PauliScalar P × PauliScalar P =>
          q.2.1 * ab.1 + q.2.2 * ab.2 = c), (S.pointMeasExp p2.side .Z q.1.2).effect ab.2 *
          (S.pointMeasExp p2.side .X q.1.1).effect ab.1)) S.psiHat <= δ := by
  classical
  have htotM (p : Placement) (M : Measurement (PauliScalar P × PauliScalar P) (S.ExpandedLocalSpace p.side)) :
      (∑ a, S.place p (M.effect a)) = 1 := by rw [← S.place_finsetSum, M.sum_eq_one, S.place_one]
  have htotP (p : Placement) (M N : Measurement (PauliScalar P) (S.ExpandedLocalSpace p.side)) :
      (∑ ab : PauliScalar P × PauliScalar P, S.place p (M.effect ab.1 * N.effect ab.2)) = 1 := by
    rw [← S.place_finsetSum, Fintype.sum_prod_type]
    have hl : (∑ a, ∑ b, M.effect a * N.effect b) = 1 := by
      simp_rw [← Finset.mul_sum, N.sum_eq_one, mul_one]; exact M.sum_eq_one
    rw [hl, S.place_one]
  have hgo (p1 p2 : Placement) (B : PointPair P → PauliScalar P × PauliScalar P → Op (S.ExpandedLocalSpace p2.side))
      (hB : ∀ xz, ∑ ab, S.place p2 (B xz ab) = 1)
      (hdist : opFamilyDistSq (uniformDistribution (PointPair P))
        (fun xz ab => S.place p1 ((points.Q p1.side xz.1 xz.2).effect ab))
        (fun xz ab => S.place p2 (B xz ab)) S.psiHat ≤ δ) :
      opFamilyDistSq (uniformDistribution (ExtendedPointQuestion P))
        (fun q c => S.place p1 ((points.extendedQ p1.side q.1.1 q.1.2 q.2.1 q.2.2).effect c))
        (fun q c => S.place p2 (∑ ab ∈ Finset.univ.filter (fun ab : PauliScalar P × PauliScalar P =>
          q.2.1 * ab.1 + q.2.2 * ab.2 = c), B q.1 ab)) S.psiHat ≤ δ :=
    le_trans (by
      simpa only [CombinedPointsWitness.extendedQ, Measurement.postprocess_effect, ProjectiveSetting.place_finsetSum] using
        opFamilyDistSq_uniform_affine_postprocess_le (fun xz ab => S.place p1 ((points.Q p1.side xz.1 xz.2).effect ab))
          (fun xz ab => S.place p2 (B xz ab)) S.psiHat (fun xz => by rw [htotM, hB])) hdist
  refine ⟨fun side x z _ _ => SandwichProduct.postprocess_isProjective _ (points.projective side x z) _,
    fun p1 p2 hop => by
      simpa only [CombinedPointsWitness.extendedQ, Measurement.postprocess_effect] using
        hgo p1 p2 (fun xz ab => (points.Q p2.side xz.1 xz.2).effect ab) (fun xz => htotM p2 _) (points.self_consistent p1 p2 hop),
    fun p1 p2 hop => hgo p1 p2 (fun xz ab => (S.pointMeasExp p2.side .X xz.1).effect ab.1 * (S.pointMeasExp p2.side .Z xz.2).effect ab.2)
      (fun xz => htotP p2 _ _) (points.consistent_XZ p1 p2 hop),
    fun p1 p2 hop => hgo p1 p2 (fun xz ab => (S.pointMeasExp p2.side .Z xz.2).effect ab.2 * (S.pointMeasExp p2.side .X xz.1).effect ab.1)
      (fun xz => by
        have h := htotP p2 (S.pointMeasExp p2.side .Z xz.2) (S.pointMeasExp p2.side .X xz.1)
        rw [Fintype.sum_prod_type, Finset.sum_comm] at h; simpa only [Fintype.sum_prod_type] using h)
      (points.consistent_ZX p1 p2 hop)⟩

end

end MIPStarRE.QPBT
