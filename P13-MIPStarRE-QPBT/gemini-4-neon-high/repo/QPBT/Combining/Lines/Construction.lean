module

public import QPBT.Algebra.Coefficients
public import QPBT.Combining.ErrorBounds
public import QPBT.Combining.Lines.ConsistencyPositivity
public import QPBT.Combining.Lines.SubLine
public import QPBT.Combining.Points
public import QPBT.Combining.Points.Closeness
public import QPBT.Games.RestrictedAverage
public import QPBT.Games.Sandwich
public import QPBT.Observables.WinImplications.LowDegree
public import QPBT.Observables.WinImplications.Setup

@[expose] public section

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum MIPStarRE.QPBT.DistanceCalculus
open scoped BigOperators Matrix MatrixOrder ComplexOrder

noncomputable section

theorem consistencyDefect_integrand_le_one {P : AdmissibleParams} {ε : ℝ}
    {Outcome : Type*} [Fintype Outcome] [DecidableEq Outcome]
    (S : ProjectiveSetting P ε) (p1 p2 : Placement) (hopp : p1.IsOpposite p2)
    (first : Measurement Outcome (S.ExpandedLocalSpace p1.side))
    (second : Measurement Outcome (S.ExpandedLocalSpace p2.side)) :
    (∑ answer : Outcome, ∑ other : Outcome,
      if answer = other then 0 else stateQForm S.psiHat
        (S.place p1 (first.effect answer) * S.place p2 (second.effect other))) ≤ 1 := by
  have h := point_defect_eq (S.placedMeasurement p1 first) (S.placedMeasurement p2 second) S.psiHat
  simp only [ProjectiveSetting.placedMeasurement_effect, S.psiHat_norm, one_pow] at h
  rw [h]
  have hdiag : 0 ≤ ∑ answer : Outcome, stateQForm S.psiHat
      (S.place p1 (first.effect answer) * S.place p2 (second.effect answer)) :=
    Finset.sum_nonneg fun a _ => stateQForm_nonneg _ (S.place_mul_place_nonneg p1 p2 hopp (first.pos a) (second.pos a))
  linarith

def ProjectiveSetting.combinedLineMeasurement {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (side : PlayerSide) (lineX lineZ : LineDesc P.toLdParams) :
    Quantum.Measurement (DegPoly P.toLdParams (P.m * P.d) × DegPoly P.toLdParams (P.m * P.d))
      (S.ExpandedLocalSpace side) :=
  Measurement.ofSumEqOne
    (fun fs => (S.lineMeasExp side .X lineX).effect fs.1 * (S.lineMeasExp side .Z lineZ).effect fs.2 *
      (S.lineMeasExp side .X lineX).effect fs.1)
    (fun fs => (pastedMeasurement_isMeasurement (S.lineMeasExp side .Z lineZ) (S.lineMeasExp side .X lineX)
      (S.lineMeasExp_isProjective side .X lineX)).1 (fs.2, fs.1))
    (by
      classical
      have hsum := (pastedMeasurement_isMeasurement (S.lineMeasExp side .Z lineZ)
        (S.lineMeasExp side .X lineX) (S.lineMeasExp_isProjective side .X lineX)).2
      simp only [pastedMeasurement, Fintype.sum_prod_type] at hsum ⊢
      rw [Finset.sum_comm]; exact hsum)

theorem ProjectiveSetting.combinedLineMeasurement_axis_degree_X {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (side : PlayerSide) (lineX lineZ : LineDesc P.toLdParams)
    (fX fZ : DegPoly P.toLdParams (P.m * P.d)) (haxis : lineX.kind = .axis) (hf : ¬ fX.FitsDegree P.d) :
    (S.combinedLineMeasurement side lineX lineZ).effect (fX, fZ) = 0 := by
  change (S.lineMeasExp side .X lineX).effect fX * _ * _ = 0
  simp only [S.lineMeasExp_effect, S.expLineOp_zero_of_not_deg_d side .X lineX haxis fX hf, zero_mul]

theorem ProjectiveSetting.combinedLineMeasurement_axis_degree_Z {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (side : PlayerSide) (lineX lineZ : LineDesc P.toLdParams)
    (fX fZ : DegPoly P.toLdParams (P.m * P.d)) (haxis : lineZ.kind = .axis) (hf : ¬ fZ.FitsDegree P.d) :
    (S.combinedLineMeasurement side lineX lineZ).effect (fX, fZ) = 0 := by
  change _ * (S.lineMeasExp side .Z lineZ).effect fZ * _ = 0
  simp only [S.lineMeasExp_effect, S.expLineOp_zero_of_not_deg_d side .Z lineZ haxis fZ hf, mul_zero, zero_mul]

private theorem avgOver_linePointDist_resample_parameter (L : LdParams)
    (value : (LineDesc L × (Fin L.m → ScalarQ L)) → ℝ) :
    avgOver (linePointDist L) value =
      avgOver (linePointDist L) (fun sample =>
        avgOver (uniformDistribution (ScalarQ L)) (fun param =>
          value (sample.1, sample.1.base + param • sample.1.direction))) := by
  classical
  have hstep (CL : LdSpace L → LdSpace L) (desc : LdSpace L → LineDesc L)
      (hpair : ∀ block : ScalarQ L × (Fin L.m → ScalarQ L), ∃ (dir : Fin L.m → ScalarQ L)
        (mk : (Fin L.m → ScalarQ L) → LineDesc L),
        (∀ pt, desc (CL ((ldSpaceBlockEquiv L).symm (pt, block))) = mk (lineRepMap dir pt)) ∧
        (∀ b, (mk (lineRepMap dir b)).base = lineRepMap dir b ∧ (mk (lineRepMap dir b)).direction = dir)) :
      avgOver ((clDistribution CL (ldPointCL L)).map fun s => (desc s.1, LdSpace.point s.2)) value =
        avgOver ((clDistribution CL (ldPointCL L)).map fun s => (desc s.1, LdSpace.point s.2)) (fun sample =>
          avgOver (uniformDistribution (ScalarQ L)) (fun param =>
            value (sample.1, sample.1.base + param • sample.1.direction))) := by
    unfold clDistribution
    simp only [Distribution.avgOver_map]
    rw [← uniformDistribution_map_equiv (ldSpaceBlockEquiv L).symm]
    simp only [Distribution.avgOver_map]
    rw [uniformDistribution_prod]
    simp only [SandwichProduct.avgOver_distribution_prod]
    rw [avgOver_comm, avgOver_comm (uniformDistribution (Fin L.m → ScalarQ L))]
    refine congrArg _ (funext fun block => ?_)
    obtain ⟨dir, mk, hmk, hbd⟩ := hpair block
    have h1 := avgOver_uniform_lineRepMap_resample_parameter dir (fun b pt => value (mk (lineRepMap dir b), pt))
    simp only [hmk, hbd]
    change avgOver (uniformDistribution (Fin L.m → ScalarQ L)) (fun a => value (mk (lineRepMap dir a), a)) = _
    simpa only [lineRepMap_apply_self] using h1
  rw [linePointDist, avgOver_mix, avgOver_mix]
  congr 1
  · exact congrArg _ (hstep (ldALineCL L) (aLineDescOf L) fun block =>
      ⟨coordinateDirection (chiIndex L block.1),
        fun b => LineDesc.axis (lineRepMap (coordinateDirection (chiIndex L block.1)) b) block.1 (lineRepMap_apply_self _ _),
        fun pt => by simp only [aLineDescOf_ldALineCL, lineRepMap_apply_self]; rfl,
        fun b => ⟨by simp [LineDesc.base, lineRepMap_apply_self], rfl⟩⟩)
  · exact congrArg _ (hstep (ldDLineCL L) (dLineDescOf L) fun block =>
      let dir := prefixProjection (chiIndex L block.1) block.2
      have hp : ∀ i : Fin L.m, i.val < (chiIndex L block.1).val → dir i = 0 := fun i hi => by
        simp [dir, prefixProjection, hi]
      ⟨dir, fun b => LineDesc.diagonal (lineRepMap dir b) block.1 dir (lineRepMap_apply_self _ _) hp,
        fun pt => by simp only [dLineDescOf_ldDLineCL, lineRepMap_apply_self]; rfl,
        fun b => ⟨by simp [LineDesc.base, lineRepMap_apply_self], rfl⟩⟩)

private theorem aLinePointDist_zero_direction_mass (L : LdParams) :
    avgOver (aLinePointDist L) (fun sample => if sample.1.direction = 0 then (1 : ℝ) else 0) = 0 := by
  classical
  unfold aLinePointDist; rw [Distribution.avgOver_map]
  have hdir (raw : LdSpace L) : (aLineDescOf L raw).direction ≠ 0 := fun hz => by
    have := congrFun hz (chiIndex L raw.seed)
    simp [aLineDescOf, LineDesc.direction, coordinateDirection] at this
  simp [avgOver, hdir]

private theorem prod_linePointDist_zero_X_direction_mass_le (L : LdParams) :
    avgOver (Distribution.prod (linePointDist L) (linePointDist L))
      (fun samples => if samples.1.1.direction = 0 then (1 : ℝ) else 0) ≤
      1 / (2 * Fintype.card (ScalarQ L)) := by
  classical
  have hd : avgOver (dLinePointDist L) (fun sample => if sample.1.direction = 0 then (1 : ℝ) else 0) ≤
      1 / Fintype.card (ScalarQ L) := by
    let last : Fin L.m := ⟨L.m - 1, by have := L.hm; omega⟩
    let coord : LdIndex L := .inr last
    have hmap : (uniformDistribution (LdSpace L)).map (fun raw => raw coord) = uniformDistribution (ScalarQ L) := by
      change (uniformDistribution (LdSpace L)).map (fun raw => (Equiv.funSplitAt coord (ScalarQ L) raw).1) = _
      rw [← Distribution.map_map, uniformDistribution_map_equiv, uniformDistribution_map_fst]
    have hzero : avgOver (uniformDistribution (LdSpace L)) (fun raw => if raw coord = 0 then (1 : ℝ) else 0) =
        1 / Fintype.card (ScalarQ L) := by
      rw [← Distribution.avgOver_map (uniformDistribution (LdSpace L)) (fun raw => raw coord)
        (fun v => if v = 0 then (1 : ℝ) else 0), hmap]
      simp [avgOver, uniformDistribution_weight_apply, mul_ite]
    unfold dLinePointDist clDistribution
    rw [Distribution.avgOver_map, Distribution.avgOver_map]
    refine (avgOver_mono _ _ _ fun raw => ?_).trans hzero.le
    dsimp only; rw [dLineDescOf_ldDLineCL]
    split_ifs with hdir hc hc
    · exact le_rfl
    · exfalso; apply hc
      have hlast := congrFun hdir last
      change prefixProjection (chiIndex L (LdSpace.seed raw)) (LdSpace.direction raw) last = 0 at hlast
      have hi : ¬ last.val < (chiIndex L (LdSpace.seed raw)).val := by
        have := (chiIndex L (LdSpace.seed raw)).isLt; dsimp [last]; omega
      simpa [prefixProjection, hi, LdSpace.direction, coord] using hlast
    · norm_num
    · exact le_rfl
  rw [SandwichProduct.avgOver_distribution_prod]
  change avgOver (linePointDist L) (fun s => avgOver (linePointDist L) (fun _ => if s.1.direction = 0 then (1 : ℝ) else 0)) ≤ _
  simp_rw [avgOver_const_of_isProbability _ (linePointDist_isProbability L)]
  rw [linePointDist, avgOver_mix, aLinePointDist_zero_direction_mass]
  nlinarith [show (1 / 2 : ℝ) * (1 / Fintype.card (ScalarQ L)) = 1 / (2 * Fintype.card (ScalarQ L)) by rw [one_div_mul_one_div]]

private def nondegenerateLinePastingMass (L : LdParams) : ℝ :=
  ∑ samples ∈ (Distribution.prod (linePointDist L) (linePointDist L)).support.filter
      (fun samples => samples.1.1.direction ≠ 0),
    (Distribution.prod (linePointDist L) (linePointDist L)).weight samples

private theorem nondegenerateLinePastingMass_bounds (L : LdParams) :
    1 / 2 ≤ nondegenerateLinePastingMass L ∧ nondegenerateLinePastingMass L ≤ 1 := by
  classical
  let ind := fun s : LineDesc L × (Fin L.m → ScalarQ L) => if s.1.direction ≠ 0 then (1 : ℝ) else 0
  have hmass : nondegenerateLinePastingMass L = avgOver (linePointDist L) ind := by
    unfold nondegenerateLinePastingMass
    rw [Distribution.sum_filter_weight_eq_avgOver, SandwichProduct.avgOver_distribution_prod]
    change avgOver (linePointDist L) (fun s => avgOver (linePointDist L) (fun _ => ind s)) = _
    simp_rw [avgOver_const_of_isProbability _ (linePointDist_isProbability L)]
  have ha : avgOver (aLinePointDist L) ind = 1 := by
    have heq : ind = fun s => 1 - if s.1.direction = 0 then (1 : ℝ) else 0 := funext fun s => by
      by_cases h : s.1.direction = 0 <;> simp [ind, h]
    rw [heq, avgOver_sub, avgOver_const_of_isProbability _ (aLinePointDist_isProbability L),
      aLinePointDist_zero_direction_mass]; norm_num
  have hd : 0 ≤ avgOver (dLinePointDist L) ind := avgOver_nonneg _ _ fun s => by dsimp [ind]; split_ifs <;> norm_num
  rw [hmass]
  refine ⟨by rw [linePointDist, avgOver_mix, ha]; linarith,
    (avgOver_mono _ _ _ fun s => by dsimp [ind]; split_ifs <;> norm_num).trans_eq
      (avgOver_const_of_isProbability _ (linePointDist_isProbability L) 1)⟩

private theorem prod_linePointDist_nondegenerate_mass_pos (L : LdParams) :
    0 < ∑ samples ∈ (Distribution.prod (linePointDist L) (linePointDist L)).support.filter
        (fun samples => samples.1.1.direction ≠ 0),
      (Distribution.prod (linePointDist L) (linePointDist L)).weight samples :=
  lt_of_lt_of_le (by norm_num) (nondegenerateLinePastingMass_bounds L).1

private def nondegenerateLinePastingDist (L : LdParams) :
    Distribution (((LineDesc L × LineDesc L) × (LineDesc L × (Fin L.m → ScalarQ L))) ×
      (LineDesc L × (Fin L.m → ScalarQ L))) :=
  (Distribution.restrict (Distribution.prod (linePointDist L) (linePointDist L))
    (fun samples => samples.1.1.direction ≠ 0) (prod_linePointDist_nondegenerate_mass_pos L)).map
    (fun samples => (((samples.1.1, samples.2.1), samples.2), samples.1))

private theorem nondegenerateLinePastingDist_collision_bound (P : AdmissibleParams) (bound : ℕ) :
    HasConditionalCollisionBound (nondegenerateLinePastingDist P.toLdParams)
      (fun (poly : DegPoly P.toLdParams bound) sample => evalOpt sample.1 sample.2 poly)
      ((bound : ℝ) / Fintype.card (ScalarQ P.toLdParams)) := by
  classical
  have hcol (line : LineDesc P.toLdParams) (hdir : line.direction ≠ 0)
      (first second : DegPoly P.toLdParams bound) (hne : first ≠ second) :
      avgOver (uniformDistribution (ScalarQ P.toLdParams)) (fun param =>
        if evalOpt line (line.base + param • line.direction) first =
          evalOpt line (line.base + param • line.direction) second then (1 : ℝ) else 0) ≤
        (bound : ℝ) / Fintype.card (ScalarQ P.toLdParams) := by
    have hev (poly : DegPoly P.toLdParams bound) (t : ScalarQ P.toLdParams) :
        evalOpt line (line.base + t • line.direction) poly = some (evalCoefficient poly t) := by
      apply WinImplications.evalOpt_eq_some_of_evaluatesTo
      refine ⟨⟨t, rfl⟩, fun s hs => ?_⟩
      have hsub : (t - s) • line.direction = 0 := by rw [sub_smul, add_left_cancel hs, sub_self]
      rw [sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hdir)]
    simp_rw [hev, Option.some.injEq]
    unfold avgOver
    simp only [uniformDistribution_support, uniformDistribution_weight_apply, mul_ite, mul_one, mul_zero,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast evalCoefficient_collision_card_le first second hne) (by positivity)
  have hw (weight : LineDesc P.toLdParams → ℝ) (hw0 : ∀ l, 0 ≤ weight l)
      (first second : DegPoly P.toLdParams bound) (hne : first ≠ second) :
      avgOver (linePointDist P.toLdParams) (fun s => if s.1.direction ≠ 0 then weight s.1 *
          (if evalOpt s.1 s.2 first = evalOpt s.1 s.2 second then (1 : ℝ) else 0) else 0) ≤
        (bound : ℝ) / Fintype.card (ScalarQ P.toLdParams) *
          avgOver (linePointDist P.toLdParams) (fun s => if s.1.direction ≠ 0 then weight s.1 else 0) := by
    rw [avgOver_linePointDist_resample_parameter, ← avgOver_const_mul]
    refine avgOver_mono _ _ _ fun s => ?_
    by_cases hdir : s.1.direction ≠ 0
    · simp only [if_pos hdir, avgOver_const_mul]
      exact (mul_le_mul_of_nonneg_left (hcol s.1 hdir first second hne) (hw0 s.1)).trans_eq (mul_comm _ _)
    · simp [hdir, avgOver]
  intro question point _ first second hne
  let dist := nondegenerateLinePastingDist P.toLdParams
  have havg (v : (((LineDesc P.toLdParams × LineDesc P.toLdParams) ×
      (LineDesc P.toLdParams × (Fin P.m → PauliScalar P))) ×
      (LineDesc P.toLdParams × (Fin P.m → PauliScalar P))) → ℝ) :
      avgOver dist v = ∑ s, dist.weight s * v s :=
    (dist.sum_univ_eq_sum_support _ fun s hs => by rw [dist.outsideSupport s hs, zero_mul]).symm
  have hmass : (dist.map Prod.fst).weight (question, point) =
      avgOver dist (fun s => if s.1 = (question, point) then (1 : ℝ) else 0) := by
    rw [Distribution.map_weight]; unfold avgOver; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by by_cases h : s.1 = (question, point) <;> simp [h]
  rw [hmass]
  have hfib : avgOver dist (fun s => if s.1 = (question, point) then
      (if evalOpt s.2.1 s.2.2 first = evalOpt s.2.1 s.2.2 second then (1 : ℝ) else 0) else 0) ≤
      (bound : ℝ) / Fintype.card (ScalarQ P.toLdParams) *
        avgOver dist (fun s => if s.1 = (question, point) then (1 : ℝ) else 0) := by
    simp only [dist, nondegenerateLinePastingDist, Distribution.avgOver_map]
    have hpos := prod_linePointDist_nondegenerate_mass_pos P.toLdParams
    refine (mul_le_mul_iff_right₀ hpos).mp ?_
    rw [avgOver_restrict_mul_mass, mul_left_comm _ ((bound : ℝ) / Fintype.card (ScalarQ P.toLdParams)),
      avgOver_restrict_mul_mass]
    have hp : avgOver (Distribution.prod (linePointDist P.toLdParams) (linePointDist P.toLdParams))
        (fun s => if s.1.1.direction ≠ 0 then
          (if ((s.1.1, s.2.1), s.2) = (question, point) then (1 : ℝ) else 0) *
          (if evalOpt s.1.1 s.1.2 first = evalOpt s.1.1 s.1.2 second then 1 else 0) else 0) ≤
        (bound : ℝ) / Fintype.card (ScalarQ P.toLdParams) *
          avgOver (Distribution.prod (linePointDist P.toLdParams) (linePointDist P.toLdParams))
            (fun s => if s.1.1.direction ≠ 0 then
              if ((s.1.1, s.2.1), s.2) = (question, point) then (1 : ℝ) else 0 else 0) := by
      simp only [SandwichProduct.avgOver_distribution_prod]
      rw [avgOver_comm, avgOver_comm (linePointDist P.toLdParams) (linePointDist P.toLdParams)
        (fun s₁ s₂ => if s₁.1.direction ≠ 0 then if ((s₁.1, s₂.1), s₂) = (question, point) then (1 : ℝ) else 0 else 0),
        ← avgOver_const_mul]
      exact avgOver_mono _ _ _ fun s₂ => hw (fun l => if ((l, s₂.1), s₂) = (question, point) then 1 else 0)
        (fun _ => by split_ifs <;> norm_num) first second hne
    rw [Finset.sum_filter, Finset.sum_filter]
    unfold avgOver at hp
    simp only [mul_ite, mul_one, mul_zero] at hp ⊢
    convert hp using 1
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> rfl
  simpa [havg, Fintype.sum_prod_type, mul_ite] using hfib

private theorem avgOver_linePointDist_point (L : LdParams) (v : (Fin L.m → ScalarQ L) → ℝ) :
    avgOver (linePointDist L) (fun s => v s.2) = avgOver (uniformDistribution (Fin L.m → ScalarQ L)) v := by
  rw [linePointDist, avgOver_mix, ← Distribution.avgOver_map (aLinePointDist L) Prod.snd v,
    ← Distribution.avgOver_map (dLinePointDist L) Prod.snd v,
    (aLinePointDist_point_marginal_uniform L).1, (dLinePointDist_point_marginal_uniform L).1]; ring

private theorem opFamilyDistSq_postprocess_some {P : AdmissibleParams} {ε : ℝ} (S : ProjectiveSetting P ε)
    {Sample Answer : Type*} [Fintype Answer] [DecidableEq Answer] (law : Distribution Sample) (p1 p2 : Placement)
    (first : Sample → Measurement Answer (S.ExpandedLocalSpace p1.side))
    (second : Sample → Measurement Answer (S.ExpandedLocalSpace p2.side)) :
    opFamilyDistSq law (fun s a => S.place p1 (((first s).postprocess some).effect a))
      (fun s a => S.place p2 (((second s).postprocess some).effect a)) S.psiHat =
    opFamilyDistSq law (fun s a => S.place p1 ((first s).effect a))
      (fun s a => S.place p2 ((second s).effect a)) S.psiHat := by
  classical
  unfold opFamilyDistSq; congr 1; funext s; rw [Fintype.sum_option]
  simp [Measurement.postprocess, Submeasurement.postprocess, Finset.sum_filter, S.place_zero, applyOperatorToState]

private theorem combined_points_conditioned_line_marginal_defect_le
    (P : AdmissibleParams) (ε δQ : ℝ) (S : ProjectiveSetting P ε)
    (points : CombinedPointsWitness S δQ) (p1 p2 : Placement) (hopp : p1.IsOpposite p2) :
    consistencyDefect (nondegenerateLinePastingDist P.toLdParams)
      (fun q a => S.place p1 ((((points.Q p1.side q.2.2 q.1.2.2).postprocess
        (fun pair => (some pair.2, some pair.1))).postprocess Prod.fst).effect a))
      (fun q a => S.place p2 ((S.lineEvalMeasExp p2.side .Z q.1.1.2 q.1.2.2).effect a)) S.psiHat ≤
      (8 * δQ + 2080 * (ε + deltaLine ε)) / nondegenerateLinePastingMass P.toLdParams ∧
    consistencyDefect (nondegenerateLinePastingDist P.toLdParams)
      (fun q a => S.place p1 ((((points.Q p1.side q.2.2 q.1.2.2).postprocess
        (fun pair => (some pair.2, some pair.1))).postprocess Prod.snd).effect a))
      (fun q a => S.place p2 ((S.lineEvalMeasExp p2.side .X q.1.1.1 q.2.2).effect a)) S.psiHat ≤
      (8 * δQ + 2080 * (ε + deltaLine ε)) / nondegenerateLinePastingMass P.toLdParams := by
  classical
  have hrev : p2.IsOpposite p1 := by cases p1 <;> cases p2 <;> simp_all [Placement.IsOpposite]
  have hprod_pts (v : (Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P) → ℝ) :
      avgOver (Distribution.prod (linePointDist P.toLdParams) (linePointDist P.toLdParams))
        (fun s => v (s.1.2, s.2.2)) = avgOver (uniformDistribution _) v := by
    rw [uniformDistribution_prod, SandwichProduct.avgOver_distribution_prod, SandwichProduct.avgOver_distribution_prod]
    conv_lhs => arg 2; ext s; rw [avgOver_linePointDist_point P.toLdParams (fun pt => v (s.2, pt))]
    exact avgOver_linePointDist_point P.toLdParams fun pt => avgOver (uniformDistribution _) fun o => v (pt, o)
  have hsame (W : PauliKind) : opFamilyDistSq (linePointDist P.toLdParams)
      (fun s a => S.place p2 ((S.lineEvalMeasExp p2.side W s.1 s.2).effect a))
      (fun s a => S.place p2 ((S.pointMeasExpOption p2.side W s.2).effect a)) S.psiHat ≤
      1040 * (ε + deltaLine ε) := by
    have hpt : opFamilyDistSq (linePointDist P.toLdParams)
        (fun s a => S.place p1 ((S.pointMeasExpOption p1.side W s.2).effect a))
        (fun s a => S.place p2 ((S.pointMeasExpOption p2.side W s.2).effect a)) S.psiHat ≤ 172 * ε := by
      unfold ProjectiveSetting.pointMeasExpOption; erw [opFamilyDistSq_postprocess_some]
      unfold opFamilyDistSq
      rw [avgOver_linePointDist_point P.toLdParams (fun pt => ∑ a, ‖applyOperatorToState
        (S.place p1 ((S.pointMeasExp p1.side W pt).effect a) -
          S.place p2 ((S.pointMeasExp p2.side W pt).effect a)) S.psiHat‖ ^ 2)]
      exact exp_point_self_cons_explicit P ε S p1 p2 hopp W
    exact (opFamilyDistSq_le_of_le_of_le _ _ _ _ S.psiHat _ _
      (exp_line_point_cons_explicit' P ε S p2 p1 hrev W) hpt).trans (by
      have := S.eps_nonneg; have : 0 ≤ deltaLine ε := Real.sqrt_nonneg ε; nlinarith)
  have hcond (first : ((LineDesc P.toLdParams × (Fin P.m → PauliScalar P)) ×
        (LineDesc P.toLdParams × (Fin P.m → PauliScalar P))) → Measurement (Option (PauliScalar P)) (S.ExpandedLocalSpace p1.side))
      (second : ((LineDesc P.toLdParams × (Fin P.m → PauliScalar P)) ×
        (LineDesc P.toLdParams × (Fin P.m → PauliScalar P))) → Measurement (Option (PauliScalar P)) (S.ExpandedLocalSpace p2.side))
      (hf : ∀ s, Measurement.IsProjective (first s)) (hs : ∀ s, Measurement.IsProjective (second s))
      (hdist : opFamilyDistSq (Distribution.prod (linePointDist P.toLdParams) (linePointDist P.toLdParams))
        (fun s a => S.place p1 ((first s).effect a)) (fun s a => S.place p2 ((second s).effect a)) S.psiHat ≤
        8 * δQ + 2080 * (ε + deltaLine ε)) :
      consistencyDefect (nondegenerateLinePastingDist P.toLdParams)
        (fun q a => S.place p1 ((first (q.2, q.1.2)).effect a))
        (fun q a => S.place p2 ((second (q.2, q.1.2)).effect a)) S.psiHat ≤
        (8 * δQ + 2080 * (ε + deltaLine ε)) / nondegenerateLinePastingMass P.toLdParams := by
    have h1 : consistencyDefect (nondegenerateLinePastingDist P.toLdParams)
        (fun q a => S.place p1 ((first (q.2, q.1.2)).effect a))
        (fun q a => S.place p2 ((second (q.2, q.1.2)).effect a)) S.psiHat ≤
        consistencyDefect (Distribution.prod (linePointDist P.toLdParams) (linePointDist P.toLdParams))
          (fun s a => S.place p1 ((first s).effect a))
          (fun s a => S.place p2 ((second s).effect a)) S.psiHat / nondegenerateLinePastingMass P.toLdParams := by
      unfold consistencyDefect nondegenerateLinePastingDist; rw [Distribution.avgOver_map]
      exact avgOver_restrict_le_div_mass _ _ _ _ fun s => consistencyDefect_integrand_nonneg S p1 p2 hopp (first s) (second s)
    refine h1.trans (div_le_div_of_nonneg_right ?_ (prod_linePointDist_nondegenerate_mass_pos P.toLdParams).le)
    exact (consistencyDefect_le_opFamilyDistSq_of_projective _
      (fun s => S.placedMeasurement p1 (first s)) (fun s => S.placedMeasurement p2 (second s)) S.psiHat
      (fun s => S.placedMeasurement_isProjective p1 _ (hf s))
      (fun s => S.placedMeasurement_isProjective p2 _ (hs s))).trans hdist
  have hcomp_Z (side : PlayerSide) (x z : Fin P.m → PauliScalar P) :
      ((points.Q side x z).postprocess (fun p => (some p.2, some p.1))).postprocess Prod.fst =
        ((points.Q side x z).postprocess Prod.snd).postprocess some := by
    rw [Measurement.postprocess_comp, Measurement.postprocess_comp]
  have hcomp_X (side : PlayerSide) (x z : Fin P.m → PauliScalar P) :
      ((points.Q side x z).postprocess (fun p => (some p.2, some p.1))).postprocess Prod.snd =
        ((points.Q side x z).postprocess Prod.fst).postprocess some := by
    rw [Measurement.postprocess_comp, Measurement.postprocess_comp]
  have hpostZ (x z b) : ((points.Q p1.side x z).postprocess Prod.snd).effect b = ∑ a, (points.Q p1.side x z).effect (a, b) := by
    change (∑ p ∈ Finset.univ.filter (fun p => p.2 = b), (points.Q p1.side x z).effect p) = _
    simp [Finset.sum_filter, Fintype.sum_prod_type]
  have hpostX (x z a) : ((points.Q p1.side x z).postprocess Prod.fst).effect a = ∑ b, (points.Q p1.side x z).effect (a, b) := by
    change (∑ p ∈ Finset.univ.filter (fun p => p.1 = a), (points.Q p1.side x z).effect p) = _
    simp only [Finset.sum_filter, Fintype.sum_prod_type]; rw [Finset.sum_comm]; simp
  simp_rw [hcomp_Z, hcomp_X]
  constructor
  · have hZ1 : opFamilyDistSq (Distribution.prod (linePointDist P.toLdParams) (linePointDist P.toLdParams))
        (fun s a => S.place p1 ((((points.Q p1.side s.1.2 s.2.2).postprocess Prod.snd).postprocess some).effect a))
        (fun s a => S.place p2 ((S.pointMeasExpOption p2.side .Z s.2.2).effect a)) S.psiHat ≤ 4 * δQ := by
      unfold ProjectiveSetting.pointMeasExpOption; erw [opFamilyDistSq_postprocess_some]
      simp_rw [hpostZ, S.place_finset_sum]; unfold opFamilyDistSq
      rw [hprod_pts (fun xz => ∑ b, ‖applyOperatorToState
        ((∑ a, S.place p1 ((points.Q p1.side xz.1 xz.2).effect (a, b))) -
          S.place p2 ((S.pointMeasExp p2.side .Z xz.2).effect b)) S.psiHat‖ ^ 2)]
      exact points.marginal_Z_distance_le p1 p2 hopp
    have hZ2 : opFamilyDistSq (Distribution.prod (linePointDist P.toLdParams) (linePointDist P.toLdParams))
        (fun s a => S.place p2 ((S.pointMeasExpOption p2.side .Z s.2.2).effect a))
        (fun s a => S.place p2 ((S.lineEvalMeasExp p2.side .Z s.2.1 s.2.2).effect a)) S.psiHat ≤
        1040 * (ε + deltaLine ε) := by
      rw [opFamilyDistSq_symm]; unfold opFamilyDistSq; rw [SandwichProduct.avgOver_distribution_prod]
      erw [avgOver_const_of_isProbability _ (linePointDist_isProbability P.toLdParams)
        (opFamilyDistSq (linePointDist P.toLdParams)
          (fun s a => S.place p2 ((S.lineEvalMeasExp p2.side .Z s.1 s.2).effect a))
          (fun s a => S.place p2 ((S.pointMeasExpOption p2.side .Z s.2).effect a)) S.psiHat)]
      exact hsame .Z
    have h := hcond (fun s => ((points.Q p1.side s.1.2 s.2.2).postprocess Prod.snd).postprocess some)
      (fun s => S.lineEvalMeasExp p2.side .Z s.2.1 s.2.2)
      (fun _ => SandwichProduct.postprocess_isProjective _ (SandwichProduct.postprocess_isProjective _ (points.projective _ _ _) _) _)
      (fun _ => SandwichProduct.postprocess_isProjective _ (S.lineMeasExp_isProjective _ _ _) _)
      ((opFamilyDistSq_le_of_le_of_le _ _ _ _ S.psiHat _ _ hZ1 hZ2).trans_eq (by ring))
    unfold consistencyDefect nondegenerateLinePastingDist at h ⊢; simp only [Distribution.avgOver_map] at h ⊢; exact h
  · have hX1 : opFamilyDistSq (Distribution.prod (linePointDist P.toLdParams) (linePointDist P.toLdParams))
        (fun s a => S.place p1 ((((points.Q p1.side s.1.2 s.2.2).postprocess Prod.fst).postprocess some).effect a))
        (fun s a => S.place p2 ((S.pointMeasExpOption p2.side .X s.1.2).effect a)) S.psiHat ≤ 4 * δQ := by
      unfold ProjectiveSetting.pointMeasExpOption; erw [opFamilyDistSq_postprocess_some]
      simp_rw [hpostX, S.place_finset_sum]; unfold opFamilyDistSq
      rw [hprod_pts (fun xz => ∑ a, ‖applyOperatorToState
        ((∑ b, S.place p1 ((points.Q p1.side xz.1 xz.2).effect (a, b))) -
          S.place p2 ((S.pointMeasExp p2.side .X xz.1).effect a)) S.psiHat‖ ^ 2)]
      exact points.marginal_X_distance_le p1 p2 hopp
    have hX2 : opFamilyDistSq (Distribution.prod (linePointDist P.toLdParams) (linePointDist P.toLdParams))
        (fun s a => S.place p2 ((S.pointMeasExpOption p2.side .X s.1.2).effect a))
        (fun s a => S.place p2 ((S.lineEvalMeasExp p2.side .X s.1.1 s.1.2).effect a)) S.psiHat ≤
        1040 * (ε + deltaLine ε) := by
      rw [opFamilyDistSq_symm]; unfold opFamilyDistSq; rw [SandwichProduct.avgOver_distribution_prod]
      simp_rw [avgOver_const_of_isProbability _ (linePointDist_isProbability P.toLdParams)]
      exact hsame .X
    have h := hcond (fun s => ((points.Q p1.side s.1.2 s.2.2).postprocess Prod.fst).postprocess some)
      (fun s => S.lineEvalMeasExp p2.side .X s.1.1 s.1.2)
      (fun _ => SandwichProduct.postprocess_isProjective _ (SandwichProduct.postprocess_isProjective _ (points.projective _ _ _) _) _)
      (fun _ => SandwichProduct.postprocess_isProjective _ (S.lineMeasExp_isProjective _ _ _) _)
      ((opFamilyDistSq_le_of_le_of_le _ _ _ _ S.psiHat _ _ hX1 hX2).trans_eq (by ring))
    unfold consistencyDefect nondegenerateLinePastingDist at h ⊢; simp only [Distribution.avgOver_map] at h ⊢; exact h

private def bbAbBipartition (params : AdmissibleParams) (left right : Type*) :
    SixReg params left right ≃
      (right × PauliRegister params) ×
        ((left × PauliRegister params) × (PauliRegister params × PauliRegister params)) where
  toFun i := ((i.2.1, i.2.2.1), ((i.1.1, i.2.2.2), (i.1.2.1, i.1.2.2)))
  invFun i := ((i.2.1.1, (i.2.2.1, i.2.2.2)), (i.1.1, (i.1.2, i.2.1.2)))
  left_inv i := by cases i; rfl
  right_inv i := by cases i; rfl

set_option synthInstance.maxSize 400 in
private theorem exists_opposite_bipartition {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (p₁ p₂ : Placement) (hop : p₁.IsOpposite p₂) :
    ∃ e : SixReg P S.toStrategy.ιA S.toStrategy.ιB ≃
        S.ExpandedLocalSpace p₁.side × (S.ExpandedLocalSpace p₂.side × (PauliRegister P × PauliRegister P)),
      (∀ A, reindexOp e (heteroKron A 1) = S.place p₁ A) ∧
      (∀ B, reindexOp e (heteroKron 1 (heteroKron B (1 : Op (PauliRegister P × PauliRegister P)))) = S.place p₂ B) := by
  classical
  cases p₁ <;> cases p₂ <;> try exact False.elim hop
  · exact ⟨ProjectiveSetting.aaBaBipartition P _ _, S.reindexOp_aaBaBipartition_left, S.reindexOp_aaBaBipartition_right⟩
  · exact ⟨baAaBipartition P _ _, S.reindexOp_baAaBipartition_left, S.reindexOp_baAaBipartition_right⟩
  · refine ⟨bbAbBipartition P _ _, fun A => ?_, fun B => ?_⟩
    · ext r c
      change A (r.2.1, r.2.2.1) (c.2.1, c.2.2.1) *
        (1 : Op ((S.toStrategy.ιA × PauliRegister P) × (PauliRegister P × PauliRegister P)))
          ((r.1.1, r.2.2.2), r.1.2) ((c.1.1, c.2.2.2), c.1.2) = _
      simp only [ProjectiveSetting.place, Matrix.one_apply, Prod.ext_iff]; split_ifs <;> simp_all
    · ext r c
      change (1 : Op (S.toStrategy.ιB × PauliRegister P)) (r.2.1, r.2.2.1) (c.2.1, c.2.2.1) *
        (B (r.1.1, r.2.2.2) (c.1.1, c.2.2.2) * (1 : Op (PauliRegister P × PauliRegister P)) r.1.2 c.1.2) = _
      simp only [ProjectiveSetting.place, Matrix.one_apply, Prod.ext_iff]; split_ifs <;> simp_all
  · exact ⟨ProjectiveSetting.abBbBipartition P _ _, S.reindexOp_abBbBipartition_left, S.reindexOp_abBbBipartition_right⟩

set_option synthInstance.maxSize 400 in
private theorem consistencyDefect_bipartition {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (p₁ p₂ : Placement)
    (e : SixReg P S.toStrategy.ιA S.toStrategy.ιB ≃
      S.ExpandedLocalSpace p₁.side × (S.ExpandedLocalSpace p₂.side × (PauliRegister P × PauliRegister P)))
    (h1 : ∀ A, reindexOp e (heteroKron A 1) = S.place p₁ A)
    (h2 : ∀ B, reindexOp e (heteroKron 1 (heteroKron B (1 : Op (PauliRegister P × PauliRegister P)))) = S.place p₂ B)
    {Q A : Type*} [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A] (law : Distribution Q)
    (f : Q → A → Op (S.ExpandedLocalSpace p₁.side)) (g : Q → A → Op (S.ExpandedLocalSpace p₂.side)) :
    consistencyDefect law (fun q a => heteroKron (f q a) 1)
      (fun q a => heteroKron 1 (heteroKron (g q a) (1 : Op (PauliRegister P × PauliRegister P))))
      (reindexState e S.psiHat) =
    consistencyDefect law (fun q a => S.place p₁ (f q a)) (fun q a => S.place p₂ (g q a)) S.psiHat := by
  unfold consistencyDefect; congr 1; funext q
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rfl
  · rw [consistency_term_eq_stateQForm, consistency_term_eq_stateQForm,
      WinImplications.stateQForm_reindexState, WinImplications.reindexOp_mul, h1, h2]

private theorem evaluated_pastedMeasurement_heteroKron_one
    {α₁ α₂ R C U : Type*} [Fintype α₁] [Fintype α₂] [DecidableEq R]
    [Fintype C] [DecidableEq C] [Fintype U] [DecidableEq U]
    (f : α₁ → Op C) (g : α₂ → Op C) (ev : α₁ → α₂ → R) (r : R) :
    (∑ a, ∑ b, if ev a b = r then pastedMeasurement (fun x => heteroKron (f x) (1 : Op U))
      (fun x => heteroKron (g x) (1 : Op U)) a b else 0) =
    heteroKron (∑ a, ∑ b, if ev a b = r then pastedMeasurement f g a b else 0) (1 : Op U) := by
  simp only [pastedMeasurement, heteroKron_mul, mul_one]
  ext row col; simp [heteroKron, Matrix.kronecker, Matrix.sum_apply, Matrix.ite_apply, Finset.sum_mul, ite_mul]

private theorem postprocess_pair_swap_effect {α β γ C : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype C] [DecidableEq C]
    (M : Quantum.Measurement α C) (ev : α → β × γ) (out : γ × β) :
    (M.postprocess (fun a => (ev a).swap)).effect out = (M.postprocess ev).effect out.swap := by
  simp only [Quantum.Measurement.postprocess_effect]; congr 1; ext a; simp [Prod.ext_iff, and_comm]

private theorem consistencyDefect_le_nondegenerate_add_mass {P : AdmissibleParams} {ε : ℝ}
    {Outcome : Type*} [Fintype Outcome] [DecidableEq Outcome]
    (S : ProjectiveSetting P ε) (p₁ p₂ : Placement) (hop : p₁.IsOpposite p₂)
    (first : ((LineDesc P.toLdParams × (Fin P.m → PauliScalar P)) ×
      (LineDesc P.toLdParams × (Fin P.m → PauliScalar P))) → Measurement Outcome (S.ExpandedLocalSpace p₁.side))
    (second : ((LineDesc P.toLdParams × (Fin P.m → PauliScalar P)) ×
      (LineDesc P.toLdParams × (Fin P.m → PauliScalar P))) → Measurement Outcome (S.ExpandedLocalSpace p₂.side)) :
    consistencyDefect (Distribution.prod (linePointDist P.toLdParams) (linePointDist P.toLdParams))
      (fun s o => S.place p₁ ((first s).effect o)) (fun s o => S.place p₂ ((second s).effect o)) S.psiHat ≤
      nondegenerateLinePastingMass P.toLdParams *
        consistencyDefect (nondegenerateLinePastingDist P.toLdParams)
          (fun q o => S.place p₁ ((first (q.2, q.1.2)).effect o))
          (fun q o => S.place p₂ ((second (q.2, q.1.2)).effect o)) S.psiHat +
        1 / (2 * Fintype.card (ScalarQ P.toLdParams)) := by
  classical
  unfold consistencyDefect nondegenerateLinePastingDist nondegenerateLinePastingMass
  rw [Distribution.avgOver_map]
  let val := fun s => ∑ a : Outcome, ∑ b : Outcome, if a = b then 0 else
    (inner ℂ S.psiHat ((EuclideanSpace.equiv (SixReg P S.toStrategy.ιA S.toStrategy.ιB) ℂ).symm
      ((S.place p₁ ((first s).effect a) * S.place p₂ ((second s).effect b)).mulVec S.psiHat))).re
  have h := avgOver_le_restrict_add_discarded_mass _ (fun s => s.1.1.direction ≠ 0)
    (prod_linePointDist_nondegenerate_mass_pos P.toLdParams) val
    (fun s => consistencyDefect_integrand_le_one S p₁ p₂ hop (first s) (second s))
  refine h.trans (add_le_add_right ?_ _)
  rw [Distribution.sum_filter_weight_eq_avgOver]
  simpa only [ne_eq, not_not] using prod_linePointDist_zero_X_direction_mass_le P.toLdParams

set_option synthInstance.maxSize 400 in
set_option maxHeartbeats 800000 in
private theorem combined_line_restored_defect_le_explicit
    (P : AdmissibleParams) (ε δQ : ℝ) (S : ProjectiveSetting P ε)
    (points : CombinedPointsWitness S δQ) (p₁ p₂ : Placement) (hop : p₁.IsOpposite p₂) :
    consistencyDefect (Distribution.prod (linePointDist P.toLdParams) (linePointDist P.toLdParams))
      (fun s o => S.place p₁ (((points.Q p₁.side s.1.2 s.2.2).postprocess fun p => (some p.1, some p.2)).effect o))
      (fun s o => S.place p₂ (((S.combinedLineMeasurement p₂.side s.1.1 s.2.1).postprocess
        fun fs => (evalOpt s.1.1 s.1.2 fs.1, evalOpt s.2.1 s.2.2 fs.2)).effect o)) S.psiHat ≤
      nondegenerateLinePastingMass P.toLdParams *
        heterogeneousPastingError ((P.m * P.d : ℕ) / (Fintype.card (ScalarQ P.toLdParams) : ℝ))
          ((8 * δQ + 2080 * (ε + deltaLine ε)) / nondegenerateLinePastingMass P.toLdParams) +
        1 / (2 * Fintype.card (ScalarQ P.toLdParams)) := by
  classical
  obtain ⟨e, h1, h2⟩ := exists_opposite_bipartition S p₁ p₂ hop
  have hpoint : 0 ≤ δQ := (opFamilyDistSq_nonneg _ _ _ _).trans (points.self_consistent p₁ p₂ hop)
  have hmass_pos := prod_linePointDist_nondegenerate_mass_pos P.toLdParams
  have herror : 0 ≤ (8 * δQ + 2080 * (ε + deltaLine ε)) / nondegenerateLinePastingMass P.toLdParams :=
    div_nonneg (by have := S.eps_nonneg; have : 0 ≤ deltaLine ε := Real.sqrt_nonneg ε; linarith) hmass_pos.le
  have hbound := pasting_error_heterogeneous_explicit
    (nondegenerateLinePastingDist P.toLdParams)
    (fun (poly : DegPoly P.toLdParams (P.m * P.d)) s => evalOpt s.1 s.2 poly)
    (fun (poly : DegPoly P.toLdParams (P.m * P.d)) s => evalOpt s.1 s.2 poly)
    (fun pair => leftPlacedMeasurement (ιB := PauliRegister P × PauliRegister P) (S.lineMeasExp p₂.side .Z pair.2))
    (fun pair => leftPlacedMeasurement (ιB := PauliRegister P × PauliRegister P) (S.lineMeasExp p₂.side .X pair.1))
    (fun q => (points.Q p₁.side q.2.2 q.1.2.2).postprocess fun p => (some p.2, some p.1))
    (reindexState e S.psiHat)
    ((P.m * P.d : ℕ) / (Fintype.card (ScalarQ P.toLdParams) : ℝ))
    ((8 * δQ + 2080 * (ε + deltaLine ε)) / nondegenerateLinePastingMass P.toLdParams)
    ((Distribution.restrict_isProbability _ _ hmass_pos).map _)
    (by rw [reindexState_norm_eq, S.psiHat_norm]) (by positivity) herror
    (fun pair => MIPStarRE.QPBT.Measurement.isProjective_leftPlacement _ (S.lineMeasExp_isProjective p₂.side .X pair.1))
    (fun _ => SandwichProduct.postprocess_isProjective _ (points.projective _ _ _) _)
    (nondegenerateLinePastingDist_collision_bound P (P.m * P.d))
  simp_rw [leftPlacedMeasurement_postprocess_effect] at hbound
  simp only [leftPlacedMeasurement, Quantum.Measurement.ofSumEqOne] at hbound
  simp_rw [evaluated_pastedMeasurement_heteroKron_one, consistencyDefect_bipartition S p₁ p₂ e h1 h2] at hbound
  have hmarg := combined_points_conditioned_line_marginal_defect_le P ε δQ S points p₁ p₂ hop
  have hev_pasted (lX lZ : LineDesc P.toLdParams) (x z : Fin P.m → PauliScalar P) (o) :
      ((S.combinedLineMeasurement p₂.side lX lZ).postprocess
        fun fs => (evalOpt lZ z fs.2, evalOpt lX x fs.1)).effect o =
      ∑ fZ, ∑ fX, if (evalOpt lZ z fZ, evalOpt lX x fX) = o then
        pastedMeasurement (S.lineMeasExp p₂.side .Z lZ).effect (S.lineMeasExp p₂.side .X lX).effect fZ fX else 0 := by
    rw [Quantum.Measurement.postprocess_effect, Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hcond_zx : consistencyDefect (nondegenerateLinePastingDist P.toLdParams)
      (fun q o => S.place p₁ (((points.Q p₁.side q.2.2 q.1.2.2).postprocess fun p => (some p.2, some p.1)).effect o))
      (fun q o => S.place p₂ (((S.combinedLineMeasurement p₂.side q.1.1.1 q.1.1.2).postprocess
        fun fs => (evalOpt q.1.1.2 q.1.2.2 fs.2, evalOpt q.1.1.1 q.2.2 fs.1)).effect o)) S.psiHat ≤
      heterogeneousPastingError ((P.m * P.d : ℕ) / (Fintype.card (ScalarQ P.toLdParams) : ℝ))
        ((8 * δQ + 2080 * (ε + deltaLine ε)) / nondegenerateLinePastingMass P.toLdParams) := by
    unfold consistencyDefect nondegenerateLinePastingDist at hbound hmarg ⊢
    simp only [Distribution.avgOver_map, ProjectiveSetting.lineEvalMeasExp] at hbound hmarg ⊢
    have hres := hbound hmarg.1 hmarg.2
    simp_rw [hev_pasted]; unfold heterogeneousPastingError; convert hres using 1
  have hswapP (side : PlayerSide) (x z : Fin P.m → PauliScalar P) (o : Option (PauliScalar P) × Option (PauliScalar P)) :
      ((points.Q side x z).postprocess fun p => (some p.2, some p.1)).effect o =
        ((points.Q side x z).postprocess fun p => (some p.1, some p.2)).effect o.swap :=
    postprocess_pair_swap_effect (points.Q side x z) (fun p => (some p.1, some p.2)) o
  have hswapL (side : PlayerSide) (lX lZ : LineDesc P.toLdParams) (x z : Fin P.m → PauliScalar P)
      (o : Option (PauliScalar P) × Option (PauliScalar P)) :
      ((S.combinedLineMeasurement side lX lZ).postprocess fun fs => (evalOpt lZ z fs.2, evalOpt lX x fs.1)).effect o =
        ((S.combinedLineMeasurement side lX lZ).postprocess fun fs => (evalOpt lX x fs.1, evalOpt lZ z fs.2)).effect o.swap :=
    postprocess_pair_swap_effect (S.combinedLineMeasurement side lX lZ) (fun fs => (evalOpt lX x fs.1, evalOpt lZ z fs.2)) o
  simp_rw [hswapP, hswapL] at hcond_zx
  have hnat := (consistencyDefect_outcome_equiv (nondegenerateLinePastingDist P.toLdParams)
    (Equiv.prodComm (Option (PauliScalar P)) (Option (PauliScalar P)))
    (fun q o => S.place p₁ (((points.Q p₁.side q.2.2 q.1.2.2).postprocess fun p => (some p.1, some p.2)).effect o))
    (fun q o => S.place p₂ (((S.combinedLineMeasurement p₂.side q.1.1.1 q.1.1.2).postprocess
      fun fs => (evalOpt q.1.1.1 q.2.2 fs.1, evalOpt q.1.1.2 q.1.2.2 fs.2)).effect o)) S.psiHat).symm.trans_le hcond_zx
  refine (consistencyDefect_le_nondegenerate_add_mass S p₁ p₂ hop
    (fun s => (points.Q p₁.side s.1.2 s.2.2).postprocess fun p => (some p.1, some p.2))
    (fun s => (S.combinedLineMeasurement p₂.side s.1.1 s.2.1).postprocess
      fun fs => (evalOpt s.1.1 s.1.2 fs.1, evalOpt s.2.1 s.2.2 fs.2))).trans ?_
  unfold consistencyDefect nondegenerateLinePastingDist at hnat ⊢
  simp only [Distribution.avgOver_map] at hnat ⊢
  exact add_le_add (mul_le_mul_of_nonneg_left hnat hmass_pos.le) le_rfl

theorem combined_line_measurement_consistency (deltaQ : ℝ → ℝ) (hdeltaQ : IsPolyErr deltaQ) :
    ∃ deltaP : ℝ → ℝ → ℝ, IsPolyErr₂ deltaP ∧
      ∀ (P : AdmissibleParams) (ε : ℝ) (S : ProjectiveSetting P ε)
        (points : CombinedPointsWitness S (deltaQ ε)) (p1 p2 : Placement), p1.IsOpposite p2 →
        consistencyDefect (Distribution.prod (linePointDist P.toLdParams) (linePointDist P.toLdParams))
          (fun sample answer => S.place p1
            (((S.combinedLineMeasurement p1.side sample.1.1 sample.2.1).postprocess
              fun fs => (evalOpt sample.1.1 sample.1.2 fs.1, evalOpt sample.2.1 sample.2.2 fs.2)).effect answer))
          (fun sample answer => S.place p2
            (((points.Q p2.side sample.1.2 sample.2.2).postprocess fun ab => (some ab.1, some ab.2)).effect answer))
          S.psiHat ≤ deltaP ε (((P.m * P.d : ℕ) : ℝ) / (P.q : ℝ)) := by
  classical
  obtain ⟨lineError, hlineError, hscalar⟩ := exists_conditioned_polynomial_bound deltaQ hdeltaQ 2080 (by norm_num)
    heterogeneousPastingError heterogeneous_pasting_error_is_poly_err₂
  refine ⟨lineError, hlineError, fun P ε S points p1 p2 hop => ?_⟩
  have hrev : p2.IsOpposite p1 := by cases p1 <;> cases p2 <;> trivial
  have hsymm : consistencyDefect (Distribution.prod (linePointDist P.toLdParams) (linePointDist P.toLdParams))
      (fun s a => S.place p1 (((S.combinedLineMeasurement p1.side s.1.1 s.2.1).postprocess
        fun fs => (evalOpt s.1.1 s.1.2 fs.1, evalOpt s.2.1 s.2.2 fs.2)).effect a))
      (fun s a => S.place p2 (((points.Q p2.side s.1.2 s.2.2).postprocess fun ab => (some ab.1, some ab.2)).effect a)) S.psiHat =
      consistencyDefect (Distribution.prod (linePointDist P.toLdParams) (linePointDist P.toLdParams))
      (fun s a => S.place p2 (((points.Q p2.side s.1.2 s.2.2).postprocess fun ab => (some ab.1, some ab.2)).effect a))
      (fun s a => S.place p1 (((S.combinedLineMeasurement p1.side s.1.1 s.2.1).postprocess
        fun fs => (evalOpt s.1.1 s.1.2 fs.1, evalOpt s.2.1 s.2.2 fs.2)).effect a)) S.psiHat := by
    unfold consistencyDefect; congr 1; funext s; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [S.place_comm p1 p2 hop]; simp only [eq_comm]
  rw [hsymm]
  have hbound := combined_line_restored_defect_le_explicit P ε (deltaQ ε) S points p2 p1 hrev
  have hcard : Fintype.card (ScalarQ P.toLdParams) = P.q := @FieldModel.card P.q P.model.toFieldModel
  rw [hcard] at hbound
  have hq : (0 : ℝ) < P.q := by rw [← hcard]; exact_mod_cast Fintype.card_pos (α := ScalarQ P.toLdParams)
  have hmd : (1 : ℝ) ≤ (P.m * P.d : ℕ) := by exact_mod_cast (by simpa using Nat.mul_le_mul P.one_le_m P.hd : 1 ≤ P.m * P.d)
  have hdiscard : 1 / (2 * (P.q : ℝ)) ≤ (P.m * P.d : ℕ) / (P.q : ℝ) :=
    (one_div_le_one_div_of_le hq (by linarith)).trans (div_le_div_of_nonneg_right hmd hq.le)
  have hunit : consistencyDefect (Distribution.prod (linePointDist P.toLdParams) (linePointDist P.toLdParams))
      (fun s a => S.place p2 (((points.Q p2.side s.1.2 s.2.2).postprocess fun ab => (some ab.1, some ab.2)).effect a))
      (fun s a => S.place p1 (((S.combinedLineMeasurement p1.side s.1.1 s.2.1).postprocess
        fun fs => (evalOpt s.1.1 s.1.2 fs.1, evalOpt s.2.1 s.2.2 fs.2)).effect a)) S.psiHat ≤ 1 :=
    (avgOver_mono _ _ _ fun _ => consistencyDefect_integrand_le_one S p2 p1 hrev _ _).trans_eq
      (avgOver_const_of_isProbability _ (Distribution.prod_isProbability _ _
        (linePointDist_isProbability P.toLdParams) (linePointDist_isProbability P.toLdParams)) 1)
  exact (le_min hunit (hbound.trans (add_le_add le_rfl hdiscard))).trans
    (hscalar ε _ _ S.eps_nonneg (by positivity)
      (nondegenerateLinePastingMass_bounds P.toLdParams).1 (nondegenerateLinePastingMass_bounds P.toLdParams).2)

end

end MIPStarRE.QPBT
