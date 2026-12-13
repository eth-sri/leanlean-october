module

public import QPBT.Combining.Points.Placement
public import QPBT.Combining.Witnesses
public import QPBT.ExplicitConstants
public import QPBT.Games.DistanceTheorems
public import QPBT.Test.MagicSquareTheorems.Rigidity.GroundSlice

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum DistanceCalculus MIPStarRE.LDT.Preliminaries

noncomputable section

abbrev PointPair (P : AdmissibleParams) :=
  (Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P)

/-! ## Parseval transfer and field-valued commutation -/

theorem averageOperatorOverDistribution_uniform_eq_inv_card_smul_sum
    {α ι : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype ι] [DecidableEq ι]
    (f : α → Op ι) :
    averageOperatorOverDistribution (uniformDistribution α) f =
      (Fintype.card α : ℂ)⁻¹ • ∑ a, f a := by
  ext i j
  simp only [averageOperatorOverDistribution, uniformDistribution, Distribution.uniformOnFinset,
    Finset.mem_univ, if_true, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
    Finset.card_univ, one_div, Complex.ofReal_inv, Complex.ofReal_natCast, Finset.mul_sum]

private theorem sum_norm_sum_smul_sq_of_orthogonal {I J E : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : J → I → ℂ) (N : ℝ)
    (horth : ∀ i i', ∑ j, (starRingEnd ℂ) (c j i) * c j i' = if i = i' then (N : ℂ) else 0)
    (v : I → E) : ∑ j, ‖∑ i, c j i • v i‖ ^ 2 = N * ∑ i, ‖v i‖ ^ 2 := by
  have hnorm (x : E) : ‖x‖ ^ 2 = (inner ℂ x x).re := by
    simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
  have hj (j) : ‖∑ i, c j i • v i‖ ^ 2 =
      (∑ i, ∑ i', ((starRingEnd ℂ) (c j i) * c j i') * inner ℂ (v i) (v i')).re := by
    rw [hnorm, sum_inner]; simp only [inner_sum, inner_smul_left, inner_smul_right]
    congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  have hsum : ∑ j, ∑ i, ∑ i', ((starRingEnd ℂ) (c j i) * c j i') * inner ℂ (v i) (v i') =
      ∑ i, (N : ℂ) * inner ℂ (v i) (v i) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    calc _ = ∑ i', (∑ j, (starRingEnd ℂ) (c j i) * c j i') * inner ℂ (v i) (v i') :=
          Finset.sum_congr rfl fun i' _ => by rw [Finset.sum_mul]
      _ = ∑ i', (if i = i' then (N : ℂ) else 0) * inner ℂ (v i) (v i') :=
          Finset.sum_congr rfl fun i' _ => by rw [horth]
      _ = _ := by simp [ite_mul]
  calc ∑ j, ‖∑ i, c j i • v i‖ ^ 2
      = (∑ j, ∑ i, ∑ i', ((starRingEnd ℂ) (c j i) * c j i') * inner ℂ (v i) (v i')).re := by
        rw [Complex.re_sum]; exact Finset.sum_congr rfl fun j _ => hj j
    _ = (∑ i, (N : ℂ) * inner ℂ (v i) (v i)).re := by rw [hsum]
    _ = _ := by
        rw [Complex.re_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Complex.re_ofReal_mul, ← hnorm]

private theorem sum_fixedCharacter_mul_fixedCharacter {P : AdmissibleParams} (r r' : PauliScalar P) :
    ∑ a : PauliScalar P, phaseSign (fixedBinTrace P.model (a * r)) *
      phaseSign (fixedBinTrace P.model (a * r')) =
      if r = r' then (Fintype.card (PauliScalar P) : ℂ) else 0 := by
  have hterm (a : PauliScalar P) : phaseSign (fixedBinTrace P.model (a * r)) *
      phaseSign (fixedBinTrace P.model (a * r')) =
      phaseSign (fixedBinTrace P.model (a * (r' - r))) := by
    have hneg : phaseSign (fixedBinTrace P.model (-(a * r))) = phaseSign (fixedBinTrace P.model (a * r)) := by
      rw [fixedBinTrace, map_neg]; exact congrArg phaseSign (ZMod.neg_eq_self_mod_two _)
    rw [← hneg, phaseSign_eq_ffChar, phaseSign_eq_ffChar, phaseSign_eq_ffChar,
      ← (ZMod.stdAddChar (N := 2)).map_add_eq_mul, fixedBinTrace, ← map_add]
    congr 3; ring
  have hsum (c : PauliScalar P) : ∑ a : PauliScalar P, phaseSign (fixedBinTrace P.model (a * c)) =
      if c = 0 then (Fintype.card (PauliScalar P) : ℂ) else 0 := by
    have h : (𝔼 a : PauliScalar P, phaseSign (fixedBinTrace P.model (a * c))) = if c = 0 then (1 : ℂ) else 0 := by
      simpa only [fixedBinTrace, phaseSign_eq_ffChar, ffChar_apply] using
        fourier_fact_scalar (p := 2) (F := PauliScalar P) c
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at h
    rw [h]; split_ifs <;> simp
  simp_rw [hterm, hsum]
  by_cases h : r = r'
  · simp [h]
  · rw [if_neg h, if_neg fun h' => h (sub_eq_zero.mp h').symm]

namespace ProjectiveSetting

variable {P : AdmissibleParams} {ε : ℝ}

theorem exp_point_comm_explicit :
    ∀ (P : AdmissibleParams) (ε : ℝ) (S : ProjectiveSetting P ε) (p : Placement),
      opFamilyDistSq (uniformDistribution (PointPair P))
        (fun xz (ab : PauliScalar P × PauliScalar P) => S.place p
          ((S.pointMeasExp p.side .X xz.1).effect ab.1 * (S.pointMeasExp p.side .Z xz.2).effect ab.2))
        (fun xz ab => S.place p
          ((S.pointMeasExp p.side .Z xz.2).effect ab.2 * (S.pointMeasExp p.side .X xz.1).effect ab.1))
        S.psiHat ≤ pauliBaselineTwistedConstant * Real.sqrt ε := by
  intro P ε S p
  have hε : 0 ≤ ε := by linarith [WinImplications.strategy_value_le_one S.toStrategy, S.win]
  have hpt_comm (x z : Fin P.m → PauliScalar P) :
      ∑ ab : PauliScalar P × PauliScalar P,
        ‖applyOperatorToState (S.place p ((S.pointMeasExp p.side .X x).effect ab.1 *
          (S.pointMeasExp p.side .Z z).effect ab.2) -
          S.place p ((S.pointMeasExp p.side .Z z).effect ab.2 *
            (S.pointMeasExp p.side .X x).effect ab.1)) S.psiHat‖ ^ 2 =
      avgOver (uniformDistribution (PauliScalar P × PauliScalar P)) (fun rs =>
        ‖applyOperatorToState (S.placeStrategySide p.side (S.twistedCommutator p.side (x, z, rs.1, rs.2)))
          S.toStrategy.ψ‖ ^ 2) := by
    let v (rs : PauliScalar P × PauliScalar P) :=
      applyOperatorToState (S.place p (S.expObs p.side .X rs.1 x * S.expObs p.side .Z rs.2 z -
        S.expObs p.side .Z rs.2 z * S.expObs p.side .X rs.1 x)) S.psiHat
    let c : ℂ := (Fintype.card (PauliScalar P) : ℂ)⁻¹
    have hexp (a b : PauliScalar P) : S.expPointOp p.side .X x a * S.expPointOp p.side .Z z b -
        S.expPointOp p.side .Z z b * S.expPointOp p.side .X x a =
        (c * c) • ∑ rs : PauliScalar P × PauliScalar P,
          (phaseSign (fixedBinTrace P.model (a * rs.1)) * phaseSign (fixedBinTrace P.model (b * rs.2))) •
            (S.expObs p.side .X rs.1 x * S.expObs p.side .Z rs.2 z -
              S.expObs p.side .Z rs.2 z * S.expObs p.side .X rs.1 x) := by
      have h1 (W : PauliKind) (u : Fin P.m → PauliScalar P) (t : PauliScalar P) :
          S.expPointOp p.side W u t = c • ∑ r, phaseSign (fixedBinTrace P.model (t * r)) • S.expObs p.side W r u :=
        averageOperatorOverDistribution_uniform_eq_inv_card_smul_sum _
      rw [h1 .X x a, h1 .Z z b, smul_mul_smul_comm, smul_mul_smul_comm, Finset.sum_mul_sum, Finset.sum_mul_sum,
        ← smul_sub, Fintype.sum_prod_type]
      congr 1; rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun s r => (phaseSign (fixedBinTrace P.model (b * s)) • S.expObs p.side .Z s z) *
          (phaseSign (fixedBinTrace P.model (a * r)) • S.expObs p.side .X r x)), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (phaseSign (fixedBinTrace P.model (b * s))), smul_sub]
    have horth (rs rs' : PauliScalar P × PauliScalar P) :
        ∑ ab : PauliScalar P × PauliScalar P,
          (starRingEnd ℂ) (phaseSign (fixedBinTrace P.model (ab.1 * rs.1)) * phaseSign (fixedBinTrace P.model (ab.2 * rs.2))) *
          (phaseSign (fixedBinTrace P.model (ab.1 * rs'.1)) * phaseSign (fixedBinTrace P.model (ab.2 * rs'.2))) =
        if rs = rs' then (((Fintype.card (PauliScalar P) : ℝ) ^ 2 : ℝ) : ℂ) else 0 := by
      have hstar (t : ZMod 2) : (starRingEnd ℂ) (phaseSign t) = phaseSign t := by
        rw [← Complex.star_def]; exact star_phaseSign t
      simp_rw [map_mul, hstar]; rw [Fintype.sum_prod_type]
      have hf : ∑ a : PauliScalar P, ∑ b : PauliScalar P,
          phaseSign (fixedBinTrace P.model (a * rs.1)) * phaseSign (fixedBinTrace P.model (b * rs.2)) *
            (phaseSign (fixedBinTrace P.model (a * rs'.1)) * phaseSign (fixedBinTrace P.model (b * rs'.2))) =
          (∑ a : PauliScalar P, phaseSign (fixedBinTrace P.model (a * rs.1)) * phaseSign (fixedBinTrace P.model (a * rs'.1))) *
            (∑ b : PauliScalar P, phaseSign (fixedBinTrace P.model (b * rs.2)) * phaseSign (fixedBinTrace P.model (b * rs'.2))) := by
        rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hf, sum_fixedCharacter_mul_fixedCharacter, sum_fixedCharacter_mul_fixedCharacter]
      by_cases h1 : rs.1 = rs'.1 <;> by_cases h2 : rs.2 = rs'.2
      · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h1 h2)]; push_cast; ring
      · rw [if_pos h1, if_neg h2, if_neg fun h => h2 (congrArg Prod.snd h)]; simp
      · rw [if_neg h1, if_pos h2, if_neg fun h => h1 (congrArg Prod.fst h)]; simp
      · rw [if_neg h1, if_neg h2, if_neg fun h => h1 (congrArg Prod.fst h)]; simp
    have hparseval := sum_norm_sum_smul_sq_of_orthogonal
      (fun (ab rs : PauliScalar P × PauliScalar P) =>
        phaseSign (fixedBinTrace P.model (ab.1 * rs.1)) * phaseSign (fixedBinTrace P.model (ab.2 * rs.2)))
      ((Fintype.card (PauliScalar P) : ℝ) ^ 2) horth v
    have hcnorm : ‖c * c‖ = ((Fintype.card (PauliScalar P) : ℝ) ^ 2)⁻¹ := by
      simp only [c, norm_mul, norm_inv, Complex.norm_natCast, sq, mul_inv]
    have hq : (0 : ℝ) < (Fintype.card (PauliScalar P) : ℝ) := by exact_mod_cast Fintype.card_pos
    calc _ = ∑ ab : PauliScalar P × PauliScalar P, ‖c * c‖ ^ 2 *
            ‖∑ rs : PauliScalar P × PauliScalar P,
              (phaseSign (fixedBinTrace P.model (ab.1 * rs.1)) * phaseSign (fixedBinTrace P.model (ab.2 * rs.2))) • v rs‖ ^ 2 := by
          refine Finset.sum_congr rfl fun ab _ => ?_
          rw [← place_sub]
          change ‖applyOperatorToState (S.place p (S.expPointOp p.side .X x ab.1 * S.expPointOp p.side .Z z ab.2 -
            S.expPointOp p.side .Z z ab.2 * S.expPointOp p.side .X x ab.1)) S.psiHat‖ ^ 2 = _
          rw [hexp, place_smul, place_finsetSum, WinImplications.applyOperatorToState_smul_op,
            MagicSquareRigidity.applyOperatorToState_finset_sum, norm_smul, mul_pow]
          exact congrArg (fun u => ‖c * c‖ ^ 2 * ‖u‖ ^ 2)
            (Finset.sum_congr rfl fun rs _ => by rw [place_smul, WinImplications.applyOperatorToState_smul_op])
      _ = ‖c * c‖ ^ 2 * ((Fintype.card (PauliScalar P) : ℝ) ^ 2 * ∑ rs, ‖v rs‖ ^ 2) := by
          rw [← Finset.mul_sum, hparseval]
      _ = avgOver (uniformDistribution (PauliScalar P × PauliScalar P)) (fun rs => ‖v rs‖ ^ 2) := by
          rw [avgOver_uniform_eq_inv_card_mul_sum, Fintype.card_prod, hcnorm]; push_cast; field_simp
      _ = _ := avgOver_congr _ _ _ fun rs => by
          dsimp only [v]; rw [expObs_commutator S p.side (x, z, rs.1, rs.2),
            norm_place_heteroKron_psiHat S p _ _ (tauX_mul_tauZ_isometry P (x, z, rs.1, rs.2))]
  have hfam : opFamilyDistSq (uniformDistribution (PointPair P))
      (fun xz (ab : PauliScalar P × PauliScalar P) => S.place p
        ((S.pointMeasExp p.side .X xz.1).effect ab.1 * (S.pointMeasExp p.side .Z xz.2).effect ab.2))
      (fun xz ab => S.place p
        ((S.pointMeasExp p.side .Z xz.2).effect ab.2 * (S.pointMeasExp p.side .X xz.1).effect ab.1)) S.psiHat =
      avgOver (uniformDistribution (PauliTuple P)) (fun ω =>
        ‖applyOperatorToState (S.placeStrategySide p.side (S.twistedCommutator p.side ω)) S.toStrategy.ψ‖ ^ 2) := by
    calc opFamilyDistSq (uniformDistribution (PointPair P))
          (fun xz (ab : PauliScalar P × PauliScalar P) => S.place p
            ((S.pointMeasExp p.side .X xz.1).effect ab.1 * (S.pointMeasExp p.side .Z xz.2).effect ab.2))
          (fun xz ab => S.place p
            ((S.pointMeasExp p.side .Z xz.2).effect ab.2 * (S.pointMeasExp p.side .X xz.1).effect ab.1)) S.psiHat
        = avgOver (uniformDistribution (PointPair P)) (fun xz =>
            avgOver (uniformDistribution (PauliScalar P × PauliScalar P)) (fun rs =>
              ‖applyOperatorToState (S.placeStrategySide p.side
                (S.twistedCommutator p.side (xz.1, xz.2, rs.1, rs.2))) S.toStrategy.ψ‖ ^ 2)) :=
          avgOver_congr _ _ _ fun xz => hpt_comm xz.1 xz.2
      _ = avgOver (uniformDistribution (PointPair P × (PauliScalar P × PauliScalar P))) (fun ω =>
            ‖applyOperatorToState (S.placeStrategySide p.side
              (S.twistedCommutator p.side (ω.1.1, ω.1.2, ω.2.1, ω.2.2))) S.toStrategy.ψ‖ ^ 2) :=
          (avgOver_uniform_prod _).symm
      _ = _ := by
          rw [avgOver_uniform_equiv (Equiv.prodAssoc (Fin P.m → PauliScalar P) (Fin P.m → PauliScalar P) (PauliScalar P × PauliScalar P))]
          rfl
  rw [hfam]
  have h := twisted_commutator_avg_le_explicit P ε S p.side hε
  rw [pauli_edge_card] at h
  convert h using 1 <;> simp only [pauliBaselineTwistedConstant, pauliBaselineCommutatorConstant, Nat.cast_ofNat] <;> ring

/-! ## Sandwich POVM, consistency, and orthonormalization -/

def sandwichPoint (S : ProjectiveSetting P ε) (side : PlayerSide) (x z : Fin P.m → PauliScalar P) :
    Measurement (PauliScalar P × PauliScalar P) (S.ExpandedLocalSpace side) :=
  Measurement.ofSumEqOne
    (fun ab => (S.pointMeasExp side .Z z).effect ab.2 * (S.pointMeasExp side .X x).effect ab.1 *
      (S.pointMeasExp side .Z z).effect ab.2)
    (fun ab => by
      have hX := S.pointMeasExp_isProjective side .X x ab.1
      have hZ := S.pointMeasExp_isProjective side .Z z ab.2
      rw [show (S.pointMeasExp side .Z z).effect ab.2 * (S.pointMeasExp side .X x).effect ab.1 *
          (S.pointMeasExp side .Z z).effect ab.2 =
          ((S.pointMeasExp side .X x).effect ab.1 * (S.pointMeasExp side .Z z).effect ab.2)ᴴ *
          ((S.pointMeasExp side .X x).effect ab.1 * (S.pointMeasExp side .Z z).effect ab.2) by
        rw [Matrix.conjTranspose_mul, hX.isSelfAdjoint.isHermitian.eq, hZ.isSelfAdjoint.isHermitian.eq,
          Matrix.mul_assoc _ _ ((S.pointMeasExp side .X x).effect ab.1 * (S.pointMeasExp side .Z z).effect ab.2),
          ← Matrix.mul_assoc ((S.pointMeasExp side .X x).effect ab.1), hX.isIdempotentElem.eq, ← Matrix.mul_assoc]]
      exact Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self _))
    (by
      rw [Fintype.sum_prod_type_right]
      calc _ = ∑ b, (S.pointMeasExp side .Z z).effect b * (∑ a, (S.pointMeasExp side .X x).effect a) *
              (S.pointMeasExp side .Z z).effect b :=
            Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum, Finset.sum_mul]
        _ = 1 := by
            simp_rw [(S.pointMeasExp side .X x).sum_eq_one, mul_one,
              fun b => (S.pointMeasExp_isProjective side .Z z b).isIdempotentElem.eq]
            exact (S.pointMeasExp side .Z z).sum_eq_one)

@[simp] theorem sandwichPoint_effect (S : ProjectiveSetting P ε) (side : PlayerSide)
    (x z : Fin P.m → PauliScalar P) (ab : PauliScalar P × PauliScalar P) :
    (S.sandwichPoint side x z).effect ab = (S.pointMeasExp side .Z z).effect ab.2 *
      (S.pointMeasExp side .X x).effect ab.1 * (S.pointMeasExp side .Z z).effect ab.2 := rfl

theorem sandwich_point_ordered_dist_le_explicit :
    ∀ (P : AdmissibleParams) (ε : ℝ) (S : ProjectiveSetting P ε) (p : Placement),
      opFamilyDistSq (uniformDistribution (PointPair P))
        (fun xz (ab : PauliScalar P × PauliScalar P) => S.place p ((S.sandwichPoint p.side xz.1 xz.2).effect ab))
        (fun xz ab => S.place p ((S.pointMeasExp p.side .Z xz.2).effect ab.2 * (S.pointMeasExp p.side .X xz.1).effect ab.1))
        S.psiHat ≤ pauliBaselineTwistedConstant * Real.sqrt ε := by
  intro P ε S p
  refine le_trans ?_ (exp_point_comm_explicit P ε S p)
  refine avgOver_mono _ _ _ fun xz => Finset.sum_le_sum fun ab _ => ?_
  have hsub : (S.sandwichPoint p.side xz.1 xz.2).effect ab -
      (S.pointMeasExp p.side .Z xz.2).effect ab.2 * (S.pointMeasExp p.side .X xz.1).effect ab.1 =
      (S.pointMeasExp p.side .Z xz.2).effect ab.2 * ((S.pointMeasExp p.side .X xz.1).effect ab.1 *
        (S.pointMeasExp p.side .Z xz.2).effect ab.2 - (S.pointMeasExp p.side .Z xz.2).effect ab.2 *
        (S.pointMeasExp p.side .X xz.1).effect ab.1) := by
    rw [sandwichPoint_effect, mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (S.pointMeasExp_isProjective p.side .Z xz.2 ab.2).isIdempotentElem.eq]
  rw [← place_sub, hsub, place_mul, applyOperatorToState_mul, ← place_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) (MagicSquareRigidity.norm_applyOperatorToState_le
    (S.place_conjTranspose_mul_self_le_one p (S.pointMeasExp_isProjective p.side .Z xz.2 ab.2)) _) 2

theorem ordered_cross_dist_le_explicit :
    ∀ (P : AdmissibleParams) (ε : ℝ) (S : ProjectiveSetting P ε) (p₁ p₂ : Placement), p₁.IsOpposite p₂ →
      opFamilyDistSq (uniformDistribution (PointPair P))
        (fun xz (ab : PauliScalar P × PauliScalar P) => S.place p₁
          ((S.pointMeasExp p₁.side .Z xz.2).effect ab.2 * (S.pointMeasExp p₁.side .X xz.1).effect ab.1))
        (fun xz ab => S.place p₂
          ((S.pointMeasExp p₂.side .X xz.1).effect ab.1 * (S.pointMeasExp p₂.side .Z xz.2).effect ab.2))
        S.psiHat ≤ 688 * ε := by
  intro P ε S p₁ p₂ hopp
  have h₁ : opFamilyDistSq (uniformDistribution (PointPair P))
      (fun xz (ab : PauliScalar P × PauliScalar P) => S.place p₁
        ((S.pointMeasExp p₁.side .Z xz.2).effect ab.2 * (S.pointMeasExp p₁.side .X xz.1).effect ab.1))
      (fun xz ab => S.place p₁ ((S.pointMeasExp p₁.side .Z xz.2).effect ab.2) *
        S.place p₂ ((S.pointMeasExp p₂.side .X xz.1).effect ab.1)) S.psiHat ≤ 172 * ε := by
    refine le_trans (avgOver_mono _ _ _ fun xz => ?_) (le_of_eq_of_le (avgOver_uniform_fst
      (β := Fin P.m → PauliScalar P) (fun x => ∑ a, ‖applyOperatorToState
        (S.place p₁ ((S.pointMeasExp p₁.side .X x).effect a) -
          S.place p₂ ((S.pointMeasExp p₂.side .X x).effect a)) S.psiHat‖ ^ 2))
      (exp_point_self_cons_explicit P ε S p₁ p₂ hopp .X))
    have hpt (ab : PauliScalar P × PauliScalar P) :
        S.place p₁ ((S.pointMeasExp p₁.side .Z xz.2).effect ab.2 * (S.pointMeasExp p₁.side .X xz.1).effect ab.1) -
          S.place p₁ ((S.pointMeasExp p₁.side .Z xz.2).effect ab.2) * S.place p₂ ((S.pointMeasExp p₂.side .X xz.1).effect ab.1) =
        S.place p₁ ((S.pointMeasExp p₁.side .Z xz.2).effect ab.2) *
          (S.place p₁ ((S.pointMeasExp p₁.side .X xz.1).effect ab.1) - S.place p₂ ((S.pointMeasExp p₂.side .X xz.1).effect ab.1)) := by
      rw [S.place_mul, mul_sub]
    simp only [hpt, Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun a _ => sum_norm_mul_apply_le _ _ S.psiHat
      (measurement_sum_adjoint_mul_le_one (S.placedMeasurement p₁ (S.pointMeasExp p₁.side .Z xz.2)))
  have h₂ : opFamilyDistSq (uniformDistribution (PointPair P))
      (fun xz (ab : PauliScalar P × PauliScalar P) => S.place p₁ ((S.pointMeasExp p₁.side .Z xz.2).effect ab.2) *
        S.place p₂ ((S.pointMeasExp p₂.side .X xz.1).effect ab.1))
      (fun xz ab => S.place p₂
        ((S.pointMeasExp p₂.side .X xz.1).effect ab.1 * (S.pointMeasExp p₂.side .Z xz.2).effect ab.2)) S.psiHat ≤ 172 * ε := by
    refine le_trans (avgOver_mono _ _ _ fun xz => ?_) (le_of_eq_of_le (avgOver_uniform_snd
      (α := Fin P.m → PauliScalar P) (fun z => ∑ b, ‖applyOperatorToState
        (S.place p₁ ((S.pointMeasExp p₁.side .Z z).effect b) -
          S.place p₂ ((S.pointMeasExp p₂.side .Z z).effect b)) S.psiHat‖ ^ 2))
      (exp_point_self_cons_explicit P ε S p₁ p₂ hopp .Z))
    have hpt (ab : PauliScalar P × PauliScalar P) :
        S.place p₁ ((S.pointMeasExp p₁.side .Z xz.2).effect ab.2) * S.place p₂ ((S.pointMeasExp p₂.side .X xz.1).effect ab.1) -
          S.place p₂ ((S.pointMeasExp p₂.side .X xz.1).effect ab.1 * (S.pointMeasExp p₂.side .Z xz.2).effect ab.2) =
        S.place p₂ ((S.pointMeasExp p₂.side .X xz.1).effect ab.1) *
          (S.place p₁ ((S.pointMeasExp p₁.side .Z xz.2).effect ab.2) - S.place p₂ ((S.pointMeasExp p₂.side .Z xz.2).effect ab.2)) := by
      rw [S.place_mul, S.place_comm p₁ p₂ hopp, ← mul_sub]
    simp only [hpt, Fintype.sum_prod_type_right]
    exact Finset.sum_le_sum fun b _ => sum_norm_mul_apply_le _ _ S.psiHat
      (measurement_sum_adjoint_mul_le_one (S.placedMeasurement p₂ (S.pointMeasExp p₂.side .X xz.1)))
  have htri := opFamilyDistSq_le_of_le_of_le (uniformDistribution (PointPair P)) _ _ _ S.psiHat (172 * ε) (172 * ε) h₁ h₂
  linarith

def sandwichDefectBound (S : ProjectiveSetting P ε) (p₁ p₂ : Placement) (xz : PointPair P) : ℝ :=
  (1 / 2) * ∑ b : PauliScalar P, ‖applyOperatorToState
      (S.place p₁ ((S.pointMeasExp p₁.side .Z xz.2).effect b) -
        S.place p₂ ((S.pointMeasExp p₂.side .Z xz.2).effect b)) S.psiHat‖ ^ 2 +
    (3 / 2) * ((∑ a : PauliScalar P, ‖applyOperatorToState
        (S.place p₁ ((S.pointMeasExp p₁.side .X xz.1).effect a) -
          S.place p₂ ((S.pointMeasExp p₂.side .X xz.1).effect a)) S.psiHat‖ ^ 2) +
      (∑ ab : PauliScalar P × PauliScalar P, ‖applyOperatorToState
        (S.place p₁ ((S.pointMeasExp p₁.side .X xz.1).effect ab.1 * (S.pointMeasExp p₁.side .Z xz.2).effect ab.2) -
          S.place p₁ ((S.pointMeasExp p₁.side .Z xz.2).effect ab.2 * (S.pointMeasExp p₁.side .X xz.1).effect ab.1)) S.psiHat‖ ^ 2) +
      ∑ ab : PauliScalar P × PauliScalar P, ‖applyOperatorToState
        (S.place p₂ ((S.pointMeasExp p₂.side .X xz.1).effect ab.1 * (S.pointMeasExp p₂.side .Z xz.2).effect ab.2) -
          S.place p₂ ((S.pointMeasExp p₂.side .Z xz.2).effect ab.2 * (S.pointMeasExp p₂.side .X xz.1).effect ab.1)) S.psiHat‖ ^ 2)

theorem sandwichDefectBound_nonneg (S : ProjectiveSetting P ε) (p₁ p₂ : Placement) (xz : PointPair P) :
    0 ≤ S.sandwichDefectBound p₁ p₂ xz := by unfold sandwichDefectBound; positivity

theorem avg_sandwich_defect_bound_le_explicit :
    ∀ (P : AdmissibleParams) (ε : ℝ) (S : ProjectiveSetting P ε) (p₁ p₂ : Placement), p₁.IsOpposite p₂ →
      avgOver (uniformDistribution (PointPair P)) (S.sandwichDefectBound p₁ p₂) ≤
        (344 + 3 * pauliBaselineTwistedConstant) * (ε + Real.sqrt ε) := by
  intro P ε S p₁ p₂ hopp
  have hC₂ : (1 : ℝ) ≤ pauliBaselineTwistedConstant := by
    simp only [pauliBaselineTwistedConstant, pauliBaselineCommutatorConstant]; nlinarith [Real.sqrt_nonneg (344 : ℝ)]
  have hε : 0 ≤ ε := by linarith [WinImplications.strategy_value_le_one S.toStrategy, S.win]
  have hZ : avgOver (uniformDistribution (PointPair P)) (fun xz =>
      ∑ b, ‖applyOperatorToState (S.place p₁ ((S.pointMeasExp p₁.side .Z xz.2).effect b) -
        S.place p₂ ((S.pointMeasExp p₂.side .Z xz.2).effect b)) S.psiHat‖ ^ 2) ≤ 172 * ε := by
    rw [avgOver_uniform_snd (α := Fin P.m → PauliScalar P) (fun z => ∑ b, ‖applyOperatorToState
      (S.place p₁ ((S.pointMeasExp p₁.side .Z z).effect b) - S.place p₂ ((S.pointMeasExp p₂.side .Z z).effect b)) S.psiHat‖ ^ 2)]
    exact exp_point_self_cons_explicit P ε S p₁ p₂ hopp .Z
  have hX : avgOver (uniformDistribution (PointPair P)) (fun xz =>
      ∑ a, ‖applyOperatorToState (S.place p₁ ((S.pointMeasExp p₁.side .X xz.1).effect a) -
        S.place p₂ ((S.pointMeasExp p₂.side .X xz.1).effect a)) S.psiHat‖ ^ 2) ≤ 172 * ε := by
    rw [avgOver_uniform_fst (β := Fin P.m → PauliScalar P) (fun x => ∑ a, ‖applyOperatorToState
      (S.place p₁ ((S.pointMeasExp p₁.side .X x).effect a) - S.place p₂ ((S.pointMeasExp p₂.side .X x).effect a)) S.psiHat‖ ^ 2)]
    exact exp_point_self_cons_explicit P ε S p₁ p₂ hopp .X
  have hK₁ := exp_point_comm_explicit P ε S p₁; have hK₂ := exp_point_comm_explicit P ε S p₂
  unfold opFamilyDistSq at hK₁ hK₂; unfold sandwichDefectBound
  rw [avgOver_add, avgOver_const_mul, avgOver_const_mul, avgOver_add, avgOver_add]
  nlinarith [Real.sqrt_nonneg ε]

private theorem sandwich_offDiagonal_le_sandwichDefectBound (S : ProjectiveSetting P ε)
    (p₁ p₂ : Placement) (hopp : p₁.IsOpposite p₂) (xz : PointPair P) :
    (∑ ab : PauliScalar P × PauliScalar P, ∑ ab' : PauliScalar P × PauliScalar P,
      if ab = ab' then 0 else stateQForm S.psiHat
        (S.place p₁ ((S.sandwichPoint p₁.side xz.1 xz.2).effect ab) *
          S.place p₂ ((S.sandwichPoint p₂.side xz.1 xz.2).effect ab'))) ≤ S.sandwichDefectBound p₁ p₂ xz := by
  classical
  have hproj_ov (A B : Measurement (PauliScalar P) (SixReg P S.toStrategy.ιA S.toStrategy.ιB))
      (w : EuclideanSpace ℂ (SixReg P S.toStrategy.ιA S.toStrategy.ιB))
      (hA : MIPStarRE.QPBT.Measurement.IsProjective A) (hB : MIPStarRE.QPBT.Measurement.IsProjective B) :
      ∑ a, stateQForm w (A.effect a * B.effect a) =
        ‖w‖ ^ 2 - (1 / 2) * ∑ a, ‖applyOperatorToState (A.effect a - B.effect a) w‖ ^ 2 := by
    rw [point_distance_eq_two_defect_of_projective A B w hA hB, point_defect_eq]; ring
  let X₁ := S.placedMeasurement p₁ (S.pointMeasExp p₁.side .X xz.1)
  let X₂ := S.placedMeasurement p₂ (S.pointMeasExp p₂.side .X xz.1)
  let Z₁ := S.placedMeasurement p₁ (S.pointMeasExp p₁.side .Z xz.2)
  let Z₂ := S.placedMeasurement p₂ (S.pointMeasExp p₂.side .Z xz.2)
  have hX₁ := S.placedMeasurement_isProjective p₁ _ (S.pointMeasExp_isProjective p₁.side .X xz.1)
  have hX₂ := S.placedMeasurement_isProjective p₂ _ (S.pointMeasExp_isProjective p₂.side .X xz.1)
  have hZ₁ := S.placedMeasurement_isProjective p₁ _ (S.pointMeasExp_isProjective p₁.side .Z xz.2)
  have hZ₂ := S.placedMeasurement_isProjective p₂ _ (S.pointMeasExp_isProjective p₂.side .Z xz.2)
  have hXZ : ∀ a b, X₁.effect a * Z₂.effect b = Z₂.effect b * X₁.effect a := fun _ _ => S.place_comm p₁ p₂ hopp _ _
  have hZX : ∀ a b, Z₁.effect b * X₂.effect a = X₂.effect a * Z₁.effect b := fun _ _ => S.place_comm p₁ p₂ hopp _ _
  have hZZ : ∀ b, Z₁.effect b * Z₂.effect b = Z₂.effect b * Z₁.effect b := fun _ => S.place_comm p₁ p₂ hopp _ _
  have hdef := point_defect_eq (S.placedMeasurement p₁ (S.sandwichPoint p₁.side xz.1 xz.2))
    (S.placedMeasurement p₂ (S.sandwichPoint p₂.side xz.1 xz.2)) S.psiHat
  simp only [placedMeasurement_effect, sandwichPoint_effect, place_mul] at hdef
  rw [show (∑ ab, ∑ ab', if ab = ab' then 0 else stateQForm S.psiHat
      (S.place p₁ ((S.sandwichPoint p₁.side xz.1 xz.2).effect ab) *
        S.place p₂ ((S.sandwichPoint p₂.side xz.1 xz.2).effect ab'))) =
      ‖S.psiHat‖ ^ 2 - ∑ ab : PauliScalar P × PauliScalar P, stateQForm S.psiHat
        ((Z₁.effect ab.2 * X₁.effect ab.1 * Z₁.effect ab.2) *
          (Z₂.effect ab.2 * X₂.effect ab.1 * Z₂.effect ab.2)) by
      simpa only [X₁, X₂, Z₁, Z₂, placedMeasurement_effect, sandwichPoint_effect, place_mul] using hdef]
  have hov : ∑ ab : PauliScalar P × PauliScalar P, stateQForm S.psiHat
      ((Z₁.effect ab.2 * X₁.effect ab.1 * Z₁.effect ab.2) * (Z₂.effect ab.2 * X₂.effect ab.1 * Z₂.effect ab.2)) =
      ‖S.psiHat‖ ^ 2 - (1 / 2) * ∑ b, ‖applyOperatorToState (Z₁.effect b - Z₂.effect b) S.psiHat‖ ^ 2 -
        (1 / 2) * ∑ ab : PauliScalar P × PauliScalar P, ‖applyOperatorToState (X₁.effect ab.1 - X₂.effect ab.1)
          (applyOperatorToState (Z₁.effect ab.2 * Z₂.effect ab.2) S.psiHat)‖ ^ 2 := by
    have hstep (ab : PauliScalar P × PauliScalar P) : stateQForm S.psiHat
        ((Z₁.effect ab.2 * X₁.effect ab.1 * Z₁.effect ab.2) * (Z₂.effect ab.2 * X₂.effect ab.1 * Z₂.effect ab.2)) =
        stateQForm (applyOperatorToState (Z₁.effect ab.2 * Z₂.effect ab.2) S.psiHat) (X₁.effect ab.1 * X₂.effect ab.1) := by
      rw [← stateQForm_conjTranspose_mul_mul, Matrix.conjTranspose_mul, measurement_effect_hermitian,
        measurement_effect_hermitian]
      congr 1; simp only [Matrix.mul_assoc]
      rw [(show Commute (Z₁.effect ab.2) (Z₂.effect ab.2) from hZZ ab.2).left_comm (X₂.effect ab.1 * Z₂.effect ab.2),
        (show Commute (X₁.effect ab.1) (Z₂.effect ab.2) from hXZ ab.1 ab.2).left_comm,
        (show Commute (Z₁.effect ab.2) (Z₂.effect ab.2) from hZZ ab.2).left_comm,
        (show Commute (Z₁.effect ab.2) (X₂.effect ab.1) from hZX ab.1 ab.2).left_comm]
    have hW (b : PauliScalar P) : ‖applyOperatorToState (Z₁.effect b * Z₂.effect b) S.psiHat‖ ^ 2 =
        stateQForm S.psiHat (Z₁.effect b * Z₂.effect b) := by
      rw [MagicSquareRigidity.norm_applyOperatorToState_sq, Matrix.conjTranspose_mul,
        measurement_effect_hermitian, measurement_effect_hermitian]
      change stateQForm S.psiHat _ = _; congr 1
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Z₁.effect b) (Z₁.effect b),
        (hZ₁ b).isIdempotentElem.eq, hZZ b, ← Matrix.mul_assoc, (hZ₂ b).isIdempotentElem.eq]
    calc _ = ∑ b, ∑ a, stateQForm (applyOperatorToState (Z₁.effect b * Z₂.effect b) S.psiHat) (X₁.effect a * X₂.effect a) := by
          simp_rw [hstep]; exact Fintype.sum_prod_type_right _
      _ = ∑ b, (‖applyOperatorToState (Z₁.effect b * Z₂.effect b) S.psiHat‖ ^ 2 -
            (1 / 2) * ∑ a, ‖applyOperatorToState (X₁.effect a - X₂.effect a)
              (applyOperatorToState (Z₁.effect b * Z₂.effect b) S.psiHat)‖ ^ 2) :=
          Finset.sum_congr rfl fun b _ => hproj_ov X₁ X₂ _ hX₁ hX₂
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_congr rfl fun b _ => hW b,
            hproj_ov Z₁ Z₂ S.psiHat hZ₁ hZ₂, Fintype.sum_prod_type_right]
  rw [hov]
  have hpt (ab : PauliScalar P × PauliScalar P) :
      ‖applyOperatorToState (X₁.effect ab.1 - X₂.effect ab.1) (applyOperatorToState (Z₁.effect ab.2 * Z₂.effect ab.2) S.psiHat)‖ ^ 2 ≤
        3 * (‖applyOperatorToState (Z₂.effect ab.2 * (X₁.effect ab.1 - X₂.effect ab.1)) S.psiHat‖ ^ 2 +
          ‖applyOperatorToState (X₁.effect ab.1 * Z₁.effect ab.2 - Z₁.effect ab.2 * X₁.effect ab.1) S.psiHat‖ ^ 2 +
          ‖applyOperatorToState (X₂.effect ab.1 * Z₂.effect ab.2 - Z₂.effect ab.2 * X₂.effect ab.1) S.psiHat‖ ^ 2) := by
    have hdec : (X₁.effect ab.1 - X₂.effect ab.1) * (Z₁.effect ab.2 * Z₂.effect ab.2) =
        Z₁.effect ab.2 * Z₂.effect ab.2 * (X₁.effect ab.1 - X₂.effect ab.1) +
        Z₂.effect ab.2 * (X₁.effect ab.1 * Z₁.effect ab.2 - Z₁.effect ab.2 * X₁.effect ab.1) -
        Z₁.effect ab.2 * (X₂.effect ab.1 * Z₂.effect ab.2 - Z₂.effect ab.2 * X₂.effect ab.1) := by
      simp only [sub_mul, mul_sub, Matrix.mul_assoc]
      rw [(show Commute (Z₂.effect ab.2) (X₁.effect ab.1) from (hXZ ab.1 ab.2).symm).left_comm (Z₁.effect ab.2),
        ← hZZ ab.2, (show Commute (Z₂.effect ab.2) (Z₁.effect ab.2) from (hZZ ab.2).symm).left_comm (X₁.effect ab.1),
        (show Commute (Z₁.effect ab.2) (X₂.effect ab.1) from hZX ab.1 ab.2).left_comm (Z₂.effect ab.2)]
      abel
    rw [← applyOperatorToState_mul, hdec]
    have hlin : applyOperatorToState (Z₁.effect ab.2 * Z₂.effect ab.2 * (X₁.effect ab.1 - X₂.effect ab.1) +
          Z₂.effect ab.2 * (X₁.effect ab.1 * Z₁.effect ab.2 - Z₁.effect ab.2 * X₁.effect ab.1) -
          Z₁.effect ab.2 * (X₂.effect ab.1 * Z₂.effect ab.2 - Z₂.effect ab.2 * X₂.effect ab.1)) S.psiHat =
        applyOperatorToState (Z₁.effect ab.2) (applyOperatorToState (Z₂.effect ab.2 * (X₁.effect ab.1 - X₂.effect ab.1)) S.psiHat) +
        applyOperatorToState (Z₂.effect ab.2) (applyOperatorToState (X₁.effect ab.1 * Z₁.effect ab.2 - Z₁.effect ab.2 * X₁.effect ab.1) S.psiHat) -
        applyOperatorToState (Z₁.effect ab.2) (applyOperatorToState (X₂.effect ab.1 * Z₂.effect ab.2 - Z₂.effect ab.2 * X₂.effect ab.1) S.psiHat) := by
      rw [← applyOperatorToState_mul, ← applyOperatorToState_mul, ← applyOperatorToState_mul, Matrix.mul_assoc]
      simp only [applyOperatorToState, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    rw [hlin]
    have hcon (M : Measurement (PauliScalar P) (SixReg P S.toStrategy.ιA S.toStrategy.ιB))
        (hM : MIPStarRE.QPBT.Measurement.IsProjective M) (b : PauliScalar P) (v) :
        ‖applyOperatorToState (M.effect b) v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (MagicSquareRigidity.norm_applyOperatorToState_le
        (by rw [(hM b).isSelfAdjoint.isHermitian.eq, (hM b).isIdempotentElem.eq]; exact measurement_effect_le_one M b) v) 2
    set u₀ := applyOperatorToState (Z₂.effect ab.2 * (X₁.effect ab.1 - X₂.effect ab.1)) S.psiHat
    set v₀ := applyOperatorToState (X₁.effect ab.1 * Z₁.effect ab.2 - Z₁.effect ab.2 * X₁.effect ab.1) S.psiHat
    set w₀ := applyOperatorToState (X₂.effect ab.1 * Z₂.effect ab.2 - Z₂.effect ab.2 * X₂.effect ab.1) S.psiHat
    have hu := hcon Z₁ hZ₁ ab.2 u₀
    have hv := hcon Z₂ hZ₂ ab.2 v₀
    have hw := hcon Z₁ hZ₁ ab.2 w₀
    set u := applyOperatorToState (Z₁.effect ab.2) u₀
    set v := applyOperatorToState (Z₂.effect ab.2) v₀
    set w := applyOperatorToState (Z₁.effect ab.2) w₀
    have htri : ‖u + v - w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := (norm_sub_le (u + v) w).trans (add_le_add (norm_add_le u v) le_rfl)
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖u‖ - ‖w‖),
      norm_nonneg (u + v - w), norm_nonneg u, norm_nonneg v, norm_nonneg w]
  have hcontr : ∑ ab : PauliScalar P × PauliScalar P,
      ‖applyOperatorToState (Z₂.effect ab.2 * (X₁.effect ab.1 - X₂.effect ab.1)) S.psiHat‖ ^ 2 ≤
      ∑ a, ‖applyOperatorToState (X₁.effect a - X₂.effect a) S.psiHat‖ ^ 2 := by
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun a _ => sum_norm_mul_apply_le Z₂.effect _ S.psiHat (measurement_sum_adjoint_mul_le_one Z₂)
  have hsum := Finset.sum_le_sum fun ab (_ : ab ∈ Finset.univ) => hpt ab
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  unfold sandwichDefectBound
  simp only [X₁, X₂, Z₁, Z₂, placedMeasurement_effect, place_mul] at hsum hcontr ⊢
  linarith

end ProjectiveSetting

def baAaBipartition (P : AdmissibleParams) (ιA ιB : Type*) :
    SixReg P ιA ιB ≃ (ιB × PauliRegister P) × ((ιA × PauliRegister P) × (PauliRegister P × PauliRegister P)) where
  toFun := fun ⟨⟨a, a', a''⟩, b, b', b''⟩ => ((b, a''), ((a, a'), (b', b'')))
  invFun := fun ⟨⟨b, a''⟩, ⟨a, a'⟩, b', b''⟩ => ((a, (a', a'')), (b, (b', b'')))
  left_inv := by rintro ⟨⟨a, a', a''⟩, b, b', b''⟩; rfl
  right_inv := by rintro ⟨⟨b, a''⟩, ⟨a, a'⟩, b', b''⟩; rfl

namespace ProjectiveSetting

variable {P : AdmissibleParams} {ε : ℝ}

theorem reindexOp_baAaBipartition_left (S : ProjectiveSetting P ε)
    (O : Op (S.ExpandedLocalSpace Placement.BA''.side)) :
    reindexOp (baAaBipartition P S.toStrategy.ιA S.toStrategy.ιB)
      (heteroKron O (1 : Op ((S.toStrategy.ιA × PauliRegister P) × (PauliRegister P × PauliRegister P)))) =
      S.place .BA'' O := by
  ext ⟨⟨a, a', a''⟩, b, b', b''⟩ ⟨⟨c, c', c''⟩, d, d', d''⟩
  simp only [reindexOp, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, place, baAaBipartition,
    Equiv.coe_fn_mk, heteroKron, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem reindexOp_baAaBipartition_right (S : ProjectiveSetting P ε)
    (O : Op (S.ExpandedLocalSpace Placement.AA'.side)) :
    reindexOp (baAaBipartition P S.toStrategy.ιA S.toStrategy.ιB)
      (heteroKron (1 : Op (S.toStrategy.ιB × PauliRegister P))
        (heteroKron O (1 : Op (PauliRegister P × PauliRegister P)))) = S.place .AA' O := by
  ext ⟨⟨a, a', a''⟩, b, b', b''⟩ ⟨⟨c, c', c''⟩, d, d', d''⟩
  simp only [reindexOp, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, place, baAaBipartition,
    Equiv.coe_fn_mk, heteroKron, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

set_option synthInstance.maxSize 400 in
private theorem exists_projective_close_sandwich (S : ProjectiveSetting P ε) (p₁ p₂ : Placement) (hopp : p₁.IsOpposite p₂)
    (e : SixReg P S.toStrategy.ιA S.toStrategy.ιB ≃
      S.ExpandedLocalSpace p₁.side × (S.ExpandedLocalSpace p₂.side × (PauliRegister P × PauliRegister P)))
    (he₁ : ∀ O : Op (S.ExpandedLocalSpace p₁.side),
      reindexOp e (heteroKron O (1 : Op (S.ExpandedLocalSpace p₂.side × (PauliRegister P × PauliRegister P)))) = S.place p₁ O)
    (he₂ : ∀ O : Op (S.ExpandedLocalSpace p₂.side),
      reindexOp e (heteroKron (1 : Op (S.ExpandedLocalSpace p₁.side))
        (heteroKron O (1 : Op (PauliRegister P × PauliRegister P)))) = S.place p₂ O) :
    ∃ Q : PointPair P → Measurement (PauliScalar P × PauliScalar P) (S.ExpandedLocalSpace p₁.side),
      (∀ xz, MIPStarRE.QPBT.Measurement.IsProjective (Q xz)) ∧
        opFamilyDistSq (uniformDistribution (PointPair P))
          (fun xz (ab : PauliScalar P × PauliScalar P) => S.place p₁ ((Q xz).effect ab))
          (fun xz ab => S.place p₁ ((S.sandwichPoint p₁.side xz.1 xz.2).effect ab)) S.psiHat ≤
          220 * Real.rpow (avgOver (uniformDistribution (PointPair P)) (S.sandwichDefectBound p₁ p₂)) (1 / 4 : ℝ) := by
  classical
  have hψ : ‖reindexState e S.psiHat‖ = 1 := by rw [reindexState_norm_eq, psiHat_norm]
  have hxz (xz : PointPair P) : ∃ Pm : Measurement (PauliScalar P × PauliScalar P) (S.ExpandedLocalSpace p₁.side),
      MIPStarRE.QPBT.Measurement.IsProjective Pm ∧
        ∑ ab : PauliScalar P × PauliScalar P, ‖applyOperatorToState
          (S.place p₁ (Pm.effect ab) - S.place p₁ ((S.sandwichPoint p₁.side xz.1 xz.2).effect ab)) S.psiHat‖ ^ 2 ≤
          220 * Real.rpow (S.sandwichDefectBound p₁ p₂ xz) (1 / 4 : ℝ) := by
    have hcons : consistencyDefect (uniformDistribution Unit)
        (fun _ ab => heteroKron ((S.sandwichPoint p₁.side xz.1 xz.2).effect ab) 1)
        (fun _ ab => heteroKron 1 ((leftPlacedMeasurement (ιB := PauliRegister P × PauliRegister P)
          (S.sandwichPoint p₂.side xz.1 xz.2)).effect ab)) (reindexState e S.psiHat) ≤ S.sandwichDefectBound p₁ p₂ xz := by
      unfold consistencyDefect; rw [avgOver_uniform_const]
      refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_).le.trans
        (S.sandwich_offDiagonal_le_sandwichDefectBound p₁ p₂ hopp xz)
      by_cases hab : a = b
      · simp [hab]
      · rw [if_neg hab, if_neg hab, consistency_term_eq_stateQForm, WinImplications.stateQForm_reindexState,
          WinImplications.reindexOp_mul, he₁]
        change stateQForm S.psiHat (S.place p₁ _ * reindexOp e (heteroKron 1 (heteroKron _ 1))) = _
        rw [he₂]
    obtain ⟨Pm, hPm, hdist⟩ := projective_rounding_with_explicit_constant (reindexState e S.psiHat) hψ
      (S.sandwichPoint p₁.side xz.1 xz.2)
      (leftPlacedMeasurement (ιB := PauliRegister P × PauliRegister P) (S.sandwichPoint p₂.side xz.1 xz.2))
      (S.sandwichDefectBound p₁ p₂ xz) (S.sandwichDefectBound_nonneg p₁ p₂ xz) hcons
    refine ⟨Pm, hPm, ?_⟩
    unfold opFamilyDistSq at hdist; rw [avgOver_uniform_const] at hdist
    refine (Finset.sum_congr rfl fun ab _ => ?_).le.trans hdist
    rw [WinImplications.norm_applyOperatorToState_reindexState, WinImplications.reindexOp_sub, he₁, he₁]
  choose Q hQ using hxz
  refine ⟨Q, fun xz => (hQ xz).1, ?_⟩
  have hr4 (t : ℝ) (ht : 0 ≤ t) : Real.rpow t (1 / 4 : ℝ) = Real.sqrt (Real.sqrt t) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht]; norm_num
  have hjen : avgOver (uniformDistribution (PointPair P)) (fun xz => Real.rpow (S.sandwichDefectBound p₁ p₂ xz) (1 / 4 : ℝ)) ≤
      Real.rpow (avgOver (uniformDistribution (PointPair P)) (S.sandwichDefectBound p₁ p₂)) (1 / 4 : ℝ) := by
    have hD := uniformDistribution_weight_sum_le_one (PointPair P)
    have hnn := S.sandwichDefectBound_nonneg p₁ p₂
    rw [hr4 _ (avgOver_nonneg _ _ hnn), avgOver_congr _ _ _ fun xz => hr4 _ (hnn xz)]
    exact (le_abs_self _).trans ((avgOver_abs_le_sqrt_of_pointwise _ _ _
      (fun _ => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]) (fun _ => Real.sqrt_nonneg _) hD).trans
      (Real.sqrt_le_sqrt ((le_abs_self _).trans (avgOver_abs_le_sqrt_of_pointwise _ _ _
        (fun _ => by rw [abs_of_nonneg (Real.sqrt_nonneg _)]) hnn hD))))
  exact (avgOver_mono _ _ _ fun xz => (hQ xz).2).trans
    ((avgOver_const_mul _ _ _).le.trans (mul_le_mul_of_nonneg_left hjen (by norm_num)))

theorem exists_projective_close_sandwich_alice (S : ProjectiveSetting P ε) :
    ∃ Q : PointPair P → Measurement (PauliScalar P × PauliScalar P) (S.ExpandedLocalSpace .alice),
      (∀ xz, MIPStarRE.QPBT.Measurement.IsProjective (Q xz)) ∧
        opFamilyDistSq (uniformDistribution (PointPair P))
          (fun xz (ab : PauliScalar P × PauliScalar P) => S.place .AA' ((Q xz).effect ab))
          (fun xz ab => S.place .AA' ((S.sandwichPoint .alice xz.1 xz.2).effect ab)) S.psiHat ≤
          220 * Real.rpow (avgOver (uniformDistribution (PointPair P)) (S.sandwichDefectBound .AA' .BA'')) (1 / 4 : ℝ) :=
  S.exists_projective_close_sandwich .AA' .BA'' trivial (aaBaBipartition P _ _)
    (fun O => reindexOp_aaBaBipartition_left S O) (fun O => reindexOp_aaBaBipartition_right S O)

theorem exists_projective_close_sandwich_bob (S : ProjectiveSetting P ε) :
    ∃ Q : PointPair P → Measurement (PauliScalar P × PauliScalar P) (S.ExpandedLocalSpace .bob),
      (∀ xz, MIPStarRE.QPBT.Measurement.IsProjective (Q xz)) ∧
        opFamilyDistSq (uniformDistribution (PointPair P))
          (fun xz (ab : PauliScalar P × PauliScalar P) => S.place .BA'' ((Q xz).effect ab))
          (fun xz ab => S.place .BA'' ((S.sandwichPoint .bob xz.1 xz.2).effect ab)) S.psiHat ≤
          220 * Real.rpow (avgOver (uniformDistribution (PointPair P)) (S.sandwichDefectBound .BA'' .AA')) (1 / 4 : ℝ) :=
  S.exists_projective_close_sandwich .BA'' .AA' trivial (baAaBipartition P _ _)
    (fun O => reindexOp_baAaBipartition_left S O) (fun O => reindexOp_baAaBipartition_right S O)

end ProjectiveSetting

/-! ## Trivial bound, triangle chains, and marginal contraction -/

theorem opFamilyDistSq_uniform_le_four {X α ι : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype α] [Fintype ι] [DecidableEq ι] (A B : X → α → Op ι) (ψ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) (hA : ∀ x, ∑ a, (A x a)ᴴ * A x a ≤ 1) (hB : ∀ x, ∑ a, (B x a)ᴴ * B x a ≤ 1) :
    opFamilyDistSq (uniformDistribution X) A B ψ ≤ 4 :=
  (avgOver_mono _ _ _ fun x => sum_norm_sub_apply_sq_le_four (A x) (B x) ψ hψ (hA x) (hB x)).trans_eq
    (avgOver_uniform_const _)

theorem sum_mul_conjTranspose_mul_self_eq_one {α β ι : Type*} [Fintype α] [Fintype β]
    [Fintype ι] [DecidableEq ι] (A : Measurement α ι) (B : Measurement β ι)
    (hA : MIPStarRE.QPBT.Measurement.IsProjective A) (hB : MIPStarRE.QPBT.Measurement.IsProjective B) :
    ∑ ab : α × β, (A.effect ab.1 * B.effect ab.2)ᴴ * (A.effect ab.1 * B.effect ab.2) = 1 := by
  rw [Fintype.sum_prod_type_right]
  calc _ = ∑ b, B.effect b * (∑ a, A.effect a) * B.effect b :=
        Finset.sum_congr rfl fun b _ => by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.conjTranspose_mul, (hA a).isSelfAdjoint.isHermitian.eq, (hB b).isSelfAdjoint.isHermitian.eq,
            Matrix.mul_assoc _ _ (A.effect a * B.effect b), ← Matrix.mul_assoc (A.effect a),
            (hA a).isIdempotentElem.eq, ← Matrix.mul_assoc]
    _ = 1 := by
        simp_rw [A.sum_eq_one, mul_one, fun b => (hB b).isIdempotentElem.eq]; exact B.sum_eq_one

theorem sum_mul_conjTranspose_mul_self_eq_one' {α β ι : Type*} [Fintype α] [Fintype β]
    [Fintype ι] [DecidableEq ι] (A : Measurement α ι) (B : Measurement β ι)
    (hA : MIPStarRE.QPBT.Measurement.IsProjective A) (hB : MIPStarRE.QPBT.Measurement.IsProjective B) :
    ∑ ab : α × β, (B.effect ab.2 * A.effect ab.1)ᴴ * (B.effect ab.2 * A.effect ab.1) = 1 := by
  have h := sum_mul_conjTranspose_mul_self_eq_one B A hB hA
  rw [Fintype.sum_prod_type, Finset.sum_comm] at h; simpa only [Fintype.sum_prod_type] using h

theorem ProjectiveSetting.chain_bounds {P : AdmissibleParams} {ε : ℝ} (S : ProjectiveSetting P ε)
    (Q : (side : PlayerSide) → PointPair P → Measurement (PauliScalar P × PauliScalar P) (S.ExpandedLocalSpace side))
    (η C₁ C₂ C₃ : ℝ)
    (hQR : ∀ p : Placement, opFamilyDistSq (uniformDistribution (PointPair P))
      (fun xz (ab : PauliScalar P × PauliScalar P) => S.place p ((Q p.side xz).effect ab))
      (fun xz ab => S.place p ((S.sandwichPoint p.side xz.1 xz.2).effect ab)) S.psiHat ≤ η)
    (h₁ : ∀ p : Placement, opFamilyDistSq (uniformDistribution (PointPair P))
      (fun xz (ab : PauliScalar P × PauliScalar P) => S.place p ((S.sandwichPoint p.side xz.1 xz.2).effect ab))
      (fun xz ab => S.place p ((S.pointMeasExp p.side .Z xz.2).effect ab.2 * (S.pointMeasExp p.side .X xz.1).effect ab.1)) S.psiHat ≤ C₁ * Real.sqrt ε)
    (h₂ : ∀ p : Placement, opFamilyDistSq (uniformDistribution (PointPair P))
      (fun xz (ab : PauliScalar P × PauliScalar P) => S.place p ((S.pointMeasExp p.side .X xz.1).effect ab.1 * (S.pointMeasExp p.side .Z xz.2).effect ab.2))
      (fun xz ab => S.place p ((S.pointMeasExp p.side .Z xz.2).effect ab.2 * (S.pointMeasExp p.side .X xz.1).effect ab.1)) S.psiHat ≤ C₂ * Real.sqrt ε)
    (h₃ : ∀ p₁ p₂ : Placement, p₁.IsOpposite p₂ → opFamilyDistSq (uniformDistribution (PointPair P))
      (fun xz (ab : PauliScalar P × PauliScalar P) => S.place p₁ ((S.pointMeasExp p₁.side .Z xz.2).effect ab.2 * (S.pointMeasExp p₁.side .X xz.1).effect ab.1))
      (fun xz ab => S.place p₂ ((S.pointMeasExp p₂.side .X xz.1).effect ab.1 * (S.pointMeasExp p₂.side .Z xz.2).effect ab.2)) S.psiHat ≤ C₃ * ε)
    (p₁ p₂ : Placement) (hopp : p₁.IsOpposite p₂) :
    opFamilyDistSq (uniformDistribution (PointPair P))
        (fun xz (ab : PauliScalar P × PauliScalar P) => S.place p₁ ((Q p₁.side xz).effect ab))
        (fun xz ab => S.place p₂ ((S.pointMeasExp p₂.side .X xz.1).effect ab.1 * (S.pointMeasExp p₂.side .Z xz.2).effect ab.2))
        S.psiHat ≤ 2 * η + 4 * (C₁ * Real.sqrt ε) + 4 * (C₃ * ε) ∧
      opFamilyDistSq (uniformDistribution (PointPair P))
        (fun xz (ab : PauliScalar P × PauliScalar P) => S.place p₁ ((Q p₁.side xz).effect ab))
        (fun xz ab => S.place p₂ ((S.pointMeasExp p₂.side .Z xz.2).effect ab.2 * (S.pointMeasExp p₂.side .X xz.1).effect ab.1))
        S.psiHat ≤ 4 * η + 8 * (C₁ * Real.sqrt ε) + 8 * (C₃ * ε) + 2 * (C₂ * Real.sqrt ε) ∧
      opFamilyDistSq (uniformDistribution (PointPair P))
        (fun xz (ab : PauliScalar P × PauliScalar P) => S.place p₁ ((Q p₁.side xz).effect ab))
        (fun xz ab => S.place p₂ ((Q p₂.side xz).effect ab))
        S.psiHat ≤ 12 * η + 20 * (C₁ * Real.sqrt ε) + 16 * (C₃ * ε) + 4 * (C₂ * Real.sqrt ε) := by
  have hQXZ := opFamilyDistSq_le_of_le_of_le (uniformDistribution (PointPair P)) _ _ _ S.psiHat _ _ (hQR p₁)
    (opFamilyDistSq_le_of_le_of_le (uniformDistribution (PointPair P)) _ _ _ S.psiHat _ _ (h₁ p₁) (h₃ p₁ p₂ hopp))
  have hQZX := opFamilyDistSq_le_of_le_of_le (uniformDistribution (PointPair P)) _ _ _ S.psiHat _ _ hQXZ (h₂ p₂)
  have hZXQ : opFamilyDistSq (uniformDistribution (PointPair P))
      (fun xz (ab : PauliScalar P × PauliScalar P) => S.place p₂ ((S.pointMeasExp p₂.side .Z xz.2).effect ab.2 *
        (S.pointMeasExp p₂.side .X xz.1).effect ab.1))
      (fun xz ab => S.place p₂ ((Q p₂.side xz).effect ab)) S.psiHat ≤ 2 * η + 2 * (C₁ * Real.sqrt ε) := by
    rw [opFamilyDistSq_symm]
    exact opFamilyDistSq_le_of_le_of_le (uniformDistribution (PointPair P)) _ _ _ S.psiHat _ _ (hQR p₂) (h₁ p₂)
  have hQQ := opFamilyDistSq_le_of_le_of_le (uniformDistribution (PointPair P)) _ _ _ S.psiHat _ _ hQZX hZXQ
  exact ⟨by linarith, by linarith, by linarith⟩

theorem error_terms_le_rpow_eighth {ε C₀ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC₀ : 1 ≤ C₀) :
    ε ≤ Real.rpow ε (1 / 8 : ℝ) ∧ Real.sqrt ε ≤ Real.rpow ε (1 / 8 : ℝ) ∧
      Real.rpow (C₀ * (ε + Real.sqrt ε)) (1 / 4 : ℝ) ≤ 2 * C₀ * Real.rpow ε (1 / 8 : ℝ) := by
  have h1 : ε ≤ Real.rpow ε (1 / 8 : ℝ) := by
    change ε ≤ ε ^ (1 / 8 : ℝ)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hε hε1 (by norm_num) (by norm_num : (1 / 8 : ℝ) ≤ 1)
  have h2 : Real.sqrt ε ≤ Real.rpow ε (1 / 8 : ℝ) := by
    change Real.sqrt ε ≤ ε ^ (1 / 8 : ℝ)
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge' hε hε1 (by norm_num) (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2)
  have h12 : ε ≤ Real.sqrt ε := by
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hε hε1 (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  refine ⟨h1, h2, ?_⟩
  calc Real.rpow (C₀ * (ε + Real.sqrt ε)) (1 / 4 : ℝ)
      ≤ Real.rpow (2 * C₀ * Real.sqrt ε) (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith [Real.sqrt_nonneg ε]) (by norm_num)
    _ = Real.rpow (2 * C₀) (1 / 4 : ℝ) * Real.rpow ε (1 / 8 : ℝ) := by
        change (2 * C₀ * Real.sqrt ε) ^ (1 / 4 : ℝ) = (2 * C₀) ^ (1 / 4 : ℝ) * ε ^ (1 / 8 : ℝ)
        rw [Real.mul_rpow (by linarith) (Real.sqrt_nonneg ε), Real.sqrt_eq_rpow, ← Real.rpow_mul hε]; norm_num
    _ ≤ 2 * C₀ * Real.rpow ε (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right (by
          change (2 * C₀) ^ (1 / 4 : ℝ) ≤ 2 * C₀
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 2 * C₀) (by norm_num : (1 / 4 : ℝ) ≤ 1))
          (Real.rpow_nonneg hε _)

theorem norm_marginal_sub_sq_le {β ι : Type*} [Fintype β] [Fintype ι] [DecidableEq ι]
    (Q : β → Op ι) (hQ : ∀ b, IsProj (Q b)) (horth : ∀ {b c}, b ≠ c → Q b * Q c = 0)
    (B : Quantum.Measurement β ι) (hB : Measurement.IsProjective B)
    (hcomm : ∀ b, Q b * B.effect b = B.effect b * Q b) (D : Op ι) (ψ : EuclideanSpace ℂ ι) :
    ‖applyOperatorToState ((∑ b, Q b) - D) ψ‖ ^ 2 ≤
      4 * ∑ b, ‖applyOperatorToState (Q b - B.effect b * D) ψ‖ ^ 2 := by
  classical
  let U : Op ι := ∑ b, Q b * (Q b - B.effect b * Q b)
  let V : Op ι := ∑ b, B.effect b * (Q b - B.effect b * D)
  have hU : ‖applyOperatorToState U ψ‖ ^ 2 ≤ ∑ b, ‖applyOperatorToState (Q b - B.effect b * D) ψ‖ ^ 2 :=
    (norm_finset_sum_projector_mul_sq_le Q (fun b => Q b - B.effect b * Q b) hQ horth Finset.univ ψ).trans
      (Finset.sum_le_sum fun b _ => by
        have hid := (hB b).isIdempotentElem.eq
        have heq : Q b - B.effect b * Q b = (1 - B.effect b) * (Q b - B.effect b * D) := by
          simp only [sub_mul, mul_sub, one_mul, ← mul_assoc, hid]; abel
        rw [heq, applyOperatorToState_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) (MagicSquareRigidity.norm_applyOperatorToState_le
          (MagicSquareRigidity.conjTranspose_mul_le_one_of_isProj (hB b).one_sub) _) 2)
  have hV : ‖applyOperatorToState V ψ‖ ^ 2 ≤ ∑ b, ‖applyOperatorToState (Q b - B.effect b * D) ψ‖ ^ 2 :=
    norm_finset_sum_projector_mul_sq_le B.effect (fun b => Q b - B.effect b * D) hB
      (fun hbc => projective_effect_mul_effect_eq_zero B hB hbc) Finset.univ ψ
  have hsum : (∑ b, Q b) - D = U + V := by
    have h1 : U = ∑ b, (Q b - B.effect b * Q b) := Finset.sum_congr rfl fun b _ => by
      rw [mul_sub, ← mul_assoc, hcomm b, mul_assoc, (hQ b).isIdempotentElem.eq]
    have h2 : V = (∑ b, B.effect b * Q b) - D := by
      simp only [V, mul_sub, ← mul_assoc, (hB _).isIdempotentElem.eq, Finset.sum_sub_distrib,
        ← Finset.sum_mul, B.sum_eq_one, one_mul]
    rw [h1, h2, Finset.sum_sub_distrib]; abel
  rw [hsum]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (show ‖applyOperatorToState (U + V) ψ‖ ≤
    ‖applyOperatorToState U ψ‖ + ‖applyOperatorToState V ψ‖ by
    simpa only [applyOperatorToState, map_add, LinearMap.add_apply] using norm_add_le (applyOperatorToState U ψ) (applyOperatorToState V ψ)) 2
  nlinarith [sq_nonneg (‖applyOperatorToState U ψ‖ - ‖applyOperatorToState V ψ‖)]

theorem CombinedPointsWitness.marginal_X_distance_le {P : AdmissibleParams} {ε δQ : ℝ}
    {S : ProjectiveSetting P ε} (points : CombinedPointsWitness S δQ)
    (p1 p2 : Placement) (hopp : p1.IsOpposite p2) :
    opFamilyDistSq (uniformDistribution ((Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P)))
      (fun xz a => ∑ b, S.place p1 ((points.Q p1.side xz.1 xz.2).effect (a, b)))
      (fun xz a => S.place p2 ((S.pointMeasExp p2.side .X xz.1).effect a)) S.psiHat ≤ 4 * δQ := by
  classical
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (points.consistent_ZX p1 p2 hopp) (by norm_num : (0 : ℝ) ≤ 4))
  unfold opFamilyDistSq; rw [← avgOver_const_mul]
  refine avgOver_mono _ _ _ fun xz => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa only [ProjectiveSetting.placedMeasurement_effect, ProjectiveSetting.place_mul] using
    norm_marginal_sub_sq_le (fun b => S.place p1 ((points.Q p1.side xz.1 xz.2).effect (a, b)))
      (fun b => S.placedMeasurement_isProjective p1 _ (points.projective _ _ _) (a, b))
      (fun hbc => projective_effect_mul_effect_eq_zero (S.placedMeasurement p1 (points.Q p1.side xz.1 xz.2))
        (S.placedMeasurement_isProjective p1 _ (points.projective _ _ _)) fun hp => hbc (congrArg Prod.snd hp))
      (S.placedMeasurement p2 (S.pointMeasExp p2.side .Z xz.2))
      (S.placedMeasurement_isProjective p2 _ (S.pointMeasExp_isProjective _ _ _))
      (fun _ => S.place_comm p1 p2 hopp _ _) (S.place p2 ((S.pointMeasExp p2.side .X xz.1).effect a)) S.psiHat

theorem CombinedPointsWitness.marginal_Z_distance_le {P : AdmissibleParams} {ε δQ : ℝ}
    {S : ProjectiveSetting P ε} (points : CombinedPointsWitness S δQ)
    (p1 p2 : Placement) (hopp : p1.IsOpposite p2) :
    opFamilyDistSq (uniformDistribution ((Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P)))
      (fun xz b => ∑ a, S.place p1 ((points.Q p1.side xz.1 xz.2).effect (a, b)))
      (fun xz b => S.place p2 ((S.pointMeasExp p2.side .Z xz.2).effect b)) S.psiHat ≤ 4 * δQ := by
  classical
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (points.consistent_XZ p1 p2 hopp) (by norm_num : (0 : ℝ) ≤ 4))
  unfold opFamilyDistSq; rw [← avgOver_const_mul]
  refine avgOver_mono _ _ _ fun xz => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  simpa only [ProjectiveSetting.placedMeasurement_effect, ProjectiveSetting.place_mul] using
    norm_marginal_sub_sq_le (fun a => S.place p1 ((points.Q p1.side xz.1 xz.2).effect (a, b)))
      (fun a => S.placedMeasurement_isProjective p1 _ (points.projective _ _ _) (a, b))
      (fun hac => projective_effect_mul_effect_eq_zero (S.placedMeasurement p1 (points.Q p1.side xz.1 xz.2))
        (S.placedMeasurement_isProjective p1 _ (points.projective _ _ _)) fun hp => hac (congrArg Prod.fst hp))
      (S.placedMeasurement p2 (S.pointMeasExp p2.side .X xz.1))
      (S.placedMeasurement_isProjective p2 _ (S.pointMeasExp_isProjective _ _ _))
      (fun _ => S.place_comm p1 p2 hopp _ _) (S.place p2 ((S.pointMeasExp p2.side .Z xz.2).effect b)) S.psiHat

end

end MIPStarRE.QPBT
