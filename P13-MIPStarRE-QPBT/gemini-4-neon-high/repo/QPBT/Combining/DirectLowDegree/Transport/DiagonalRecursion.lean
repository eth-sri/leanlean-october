module

public import QPBT.Combining.DirectLowDegree.Transport.BranchComparison

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.Quantum

noncomputable section

section DirectionCoordinates

variable (D : DirectLdParams)

private lemma directPrefixProjection_succ_of_zero
    (i i' : Fin D.m) (hi : i'.val = i.val + 1)
    (v : Fin D.m → DirectScalarQ D) (hv : v i = 0) :
    directPrefixProjection i v = directPrefixProjection i' v := by
  funext j; unfold directPrefixProjection
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · rw [show j = i from Fin.ext (by omega), hv]
  · rfl

private lemma directPrefixProjection_add_single
    (i i' : Fin D.m) (hi : i.val < i'.val)
    (v : Fin D.m → DirectScalarQ D) (c : DirectScalarQ D) :
    directPrefixProjection i' (v + c • Pi.single i (1 : DirectScalarQ D)) =
      directPrefixProjection i' v := by
  funext j; unfold directPrefixProjection
  split_ifs with hj
  · rfl
  · simp [Pi.single_eq_of_ne (show j ≠ i from fun h => hj (h ▸ hi))]

private lemma directDiagonalIndexOf_prefixProjection_last
    (i : Fin D.m) (hi : i.val + 1 = D.m) (v : Fin D.m → DirectScalarQ D) :
    directDiagonalIndexOf D (directPrefixProjection i v) = i := by
  by_cases hv : v i = 0
  · have hzero : directPrefixProjection i v = 0 := by
      funext j; unfold directPrefixProjection
      split_ifs with hj
      · rfl
      · rw [show j = i from Fin.ext (by omega), hv]; rfl
    rw [hzero]
    have hsupp : ¬ (directionSupport D (0 : Fin D.m → DirectScalarQ D)).Nonempty :=
      fun ⟨j, hj⟩ => (mem_directionSupport D 0 j).mp hj rfl
    simp only [directDiagonalIndexOf, dif_neg hsupp]
    exact Fin.ext (by simp [Fin.val_rev, DirectLdParams.firstIndex]; omega)
  · exact directDiagonalIndexOf_prefixProjection D i v hv

private lemma avgOver_uniform_coord_zero (i i' : Fin D.m) (hi : i.val < i'.val)
    (G : (Fin D.m → DirectScalarQ D) → ℝ) :
    avgOver (uniformDistribution (Fin D.m → DirectScalarQ D))
        (fun v => if v i = 0 then G (directPrefixProjection i' v) else 0) =
      (Fintype.card (DirectScalarQ D) : ℝ)⁻¹ *
        avgOver (uniformDistribution (Fin D.m → DirectScalarQ D))
          (fun v => G (directPrefixProjection i' v)) := by
  classical
  have hshift : ∀ c : DirectScalarQ D,
      (∑ v : Fin D.m → DirectScalarQ D, if v i = c then G (directPrefixProjection i' v) else 0) =
      ∑ v : Fin D.m → DirectScalarQ D, if v i = 0 then G (directPrefixProjection i' v) else 0 := fun c =>
    Fintype.sum_equiv (Equiv.addRight ((-c) • Pi.single i (1 : DirectScalarQ D))) _ _ fun v => by
      rw [Equiv.coe_addRight, directPrefixProjection_add_single D i i' hi]; simp [add_neg_eq_zero]
  have hsum : (∑ v : Fin D.m → DirectScalarQ D, G (directPrefixProjection i' v)) =
      (Fintype.card (DirectScalarQ D) : ℝ) *
        ∑ v : Fin D.m → DirectScalarQ D, if v i = 0 then G (directPrefixProjection i' v) else 0 := by
    calc (∑ v, G (directPrefixProjection i' v))
        = ∑ v, ∑ c : DirectScalarQ D, if v i = c then G (directPrefixProjection i' v) else 0 :=
          Finset.sum_congr rfl fun v _ => by simp
      _ = ∑ c : DirectScalarQ D, ∑ v, if v i = c then G (directPrefixProjection i' v) else 0 :=
          Finset.sum_comm
      _ = ∑ _c : DirectScalarQ D, ∑ v, if v i = 0 then G (directPrefixProjection i' v) else 0 :=
          Finset.sum_congr rfl fun c _ => hshift c
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hq : (Fintype.card (DirectScalarQ D) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avgOver_uniform_eq_inv_card_mul_sum, avgOver_uniform_eq_inv_card_mul_sum, hsum,
    mul_left_comm, ← mul_assoc _ (Fintype.card _ : ℝ), inv_mul_cancel₀ hq, one_mul]

private def restrictedDirectionEquiv (j : Fin D.m) :
    (Fin D.m → DirectScalarQ D) ≃
      (Fin (j.val + 1) → Fq D.toLDTParameters) ×
        (Fin (Fin.rev j).val → DirectScalarQ D) where
  toFun v :=
    (fun c => directScalarEquiv D (v ⟨D.m - 1 - c.val, by have := D.hm; omega⟩),
      fun c => v ⟨c.val, by have := Fin.val_rev j; omega⟩)
  invFun x c :=
    if h : c.val < (Fin.rev j).val then x.2 ⟨c.val, h⟩
    else (directScalarEquiv D).symm
      (x.1 ⟨D.m - 1 - c.val, by have := Fin.val_rev j; omega⟩)
  left_inv v := by
    funext c; dsimp; split_ifs with h
    · rfl
    · simp only [Equiv.symm_apply_apply]
      exact congrArg v (Fin.ext (by dsimp; omega))
  right_inv x := Prod.ext
    (funext fun c => by
      have hc : ¬ D.m - 1 - c.val < (Fin.rev j).val := by have := Fin.val_rev j; omega
      simp only [dif_neg hc, Equiv.apply_symm_apply]
      exact congrArg x.1 (Fin.ext (by dsimp; omega)))
    (funext fun c => by simp [dif_pos c.isLt])

private lemma ldtPointToDirect_extend_restrictedDirectionEquiv (j : Fin D.m)
    (v : Fin D.m → DirectScalarQ D) :
    letI := D.toLDTFieldModel
    ldtPointToDirect D (extendRestrictedDirection j (restrictedDirectionEquiv D j v).1) =
      directPrefixProjection (Fin.rev j) v := by
  letI := D.toLDTFieldModel
  funext c; unfold directPrefixProjection
  by_cases hc : c.val < (Fin.rev j).val
  · rw [if_pos hc, ldtPointToDirect_extendRestrictedDirection_prefix_zero D j _ c hc]
  · have hle : (Fin.rev c).val ≤ j.val := by have := Fin.val_rev j; have := Fin.val_rev c; omega
    rw [if_neg hc]
    simp only [ldtPointToDirect, directPointEquiv_symm_apply, extendRestrictedDirection,
      dif_pos hle, restrictedDirectionEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    exact congrArg v (Fin.ext (by dsimp; have := Fin.val_rev c; omega))

private lemma avgOver_restrictedDiagonalSample_eq (j : Fin D.m)
    (H : (Fin D.m → DirectScalarQ D) → (Fin D.m → DirectScalarQ D) → ℝ) :
    letI := D.toLDTFieldModel
    avgOver (uniformDistribution (RestrictedDiagonalSample D.toLDTParameters j))
        (fun s => H (ldtPointToDirect D s.1)
          (ldtPointToDirect D (extendRestrictedDirection j s.2))) =
      avgOver (uniformDistribution
          ((Fin D.m → DirectScalarQ D) × (Fin D.m → DirectScalarQ D)))
        (fun pv => H pv.1 (directPrefixProjection (Fin.rev j) pv.2)) := by
  letI := D.toLDTFieldModel
  rw [avgOver_uniform_prod (fun u free => H (ldtPointToDirect D u)
      (ldtPointToDirect D (extendRestrictedDirection j free))),
    avgOver_uniform_prod (fun p v => H p (directPrefixProjection (Fin.rev j) v)),
    avgOver_uniform_equiv (directPointEquiv D)]
  refine avgOver_congr _ _ _ fun u => ?_
  rw [← avgOver_uniform_equiv_fst (restrictedDirectionEquiv D j)
    (fun free => H (ldtPointToDirect D u) (ldtPointToDirect D (extendRestrictedDirection j free)))]
  exact avgOver_congr _ _ _ fun v => by
    change H _ _ = H ((directPointEquiv D).symm u) _
    rw [ldtPointToDirect_extend_restrictedDirectionEquiv]

end DirectionCoordinates

private lemma sum_le_two_mul_sum_of_recursion {m : ℕ} (t r : Fin m → ℝ) (q : ℝ)
    (hq : 2 ≤ q) (ht : ∀ i, 0 ≤ t i)
    (hstep : ∀ i i' : Fin m, i'.val = i.val + 1 → t i ≤ r i + q⁻¹ * t i')
    (hlast : ∀ i : Fin m, i.val + 1 = m → t i ≤ r i) :
    ∑ i, t i ≤ 2 * ∑ i, r i := by
  cases m with
  | zero => simp
  | succ n =>
    have hqinv : q⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq
    have hqinv0 : (0 : ℝ) ≤ q⁻¹ := by positivity
    have h1 : ∑ i : Fin n, t i.castSucc ≤ ∑ i : Fin n, r i.castSucc + q⁻¹ * ∑ i : Fin n, t i.succ := by
      calc ∑ i : Fin n, t i.castSucc
          ≤ ∑ i : Fin n, (r i.castSucc + q⁻¹ * t i.succ) :=
            Finset.sum_le_sum fun i _ => hstep i.castSucc i.succ rfl
        _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    have h2 : t (Fin.last n) ≤ r (Fin.last n) := hlast (Fin.last n) rfl
    have h3 : ∑ i : Fin n, t i.succ ≤ ∑ i : Fin (n + 1), t i := by
      rw [Fin.sum_univ_succ]; linarith [ht 0]
    have hT : 0 ≤ ∑ i : Fin (n + 1), t i := Finset.sum_nonneg fun i _ => ht i
    have hsum_t : ∑ i : Fin (n + 1), t i = ∑ i : Fin n, t i.castSucc + t (Fin.last n) :=
      Fin.sum_univ_castSucc t
    have hsum_r : ∑ i : Fin (n + 1), r i = ∑ i : Fin n, r i.castSucc + r (Fin.last n) :=
      Fin.sum_univ_castSucc r
    nlinarith [mul_le_mul_of_nonneg_left h3 hqinv0, mul_le_mul_of_nonneg_right hqinv hT]

private lemma diagonal_sum_le (D : DirectLdParams)
    (dd : (Fin D.m → DirectScalarQ D) → ℝ)
    (rj : Fin D.m → (Fin D.m → DirectScalarQ D) → ℝ)
    (hdd0 : ∀ v, 0 ≤ dd v) (hrj : ∀ i v, 0 ≤ rj i v)
    (hdd : ∀ v, dd v ≤ rj (directDiagonalIndexOf D v) v) :
    ∑ i : Fin D.m, avgOver (uniformDistribution (Fin D.m → DirectScalarQ D))
        (fun v => dd (directPrefixProjection i v)) ≤
      2 * ∑ i : Fin D.m, avgOver (uniformDistribution (Fin D.m → DirectScalarQ D))
        (fun v => rj i (directPrefixProjection i v)) := by
  classical
  have hcard : 2 ≤ Fintype.card (DirectScalarQ D) := Fintype.one_lt_card
  refine sum_le_two_mul_sum_of_recursion _ _ (Fintype.card (DirectScalarQ D) : ℝ)
    (by exact_mod_cast hcard) (fun _ => avgOver_nonneg _ _ fun _ => hdd0 _) ?_ ?_
  · intro i i' hi
    have hsplit : ∀ v, dd (directPrefixProjection i v) =
        (if v i = 0 then 0 else dd (directPrefixProjection i v)) +
        (if v i = 0 then dd (directPrefixProjection i' v) else 0) := fun v => by
      split_ifs with hv
      · rw [zero_add, directPrefixProjection_succ_of_zero D i i' hi v hv]
      · rw [add_zero]
    rw [avgOver_congr _ _ _ hsplit, avgOver_add, avgOver_uniform_coord_zero D i i' (by omega) dd]
    refine add_le_add (avgOver_mono _ _ _ fun v => ?_) le_rfl
    split_ifs with hv
    · exact hrj i _
    · simpa [directDiagonalIndexOf_prefixProjection D i v hv] using hdd (directPrefixProjection i v)
  · intro i hi
    exact avgOver_mono _ _ _ fun v => by
      simpa [directDiagonalIndexOf_prefixProjection_last D i hi v] using hdd (directPrefixProjection i v)

section DiagonalBranches

variable (D : DirectLdParams) (S : Strategy (directLdGame D))
  (hS : S.IsProjective) (r : Fin D.k)

private lemma directDiagonalQuestionOf_ldtDiagonalLineOf_eq
    (p v : Fin D.m → DirectScalarQ D) :
    directDiagonalQuestionOf D (ldtDiagonalLineOf D ⟨p, D.firstIndex, v⟩) =
      (.dline, ⟨lineRepMap v p, directDiagonalIndexOf D v, v⟩) := by
  simp [directDiagonalQuestionOf, ldtDiagonalLineOf, ldtPointToDirect]

private lemma diagonal_branch_le (types : LdType × LdType)
    (famA famB : ∀ j : Fin D.m,
      RestrictedDiagonalSample D.toLDTParameters j →
      SubMeas (Fq D.toLDTParameters) _)
    (dd : (Fin D.m → DirectScalarQ D) → (Fin D.m → DirectScalarQ D) → ℝ)
    (rj : (Fin D.m → DirectScalarQ D) → Fin D.m → (Fin D.m → DirectScalarQ D) → ℝ)
    (hdd0 : ∀ p v, 0 ≤ dd p v) (hrj0 : ∀ p i v, 0 ≤ rj p i v)
    (hterm : ∀ j s,
      letI := D.toLDTFieldModel
      qBipartiteConsDefect (directCoordinateProjStrat D S hS r).state (famA j s) (famB j s) =
        dd (ldtPointToDirect D s.1) (ldtPointToDirect D (extendRestrictedDirection j s.2)))
    (hdd_le : ∀ p v, dd p v ≤ rj p (directDiagonalIndexOf D v) v)
    (hrj_eq : ∀ p i v, rj p i (directPrefixProjection i v) =
      directRejectedMass D S
        (types.1, directLdMap D types.1 ⟨p, i, v⟩)
        (types.2, directLdMap D types.2 ⟨p, i, v⟩)) :
    letI := D.toLDTFieldModel
    (1 / (D.m : ℝ)) * ∑ j : Fin D.m,
        bipartiteConsError (directCoordinateProjStrat D S hS r).state
          (uniformDistribution (RestrictedDiagonalSample D.toLDTParameters j)) (famA j) (famB j) ≤
      2 * directLdBranchRejectionProbability D S types := by
  letI := D.toLDTFieldModel
  have hbranch : directLdBranchRejectionProbability D S types =
      (D.m : ℝ)⁻¹ * avgOver (uniformDistribution (Fin D.m → DirectScalarQ D)) fun p =>
        ∑ i : Fin D.m, avgOver (uniformDistribution (Fin D.m → DirectScalarQ D)) fun v =>
          rj p i (directPrefixProjection i v) := by
    rw [directLdBranchRejectionProbability_eq_avgOver,
      avgOver_uniform_equiv_prod (directLdSpaceIndexEquiv D),
      avgOver_uniform_eq_inv_card_mul_sum, Fintype.card_fin, avgOver_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change avgOver (uniformDistribution ((Fin D.m → DirectScalarQ D) × (Fin D.m → DirectScalarQ D)))
      (fun ab => directRejectedMass D S (types.1, directLdMap D types.1 ⟨ab.1, i, ab.2⟩)
        (types.2, directLdMap D types.2 ⟨ab.1, i, ab.2⟩)) = _
    rw [avgOver_uniform_prod (fun p v => directRejectedMass D S
      (types.1, directLdMap D types.1 ⟨p, i, v⟩) (types.2, directLdMap D types.2 ⟨p, i, v⟩))]
    exact avgOver_congr _ _ _ fun p => avgOver_congr _ _ _ fun v => (hrj_eq p i v).symm
  have hsum : ∑ j : Fin D.m,
        bipartiteConsError (directCoordinateProjStrat D S hS r).state
          (uniformDistribution (RestrictedDiagonalSample D.toLDTParameters j)) (famA j) (famB j) =
      avgOver (uniformDistribution (Fin D.m → DirectScalarQ D)) fun p =>
        ∑ i : Fin D.m, avgOver (uniformDistribution (Fin D.m → DirectScalarQ D)) fun v =>
          dd p (directPrefixProjection i v) := by
    unfold bipartiteConsError
    rw [Finset.sum_congr rfl fun j _ =>
      (avgOver_congr _ _ _ (hterm j)).trans (avgOver_restrictedDiagonalSample_eq D j dd),
      avgOver_sum]
    rw [← Equiv.sum_comp Fin.revPerm (fun i =>
      avgOver (uniformDistribution (Fin D.m → DirectScalarQ D)) fun p =>
        avgOver (uniformDistribution (Fin D.m → DirectScalarQ D)) fun v =>
          dd p (directPrefixProjection i v))]
    exact Finset.sum_congr rfl fun j _ =>
      avgOver_uniform_prod (fun p v => dd p (directPrefixProjection (Fin.rev j) v))
  rw [hbranch, hsum, one_div]
  have hmain := avgOver_mono (uniformDistribution (Fin D.m → DirectScalarQ D)) _ _ fun p =>
    diagonal_sum_le D (dd p) (rj p) (hdd0 p) (hrj0 p) (hdd_le p)
  rw [avgOver_const_mul] at hmain
  calc (D.m : ℝ)⁻¹ * _ ≤ (D.m : ℝ)⁻¹ * (2 * _) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring

theorem directCoordinate_diagonal_line_point_le :
    letI := D.toLDTFieldModel
    (directCoordinateProjStrat D S hS r).diagonalLineLeftPointRightFailureProbability ≤
      2 * directLdBranchRejectionProbability D S (.dline, .point) := by
  letI := D.toLDTFieldModel
  refine diagonal_branch_le D S hS r (.dline, .point)
    (directCoordinateProjStrat D S hS r).diagonalLineAnswerFamilyA
    (directCoordinateProjStrat D S hS r).diagonalPointAnswerFamilyB
    (fun p v => qBipartiteConsDefect (directCoordinateProjStrat D S hS r).state
      (postprocess ((directCoordinateProjStrat D S hS r).diagonalMeasurementA
        (ldtDiagonalLineOf D ⟨p, D.firstIndex, v⟩)).toSubMeas (· zeroCoord))
      ((directCoordinateProjStrat D S hS r).pointMeasurementB (directPointEquiv D p)).toSubMeas)
    (fun p i v => directRejectedMass D S (.dline, ⟨lineRepMap v p, i, v⟩) (directLdPointQuestionOf D p))
    (fun _ _ => qBipartiteConsDefect_nonneg _ _ _)
    (fun _ _ _ => directRejectedMass_nonneg D S _ _)
    (fun j s => by simp [ProjStrat.diagonalLineAnswerFamilyA, ProjStrat.diagonalPointAnswerFamilyB,
      ldtDiagonalLineOf, ldtPointToDirect])
    (fun p v => by
      have h := qBipartiteConsDefect_le_directRejectedMass D S hS
        (directDiagonalQuestionOf D (ldtDiagonalLineOf D ⟨p, D.firstIndex, v⟩))
        (directPointQuestionOf D (directPointEquiv D p))
        (fun a => directDiagonalAnswerReadout D r (ldtDiagonalLineOf D ⟨p, D.firstIndex, v⟩) a zeroCoord)
        (directPointAnswerReadout D r)
        (fun a b => directDiagonalAnswerReadout_zeroCoord_eq_of_win D r _ a b)
      simp only [ProjMeas.postprocess_toSubMeas, SubMeas.postprocess_comp] at h
      refine le_trans ?_ (le_trans h (le_of_eq ?_))
      · simp only [directCoordinateProjStrat, directCoordinatePointMeasurement,
          ProjMeas.postprocess_toSubMeas, SubMeas.postprocess_comp]; exact le_rfl
      · rw [directDiagonalQuestionOf_ldtDiagonalLineOf_eq]; simp [directPointQuestionOf, ldtPointToDirect])
    (fun _ _ _ => rfl)

theorem directCoordinate_diagonal_point_line_le :
    letI := D.toLDTFieldModel
    (directCoordinateProjStrat D S hS r).diagonalPointLeftLineRightFailureProbability ≤
      2 * directLdBranchRejectionProbability D S (.point, .dline) := by
  letI := D.toLDTFieldModel
  refine diagonal_branch_le D S hS r (.point, .dline)
    (directCoordinateProjStrat D S hS r).diagonalPointAnswerFamilyA
    (directCoordinateProjStrat D S hS r).diagonalLineAnswerFamilyB
    (fun p v => qBipartiteConsDefect (directCoordinateProjStrat D S hS r).state
      ((directCoordinateProjStrat D S hS r).pointMeasurementA (directPointEquiv D p)).toSubMeas
      (postprocess ((directCoordinateProjStrat D S hS r).diagonalMeasurementB
        (ldtDiagonalLineOf D ⟨p, D.firstIndex, v⟩)).toSubMeas (· zeroCoord)))
    (fun p i v => directRejectedMass D S (directLdPointQuestionOf D p) (.dline, ⟨lineRepMap v p, i, v⟩))
    (fun _ _ => qBipartiteConsDefect_nonneg _ _ _)
    (fun _ _ _ => directRejectedMass_nonneg D S _ _)
    (fun j s => by simp [ProjStrat.diagonalPointAnswerFamilyA, ProjStrat.diagonalLineAnswerFamilyB,
      ldtDiagonalLineOf, ldtPointToDirect])
    (fun p v => by
      have h := qBipartiteConsDefect_le_directRejectedMass D S hS
        (directPointQuestionOf D (directPointEquiv D p))
        (directDiagonalQuestionOf D (ldtDiagonalLineOf D ⟨p, D.firstIndex, v⟩))
        (directPointAnswerReadout D r)
        (fun b => directDiagonalAnswerReadout D r (ldtDiagonalLineOf D ⟨p, D.firstIndex, v⟩) b zeroCoord)
        (fun a b => directPointAnswerReadout_eq_diagonal_zeroCoord_of_win D r _ a b)
      simp only [ProjMeas.postprocess_toSubMeas, SubMeas.postprocess_comp] at h
      refine le_trans ?_ (le_trans h (le_of_eq ?_))
      · simp only [directCoordinateProjStrat, directCoordinatePointMeasurement,
          ProjMeas.postprocess_toSubMeas, SubMeas.postprocess_comp]; exact le_rfl
      · rw [directDiagonalQuestionOf_ldtDiagonalLineOf_eq]; simp [directPointQuestionOf, ldtPointToDirect])
    (fun _ _ _ => rfl)

end DiagonalBranches

end

end MIPStarRE.QPBT
