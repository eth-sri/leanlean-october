module
public import Mathlib
@[expose] public section

noncomputable section
variable {V} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def BN.adjacencyEigenvalues := (G.isHermitian_adjMatrix ℝ).eigenvalues
def BN.adjacencyEigenvalues₀ := (G.isHermitian_adjMatrix ℝ).eigenvalues₀
def BN.lambda1 [Nonempty V] := BN.adjacencyEigenvalues₀ G ⟨0, Fintype.card_pos⟩
def BN.lambda2 [Nontrivial V] := BN.adjacencyEigenvalues₀ G ⟨1, Fintype.one_lt_card⟩
end

abbrev KKP.BridgeVertex s := (Fin 3 × Fin s) ⊕ Fin 4

def KKP.bridgeAdj s : KKP.BridgeVertex s → KKP.BridgeVertex s → Prop
  | Sum.inl (i, _), Sum.inl (j, _) => i ≠ j
  | Sum.inr a, Sum.inr b => a ≠ b
  | Sum.inl (i, a), Sum.inr b => i.val = 0 ∧ a.val = 0 ∧ b.val = 0
  | Sum.inr b, Sum.inl (i, a) => i.val = 0 ∧ a.val = 0 ∧ b.val = 0

def KKP.bridgeGraph s : SimpleGraph (KKP.BridgeVertex s) where
  Adj := KKP.bridgeAdj s
  symm := ⟨fun
    | Sum.inl (_, _), Sum.inl (_, _) => fun h => Ne.symm h
    | Sum.inr _, Sum.inr _ => fun h => Ne.symm h
    | Sum.inl (_, _), Sum.inr _ => fun h => h
    | Sum.inr _, Sum.inl (_, _) => fun h => h⟩
  loopless := ⟨fun
    | Sum.inl (_, _) => fun h => h rfl
    | Sum.inr _ => fun h => h rfl⟩

instance KKP.bridgeAdjDecidable s : DecidableRel (KKP.bridgeGraph s).Adj
  | Sum.inl (_, _), Sum.inl (_, _) => inferInstanceAs (Decidable (_ ≠ _))
  | Sum.inr _, Sum.inr _ => inferInstanceAs (Decidable (_ ≠ _))
  | Sum.inl (_, _), Sum.inr _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | Sum.inr _, Sum.inl (_, _) => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def KKP.forbiddenGraph : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ ¬ (3 ≤ i.val ∧ 3 ≤ j.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hji => h.2 ⟨hji.2, hji.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel KKP.forbiddenGraph.Adj | _, _ => instDecidableAnd

theorem KKP.connected_counterexample_family s (hs : 3 ≤ s) :
    KKP.forbiddenGraph.chromaticNumber = 4 ∧
      (∃ i j, KKP.forbiddenGraph.Adj i j ∧
        (KKP.forbiddenGraph.deleteEdges {s(i, j)}).chromaticNumber < KKP.forbiddenGraph.chromaticNumber) ∧
      (KKP.bridgeGraph s).Connected ∧ KKP.forbiddenGraph.Free (KKP.bridgeGraph s) ∧
      (KKP.bridgeGraph s).edgeFinset.card = 3 * s ^ 2 + 7 ∧
      (656 * (s : ℝ) ^ 2 - 1366 * s + 62) / (3 * (37 * s - 1) ^ 2) ≤
        BN.lambda1 (KKP.bridgeGraph s) ^ 2 + BN.lambda2 (KKP.bridgeGraph s) ^ 2 -
          4 / 3 * (KKP.bridgeGraph s).edgeFinset.card ∧
      4 / 3 * (KKP.bridgeGraph s).edgeFinset.card <
        BN.lambda1 (KKP.bridgeGraph s) ^ 2 + BN.lambda2 (KKP.bridgeGraph s) ^ 2 := by
  have : NeZero s := ⟨by omega⟩
  set G := KKP.bridgeGraph s
  suffices hχ : _ from ⟨hχ, ⟨0, 1, by decide, hχ ▸ (SimpleGraph.Colorable.chromaticNumber_le
      ⟨⟨Fin.predAbove 0 ∘ Fin.predAbove 3, by decide⟩⟩).trans_lt (by norm_num)⟩,
    by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      use Sum.inl 0
      rintro (p | b)
      by_cases p.1 = 0
      trans Sum.inl 1
      rotate_right
      by_cases b = 0
      swap
      trans Sum.inr 0
      all_goals
        apply SimpleGraph.Adj.reachable
        simp_all [KKP.bridgeGraph, KKP.bridgeAdj, eq_comm],
    by
      rintro ⟨f⟩
      have := fun i j => f.toHom.map_rel (a := i) (b := j)
      have := f.injective
      simp [Fin.forall_fin_succ, Function.Injective, KKP.forbiddenGraph, KKP.bridgeGraph,
        KKP.bridgeAdj] at *
      grind (splits := 20) [Fin.val_inj],
    by
      suffices hcard : _ from ⟨hcard, by
        have hsr : (3 : ℝ) ≤ s := Nat.ofNat_le_cast.2 hs
        set D : ℝ := 37 * s - 1
        have hD : 0 < D := by linarith
        suffices hgap : _ from ⟨hgap, by
          apply sub_pos.1
          apply hgap.trans_lt'
          apply div_pos
          nlinarith only [hsr]
          positivity⟩
        have hA := G.isHermitian_adjMatrix ℝ
        let B : ℝ := 114 * s - 6
        let Q α β := 6 * s * α ^ 2 + 6 * α * β + B * β ^ 2
        let N α β := 3 * α ^ 2 + D * β ^ 2
        let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
        let e := hT.eigenvectorBasis finrank_euclideanSpace
        let T := @WithLp.toLp 2 (KKP.BridgeVertex s → ℝ)
        let u := T (Sum.elim 1 0)
        let v := T (Sum.elim
          (fun p => if p.1 = 0 then (if p.2 = 0 then s else 0) + -1 else 0) (3 * s))
        have hray α β {t k} (hk : ∀ i < k, inner ℝ (e i) (α • u + β • v) = 0)
            (hN : 0 < N α β) (ht : t * N α β ≤ 2 * D * Q α β) : t ≤ 2 * D * hA.eigenvalues₀ k := by
          suffices Q α β ≤ hA.eigenvalues₀ k * N α β by nlinarith
          let x := α • u + β • v
          apply le_of_mul_le_mul_left (a := ↑s)
          suffices inner ℝ x ((G.adjMatrix ℝ).toEuclideanLin x) ≤ hA.eigenvalues₀ k * inner ℝ x x by
            convert this using 1
            all_goals
              simp_rw [PiLp.inner_apply]
              simp +zetaDelta [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix, KKP.bridgeGraph,
                KKP.bridgeAdj, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ,
                Fin.val_eq_zero_iff, Finset.filter_eq', sq, add_mul, mul_add,
                Finset.sum_add_distrib]
              ring
          rw [← e.sum_inner_mul_inner, ← e.sum_inner_mul_inner x x, Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i _
          rw [← hT, hT.apply_eigenvectorBasis, real_inner_smul_left, real_inner_comm,
            mul_left_comm, ← sq]
          rcases lt_or_ge i k with h | h
          simp [x, hk i h]
          gcongr
          exact hA.eigenvalues₀_antitone h
          positivity
        let C := 2 * s * D - B
        let P := C + 2 * B
        let R := Real.sqrt (C ^ 2 + 12 * D)
        let K := C + R
        have hC : 0 < C := by
          dsimp +zetaDelta
          nlinarith only [hsr]
        have hR2 : R ^ 2 = _ := Real.sq_sqrt (by positivity)
        let p := inner ℝ (e 0) u
        let α := if p = 0 then 1 else -inner ℝ (e 0) v
        rw [hcard, le_sub_iff_add_le]
        trans (P ^ 2 + R ^ 2) / (2 * D ^ 2)
        apply le_of_eq
        grind
        rw [div_le_iff₀]
        nlinarith only [show 0 ≤ R from Real.sqrt_nonneg _,
          show P + R ≤ 2 * D * BN.lambda1 G by
            apply hray K 6
            grind
            unfold N
            positivity
            apply le_of_eq
            grind,
          show P - R ≤ 2 * D * BN.lambda2 G by
            apply hray α p
            grind [inner_add_right, real_inner_smul_right]
            unfold N α
            split_ifs
            positivity
            positivity
            apply le_of_sub_nonneg
            apply nonneg_of_mul_nonneg_right
            rw [show K * _ = 3 * (K * α + 2 * D * p) ^ 2 by grind]
            all_goals positivity,
          show R ≤ P by
            unfold P B D at *
            nlinarith only [hR2, hC, hsr]]
        positivity⟩
      apply Nat.mul_left_cancel two_pos
      simp_rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.degree,
        SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three,
        Fin.sum_univ_four, KKP.bridgeGraph, KKP.bridgeAdj, Fin.val_eq_zero_iff]
      simp [Finset.sum_add_distrib]
      ring⟩
  apply le_antisymm
  exact SimpleGraph.Colorable.chromaticNumber_le ⟨⟨Fin.predAbove 3, by decide⟩⟩
  apply SimpleGraph.le_chromaticNumber_of_pairwise_adj _ Fin.castSucc
  unfold Pairwise
  decide
  simp

theorem KKP.unbounded_connected_counterexamples B :
    ∃ s, 3 ≤ s ∧ B ≤ (KKP.bridgeGraph s).edgeFinset.card ∧
      (KKP.bridgeGraph s).Connected ∧ KKP.forbiddenGraph.Free (KKP.bridgeGraph s) ∧
      4 / 3 * (KKP.bridgeGraph s).edgeFinset.card <
        BN.lambda1 (KKP.bridgeGraph s) ^ 2 + BN.lambda2 (KKP.bridgeGraph s) ^ 2 := by
  use B + 3
  grind [KKP.connected_counterexample_family, Nat.le_self_pow]
