/-
The definitions `BN.adjacencyEigenvalues`, `BN.adjacencyEigenvalues₀`, `BN.lambda1` and `BN.lambda2`
are taken from the BN project:
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license.
Authors: Shengtong Zhang
-/
import Mathlib

/-!
# Connected counterexamples to the exact color-critical spectral bound

`F = K₅ - e` has chromatic number four and a critical edge. The graph `⧉` made of `K_{s,s,s}` and `K₄`
joined by one bridge is connected and `F`-free, has `m = 3s² + 7` edges, and satisfies
`λ₁² + λ₂² > 4m/3` for every `s ≥ 3`, with an explicit gap.

The spectral input is `BN.key`: no adjacency eigenvalue lies strictly between `λ₂` and `λ₁`, so the
quadratic form `⟪(λ₁ - T) y, (b - a T) y⟫` is nonnegative as soon as `a λ₂ ≤ b`. It is applied to `y = T x`
for two very simple vectors `x`. The indicator of `K_{s,s,s}` gives a lower bound for `λ₁` (take `a = 0`,
`b = 1`). The vector with entry `1` at the end of the bridge in `K_{s,s,s}` and `s + 3` on `K₄` gives
`(37 s - 1) λ₂ > 114 s - 6`.
-/

set_option maxHeartbeats 8000000
-- The notations below deliberately refer to the ambient `G` or `s`, and `sides` binds `i j a b`.
set_option hygiene false
open RealInnerProductSpace
noncomputable section
variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Adjacency eigenvalues indexed by vertices, counting algebraic multiplicity. -/
def BN.adjacencyEigenvalues := Matrix.IsHermitian.eigenvalues $ G.isHermitian_adjMatrix ℝ
/-- Adjacency eigenvalues in nonincreasing order, with multiplicity. -/
def BN.adjacencyEigenvalues₀ := Matrix.IsHermitian.eigenvalues₀ $ G.isHermitian_adjMatrix ℝ
/-- The largest adjacency eigenvalue. -/
def BN.lambda1 [Nonempty V] := adjacencyEigenvalues₀ G ⟨0, Fintype.card_pos⟩
variable [Nontrivial V]
/-- The second largest ordered adjacency eigenvalue. -/
def BN.lambda2 := adjacencyEigenvalues₀ G ⟨1, Fintype.one_lt_card⟩

/-- The adjacency operator. -/
notation "𝕋" => Matrix.toEuclideanLin $ G.adjMatrix ℝ
/-- No adjacency eigenvalue `μ` lies strictly between `λ₂` and `λ₁`. Hence `(λ₁ - μ) (b - a μ) ≥ 0` for all
of them when `a λ₂ ≤ b`, and expanding `y` in an eigenbasis gives the inequality on the right. This holds
for every `y`; by default `y` is the image of `x` under the adjacency operator, which damps the unwanted
eigencomponents of a crude test vector `x`. -/
theorem BN.key a b x (y := 𝕋 $ .toLp _ x) : b < Nat.cast a * lambda2 G ∨
    0 ≤ ⟪lambda1 G • y - 𝕋 y, b • y - a • 𝕋 y⟫ := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.2 $ G.isHermitian_adjMatrix ℝ
  by_contra!
  apply this.2.not_ge
  simp [← (hT.eigenvectorBasis finrank_euclideanSpace).repr.inner_map_map, PiLp.inner_apply, hT.eigenvectorBasis_apply_self_apply]
  apply Finset.sum_nonneg
  intro i _
  -- The `λ₁` term vanishes; for `i > 0` both factors are nonnegative.
  cases i.1.eq_zero_or_pos
  simp_all
  nlinarith!
  ring_nf
  nlinarith! [mul_add_mul_le_mul_add_mul (hT.eigenvalues_antitone finrank_euclideanSpace i.zero_le) $ this.1.trans' $ monotone_mul_left_of_nonneg a.cast_nonneg $ hT.eigenvalues_antitone _ ‹_›]

/-- Three parts of size `s`, together with four clique vertices. -/
abbrev KKP.BridgeVertex s := Fin 3 × Fin s ⊕ Fin 4
/-- The vertex `a` of the `i`-th part, used as a pattern. -/
notation "𝕃" => .inl (i, a)
/-- Case split on two vertices: `x` if they are on the same side of the bridge, `y` if not. -/
notation:0 x "sides" y => fun
  | 𝕃, .inl (j, _) | .inr i, .inr j => x
  | 𝕃, .inr b | .inr b, 𝕃 => y
/-- Tripartite adjacency, clique adjacency, and the unique zero-coordinate bridge. -/
def KKP.bridgeAdj s : BridgeVertex s → BridgeVertex s → Prop :=
  i ≠ j sides i.val = 0 ∧ a.val = 0 ∧ b.val = 0
/-- The literal simple graph in the counterexample family. -/
def KKP.bridgeGraph s := SimpleGraph.mk (bridgeAdj s) ⟨(Ne.symm ·) sides (·)⟩ ⟨fun | 𝕃 | .inr _ => (· rfl)⟩
/-- The complete graph on five vertices with only the edge `{3,4}` removed. -/
def KKP.forbiddenGraph := SimpleGraph.mk (fun i j : Fin 5 => i ≠ j ∧ ¬ (3 ≤ i.val ∧ 3 ≤ j.val))
  ⟨fun _ _ h => ⟨h.1.symm, fun k => h.2 ⟨k.2, k.1⟩⟩⟩ ⟨fun _ h => h.1 rfl⟩
attribute [reducible] KKP.bridgeGraph KKP.forbiddenGraph
/-- The graph of the family, for the ambient parameter `s`. -/
notation "⧉" => KKP.bridgeGraph s
instance KKP.bridgeAdjDecidable : DecidableRel ⧉.Adj :=
  (fast_instance% instDecidableNot) sides fast_instance% instDecidableAnd
attribute [simp] KKP.bridgeAdj Fintype.sum_prod_type Fin.sum_univ_succ Matrix.mulVec_eq_sum PiLp.inner_apply
  Fin.forall_fin_succ SimpleGraph.connected_iff_exists_forall_reachable
  Finset.sum_add_distrib mul_add mul_sub add_mul sub_mul NeZero.pos Pi.le_def ite_apply
/-- The threshold `4m/3`. -/
notation "𝕄" => 4 / 3 * ⧉.edgeFinset.card
/-- The sum of the squares of the two largest eigenvalues. -/
notation "𝕊" => BN.lambda1 ⧉ ^ 2 + BN.lambda2 ⧉ ^ 2
/-- The multiplier of `λ₂` in the certificate. -/
notation "𝔸" => 37 * s - 1

/-- Every graph in the stated range is a connected counterexample, including the exact positive
gap certificate. Forbidden copies are injective edge-preserving maps, hence need not be induced. -/
theorem KKP.connected_counterexample_family s : 3 ≤ s →
    forbiddenGraph.chromaticNumber = 4 ∧
      (∃ i j, forbiddenGraph.Adj i j ∧
        (forbiddenGraph.deleteEdges {s(i, j)}).chromaticNumber < forbiddenGraph.chromaticNumber) ∧
      ⧉.Connected ∧ forbiddenGraph.Free ⧉ ∧ ⧉.edgeFinset.card = 3 * s ^ 2 + 7 ∧
      (656 * s ^ 2 - 1366 * s + 62) / (3 * 𝔸 ^ 2) ≤ 𝕊 - 𝕄 ∧ 𝕄 < 𝕊 := by
  intro hs
  have := NeZero.of_ge hs
  have := ⧉.two_mul_card_edgeFinset
  let := @RelHom.instFintype
  -- The lower bound for `λ₁`.
  have := BN.key ⧉ 0 1 $ Sum.elim 1 0
  -- Reduce the chromatic claims to enumerating colorings (with the computable instance above):
  -- `4 ≤ χ` says that every four-coloring is onto.
  rw [(SimpleGraph.chromaticNumber_eq_iff_forall_surjective $ Fintype.card_pos_iff.1 ?_).2]
  constructor
  rfl
  simp_rw [lt_iff_not_ge, SimpleGraph.le_chromaticNumber_iff_forall_surjective]
  -- Evaluate the edge count and the bound for `λ₁`, and simplify the remaining claims.
  simp_all [↓Finset.card_filter, -Finset.sum_boole]
  and_intros
  any_goals decide
  -- Connectedness.
  have := ⧉.adj_le_reachable
  cases s <;> simp_all
  grind [SimpleGraph.Reachable.trans]
  -- No copy of the forbidden graph. (The first `simp_all` frees adjacency from its dependents.)
  constructor
  rintro ⟨⟨⟩⟩
  simp_all
  simp_all
  grind (splits := 30)
  -- Edge count.
  lia
  -- Spectral gap: either `λ₂` is as large as claimed, or `BN.key` contradicts `2 s ≤ λ₁`. What remains are
  -- polynomial inequalities in `s`, `λ₁` and `λ₂`, including that intermediate bound.
  all_goals
    cases BN.key ⧉ 𝔸 (114 * s - 6) $ Sum.elim (Pi.single 0 1) $ s + 3
    all_goals
      norm_num at *
      have := s.le_mul_self
      rify at *
      suffices : s ≤ BN.lambda1 ⧉ - s
  apply div_le_of_le_mul₀
  all_goals nlinarith [mul_add_mul_le_mul_add_mul hs this]

/-- The connected counterexamples have arbitrarily large edge counts. This defeats the
“sufficiently large” quantifier in the exact color-critical inequality. -/
theorem KKP.unbounded_connected_counterexamples B :
    ∃ s, 3 ≤ s ∧ B ≤ ⧉.edgeFinset.card ∧ ⧉.Connected ∧ forbiddenGraph.Free ⧉ ∧ 𝕄 < 𝕊 := by
  have := connected_counterexample_family $ B + 3
  grind
