/-
Copyright (c) 2026 Shengtong Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shengtong Zhang
-/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring

/-!
# Connected counterexamples to the exact color-critical spectral bound

Join `K_{s,s,s}` to `K₄` by a single bridge. The spectral proof uses two orthogonal
vectors whose Rayleigh quotients already suffice for the claimed gap. We bound the
sum of the top two eigenvalues from below by changing basis in the span of the test
vectors, without computing the eigenvalues of a compression.
-/

noncomputable section

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]

/-- The vertex-indexed spectrum shares its Hermitian certificate with the ordered one. -/
def BN.adjacencyEigenvalues := Matrix.IsHermitian.eigenvalues (G.isHermitian_adjMatrix ℝ)

/-- Ordered adjacency spectrum, counting multiplicity. -/
def BN.adjacencyEigenvalues₀ := Matrix.IsHermitian.eigenvalues₀ (G.isHermitian_adjMatrix ℝ)
def BN.lambda1 [Nonempty V] := BN.adjacencyEigenvalues₀ G ⟨0, Fintype.card_pos⟩
def BN.lambda2 := BN.adjacencyEigenvalues₀ G ⟨1, Fintype.one_lt_card⟩

/-- The vertices of the tripartite graph and the clique. -/
abbrev KKP.BridgeVertex s := Fin 3 × Fin s ⊕ Fin 4

open SimpleGraph KKP Matrix

local notation "L" i:max a => Sum.inl (i, a)

/-- The bridge joins the two zero-coordinate vertices. -/
def KKP.bridgeAdj s : BridgeVertex s → BridgeVertex s → Prop
  | L i _, L j _
  | Sum.inr i, Sum.inr j => i ≠ j
  | L i a, Sum.inr b
  | Sum.inr b, L i a => i.val = 0 ∧ a.val = 0 ∧ b.val = 0

local notation "leftV" => L _ _
local notation "rightV" => Sum.inr _

def KKP.bridgeGraph s := SimpleGraph.mk (bridgeAdj s)
  ⟨fun
    | leftV, leftV | rightV, rightV => fun h => h.symm
    | leftV, rightV | rightV, leftV => (·)⟩
  ⟨fun | leftV | rightV => (· rfl)⟩

local prefix:max "Γ" => bridgeGraph

/-- K₅ with the edge {3,4} removed. -/
def KKP.forbiddenGraph := SimpleGraph.mk
  (fun i j : Fin 5 => i ≠ j ∧ ¬ (3 ≤ i.val ∧ 3 ≤ j.val))
  ⟨fun _ _ h => ⟨h.1.symm, fun k => h.2 ⟨k.2, k.1⟩⟩⟩
  ⟨fun _ h => h.1 rfl⟩

attribute [reducible] bridgeGraph forbiddenGraph

instance KKP.bridgeAdjDecidable s : DecidableRel (Adj Γ s)
  | leftV, leftV
  | rightV, rightV => inferInstanceAs (Decidable (¬_))
  | leftV, rightV
  | rightV, leftV => inferInstanceAs (Decidable (And ..))

-- Expand the edge count and the quadratic forms into the same finite sums before
-- simplification can turn them into neighbor counts or norms. For s = n + 1,
-- `Fin.sum_univ_succ` separates the exceptional zero coordinate from the other n.
attribute [local simp↓] Fintype.sum_prod_type Fin.sum_univ_succ Fin.forall_fin_succ bridgeAdj
  two_mul_card_edgeFinset Finset.card_filter PiLp.inner_apply Matrix.mulVec_apply_eq_sum
  Finset.mul_sum Pi.single_apply LinearMap.IsSymmetric.eigenvectorBasis_apply_self_apply

local notation "E₂" s:max => BN.lambda1 Γ s ^ 2 + BN.lambda2 Γ s ^ 2
local notation "τ" s:max => 4 / 3 * Finset.card (edgeFinset Γ s)

set_option maxHeartbeats 1600000 in
/-- Every graph in the stated range is a connected counterexample, including the exact positive
gap certificate. Forbidden copies are injective edge-preserving maps, hence need not be induced. -/
theorem KKP.connected_counterexample_family s : 3 ≤ s →
    forbiddenGraph.chromaticNumber = 4 ∧
      (∃ i j, forbiddenGraph.Adj i j ∧
        chromaticNumber (forbiddenGraph.deleteEdges {s(i, j)}) < forbiddenGraph.chromaticNumber) ∧
      Connected Γ s ∧ forbiddenGraph.Free Γ s ∧
      Finset.card (edgeFinset Γ s) = 3 * s ^ 2 + 7 ∧
      (656 * s ^ 2 - 1366 * s + 62) /
          (3 * (37 * s - 1) ^ 2) ≤
        E₂ s - τ s ∧ τ s < E₂ s := by
  cases s
  · omega
  rename_i n
  intro
  -- Identify 3 and 4 to color the graph; vertices 0 through 3 form a clique.
  rw [connected_iff_exists_forall_reachable, and_iff_left_of_imp]
  · exact le_antisymm
      (Colorable.chromaticNumber_le ⟨⟨Fin.predAbove 3, by decide⟩⟩)
      (le_chromaticNumber_of_pairwise_adj (by simp) Fin.castSucc (by
        intro
        grind))
  -- After deleting {0,1}, we can identify 0 and 1 as well.
  intro hc
  refine ⟨⟨0, 1, by decide, hc.symm ▸ ENat.lt_natCast_add_one_iff.mpr
    (Colorable.chromaticNumber_le ⟨⟨Fin.predAbove 0 ∘ Fin.predAbove 3, by decide⟩⟩)⟩,
    ⟨Sum.inr 0, ?_⟩, ?_, ?_⟩
  · -- Cross the bridge, then visit the part following the destination part modulo 3.
    rintro (x | k)
    trans L (x.1 + 1) 0
    trans L 0 0
    all_goals grind [Adj.reachable, Reachable.rfl, bridgeAdj.eq_def]
  · -- No triangle can straddle the bridge; the left side has only three parts
    -- and the right only four vertices. Expand the constraints on the five images.
    rintro ⟨⟨f, e⟩, hf⟩
    simp at e hf
    grind (splits := 20)
  rw [and_iff_left_of_imp]
  · -- Count ordered pairs: 6s² in the tripartite graph, 12 in the clique, 2 across.
    apply Nat.eq_of_mul_eq_mul_left zero_lt_two
    simp
    ring
  intro hm
  rify [hm] at *
  let r : ℝ := n + 1
  let d := 15660 * r + 435 * n
  -- Expanding in n makes positivity of the denominator apparent to `field_simp`.
  ring_nf
  field_simp

  -- Write X, Y for the top two eigenvalues, d = 435(37r − 1), e = 49590r − 2106.
  -- We will show that p = d(X − 2r) and p + q = d(X + Y − 2r) − e are nonnegative.
  let p := d * (BN.lambda1 Γ n.succ - 2 * r)
  let q := d * BN.lambda2 Γ n.succ - 49590 * r + 2106
  let hA := isSymmetric_toEuclideanLin_iff.mpr (isHermitian_adjMatrix ℝ Γ n.succ)
  let coords := OrthonormalBasis.repr (hA.eigenvectorBasis finrank_euclideanSpace)
  -- In the ordered eigenbasis, every nonzero coordinate contributes at most
  -- λⱼ times its square, provided the preceding coordinates vanish.
  have ray j x (hz : ∀ i, coords x i = 0 ∨ j ≤ i := by simp <;> grind) :
      inner ℝ x (toEuclideanLin (adjMatrix ℝ Γ n.succ) x) ≤
        hA.eigenvalues finrank_euclideanSpace j * inner ℝ x x := by
    simp [↓← coords.inner_map_map]
    gcongr 1 with i
    cases hz i <;> simp_all [coords]
    nlinarith [hA.eigenvalues_antitone finrank_euclideanSpace ‹_›]

  -- u indicates the left side. The part sums of v are −12r, 6r, 6r, so v ⟂ u.
  -- On the clique v is −117r at the bridge and −105r elsewhere. These weights give
  -- squared norms 3r, 3dr and adjacency quadratic forms 6r², 3er, respectively.
  let u := WithLp.toLp 2 (Sum.elim 1 0 : BridgeVertex n.succ → ℝ)
  let v := 6 • u - WithLp.toLp 2
    (r • Pi.single 0 39 - Pi.single 0 21 ∘ Prod.fst ⊕ᵥ r • (105 + Pi.single 0 12))
  -- a u − b v is nonzero and kills coordinate zero, even if b = 0.
  let b := coords u 0
  let a := if b = 0 then 1 else coords v 0
  have := ray 0 u
  have := ray ⟨1, Fintype.one_lt_card⟩ (a • u - b • v)
  have := ray 0 (d • b • u + a • v)
  simp_all [u, v]
  -- The last vector is orthogonal to the preceding one. Add its bound to d times
  -- the preceding bound: the mixed terms cancel. Cancel the common positive factor
  -- to get the trace bound.
  replace : 0 ≤ p + q := by
    nlinarith! [show 0 < r * (a ^ 2 + d * b ^ 2) by
      unfold a
      split <;> positivity]
  -- The first bound gives X ≥ 2r ≥ e/d. Thus X² + Y² ≥ (2r)² + (e/d)²:
  -- after scaling by d² the difference is p² + q² + 2(2rd − e)p + 2e(p + q).
  -- Splitting on p ≤ q lets nlinarith use both (p + q)² and (p − q)².
  by_cases p ≤ q <;> constructor <;> nlinarith!

/-- The edge counts of the connected counterexamples are unbounded. -/
theorem KKP.unbounded_connected_counterexamples B :
    ∃ s, 3 ≤ s ∧ B ≤ Finset.card (edgeFinset Γ s) ∧
      Connected Γ s ∧ forbiddenGraph.Free Γ s ∧
      τ s < E₂ s :=
  ⟨B + 3, by grind [connected_counterexample_family, Nat.le_pow]⟩
