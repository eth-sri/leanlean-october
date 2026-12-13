module

public import PottsDiscontinuity.TorusLoops.LoopIncidence

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.TorusLoops.Bipartite

open scoped Classical

variable {E P D : Type*} [Fintype E] [Fintype P] [Fintype D]

/-!
# Conserved flows on a bipartite indexed graph

Edges are indexed independently of their endpoint pairs, so parallel edges are
retained. A circulation space of dimension at most one forces every nonzero
circulation to have degree at most two on its support.
-/

def incidence (p : E → P) (d : E → D) : Matrix (P ⊕ D) E ℚ := 
  fun v e => (if v = Sum.inl (p e) then 1 else 0) -
    (if v = Sum.inr (d e) then 1 else 0)

def boundary (p : E → P) (d : E → D) : (E → ℚ) →ₗ[ℚ] (P ⊕ D → ℚ) := Matrix.toLin' (incidence p d)

def coboundary (p : E → P) (d : E → D) : (P ⊕ D → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun a e := a (.inl (p e)) - a (.inr (d e))
  map_add' _ _ := by ext; simp [Pi.add_apply]; ring
  map_smul' _ _ := by ext; simp [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [Fintype P] [Fintype D] in
theorem boundary_inl (p : E → P) (d : E → D) (f : E → ℚ) (v : P) :
    boundary p d f (.inl v) = ∑ e with p e = v, f e := by
  simp [boundary, incidence, Matrix.toLin'_apply, Matrix.mulVec, eq_comm,
    Finset.sum_filter, dotProduct]

omit [Fintype P] [Fintype D] in
theorem boundary_inr (p : E → P) (d : E → D) (f : E → ℚ) (v : D) :
    boundary p d f (.inr v) = -(∑ e with d e = v, f e) := by
  simp [boundary, incidence, Matrix.toLin'_apply, Matrix.mulVec, eq_comm, Finset.sum_filter, Finset.sum_neg_distrib, dotProduct]

omit [Fintype E] in
theorem coboundary_eq_transpose (p : E → P) (d : E → D) :
    coboundary p d = Matrix.toLin' (incidence p d).transpose := by
  apply LinearMap.ext
  intro a
  funext e
  change a (.inl (p e)) - a (.inr (d e)) = ∑ v, incidence p d v e * a v
  simp [incidence, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem rank_boundary_eq_coboundary (p : E → P) (d : E → D) :
    Module.finrank ℚ (LinearMap.range (boundary p d)) =
      Module.finrank ℚ (LinearMap.range (coboundary p d)) := by
  rw [coboundary_eq_transpose]
  exact (Matrix.rank_transpose _).symm

def constantKernel (p : E → P) (d : E → D) : ℚ →ₗ[ℚ] LinearMap.ker (coboundary p d) where
  toFun a := ⟨fun _ => a, by ext; exact sub_self a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem card_edges_le_vertices (p : E → P) (d : E → D) (v₀ : P)
    (hker : Module.finrank ℚ (LinearMap.ker (boundary p d)) ≤ 1) :
    Fintype.card E ≤ Fintype.card P + Fintype.card D := by
  have hinj : Function.Injective (constantKernel p d) := by
    intro a b hab
    exact congrFun (congrArg Subtype.val hab) (.inl v₀)
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_self] at hk
  have hb := LinearMap.finrank_range_add_finrank_ker (boundary p d)
  have hc := LinearMap.finrank_range_add_finrank_ker (coboundary p d)
  rw [Module.finrank_pi, rank_boundary_eq_coboundary] at hb
  rw [Module.finrank_pi, Fintype.card_sum] at hc
  omega

abbrev SupportEdge (f : E → ℚ) := {e : E // f e ≠ 0}
abbrev SupportPrimal (p : E → P) (f : E → ℚ) := {v : P // ∃ e, f e ≠ 0 ∧ p e = v}
abbrev SupportDual (d : E → D) (f : E → ℚ) := {v : D // ∃ e, f e ≠ 0 ∧ d e = v}

local instance supportEdgeFintype (f : E → ℚ) : Fintype (SupportEdge f) := Fintype.ofFinite _

local instance supportDualFintype (d : E → D) (f : E → ℚ) :
    Fintype (SupportDual d f) := Fintype.ofFinite _

def supportPrimalEndpoint (p : E → P) (f : E → ℚ) (e : SupportEdge f) : SupportPrimal p f :=
  ⟨p e.val, e.val, e.property, rfl⟩

def supportDualEndpoint (d : E → D) (f : E → ℚ) (e : SupportEdge f) : SupportDual d f :=
  ⟨d e.val, e.val, e.property, rfl⟩

def supportExtension (f : E → ℚ) : (SupportEdge f → ℚ) →ₗ[ℚ] (E → ℚ) := by
  exact
    { toFun := fun a e => if he : f e ≠ 0 then a ⟨e, he⟩ else 0
      map_add' := by intro a b; ext e; by_cases he : f e = 0 <;> simp [he]
      map_smul' := by intro c a; ext e; by_cases he : f e = 0 <;> simp [he] }

omit [Fintype E] in
@[simp] theorem supportExtension_apply (f : E → ℚ) (a : SupportEdge f → ℚ)
    (e : SupportEdge f) : supportExtension f a e.val = a e := by
  simp [supportExtension, e.property]

omit [Fintype E] in
theorem supportExtension_injective (f : E → ℚ) : Function.Injective (supportExtension f) := by
  intro a b hab
  funext e
  simpa using congrFun hab e.val

theorem sum_supportExtension (f : E → ℚ) (a : SupportEdge f → ℚ) (k : E → ℚ) :
    ∑ e : E, k e * supportExtension f a e =
      ∑ e : SupportEdge f, k e.val * a e := by
  have he : ∑ e : SupportEdge f, k e.val * a e =
      ∑ e : SupportEdge f, k e.val * supportExtension f a e.val := by simp
  rw [he, ← Finset.sum_subtype (Finset.univ.filter fun e => f e ≠ 0)
    (by intro e; simp) (fun e => k e * supportExtension f a e), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hf : f e = 0 <;> simp [supportExtension, hf]

omit [Fintype P] [Fintype D] in
theorem boundary_supportExtension_active (p : E → P) (d : E → D) (f : E → ℚ)
    (a : SupportEdge f → ℚ) (v : SupportPrimal p f ⊕ SupportDual d f) :
    boundary p d (supportExtension f a) (Sum.map Subtype.val Subtype.val v) =
      boundary (supportPrimalEndpoint p f) (supportDualEndpoint d f) a v := by
  change ∑ e, incidence p d (Sum.map Subtype.val Subtype.val v) e * supportExtension f a e = _
  rw [sum_supportExtension]
  apply Finset.sum_congr rfl
  intro e _
  cases v <;> simp [incidence, supportPrimalEndpoint, supportDualEndpoint, Subtype.ext_iff]

omit [Fintype P] [Fintype D] in
theorem supportExtension_mem_kernel (p : E → P) (d : E → D) (f : E → ℚ)
    (a : LinearMap.ker (boundary (supportPrimalEndpoint p f) (supportDualEndpoint d f))) :
    supportExtension f a.val ∈ LinearMap.ker (boundary p d) := by
  ext v
  cases v with
  | inl v =>
    by_cases hv : ∃ e, f e ≠ 0 ∧ p e = v
    · exact (boundary_supportExtension_active p d f a.val (.inl ⟨v, hv⟩)).trans
        (congrFun a.property (.inl ⟨v, hv⟩))
    · change ∑ e, incidence p d (.inl v) e * supportExtension f a.val e = 0
      rw [sum_supportExtension]
      apply Finset.sum_eq_zero
      grind [incidence]
  | inr v =>
    by_cases hv : ∃ e, f e ≠ 0 ∧ d e = v
    · exact (boundary_supportExtension_active p d f a.val (.inr ⟨v, hv⟩)).trans
        (congrFun a.property (.inr ⟨v, hv⟩))
    · change ∑ e, incidence p d (.inr v) e * supportExtension f a.val e = 0
      rw [sum_supportExtension]
      apply Finset.sum_eq_zero
      grind [incidence]

def supportKernelExtension (p : E → P) (d : E → D) (f : E → ℚ) :
    LinearMap.ker (boundary (supportPrimalEndpoint p f) (supportDualEndpoint d f)) →ₗ[ℚ]
      LinearMap.ker (boundary p d) where
  toFun a := ⟨supportExtension f a.val, supportExtension_mem_kernel p d f a⟩
  map_add' a b := Subtype.ext ((supportExtension f).map_add a.val b.val)
  map_smul' c a := Subtype.ext ((supportExtension f).map_smul c a.val)

theorem support_card_le_active_vertices (p : E → P) (d : E → D) (f : E → ℚ)
    (hker : Module.finrank ℚ (LinearMap.ker (boundary p d)) ≤ 1)
    (e₀ : E) (he₀ : f e₀ ≠ 0) :
    Fintype.card (SupportEdge f) ≤
      Fintype.card (SupportPrimal p f) + Fintype.card (SupportDual d f) := by
  have hi : Function.Injective (supportKernelExtension p d f) := by
    intro a b hab
    simpa using supportExtension_injective f (congrArg Subtype.val hab)
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  exact card_edges_le_vertices (supportPrimalEndpoint p f) (supportDualEndpoint d f)
    ⟨p e₀, e₀, he₀, rfl⟩ (hk.trans hker)

omit [Fintype P] [Fintype D] in
theorem supportRestriction_mem_kernel (p : E → P) (d : E → D) (f : E → ℚ)
    (hf : f ∈ LinearMap.ker (boundary p d)) :
    (fun e : SupportEdge f => f e.val) ∈
      LinearMap.ker (boundary (supportPrimalEndpoint p f) (supportDualEndpoint d f)) := by
  have he : supportExtension f (fun e : SupportEdge f => f e.val) = f := by
    ext e
    by_cases hh : f e = 0 <;> simp [supportExtension, hh]
  ext v
  rw [← boundary_supportExtension_active, he]
  exact congrFun hf _

private theorem two_le_card_zero_sum {X : Type*} (s : Finset X) (a : X → ℚ)
    (hs : s.Nonempty) (ha : ∀ x ∈ s, a x ≠ 0) (hz : ∑ x ∈ s, a x = 0) : 2 ≤ s.card := by
  by_contra hn
  have hc : s.card = 1 := by grind
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
  simp_all

omit [Fintype P] [Fintype D] in
theorem support_primal_degree_pos (p : E → P) (d : E → D) (f : E → ℚ)
    (hf : f ∈ LinearMap.ker (boundary p d)) (v : SupportPrimal p f) :
    2 ≤ (Finset.univ.filter fun e : SupportEdge f => supportPrimalEndpoint p f e = v).card := by
  have hz := congrFun (supportRestriction_mem_kernel p d f hf) (.inl v)
  rw [boundary_inl] at hz
  simp [Pi.zero_apply] at hz
  refine two_le_card_zero_sum
    (Finset.univ.filter fun e : SupportEdge f => supportPrimalEndpoint p f e = v)
    (fun e : SupportEdge f => f e.val) ?_ ?_ ?_
  · obtain ⟨e, he, hp⟩ := v.property
    refine ⟨⟨e, he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact Subtype.ext hp
  · intro e _
    exact e.property
  · grind

omit [Fintype P] [Fintype D] in
theorem support_dual_degree_pos (p : E → P) (d : E → D) (f : E → ℚ)
    (hf : f ∈ LinearMap.ker (boundary p d)) (v : SupportDual d f) :
    2 ≤ (Finset.univ.filter fun e : SupportEdge f => supportDualEndpoint d f e = v).card := by
  have hz := congrFun (supportRestriction_mem_kernel p d f hf) (.inr v)
  rw [boundary_inr] at hz
  simp [Pi.zero_apply, neg_eq_zero] at hz
  refine two_le_card_zero_sum
    (Finset.univ.filter fun e : SupportEdge f => supportDualEndpoint d f e = v)
    (fun e : SupportEdge f => f e.val) ?_ ?_ ?_
  · obtain ⟨e, he, hp⟩ := v.property
    refine ⟨⟨e, he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact Subtype.ext hp
  · intro e _
    exact e.property
  · grind

theorem support_primal_degree_le_two (p : E → P) (d : E → D) (f : E → ℚ)
    (hf : f ∈ LinearMap.ker (boundary p d))
    (hker : Module.finrank ℚ (LinearMap.ker (boundary p d)) ≤ 1)
    (v : SupportPrimal p f) :
    (Finset.univ.filter fun e : SupportEdge f => supportPrimalEndpoint p f e = v).card ≤ 2 := by
  obtain ⟨e₀, he₀, _⟩ := v.property
  have hc := support_card_le_active_vertices p d f hker e₀ he₀
  have hp : ∑ u : SupportPrimal p f,
      (Finset.univ.filter fun e : SupportEdge f => supportPrimalEndpoint p f e = u).card =
      Fintype.card (SupportEdge f) :=
    (Finset.card_eq_sum_card_fiberwise (by simp)).symm
  by_contra hn
  have hsp := Finset.sum_lt_sum
    (fun u _ => support_primal_degree_pos p d f hf u) ⟨v, Finset.mem_univ _, by omega⟩
  have hsd := Finset.sum_le_sum (s := Finset.univ)
    (fun u _ => support_dual_degree_pos p d f hf u)
  rw [(Finset.card_eq_sum_card_fiberwise (by simp)).symm] at hsd; simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsp hsd; omega

/-- At most two edges of a nonzero circulation can be incident to any primal
vertex if the entire circulation space has dimension at most one. -/
theorem primal_support_degree_le_two (p : E → P) (d : E → D) (f : E → ℚ)
    (hf : f ∈ LinearMap.ker (boundary p d))
    (hker : Module.finrank ℚ (LinearMap.ker (boundary p d)) ≤ 1) (v : P) :
    (Finset.univ.filter fun e => f e ≠ 0 ∧ p e = v).card ≤ 2 := by
  by_cases hv : ∃ e, f e ≠ 0 ∧ p e = v
  · have hh := support_primal_degree_le_two p d f hf hker ⟨v, hv⟩
    have he : (Finset.univ.filter fun e => f e ≠ 0 ∧ p e = v).card =
        (Finset.univ.filter fun e : SupportEdge f =>
          supportPrimalEndpoint p f e = ⟨v, hv⟩).card := by
      apply Finset.card_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2.1⟩)
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Subtype.ext (Finset.mem_filter.mp he).2.2⟩
      · simp
      · intro e he
        have hp : p e.val = v := congrArg Subtype.val (Finset.mem_filter.mp he).2
        grind
    omega
  · have he : Finset.univ.filter fun e => f e ≠ 0 ∧ p e = v = ∅ := by
      grind
    simp [he]

end PottsDiscontinuity.TorusLoops.Bipartite

namespace PottsDiscontinuity.TorusLoops

open Finset SixVertex Torus
open scoped Classical

variable {N M : ℕ}

/-!
# Bounds for loops with nonzero coordinate winding

For a directed smoothed loop, nonzero intersection with either coordinate seam
is its nonzero torus winding class. The source statistic `ell₀`, the number of loops that
are not retractable to a point on the torus, is formalized throughout as the number of loops
with nonzero homological winding, i.e. nonzero algebraic intersection with the vertical or the
horizontal seam. No homotopy classification is used.
-/

/-- Loops with nonzero winding in either coordinate, measured at reference seams. -/
def windingLoopSet (hN : Even N) (hM : Even M)
    (i : Fin N) (j : Fin M) (A : RCConfig N M) :
    Finset (Loop hN hM (rcSmoothing A)) := Finset.univ.filter fun q =>
      loopVertical (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM (rcSmoothing A)) j q ≠ 0 ∨
      loopSum (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM (rcSmoothing A)) (horizontalCross i) q ≠ 0

/-- Cardinality of the explicitly defined nonzero-winding loop set. -/
def windingLoopCount (hN : Even N) (hM : Even M)
    (i : Fin N) (j : Fin M) (A : RCConfig N M) : ℕ :=
  (windingLoopSet hN hM i j A).card

/-!
# Winding is conserved at both primal and dual clusters

The sum of the boundary chains incident to one primal cluster is zero.
Dual translation reverses both displacement coordinates, giving the same
conservation law at dual clusters.
-/

def loopDisplacementX (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (q : Loop hN hM (rcSmoothing A)) : ℚ :=
  loopSum _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) horizontalIncrement q

def loopDisplacementY (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (q : Loop hN hM (rcSmoothing A)) : ℚ :=
  loopSum _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) verticalIncrement q

theorem sum_loopBoundaryCycle_fiber (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) :
    ∑ q with loopPrimalCluster hN hM A q = c, (loopBoundaryCycle hN hM A q).val = 0 := by
  ext e
  simp [Finset.sum_apply, Pi.zero_apply]
  change ∑ q with loopPrimalCluster hN hM A q = c,
    ((if directedLoopOf _ _ (checkerArrows_compatible hN hM (rcSmoothing A))
        (ribbonEndEquiv hN hM (e.val, true)) = q then (1 : ℚ) else 0) -
      (if directedLoopOf _ _ (checkerArrows_compatible hN hM (rcSmoothing A))
        (ribbonEndEquiv hN hM (e.val, false)) = q then 1 else 0)) = 0
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and,
    loopPrimalCluster_end, sub_self]

theorem loopDisplacementX_primal_sum (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) :
    ∑ q with loopPrimalCluster hN hM A q = c, loopDisplacementX hN hM A q = 0 := by
  simp only [loopDisplacementX, ← loopBoundaryCycle_displacement_x, diamondHorizontalDisplacement]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [← Finset.mul_sum]
  have he := congrFun (sum_loopBoundaryCycle_fiber hN hM A c) e
  simp [Finset.sum_apply, Pi.zero_apply] at he
  grind

theorem loopDisplacementY_primal_sum (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) :
    ∑ q with loopPrimalCluster hN hM A q = c, loopDisplacementY hN hM A q = 0 := by
  simp only [loopDisplacementY, ← loopBoundaryCycle_displacement_y, diamondVerticalDisplacement]
  rw [Finset.sum_neg_distrib, Finset.sum_comm]
  apply neg_eq_zero.mpr
  apply Finset.sum_eq_zero
  intro e _
  simpa [Finset.sum_apply, Pi.zero_apply] using congrFun (sum_loopBoundaryCycle_fiber hN hM A c) e

theorem loopDisplacementX_translatedDual (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (q : Loop hN hM (rcSmoothing A)) :
    loopDisplacementX hN hM (translatedDual A) (translatedDualLoopEquiv hN hM A q) =
      -loopDisplacementX hN hM A q := by
  unfold loopDisplacementX
  rw [loopSum_translatedDual]
  have hf : (fun d : Dart N M => horizontalIncrement (dartColumnShift (edgeReverse d))) =
      fun d => -horizontalIncrement d := by
    funext d
    rcases d with ⟨v, p⟩
    cases p <;> rfl
  rw [hf]
  simp [loopSum, Finset.sum_neg_distrib, Int.cast_neg]

theorem loopDisplacementY_translatedDual (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (q : Loop hN hM (rcSmoothing A)) :
    loopDisplacementY hN hM (translatedDual A) (translatedDualLoopEquiv hN hM A q) =
      -loopDisplacementY hN hM A q := by
  unfold loopDisplacementY
  rw [loopSum_translatedDual]
  have hf : (fun d : Dart N M => verticalIncrement (dartColumnShift (edgeReverse d))) =
      fun d => -verticalIncrement d := by
    funext d
    rcases d with ⟨v, p⟩
    cases p <;> rfl
  rw [hf]
  simp [loopSum, Finset.sum_neg_distrib, Int.cast_neg]

theorem loopDisplacementX_dual_sum (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true (translatedDual A)).ConnectedComponent) :
    ∑ q with loopDualCluster hN hM A q = c, loopDisplacementX hN hM A q = 0 := by
  have h := loopDisplacementX_primal_sum hN hM (translatedDual A) c
  rw [Finset.sum_filter, ← (translatedDualLoopEquiv hN hM A).sum_comp] at h
  have he : (∑ q, if loopPrimalCluster hN hM (translatedDual A)
        (translatedDualLoopEquiv hN hM A q) = c then
        loopDisplacementX hN hM (translatedDual A) (translatedDualLoopEquiv hN hM A q) else 0) =
      -(∑ q with loopDualCluster hN hM A q = c, loopDisplacementX hN hM A q) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    rw [loopDisplacementX_translatedDual]
    rfl
  rw [he] at h
  exact neg_eq_zero.mp h

theorem loopDisplacementY_dual_sum (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true (translatedDual A)).ConnectedComponent) :
    ∑ q with loopDualCluster hN hM A q = c, loopDisplacementY hN hM A q = 0 := by
  have h := loopDisplacementY_primal_sum hN hM (translatedDual A) c
  rw [Finset.sum_filter, ← (translatedDualLoopEquiv hN hM A).sum_comp] at h
  have he : (∑ q, if loopPrimalCluster hN hM (translatedDual A)
        (translatedDualLoopEquiv hN hM A q) = c then
        loopDisplacementY hN hM (translatedDual A) (translatedDualLoopEquiv hN hM A q) else 0) =
      -(∑ q with loopDualCluster hN hM A q = c, loopDisplacementY hN hM A q) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    rw [loopDisplacementY_translatedDual]
    rfl
  rw [he] at h
  exact neg_eq_zero.mp h

theorem loopDisplacementX_mem_incidenceCycleSpace (hN : Even N) (hM : Even M)
    (A : RCConfig N M) :
    loopDisplacementX hN hM A ∈ LinearMap.ker (loopIncidenceBoundary hN hM A) := by
  have he : loopIncidenceBoundary hN hM A =
      Bipartite.boundary (loopPrimalCluster hN hM A) (loopDualCluster hN hM A) := rfl
  ext v
  rw [he]
  cases v with
  | inl c => rw [Bipartite.boundary_inl, loopDisplacementX_primal_sum]; rfl
  | inr c => rw [Bipartite.boundary_inr, loopDisplacementX_dual_sum]; rfl

theorem loopDisplacementY_mem_incidenceCycleSpace (hN : Even N) (hM : Even M)
    (A : RCConfig N M) :
    loopDisplacementY hN hM A ∈ LinearMap.ker (loopIncidenceBoundary hN hM A) := by
  have he : loopIncidenceBoundary hN hM A =
      Bipartite.boundary (loopPrimalCluster hN hM A) (loopDualCluster hN hM A) := rfl
  ext v
  rw [he]
  cases v with
  | inl c => rw [Bipartite.boundary_inl, loopDisplacementY_primal_sum]; rfl
  | inr c => rw [Bipartite.boundary_inr, loopDisplacementY_dual_sum]; rfl

/-!
# At most two winding boundary loops per primal cluster

The two conserved displacement coordinates form circulations in the same
at-most-one-dimensional incidence circulation space. A scalar combination can
be chosen with exactly their joint support. The finite support-degree theorem
then gives the factor two in the loop-to-cluster count.
-/

private theorem exists_combination_joint_support {E : Type*} [Fintype E]
    (x y : E → ℚ) : ∃ a : ℚ, ∀ e, x e + a * y e = 0 ↔ x e = 0 ∧ y e = 0 := by
  obtain ⟨a, ha⟩ := (Finset.univ.image fun e => -x e / y e).exists_notMem
  refine ⟨a, fun e => ?_⟩
  grind

theorem mem_windingLoopSet_iff_displacement (hN : Even N) (hM : Even M)
    (i : Fin N) (j : Fin M) (A : RCConfig N M) (q : Loop hN hM (rcSmoothing A)) :
    q ∈ windingLoopSet hN hM i j A ↔
      loopDisplacementX hN hM A q ≠ 0 ∨ loopDisplacementY hN hM A q ≠ 0 := by
  have hx : loopDisplacementX hN hM A q = 0 ↔
      loopSum _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) (horizontalCross i) q = 0 := by
    rw [loopDisplacementX, loop_horizontal_displacement]
    aesop
  have hy : loopDisplacementY hN hM A q = 0 ↔
      loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q = 0 := by
    rw [loopDisplacementY, loop_vertical_displacement _ _ _ j q]
    simp [Int.cast_mul, Int.cast_natCast, mul_eq_zero, Nat.cast_eq_zero, Int.cast_eq_zero, (Fin.pos j).ne', false_or]
  simp only [windingLoopSet, Finset.mem_filter, Finset.mem_univ, true_and]
  simp [ne_eq]
  rw [hx, hy]
  exact or_comm

/-- No actual primal cluster has more than two incident essential boundary loops. -/
theorem windingLoops_per_primalCluster_le_two (hN : Even N) (hM : Even M)
    (i : Fin N) (j : Fin M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) :
    ((windingLoopSet hN hM i j A).filter fun q => loopPrimalCluster hN hM A q = c).card ≤ 2 := by
  obtain ⟨a, ha⟩ := exists_combination_joint_support
    (loopDisplacementX hN hM A) (loopDisplacementY hN hM A)
  let f := fun q =>
    loopDisplacementX hN hM A q + a * loopDisplacementY hN hM A q
  have hb := Bipartite.primal_support_degree_le_two
    (loopPrimalCluster hN hM A) (loopDualCluster hN hM A) f
      ((LinearMap.ker _).add_mem (loopDisplacementX_mem_incidenceCycleSpace hN hM A)
          ((LinearMap.ker _).smul_mem a (loopDisplacementY_mem_incidenceCycleSpace hN hM A)))
      (finrank_loopIncidenceCycleSpace_le_one hN hM (Fin.pos i) (Fin.pos j) A) c
  have he : Finset.univ.filter fun q => f q ≠ 0 ∧ loopPrimalCluster hN hM A q = c =
      (windingLoopSet hN hM i j A).filter (fun q => loopPrimalCluster hN hM A q = c) := by
    grind [Finset.mem_filter, mem_windingLoopSet_iff_displacement]
  grind

end PottsDiscontinuity.TorusLoops
