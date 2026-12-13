module

public import PottsDiscontinuity.Duality.FiniteClusterBoundary
public import PottsDiscontinuity.FK.LimitTranslation

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.CorrLength

open MeasureTheory Filter Topology FK
open scoped Classical

section

/-!
# Finite witnesses for infinite-lattice connection events

Connection is expressed as the existence of a finite set of open edges that
connects the marked vertices. The countable finite-witness union is measurable
and is approximated from below by clopen increasing events.
-/

local instance connectionEdgeCountable : Countable squareLattice.edgeSet := inferInstance
local instance connectionFinsetCountable : Countable (Finset squareLattice.edgeSet) := inferInstance

/-- A surjective enumeration of all finite sets of square-lattice edges. -/
def finiteEdgeSetEnumeration : ℕ → Finset squareLattice.edgeSet :=
  (exists_surjective_nat (Finset squareLattice.edgeSet)).choose

theorem finiteEdgeSetEnumeration_surjective :
    Function.Surjective finiteEdgeSetEnumeration :=
  (exists_surjective_nat (Finset squareLattice.edgeSet)).choose_spec

/-- The event that a fixed finite edge set is open and connects the endpoints. -/
def finiteConnectionEvent (u v : LatticeVertex) (F : Finset squareLattice.edgeSet) :
    Set LatticeConfiguration :=
  {ω | ActualConnected squareLattice F u v ∧ ω ∈ LatticeConfiguration.allOpen F}

/-- Finite approximations to connection, enumerated by finite edge sets. -/
def connectionApprox (u v : LatticeVertex) (n : ℕ) : Set LatticeConfiguration :=
  ⋃ i : {i : ℕ // i ≤ n}, finiteConnectionEvent u v (finiteEdgeSetEnumeration i)

/-- Connection by some finite set of open edges. -/
def connectionEvent (u v : LatticeVertex) : Set LatticeConfiguration :=
  {ω | ∃ F : Finset squareLattice.edgeSet,
    ActualConnected squareLattice F u v ∧ ω ∈ LatticeConfiguration.allOpen F}

theorem mem_connectionApprox_iff (u v : LatticeVertex) (n : ℕ)
    (ω : LatticeConfiguration) :
    ω ∈ connectionApprox u v n ↔
      ∃ i ≤ n, ActualConnected squareLattice (finiteEdgeSetEnumeration i) u v ∧
        ω ∈ LatticeConfiguration.allOpen (finiteEdgeSetEnumeration i) := by
  rw [connectionApprox]
  aesop

theorem connectionApprox_mono (u v : LatticeVertex) :
    Monotone (connectionApprox u v) := by
  intro n m hnm ω hω
  rcases (mem_connectionApprox_iff u v n ω).mp hω with ⟨i, hi, hconn, hopen⟩
  exact (mem_connectionApprox_iff u v m ω).mpr
    ⟨i, hi.trans hnm, hconn, hopen⟩

theorem connectionEvent_eq_iUnion_connectionApprox (u v : LatticeVertex) :
    connectionEvent u v = ⋃ n, connectionApprox u v n := by
  ext ω
  constructor
  · rintro ⟨F, hconn, hopen⟩
    obtain ⟨i, hi⟩ := finiteEdgeSetEnumeration_surjective F
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    exact (mem_connectionApprox_iff u v i ω).mpr ⟨i, le_rfl, by
      simp_all, by
      simp_all⟩
  · intro h
    rcases Set.mem_iUnion.mp h with ⟨n, hn⟩
    rcases (mem_connectionApprox_iff u v n ω).mp hn with ⟨i, hi, hconn, hopen⟩
    exact ⟨finiteEdgeSetEnumeration i, hconn, hopen⟩

theorem connectionApprox_isClopen (u v : LatticeVertex) (n : ℕ) :
    IsClopen (connectionApprox u v n) := by
  apply isClopen_iUnion_of_finite
  intro i
  by_cases hconn : ActualConnected squareLattice (finiteEdgeSetEnumeration i) u v
  · simpa [connectionApprox, finiteConnectionEvent, hconn] using
      LatticeConfiguration.allOpen_isClopen (finiteEdgeSetEnumeration i)
  · simpa [connectionApprox, finiteConnectionEvent, hconn] using
      isClopen_empty

theorem connectionApprox_isUpperSet (u v : LatticeVertex) (n : ℕ) :
    IsUpperSet (connectionApprox u v n) := by
  intro ω η hωη hω
  rcases (mem_connectionApprox_iff u v n ω).mp hω with ⟨i, hi, hconn, hopen⟩
  refine (mem_connectionApprox_iff u v n η).mpr ⟨i, hi, hconn, ?_⟩
  solve_by_elim [hωη, hopen]

theorem connectionEvent_isMeasurableSet (u v : LatticeVertex) :
    MeasurableSet (connectionEvent u v) := by
  rw [connectionEvent_eq_iUnion_connectionApprox]
  exact MeasurableSet.iUnion fun n => (connectionApprox_isClopen u v n).2.measurableSet

theorem tendsto_connectionApprox_probability (ν : ProbabilityMeasure LatticeConfiguration)
    (u v : LatticeVertex) :
    Tendsto (fun n : ℕ => ν.toFiniteMeasure (connectionApprox u v n)) atTop
      (𝓝 (ν.toFiniteMeasure (connectionEvent u v))) := by
  have hacc (n : ℕ) : Set.accumulate (connectionApprox u v) n = connectionApprox u v n := by
    ext ω
    rw [Set.mem_accumulate]
    constructor
    · rintro ⟨m, hmn, hm⟩
      exact (connectionApprox_mono u v hmn) hm
    · grind
  have h := ν.toFiniteMeasure.tendsto_measure_iUnion_accumulate
    (f := connectionApprox u v)
  simp_all [ProbabilityMeasure.toFiniteMeasure_apply, connectionEvent_eq_iUnion_connectionApprox]

theorem finiteConnection_union (u v w : LatticeVertex)
    (F G : Finset squareLattice.edgeSet)
    (hF : ActualConnected squareLattice F u v)
    (hG : ActualConnected squareLattice G v w)
    (ω : LatticeConfiguration)
    (hopenF : ω ∈ LatticeConfiguration.allOpen F)
    (hopenG : ω ∈ LatticeConfiguration.allOpen G) :
    ω ∈ connectionEvent u w := by
  refine ⟨F ∪ G, ?_, ?_⟩
  · exact (actualConnected_mono Finset.subset_union_left hF).trans (actualConnected_mono Finset.subset_union_right hG)
  · intro e he
    rcases Finset.mem_union.mp he with heF | heG
    · exact hopenF e heF
    · exact hopenG e heG

private theorem openGraph_subset_rcInfiniteOpenGraph (ω : LatticeConfiguration)
    (F : Finset squareLattice.edgeSet)
    (hopen : ω ∈ LatticeConfiguration.allOpen F) :
    openGraph squareLattice F ≤ PottsDiscontinuity.rcInfiniteOpenGraph ω := by
  intro u v huv
  obtain ⟨e, heF, heq⟩ := (openGraph_adj squareLattice F u v).mp huv
  have hEdge : s(u, v) ∈ squareLattice.edgeSet := by
    grind
  rw [PottsDiscontinuity.rcInfiniteOpenGraph, SimpleGraph.fromEdgeSet_adj]
  aesop

private theorem reachable_to_finiteConnectionEvent (ω : LatticeConfiguration)
    {u v : LatticeVertex}
    (h : (PottsDiscontinuity.rcInfiniteOpenGraph ω).Reachable u v) :
    ω ∈ connectionEvent u v := by
  rcases h with ⟨p⟩
  induction p with
  | nil =>
      refine ⟨∅, ?_, ?_⟩
      · simp
      · simp
  | @cons u v w huv p ih =>
      obtain ⟨he, hω⟩ := huv.1
      obtain ⟨F, hF, hopen⟩ := ih
      let e : squareLattice.edgeSet := ⟨s(u, v), he⟩
      refine ⟨insert e F, ?_, ?_⟩
      · have hfirst :
            ActualConnected squareLattice (insert e F) u v := by
          have hAdj : (openGraph squareLattice (insert e F)).Adj u v := by
            apply (openGraph_adj squareLattice (insert e F) u v).mpr
            exact ⟨e, by simp [e], rfl⟩
          exact hAdj.reachable
        exact hfirst.trans (actualConnected_mono (Finset.subset_insert e F) hF)
      · aesop

/-- The finite-witness event is exactly reachability in the frozen infinite open graph. -/
theorem connectionEvent_iff_rcInfiniteReachable (u v : LatticeVertex)
    (ω : LatticeConfiguration) :
    ω ∈ connectionEvent u v ↔
      (PottsDiscontinuity.rcInfiniteOpenGraph ω).Reachable u v := by
  constructor
  · rintro ⟨F, hF, hopen⟩
    exact SimpleGraph.Reachable.mono
      (openGraph_subset_rcInfiniteOpenGraph ω F hopen) hF
  · exact reachable_to_finiteConnectionEvent ω

def rcInfiniteOpenGraphTranslationIso (a : LatticeVertex)
    (ω : LatticeConfiguration) :
    PottsDiscontinuity.rcInfiniteOpenGraph ω ≃g
      PottsDiscontinuity.rcInfiniteOpenGraph
        (latticeConfigurationTranslate a ω) where
  toEquiv := latticeTranslationIso a
  map_rel_iff' := by
    intro u v
    rw [PottsDiscontinuity.rcInfiniteOpenGraph,
      PottsDiscontinuity.rcInfiniteOpenGraph, SimpleGraph.fromEdgeSet_adj,
      SimpleGraph.fromEdgeSet_adj]
    constructor
    · rintro ⟨hmem, hne⟩
      obtain ⟨hEdge, hOpen⟩ := hmem
      have hBack := squareLattice.mem_edgeSet.mpr
        ((squareLattice_adj_translate_iff a u v).mp (squareLattice.mem_edgeSet.mp hEdge))
      let e' : squareLattice.edgeSet := ⟨s(latticeTranslate a u, latticeTranslate a v), hEdge⟩
      let e : squareLattice.edgeSet := ⟨s(u, v), hBack⟩
      have he : SimpleGraph.Iso.mapEdgeSet (latticeTranslationIso (-a)) e' = e := by
        apply Subtype.ext
        simp [e', e, latticeTranslationIso, latticeTranslate]
      have hOpen' : latticeConfigurationTranslate a ω e' = ω e := by
        rw [latticeConfigurationTranslate_apply, he]
      refine ⟨⟨hBack, ?_⟩, fun heq => hne (congrArg (latticeTranslate a) heq)⟩
      simpa [e', e] using hOpen'.symm.trans hOpen
    · rintro ⟨hmem, hne⟩
      obtain ⟨hEdge, hOpen⟩ := hmem
      have hFwd :=
        squareLattice.mem_edgeSet.mpr ((squareLattice_adj_translate_iff a u v).mpr
          (squareLattice.mem_edgeSet.mp hEdge))
      let e' : squareLattice.edgeSet := ⟨s(latticeTranslate a u, latticeTranslate a v), hFwd⟩
      let e : squareLattice.edgeSet := ⟨s(u, v), hEdge⟩
      have he : SimpleGraph.Iso.mapEdgeSet (latticeTranslationIso (-a)) e' = e := by
        apply Subtype.ext
        simp [e', e, latticeTranslationIso, latticeTranslate]
      have hOpen' : latticeConfigurationTranslate a ω e' = ω e := by
        rw [latticeConfigurationTranslate_apply, he]
      refine ⟨⟨hFwd, ?_⟩, fun heq => hne ((latticeTranslationIso a).injective heq)⟩
      simpa [e', e, latticeTranslationIso, latticeTranslate] using hOpen'.trans hOpen

theorem connectionEvent_translation (a u v : LatticeVertex) (ω : LatticeConfiguration) :
    latticeConfigurationTranslate a ω ∈
        connectionEvent (latticeTranslate a u) (latticeTranslate a v) ↔
      ω ∈ connectionEvent u v := by
  rw [connectionEvent_iff_rcInfiniteReachable, connectionEvent_iff_rcInfiniteReachable]
  exact SimpleGraph.Iso.reachable_iff
    (φ := rcInfiniteOpenGraphTranslationIso a ω)

/-- Every frozen limit has translation-invariant connection probabilities. -/
theorem isRCInfiniteVolumeLimit_connection_translation_invariant
    (θ : Parameters)
    (μ : Measure LatticeConfiguration)
    (hμ : PottsDiscontinuity.IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ)
    (a u v : LatticeVertex) :
    μ.real (connectionEvent (latticeTranslate a u) (latticeTranslate a v)) =
      μ.real (connectionEvent u v) := by
  have hmap := congrArg (fun ν : Measure LatticeConfiguration =>
    ν (connectionEvent (latticeTranslate a u) (latticeTranslate a v)))
      (isRCInfiniteVolumeLimit_interior_translation_invariant θ 0 μ hμ a)
  rw [Measure.map_apply (latticeConfigurationTranslate_measurable a)
    (connectionEvent_isMeasurableSet (latticeTranslate a u) (latticeTranslate a v))] at hmap
  have hpre :
      latticeConfigurationTranslate a ⁻¹'
        connectionEvent (latticeTranslate a u) (latticeTranslate a v) =
        connectionEvent u v := by
    ext ω
    exact connectionEvent_translation ..
  simpa [hpre, Measure.real_def] using (congrArg ENNReal.toReal hmap).symm

/-- Connection probabilities in the canonical free limit are supermultiplicative. -/
theorem freeLimit_connection_supermultiplicative (q : Parameters)
    (x y : LatticeVertex) :
    Classical.choose (freeBoxLimit_existsUnique q)
      (connectionEvent (0, 0) (x.1 + y.1, x.2 + y.2)) ≥
      Classical.choose (freeBoxLimit_existsUnique q)
        (connectionEvent (0, 0) x) *
      Classical.choose (freeBoxLimit_existsUnique q)
        (connectionEvent x (x.1 + y.1, x.2 + y.2)) := by
  let ν := Classical.choose (freeBoxLimit_existsUnique q)
  have hA := tendsto_connectionApprox_probability ν (0, 0) x
  have hprod := hA.mul (tendsto_connectionApprox_probability ν x (x.1 + y.1, x.2 + y.2))
  have hbound (n : ℕ) :
      ν.toFiniteMeasure (connectionApprox (0, 0) x n) *
        ν.toFiniteMeasure (connectionApprox x (x.1 + y.1, x.2 + y.2) n) ≤
          ν.toFiniteMeasure (connectionEvent (0, 0) (x.1 + y.1, x.2 + y.2)) := by
    have hfk := PottsDiscontinuity.FK.Internal.freeBoxLimit_clopen_positive_association
      q (connectionApprox (0, 0) x n)
      (connectionApprox x (x.1 + y.1, x.2 + y.2) n)
      (connectionApprox_isClopen (0, 0) x n)
      (connectionApprox_isClopen x (x.1 + y.1, x.2 + y.2) n)
      (connectionApprox_isUpperSet (0, 0) x n)
      (connectionApprox_isUpperSet x (x.1 + y.1, x.2 + y.2) n)
    have hsubset :
        connectionApprox (0, 0) x n ∩
          connectionApprox x (x.1 + y.1, x.2 + y.2) n ⊆
            connectionEvent (0, 0) (x.1 + y.1, x.2 + y.2) := by
      intro ω hω
      rcases (mem_connectionApprox_iff (0, 0) x n ω).mp hω.1 with
        ⟨i, hi, hconn₁, hopen₁⟩
      rcases (mem_connectionApprox_iff x (x.1 + y.1, x.2 + y.2) n ω).mp hω.2 with
        ⟨j, hj, hconn₂, hopen₂⟩
      apply finiteConnection_union <;> assumption
    have hmono := ν.toFiniteMeasure.apply_mono hsubset
    have hfk' :
        ν.toFiniteMeasure (connectionApprox (0, 0) x n) *
          ν.toFiniteMeasure (connectionApprox x (x.1 + y.1, x.2 + y.2) n) ≤
            ν.toFiniteMeasure (connectionApprox (0, 0) x n ∩
              connectionApprox x (x.1 + y.1, x.2 + y.2) n) := hfk
    linarith
  have hlimit := le_of_tendsto_of_tendsto' hprod tendsto_const_nhds hbound
  assumption

/-- The same supermultiplicativity holds for every measure satisfying the
frozen free infinite-volume limit characterization. -/
theorem isRCInfiniteVolumeLimit_connection_supermultiplicative
    (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : PottsDiscontinuity.IsRCInfiniteVolumeLimit
      θ.toP θ.toQ 0 μ) (x y : LatticeVertex) :
    μ.real (connectionEvent (0, 0) (x.1 + y.1, x.2 + y.2)) ≥
      μ.real (connectionEvent (0, 0) x) *
        μ.real (connectionEvent x (x.1 + y.1, x.2 + y.2)) := by
  let ν := Classical.choose (freeBoxLimit_existsUnique θ)
  rw [PottsDiscontinuity.rc_limit_unique θ.toP θ.toQ 0 μ ν.toMeasure hμ
    (isRCInfiniteVolumeLimit_of_freeBox_tendsto θ ν ((Classical.choose_spec (freeBoxLimit_existsUnique θ)).1
        (fun _ => (0, 0)) (fun n => n)
        origin_latticeBox_nested origin_latticeBox_exhaustive))]
  have h := freeLimit_connection_supermultiplicative θ x y
  simpa

/-- In the free limit, translation invariance turns the FKG inequality into
supermultiplicativity of probabilities based at the origin. -/
theorem isRCInfiniteVolumeLimit_origin_connection_supermultiplicative
    (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : PottsDiscontinuity.IsRCInfiniteVolumeLimit
      θ.toP θ.toQ 0 μ) (x y : LatticeVertex) :
    μ.real (connectionEvent (0, 0) (x.1 + y.1, x.2 + y.2)) ≥
      μ.real (connectionEvent (0, 0) x) *
        μ.real (connectionEvent (0, 0) y) := by
  have hmul := isRCInfiniteVolumeLimit_connection_supermultiplicative θ μ hμ x y
  have htrans := isRCInfiniteVolumeLimit_connection_translation_invariant θ μ hμ (-x) x (x.1 + y.1, x.2 + y.2)
  have hxy :
      μ.real (connectionEvent x (x.1 + y.1, x.2 + y.2)) =
        μ.real (connectionEvent (0, 0) y) := by
    simpa [latticeTranslate] using htrans.symm
  simp_all

end

/-!
# Fekete's lemma for connection probabilities

This module isolates the analytic step used once the finite-distance
connection probabilities are known to be positive and supermultiplicative.
-/

/-- A nonnegative subadditive sequence has a finite asymptotic rate. -/
theorem nonnegative_subadditive_rate (a : ℕ → ℝ)
    (hsub : Subadditive a) (ha : ∀ n, 0 ≤ a n) :
    0 ≤ hsub.lim ∧ hsub.lim ≤ a 1 ∧
      Tendsto (fun n : ℕ => a n / n) atTop (𝓝 hsub.lim) := by
  have hbdd : BddBelow (Set.range fun n : ℕ => a n / n) := by
    refine ⟨0, ?_⟩
    rintro x ⟨n, rfl⟩
    exact div_nonneg (ha n) (Nat.cast_nonneg n)
  have hlim := hsub.tendsto_lim hbdd
  have hnonneg : 0 ≤ hsub.lim := by
    rw [Subadditive.lim]
    apply le_csInf
    · simp
    · rintro x ⟨n, hn, rfl⟩
      exact div_nonneg (ha n) (Nat.cast_nonneg n)
  have hle := hsub.lim_le_div hbdd (by norm_num : 1 ≠ 0)
  simp_all

/-- Positive supermultiplicative probabilities yield a finite limit for their
negative logarithms divided by the distance parameter. -/
theorem log_rate_of_supermultiplicative (p : ℕ → ℝ)
    (hp : ∀ n, 0 < p n) (hpone : ∀ n, p n ≤ 1)
    (hmul : ∀ m n, p m * p n ≤ p (m + n)) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ -Real.log (p 1) ∧
      Tendsto (fun n : ℕ => -Real.log (p n) / n) atTop (𝓝 L) := by
  let a := fun n => -Real.log (p n)
  have ha : ∀ n, 0 ≤ a n := by
    intro n
    dsimp [a]
    have hlog :=
      Real.log_le_log (hp n) (hpone n)
    simp_all
  have hsub : Subadditive a := by
    intro m n
    dsimp [a]
    have hlog :=
      Real.log_le_log (mul_pos (hp m) (hp n)) (hmul m n)
    rw [Real.log_mul (hp m).ne' (hp n).ne'] at hlog
    linarith
  obtain ⟨hL0, hL1, hlim⟩ := nonnegative_subadditive_rate a hsub ha
  grind

/-- Reindexing a sequence by the diagonal sites `diagonalSite n` halves its
per-site logarithmic rate. The only input is the exact identity
`diagonalSite (2*m) = diagonalSite (2*m+1) = (m,m)`. -/
theorem tendsto_rate_of_even_odd_subsequence (a b : ℕ → ℝ) (L : ℝ)
    (h : Tendsto (fun n : ℕ => a n / n) atTop (𝓝 L))
    (heven : ∀ m, b (2 * m) = a m)
    (hodd : ∀ m, b (2 * m + 1) = a m) :
    Tendsto (fun n : ℕ => b n / n) atTop (𝓝 (L / 2)) := by
  have hevenLim : Tendsto (fun m : ℕ => b (2 * m) / (2 * m : ℕ)) atTop
      (𝓝 (L / 2)) := by
    have h' := h.div_const 2
    grind
  have hoddLim : Tendsto (fun m : ℕ => b (2 * m + 1) / (2 * m + 1 : ℕ)) atTop
      (𝓝 (L / 2)) := by
    have h' : Tendsto (fun m : ℕ => (a m / m) *
        (m / (2 * m + 1))) atTop (𝓝 (L * (1 / 2))) := h.mul (by
          simpa [add_comm] using tendsto_add_mul_div_add_mul_atTop_nhds (𝕜 := ℝ) 0 1 1
            (d := 2) (by norm_num))
    have h'' : L * (1 / 2) = L / 2 := by ring
    rw [h''] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [hodd]
    push_cast
    field_simp
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro x hx
    have hresidue (k : ℕ) (hk : k < 2) :
        ∀ᶠ m : ℕ in atTop, x < b (2 * m + k) / (2 * m + k : ℕ) := by
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · exact hevenLim.eventually (Ioi_mem_nhds hx)
      · exact hoddLim.eventually (Ioi_mem_nhds hx)
    exact Filter.Eventually.atTop_of_arithmetic (by norm_num) hresidue
  · intro y hy
    have hresidue (k : ℕ) (hk : k < 2) :
        ∀ᶠ m : ℕ in atTop, b (2 * m + k) / (2 * m + k : ℕ) < y := by
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · exact hevenLim.eventually (Iio_mem_nhds hy)
      · exact hoddLim.eventually (Iio_mem_nhds hy)
    exact Filter.Eventually.atTop_of_arithmetic (by norm_num) hresidue

/-!
# Positive probability of finite-distance connection

Every pair of square-lattice vertices has a deterministic finite path. The
event that all of its edges are open has positive probability in a sufficiently
large finite free box, and hence in the canonical free limit.
-/

private theorem squareLattice_reachable_origin_posX (n : ℕ) :
    squareLattice.Reachable (0, 0) (n, 0) := by
  induction n with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ n ih =>
      have hadj : squareLattice.Adj (n, 0) ((n + 1), 0) := by
        simp [squareLattice_adj_iff]
      exact ih.trans hadj.reachable

private theorem squareLattice_reachable_origin_negX (n : ℕ) :
    squareLattice.Reachable (0, 0) (-n, 0) := by
  induction n with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ n ih =>
      have hadj : squareLattice.Adj (-n, 0) (-(n + 1), 0) := by
        simp [squareLattice_adj_iff]
      exact ih.trans hadj.reachable

private theorem squareLattice_reachable_origin_posY (n : ℕ) :
    squareLattice.Reachable (0, 0) (0, n) := by
  induction n with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ n ih =>
      have hadj : squareLattice.Adj (0, n) (0, (n + 1)) := by
        simp [squareLattice_adj_iff]
      exact ih.trans hadj.reachable

private theorem squareLattice_reachable_origin_negY (n : ℕ) :
    squareLattice.Reachable (0, 0) (0, -n) := by
  induction n with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ n ih =>
      have hadj : squareLattice.Adj (0, -n) (0, -(n + 1)) := by
        simp [squareLattice_adj_iff]
      exact ih.trans hadj.reachable

private theorem squareLattice_reachable_origin_x (a : ℤ) :
    squareLattice.Reachable (0, 0) (a, 0) := by
  cases a with
  | ofNat n => exact squareLattice_reachable_origin_posX n
  | negSucc n =>
      rw [Int.negSucc_eq]
      convert squareLattice_reachable_origin_negX (n + 1) using 1
      rfl

private theorem squareLattice_reachable_origin_y (b : ℤ) :
    squareLattice.Reachable (0, 0) (0, b) := by
  cases b with
  | ofNat n => exact squareLattice_reachable_origin_posY n
  | negSucc n =>
      rw [Int.negSucc_eq]
      convert squareLattice_reachable_origin_negY (n + 1) using 1
      rfl

private theorem squareLattice_reachable_all (u v : LatticeVertex) :
    squareLattice.Reachable u v := by
  let d := (v.1 - u.1, v.2 - u.2)
  have hx := squareLattice_reachable_origin_x d.1
  have hy' : squareLattice.Reachable (d.1, 0) (d.1, d.2) := by
    simpa [d, latticeTranslationIso, latticeTranslate] using (SimpleGraph.Iso.reachable_iff
      (φ := latticeTranslationIso (d.1, 0))).mpr
        (squareLattice_reachable_origin_y d.2)
  have h := hx.trans hy'
  have h' : squareLattice.Reachable (latticeTranslate u (0, 0))
      (latticeTranslate u d) := (SimpleGraph.Iso.reachable_iff
      (φ := latticeTranslationIso u)).mpr h
  simpa [d, latticeTranslate] using h'

private theorem squareLattice_reachable_finite_actualConnected {u v : LatticeVertex}
    (h : squareLattice.Reachable u v) :
    ∃ F : Finset squareLattice.edgeSet, ActualConnected squareLattice F u v := by
  rcases h with ⟨p⟩
  induction p with
  | nil => exact ⟨∅, by simp⟩
  | @cons u v w huv tail ih =>
      obtain ⟨F, hF⟩ := ih
      let e : squareLattice.edgeSet := ⟨s(u, v), squareLattice.mem_edgeSet.mpr huv⟩
      refine ⟨insert e F, ?_⟩
      have hfirst : ActualConnected squareLattice (insert e F) u v := by
        have hAdj : (openGraph squareLattice (insert e F)).Adj u v := by
          apply (openGraph_adj squareLattice (insert e F) u v).mpr
          exact ⟨e, by simp [e], rfl⟩
        exact hAdj.reachable
      exact hfirst.trans (actualConnected_mono (Finset.subset_insert e F) hF)

private theorem exists_finite_connection_witness (u v : LatticeVertex) :
    ∃ F : Finset squareLattice.edgeSet, ActualConnected squareLattice F u v :=
  squareLattice_reachable_finite_actualConnected (squareLattice_reachable_all u v)

private theorem eventually_edge_lift_origin_boxGraph (e : squareLattice.edgeSet) :
    ∀ᶠ n : ℕ in atTop, ∃ f : (boxGraph (0, 0) n).edgeSet,
      Sym2.map Subtype.val f.1 = e.1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
      filter_upwards [eventually_mem_box x, eventually_mem_box y] with n hx hy
      let u : BoxVertex (0, 0) n := ⟨x, by
        rw [latticeBox_origin_eq_box]
        exact hx⟩
      let v : BoxVertex (0, 0) n := ⟨y, by
        rw [latticeBox_origin_eq_box]
        exact hy⟩
      refine ⟨⟨s(u, v), (boxGraph (0, 0) n).mem_edgeSet.mpr (squareLattice.mem_edgeSet.mp he)⟩, ?_⟩
      simp [u, v]

private theorem freeBoxLimit_allOpen_pos (θ : Parameters)
    (F : Finset squareLattice.edgeSet) :
    Classical.choose (freeBoxLimit_existsUnique θ) (LatticeConfiguration.allOpen F) > 0 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((eventually_all_finset F).2 fun e _ => eventually_edge_lift_origin_boxGraph e)
  have hnonempty :
      {A : Configuration (boxGraph (0, 0) N) |
        F ⊆ A.map (boxEdgeEmbedding (0, 0) N)}.Nonempty := by
    refine ⟨Finset.univ, ?_⟩
    intro e he
    let ex := hN N le_rfl e he
    have hfe := Classical.choose_spec ex
    apply Finset.mem_map.mpr
    refine ⟨Classical.choose ex, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    assumption
  have hbox : 0 < (boxProbabilityMeasure θ (0, 0) N : Measure LatticeConfiguration)
      (LatticeConfiguration.allOpen F) := by
    rw [boxProbabilityMeasure_allOpen]
    exact (measure_pos_iff (boxGraph (0, 0) N) θ (BoundaryCondition.free ∅) _).2 hnonempty
  let ν := Classical.choose (freeBoxLimit_existsUnique θ)
  have hmono (n : ℕ) (hn : N ≤ n) :
      boxProbabilityMeasure θ (0, 0) N (LatticeConfiguration.allOpen F) ≤
        boxProbabilityMeasure θ (0, 0) n (LatticeConfiguration.allOpen F) := by
    have h := boxProbabilityMeasure_allOpen_mono θ (0, 0) (0, 0) N n
      (latticeBox_mono (0, 0) hn) F
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at h
    exact ENNReal.coe_le_coe.mp h
  exact lt_of_lt_of_le (by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hbox
    exact ENNReal.coe_pos.mp hbox) (le_of_tendsto_of_tendsto tendsto_const_nhds
      (LatticeConfiguration.tendsto_allOpen_of_weak
        ((Classical.choose_spec (freeBoxLimit_existsUnique θ)).1
            (fun _ => (0, 0)) (fun n => n)
            origin_latticeBox_nested origin_latticeBox_exhaustive) F)
      (Filter.eventually_atTop.2 ⟨N, hmono⟩))

/-- Every fixed finite-distance connection has strictly positive probability
under the canonical free box limit. -/
theorem freeBoxLimit_connection_positive (θ : Parameters) (u v : LatticeVertex) :
    ((Classical.choose (freeBoxLimit_existsUnique θ)).toMeasure).real (connectionEvent u v) > 0 := by
  obtain ⟨F, hF⟩ := exists_finite_connection_witness u v
  have hbox := freeBoxLimit_allOpen_pos θ F
  exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (by
      rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      positivity) (measure_mono (by
        intro ω hω
        solve_by_elim)))) (measure_ne_top _ _)

/-- Every free infinite-volume limit has strictly positive probability of a
finite-distance connection. -/
theorem isRCInfiniteVolumeLimit_connection_positive (θ : Parameters)
    (μ : Measure LatticeConfiguration)
    (hμ : PottsDiscontinuity.IsRCInfiniteVolumeLimit
      θ.toP θ.toQ 0 μ) (u v : LatticeVertex) :
    μ.real (connectionEvent u v) > 0 := by
  let ν := Classical.choose (freeBoxLimit_existsUnique θ)
  rw [PottsDiscontinuity.rc_limit_unique θ.toP θ.toQ 0 μ ν.toMeasure hμ
    (isRCInfiniteVolumeLimit_of_freeBox_tendsto θ ν ((Classical.choose_spec (freeBoxLimit_existsUnique θ)).1
          (fun _ => (0, 0)) (fun n => n)
          origin_latticeBox_nested origin_latticeBox_exhaustive))]
  exact freeBoxLimit_connection_positive ..

/-!
# The rotated lattice and its square-lattice coordinates

The carrier `rotatedVertex` is the even-coordinate-sum sublattice of `ℤ²`.
The map to square-lattice coordinates sends `(i,j)` to
`((i+j)/2, (j-i)/2)`.
-/

private theorem int_abs_eq_one_iff (z : ℤ) : |z| = 1 ↔ z = 1 ∨ z = -1 := by
  grind

/-- Vertices of the rotated lattice: pairs of integers with even sum. -/
abbrev RotatedVertex := {z : ℤ × ℤ // Even (z.1 + z.2)}

/-- The rotated-lattice coordinates of a square-lattice vertex. -/
def squareToRotatedVertex (x : ℤ × ℤ) : RotatedVertex :=
  ⟨(x.1 - x.2, x.1 + x.2), ⟨x.1, by simp⟩⟩

/-- The square-lattice coordinates of a rotated-lattice vertex. -/
def rotatedToSquareVertex (x : RotatedVertex) : ℤ × ℤ :=
  ((x.1.1 + x.1.2) / 2, (x.1.2 - x.1.1) / 2)

@[simp] theorem rotatedToSquare_squareToRotated (x : ℤ × ℤ) :
    rotatedToSquareVertex (squareToRotatedVertex x) = x := by
  rcases x with ⟨a, b⟩
  simp only [rotatedToSquareVertex, squareToRotatedVertex]
  apply Prod.ext
  · rw [show a - b + (a + b) = 2 * a by ring]
    exact Int.mul_ediv_cancel_left a (by norm_num)
  · rw [show a + b - (a - b) = 2 * b by ring]
    exact Int.mul_ediv_cancel_left b (by norm_num)

theorem squareToRotated_rotatedToSquare (x : RotatedVertex) :
    squareToRotatedVertex (rotatedToSquareVertex x) = x := by
  apply Subtype.ext
  rcases x with ⟨⟨i, j⟩, hij⟩
  change ((i + j) / 2 - (j - i) / 2, (i + j) / 2 + (j - i) / 2) = _
  grind

/-- The vertex bijection from the rotated lattice to `ℤ²`. -/
def rotatedVertexEquiv : RotatedVertex ≃ ℤ × ℤ where
  toFun := rotatedToSquareVertex
  invFun := squareToRotatedVertex
  left_inv := squareToRotated_rotatedToSquare
  right_inv := rotatedToSquare_squareToRotated

/-- The rotated lattice with diagonal unit steps. -/
def rotatedLattice : SimpleGraph RotatedVertex :=
  { Adj := fun (x y) => |x.1.1 - y.1.1| = 1 ∧ |x.1.2 - y.1.2| = 1
    symm.symm x y h := ⟨by simpa [abs_sub_comm] using h.1, by simpa [abs_sub_comm] using h.2⟩
    loopless.irrefl x h := by
      simp at h }

theorem rotatedLattice_adj_iff_square (x y : RotatedVertex) :
    rotatedLattice.Adj x y ↔
      PottsDiscontinuity.FK.squareLattice.Adj
        (rotatedToSquareVertex x) (rotatedToSquareVertex y) := by
  unfold rotatedLattice
  rw [PottsDiscontinuity.FK.squareLattice_adj_iff]
  let a := rotatedToSquareVertex x
  let b := rotatedToSquareVertex y
  have hx : (x.1.1, x.1.2) = (a.1 - a.2, a.1 + a.2) := by
    have hx' := congrArg Subtype.val (squareToRotated_rotatedToSquare x)
    exact hx'.symm
  have hy : (y.1.1, y.1.2) = (b.1 - b.2, b.1 + b.2) := by
    have hy' := congrArg Subtype.val (squareToRotated_rotatedToSquare y)
    exact hy'.symm
  grind

/-- The graph isomorphism from the rotated lattice to the square lattice. -/
def rotatedLatticeIso : rotatedLattice ≃g PottsDiscontinuity.FK.squareLattice where
  toEquiv := rotatedVertexEquiv
  map_rel_iff' := by
    intro x y
    exact (rotatedLattice_adj_iff_square x y).symm

@[simp] theorem diagonalSite_even (m : ℕ) :
    PottsDiscontinuity.diagonalSite (2 * m) = ((m : ℤ), (m : ℤ)) := by
  simp [PottsDiscontinuity.diagonalSite]

@[simp] theorem diagonalSite_odd (m : ℕ) :
    PottsDiscontinuity.diagonalSite (2 * m + 1) = ((m : ℤ), (m : ℤ)) := by
  simp [PottsDiscontinuity.diagonalSite]
  omega

@[simp] theorem rotatedVertexEquiv_apply_origin_to_even_site (m : ℕ) :
    rotatedVertexEquiv ⟨(0, 2 * m), ⟨m, by ring⟩⟩ =
      ((m : ℤ), (m : ℤ)) := by
  simp [rotatedVertexEquiv, rotatedToSquareVertex]

/-!
# Existence of the correlation-length rate

The finite-distance connection probabilities are positive and
supermultiplicative. Fekete's lemma applied to their negative logarithms gives
the diagonal rate; the frozen sites `diagonalSite n` repeat each diagonal point
at the two consecutive indices `2*m` and `2*m+1`.
-/

/-- The free-limit connection probability at the diagonal point `(n,n)`. -/
def diagonalConnectionProbability (μ : Measure LatticeConfiguration) (n : ℕ) : ℝ :=
  μ.real (connectionEvent (0, 0) (n, n))

private theorem diagonalConnectionProbability_pos (θ : Parameters)
    (μ : Measure LatticeConfiguration)
    (hμ : PottsDiscontinuity.IsRCInfiniteVolumeLimit
      θ.toP θ.toQ 0 μ) (n : ℕ) :
    0 < diagonalConnectionProbability μ n := by
  apply isRCInfiniteVolumeLimit_connection_positive <;> assumption

private theorem diagonalConnectionProbability_le_one (θ : Parameters)
    (μ : Measure LatticeConfiguration)
    (hμ : PottsDiscontinuity.IsRCInfiniteVolumeLimit
      θ.toP θ.toQ 0 μ) (n : ℕ) :
    diagonalConnectionProbability μ n ≤ 1 := by
  have hle := ProbabilityMeasure.apply_le_one ⟨μ, hμ.1⟩
    (connectionEvent (0, 0) (n, n))
  assumption

private theorem diagonalConnectionProbability_supermultiplicative
    (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : PottsDiscontinuity.IsRCInfiniteVolumeLimit
      θ.toP θ.toQ 0 μ) (m n : ℕ) :
    diagonalConnectionProbability μ m * diagonalConnectionProbability μ n ≤
      diagonalConnectionProbability μ (m + n) := by
  solve_by_elim [isRCInfiniteVolumeLimit_origin_connection_supermultiplicative]

/-- There is a finite nonnegative limit for the negative logarithmic rate along
the points `(n,n)`. -/
theorem diagonal_correlation_rate_exists (θ : Parameters)
    (μ : Measure LatticeConfiguration)
    (hμ : PottsDiscontinuity.IsRCInfiniteVolumeLimit
      θ.toP θ.toQ 0 μ) :
    ∃ aInf : ℝ, 0 ≤ aInf ∧ aInf ≤ -Real.log (diagonalConnectionProbability μ 1) ∧
      Tendsto (fun n : ℕ =>
        -Real.log (diagonalConnectionProbability μ n) / n) atTop (𝓝 aInf) := log_rate_of_supermultiplicative (diagonalConnectionProbability μ)
    (diagonalConnectionProbability_pos θ μ hμ)
    (diagonalConnectionProbability_le_one θ μ hμ)
    (diagonalConnectionProbability_supermultiplicative θ μ hμ)

/-- Reindexing the free-limit connection probabilities by the frozen sites
`xₙ = diagonalSite n` halves the diagonal rate. -/
theorem diagonalSite_correlation_rate_exists (θ : Parameters)
    (μ : Measure LatticeConfiguration)
    (hμ : PottsDiscontinuity.IsRCInfiniteVolumeLimit
      θ.toP θ.toQ 0 μ) :
    ∃ aInf : ℝ, 0 ≤ aInf ∧
      Tendsto (fun n : ℕ =>
        -Real.log (μ.real (connectionEvent (0, 0)
          (PottsDiscontinuity.diagonalSite n))) / n)
        atTop (𝓝 (aInf / 2)) := by
  obtain ⟨aInf, haInf, _, hrate⟩ := diagonal_correlation_rate_exists θ μ hμ
  let a := fun m => -Real.log (diagonalConnectionProbability μ m)
  let b := fun n =>
    -Real.log (μ.real (connectionEvent (0, 0)
      (PottsDiscontinuity.diagonalSite n)))
  have hEven (m : ℕ) : b (2 * m) = a m := by
    simp [a, b, diagonalConnectionProbability, diagonalSite_even]
  have hOdd (m : ℕ) : b (2 * m + 1) = a m := by
    simp [a, b, diagonalConnectionProbability, diagonalSite_odd]
  have hdiag := tendsto_rate_of_even_odd_subsequence a b aInf hrate hEven hOdd
  refine ⟨aInf, haInf, ?_⟩
  assumption

/-!
# Free limit and connection rate on the rotated lattice

The rotated configuration space is transported through the graph isomorphism
with the square lattice. Image-box laws are the corresponding transported free
finite-box laws. The free-box uniqueness theorem therefore gives the same limit
along every nested exhaustive sequence of image boxes.
-/

/-- Edge configurations on the rotated lattice `L`. -/
abbrev RotatedConfiguration := rotatedLattice.edgeSet → Bool

/-- Coordinate transport of whole-lattice configurations from `ℤ²` to `L`. -/
def rotatedConfigurationHomeomorph :
    LatticeConfiguration ≃ₜ RotatedConfiguration :=
  Homeomorph.piCongrLeft (Y := fun _ : rotatedLattice.edgeSet => Bool)
    (SimpleGraph.Iso.mapEdgeSet rotatedLatticeIso.symm)

/-- The free random-cluster measure on `L`, defined by transporting the unique
square-lattice free-box limit through the graph isomorphism. -/
def rotatedFreeBoxLimit (θ : Parameters) : ProbabilityMeasure RotatedConfiguration :=
  ProbabilityMeasure.map (Classical.choose (freeBoxLimit_existsUnique θ))
    rotatedConfigurationHomeomorph

/-- The rotated event of connection is the pullback of the finite-witness
connection event under the lattice graph isomorphism. -/
def rotatedConnectionEvent (u v : RotatedVertex) : Set RotatedConfiguration :=
  rotatedConfigurationHomeomorph.symm ⁻¹'
    connectionEvent (rotatedVertexEquiv u) (rotatedVertexEquiv v)

theorem rotatedConnectionEvent_isMeasurableSet (u v : RotatedVertex) :
    MeasurableSet (rotatedConnectionEvent u v) :=
  (connectionEvent_isMeasurableSet (rotatedVertexEquiv u) (rotatedVertexEquiv v)).preimage
    rotatedConfigurationHomeomorph.symm.continuous_toFun.measurable

/-- Connection probabilities are preserved by the rotated-lattice isomorphism. -/
theorem rotatedFreeBoxLimit_connectionProbability (θ : Parameters)
    (u v : RotatedVertex) :
    rotatedFreeBoxLimit θ (rotatedConnectionEvent u v) =
      Classical.choose (freeBoxLimit_existsUnique θ)
        (connectionEvent (rotatedVertexEquiv u) (rotatedVertexEquiv v)) := by
  have hpre : rotatedConfigurationHomeomorph.toFun ⁻¹' rotatedConnectionEvent u v =
      connectionEvent (rotatedVertexEquiv u) (rotatedVertexEquiv v) := by
    ext ω
    simp [rotatedConnectionEvent]
  have hmap := ProbabilityMeasure.map_apply (Classical.choose (freeBoxLimit_existsUnique θ))
      rotatedConfigurationHomeomorph.continuous_toFun.measurable.aemeasurable
      (rotatedConnectionEvent_isMeasurableSet u v)
  rw [hpre] at hmap
  assumption

/-- The origin of `L`. -/
def rotatedLatticeOrigin : RotatedVertex :=
  ⟨(0, 0), ⟨0, by simp⟩⟩

/-- The point `(0,2n)` on `L`, whose square-lattice image is `(n,n)`. -/
def rotatedDiagonalSite (n : ℕ) : RotatedVertex :=
  ⟨(0, 2 * n), ⟨n, by ring⟩⟩

@[simp] theorem rotatedVertexEquiv_origin :
    rotatedVertexEquiv rotatedLatticeOrigin = (0, 0) := rfl

@[simp] theorem rotatedVertexEquiv_diagonalSite (n : ℕ) :
    rotatedVertexEquiv (rotatedDiagonalSite n) = ((n : ℤ), (n : ℤ)) := rotatedVertexEquiv_apply_origin_to_even_site n

/-- The rotated free connection probability from `0` to `(0,2n)`. -/
def rotatedDiagonalConnectionProbability (θ : Parameters) (n : ℕ) : NNReal :=
  rotatedFreeBoxLimit θ
    (rotatedConnectionEvent rotatedLatticeOrigin (rotatedDiagonalSite n))

theorem rotatedDiagonalConnectionProbability_eq (θ : Parameters) (n : ℕ) :
    rotatedDiagonalConnectionProbability θ n =
      Classical.choose (freeBoxLimit_existsUnique θ)
        (connectionEvent (0, 0) (n, n)) := by
  simp [rotatedDiagonalConnectionProbability, rotatedFreeBoxLimit_connectionProbability,
    Prod.forall, rotatedVertexEquiv_origin, rotatedVertexEquiv_diagonalSite]

/-- On the rotated lattice, the exponent per graph-distance `2n` has the same
limit as the frozen diagonal-site sequence. -/
theorem rotated_correlation_rate_exists (θ : Parameters) :
    ∃ aInf : ℝ, 0 ≤ aInf ∧
      Tendsto (fun n : ℕ =>
        -Real.log (rotatedDiagonalConnectionProbability θ n) /
          (2 * n : ℕ)) atTop (𝓝 (aInf / 2)) ∧
      Tendsto (fun n : ℕ =>
        -Real.log ((Classical.choose (freeBoxLimit_existsUnique θ)).toMeasure.real
          (connectionEvent (0, 0) (PottsDiscontinuity.diagonalSite n))) /
            n) atTop (𝓝 (aInf / 2)) := by
  let ν := Classical.choose (freeBoxLimit_existsUnique θ)
  obtain ⟨aInf, haInf, hdiag⟩ := diagonalSite_correlation_rate_exists θ ν.toMeasure
    (isRCInfiniteVolumeLimit_of_freeBox_tendsto θ ν ((Classical.choose_spec (freeBoxLimit_existsUnique θ)).1
          (fun _ => (0, 0)) (fun n => n)
          origin_latticeBox_nested origin_latticeBox_exhaustive))
  have hdouble : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    omega
  have hdiagDouble := hdiag.comp hdouble
  have hterms (n : ℕ) :
      -Real.log (rotatedDiagonalConnectionProbability θ n) /
          (2 * n : ℕ) =
        -Real.log (ν.toMeasure.real (connectionEvent (0, 0)
          (PottsDiscontinuity.diagonalSite (2 * n)))) /
            (2 * n : ℕ) := by
    rw [rotatedDiagonalConnectionProbability_eq]
    simp [Prod.forall, Nat.cast_mul, Nat.cast_ofNat, diagonalSite_even,
      ProbabilityMeasure.measureReal_eq_coe_coeFn, ν]
  refine ⟨aInf, haInf, by
    refine hdiagDouble.congr' ?_
    filter_upwards with n
    exact (hterms n).symm, ?_⟩
  assumption

/-- The rotated-lattice rate agrees with the diagonal-site rate for any
measure satisfying the frozen free-limit characterization. -/
theorem rotated_correlation_rate_exists_for_limit (θ : Parameters)
    (μ : Measure LatticeConfiguration)
    (hμ : PottsDiscontinuity.IsRCInfiniteVolumeLimit
      θ.toP θ.toQ 0 μ) :
    ∃ aInf : ℝ, 0 ≤ aInf ∧
      Tendsto (fun n : ℕ =>
        -Real.log (rotatedDiagonalConnectionProbability θ n) /
          (2 * n : ℕ)) atTop (𝓝 (aInf / 2)) ∧
      Tendsto (fun n : ℕ =>
        -Real.log (μ.real (connectionEvent (0, 0)
          (PottsDiscontinuity.diagonalSite n))) / n)
        atTop (𝓝 (aInf / 2)) := by
  obtain ⟨aInf, haInf, hrot, hdiag⟩ := rotated_correlation_rate_exists θ
  let ν := Classical.choose (freeBoxLimit_existsUnique θ)
  exact ⟨aInf, haInf, hrot, by
    refine hdiag.congr' ?_
    rw [PottsDiscontinuity.rc_limit_unique θ.toP θ.toQ 0 μ ν.toMeasure hμ
      (isRCInfiniteVolumeLimit_of_freeBox_tendsto θ ν ((Classical.choose_spec (freeBoxLimit_existsUnique θ)).1
            (fun _ => (0, 0)) (fun n => n)
            origin_latticeBox_nested origin_latticeBox_exhaustive))]⟩

end PottsDiscontinuity.CorrLength
