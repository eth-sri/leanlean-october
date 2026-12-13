module

public import PottsDiscontinuity.Duality.Comparison
public import PottsDiscontinuity.Duality.ReverseInfiniteDuality
public import PottsDiscontinuity.RCInfinite.GraphModification

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.Duality

open MeasureTheory FK FK.Medial Filter Topology
open scoped Classical

/-! Isometry and translation covariance of the actual free two-point function. -/

/-- A lattice isomorphism transports the actual open graph edge by edge. -/
def wholePlaneOpenGraphIso (e : squareLattice ≃g squareLattice) (ω : LatticeConfiguration) :
    wholePlaneOpenPrimalGraph ω ≃g
      wholePlaneOpenPrimalGraph (latticeConfigurationIsoHomeomorph e ω) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    have hidx (h : squareLattice.Adj (e.toEquiv u) (e.toEquiv v)) :
        SimpleGraph.Iso.mapEdgeSet e.symm ⟨s(e.toEquiv u, e.toEquiv v), squareLattice.mem_edgeSet.mpr h⟩ =
          ⟨s(u, v), squareLattice.mem_edgeSet.mpr (e.map_rel_iff'.1 h)⟩ := by
      apply Subtype.ext
      simp
    constructor
    · rintro ⟨hadj, hopen⟩
      refine ⟨e.map_rel_iff'.1 hadj, ?_⟩
      rw [latticeConfigurationIsoHomeomorph_apply, hidx hadj] at hopen
      exact hopen
    · rintro ⟨hadj, hopen⟩
      refine ⟨e.map_rel_iff'.2 hadj, ?_⟩
      rw [latticeConfigurationIsoHomeomorph_apply, hidx (e.map_rel_iff'.2 hadj)]
      exact hopen

lemma connectionEvent_preimage_iso (e : squareLattice ≃g squareLattice) (u v : LatticeVertex) :
    latticeConfigurationIsoHomeomorph e ⁻¹' connectionEvent (e u) (e v) =
      connectionEvent u v := by
  ext ω
  change (rcInfiniteOpenGraph (latticeConfigurationIsoHomeomorph e ω)).Reachable (e u) (e v) ↔
    (rcInfiniteOpenGraph ω).Reachable u v
  rw [← wholePlaneOpenPrimalGraph_eq_rcInfiniteOpenGraph,
    ← wholePlaneOpenPrimalGraph_eq_rcInfiniteOpenGraph]
  exact SimpleGraph.Iso.reachable_iff (φ := wholePlaneOpenGraphIso e ω)

/-- Actual free connectivity probabilities respect every box-preserving lattice symmetry. -/
theorem free_connection_symmetry (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ)
    (e : squareLattice ≃g squareLattice)
    (hbox : ∀ c v r, e v ∈ latticeBox (e c) r ↔ v ∈ latticeBox c r)
    (u v : LatticeVertex) :
    μ (connectionEvent (e u) (e v)) = μ (connectionEvent u v) := by
  have h := congrArg (fun ν : Measure LatticeConfiguration => ν (connectionEvent (e u) (e v)))
    (free_limit_map_latticeIso θ μ hμ e hbox)
  rw [Measure.map_apply (latticeConfigurationIsoHomeomorph_measurable e)
    (connectionEvent_measurableSet _ _), connectionEvent_preimage_iso] at h
  exact h.symm

/-- The actual free two-point probability with one endpoint at the origin. -/
def twoPoint (μ : Measure LatticeConfiguration) (x : LatticeVertex) : ℝ :=
  μ.real (connectionEvent 0 x)

lemma connectionEvent_symm (u v : LatticeVertex) : connectionEvent u v = connectionEvent v u := by
  ext ω
  exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma free_connection_translate (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ) (a u v : LatticeVertex) :
    μ (connectionEvent (u + a) (v + a)) = μ (connectionEvent u v) := free_connection_symmetry θ μ hμ (latticeTranslationIso a)
      (mem_latticeBox_translate_iff a) u v

/-- Infinite-volume FKG and translation invariance yield supermultiplicativity. -/
theorem twoPoint_mul_le (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ) (x y : LatticeVertex) :
    twoPoint μ x * twoPoint μ y ≤ twoPoint μ (x + y) := by
  have := hμ.1
  have h := free_connection_mul_le θ μ hμ 0 x (x + y)
  have ht := free_connection_translate θ μ hμ x 0 y
  simp [add_comm] at ht
  rw [ht] at h
  simpa [twoPoint, Measure.real_def, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (measure_ne_top μ (connectionEvent 0 (x + y))) h

lemma twoPoint_neg (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ) (x : LatticeVertex) :
    twoPoint μ (-x) = twoPoint μ x := by
  have ht := free_connection_translate θ μ hμ x 0 (-x)
  rw [zero_add, neg_add_cancel, connectionEvent_symm] at ht
  exact congrArg ENNReal.toReal ht.symm

/-- Reflection in the horizontal axis. -/
def latticeFlipYIso : squareLattice ≃g squareLattice where
  toFun v := (v.1, -v.2)
  invFun v := (v.1, -v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_rel_iff' := by
    intro u v
    simp [squareLattice_adj_iff]
    omega

lemma mem_latticeBox_flipY_iff (c v : LatticeVertex) (r : ℕ) :
    latticeFlipYIso v ∈ latticeBox (latticeFlipYIso c) r ↔ v ∈ latticeBox c r := by
  change (v.1, -v.2) ∈ latticeBox (c.1, -c.2) r ↔ _
  simp [mem_latticeBox]
  omega

lemma twoPoint_flipY (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ) (x : LatticeVertex) :
    twoPoint μ (x.1, -x.2) = twoPoint μ x := 
  congrArg ENNReal.toReal (free_connection_symmetry θ μ hμ latticeFlipYIso mem_latticeBox_flipY_iff 0 x)

lemma twoPoint_quarterTurn (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ) (x : LatticeVertex) :
    twoPoint μ (-x.2, x.1) = twoPoint μ x := 
  congrArg ENNReal.toReal (free_connection_symmetry θ μ hμ latticeQuarterTurnIso
    mem_latticeBox_quarterTurn_iff 0 x)

/-- With only finite clusters, the union of the clusters of a segment is
finite, so its dual boundary connects opposite rays. -/
theorem opposite_of_no_infinite (ω : LatticeConfiguration) (hno : ω ∉ existsInfiniteCluster) (n : ℕ) :
    ∃ t : ℕ × ℕ, n ≤ t.1 ∧ wholePlaneDualConfigurationHomeomorph ω ∈
      connectionEvent (t.1,0) (-t.2,0) := by
  let S := Set.Icc (-(n:ℤ)) n
  have hs : (⋃ a ∈ S, cluster ω (a,0)).Finite :=
    (Set.finite_Icc ..).biUnion (fun a _ => by_contra fun h => hno ⟨_,h⟩)
  have hn (a : ℤ) (ha : -(n:ℤ) ≤ a) (ha' : a ≤ n) : (a,0) ∈ hs.toFinset :=
    hs.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨a,⟨ha,ha'⟩,SimpleGraph.Reachable.refl _⟩)
  have hc (b : LatticeBond) (hb : ¬(b.source ∈ hs.toFinset ↔ b.target ∈ hs.toFinset)) :
      (rcInfiniteOpenGraph (wholePlaneDualConfigurationHomeomorph ω)).Reachable (b.faceBase false) (b.faceBase true) := by
    have ho : latticeConfigurationBondState ω b ≠ true := by
      intro he
      have hr := ((wholePlaneOpenPrimalGraph_adj_bond ω b).mpr he).reachable
      rw [wholePlaneOpenPrimalGraph_eq_rcInfiniteOpenGraph] at hr
      apply hb
      simp only [hs.mem_toFinset,Set.mem_iUnion,exists_prop]
      exact ⟨fun ⟨a,ha,h⟩ => ⟨a,ha,h.trans hr⟩,fun ⟨a,ha,h⟩ => ⟨a,ha,h.trans hr.symm⟩⟩
    rw [← wholePlaneOpenPrimalGraph_eq_rcInfiniteOpenGraph,
      ← dualBondOfPrimal_source,← dualBondOfPrimal_target]
    apply SimpleGraph.Adj.reachable
    rw [wholePlaneOpenPrimalGraph_adj_bond]; simp [ho]
  obtain ⟨a,b,ha,hb,hr⟩ := opposite hs.toFinset hc n hn
  refine ⟨(a.toNat,(-b).toNat),by dsimp;omega,?_⟩
  simpa [Int.toNat_of_nonneg (show 0 ≤ a by omega),Int.toNat_of_nonneg (show 0 ≤ -b by omega),connectionEvent,cluster] using hr

/-- The probability that the dual of the wired limit connects two points of
opposite rays has a summable majorant. Apply Borel–Cantelli. -/
theorem wired_ae_existsInfiniteCluster_of_free_decay (q : Set.Ici (1:ℝ))
    (μ ν : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit (criticalParameters q).toP (criticalParameters q).toQ 0 μ)
    (hν : IsRCInfiniteVolumeLimit (criticalParameters q).toP (criticalParameters q).toQ 1 ν)
    (C c : ℝ) (hc : 0 < c)
    (hdecay : ∀ x : LatticeVertex, twoPoint μ x ≤
      C * Real.exp (-c * (|(x.1 : ℝ)| + |(x.2 : ℝ)|))) :
    ∀ᵐ ω ∂ν, ω ∈ existsInfiniteCluster := by
  have := hμ.1
  let D := wholePlaneDualConfigurationHomeomorph
  let E (t : ℕ × ℕ) := connectionEvent (t.1,0) (-t.2,0)
  have hs : Summable (fun a : ℕ => Real.exp (-c * a)) := by
    simpa [mul_comm] using Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos hc)
  have ht : ∑' t, ν.map D (E t) ≠ ⊤ := by
    apply ne_top_of_le_ne_top ((hs.mul_of_nonneg hs (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le)).mul_left C).tsum_ofReal_ne_top
    apply ENNReal.tsum_le_tsum
    rintro ⟨a,b⟩
    refine (critical_connection_bound q μ ν hμ hν _ _).trans ?_
    let u : LatticeVertex := (a,0)
    let w : LatticeVertex := (-b,0)
    have ht := free_connection_translate (criticalParameters q) μ hμ u 0 (w-u)
    rw [zero_add,sub_add_cancel] at ht
    rw [ht,← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    apply (hdecay _).trans
    simp [u,w,← Real.exp_add]
    apply le_of_eq; congr 2;rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b])];ring
  filter_upwards [ae_of_ae_map D.measurable.aemeasurable (ae_finite_setOfPred_mem ht)] with ω hω
  by_contra hno
  obtain ⟨N,hN⟩ := (hω.image Prod.fst).bddAbove
  obtain ⟨t,ht',he⟩ := opposite_of_no_infinite ω hno (N+1)
  exact Nat.not_succ_le_self N (ht'.trans (hN ⟨t,he,rfl⟩))

/-!
# A positive logarithmic rate gives a diagonal exponential bound

The index here is exactly the frozen index: `diagonalSite n = (⌊n/2⌋,⌊n/2⌋)`.
The theorem does not substitute `(n,n)` or infer off-diagonal bounds.
-/

/-- Every smaller positive rate admits a uniform exponential bound, absorbing
the finite initial segment into the prefactor. No positivity of `f` is needed. -/
theorem exponential_bound_of_pos_logarithmic_rate
    (f : ℕ → ℝ) (hf : ∀ n, f n ≤ 1) (L c : ℝ) (hc : 0 < c) (hcL : c < L)
    (hrate : Tendsto (fun n : ℕ => -(1 / n) * Real.log (f n)) atTop (𝓝 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, f n ≤ C * Real.exp (-c * n) := by
  have hevent := hrate.eventually (eventually_gt_nhds hcL)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hevent.and (eventually_ge_atTop 1))
  refine ⟨Real.exp (c * N), Real.exp_pos _, ?_⟩
  intro n
  by_cases hn : N ≤ n
  · have hdiv : c < -Real.log (f n) / n := by
      convert (hN n hn).1 using 1; ring
    have hlog : Real.log (f n) ≤ -c * n := by
      have hmul := (lt_div_iff₀ (by exact_mod_cast (hN n hn).2)).1 hdiv
      linarith
    calc
      f n ≤ Real.exp (-c * n) := Real.le_exp_of_log_le hlog
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_nonneg _)
        (Real.one_le_exp_iff.2 (mul_nonneg hc.le (Nat.cast_nonneg _)))
  · have hnN : (n : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt (lt_of_not_ge hn)
    calc
      f n ≤ 1 := hf n
      _ ≤ _ := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        nlinarith only [mul_nonneg hc.le (sub_nonneg.2 hnN)]

/-- Apply the quantitative rate lemma to the exact frozen diagonal two-point
probabilities of any probability measure on lattice configurations. -/
theorem diagonal_exponential_bound_of_pos_rate
    (μ : Measure FK.LatticeConfiguration) [IsProbabilityMeasure μ]
    (L : ℝ) (hL : 0 < L)
    (hrate : Tendsto (fun n : ℕ => -(1 / n) *
      Real.log (μ.real (connectionEvent 0 (diagonalSite n)))) atTop (𝓝 L)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ,
      μ.real (connectionEvent 0 (diagonalSite n)) ≤ C * Real.exp (-c * n) := by
  obtain ⟨C, hC, hbound⟩ := exponential_bound_of_pos_logarithmic_rate
    (fun n => μ.real (connectionEvent 0 (diagonalSite n)))
    (fun _ => measureReal_le_one) L (L / 2) (by positivity) (by linarith) hrate
  exact ⟨C, L / 2, hC, by positivity, hbound⟩

/-! FKG and the actual free-limit symmetries compare every direction with the
exact frozen diagonal sequence. The fourth power accounts for two reflections. -/

lemma twoPoint_pow_four_le_diagonal (θ : Parameters) (μ : Measure LatticeConfiguration)
    (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ) (x : LatticeVertex) :
    twoPoint μ x ^ 4 ≤ twoPoint μ (2 * x.1, 2 * x.1) := by
  have h₁ := twoPoint_mul_le θ μ hμ x (x.1, -x.2)
  rw [twoPoint_flipY θ μ hμ] at h₁
  have heq : x + (x.1, -x.2) = (2 * x.1, 0) := by ext <;> simp; ring
  rw [heq, ← pow_two] at h₁
  have h₂ := twoPoint_mul_le θ μ hμ (2 * x.1, 0) (0, 2 * x.1)
  have hrot := twoPoint_quarterTurn θ μ hμ (2 * x.1, 0)
  simp [neg_zero] at hrot
  rw [hrot, ← pow_two] at h₂
  have heq₂ : (2 * x.1, 0) + (0, 2 * x.1) = (2 * x.1, 2 * x.1) := by simp
  rw [heq₂] at h₂
  nlinarith

lemma twoPoint_pow_four_le_diagonalSite_fst (θ : Parameters)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ)
    (x : LatticeVertex) :
    twoPoint μ x ^ 4 ≤ twoPoint μ (diagonalSite (4 * x.1.natAbs)) := by
  have hd (m : ℕ) : diagonalSite (4 * m) = (2 * (m : ℤ), 2 * (m : ℤ)) := by
    unfold diagonalSite
    have : 4 * m / 2 = 2 * m := by omega
    simp_all
  rw [hd]
  by_cases hx : 0 ≤ x.1
  · simpa [Int.natCast_natAbs, abs_of_nonneg hx] using
      twoPoint_pow_four_le_diagonal θ μ hμ x
  · have heq : (2 * (x.1.natAbs : ℤ), 2 * (x.1.natAbs : ℤ)) =
        -(2 * x.1, 2 * x.1) := by
      simp [Int.natCast_natAbs, abs_of_nonpos (le_of_not_ge hx), Prod.neg_mk]
    rw [heq, twoPoint_neg θ μ hμ]
    apply twoPoint_pow_four_le_diagonal <;> assumption

/-- A uniform comparison with the diagonal at four times the larger coordinate. -/
theorem twoPoint_pow_four_le_diagonalSite (θ : Parameters)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ)
    (x : LatticeVertex) :
    twoPoint μ x ^ 4 ≤ twoPoint μ
      (diagonalSite (4 * max x.1.natAbs x.2.natAbs)) := by
  by_cases hx : x.2.natAbs ≤ x.1.natAbs
  · rw [max_eq_left hx]
    apply twoPoint_pow_four_le_diagonalSite_fst <;> assumption
  · rw [max_eq_right (le_of_not_ge hx)]
    simpa [Int.natAbs_neg, twoPoint_quarterTurn θ μ hμ] using
      twoPoint_pow_four_le_diagonalSite_fst θ μ hμ (-x.2, x.1)

/-- Diagonal exponential decay implies exponential decay in every lattice direction.
The constants reflect the exact frozen diagonal indexing. -/
theorem free_exponential_decay_of_diagonal_bound (θ : Parameters)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ)
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hdiag : ∀ n : ℕ, twoPoint μ (diagonalSite n) ≤ C * Real.exp (-c * n)) :
    ∀ x : LatticeVertex, twoPoint μ x ≤
      (C + 1) * Real.exp (-(c / 2) * (|(x.1 : ℝ)| + |(x.2 : ℝ)|)) := by
  intro x
  let m := max x.1.natAbs x.2.natAbs
  let s := |(x.1 : ℝ)| + |(x.2 : ℝ)|
  have hm₁ : |(x.1 : ℝ)| ≤ m := by
    aesop
  have hm₂ : |(x.2 : ℝ)| ≤ m := by
    exact_mod_cast by
      rw [← Int.natCast_natAbs]
      omega
  have hs : s ≤ 2 * m := by linarith
  have hcoeff : C ≤ (C + 1) ^ 4 := by
    have h₂ : C + 1 ≤ (C + 1) ^ 4 := le_self_pow₀ (by linarith) (by decide)
    linarith
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0)
    (mul_nonneg (by linarith) (Real.exp_nonneg _))
  calc
    _ ≤ twoPoint μ (diagonalSite (4 * m)) :=
      twoPoint_pow_four_le_diagonalSite θ μ hμ x
    _ ≤ C * Real.exp (-c * (4 * m : ℕ)) := hdiag _
    _ ≤ (C + 1) ^ 4 * Real.exp (-2 * c * s) := by
      apply mul_le_mul hcoeff (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _)
        (by positivity)
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left hs hc.le]
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring

/-- A positive logarithmic rate along the frozen diagonal implies full ℓ¹ decay
for every actual free infinite-volume limit. -/
theorem free_exponential_decay_of_pos_diagonal_rate (θ : Parameters)
    (μ : Measure LatticeConfiguration) (hμ : IsRCInfiniteVolumeLimit θ.toP θ.toQ 0 μ)
    (L : ℝ) (hL : 0 < L)
    (hrate : Tendsto (fun n : ℕ => -(1 / n) *
      Real.log (twoPoint μ (diagonalSite n))) atTop (𝓝 L)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : LatticeVertex,
      twoPoint μ x ≤ C * Real.exp (-c * (|(x.1 : ℝ)| + |(x.2 : ℝ)|)) := by
  have := hμ.1
  obtain ⟨C, c, hC, hc, hb⟩ := diagonal_exponential_bound_of_pos_rate μ L hL hrate
  exact ⟨C + 1, c / 2, by positivity, by positivity,
    free_exponential_decay_of_diagonal_bound θ μ hμ C c hC hc hb⟩

/-- The free limit has no infinite cluster, whereas the wired limit has one
almost surely and percolates at the origin. -/
theorem critical_discontinuity_of_pos_diagonal_rate (q : Set.Ici 1)
    (μ₀ μ₁ : Measure LatticeConfiguration)
    (hμ₀ : IsRCInfiniteVolumeLimit (criticalParameters q).toP (criticalParameters q).toQ 0 μ₀)
    (hμ₁ : IsRCInfiniteVolumeLimit (criticalParameters q).toP (criticalParameters q).toQ 1 μ₁)
    (L : ℝ) (hL : 0 < L)
    (hrate : Tendsto (fun n : ℕ => -(1 / n) *
      Real.log (twoPoint μ₀ (diagonalSite n))) atTop (𝓝 L)) :
    μ₀ existsInfiniteCluster = 0 ∧ 0 < μ₁ (infiniteClusterAt 0) ∧ μ₁ existsInfiniteCluster = 1 := by
  have hf := hμ₀.1
  have hw := hμ₁.1
  obtain ⟨C,c,hC,hc,hb⟩ := free_exponential_decay_of_pos_diagonal_rate
    (criticalParameters q) μ₀ hμ₀ L hL hrate
  have ho : μ₁ existsInfiniteCluster = 1 :=
    (mem_ae_iff_prob_eq_one RCInfinite.measurableSet_infiniteClusterEvent).mp
      (wired_ae_existsInfiniteCluster_of_free_decay q μ₀ μ₁ hμ₀
        hμ₁ C c hc hb)
  refine ⟨?_, ?_, ho⟩
  · apply nonpos_iff_eq_zero.mp
    apply not_lt.mp
    intro he
    apply ((RCInfinite.infiniteCluster_pos_iff_origin_pos (criticalParameters q) 0 μ₀ hμ₀).mp he).ne'
    apply infiniteClusterAt_zero_of_exponential_decay μ₀ C c hc
    intro x
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ _)]
    exact ENNReal.ofReal_le_ofReal (hb x)
  · apply (RCInfinite.infiniteCluster_pos_iff_origin_pos (criticalParameters q) 1 μ₁ hμ₁).mp
    change 0 < μ₁ existsInfiniteCluster
    rw [ho]
    exact zero_lt_one

end PottsDiscontinuity.Duality
