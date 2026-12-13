module

public import PottsDiscontinuity.TorusRC.WindingEnergy

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.FK.Cut

open Finset

/-!
## Obstruction to simultaneous crossings

Use a horizontal ray pointing left from a vertex of the first path. Count how many
times (with signs) the second path crosses it. `flux` counts the contribution of
one edge; `sweep` records the contribution when moving the ray's base. For two
nonintersecting edges the two differences agree. We apply this to alternating
diagonal edges in the lifted strips.
-/

def below (p x : (ℤ × ℤ)) : ℤ := if x.2 < p.2 then 1 else 0

def flux (p x y : (ℤ × ℤ)) : ℤ :=
  if (if x.2 = p.2 then x.1 else y.1) < p.1 then below p y - below p x else 0

def sweep (p q x : (ℤ × ℤ)) : ℤ :=
  if x.1 < if x.2 = p.2 then p.1 else q.1 then below p x - below q x else 0

theorem exclude (P Q : ℕ → (ℤ × ℤ)) (m n : ℕ)
    (hy : ∀ i, (Q 0).2 < (P i).2 ∧ (P i).2 ≤ (Q n).2)
    (hx : ∀ j < n, flux (P 0) (Q j) (Q (j+1)) = 0 ∧
      flux (P m) (Q j) (Q (j+1)) = below (P m) (Q (j+1)) - below (P m) (Q j))
    (hd : ∀ i < m, ∀ j < n,
      flux (P i) (Q j) (Q (j+1)) - flux (P (i+1)) (Q j) (Q (j+1)) =
      sweep (P i) (P (i+1)) (Q (j+1)) - sweep (P i) (P (i+1)) (Q j)) : False := by
  let F i := ∑ j ∈ range n, flux (P i) (Q j) (Q (j+1))
  have he : F m = F 0 := by
    apply sub_eq_zero.mp
    rw [← sum_range_sub]
    refine sum_eq_zero fun i hi => neg_eq_zero.mp ?_
    unfold F
    rw [neg_sub, ← sum_sub_distrib,
      sum_congr rfl (fun j hj => hd i (mem_range.mp hi) j (mem_range.mp hj)),
      sum_range_sub (fun j => sweep (P i) (P (i+1)) (Q j))]
    simp [sweep, below, (hy _).1, not_lt.mpr (hy _).2]
  unfold F at he
  rw [sum_eq_zero (fun j hj => (hx j (mem_range.mp hj)).1),
    sum_congr rfl (fun j hj => (hx j (mem_range.mp hj)).2),
    sum_range_sub (fun j => below (P m) (Q j))] at he
  simp [below, (hy _).1, not_lt.mpr (hy _).2] at he

end PottsDiscontinuity.FK.Cut

namespace PottsDiscontinuity.TorusRC

open Set Torus CorrLength SixVertex Filter TorusTopology
section

variable {N M : ℕ}

/-! # Geometric disjointness of actual primal and translated dual paths -/

/-- The odd-cell embedding of a dual path represented on the primal carrier. -/
def dualShiftCell (u : RotatedVertex) : ℤ × ℤ := (u.val.1+1,u.val.2)

theorem primal_ne_dualShift (u v : RotatedVertex) : u.val ≠ dualShiftCell v := by
  intro h
  obtain ⟨k,hk⟩ := u.property
  obtain ⟨l,hl⟩ := v.property
  rw [h] at hk
  dsimp [dualShiftCell] at hk
  omega

theorem periodicCoordinate_add_one (hp : 0 < N) (z : ℤ) :
    periodicCoordinate hp (z+1) = nxt (periodicCoordinate hp z) := by
  have h := congrArg nxt (TorusTopology.periodicCoordinate_sub_one hp (z+1))
  simpa only [add_sub_cancel_right,nxt,prv,Equiv.apply_symm_apply] using h.symm

open FK.Cut

private theorem diagonal_cell {u v x y : ℤ × ℤ}
    (hu : |u.1 - v.1| = 1) (hv : |u.2 - v.2| = 1)
    (hx : |x.1 - y.1| = 1) (hy : |x.2 - y.2| = 1)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (h : (max u.1 v.1, max u.2 v.2) ≠ (max x.1 y.1, max x.2 y.2)) :
    flux u x y - flux v x y = sweep u v y - sweep u v x := by
  simp [Ne, Prod.ext_iff, abs_eq] at *
  -- Where the two edges have endpoints at the same height, their horizontal
  -- order is constant (otherwise they would be diagonals of the same cell).
  grind (splits := 24) [flux, sweep, below]

private theorem diagonal_flux {u v x y : ℤ × ℤ}
    (hul : u.1 ≤ x.1) (hur : x.1 ≤ v.1) (hvl : u.1 ≤ y.1) (hvr : y.1 ≤ v.1)
    (hx : v ≠ x) (hy : v ≠ y) (he : |x.2 - y.2| = 1) :
    flux u x y = 0 ∧ flux v x y = below v y - below v x := by
  simp [Ne, Prod.ext_iff, abs_eq] at *
  grind [flux, below]

private theorem opposite_indices (hNp : 0 < N) (hMp : 0 < M) (A : RCConfig N M)
    (u v x y : RotatedVertex)
    (hopenP : translatedDualConfig A (liftedEdgeIndex hNp hMp u v) = true)
    (hopenQ : A (liftedEdgeIndex hNp hMp x y) = true) :
    (max u.val.1 v.val.1, max u.val.2 v.val.2) ≠
      (max (dualShiftCell x).1 (dualShiftCell y).1, max (dualShiftCell x).2 (dualShiftCell y).2) := by
  intro hgeo
  have hidx : liftedEdgeIndex hNp hMp u v =
      (nxt (liftedEdgeIndex hNp hMp x y).1,(liftedEdgeIndex hNp hMp x y).2) := by
    apply Prod.ext
    · have hh := congrArg Prod.fst hgeo
      dsimp [dualShiftCell] at hh
      rw [max_add_add_right] at hh
      change periodicCoordinate hNp (max u.val.1 v.val.1) = _
      rw [hh,periodicCoordinate_add_one]
      rfl
    · have hh := congrArg Prod.snd hgeo
      dsimp [dualShiftCell] at hh
      change periodicCoordinate hMp (max u.val.2 v.val.2) =
        periodicCoordinate hMp (max x.val.2 y.val.2)
      rw [hh]
  rw [hidx] at hopenP
  change shiftRCConfig (dualConfig A)
    (nxt (liftedEdgeIndex hNp hMp x y).1,(liftedEdgeIndex hNp hMp x y).2) = true at hopenP
  rw [shiftRCConfig_nxt] at hopenP
  change Bool.not (A (liftedEdgeIndex hNp hMp x y)) = true at hopenP
  rw [hopenQ] at hopenP
  contradiction

/-! # The zero-rate upper-tail case

This module records the exact `r = 1` case of (3.16), where the right-hand
side is zero. It is independent of the exponential estimate for `r ≥ 2`.
-/

/-- Configurations with at least `r` units of vertical loop winding. -/
def torusRCVerticalTail (hN : Even N) (hM : Even M) (j : Fin M) (r : ℕ) :
    Set (RCConfig N M) :=
  {A | r ≤ rcVerticalWinding hN hM j A}

/-- A positive even period parametrized without the empty period. -/
def positiveEvenPeriod (n : ℕ) : ℕ := 2 * (n + 1)

theorem positiveEvenPeriod_even (n : ℕ) : Even (positiveEvenPeriod n) := 
  ⟨n + 1, by simp [positiveEvenPeriod]; ring⟩

theorem positiveEvenPeriod_pos (n : ℕ) : 0 < positiveEvenPeriod n := by
  simp [positiveEvenPeriod]

/-! # Barrier and seam-closed cylinder events for Lemma 3.15 -/

/-- A left-to-right primal crossing of the lifted strip with horizontal
coordinates in `[0,3n]`. The vertical coordinate is unrestricted, so this is
the annular crossing used in the source event B. -/
def torusRCLeftStripCrossing (hN : 0 < N) (hM : 0 < M)
    (A : RCConfig N M) (n : ℕ) : Prop :=
  ∃ u v : RotatedVertex,
    u.val.1 = 0 ∧ v.val.1 = (3 * n : ℕ) ∧
      (liftedStripGraph hN hM A 0 (3 * n : ℕ)).Reachable u v

/-- Every indexed primal edge crossing the seam row is open, except for one. -/
def torusRCSeamAllButOneOpen (hM : 0 < M)
    (A : RCConfig N M) : Prop :=
  ∃ i₀ : Fin N,
    A (i₀, ⟨0, hM⟩) = false ∧
      ∀ i : Fin N, i ≠ i₀ → A (i, ⟨0, hM⟩) = true

/-- Source event B: no primal crossing of the left annular strip, and all but
one of the indexed primal seam edges are open. The absence of the crossing is
equivalent, by annular crossing duality, to the dual winding barrier used by
the topological implication. -/
def torusRCBarrier (hN : 0 < N) (hM : 0 < M) (n : ℕ) : Set (RCConfig N M) :=
  {A | ¬ torusRCLeftStripCrossing hN hM A n ∧ torusRCSeamAllButOneOpen hM A}

/-- Closing all indexed edges in the seam row cuts the vertical torus into a
cylinder with distinct bottom and top rows. -/
def torusRCSeamClosed (A : RCConfig N M) : RCConfig N M :=
  fun e => if e.2.val = 0 then false else A e

/-- The clean cylinder crossing event used in the premise `hUr` below: there are `r` different
open primal clusters of the seam-closed configuration, each joining row zero
to the top row. The vertices are existential, so the event handles every
horizontal location and both checkerboard parities. -/
def torusRCSeamClosedCylinderCrossings (hN : Even N) (hM : Even M)
    (r : ℕ) (A : RCConfig N M) : Prop :=
  ∃ x : Fin r → FaceVertex N M true,
    (∀ i, (x i).val.2.val = 0) ∧
      (∀ i, ∃ y : FaceVertex N M true,
        y.val.2.val + 1 = M ∧
          (diamondOpenGraph hN hM true A).Reachable (x i) y) ∧
      ∀ i j, i ≠ j →
        ¬ (diamondOpenGraph hN hM true A).Reachable (x i) (x j)

/-- Exact topological premise that B ∩ C′ forces `U = 1`, where the event B is
`torusRCBarrier` and C′ is `torusCPrime`. It is discharged by `TorusTopology.hBCU_proved`
in `TorusTopology/BarrierEvent.lean`. -/
def hBCU (hN : Even N) (hM : Even M) (hNpos : 0 < N) (hMpos : 0 < M)
    (hNdiv : 8 ∣ N) (n : ℕ) : Prop :=
  8 * n ≤ N → N / 2 < M →
    ∀ A : RCConfig N M,
      A ∈ torusRCBarrier hNpos hMpos n →
      A ∈ torusCPrime hNpos hMpos hNdiv hM n →
      rcVerticalWinding hN hM ⟨0, hMpos⟩ A = 1

/-- Exact topological premise that `U ≥ r` forces `r` distinct bottom-to-top clusters
after the seam row is closed. It is discharged by `TorusTopology.hUr_proved` in
`TorusTopology/CylinderCount.lean`. -/
def hUr (hN : Even N) (hM : Even M) (hMpos : 0 < M) (r : ℕ) : Prop :=
  ∀ A : RCConfig N M,
    r ≤ rcVerticalWinding hN hM ⟨0, hMpos⟩ A →
      torusRCSeamClosedCylinderCrossings hN hM r (torusRCSeamClosed A)

/-! # Finite-energy cost of cutting the torus seam -/

/-- The indexed seam edges, represented by row zero of the medial coordinates. -/
def torusRCSeamRow (hM : 0 < M) : Finset (Fin N × Fin M) :=
  Finset.univ.image fun i : Fin N => (i, ⟨0, hM⟩)

theorem torusRCSeamRow_card (hM : 0 < M) :
    (torusRCSeamRow (N := N) hM).card = N := by
  rw [torusRCSeamRow, Finset.card_image_iff.mpr]
  · simp
  · intro i _ j _ hij
    exact congrArg Prod.fst hij

/-- Configurations with every edge in the seam row closed. -/
def torusRCSeamRowClosed (hM : 0 < M) : Set (RCConfig N M) :=
  {A | ∀ i : Fin N, A (i, ⟨0, hM⟩) = false}

/-- A seam-closed cylinder crossing event, read after forcing the seam closed. -/
def torusRCSeamClosedCrossingEvent (hN : Even N) (hM : Even M)
    (r : ℕ) : Set (RCConfig N M) :=
  {A | torusRCSeamClosedCylinderCrossings hN hM r (torusRCSeamClosed A)}

theorem torusRCSeamClosed_toggle (A : RCConfig N M) (v : Fin N × Fin M)
    (hv : v.2.val = 0) :
    torusRCSeamClosed (toggleEdge A v) = torusRCSeamClosed A := by
  funext e
  by_cases he : e.2.val = 0
  · simp [torusRCSeamClosed, he]
  · simp [torusRCSeamClosed, he, ite_false]
    rw [toggleEdge_away A (by
        intro h
        subst e
        exact he hv)]

theorem torusRCSeamClosedCrossingEvent_toggle_stable
    (hN : Even N) (hM : Even M) (r : ℕ)
    (v : Fin N × Fin M) (hv : v.2.val = 0) (A : RCConfig N M) :
    A ∈ torusRCSeamClosedCrossingEvent hN hM r ↔
      toggleEdge A v ∈ torusRCSeamClosedCrossingEvent hN hM r := by
  change torusRCSeamClosedCylinderCrossings hN hM r (torusRCSeamClosed A) ↔
    torusRCSeamClosedCylinderCrossings hN hM r (torusRCSeamClosed (toggleEdge A v))
  rw [torusRCSeamClosed_toggle A v hv]

/-- Forcing all seam edges closed costs at most one finite-energy factor per
edge for an event determined by the seam-closed configuration. -/
theorem torusRCProbability_close_seam (hN : Even N) (hM : Even M)
    (hMpos : 0 < M) (q : Set.Ici 1) (r : ℕ) :
    (1 - (rcCriticalParameter q).val) ^ N *
        torusRCProbability hN hM q (torusRCSeamClosedCrossingEvent hN hM r) ≤
      torusRCProbability hN hM q
        (torusRCSeamClosedCrossingEvent hN hM r ∩ torusRCSeamRowClosed hMpos) := by
  let S := torusRCSeamRow (N := N) hMpos
  let E := torusRCSeamClosedCrossingEvent hN hM r
  have hstable : ∀ v ∈ S, ∀ A, A ∈ E ↔ toggleEdge A v ∈ E := by
    intro v hv A
    exact torusRCSeamClosedCrossingEvent_toggle_stable hN hM r v (by
      obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp hv
      rw [← hEq]) A
  have hfinite := TorusLoops.torusRCProbability_close_finite_set hN hM q S E hstable
  change _ ≤
        TorusLoops.phi_T_probability hN hM q (E ∩ {A | ∀ v ∈ S, A v = false}) at hfinite
  have hclosed :
      E ∩ {A | ∀ v ∈ S, A v = false} = E ∩ torusRCSeamRowClosed hMpos := by
    ext A
    constructor
    · rintro ⟨hE, hcl⟩
      refine ⟨hE, ?_⟩
      intro i
      exact hcl (i, ⟨0, hMpos⟩) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · rintro ⟨hE, hcl⟩
      refine ⟨hE, ?_⟩
      intro v hv
      obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp hv
      rw [← hEq]
      exact hcl i
  rw [hclosed, torusRCSeamRow_card] at hfinite
  simpa [E, TorusLoops.phi_T_probability] using hfinite

/-- The premise `hUr` (`U ≥ r` forces `r` distinct bottom-to-top clusters after the seam
row is closed) turns the vertical-winding tail into the seam-closed cylinder crossing event. -/
theorem torusRCVerticalTail_subset_seamClosedCrossings
    (hN : Even N) (hM : Even M) (hMpos : 0 < M) (r : ℕ)
    (hhUr : hUr hN hM hMpos r) :
    torusRCVerticalTail hN hM ⟨0, hMpos⟩ r ⊆
      torusRCSeamClosedCrossingEvent hN hM r := by
  intro A hA
  exact hhUr A hA

/-- Under the premise `hUr`, the winding tail is bounded by the probability of
the distinct-crossing event with the seam closed, up to its finite-energy
cost. This is the seam-cut step in the reduction to (3.21). -/
theorem torusRCVerticalTail_close_seam_le
    (hN : Even N) (hM : Even M) (hMpos : 0 < M)
    (q : Set.Ici 1) (r : ℕ)
    (hhUr : hUr hN hM hMpos r) :
    (1 - (rcCriticalParameter q).val) ^ N *
        torusRCProbability hN hM q
          (torusRCVerticalTail hN hM ⟨0, hMpos⟩ r) ≤
      torusRCProbability hN hM q
        (torusRCSeamClosedCrossingEvent hN hM r ∩ torusRCSeamRowClosed hMpos) := by
  calc
    _ ≤
      (1 - (rcCriticalParameter q).val) ^ N *
        torusRCProbability hN hM q (torusRCSeamClosedCrossingEvent hN hM r) :=
      mul_le_mul_of_nonneg_left
        (torusRCProbability_mono hN hM q (torusRCVerticalTail_subset_seamClosedCrossings hN hM hMpos r hhUr)) (pow_nonneg (sub_pos.mpr (criticalParameter_lt_one q)).le N)
    _ ≤ _ :=
            torusRCProbability_close_seam hN hM hMpos q r

/-! # A genuine dual vertical winding blocks primal strip crossings -/

/-- A vertical primal period in A, shifted into the odd cells of its
complementary translated dual, blocks every left-to-right crossing. The
one-unit horizontal margin accounts for the exact dual translation. -/
theorem winding_blocks_dual_strip_crossing (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (A : RCConfig N M)
    (K n : ℕ) (hmargin : K+1 ≤ 3*n) (x : ℤ) (hx : Even x)
    (hpath : liftedBoundedConnection hNp hMp A 0 K 0 M
      (liftedColumnSite x 0 hx ⟨0,rfl⟩)
      (liftedColumnSite x M hx (by exact_mod_cast hM))) :
    ¬ torusRCLeftStripCrossing hNp hMp (translatedDualConfig A) n := by
  rintro ⟨u,v,hu,hv,⟨p⟩⟩
  obtain ⟨l,hl⟩ := walk_between_periods hMp p
  let L := l+1
  have hrepeat := winding_path_repeat hM hNp hMp A 0 K x hx hpath (-L) (2*L)
  have hupper : -(L:ℤ)+(2*L:ℕ) = L := by push_cast; ring
  have hlower : (M:ℤ)*(-L) = -M*L := by ring
  rw [hupper,hlower] at hrepeat
  obtain ⟨q,_⟩ := hrepeat
  apply FK.Cut.exclude (fun i => (p.getVert i).val) (fun j => dualShiftCell (q.getVert j))
    p.length q.length
  · intro i
    have hh := hl _ (p.getVert_mem_support i)
    rw [q.getVert_zero, q.getVert_length]
    simp [dualShiftCell,
      periodColumnSite, liftedColumnSite, L, Nat.cast_add, Nat.cast_one, mul_neg, mul_add,
      mul_one, neg_mul] at hh ⊢
    omega
  · intro j hj
    obtain ⟨h,_,h₁,h₂⟩ := q.adj_getVert_succ hj
    simp [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
    apply diagonal_flux _ _ _ _ (primal_ne_dualShift _ _) (primal_ne_dualShift _ _) h.2 <;>
      dsimp [dualShiftCell] <;> omega
  · intro i hi j hj
    obtain ⟨hp,ho,_⟩ := p.adj_getVert_succ hi
    obtain ⟨hq,hc,_⟩ := q.adj_getVert_succ hj
    exact diagonal_cell hp.1 hp.2 (by simpa [dualShiftCell] using hq.1) hq.2
      (primal_ne_dualShift _ _) (primal_ne_dualShift _ _)
      (primal_ne_dualShift _ _) (primal_ne_dualShift _ _)
      (opposite_indices hNp hMp A _ _ _ _ ho hc)

/-- The actual winding-and-single-open-seam event transfers into the source
barrier B under translated complementary duality. -/
theorem primalWinding_translatedDual_mem_barrier (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (K n : ℕ) (hmargin : K+1 ≤ 3*n)
    (A : RCConfig N M) (hA : A ∈ primalWindingSingleSeam hNp hMp hM K) :
    translatedDualConfig A ∈ torusRCBarrier hNp hMp n := by
  obtain ⟨x,hx,_,_,hpath,i₀,hopen,hclosed⟩ := hA
  refine ⟨winding_blocks_dual_strip_crossing hM hNp hMp A K n hmargin x hx hpath,
    nxt i₀,?_,?_⟩
  · change shiftRCConfig (dualConfig A) (nxt i₀,⟨0,hMp⟩) = false
    rw [shiftRCConfig_nxt (dualConfig A) (i₀,⟨0,hMp⟩)]
    change Bool.not (A (i₀,⟨0,hMp⟩)) = false
    rw [hopen]
    rfl
  · intro i hi
    change Bool.not (A (prv i,⟨0,hMp⟩)) = true
    rw [hclosed (prv i) (by
      intro heq
      apply hi
      simpa only [nxt,prv,Equiv.apply_symm_apply] using congrArg nxt heq)]
    rfl

end

end PottsDiscontinuity.TorusRC
