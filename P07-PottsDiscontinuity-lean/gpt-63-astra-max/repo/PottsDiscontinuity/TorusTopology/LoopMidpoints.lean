module

public import PottsDiscontinuity.TorusLoops.LoopIncidence
public import PottsDiscontinuity.TorusRC.LiftedBoxes

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.TorusTopology

open SixVertex Torus TorusRC CorrLength Finset TorusLoops
open scoped Classical

section

variable {N M : ℕ}

/-! Explicit integer lifts of indexed diamond endpoints and vertical deck
translations. These retain the actual open-edge indices, including small periods. -/

lemma periodicCoordinate_nat (hN : 0 < N) (i : Fin N) :
    periodicCoordinate hN i.val = i := by
  apply Fin.ext
  change ((i.val : ℤ) % N).toNat = i.val
  simp [Int.emod_eq_of_lt]

lemma periodicCoordinate_sub_one (hN : 0 < N) (z : ℤ) :
    periodicCoordinate hN (z-1) = prv (periodicCoordinate hN z) := by
  apply Fin.ext
  apply Int.ofNat.inj
  simp [periodicCoordinate_val, finRotate_symm_apply, Fin.coe_int_sub_eq_mod]

lemma periodicCoordinate_add_period_mul (hN : 0 < N) (z k : ℤ) :
    periodicCoordinate hN (z + N*k) = periodicCoordinate hN z := by
  simp [periodicCoordinate,Int.add_emod]

/-- Canonical integer endpoint coordinates of an indexed primal diamond edge. -/
def edgeLiftRaw (e : Fin N × Fin M) (b : Bool) : ℤ × ℤ :=
  if b then
    (if checker e then e.1.val-1 else e.1.val, e.2.val-1)
  else (if checker e then e.1.val else e.1.val-1, e.2.val)

lemma edgeLiftRaw_even (e : Fin N × Fin M) (b : Bool) :
    Even ((edgeLiftRaw e b).1 + (edgeLiftRaw e b).2) := by
  have hmod : (e.1.val + e.2.val) % 2 = 0 ∨ (e.1.val + e.2.val) % 2 = 1 := by omega
  rcases hmod with hc | hc
  · have hb : checker e = true := by simp [checker,hc]
    have hz : Even ((e.1.val : ℤ)+e.2.val) := by exact_mod_cast Nat.even_iff.2 hc
    rcases hz with ⟨k,hk⟩
    cases b <;> simp only [edgeLiftRaw,hb,Bool.false_eq_true,ite_true,ite_false]
    · exact ⟨k,hk⟩
    · exact ⟨k-1,by omega⟩
  · have hb : checker e = false := by simp [checker,hc]
    cases b <;> simp only [edgeLiftRaw,hb,Bool.false_eq_true,ite_true,ite_false] <;>
      exact ⟨(e.1.val+e.2.val)/2,by omega⟩

/-- A canonical lift of one endpoint, with no choice of path or representative. -/
def edgeLift (e : Fin N × Fin M) (b : Bool) : RotatedVertex :=
  ⟨edgeLiftRaw e b,edgeLiftRaw_even e b⟩

theorem edgeLift_adj (e : Fin N × Fin M) :
    rotatedLattice.Adj (edgeLift e false) (edgeLift e true) := by
  cases hc : checker e <;> simp [rotatedLattice,edgeLift,edgeLiftRaw,hc]

theorem edgeLift_index (hNp : 0 < N) (hMp : 0 < M) (e : Fin N × Fin M) :
    liftedEdgeIndex hNp hMp (edgeLift e false) (edgeLift e true) = e := by
  cases hc : checker e <;>
    simp [liftedEdgeIndex,edgeLift,edgeLiftRaw,hc,periodicCoordinate_nat]

theorem edgeLift_projects (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (e : Fin N × Fin M) (b : Bool) :
    liftedFaceVertex hN hM hNp hMp (edgeLift e b) = faceEndpoint hN hM true e b := by
  apply Subtype.ext
  cases b <;> cases hc : checker e <;>
    simp [liftedFaceVertex,edgeLift,edgeLiftRaw,faceEndpoint,faceEndpointRaw,hc,
      periodicCoordinate_sub_one,periodicCoordinate_nat]

/-- Vertical deck translation by an integral number of full periods. -/
def verticalDeck (hM : Even M) (k : ℤ) (u : RotatedVertex) : RotatedVertex :=
  ⟨(u.val.1,u.val.2+M*k), by
    simpa [add_assoc] using u.property.add ((show Even (M : ℤ) by exact_mod_cast hM).mul_right k)⟩

lemma verticalDeck_projects (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (k : ℤ) (u : RotatedVertex) :
    liftedFaceVertex hN hM hNp hMp (verticalDeck hM k u) =
      liftedFaceVertex hN hM hNp hMp u := by
  apply Subtype.ext
  exact Prod.ext rfl (periodicCoordinate_add_period_mul hMp u.val.2 k)

lemma verticalDeck_index (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (k : ℤ) (u v : RotatedVertex) :
    liftedEdgeIndex hNp hMp (verticalDeck hM k u) (verticalDeck hM k v) =
      liftedEdgeIndex hNp hMp u v := by
  apply Prod.ext
  · rfl
  · change periodicCoordinate hMp (max (u.val.2+M*k) (v.val.2+M*k)) = _
    rw [max_add_add_right,periodicCoordinate_add_period_mul]
    rfl

lemma verticalDeck_adj (hM : Even M) (k : ℤ) {u v : RotatedVertex}
    (huv : rotatedLattice.Adj u v) :
    rotatedLattice.Adj (verticalDeck hM k u) (verticalDeck hM k v) := by
  simpa [rotatedLattice,verticalDeck] using huv

lemma edgeLift_x (e : Fin N × Fin M) (hx : e.1.val ≠ 0) (b : Bool)
    (hN : Even N) (hM : Even M) :
    (edgeLift e b).val.1 = (faceEndpoint hN hM true e b).val.1.val := by
  have hp := prv_val_of_pos e.1 (Nat.pos_of_ne_zero hx)
  have hp' : ((prv e.1).val : ℤ) = e.1.val-1 := by omega
  cases b <;> cases hc : checker e <;>
    simp only [edgeLift,edgeLiftRaw,faceEndpoint,faceEndpointRaw,hc,Bool.false_eq_true,
      ite_true,ite_false] <;> exact hp'.symm

/-- Every lift with the finite endpoint's canonical horizontal coordinate is a
unique vertical deck translate of the explicit indexed-edge endpoint. -/
theorem exists_deck_edgeLift_of_projection
    (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (e : Fin N × Fin M) (hx : e.1.val ≠ 0) (b : Bool) (u : RotatedVertex)
    (hproj : liftedFaceVertex hN hM hNp hMp u = faceEndpoint hN hM true e b)
    (hux : u.val.1 = (faceEndpoint hN hM true e b).val.1.val) :
    ∃ k : ℤ, verticalDeck hM k (edgeLift e b) = u := by
  have hy := congrArg (fun v : FaceVertex N M true => (v.val.2.val : ℤ))
    (hproj.trans (edgeLift_projects hN hM hNp hMp e b).symm)
  change ((periodicCoordinate hMp u.val.2).val : ℤ) =
    (periodicCoordinate hMp (edgeLift e b).val.2).val at hy
  rw [periodicCoordinate_val,periodicCoordinate_val] at hy
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.1 hy.symm
  refine ⟨k,Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact (edgeLift_x e hx b hN hM).trans hux.symm
  · change (edgeLift e b).val.2+M*k = u.val.2
    omega

/-! Potentials on the finite torus telescope along the specified integer lifts.
These lemmas preserve lifted displacements instead of substituting finite torus
connectivity for a winding path. -/

lemma periodicCoordinate_ne_of_unit_difference (hM : 2 ≤ M)
    (hMp : 0 < M) (a b : ℤ) (hab : |a-b| = 1) :
    periodicCoordinate hMp a ≠ periodicCoordinate hMp b := by
  intro he
  have he' := congrArg (fun i : Fin M => (i.val : ℤ)) he
  rw [periodicCoordinate_val,periodicCoordinate_val] at he'
  have hd := Int.modEq_iff_dvd.1 he'
  have hunit : b-a = 1 ∨ b-a = -1 := by
    grind
  have hd1 : (M : ℤ) ∣ 1 := by
    aesop
  have hn : M ∣ 1 := by exact_mod_cast hd1
  simp_all

lemma faceEndpoint_false_y (hN : Even N) (hM : Even M) (e : Fin N × Fin M) :
    (faceEndpoint hN hM true e false).val.2 = e.2 := by
  cases hc : checker e <;> simp [faceEndpoint,faceEndpointRaw,hc]

/-- A potential having vertical edge difference -1 acquires exactly the
integer vertical displacement along any lifted open edge. -/
theorem potential_vertical_difference_of_lifted_adj
    (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (A : RCConfig N M) (g : FaceVertex N M true → ℚ)
    (hg : ∀ e : OpenDiamondEdge A, diamondCoboundary hN hM A g e = -1)
    (a b : ℤ) {u v : RotatedVertex}
    (huv : (liftedStripGraph hNp hMp A a b).Adj u v) :
    g (liftedFaceVertex hN hM hNp hMp v) -
      g (liftedFaceVertex hN hM hNp hMp u) = (v.val.2-u.val.2 : ℤ) := by
  have hyunit := huv.1.2
  have hy : u.val.2-v.val.2 = 1 ∨ u.val.2-v.val.2 = -1 := by
    grind
  let e : OpenDiamondEdge A := ⟨liftedEdgeIndex hNp hMp u v,huv.2.1⟩
  have hge := hg e
  rw [diamondCoboundary_apply] at hge
  have hne := periodicCoordinate_ne_of_unit_difference (by grind) hMp u.val.2 v.val.2 huv.1.2
  have hef := faceEndpoint_false_y hN hM e.val
  change _ =
    periodicCoordinate hMp (max u.val.2 v.val.2) at hef
  rcases Sym2.eq_iff.1 (liftedFaceEndpoints_eq hN hM hNp hMp u v huv.1) with h | h
  · have hypos : v.val.2 ≤ u.val.2 := by
      by_contra hn
      rw [max_eq_right_of_lt (by omega), ← h.1] at hef
      contradiction
    have hdiff : v.val.2-u.val.2 = -1 := by omega
    simpa [h.1, h.2, hdiff, Int.cast_neg] using hge
  · have hypos : u.val.2 ≤ v.val.2 := by
      by_contra hn
      rw [max_eq_left_of_lt (by omega), ← h.2] at hef
      exact hne hef.symm
    have hdiff : v.val.2-u.val.2 = 1 := by omega
    rw [h.1,h.2,hdiff]
    push_cast
    linarith

/-- Telescope along the actual specified lift, retaining its endpoint heights. -/
theorem potential_vertical_difference_of_lifted_walk
    (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (A : RCConfig N M) (g : FaceVertex N M true → ℚ)
    (hg : ∀ e : OpenDiamondEdge A, diamondCoboundary hN hM A g e = -1)
    (a b : ℤ) {u v : RotatedVertex}
    (p : (liftedStripGraph hNp hMp A a b).Walk u v) :
    g (liftedFaceVertex hN hM hNp hMp v) -
      g (liftedFaceVertex hN hM hNp hMp u) = (v.val.2-u.val.2 : ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have he := potential_vertical_difference_of_lifted_adj hN hM hNp hMp A g hg a b h
    grind

/-- A genuine lifted vertical period forces a conserved primal chain with
nonzero vertical displacement. No loop/cluster topology is assumed. -/
theorem exists_vertical_cycle_of_lifted_period
    (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (A : RCConfig N M) (a b x : ℤ) (hx : Even x)
    (hconn : (liftedStripGraph hNp hMp A a b).Reachable
      (liftedColumnSite x 0 hx ⟨0,rfl⟩)
      (liftedColumnSite x M hx (by exact_mod_cast hM))) :
    ∃ f : diamondCycleSpace hN hM A, diamondVerticalDisplacement A f.val ≠ 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨g,hg⟩ := exists_diamondPotential_of_cycle_annihilator hN hM A
    (fun _ => -1) (fun f => by
      simpa [neg_one_mul,Finset.sum_neg_distrib,diamondVerticalDisplacement] using hn f)
  obtain ⟨p⟩ := hconn
  have he := potential_vertical_difference_of_lifted_walk hN hM hNp hMp A g (congrFun hg) a b p
  rw [← liftedFaceVertex_vertical_period,sub_self] at he
  have hm : (0 : ℚ) < M := by positivity
  dsimp [liftedColumnSite] at he
  push_cast at he
  linarith

end

section

/-! Ordered periods and integer displacement of the actual dart orbits.
These are lift bookkeeping results; geometric simplicity and the turning
classification are separate statements. -/

section Permutation
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A full period lists each point of the selected permutation cycle once. -/
def orbitPeriodEquiv (p : Equiv.Perm α) (d : α) :
    Fin (Function.minimalPeriod p d) ≃ {e : α // p.SameCycle d e} :=
  Equiv.ofBijective (fun k => ⟨p^[k.val] d,by
    simpa [Equiv.Perm.coe_pow] using
      ((Equiv.Perm.SameCycle.refl p d).pow_right)⟩) (by
    constructor
    · intro k l h
      apply Fin.ext
      exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod k.isLt l.isLt).mp
        (congrArg Subtype.val h)
    · intro e
      obtain ⟨n,_,_,hn⟩ := Equiv.Perm.SameCycle.exists_pow_eq p e.property
      refine ⟨⟨n % Function.minimalPeriod p d,Nat.mod_lt _
        (Function.minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts d))⟩,?_⟩
      apply Subtype.ext
      change p^[n % Function.minimalPeriod p d] d = e.val
      rw [Function.iterate_mod_minimalPeriod_eq]
      simpa [Equiv.Perm.coe_pow] using hn)

/-- Summing once around a period is exactly summing over its quotient fiber. -/
theorem sum_period_eq_sum_cycle (p : Equiv.Perm α) (d : α) (f : α → ℤ) :
    ∑ k : Fin (Function.minimalPeriod p d), f (p^[k.val] d) =
      ∑ e : α with p.SameCycle e d, f e := by
  have hh : ∑ e : α with p.SameCycle e d, f e =
      ∑ e : {e : α // p.SameCycle e d}, f e.val :=
    Finset.sum_subtype _ (by simp) f
  rw [hh]
  exact ((orbitPeriodEquiv p d).trans
    (Equiv.subtypeEquivRight (fun _ => Equiv.Perm.sameCycle_comm))).sum_comp (fun e => f e.val)

end Permutation

variable {N M : ℕ}

/-- The least positive period of a chosen outgoing dart. -/
def loopPeriod (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) : ℕ :=
  Function.minimalPeriod (directedStep ω s h) d

lemma loopPeriod_pos (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) : 0 < loopPeriod ω s h d :=
  Function.minimalPeriod_pos_of_mem_periodicPts ((directedStep ω s h).injective.mem_periodicPts d)

/-- Position in the literal integer lift, starting at the chosen representative's
integer coordinates, after n directed edges. -/
def loopLiftPosition (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) (n : ℕ) : ℤ × ℤ :=
  (d.val.1.1.val + ∑ k ∈ range n,
      horizontalIncrement ((directedStep ω s h)^[k] d).val,
   d.val.1.2.val + ∑ k ∈ range n,
      verticalIncrement ((directedStep ω s h)^[k] d).val)

lemma loopLiftPosition_zero (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) :
    loopLiftPosition ω s h d 0 = ((d.val.1.1.val : ℤ),(d.val.1.2.val : ℤ)) := rfl

lemma loopLiftPosition_succ (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) (n : ℕ) :
    loopLiftPosition ω s h d (n+1) = loopLiftPosition ω s h d n +
      (horizontalIncrement ((directedStep ω s h)^[n] d).val,
       verticalIncrement ((directedStep ω s h)^[n] d).val) := by
  ext <;> simp [loopLiftPosition,Finset.sum_range_succ] <;> ring

lemma loopSum_eq_sum_period (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) (f : Dart N M → ℤ) :
    loopSum ω s h f (directedLoopOf ω s h d) =
      ∑ k ∈ range (loopPeriod ω s h d), f ((directedStep ω s h)^[k] d).val := by
  unfold loopSum
  have he (e : DirectedDart ω) : directedLoopOf ω s h e = directedLoopOf ω s h d ↔
      (directedStep ω s h).SameCycle e d := Quotient.eq
  simp_rw [he]
  rw [← sum_period_eq_sum_cycle]
  exact Fin.sum_univ_eq_sum_range (fun k => f ((directedStep ω s h)^[k] d).val) _

/-- One lifted period has precisely the two signed seam displacements. -/
theorem loopLiftPosition_period (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) (i : Fin N) (j : Fin M) :
    loopLiftPosition ω s h d (loopPeriod ω s h d) =
      (d.val.1.1.val + N * loopSum ω s h (horizontalCross i) (directedLoopOf ω s h d),
       d.val.1.2.val + M * loopVertical ω s h j (directedLoopOf ω s h d)) := by
  have hx := loop_horizontal_displacement ω s h i (directedLoopOf ω s h d)
  have hy := loop_vertical_displacement ω s h j (directedLoopOf ω s h d)
  rw [loopSum_eq_sum_period] at hx hy
  exact Prod.ext (congrArg ((d.val.1.1.val : ℤ) + ·) hx)
    (congrArg ((d.val.1.2.val : ℤ) + ·) hy)

/-- Zero seam winding is exactly closure of the actual integer lift. -/
theorem loopLiftPosition_period_eq_start_iff (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) (i : Fin N) (j : Fin M) :
    loopLiftPosition ω s h d (loopPeriod ω s h d) = loopLiftPosition ω s h d 0 ↔
      loopVertical ω s h j (directedLoopOf ω s h d) = 0 ∧
      loopSum ω s h (horizontalCross i) (directedLoopOf ω s h d) = 0 := by
  rw [loopLiftPosition_period ω s h d i j,loopLiftPosition_zero,Prod.mk.injEq]
  grind [add_eq_left, mul_eq_zero]

end

section

variable {N M : ℕ}

/-! The ordered integer lift projects to the actual directed dart orbit on the torus
(under `Torus.stepPerm`) at every step. In particular its displacement is geometric,
rather than merely an abstract sum of two cocycles. -/

lemma periodicCoordinate_add_one (hN : 0 < N) (z : ℤ) :
    periodicCoordinate hN (z+1) = nxt (periodicCoordinate hN z) := by
  have hh := periodicCoordinate_sub_one hN (z+1)
  grind

/-- Integer nearest-neighbor steps project to precisely the medial step's vertex. -/
lemma loopLiftPosition_step_projection
    (hNp : 0 < N) (hMp : 0 < M) (s : Smoothing N M)
    (d : Dart N M) (z : ℤ × ℤ)
    (hx : periodicCoordinate hNp z.1 = d.1.1)
    (hy : periodicCoordinate hMp z.2 = d.1.2) :
    (periodicCoordinate hNp (z.1 + horizontalIncrement d),
     periodicCoordinate hMp (z.2 + verticalIncrement d)) = (stepPerm s d).1 := by
  rcases d with ⟨⟨i,j⟩,p⟩
  cases p <;>
    simp only [horizontalIncrement,verticalIncrement,add_zero,← sub_eq_add_neg,
      periodicCoordinate_sub_one,periodicCoordinate_add_one,hx,hy,
      stepPerm_apply,strandReverse,edgeReverse]

/-- At every time, the lift lies above the vertex of the actual torus dart. -/
theorem loopLiftPosition_projection (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) (n : ℕ) :
    (periodicCoordinate (Fin.pos d.val.1.1) (loopLiftPosition ω s h d n).1,
     periodicCoordinate (Fin.pos d.val.1.2) (loopLiftPosition ω s h d n).2) =
      ((directedStep ω s h)^[n] d).val.1 := by
  induction n with
  | zero => simp [loopLiftPosition_zero,periodicCoordinate_nat]
  | succ n ih =>
    rw [loopLiftPosition_succ]
    simpa [Function.iterate_succ_apply'] using
      loopLiftPosition_step_projection (Fin.pos d.val.1.1) (Fin.pos d.val.1.2)
        s (((directedStep ω s h)^[n] d).val) (loopLiftPosition ω s h d n) (congrArg Prod.fst ih) (congrArg Prod.snd ih)

/-- Unit vector along a port in the original medial coordinates. -/
def portVector : Port → ℤ × ℤ
  | .west => (-1,0)
  | .east => (1,0)
  | .south => (0,-1)
  | .north => (0,1)

/-- Integer coordinates of an edge midpoint after rotation and rescaling.
The fixed translation removes the half-integer offsets. -/
def rotatedMidpoint (z : ℤ × ℤ) : Port → ℤ × ℤ
  | .west => (z.1+z.2-1,z.2-z.1+1)
  | .east => (z.1+z.2,z.2-z.1)
  | .south => (z.1+z.2-1,z.2-z.1)
  | .north => (z.1+z.2,z.2-z.1+1)

/-- Midpoints identify precisely the two orientations of a geometric edge. -/
lemma rotatedMidpoint_eq_iff (z w : ℤ × ℤ) (p r : Port) :
    rotatedMidpoint z p = rotatedMidpoint w r ↔
      z = w ∧ p = r ∨ w = z + portVector p ∧ r = oppositePort p := by
  cases p <;> cases r <;>
    simp [rotatedMidpoint,portVector,oppositePort,Prod.ext_iff] <;> omega

/-- Direction of the segment joining consecutive edge midpoints. -/
def midpointStepPort : Bool → Port → Port
  | false,.east | false,.north => .east
  | false,.west | false,.south => .west
  | true,.east | true,.south => .south
  | true,.west | true,.north => .north

lemma rotatedMidpoint_step (z : ℤ × ℤ) (p : Port) (b : Bool) :
    rotatedMidpoint (z + portVector p) (pairedPort b (oppositePort p)) =
      rotatedMidpoint z p + portVector (midpointStepPort b p) := by
  cases p <;> cases b <;>
    simp [rotatedMidpoint,portVector,pairedPort,oppositePort,midpointStepPort,Prod.ext_iff] <;>
    omega

/-- The actual lifted midpoint at time n in the actual directed orbit. -/
def loopMidpointPosition (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) (n : ℕ) : ℤ × ℤ :=
  rotatedMidpoint (loopLiftPosition ω s h d n) ((directedStep ω s h)^[n] d).val.2

private lemma increment_pair (d : Dart N M) :
    (horizontalIncrement d,verticalIncrement d) = portVector d.2 := by
  rcases d with ⟨v,p⟩
  cases p <;> rfl

/-- Every segment of the lifted midpoint polygon is an ordinary unit lattice edge. -/
theorem loopMidpointPosition_step (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) (n : ℕ) :
    ∃ p : Port, loopMidpointPosition ω s h d (n+1) =
      loopMidpointPosition ω s h d n + portVector p := by
  let e := (directedStep ω s h)^[n] d
  refine ⟨midpointStepPort (s (edgeReverse e.val).1) e.val.2,?_⟩
  unfold loopMidpointPosition
  rw [loopLiftPosition_succ,increment_pair, Function.iterate_succ_apply',directedStep_val]
  change rotatedMidpoint (loopLiftPosition ω s h d n + portVector e.val.2)
    (pairedPort (s (edgeReverse e.val).1) (edgeReverse e.val).2) = _
  have hp : (edgeReverse e.val).2 = oppositePort e.val.2 := by
    rcases e with ⟨⟨v,p⟩,he⟩
    cases p <;> rfl
  rw [hp,rotatedMidpoint_step]

end

end PottsDiscontinuity.TorusTopology
