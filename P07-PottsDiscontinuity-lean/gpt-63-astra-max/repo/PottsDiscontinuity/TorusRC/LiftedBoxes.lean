module

public import PottsDiscontinuity.TorusRC.CylinderFiberComparison

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.TorusRC

open Torus CorrLength SixVertex
open scoped Classical

variable {N M : ℕ}

/-!
# The lifted local connection event used in the corrected lower-bound proof

The cover is the rotated lattice of `CorrLength/RotatedFreeLimit.lean`. The diamond edge
joining two neighbours is indexed by the coordinatewise maximum of its endpoints, reduced
modulo the torus periods. This is exactly the index in `Torus.faceEndpointRaw`.
Unlike a torus connection, a cover connection retains the specified lifts.
-/

/-- Reduction of an integer coordinate modulo a positive period. -/
def periodicCoordinate (h : 0 < N) (z : ℤ) : Fin N :=
  ⟨(z % N).toNat, by
    have hlt := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < N)
    omega⟩

theorem periodicCoordinate_val (h : 0 < N) (z : ℤ) :
    (periodicCoordinate h z).val = z % N := Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))

private theorem periodicCoordinate_parity (h : Even N) (hp : 0 < N) (z : ℤ) :
    (periodicCoordinate hp z).val % 2 = z % 2 := by
  grind [periodicCoordinate_val, Int.emod_emod_of_dvd]

private theorem checker_periodicCoordinate (hNeven : Even N) (hMeven : Even M)
    (hN : 0 < N) (hM : 0 < M) (x y : ℤ) :
    checker (periodicCoordinate hN x, periodicCoordinate hM y) =
      decide ((x + y) % 2 = 0) := by
  grind [checker, periodicCoordinate_parity]

private theorem int_abs_eq_one_iff (z : ℤ) : |z| = 1 ↔ z = 1 ∨ z = -1 := by
  grind

private theorem periodicCoordinate_prev (hp : 0 < N) (z : ℤ) :
    periodicCoordinate hp (z - 1) = prv (periodicCoordinate hp z) := by
  apply Fin.ext
  apply Int.ofNat.inj
  simp [periodicCoordinate_val, Fin.coe_int_sub_eq_mod]

private theorem periodicCoordinate_add_one_prev (hp : 0 < N) (z : ℤ) :
    periodicCoordinate hp z = prv (periodicCoordinate hp (z + 1)) := by
  simpa using periodicCoordinate_prev hp (z + 1)

/-- A lifted vertex projects to the primal face carrier of the diamond torus graph
(`Torus/DiamondGraph.lean`). -/
def liftedFaceVertex (hNeven : Even N) (hMeven : Even M)
    (hN : 0 < N) (hM : 0 < M) (u : RotatedVertex) : FaceVertex N M true :=
  ⟨(periodicCoordinate hN u.val.1, periodicCoordinate hM u.val.2), by
    let i := periodicCoordinate hN u.val.1
    let j := periodicCoordinate hM u.val.2
    unfold checker
    simp [decide_eq_true_eq]
    have hxZ : (i.val : ZMod 2) = u.val.1 := by
      calc
        _ = ((i.val % 2 : ℤ) : ZMod 2) := by
          simpa using (ZMod.intCast_mod i.val 2).symm
        _ = (u.val.1 % 2 : ℤ) := congrArg (fun z : ℤ => (z : ZMod 2))
          (periodicCoordinate_parity hNeven hN u.val.1)
        _ = _ := ZMod.intCast_mod _ _
    have hyZ : (j.val : ZMod 2) = u.val.2 := by
      calc
        _ = ((j.val % 2 : ℤ) : ZMod 2) := by
          simpa using (ZMod.intCast_mod j.val 2).symm
        _ = (u.val.2 % 2 : ℤ) := congrArg (fun z : ℤ => (z : ZMod 2))
          (periodicCoordinate_parity hMeven hM u.val.2)
        _ = _ := ZMod.intCast_mod _ _
    rcases u.property with ⟨k, hk⟩
    have hcast : ((i.val + j.val : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_add, hxZ, hyZ]
      exact by
        rw [← Int.cast_add, hk]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k + k) 2).2 ⟨k, by ring⟩
    exact Nat.mod_eq_zero_of_dvd (ZMod.natCast_eq_zero_iff_even.mp hcast).two_dvd⟩

/-- The indexed edge at the midpoint of a lifted diamond edge. -/
def liftedEdgeIndex (hN : 0 < N) (hM : 0 < M) (u v : RotatedVertex) : Fin N × Fin M :=
  (periodicCoordinate hN (max u.val.1 v.val.1),
    periodicCoordinate hM (max u.val.2 v.val.2))

theorem liftedEdgeIndex_comm (hN : 0 < N) (hM : 0 < M) (u v : RotatedVertex) :
    liftedEdgeIndex hN hM u v = liftedEdgeIndex hN hM v u := by
  simp [liftedEdgeIndex, max_comm]

/-- Every lifted diagonal edge projects to the corresponding indexed primal
edge of the diamond torus (`Torus/DiamondGraph.lean`). -/
theorem liftedFaceEndpoints_eq (hNeven : Even N) (hMeven : Even M)
    (hN : 0 < N) (hM : 0 < M) (u v : RotatedVertex)
    (huv : rotatedLattice.Adj u v) :
    s(liftedFaceVertex hNeven hMeven hN hM u,
        liftedFaceVertex hNeven hMeven hN hM v) =
      s(faceEndpoint hNeven hMeven true (liftedEdgeIndex hN hM u v) false,
        faceEndpoint hNeven hMeven true (liftedEdgeIndex hN hM u v) true) := by
  have hdx := int_abs_eq_one_iff (u.val.1 - v.val.1) |>.mp huv.1
  have hdy := int_abs_eq_one_iff (u.val.2 - v.val.2) |>.mp huv.2
  have hx : u.val.1 < v.val.1 ∨ v.val.1 < u.val.1 := by omega
  have hy : u.val.2 < v.val.2 ∨ v.val.2 < u.val.2 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have hux : v.val.1 = u.val.1 + 1 := by omega
    have huy : v.val.2 = u.val.2 + 1 := by omega
    have hchecker :
        checker (periodicCoordinate hN (max u.val.1 v.val.1),
          periodicCoordinate hM (max u.val.2 v.val.2)) = true := by
      grind [max_eq_right_of_lt, checker_periodicCoordinate]
    have hcheckerIdx : checker (liftedEdgeIndex hN hM u v) = true := hchecker
    rw [Sym2.eq_iff]
    right
    constructor
    · apply Subtype.ext
      change (periodicCoordinate hN u.val.1, periodicCoordinate hM u.val.2) =
        faceEndpointRaw true (liftedEdgeIndex hN hM u v) true
      simp only [faceEndpointRaw, hcheckerIdx]
      simp only [liftedEdgeIndex, max_eq_right_of_lt hx, max_eq_right_of_lt hy]
      apply Prod.ext
      · rw [hux]
        exact periodicCoordinate_add_one_prev ..
      · rw [huy]
        exact periodicCoordinate_add_one_prev ..
    · apply Subtype.ext
      change (periodicCoordinate hN v.val.1, periodicCoordinate hM v.val.2) =
        faceEndpointRaw true (liftedEdgeIndex hN hM u v) false
      simp only [faceEndpointRaw, hcheckerIdx]
      grind [liftedEdgeIndex, max_eq_right_of_lt]
  · have hux : v.val.1 = u.val.1 + 1 := by omega
    have huy : u.val.2 = v.val.2 + 1 := by omega
    have hchecker :
        checker (periodicCoordinate hN (max u.val.1 v.val.1),
          periodicCoordinate hM (max u.val.2 v.val.2)) = false := by
      grind [max_eq_right_of_lt, max_eq_left_of_lt, checker_periodicCoordinate]
    have hcheckerIdx : checker (liftedEdgeIndex hN hM u v) = false := hchecker
    rw [Sym2.eq_iff]
    left
    constructor
    · apply Subtype.ext
      change (periodicCoordinate hN u.val.1, periodicCoordinate hM u.val.2) =
        faceEndpointRaw true (liftedEdgeIndex hN hM u v) false
      simp only [faceEndpointRaw, hcheckerIdx]
      simp only [liftedEdgeIndex, max_eq_right_of_lt hx, max_eq_left_of_lt hy]
      apply Prod.ext
      · rw [hux]
        exact periodicCoordinate_add_one_prev ..
      · rfl
    · apply Subtype.ext
      change (periodicCoordinate hN v.val.1, periodicCoordinate hM v.val.2) =
        faceEndpointRaw true (liftedEdgeIndex hN hM u v) true
      simp only [faceEndpointRaw, hcheckerIdx]
      simp only [liftedEdgeIndex, max_eq_right_of_lt hx, max_eq_left_of_lt hy]
      apply Prod.ext
      · rfl
      · rw [huy]
        exact periodicCoordinate_add_one_prev ..
  · have hux : u.val.1 = v.val.1 + 1 := by omega
    have huy : v.val.2 = u.val.2 + 1 := by omega
    have hchecker :
        checker (periodicCoordinate hN (max u.val.1 v.val.1),
          periodicCoordinate hM (max u.val.2 v.val.2)) = false := by
      grind [max_eq_left_of_lt, max_eq_right_of_lt, checker_periodicCoordinate]
    have hcheckerIdx : checker (liftedEdgeIndex hN hM u v) = false := hchecker
    rw [Sym2.eq_iff]
    right
    constructor
    · apply Subtype.ext
      change (periodicCoordinate hN u.val.1, periodicCoordinate hM u.val.2) =
        faceEndpointRaw true (liftedEdgeIndex hN hM u v) true
      simp only [faceEndpointRaw, hcheckerIdx]
      simp only [liftedEdgeIndex, max_eq_left_of_lt hx, max_eq_right_of_lt hy]
      apply Prod.ext
      · rfl
      · rw [huy]
        exact periodicCoordinate_add_one_prev ..
    · apply Subtype.ext
      change (periodicCoordinate hN v.val.1, periodicCoordinate hM v.val.2) =
        faceEndpointRaw true (liftedEdgeIndex hN hM u v) false
      simp only [faceEndpointRaw, hcheckerIdx]
      simp only [liftedEdgeIndex, max_eq_left_of_lt hx, max_eq_right_of_lt hy]
      apply Prod.ext
      · rw [hux]
        exact periodicCoordinate_add_one_prev ..
      · rfl
  · have hux : u.val.1 = v.val.1 + 1 := by omega
    have huy : u.val.2 = v.val.2 + 1 := by omega
    have hchecker :
        checker (periodicCoordinate hN (max u.val.1 v.val.1),
          periodicCoordinate hM (max u.val.2 v.val.2)) = true := by
      grind [max_eq_left_of_lt, checker_periodicCoordinate]
    have hcheckerIdx : checker (liftedEdgeIndex hN hM u v) = true := hchecker
    rw [Sym2.eq_iff]
    left
    constructor
    · apply Subtype.ext
      change (periodicCoordinate hN u.val.1, periodicCoordinate hM u.val.2) =
        faceEndpointRaw true (liftedEdgeIndex hN hM u v) false
      simp [faceEndpointRaw, hcheckerIdx]
      rw [liftedEdgeIndex, max_eq_left_of_lt hx, max_eq_left_of_lt hy]
    · apply Subtype.ext
      change (periodicCoordinate hN v.val.1, periodicCoordinate hM v.val.2) =
        faceEndpointRaw true (liftedEdgeIndex hN hM u v) true
      simp only [faceEndpointRaw, hcheckerIdx]
      simp only [liftedEdgeIndex, max_eq_left_of_lt hx, max_eq_left_of_lt hy]
      apply Prod.ext
      · rw [hux]
        exact periodicCoordinate_add_one_prev ..
      · rw [huy]
        exact periodicCoordinate_add_one_prev ..

/-- Open lifted diamond edges with both endpoints in a horizontal strip.
The strip bounds are in the integer cover, not reduced modulo N. -/
def liftedStripGraph (hN : 0 < N) (hM : 0 < M) (A : RCConfig N M)
    (a b : ℤ) : SimpleGraph RotatedVertex where
  Adj u v := rotatedLattice.Adj u v ∧ A (liftedEdgeIndex hN hM u v) = true ∧
    (a ≤ u.val.1 ∧ u.val.1 ≤ b) ∧ a ≤ v.val.1 ∧ v.val.1 ≤ b
  symm.symm u v h := ⟨h.1.symm, (liftedEdgeIndex_comm hN hM v u).symm ▸ h.2.1,
      h.2.2.2, h.2.2.1⟩
  loopless.irrefl u h := rotatedLattice.loopless.irrefl u h.1

theorem liftedStripGraph_mono (hN : 0 < N) (hM : 0 < M)
    {A B : RCConfig N M} (a b : ℤ) (hAB : A ≤ B) :
    liftedStripGraph hN hM A a b ≤ liftedStripGraph hN hM B a b := by
  intro u v huv
  have hval := hAB (liftedEdgeIndex hN hM u v)
  rw [huv.2.1] at hval
  exact ⟨huv.1, by
    aesop, huv.2.2⟩

private theorem walk_mono_support {V : Type*} {G H : SimpleGraph V}
    (hGH : G ≤ H) {u v : V} (w : G.Walk u v) :
    ∃ w' : H.Walk u v, w'.support = w.support := by
  induction w with
  | nil => solve_by_elim
  | @cons u v w hadj p ih =>
    obtain ⟨p', hp⟩ := ih
    refine ⟨.cons (hGH hadj) p', ?_⟩
    simp_all

/-- Membership of a lifted vertex in a square centred at a specified lift. -/
def inLiftedBox (R : ℕ) (c z : RotatedVertex) : Prop :=
  |z.val.1 - c.val.1| ≤ R ∧ |z.val.2 - c.val.2| ≤ R

/-- Connection inside a finite box in the specified horizontal strip. -/
def liftedBoxConnection (hN : 0 < N) (hM : 0 < M) (A : RCConfig N M)
    (a b : ℤ) (R : ℕ) (u v : RotatedVertex) : Prop :=
  ∃ w : (liftedStripGraph hN hM A a b).Walk u v,
    ∀ z ∈ w.support, inLiftedBox R u z

theorem liftedBoxConnection_mono (hN : 0 < N) (hM : 0 < M)
    {A B : RCConfig N M} (a b : ℤ) (R : ℕ) (u v : RotatedVertex)
    (hAB : A ≤ B) (hconn : liftedBoxConnection hN hM A a b R u v) :
    liftedBoxConnection hN hM B a b R u v := by
  obtain ⟨w, hw⟩ := hconn
  obtain ⟨w', hsupport⟩ := walk_mono_support (liftedStripGraph_mono hN hM a b hAB) w
  exact ⟨w', by rw [hsupport]; exact hw⟩

/-- Corrected proof-internal chain event: every adjacent pair uses its prescribed lifts. -/
def liftedChainEvent (hN : 0 < N) (hM : 0 < M) (a b : ℤ)
    (R : ℕ) (y : ℕ → RotatedVertex) (k : ℕ) : Set (RCConfig N M) :=
  {A | ∀ j < k, liftedBoxConnection hN hM A a b R (y j) (y (j + 1))}

/-- Concatenating the actual lifted local paths preserves their lifted endpoints. -/
theorem liftedChainEvent_reachable (hN : 0 < N) (hM : 0 < M) (a b : ℤ)
    (R : ℕ) (y : ℕ → RotatedVertex) (k : ℕ) (A : RCConfig N M)
    (hA : A ∈ liftedChainEvent hN hM a b R y k) :
    (liftedStripGraph hN hM A a b).Reachable (y 0) (y k) := by
  induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    obtain ⟨w, _⟩ := hA k (Nat.lt_succ_self k)
    exact (ih (fun j hj => hA j (Nat.lt_succ_of_lt hj))).trans ⟨w⟩

/-- The even-column lifted point `(x,t)`. -/
def liftedColumnSite (x t : ℤ) (hx : Even x) (ht : Even t) : RotatedVertex :=
  ⟨(x, t), hx.add ht⟩

/-- A lifted vertical period closes at the same finite primal face vertex. -/
theorem liftedFaceVertex_vertical_period (hNeven : Even N) (hMeven : Even M)
    (hN : 0 < N) (hM : 0 < M) (x : ℤ) (hx : Even x) :
    liftedFaceVertex hNeven hMeven hN hM (liftedColumnSite x 0 hx ⟨0, rfl⟩) =
      liftedFaceVertex hNeven hMeven hN hM
        (liftedColumnSite x M hx (by exact_mod_cast hMeven)) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · simp [liftedFaceVertex, liftedColumnSite, periodicCoordinate]

/-- The actual sites y_j=(x,2nj), before projection to the torus. -/
def liftedChainSite (x : ℤ) (hx : Even x) (n j : ℕ) : RotatedVertex :=
  liftedColumnSite x (2 * n * j) hx (by
    use n * j
    ring)

/-! # Event C prime with a lifted end segment -/

/-- The source's right-hand column x=3N/4, in the integer cover. -/
def sourceRightColumn (N : ℕ) : ℤ := (3 * (N / 4) : ℕ)

theorem sourceRightColumn_even (hN : 8 ∣ N) : Even (sourceRightColumn N) := by
  obtain ⟨k, hk⟩ := hN
  rw [hk]
  grind [sourceRightColumn]

/-- The chain up to the last complete `2n` block, followed by a final lifted
segment to height `M`. Every path is localized to its specified lift. -/
def liftedCPrime (hN : 0 < N) (hM : 0 < M) (a b x : ℤ) (hx : Even x)
    (hMeven : Even M) (n : ℕ) (R : ℕ) : Set (RCConfig N M) := by
  let k := M / (2 * n)
  let y := liftedChainSite x hx n
  exact {A | A ∈ liftedChainEvent hN hM a b R y k ∧
    liftedBoxConnection hN hM A a b R (y k)
      (liftedColumnSite x M hx (by exact_mod_cast hMeven))}

/-- The source-positioned corrected event C prime: paths remain in the right
half and inside the radius-N/4 box around each prescribed lift. -/
def torusCPrime (hN : 0 < N) (hM : 0 < M) (hNdiv : 8 ∣ N)
    (hMeven : Even M) (n : ℕ) : Set (RCConfig N M) :=
  liftedCPrime hN hM (N / 2) N (sourceRightColumn N)
    (sourceRightColumn_even hNdiv) hMeven n (N / 4)

/-- C prime forces an actual path in the lifted primal graph from height zero
to height `M`. This retains winding information lost by a torus connection. -/
theorem liftedCPrime_vertical_connection (hN : 0 < N) (hM : 0 < M)
    (a b x : ℤ) (hx : Even x) (hMeven : Even M) (n R : ℕ)
    (A : RCConfig N M) (hA : A ∈ liftedCPrime hN hM a b x hx hMeven n R) :
    (liftedStripGraph hN hM A a b).Reachable
      (liftedColumnSite x 0 hx ⟨0, rfl⟩)
      (liftedColumnSite x M hx (by exact_mod_cast hMeven)) := by
  simp [liftedCPrime, Set.mem_ofPred_eq] at hA
  have hchain := liftedChainEvent_reachable hN hM a b R (liftedChainSite x hx n) (M / (2 * n)) A hA.1
  obtain ⟨w, _hw⟩ := hA.2; exact hchain.trans ⟨w⟩

theorem torusCPrime_vertical_connection (hN : 0 < N) (hM : 0 < M)
    (hNdiv : 8 ∣ N) (hMeven : Even M) (n : ℕ) (A : RCConfig N M)
    (hA : A ∈ torusCPrime hN hM hNdiv hMeven n) :
    (liftedStripGraph hN hM A (N / 2) N).Reachable
      (liftedColumnSite (sourceRightColumn N) 0 (sourceRightColumn_even hNdiv)
        ⟨0, rfl⟩)
      (liftedColumnSite (sourceRightColumn N) M
        (sourceRightColumn_even hNdiv) (by exact_mod_cast hMeven)) := by
  apply liftedCPrime_vertical_connection <;> assumption

/-! # Native square boxes in the integer cover and their torus embeddings -/

/-- Vertices of the actual square of radius R about the prescribed lift c. -/
abbrev LiftedBoxVertex (c : RotatedVertex) (R : ℕ) :=
  {z : RotatedVertex // inLiftedBox R c z}

instance liftedBoxVertex_finite (c : RotatedVertex) (R : ℕ) :
    Finite (LiftedBoxVertex c R) := by
  let f : LiftedBoxVertex c R →
      ↥(Set.Icc (c.val.1 - R) (c.val.1 + R)) ×
      ↥(Set.Icc (c.val.2 - R) (c.val.2 + R)) := fun z =>
    (⟨z.val.val.1, by
      have h := abs_le.mp z.property.1
      constructor <;> omega⟩,
     ⟨z.val.val.2, by
      have h := abs_le.mp z.property.2
      constructor <;> omega⟩)
  apply Finite.of_injective f
  intro u v huv
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (congrArg (fun z => z.1.val) huv) (congrArg (fun z => z.2.val) huv)

/-- The native induced graph in the lifted square, with no periodic edges. -/
def liftedBoxGraph (c : RotatedVertex) (R : ℕ) : SimpleGraph (LiftedBoxVertex c R) :=
  rotatedLattice.induce {z | inLiftedBox R c z}

local instance liftedBoxEdgeFintype (c : RotatedVertex) (R : ℕ) :
    Fintype (liftedBoxGraph c R).edgeSet := Fintype.ofFinite _

/-- Free-box connection means an actual sampled-edge connection inside the
native box. If an endpoint is outside the box, the event is empty. -/
def liftedBoxFreeConnectionEvent (c : RotatedVertex) (R : ℕ)
    (u v : RotatedVertex) : Set (FK.Configuration (liftedBoxGraph c R)) :=
  {A | ∃ hu : inLiftedBox R c u, ∃ hv : inLiftedBox R c v,
    FK.ActualConnected (liftedBoxGraph c R) A ⟨u, hu⟩ ⟨v, hv⟩}

def liftedBoxFreeConnectionProbability (θ : FK.Parameters) (c : RotatedVertex)
    (R : ℕ) (u v : RotatedVertex) : ℝ :=
  torusRCFiberEventProbability (FK.law (liftedBoxGraph c R) θ (FK.BoundaryCondition.free ∅))
    (liftedBoxFreeConnectionEvent c R u v)

theorem liftedBoxFreeConnectionEvent_upper (c : RotatedVertex) (R : ℕ)
    (u v : RotatedVertex) : IsUpperSet (liftedBoxFreeConnectionEvent c R u v) := by
  rintro A B hAB ⟨hu, hv, hconn⟩
  exact ⟨hu, hv, FK.actualConnected_mono hAB hconn⟩

/-- Reduction modulo a period is injective on any half-open interval of that
period's length. This permits boxes with negative lifted coordinates. -/
theorem periodicCoordinate_eq_of_interval (hp : 0 < N) (L a b : ℤ)
    (ha : L ≤ a ∧ a < L + N) (hb : L ≤ b ∧ b < L + N)
    (hab : periodicCoordinate hp a = periodicCoordinate hp b) : a = b := by
  have hmod := congrArg (fun z : Fin N => (z.val : ℤ)) hab
  simp [periodicCoordinate_val] at hmod
  have hshift := (show Int.ModEq N a b from hmod).sub_right L
  change _ = _ at hshift
  rw [Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at hshift
  omega

/-- An injective vertex projection of a box whose diameter is smaller than
both periods. -/
def liftedBoxProjection (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (c : RotatedVertex) (R : ℕ) (hRN : 2 * R < N) (hRM : 2 * R < M) :
    LiftedBoxVertex c R ↪ FaceVertex N M true where
  toFun z := liftedFaceVertex hN hM hNp hMp z.val
  inj' := by
    intro u v huv
    have hux := abs_le.mp u.property.1
    have hvx := abs_le.mp v.property.1
    have huy := abs_le.mp u.property.2
    have hvy := abs_le.mp v.property.2
    exact Subtype.ext (Subtype.ext (Prod.ext (periodicCoordinate_eq_of_interval hNp (c.val.1 - R) _ _
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (congrArg (fun z : FaceVertex N M true => z.val.1) huv)) (periodicCoordinate_eq_of_interval hMp (c.val.2 - R) _ _
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (congrArg (fun z : FaceVertex N M true => z.val.2) huv))))

/-- Every native box edge projects to its actual indexed diamond edge. -/
theorem liftedBoxGraph_map_projection_le (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (c : RotatedVertex) (R : ℕ)
    (hRN : 2 * R < N) (hRM : 2 * R < M) :
    (liftedBoxGraph c R).map (liftedBoxProjection hN hM hNp hMp c R hRN hRM) ≤
      fullDiamondGraph hN hM := by
  intro x y hxy
  rw [SimpleGraph.map_adj] at hxy
  rcases hxy with ⟨u, v, huv, rfl, rfl⟩
  exact ⟨⟨liftedEdgeIndex hNp hMp u.val v.val, rfl, liftedFaceEndpoints_eq hN hM hNp hMp u.val v.val huv⟩,
    (liftedBoxProjection hN hM hNp hMp c R hRN hRM).injective.ne huv.ne⟩

end PottsDiscontinuity.TorusRC
