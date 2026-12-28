module

public import PottsDiscontinuity.CorrLength.RotatedLattice
public import PottsDiscontinuity.Torus.DiamondGraph

/-!
# The lifted local connection event used in the corrected lower-bound proof

The cover is the rotated lattice of `CorrLength/RotatedLattice.lean`. The diamond edge
joining two neighbours is indexed by the coordinatewise maximum of its endpoints, reduced
modulo the torus periods. This is exactly the index in `Torus.faceEndpointRaw`.
Unlike a torus connection, a cover connection retains the specified lifts.
-/

@[expose] public section

namespace PottsDiscontinuity.TorusRC

open Torus CorrLength PottsDiscontinuity.SixVertex

variable {N M : ℕ}

/-- Reduction of an integer coordinate modulo a positive period. -/
def periodicCoordinate (h : 0 < N) (z : ℤ) : Fin N :=
  ⟨(z % (N : ℤ)).toNat, by
    have hnonneg := Int.emod_nonneg z (by omega : (N : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < N)
    omega⟩

theorem periodicCoordinate_val (h : 0 < N) (z : ℤ) :
    ((periodicCoordinate h z).val : ℤ) = z % (N : ℤ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))

private theorem periodicCoordinate_parity (h : Even N) (hp : 0 < N) (z : ℤ) :
    ((periodicCoordinate hp z).val : ℤ) % 2 = z % 2 := by
  rw [periodicCoordinate_val]
  exact Int.emod_emod_of_dvd z (Int.natCast_dvd_natCast.mpr h.two_dvd)

private theorem checker_periodicCoordinate (hNeven : Even N) (hMeven : Even M)
    (hN : 0 < N) (hM : 0 < M) (x y : ℤ) :
    checker (periodicCoordinate hN x, periodicCoordinate hM y) =
      decide ((x + y) % 2 = 0) := by
  unfold checker
  have hx := periodicCoordinate_parity hNeven hN x
  have hy := periodicCoordinate_parity hMeven hM y
  have hsum :
      (((periodicCoordinate hN x).val + (periodicCoordinate hM y).val : ℕ) : ℤ) % 2 =
        (x + y) % 2 := by
    rw [Nat.cast_add, Int.add_emod, hx, hy]
    omega
  by_cases hp :
      ((periodicCoordinate hN x).val + (periodicCoordinate hM y).val) % 2 = 0
  · have hq : (x + y) % 2 = 0 := by omega
    simp [hp, hq]
  · have hq : (x + y) % 2 ≠ 0 := by omega
    simp [hp, hq]

private theorem int_abs_eq_one_iff (z : ℤ) : |z| = 1 ↔ z = 1 ∨ z = -1 := by
  by_cases hz : 0 ≤ z
  · rw [abs_of_nonneg hz]
    omega
  · have hz' : z < 0 := lt_of_not_ge hz
    rw [abs_of_neg hz']
    omega

private theorem periodicCoordinate_prev (hp : 0 < N) (z : ℤ) :
    periodicCoordinate hp (z - 1) = prv (periodicCoordinate hp z) := by
  have : NeZero N := ⟨Nat.ne_of_gt hp⟩
  apply Fin.ext
  apply Int.ofNat.inj
  change ((periodicCoordinate hp (z - 1)).val : ℤ) =
    ((prv (periodicCoordinate hp z)).val : ℤ)
  rw [periodicCoordinate_val]
  have hmod : (z - 1) % (N : ℤ) = (z % (N : ℤ) - 1) % (N : ℤ) := by
    have h := (Int.mod_modEq z (N : ℤ)).sub_right 1
    exact h.eq.symm
  rw [hmod]
  have hprv : prv (periodicCoordinate hp z) = periodicCoordinate hp z - 1 := by
    change (finRotate N).symm (periodicCoordinate hp z) = _
    exact finRotate_symm_apply _
  rw [hprv, Fin.coe_int_sub_eq_mod]
  rw [periodicCoordinate_val]
  norm_num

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
    simp only [decide_eq_true_eq]
    have hx := periodicCoordinate_parity hNeven hN u.val.1
    have hy := periodicCoordinate_parity hMeven hM u.val.2
    have hxZ : (i.val : ZMod 2) = (u.val.1 : ZMod 2) := by
      have hz := congrArg (fun z : ℤ => (z : ZMod 2)) hx
      calc
        (i.val : ZMod 2) = (((i.val : ℤ) % 2 : ℤ) : ZMod 2) := by
          simpa using (ZMod.intCast_mod (i.val : ℤ) 2).symm
        _ = ((u.val.1 % 2 : ℤ) : ZMod 2) := hz
        _ = (u.val.1 : ZMod 2) := ZMod.intCast_mod _ _
    have hyZ : (j.val : ZMod 2) = (u.val.2 : ZMod 2) := by
      have hz := congrArg (fun z : ℤ => (z : ZMod 2)) hy
      calc
        (j.val : ZMod 2) = (((j.val : ℤ) % 2 : ℤ) : ZMod 2) := by
          simpa using (ZMod.intCast_mod (j.val : ℤ) 2).symm
        _ = ((u.val.2 % 2 : ℤ) : ZMod 2) := hz
        _ = (u.val.2 : ZMod 2) := ZMod.intCast_mod _ _
    rcases u.property with ⟨k, hk⟩
    have hsumZ : (u.val.1 : ZMod 2) + (u.val.2 : ZMod 2) = 0 := by
      rw [← Int.cast_add, hk]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k + k) 2).2 ⟨k, by ring⟩
    have hcast : ((i.val + j.val : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_add, hxZ, hyZ]
      exact hsumZ
    exact Nat.mod_eq_zero_of_dvd (ZMod.natCast_eq_zero_iff_even.mp hcast).two_dvd⟩

/-- The indexed edge at the midpoint of a lifted diamond edge. -/
def liftedEdgeIndex (hN : 0 < N) (hM : 0 < M) (u v : RotatedVertex) : Fin N × Fin M :=
  (periodicCoordinate hN (max u.val.1 v.val.1),
    periodicCoordinate hM (max u.val.2 v.val.2))

theorem liftedEdgeIndex_comm (hN : 0 < N) (hM : 0 < M) (u v : RotatedVertex) :
    liftedEdgeIndex hN hM u v = liftedEdgeIndex hN hM v u := by
  simp only [liftedEdgeIndex, max_comm]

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
      rw [max_eq_right_of_lt hx, max_eq_right_of_lt hy,
        checker_periodicCoordinate hNeven hMeven hN hM]
      rcases v.property with ⟨k, hk⟩
      simp
      omega
    have hcheckerIdx : checker (liftedEdgeIndex hN hM u v) = true := by
      simpa only [liftedEdgeIndex] using hchecker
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
        exact periodicCoordinate_add_one_prev hN u.val.1
      · rw [huy]
        exact periodicCoordinate_add_one_prev hM u.val.2
    · apply Subtype.ext
      change (periodicCoordinate hN v.val.1, periodicCoordinate hM v.val.2) =
        faceEndpointRaw true (liftedEdgeIndex hN hM u v) false
      simp only [faceEndpointRaw, hcheckerIdx]
      simp only [liftedEdgeIndex, max_eq_right_of_lt hx, max_eq_right_of_lt hy]
      rfl
  · have hux : v.val.1 = u.val.1 + 1 := by omega
    have huy : u.val.2 = v.val.2 + 1 := by omega
    have hchecker :
        checker (periodicCoordinate hN (max u.val.1 v.val.1),
          periodicCoordinate hM (max u.val.2 v.val.2)) = false := by
      rw [max_eq_right_of_lt hx, max_eq_left_of_lt hy,
        checker_periodicCoordinate hNeven hMeven hN hM]
      rcases u.property with ⟨k, hk⟩
      simp
      omega
    have hcheckerIdx : checker (liftedEdgeIndex hN hM u v) = false := by
      simpa only [liftedEdgeIndex] using hchecker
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
        exact periodicCoordinate_add_one_prev hN u.val.1
      · rfl
    · apply Subtype.ext
      change (periodicCoordinate hN v.val.1, periodicCoordinate hM v.val.2) =
        faceEndpointRaw true (liftedEdgeIndex hN hM u v) true
      simp only [faceEndpointRaw, hcheckerIdx]
      simp only [liftedEdgeIndex, max_eq_right_of_lt hx, max_eq_left_of_lt hy]
      apply Prod.ext
      · rfl
      · rw [huy]
        exact periodicCoordinate_add_one_prev hM v.val.2
  · have hux : u.val.1 = v.val.1 + 1 := by omega
    have huy : v.val.2 = u.val.2 + 1 := by omega
    have hchecker :
        checker (periodicCoordinate hN (max u.val.1 v.val.1),
          periodicCoordinate hM (max u.val.2 v.val.2)) = false := by
      rw [max_eq_left_of_lt hx, max_eq_right_of_lt hy,
        checker_periodicCoordinate hNeven hMeven hN hM]
      rcases v.property with ⟨k, hk⟩
      simp
      omega
    have hcheckerIdx : checker (liftedEdgeIndex hN hM u v) = false := by
      simpa only [liftedEdgeIndex] using hchecker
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
        exact periodicCoordinate_add_one_prev hM u.val.2
    · apply Subtype.ext
      change (periodicCoordinate hN v.val.1, periodicCoordinate hM v.val.2) =
        faceEndpointRaw true (liftedEdgeIndex hN hM u v) false
      simp only [faceEndpointRaw, hcheckerIdx]
      simp only [liftedEdgeIndex, max_eq_left_of_lt hx, max_eq_right_of_lt hy]
      apply Prod.ext
      · rw [hux]
        exact periodicCoordinate_add_one_prev hN v.val.1
      · rfl
  · have hux : u.val.1 = v.val.1 + 1 := by omega
    have huy : u.val.2 = v.val.2 + 1 := by omega
    have hchecker :
        checker (periodicCoordinate hN (max u.val.1 v.val.1),
          periodicCoordinate hM (max u.val.2 v.val.2)) = true := by
      rw [max_eq_left_of_lt hx, max_eq_left_of_lt hy,
        checker_periodicCoordinate hNeven hMeven hN hM]
      rcases u.property with ⟨k, hk⟩
      simp
      omega
    have hcheckerIdx : checker (liftedEdgeIndex hN hM u v) = true := by
      simpa only [liftedEdgeIndex] using hchecker
    rw [Sym2.eq_iff]
    left
    constructor
    · apply Subtype.ext
      change (periodicCoordinate hN u.val.1, periodicCoordinate hM u.val.2) =
        faceEndpointRaw true (liftedEdgeIndex hN hM u v) false
      simp [faceEndpointRaw, hcheckerIdx]
      simp only [liftedEdgeIndex, max_eq_left_of_lt hx, max_eq_left_of_lt hy]
    · apply Subtype.ext
      change (periodicCoordinate hN v.val.1, periodicCoordinate hM v.val.2) =
        faceEndpointRaw true (liftedEdgeIndex hN hM u v) true
      simp only [faceEndpointRaw, hcheckerIdx]
      simp only [liftedEdgeIndex, max_eq_left_of_lt hx, max_eq_left_of_lt hy]
      apply Prod.ext
      · rw [hux]
        exact periodicCoordinate_add_one_prev hN v.val.1
      · rw [huy]
        exact periodicCoordinate_add_one_prev hM v.val.2

end PottsDiscontinuity.TorusRC
