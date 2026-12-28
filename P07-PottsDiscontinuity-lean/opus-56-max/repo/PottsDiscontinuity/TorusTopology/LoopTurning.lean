module

public import PottsDiscontinuity.TorusTopology.MidpointTurning
public import PottsDiscontinuity.TorusTopology.PeriodicMidpointLift
public import PottsDiscontinuity.TorusLoops.WindingLoopCount

/-! Rotation numbers of torus loops by a discrete Hopf argument: the chords of a lattice curve
never vanish, so the crossings of an axis by the chord can be computed along any path of chords. -/

@[expose] public section

namespace PottsDiscontinuity.TorusTopology
open Finset Torus TorusLoops PottsDiscontinuity.SixVertex
variable {N M : ℕ}

/-- Signed crossing of the positive horizontal axis by a unit step from `v` to `w`. -/
def axisCross (v w : ℤ × ℤ) : ℤ :=
  if 0 < v.1 then (if 0 ≤ w.2 then 1 else 0) - (if 0 ≤ v.2 then 1 else 0) else 0

lemma axisCross_square (v : ℤ × ℤ) (p r : Port) (h : v ≠ 0) (h₁ : v + portVector r ≠ 0)
    (h₂ : v - portVector p ≠ 0) (h₃ : v + portVector r - portVector p ≠ 0) :
    axisCross v (v + portVector r) + axisCross (v + portVector r) (v + portVector r - portVector p) =
      axisCross v (v - portVector p) + axisCross (v - portVector p) (v + portVector r - portVector p) := by
  rcases v with ⟨x, y⟩
  cases p <;> cases r <;> simp [axisCross, portVector, Prod.ext_iff] at * <;> grind

variable {f : ℕ → ℤ × ℤ} {p : ℕ → Port}

/-- Crossings of the ray from `f i` by the step at `j`, and of the ray to `f j` by the step at `i`. -/
def rowCross (f : ℕ → ℤ × ℤ) (i j : ℕ) : ℤ := axisCross (f j - f i) (f (j + 1) - f i)
def colCross (f : ℕ → ℤ × ℤ) (i j : ℕ) : ℤ := axisCross (f j - f i) (f j - f (i + 1))

lemma cross_triangle (hf : ∀ n, f (n + 1) = f n + portVector (p n)) {i J : ℕ} (h : i + 2 ≤ J)
    (hi : ∀ a b, i ≤ a → a < b → b ≤ J → f b ≠ f a) :
    ∑ k ∈ Ico (i + 1) J, rowCross f i k + colCross f i J =
      rowCross f i (i + 1) + colCross f i (i + 2) + ∑ k ∈ Ico (i + 2) J, rowCross f (i + 1) k := by
  induction J, h using Nat.le_induction with
  | base => simp
  | succ J h ih =>
    have := ih fun a b x y z => hi a b x y (by omega)
    have hs := axisCross_square (f J - f i) (p i) (p J) (sub_ne_zero.2 (hi _ _ le_rfl (by omega) (by omega)))
    rw [sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega)]
    have e₁ : f J - f i + portVector (p J) = f (J + 1) - f i := by rw [hf J]; abel
    have e₂ : f J - f i - portVector (p i) = f J - f (i + 1) := by rw [hf i]; abel
    have e₃ : f (J + 1) - f i - portVector (p i) = f (J + 1) - f (i + 1) := by rw [hf i]; abel
    rw [e₁, e₂, e₃] at hs
    have := hs (sub_ne_zero.2 (hi _ _ le_rfl (by omega) le_rfl)) (sub_ne_zero.2 (hi _ _ (by omega) (by omega) (by omega)))
      (sub_ne_zero.2 (hi _ _ (by omega) (by omega) le_rfl))
    simp only [rowCross, colCross] at *
    omega

lemma axisCross_symm (v : ℤ × ℤ) (r : Port) :
    axisCross v (v + portVector r) + axisCross (v + portVector r) v = 0 := by
  cases r <;> simp [axisCross, portVector] <;> grind

/-- Crossings at the turn after time `n`. -/
def turnCross (f : ℕ → ℤ × ℤ) (n : ℕ) : ℤ := rowCross f n (n + 1) + colCross f n (n + 2)

/-- A periodic nonclosed curve does not turn: the chord over one period is constant. -/
lemma sum_turnCross_eq_zero (hf : ∀ n, f (n + 1) = f n + portVector (p n)) {m : ℕ}
    {D : ℤ × ℤ} (hD : ∀ n, f (n + (m + 1)) = f n + D) (hi : f.Injective) :
    ∑ n ∈ range (m + 1), turnCross f n = 0 := by
  let R i := ∑ k ∈ range m, rowCross f i (i + 1 + k)
  have hR i : turnCross f i = R i - R (i + 1) := by
    have h := cross_triangle hf (show i + 2 ≤ i + 1 + (m + 1) by omega) fun a b _ h _ => hi.ne h.ne'
    have e : f (i + 1 + m) = f i + D := by rw [← hD]; congr 1; omega
    have h₁ : rowCross f i (i + 1 + m) = axisCross D (D + portVector (p i)) := by
      rw [rowCross, e, add_assoc _ m, hD, hf]; congr 1 <;> abel
    have h₂ : colCross f i (i + 1 + (m + 1)) = axisCross (D + portVector (p i)) D := by
      rw [colCross, hD, hf]; congr 1 <;> abel
    have := axisCross_symm D (p i)
    rw [← add_assoc, sum_Ico_succ_top (by omega), sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, add_assoc _ m, h₁, h₂,
      show i + 1 + m - (i + 1) = m by omega, show i + 1 + (m + 1) - (i + 2) = m by omega] at h
    change _ = _ - ∑ k ∈ range m, rowCross f (i + 1) (i + 2 + k)
    simp only [turnCross, R]
    omega
  have hp : R (m + 1) = R 0 := sum_congr rfl fun k _ => by
    have a := hD 0
    have b := hD (0 + 1 + k)
    have c := hD (0 + 1 + k + 1)
    rw [zero_add] at a
    rw [rowCross, rowCross, show m + 1 + 1 + k = 0 + 1 + k + (m + 1) by omega,
      show 0 + 1 + k + (m + 1) + 1 = 0 + 1 + k + 1 + (m + 1) by omega, a, b, c, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  simp_rw [hR, sum_range_sub', hp, sub_self]

/-- A simple closed curve turns once: compare all chords with those from its lowest point. -/
lemma sum_turnCross_closed_of_lowest (hf : ∀ n, f (n + 1) = f n + portVector (p n)) {m : ℕ}
    (hper : ∀ n, f (n + (m + 3)) = f n) (hi : ∀ a b, a < b → b < a + (m + 3) → f b ≠ f a)
    (hmin : ∀ n, (f 0).2 < (f n).2 ∨ (f 0).2 = (f n).2 ∧ (f 0).1 ≤ (f n).1) :
    ∑ n ∈ range (m + 3), turnCross f n = 1 ∨ ∑ n ∈ range (m + 3), turnCross f n = -1 := by
  let R i := ∑ k ∈ Ico (i + 1) (m + 3), rowCross f i k
  have h0 : f (m + 3) = f 0 := by simpa using hper 0
  have hR : ∀ i ∈ range (m + 1), turnCross f (i + 1) = R (i + 1) - R (i + 1 + 1) := fun i h => by
    have := cross_triangle hf (i := i + 1) (J := m + 3) (by simp at h; omega) fun a b _ h _ => hi _ _ h (by omega)
    have : colCross f (i + 1) (m + 3) = 0 := by
      have h₁ := hmin (i + 1)
      have h₂ := hmin (i + 1 + 1)
      rw [colCross, h0]
      rw [hf (i + 1)] at h₂ ⊢
      generalize p (i + 1) = q at *
      cases q <;> simp only [portVector, axisCross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at * <;> split_ifs <;> omega
    change _ = _ - ∑ k ∈ Ico (i + 1 + 2) (m + 3), rowCross f (i + 1 + 1) k
    simp only [turnCross, R]
    omega
  have h₀ := cross_triangle hf (i := 0) (J := m + 2) (by omega) fun a b _ h _ => hi _ _ h (by omega)
  rw [sum_eq_zero fun k _ => by
    have h₁ := hmin k
    have h₂ := hmin (k + 1)
    simp only [rowCross, axisCross, Prod.fst_sub, Prod.snd_sub]
    split_ifs <;> omega] at h₀
  have hr : R 1 = ∑ k ∈ Ico 2 (m + 2), rowCross f 1 k + rowCross f 1 (m + 2) := sum_Ico_succ_top (by omega) _
  have hl : R (m + 1 + 1) = 0 := by simp [R]
  rw [sum_range_succ, sum_range_succ', sum_congr rfl hR, sum_range_sub', hl, hr]
  have : ∑ x ∈ Ico 2 (m + 2), rowCross f 1 x + turnCross f 0 = colCross f 0 (m + 2) := by
    have : _ = turnCross f 0 + ∑ x ∈ Ico 2 (m + 2), rowCross f 1 x := h₀
    omega
  rw [show ∀ a b c d : ℤ, a + b - 0 + c + d = a + c + b + d by intros; ring, this]
  have h1 : f (m + 3 + 1) = f 1 := by rw [← hper 1]; congr 1; omega
  have a := hf 0
  have b := hf (m + 2)
  have c := hi 1 (m + 2) (by omega) (by omega)
  have d := hmin 1
  have e := hmin (m + 2)
  simp only [turnCross, rowCross, colCross, zero_add, h1, h0, show m + 2 + 1 = m + 3 by omega, show m + 2 + 2 = m + 3 + 1 by omega] at *
  clear * - a b c d e
  generalize p 0 = p₀ at *; generalize p (m + 2) = p₁ at *
  generalize f 0 = A at *; generalize f 1 = B at *; generalize f (m + 2) = C at *
  subst b a
  cases p₀ <;> cases p₁ <;> simp [portVector, axisCross, add_assoc] at *

lemma sum_turnCross_closed (hf : ∀ n, f (n + 1) = f n + portVector (p n)) {m : ℕ}
    (hper : f.Periodic (m + 3)) (hi : ∀ a b, a < b → b < a + (m + 3) → f b ≠ f a) :
    ∑ n ∈ range (m + 3), turnCross f n = 1 ∨ ∑ n ∈ range (m + 3), turnCross f n = -1 := by
  obtain ⟨k, -, hk⟩ := exists_min_image (range (m + 3)) (fun n => toLex ((f n).2, (f n).1)) ⟨0, by simp⟩
  have hs : ∀ k, ∑ n ∈ range (m + 3), turnCross f (k + n) = ∑ n ∈ range (m + 3), turnCross f n := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have ht : turnCross f (k + (m + 3)) = turnCross f (k + 0) := by
        simp only [turnCross, rowCross, colCross, add_right_comm _ (m + 3), hper _, add_zero]
      rw [← ih, sum_range_succ, sum_range_succ' _ (m + 2), ← ht]
      simp only [add_right_comm k 1, add_assoc]
  rw [← hs k]
  refine sum_turnCross_closed_of_lowest (f := fun n => f (k + n)) (p := fun n => p (k + n)) (fun n => hf _)
    (fun n => by rw [← add_assoc, hper]) (fun a b _ _ => hi _ _ (by omega) (by omega)) fun n => ?_
  have := hk ((k + n) % (m + 3)) (by simp [Nat.mod_lt])
  rwa [Prod.Lex.toLex_le_toLex, hper.map_mod_nat] at this

/-- Signed angle of a port, in quarter turns. -/
def portAngle : Port → ℤ
  | .east => 0 | .north => 1 | .west => 2 | .south => 3

lemma latticeQuarterTurn_eq (a b : Port) (h : b ≠ oppositePort a) :
    latticeQuarterTurn a b = portAngle b - portAngle a + 4 * (axisCross (portVector a) (portVector a + portVector b) +
      axisCross (portVector a + portVector b) (portVector b)) := by
  revert h; cases a <;> cases b <;> decide

variable (ω : ArrowConfig N M) (s : Smoothing N M) (h : CompatibleConfig ω s) (d : DirectedDart ω)

lemma midpointDirection_step_ne (e : Dart N M) :
    midpointDirection s (stepPerm s e) ≠ oppositePort (midpointDirection s e) := by
  rw [midpointDirection, midpointDirection, stepPerm_port s e]
  generalize s _ = b; generalize s _ = c; generalize e.2 = p
  cases b <;> cases c <;> cases p <;> decide

/-- The rotation number of a loop counts the crossings of its midpoint curve. -/
lemma loopRotationNumber_eq_sum_turnCross :
    loopRotationNumber ω s h (directedLoopOf ω s h d) =
      ∑ n ∈ range (loopPeriod ω s h d), turnCross (loopMidpointPosition ω s h d) n := by
  have hf := loopMidpointPosition_succ_direction ω s h d
  have ht := sum_period_midpointQuarterTurn_eq_four_mul_rotationNumber ω s h d
  let q n := portAngle (midpointDirection s ((directedStep ω s h)^[n] d).val)
  have e n : midpointQuarterTurn s ((directedStep ω s h)^[n] d).val =
      q (n + 1) - q n + 4 * turnCross (loopMidpointPosition ω s h d) n := by
    have hq : ((directedStep ω s h)^[n + 1] d).val = stepPerm s ((directedStep ω s h)^[n] d).val := by
      rw [Function.iterate_succ_apply', directedStep_val]
    have h₁ := hf n
    have h₂ := hf (n + 1)
    rw [hq] at h₂
    have := latticeQuarterTurn_eq (midpointDirection s ((directedStep ω s h)^[n] d).val)
      _ (midpointDirection_step_ne s _)
    simp only [q, turnCross, rowCross, colCross, hq, show n + 2 = n + 1 + 1 from rfl, h₂, h₁, midpointQuarterTurn, this]
    congr 4 <;> abel
  have : q (loopPeriod ω s h d) = q 0 := by simp [q, loopPeriod]
  simp_rw [e, sum_add_distrib, sum_range_sub, ← mul_sum] at ht
  omega

/-- The midpoint curve meets itself only after whole periods. -/
lemma loopMidpointPosition_eq_imp {a b : ℕ}
    (he : loopMidpointPosition ω s h d a = loopMidpointPosition ω s h d b) :
    (directedStep ω s h)^[a] d = (directedStep ω s h)^[b] d := by
  have hpz := loopLiftPosition_projection ω s h d a
  have hpf := loopLiftPosition_projection ω s h d b
  rcases (rotatedMidpoint_eq_iff _ _ _ _).mp he with ⟨hz, hp⟩ | ⟨hz, hp⟩
  · exact Subtype.ext (Prod.ext (by rw [← hpz, ← hpf, hz]) hp)
  · generalize (directedStep ω s h)^[a] d = e at *
    generalize (directedStep ω s h)^[b] d = f at *
    have hstep := loopLiftPosition_step_projection (Fin.pos d.val.1.1) (Fin.pos d.val.1.2)
      s e.val (loopLiftPosition ω s h d a) (congrArg Prod.fst hpz) (congrArg Prod.snd hpz)
    have : f.val = edgeReverse e.val := by
      rcases e with ⟨⟨v, p⟩, he⟩
      refine Prod.ext ?_ ?_
      · rw [← hpf, hz]; cases p <;> exact hstep
      · rw [hp]; cases p <;> rfl
    have hout := f.property
    rw [this, dartOut_edgeReverse, e.property] at hout
    cases hout

open scoped Classical in
/-- Contractible loops rotate exactly once; winding loops do not rotate. -/
theorem loopRotationNumber_classification (hN : Even N) (hM : Even M) (i : Fin N) (j : Fin M)
    (A : RCConfig N M) (q : Loop hN hM (rcSmoothing A)) :
    let r := loopRotationNumber _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) q
    if q ∈ windingLoopSet hN hM i j A then r = 0 else r = 1 ∨ r = -1 := by
  intro r
  obtain ⟨d, rfl⟩ := Quotient.exists_rep q
  simp only [windingLoopSet, mem_filter, mem_univ, true_and]
  let ω := checkerArrows N M
  have h := checkerArrows_compatible hN hM (rcSmoothing A)
  have hr : r = _ := loopRotationNumber_eq_sum_turnCross ω (rcSmoothing A) h d
  have hf := loopMidpointPosition_succ_direction ω (rcSmoothing A) h d
  have hD := loopMidpointPosition_add_period ω (rcSmoothing A) h d i j
  have hw := rotated_loopDeckDisplacement_ne_zero_iff ω (rcSmoothing A) h d i j
  have hi {a k} (he : loopMidpointPosition ω (rcSmoothing A) h d (a + k) = loopMidpointPosition ω (rcSmoothing A) h d a) :
      loopPeriod ω (rcSmoothing A) h d ∣ k := by
    have := loopMidpointPosition_eq_imp ω (rcSmoothing A) h d he
    rw [Function.iterate_add_apply] at this
    exact Function.IsPeriodicPt.minimalPeriod_dvd ((directedStep ω (rcSmoothing A) h).injective.iterate a this)
  have hL := loopPeriod_pos ω (rcSmoothing A) h d
  rw [hr]
  generalize loopMidpointPosition ω (rcSmoothing A) h d = f at *
  generalize loopPeriod ω (rcSmoothing A) h d = L at *
  generalize hDD : ((loopDeckDisplacement ω (rcSmoothing A) h d i j).1 + (loopDeckDisplacement ω (rcSmoothing A) h d i j).2, _) = D at *
  split_ifs with hz
  rotate_left
  · have hD0 : D = 0 := by by_contra hD'; exact hz (hw.1 hD')
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 3 := by
      refine ⟨L - 3, ?_⟩
      by_contra
      have : f (0 + 1 + 1) = f 0 := by
        obtain rfl | rfl : L = 1 ∨ L = 2 := by omega
        · rw [hD, hD, hD0, add_zero, add_zero]
        · rw [hD, hD0, add_zero]
      rw [hf, hf, add_assoc, add_eq_left] at this
      have h2 := midpointDirection_step_ne (rcSmoothing A) d.val
      rw [← directedStep_val ω _ h] at h2
      revert this h2
      change portVector (midpointDirection _ d.val) + portVector (midpointDirection _ (directedStep _ _ _ d).val) = _ → _
      generalize midpointDirection _ _ = x
      generalize midpointDirection _ _ = y
      cases x <;> cases y <;> decide
    exact sum_turnCross_closed hf (fun n => by simpa [hD0] using hD n) fun a b _ _ he => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt ‹a < b›
      have := Nat.le_of_dvd (by omega) (hi (k := k + 1) he)
      omega
  · have hD0 : D ≠ 0 := hw.2 hz
    have hm : ∀ a k, f (a + k * L) = f a + k • D := fun a k => by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, ← add_assoc, hD, ih, succ_nsmul, add_assoc]
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
    refine sum_turnCross_eq_zero hf hD fun a b he => ?_
    wlog hab : a ≤ b generalizing a b
    · exact (this b a he.symm (by omega)).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨c, rfl⟩ := hi he.symm
    rw [mul_comm, hm, left_eq_add, smul_eq_zero] at he
    simp [he.resolve_right hD0]

end PottsDiscontinuity.TorusTopology
