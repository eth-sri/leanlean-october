module

public import PottsDiscontinuity.BetheAnsatz.Toroidal

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.BetheAnsatz

open Finset Complex Classical Filter Topology

/-!
# Finite cyclic gap configurations

Companion paper, `cor:expressionRsi` and the domain of the sum `R_σ`.
The lower coordinates are the actual predecessor coordinates on the integer cover.
Residue distinctness is retained in the definition, including the wraparound endpoints.
-/

/-- All integer choices in the closed predecessor gaps. -/
def gapTuples {n : ℕ} (N : ℕ) (x : Fin (n + 1) → ℤ) : Finset (Fin (n + 1) → ℤ) :=
  Fintype.piFinset (fun k => Icc (cyclicPredecessorPositions N x k) (x k))

/-- Gap choices whose positions are distinct modulo the circumference. -/
def distinctGapTuples {n : ℕ} (N : ℕ) (x : Fin (n + 1) → ℤ) :
    Finset (Fin (n + 1) → ℤ) :=
  (gapTuples N x).filter (fun y => Function.Injective (fun k => y k % N))

/-- The extended weight in the companion paper's gap sum. -/
def gapWeight {n : ℕ} (c : ℝ) (N : ℕ)
    (x y : Fin (n + 1) → ℤ) : ℂ :=
  ∏ k, if y k = cyclicPredecessorPositions N x k ∨ y k = x k then 1 else c ^ 2

/-- The finite cyclic gap sum `R_σ`; no Bethe equation is part of its definition. -/
def cyclicGapSum {n : ℕ} (c : ℝ) (N : ℕ) (x : Fin (n + 1) → ℤ)
    (p : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) : ℂ :=
  ∑ y ∈ distinctGapTuples N x, gapWeight c N x y * planeWave p σ y

/-- A collision of consecutive gap choices at their common endpoint, including the seam. -/
def gapCollision {n : ℕ} (N : ℕ) (x y : Fin (n + 1) → ℤ) (k : Fin (n + 1)) : Prop :=
  y k = x k ∧ y (finRotate (n + 1) k) =
    cyclicPredecessorPositions N x (finRotate (n + 1) k)

@[simp] theorem mem_gapTuples {n : ℕ} {N : ℕ} {x y : Fin (n + 1) → ℤ} :
    y ∈ gapTuples N x ↔ ∀ k, cyclicPredecessorPositions N x k ≤ y k ∧ y k ≤ x k := by
  simp [gapTuples, Fintype.mem_piFinset, mem_Icc]

@[simp] theorem cyclicPredecessorPositions_zero {n : ℕ} (N : ℕ) (x : Fin (n + 1) → ℤ) :
    cyclicPredecessorPositions N x 0 = x (Fin.last n) - N := rfl

@[simp] theorem cyclicPredecessorPositions_succ {n : ℕ} (N : ℕ)
    (x : Fin (n + 1) → ℤ) (k : Fin n) :
    cyclicPredecessorPositions N x k.succ = x k.castSucc := by
  have h : (finRotate (n + 1)).symm k.succ = k.castSucc :=
    (Equiv.symm_apply_eq _).mpr (finRotate_of_lt k.isLt).symm
  simp [cyclicPredecessorPositions, h, Fin.succ_ne_zero, ↓reduceIte, sub_zero]

theorem positions_strictMono {N n : ℕ} (x : SixVertex.State N n) : StrictMono (positions x) := by
  intro i j hij
  simp_all [positions]

theorem positions_span_lt {N n : ℕ} (x : SixVertex.State N (n + 1)) :
    positions x (Fin.last n) - positions x 0 < N := by
  unfold positions; omega

/-- Gap choices are weakly increasing, before imposing residue distinctness. -/
theorem gapTuples_monotone {N n : ℕ} {x y : Fin (n + 1) → ℤ}
    (hy : y ∈ gapTuples N x) : Monotone y := by
  apply Fin.monotone_iff_le_succ.mpr
  intro k
  have h1 := (mem_gapTuples.mp hy) k.castSucc
  have h2 := (mem_gapTuples.mp hy) k.succ
  grind [cyclicPredecessorPositions_succ]

/-- Every coordinate belongs to the same closed interval of length N. -/
theorem gapTuples_global_bounds {N n : ℕ} {x y : Fin (n + 1) → ℤ}
    (hx : StrictMono x) (hy : y ∈ gapTuples N x) (k : Fin (n + 1)) :
    x (Fin.last n) - N ≤ y k ∧ y k ≤ x (Fin.last n) := 
  ⟨((mem_gapTuples.mp hy) 0).1.trans ((gapTuples_monotone hy) (Fin.zero_le k)), ((mem_gapTuples.mp hy) k).2.trans (hx.monotone (Fin.le_last k))⟩

/-- Two ordered coordinates in a gap tuple with the same residue differ by 0 or N. -/
theorem gapTuples_equal_residue {N n : ℕ} {x y : Fin (n + 1) → ℤ}
    (hx : StrictMono x) (hy : y ∈ gapTuples N x)
    {i j : Fin (n + 1)} (hij : i < j) (he : y i % N = y j % N) :
    y j = y i ∨ y j - y i = N := by
  have hb1 := gapTuples_global_bounds hx hy i
  have hb2 := gapTuples_global_bounds hx hy j
  by_cases h : y j - y i = N
  · exact Or.inr h
  · left
    have hz := Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp he) (by
      rw [abs_of_nonneg (sub_nonneg.mpr (gapTuples_monotone hy hij.le))]
      omega)
    omega

/-- Equal ordered gap coordinates can only be a common endpoint of neighboring gaps. -/
theorem gapTuples_equal_coordinates {N n : ℕ} {x y : Fin (n + 1) → ℤ}
    (hx : StrictMono x) (hy : y ∈ gapTuples N x)
    {i j : Fin (n + 1)} (hij : i < j) (he : y i = y j) :
    ∃ k : Fin n, i = k.castSucc ∧ j = k.succ ∧ y i = x i ∧ y j = x i := by
  have hj : j ≠ 0 := by aesop
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
  have hl := ((mem_gapTuples.mp hy) k.succ).1
  rw [cyclicPredecessorPositions_succ] at hl
  have hu := ((mem_gapTuples.mp hy) i).2
  have hik : i ≤ k.castSucc := by
    change i.val ≤ k.val
    have hval : i.val < k.val + 1 := hij
    omega
  have hi : i = k.castSucc := by
    by_contra hne
    have hstrict := hx (lt_of_le_of_ne hik hne)
    omega
  subst i
  refine ⟨k, rfl, rfl, ?_, ?_⟩ <;> omega

/-- A gap-coordinate difference N occurs only at the two endpoints of the period. -/
theorem gapTuples_period_difference {N n : ℕ} {x y : Fin (n + 1) → ℤ}
    (hx : StrictMono x) (hspan : x (Fin.last n) - x 0 < N)
    (hy : y ∈ gapTuples N x) {i j : Fin (n + 1)}
    (he : y j - y i = N) :
    i = 0 ∧ j = Fin.last n ∧ y i = x (Fin.last n) - N ∧ y j = x (Fin.last n) := by
  have hbi := gapTuples_global_bounds hx hy i
  have hbj := gapTuples_global_bounds hx hy j
  have hei : y i = x (Fin.last n) - N := by omega
  have hej : y j = x (Fin.last n) := by omega
  have hi : i = 0 := by
    by_contra hi
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
    have hl := ((mem_gapTuples.mp hy) k.succ).1
    rw [cyclicPredecessorPositions_succ] at hl
    have hx0 := hx.monotone (Fin.zero_le k.castSucc)
    omega
  have hj : j = Fin.last n := by
    by_contra hj
    have hstrict := hx (lt_of_le_of_ne (Fin.le_last j) hj)
    have hu := ((mem_gapTuples.mp hy) j).2
    omega
  tauto

theorem gapCollision_equal_residue {N n : ℕ} {x y : Fin (n + 1) → ℤ}
    {k : Fin (n + 1)} (hk : gapCollision N x y k) :
    y k % N = y (finRotate (n + 1) k) % N := by
  rw [hk.1, hk.2]
  simp [cyclicPredecessorPositions, Equiv.symm_apply_apply]
  split_ifs <;> simp

/-- Residue distinctness is exactly exclusion of the local endpoint collisions.
At least two gaps are present, so each successor is a different coordinate. -/
theorem distinct_residues_iff_no_gapCollision {N n : ℕ} {x y : Fin (n + 2) → ℤ}
    (hx : StrictMono x) (hspan : x (Fin.last (n + 1)) - x 0 < N)
    (hy : y ∈ gapTuples N x) :
    Function.Injective (fun k => y k % N) ↔ ∀ k, ¬ gapCollision N x y k := by
  constructor
  · intro hinj k hk
    have he := hinj (gapCollision_equal_residue hk)
    exact (Equiv.Perm.mem_support.mp (by simp)) he.symm
  · intro hn
    have hord : ∀ i j : Fin (n + 2), i < j → y i % N ≠ y j % N := by
      intro i j hij he
      rcases gapTuples_equal_residue hx hy hij he with heq | hperiod
      · obtain ⟨k, hi, hj, hu, hl⟩ := gapTuples_equal_coordinates hx hy hij heq.symm
        apply hn i
        refine ⟨hu, ?_⟩
        simp_all
      · obtain ⟨hi, hj, hl, hu⟩ := gapTuples_period_difference hx hspan hy hperiod
        apply hn j
        refine ⟨?_, ?_⟩
        · simp_all
        · simp_all
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hord i j hij he).elim
    · exact hij
    · exact (hord j i hij he.symm).elim

/-!
# Geometric sums in an integer gap

Companion paper, equation `eq:EmptySetCalc`. Integer endpoints can be negative.
The only spectral restriction in this finite calculation is `z(p) ≠ 1`.
-/

/-- The exponential at one integer coordinate. -/
def positionPhase (p : ℝ) (u : ℤ) : ℂ := Complex.exp (I * p * u)

theorem positionPhase_add (p : ℝ) (a b : ℤ) :
    positionPhase p (a + b) = positionPhase p a * positionPhase p b := by
  unfold positionPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem positionPhase_one (p : ℝ) : positionPhase p 1 = z p := by
  simp [positionPhase, Int.cast_one, mul_one, z]

theorem positionPhase_nat (p : ℝ) (d : ℕ) : positionPhase p d = z p ^ d := by
  rw [positionPhase, z, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- An open integer interval is a shifted natural geometric sum. -/
theorem sum_positionPhase_Ioo (p : ℝ) (a : ℤ) (d : ℕ) :
    ∑ u ∈ Ioo a (a + d + 1), positionPhase p u =
      positionPhase p (a + 1) * ∑ j ∈ range d, z p ^ j := by
  rw [Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun (j : ℕ) _ => a + j + 1)
  · simp
  · omega
  · intro u hu
    obtain ⟨hl, hr⟩ := mem_Ioo.mp hu
    refine ⟨(u - a - 1).toNat, ?_, ?_⟩
    · apply mem_range.mpr
      omega
    · omega
  · grind [positionPhase_add, positionPhase_nat]

/-- Separate the two endpoints from the interior weighted sum. -/
theorem sum_gap_endpoint_weights (c p : ℝ) {a b : ℤ} (hab : a < b) :
    ∑ u ∈ Icc a b, (if u = a ∨ u = b then (1 : ℂ) else c ^ 2) * positionPhase p u =
      positionPhase p a + c ^ 2 * (∑ u ∈ Ioo a b, positionPhase p u) + positionPhase p b := by
  have hs : Icc a b = insert a (insert b (Ioo a b)) := by
    grind
  rw [hs, Finset.sum_insert (by simp_all), Finset.sum_insert (by simp)]
  have hi : ∑ u ∈ Ioo a b, (if u = a ∨ u = b then (1 : ℂ) else c ^ 2) * positionPhase p u =
      c ^ 2 * ∑ u ∈ Ioo a b, positionPhase p u := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    grind
  grind

/-- The single-gap geometric identity in the exact exponential convention of the wave. -/
theorem sum_gap_geometric (c p : ℝ) {a b : ℤ} (hab : a < b) (hp : z p ≠ 1) :
    ∑ u ∈ Icc a b, (if u = a ∨ u = b then (1 : ℂ) else c ^ 2) * positionPhase p u =
      L c (z p) * positionPhase p a + M c (z p) * positionPhase p b := by
  let d := (b - a - 1).toNat
  have hb : b = a + d + 1 := by omega
  have hphase : positionPhase p b = positionPhase p a * z p ^ (d + 1) := by
    simp [hb, positionPhase_add, positionPhase_nat] <;> ring
  rw [sum_gap_endpoint_weights c p hab, hb, sum_positionPhase_Ioo,
    geom_sum_eq hp, positionPhase_add, positionPhase_one]
  have hb' : positionPhase p (a + d + 1) = positionPhase p a * z p ^ (d + 1) := by
    grind
  rw [hb', pow_succ]
  grind [L, M]

/-!
# Inclusion-exclusion for the finite cyclic gap sum

Companion paper, equation `eq:RS`. Collision events include the last/first pair.
This step is independent of the Bethe equations and of the absence of zero roots.
-/

/-- Pointwise finite inclusion-exclusion, with complex scalar coefficients. -/
theorem no_events_indicator_eq_powerset {ι : Type*} [Fintype ι] (C : ι → Prop) :
    (if ∀ i, ¬ C i then (1 : ℂ) else 0) =
      ∑ S ∈ univ.powerset, (-1) ^ S.card *
        (if ∀ i ∈ S, C i then 1 else 0) := by
  have hp := Finset.prod_sub (fun _ : ι => (1 : ℂ)) (fun i => if C i then 1 else 0) univ
  have he : ∏ i : ι, (1 - (if C i then (1 : ℂ) else 0)) =
      if ∀ i, ¬ C i then 1 else 0 := by
    have hlocal : ∀ i, 1 - (if C i then (1 : ℂ) else 0) =
        if ¬ C i then 1 else 0 := by
      grind
    simp_rw [hlocal]
    rw [Finset.prod_ite_zero]
    simp
  rw [he] at hp
  simpa [Finset.prod_const_one, mul_one, Finset.prod_ite_zero] using hp

/-- Inclusion-exclusion on an arbitrary finite summation domain, without requiring a finite carrier. -/
theorem sum_no_events_eq_powerset {ι α : Type*} [Fintype ι] (s : Finset α)
    (C : ι → α → Prop) (F : α → ℂ) :
    ∑ a ∈ s.filter (fun a => ∀ i, ¬ C i a), F a =
      ∑ S ∈ univ.powerset, (-1) ^ S.card *
        ∑ a ∈ s.filter (fun a => ∀ i ∈ S, C i a), F a := by
  rw [Finset.sum_filter]
  have hi : ∀ a, (if ∀ i, ¬ C i a then F a else 0) =
      (if ∀ i, ¬ C i a then 1 else 0) * F a := by
    simp
  simp_rw [hi, no_events_indicator_eq_powerset, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  grind

/-- The source's `R_σ(S)`, with every collision in S imposed. -/
def restrictedGapSum {N n : ℕ} (c : ℝ) (x : Fin (n + 1) → ℤ)
    (p : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) (S : Finset (Fin (n + 1))) : ℂ :=
  ∑ y ∈ (gapTuples N x).filter (fun y => ∀ k ∈ S, gapCollision N x y k),
    gapWeight c N x y * planeWave p σ y

/-- Strictly positive lengths of the predecessor gaps. -/
theorem cyclicPredecessorPositions_lt {N n : ℕ} {x : Fin (n + 1) → ℤ}
    (hx : StrictMono x) (hspan : x (Fin.last n) - x 0 < N) (k : Fin (n + 1)) :
    cyclicPredecessorPositions N x k < x k := by
  induction k using Fin.cases with
  | zero => rw [cyclicPredecessorPositions_zero]; omega
  | succ k =>
    aesop

/-- Equation `eq:RS`, retaining exactly the modulo-N exclusion of the source gap sum. -/
theorem gap_ie {N n : ℕ} (c : ℝ) (x : Fin (n + 1) → ℤ)
    (p : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1)))
    (hx : StrictMono x) (hspan : x (Fin.last n) - x 0 < N) :
    cyclicGapSum c N x p σ =
      ∑ S ∈ univ.powerset,
        (-1) ^ S.card * restrictedGapSum (N := N) c x p σ S := by
  have he : distinctGapTuples N x =
      (gapTuples N x).filter (fun y => ∀ k, ¬ gapCollision N x y k) := by
    ext y
    simp only [distinctGapTuples, mem_filter]
    apply and_congr_right; intro hy
    cases n with
    | zero =>
      have h := cyclicPredecessorPositions_lt hx hspan 0
      refine ⟨fun _ k hk => ?_, fun _ i j _ => Fin.ext (by omega)⟩
      obtain ⟨h₁,h₂⟩ := hk
      rw [show finRotate _ k = 0 from Fin.ext (by omega)] at h₂
      rw [show k = 0 from Fin.ext (by omega)] at h₁
      omega
    | succ n => exact distinct_residues_iff_no_gapCollision hx hspan hy
  unfold cyclicGapSum restrictedGapSum
  rw [he]
  convert sum_no_events_eq_powerset (gapTuples N x) (fun k y => gapCollision N x y k)
    (fun y => gapWeight c N x y * planeWave p σ y) using 1
  · apply Finset.sum_congr
    · ext y
      simp [mem_filter]
    · intro y _
      rfl
  · apply Finset.sum_congr rfl
    intro S _
    congr 1
    apply Finset.sum_congr
    · ext y
      simp [mem_filter]
    · intro y _
      rfl

/-!
# Restricted cyclic gap sums

The constraints on a collision set separate coordinate by coordinate. Unlike the
printed `eq:ArbitrarySetCalc`, the formula below includes adjacent collisions:
the corresponding local factor is zero, since every gap has positive length.
-/

/-- Collision constraints expressed at each individual coordinate. -/
theorem gapCollision_constraints_iff {N n : ℕ} (x y : Fin (n + 1) → ℤ)
    (S : Finset (Fin (n + 1))) :
    (∀ k ∈ S, gapCollision N x y k) ↔
      ∀ k, (k ∈ S → y k = x k) ∧
        ((finRotate (n + 1)).symm k ∈ S → y k = cyclicPredecessorPositions N x k) := by
  constructor
  · grind [gapCollision]
  · intro h k hk
    exact ⟨(h k).1 hk, (h _).2 (by simpa)⟩

/-- Product domain for a collision set, including the empty domain when constraints conflict. -/
theorem restricted_gapTuples_eq_pi {N n : ℕ} (x : Fin (n + 1) → ℤ)
    (S : Finset (Fin (n + 1))) :
    (gapTuples N x).filter (fun y => ∀ k ∈ S, gapCollision N x y k) =
      Fintype.piFinset (fun k => (Icc (cyclicPredecessorPositions N x k) (x k)).filter
        (fun u => (k ∈ S → u = x k) ∧
          ((finRotate (n + 1)).symm k ∈ S → u = cyclicPredecessorPositions N x k))) := by
  ext y
  simp [mem_filter, mem_gapTuples, gapCollision_constraints_iff,
    Fintype.mem_piFinset, mem_Icc]
  grind

end PottsDiscontinuity.BetheAnsatz
