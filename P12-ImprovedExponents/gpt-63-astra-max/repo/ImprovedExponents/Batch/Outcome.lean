module
public import ImprovedExponents.Batch.Grid

/-! Accounting for the two passes. On an edge we either add up all the modular
counts, or stop scanning at the first genuine hit. Each charged scan can therefore
be assigned to a false positive or to the unique change of the edge's flag. -/
@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch.Grid
open ThreeSumApsp ThreeSumApsp.Spec Light Finset AllEdges
variable (a : Grid) (count : Bool)

def acc (i j : ℕ) := if count then a.pref i j (test a.p) else min 1 (a.pref i j (test 0))

def bill (i j : ℕ) := if count then 0 else
  a.part i j (miss a.p) + (a.acc count i (j+1) - a.acc count i j)

def bills (i : ℕ) := if count then 0 else
  (∑ c ∈ range a.x.n, miss a.p (weight a.x i c)) + 1

def charge := if count then 0 else tally a.x (miss a.p) + a.x.n*a.x.n

def ans (i : ℕ) := a.acc count i (a.z.H a.x.n)
def total (m : ℕ) := ∑ i ∈ range m, a.ans count i

theorem acc_zero (i) : a.acc count i 0 = 0 := by simp [acc, pref, start]

theorem acc_le (i j) : a.acc count i j ≤ a.x.n := by
  have le (p) : a.pref i j (test p) ≤ a.x.n := by
    refine le_trans (b := ∑ _c ∈ range (min a.x.n (a.start j)), 1) ?_ (by simp)
    unfold pref
    gcongr
    unfold test
    split <;> omega
  unfold acc
  split <;> [exact le _; exact (min_le_right ..).trans (le _)]

theorem total_le {m} (hm : m ≤ a.x.n*a.x.n) : a.total count m ≤ a.x.n^3 := by
  refine le_trans (sum_le_sum fun i _ => a.acc_le count i (a.z.H a.x.n)) ?_
  simpa [pow_succ] using Nat.mul_le_mul_right a.x.n hm

theorem total_true : a.total true (a.x.n*a.x.n) = tally a.x (test a.p) := by
  simp [total, ans, acc, pref_end, tally]

theorem ans_false {i} (hi : i < a.x.n*a.x.n) : (a.ans false i : ℤ) =
    (aeFlags a.x.n a.x.AB a.x.BC a.x.AC).getD i 0 := by
  rw [aeFlags_getD _ _ _ hi, ans, acc, pref_end, pref_end]
  by_cases h : (∑ c ∈ range a.x.n, test 0 (weight a.x i c)) = 0
  · simp [h]
    simp [test, weight] at h
    simp [flag]; grind
  · rw [if_neg (by decide), min_eq_left (by omega)]
    simp [test, weight] at h
    simp [flag_of h]

theorem sum_bill (i) : ∑ j ∈ range (a.z.H a.x.n), a.bill count i j ≤ a.bills count i := by
  cases count
  · have ht (k) (hk : k ≤ a.z.H a.x.n) :
        ∑ j ∈ range k, a.bill false i j = a.pref i k (miss a.p) + a.acc false i k := by
      induction k with
      | zero => simp [pref, start, acc_zero]
      | succ j ih =>
        rw [sum_range_succ, ih (by omega), pref_succ _ hk]
        simp [bill, acc, a.pref_succ hk]
        omega
    rw [ht _ le_rfl, pref_end]
    simp [bills, acc]
  · simp [bill, bills]

theorem sum_bills : ∑ i ∈ range (a.x.n*a.x.n), a.bills count i = a.charge count := by
  cases count <;> simp [bills, charge, tally, sum_add_distrib]

theorem acc_miss (i j) (hj : j < a.z.H a.x.n)
    (hh : a.acc false i j ≠ 0 ∨ a.part i j (test a.p) = 0) :
    a.acc false i j = a.acc false i (j+1) := by
  have := a.part_eq i j
  simp [acc, a.pref_succ hj] at *
  omega

theorem acc_scan {i j} (hj : j < a.z.H a.x.n) (ha : a.acc false i j = 0)
    (ht : a.part i j (test a.p) ≠ 0) :
    1 ≤ a.bill false i j ∧ flag (scanHit a.x.n a.x.AB a.x.BC a.x.AC (a.row i) (a.col i)
      (a.start j) (a.len j) = true) = a.acc false i (j+1) := by
  rw [a.hit]
  have := a.part_eq i j
  simp [bill, acc, a.pref_succ hj, flag] at *
  split <;> omega

end ImprovedExponents.Batch.Grid
