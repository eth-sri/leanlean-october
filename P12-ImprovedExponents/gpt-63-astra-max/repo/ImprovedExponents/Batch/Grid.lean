module
public import ImprovedExponents.Batch.Collision
public import ImprovedExponents.Batch.Shape

/-! Index the middle dimension by (position in a piece, residue). There is one
pair of thin matrices per (piece, residue of the AB edge). -/
@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch
open ThreeSumApsp ThreeSumApsp.Spec Light Finset

structure Grid where
  x : TriInst
  z : Design
  p : ℕ

namespace Grid
variable (a : Grid)

def row (i : ℕ) := i / a.x.n
def col (i : ℕ) := i % a.x.n
def res (i : ℕ) := (a.x.AB.getD i 0 % a.p).toNat
def start (j : ℕ) := j*a.z.W
def len (j : ℕ) := min a.z.W (a.x.n - a.start j)
def pos (j k : ℕ) := a.start j + k / a.z.S

def mark (c k : ℕ) (v : ℤ) : ℤ :=
  if c < a.x.n ∧ (v % a.p).toNat = k % a.z.S then 1 else 0

def left (j r i k : ℕ) := a.mark (a.pos j k) k
  (r + a.x.AC.getD (i * a.x.n + a.pos j k) 0)
def right (j i k : ℕ) := a.mark (a.pos j k) k
  (-a.x.BC.getD (i * a.x.n + a.pos j k) 0)

theorem abs_mark (c k v) : |a.mark c k v| ≤ 1 := by unfold mark; split <;> simp

def part (i j : ℕ) (f : ℤ → ℕ) :=
  ∑ y ∈ range (a.len j), f (weight a.x i (a.start j + y))

def pref (i j : ℕ) (f : ℤ → ℕ) :=
  ∑ c ∈ range (min a.x.n (a.start j)), f (weight a.x i c)

theorem pref_succ {j : ℕ} (hj : j < a.z.H a.x.n) (i f) :
    a.pref i (j+1) f = a.pref i j f + a.part i j f := by
  have hs : a.start j ≤ a.x.n := (Nat.le_div_iff_mul_le a.z.w_pos).mp (Nat.le_of_lt_succ hj)
  have he : min a.x.n (a.start (j+1)) = a.start j + a.len j := by
    unfold start len
    rw [add_mul, one_mul]
    unfold start at *
    omega
  rw [pref, pref, he, min_eq_right hs, sum_range_add]; rfl

theorem pref_end (i f) : a.pref i (a.z.H a.x.n) f = ∑ c ∈ range a.x.n, f (weight a.x i c) := by
  rw [pref, min_eq_left]
  exact ((Nat.div_lt_iff_lt_mul a.z.w_pos).mp (Nat.lt_succ_self _)).le

theorem hit (i j) : scanHit a.x.n a.x.AB a.x.BC a.x.AC (a.row i) (a.col i) (a.start j)
    (a.len j) = true ↔ a.part i j (test 0) ≠ 0 := by
  have he : a.row i * a.x.n + a.col i = i := by rw [row, col, mul_comm, Nat.div_add_mod]
  simp [scanHit, he, part, test, Nat.add_assoc]
  rfl

theorem part_eq (i j) : a.part i j (test a.p) =
    a.part i j (test 0) + a.part i j (miss a.p) := by
  simp [part, test_eq a.p, sum_add_distrib]

structure Valid : Prop where
  fit : a.z.Fits a.x.n
  lo : 1 ≤ a.p
  hi : a.p ≤ a.z.S

namespace Valid
variable {a} (h : Valid a)
include h

theorem res_lt (i) : a.res i < a.z.S := (Int.toNat_emod_lt h.lo _).trans_le h.hi

theorem cell (i j y) :
    ∑ r ∈ range a.z.S, a.left j (a.res i) (a.row i) (y*a.z.S+r) *
      a.right j (a.col i) (y*a.z.S+r) =
    if a.start j + y < a.x.n then (test a.p (weight a.x i (a.start j+y)) : ℤ) else 0 := by
  let c := a.start j + y
  let v := a.x.AB.getD i 0
  let u := a.x.AC.getD (a.row i * a.x.n + c) 0
  let w := a.x.BC.getD (a.col i * a.x.n + c) 0
  let b := ((a.res i + u) % a.p).toNat
  have hb : b < a.z.S := (Int.toNat_emod_lt h.lo _).trans_le h.hi
  have hiff : ((-w) % a.p).toNat = b ↔ (a.p:ℤ) ∣ weight a.x i c := by
    rw [← Int.natCast_inj]
    unfold b res
    rw [Int.natCast_toNat_emod h.lo, Int.natCast_toNat_emod h.lo,
      Int.natCast_toNat_emod h.lo, Int.emod_add_emod]
    change -w ≡ v + u [ZMOD (a.p:ℤ)] ↔ (a.p:ℤ) ∣ v + w + u
    rw [Int.modEq_iff_dvd, show v+u - -w = v+w+u by ring]
  rw [sum_eq_single_of_mem b (mem_range.mpr hb)]
  · have ht := (Nat.div_mod_unique a.z.s_pos (a := y*a.z.S+b) (d := y)).2
      (show b + a.z.S*y = y*a.z.S+b ∧ b < a.z.S from ⟨by ring, hb⟩)
    simp only [left, right, mark, pos, ht.1, ht.2]
    change (if c < a.x.n ∧ b = b then (1:ℤ) else 0) *
      (if c < a.x.n ∧ (-w % a.p).toNat = b then 1 else 0) = _
    simp [hiff, test, c]; split <;> simp_all
  · intro r hr hne
    have ht := (Nat.div_mod_unique a.z.s_pos (a := y*a.z.S+r) (d := y)).2
      (show r + a.z.S*y = y*a.z.S+r ∧ r < a.z.S from ⟨by ring, mem_range.mp hr⟩)
    have h0 : a.left j (a.res i) (a.row i) (y*a.z.S+r) = 0 := by
      simp only [left, mark, pos, ht.1, ht.2]
      exact if_neg fun hc => hne hc.2.symm
    rw [h0, zero_mul]

theorem product (i j) :
    Power.dot a.z.dim (a.left j (a.res i)) (a.right j) (a.row i) (a.col i) = (a.part i j (test a.p) : ℤ) := by
  rw [Power.dot, ← a.z.eqD, Power.Code.split_sum, part, Nat.cast_sum]
  simp [h.cell]
  rw [← sum_filter]
  congr 1
  ext y
  simp [len]
  omega
end Valid
end Grid
end ImprovedExponents.Batch
