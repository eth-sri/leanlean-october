module
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.Nodes
public import ThreeSumApsp.Sec3.Theorem21a.ChanHe.FromNumbers
import all ThreeSumApsp.Sec3.Theorem21a.ChanHe.Collisions

@[expose] public section

namespace Light.Sec3.ChanHe
open ThreeSumApsp ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset
open private card_prime_divisors_le from ThreeSumApsp.Sec3.Theorem21a.ChanHe.Collisions

/-! Split the *indices* rather than the distinct values. There is always a small modulus
separating any three different indices. Hence no special cases for repeated values. -/

def colors n := mPar 1 n + 1

variable {n : ℕ} {X : List ℤ} {p a b c V : ℕ}

theorem separating {i j k : Fin n} (h : i ≠ j) (g : j ≠ k) (f : i ≠ k) :
    ∃ p < colors n, 0 < p ∧ i.val % p ≠ j.val % p ∧ j.val % p ≠ k.val % p ∧ i.val % p ≠ k.val % p := by
  let Q := Nat.primesLE (mPar 1 n)
  let bad (u v : Fin n) := {p ∈ Q | u.val % p = v.val % p}
  have little u v (hu : u ≠ v) : #(bad u v) ≤ Lam n := by
    unfold bad
    have e : ∀ p, u.val % p = v.val % p ↔ (p : ℤ) ∣ u.val - (v.val : ℤ) := by
      intro p
      rw [natCast_dvd_sub_iff_emod_eq, ← Int.natCast_emod, ← Int.natCast_emod, Int.natCast_inj]
    simp [e]
    exact card_prime_divisors_le (fun _ hp => (Nat.mem_primesLE.mp hp).2) (by omega)
      (by rw [abs_le]; omega)
  have hq := wPar_le_card_primesLE 1 n
  change wPar 1 n ≤ #Q at hq
  rw [wPar, Nat.sqrt_one] at hq
  have hbad : #(bad i j ∪ bad j k ∪ bad i k) < #Q := by
    refine lt_of_le_of_lt (card_union_le _ _) ?_
    have := card_union_le (bad i j) (bad j k)
    have := little i j h
    have := little j k g
    have := little i k f
    have : 0 < Lam n := Nat.succ_pos _
    omega
  obtain ⟨p, hp, ok⟩ := exists_mem_notMem_of_card_lt_card hbad
  simp [bad, hp] at ok
  exact ⟨p, Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1, (Nat.mem_primesLE.mp hp).2.pos, by tauto⟩

/-- The values in one residue class among the first `t` probes. -/
def bucket (X : List ℤ) (n p a t : ℕ) : Finset ℤ :=
  ((range t).filter fun i => i*p + a < n).image fun i => X.getD (i*p+a) 0

theorem bucket_succ X n p a i :
    bucket X n p a (i+1) = if i*p+a < n then insert (X.getD (i*p+a) 0) (bucket X n p a i)
      else bucket X n p a i := by grind [bucket, range_add_one, filter_insert]

theorem bucket_card X n p a t : #(bucket X n p a t) ≤ t :=
  card_image_le.trans (by grind)

theorem mem_bucket {x} (ha : a < p) : x ∈ bucket X n p a n ↔
    ∃ i : Fin n, i.val % p = a ∧ vecOf n X i = x := by
  simp [bucket, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨i, ⟨-, hi⟩, rfl⟩
    exact ⟨⟨_, hi⟩, by simp [Nat.add_comm, Nat.mod_eq_of_lt ha], rfl⟩
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨i.val / p, ?_⟩
    simp [Nat.div_add_mod', (Nat.div_le_self _ _).trans_lt i.2, vecOf]

theorem bucket_bdd (hl : X.length = n) (hb : AbsLe X V) p a : Bdd V (bucket X n p a n) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  aesop

/-- A query about three classes. -/
def Query X n p a b c :=
  HasSol (bucket X n p a n) (bucket X n p b n) (bucket X n p c n)

theorem grouped : (∃ p < colors n, ∃ c < p, ∃ b < c, ∃ a < b, Query X n p a b c) ↔
    ThreeSum (vecOf n X) := by
  constructor
  · rintro ⟨p, -, c, hc, b, hb, a, ha, x, hx, y, hy, z, hz, e⟩
    obtain ⟨i, rfl, rfl⟩ := (mem_bucket (by omega : a < p)).mp hx
    obtain ⟨j, rfl, rfl⟩ := (mem_bucket (by omega : b < p)).mp hy
    obtain ⟨k, rfl, rfl⟩ := (mem_bucket hc).mp hz
    exact ⟨i, j, k, by grind⟩
  · rintro ⟨i, j, k, h, g, f, e⟩
    obtain ⟨p, hp, h0, h₁, h₂, h₃⟩ := separating h g f
    refine ⟨p, hp, ?_⟩
    suffices ∃ u v w : Fin n, u.val % p < v.val % p ∧ v.val % p < w.val % p ∧
        vecOf n X u + vecOf n X v + vecOf n X w = 0 by
      obtain ⟨u,v,w,ha,hb,eh⟩ := this
      exact ⟨_, Nat.mod_lt _ h0, _, hb, _, ha, _, (mem_bucket (Nat.mod_lt _ h0)).mpr (by grind),
        _, (mem_bucket (Nat.mod_lt _ h0)).mpr (by grind),
        _, (mem_bucket (Nat.mod_lt _ h0)).mpr (by grind), eh⟩
    grind

end Light.Sec3.ChanHe
