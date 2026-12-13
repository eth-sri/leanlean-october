module

public import PaperStatements

@[expose] public section

namespace ThreeSumApsp.Theorem21

def convTemplate (t N s : ℕ) : TriangleTemplate t N where
  eAB a b := if h : a.val * t + b.val < N then some (false, ⟨a.val * t + b.val, h⟩) else none
  eBC b c :=
    if h : b.val ≤ c.val * t + s ∧ c.val * t + s - b.val < N then
      some (false, ⟨c.val * t + s - b.val, h.2⟩)
    else none
  eAC a c :=
    if h : (a.val + c.val) * t + s < N then some (true, ⟨(a.val + c.val) * t + s, h⟩) else none

theorem convTemplate_AB {t N s : ℕ} {x : Fin N → ℤ} {fill : ℤ} (a b : Fin t) :
    templateWeight x fill ((convTemplate t N s).eAB a b)
      = if h : a.val * t + b.val < N then x ⟨a.val * t + b.val, h⟩ else fill := by
  simp only [convTemplate]; split <;> rfl

theorem convTemplate_BC {t N s : ℕ} {x : Fin N → ℤ} {fill : ℤ} (b c : Fin t) :
    templateWeight x fill ((convTemplate t N s).eBC b c)
      = if h : b.val ≤ c.val * t + s ∧ c.val * t + s - b.val < N then
          x ⟨c.val * t + s - b.val, h.2⟩ else fill := by
  simp only [convTemplate]; split <;> rfl

theorem convTemplate_AC {t N s : ℕ} {x : Fin N → ℤ} {fill : ℤ} (a c : Fin t) :
    templateWeight x fill ((convTemplate t N s).eAC a c)
      = if h : (a.val + c.val) * t + s < N then -x ⟨(a.val + c.val) * t + s, h⟩ else fill := by
  simp only [convTemplate]; split <;> rfl

theorem convolution3SUM_iff {t N : ℕ} {x : Fin N → ℤ} {U : ℤ} (hN : 1 ≤ N) (hNt : N < t * t)
    (hx : ∀ i, |x i| ≤ U) :
    Convolution3SUM x ↔
      ∃ s < 2 * t, ((convTemplate t N s).instantiate x (2 * U + 1)).HasZeroTriangle := by
  constructor
  · rintro ⟨i, j, hij, h⟩
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hit := Nat.mod_lt i.val ht; have hjt := Nat.mod_lt j.val ht
    have hAB := Nat.div_add_mod' i.val t; have hj := Nat.div_add_mod' j.val t
    have hBC : j.val / t * t + (j.val % t + i.val % t) - i.val % t = j.val := by omega
    have hAC : (i.val / t + j.val / t) * t + (j.val % t + i.val % t) = i.val + j.val := by
      rw [Nat.add_mul]; omega
    refine ⟨j.val % t + i.val % t, by omega,
      ⟨i.val / t, Nat.div_lt_of_lt_mul (i.isLt.trans hNt)⟩, ⟨i.val % t, hit⟩,
      ⟨j.val / t, Nat.div_lt_of_lt_mul (j.isLt.trans hNt)⟩, ?_⟩
    simp only [TriangleInstance.IsZeroTriangle, TriangleInstance.S, TriangleTemplate.instantiate,
      convTemplate_AB, convTemplate_BC, convTemplate_AC]
    rw [dif_pos (hAB.trans_lt i.isLt), dif_pos ⟨by omega, hBC.trans_lt j.isLt⟩,
      dif_pos (hAC.trans_lt hij)]
    simp only [hAB, hBC, hAC, Fin.eta, h]; ring
  · rintro ⟨s, -, a, b, c, h⟩
    have hU : 0 ≤ U := (abs_nonneg _).trans (hx ⟨0, hN⟩)
    have hge : ∀ o, -U ≤ templateWeight x (2 * U + 1) o := by
      rintro (_ | ⟨_ | _, i⟩) <;> simp only [templateWeight]
      · omega
      · exact (abs_le.mp (hx i)).1
      · exact neg_le_neg (abs_le.mp (hx i)).2
    simp only [TriangleInstance.IsZeroTriangle, TriangleInstance.S, TriangleTemplate.instantiate] at h
    have := hge ((convTemplate t N s).eAB a b); have := hge ((convTemplate t N s).eBC b c)
    have := hge ((convTemplate t N s).eAC a c)
    have hAB : a.val * t + b.val < N := by
      by_contra ho; rw [convTemplate_AB, dif_neg ho] at h; omega
    have hBC : b.val ≤ c.val * t + s ∧ c.val * t + s - b.val < N := by
      by_contra ho; rw [convTemplate_BC, dif_neg ho] at h; omega
    have hAC : (a.val + c.val) * t + s < N := by
      by_contra ho; rw [convTemplate_AC, dif_neg ho] at h; omega
    rw [convTemplate_AB, convTemplate_BC, convTemplate_AC, dif_pos hAB, dif_pos hBC, dif_pos hAC] at h
    have hsum : a.val * t + b.val + (c.val * t + s - b.val) = (a.val + c.val) * t + s := by
      rw [Nat.add_mul]; omega
    refine ⟨⟨a.val * t + b.val, hAB⟩, ⟨c.val * t + s - b.val, hBC.2⟩, hsum ▸ hAC, ?_⟩
    simp only [hsum]; linarith

end ThreeSumApsp.Theorem21
