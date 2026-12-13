/- One triality operation is enough: two such operations, interlaced
with the 01 transposition, give the full unit stabilizer used below. -/
module
public import Glennie.Compactness
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace Glennie
set_option maxHeartbeats 10000000
set_option maxRecDepth 4000
local infixl:70 " ⋆ " => octMul

@[simp] theorem octNormSq_conj (x : Octonion) : octNormSq (octConj x) = octNormSq x := by
  simp [oct_coord]

theorem octNormSq_smul (r : ℝ) (x : Octonion) :
    octNormSq (r • x) = r^2 * octNormSq x := by oct_ring

theorem octUnit_decomposition (x : Octonion) (hx : x ≠ 0) :
    ∃ a : Octonion, ∃ r : ℝ, 0 < r ∧ octNormSq a = 1 ∧ x = r • a := by
  have hn : 0 < octNormSq x := lt_of_le_of_ne (octNormSq_nonneg x)
    (Ne.symm (fun h => hx ((octNormSq_eq_zero x).mp h)))
  let r := Real.sqrt (octNormSq x)
  have hr : 0 < r := Real.sqrt_pos.2 hn
  have hrsq : r^2 = octNormSq x := Real.sq_sqrt hn.le
  refine ⟨r⁻¹ • x, r, hr, ?_, ?_⟩
  · rw [octNormSq_smul, ← hrsq]
    field_simp
  · simp [smul_smul, hr.ne']

set_option linter.unusedSimpArgs false
theorem cancelR (a x : Octonion) : x ⋆ a ⋆ octConj a = octNormSq a • x := by oct_ring

theorem cancelL (a x : Octonion) : a ⋆ (octConj a ⋆ x) = octNormSq a • x := by oct_ring

def middle (a : Octonion) (x : Albert) : Albert :=
  ⟨x.d0,x.d1,x.d2,a ⋆ x.o01, a ⋆ x.o02 ⋆ a, x.o12 ⋆ a⟩

def mid (a : Octonion) (h : octNormSq a = 1) : CompactAutomorphism := by
  have l (x y) : octDot (a ⋆ x) (a ⋆ y) = octDot x y := by
    simp [oct_coord] at h ⊢; grind
  have r (x y) : octDot (x ⋆ a) (y ⋆ a) = octDot x y := by
    simp [oct_coord] at h ⊢; grind
  have c (x y) : octConj (x ⋆ y) = octConj y ⋆ octConj x := by oct_ring
  have m (x y z) : x ⋆ y ⋆ x ⋆ z = x ⋆ (y ⋆ (x ⋆ z)) := by oct_ring
  have t (x y z) : z ⋆ (x ⋆ y ⋆ x) = z ⋆ x ⋆ y ⋆ x := by oct_ring
  have b (x) : a ⋆ (octConj a ⋆ x) = x := by simpa [h] using cancelL a x
  have d (x) : x ⋆ octConj a ⋆ a = x := by simpa [h] using cancelR (octConj a) x
  refine mkAuto (middle a) ?_ ?_ (fun _ => rfl) ?_
  all_goals intros; apply Albert.ext <;> simp [middle,jordan_coord,octMul_add_left,octMul_add_right,octMul_smul_left,
    octMul_smul_right,l,r,c,m a,t a,b,d,octMul_moufang]
end Glennie
