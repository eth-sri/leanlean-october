module

public import OAI.NumberTheory.DirichletL.Reflection.ShellSource

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CompletedGauss

open scoped Classical

noncomputable section

def reflectedNDyad (k)  :=
  (dualIdealDyad k).filter CubicSieve.Admissible

def reflectedBDyad (j : ℕ) : Finset (Ideal Eis) :=
  (dualIdealDyad j).filter (fun b => primaryGenerator b≠0)

lemma reflectedNDyad_bounds (k) : ∀ n∈reflectedNDyad k,
    CubicSieve.Admissible n ∧ 2 ^k/2≤(Ideal.absNorm n:ℝ) ∧ Ideal.absNorm n ≤(2:ℝ)^k := by
  intro n hn
  exact ⟨(Finset.mem_filter.mp hn).2,(dualIdealDyad_bounds k n (Finset.mem_filter.mp hn).1).2⟩

lemma reflectedBDyad_bounds (j) : ∀ b∈reflectedBDyad j,
    primaryGenerator b≠0 ∧ 2 ^j/2≤(Ideal.absNorm b:ℝ) ∧ Ideal.absNorm b ≤(2:ℝ)^j := by
  intro b hb
  exact ⟨(Finset.mem_filter.mp hb).2,(dualIdealDyad_bounds j b (Finset.mem_filter.mp hb).1).2⟩

lemma double_sum_coe (A B : Finset (Ideal Eis)) (f : Ideal Eis→Ideal Eis→ℂ) :
    ∑ n : A, ∑ b : B, f n.val b.val =∑ n∈A, ∑ b∈B, f n b := by
  rw [Finset.sum_coe_sort A (fun n => ∑ b : B, f n b.val)]
  apply Finset.sum_congr rfl
  intro n hn
  exact Finset.sum_coe_sort B (f n)
