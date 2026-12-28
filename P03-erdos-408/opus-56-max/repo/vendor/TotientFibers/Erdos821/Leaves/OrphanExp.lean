module

public import Erdos821.Blueprint.Graph
public import Erdos821.Blueprint.Analytic

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.GraphLemmas

section
variable (n : ℕ)

theorem fin_tail_filter (j) :
    Finset.univ.filter (fun i => j.castSucc < i)
    = insert (Fin.last n) (Finset.image Fin.castSucc
      (Finset.univ.filter (fun i => j < i))) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_image]
  constructor
  · intro hi
    by_cases hlast : i = Fin.last n
    · omega
    · right
      have hex : ∃ j0 : Fin n, j0.castSucc = i :=
        Fin.exists_castSucc_eq.mpr hlast
      grind
  grind

theorem fin_last_tail_empty :
    Finset.univ.filter (fun i => Fin.last n < i) = ∅ := by
  grind

end

theorem fin_prefix {R } [CommRing R] (n) (f : Fin n → R) :
    ∏ i, (1 - f i) =
      1 - ∑ j, f j * ∏ i ∈ Finset.univ.filter (fun i => j < i), (1 - f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprod : ∏ i : Fin (n+1), (1 - f i)
        = (∏ i : Fin n, (1 - f i.castSucc)) * (1 - f (Fin.last n)) := by
      rw [Fin.prod_univ_castSucc]
    have hsum : ∑ j : Fin (n+1), f j * ∏ i ∈ Finset.univ.filter (fun i => j < i), (1 - f i)
        = (∑ j : Fin n, f j.castSucc * ∏ i ∈ Finset.univ.filter (fun i => j < i), (1 - f i.castSucc))
          * (1 - f (Fin.last n)) + f (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
      simp only [show ∏ i ∈ Finset.univ.filter (fun i => Fin.last n < i), (1 - f i) = 1 by
          rw [fin_last_tail_empty]
          exact Finset.prod_empty, mul_one]
      congr 1
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [(show ∀ j : Fin n, ∏ i ∈ Finset.univ.filter (fun i => j.castSucc < i), (1 - f i) = (∏ i ∈ Finset.univ.filter (fun i => j < i), (1 - f i.castSucc)) * (1 - f (Fin.last n)) by
          intro j
          rw [fin_tail_filter n j, Finset.prod_insert (by simp),
            Finset.prod_image (Fin.castSucc_injective n).injOn]
          ring) j, mul_assoc]
    have ih' := ih (fun i => f i.castSucc)
    grind

section
variable (n : ℕ) (j : Fin n)

theorem fin_interval_stable (i) :
    Finset.univ.filter (fun t => j.castSucc < t ∧ t < i.castSucc)
    = Finset.image Fin.castSucc (Finset.univ.filter (fun t => j < t ∧ t < i)) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro ht
    obtain ⟨hlt, htu⟩ := ht
    have hex : ∃ t0 : Fin n, t0.castSucc = t := Fin.exists_castSucc_eq.mpr (by grind)
    grind
  grind

theorem fin_tail_interval :
    Finset.univ.filter (fun t => j.castSucc < t ∧ t < Fin.last n)
    = Finset.image Fin.castSucc (Finset.univ.filter (fun t => j < t)) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro ht
    obtain ⟨hlt, htu⟩ := ht
    have hex : ∃ t0 : Fin n, t0.castSucc = t := Fin.exists_castSucc_eq.mpr (ne_of_lt htu)
    grind
  grind

end

theorem fin_orphan {R } [CommRing R] (n) (f : Fin n → R) :
    ∏ i, (1 - f i) =
      1 - ∑ i, f i +
        ∑ j, ∑ i ∈ Finset.univ.filter (fun i => j < i),
          f j * f i * ∏ t ∈ Finset.univ.filter (fun t => j < t ∧ t < i), (1 - f t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprod : ∏ i : Fin (n+1), (1 - f i)
        = (∏ i : Fin n, (1 - f i.castSucc)) * (1 - f (Fin.last n)) := by
      rw [Fin.prod_univ_castSucc]
    have hS : ∑ i : Fin (n+1), f i
        = ∑ i : Fin n, f i.castSucc + f (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
    have hinner : ∀ j : Fin n,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n+1) => j.castSucc < i),
          f j.castSucc * f i * ∏ t ∈ Finset.univ.filter (fun t : Fin (n+1) => j.castSucc < t ∧ t < i), (1 - f t)
        = ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
          f j.castSucc * f i.castSucc * ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i), (1 - f t.castSucc)
          + f j.castSucc * f (Fin.last n) * ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t), (1 - f t.castSucc) := by
      intro j
      rw [fin_tail_filter n j]
      have hlast_not : Fin.last n ∉ Finset.image Fin.castSucc
          (Finset.univ.filter (fun i : Fin n => j < i)) := by
        simp
      rw [Finset.sum_insert hlast_not, add_comm]
      congr 1
      · rw [Finset.sum_image (Fin.castSucc_injective n).injOn]
        apply Finset.sum_congr rfl
        intro i hi
        rw [fin_interval_stable n j i,
          Finset.prod_image (Fin.castSucc_injective n).injOn]
      · have hlast_prod : ∏ t ∈ Finset.univ.filter
            (fun t : Fin (n+1) => j.castSucc < t ∧ t < Fin.last n), (1 - f t)
            = ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t), (1 - f t.castSucc) := by
          rw [fin_tail_interval n j,
            Finset.prod_image (Fin.castSucc_injective n).injOn]
        grind
    have hempty_inner : ∑ i ∈ Finset.univ.filter (fun i : Fin (n+1) => Fin.last n < i),
        f (Fin.last n) * f i * ∏ t ∈ Finset.univ.filter (fun t : Fin (n+1) => Fin.last n < t ∧ t < i), (1 - f t) = 0 := by
      rw [fin_last_tail_empty]
      exact Finset.sum_empty
    have hD : ∑ j : Fin (n+1), ∑ i ∈ Finset.univ.filter (fun i : Fin (n+1) => j < i),
          f j * f i * ∏ t ∈ Finset.univ.filter (fun t : Fin (n+1) => j < t ∧ t < i), (1 - f t)
        = ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
          f j.castSucc * f i.castSucc * ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t ∧ t < i), (1 - f t.castSucc)
          + f (Fin.last n) * ∑ j : Fin n, f j.castSucc * ∏ t ∈ Finset.univ.filter (fun t : Fin n => j < t), (1 - f t.castSucc) := by
      rw [Fin.sum_univ_castSucc, hempty_inner, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      grind
    have hpref := fin_prefix n (fun i : Fin n => f i.castSucc)
    grind
