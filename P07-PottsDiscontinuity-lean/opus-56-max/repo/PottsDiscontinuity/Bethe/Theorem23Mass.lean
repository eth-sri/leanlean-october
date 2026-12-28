module

public import PottsDiscontinuity.Bethe.Theorem23Quadrature

/-! # Exact physical masses of the discrete and continuous densities -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped BigOperators

namespace PottsDiscontinuity.Bethe

theorem root_step_subcell_mass {N n : ℕ} {p : Fin n → ℝ}
    (hp : p ∈ S_n n) (hn : 0 < n) (hs : 2 * n ≤ N) (j : Fin (n + 1))
    {a b : ℝ} (hab : a ≤ b) (ha : rootPartitionPoint n p hn j.castSucc ≤ a)
    (hb : b ≤ rootPartitionPoint n p hn j.succ) :
    (∫ x in a..b, rootStepDensity N n p hp hn hs x) =
      (b - a) * rootGapMultiplicity N n hs j /
        (N * (rootPartitionPoint n p hn j.succ - rootPartitionPoint n p hn j.castSucc)) := by
  have heq := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) hab
    (f := rootStepDensity N n p hp hn hs)
    (g := fun _  => rootGapMultiplicity N n hs j /
      (N * (rootPartitionPoint n p hn j.succ - rootPartitionPoint n p hn j.castSucc)))
    fun x hx => by grind [rootStepDensity_on_cell]
  simp_all

theorem root_step_physical_mass {N k r : ℕ} {p : Fin (k + 1) → ℝ}
    (hp : p ∈ S_n (k + 1)) (hs : 2 * (k + 1) ≤ N)
    (hcount : N = 2 * ((k + 1) + r)) :
    (∫ x in (-Real.pi)..Real.pi, rootStepDensity N (k + 1) p hp (by omega) hs x) =
      1 / 2 + r / N := by
  let s := rootStepDensity N _ p hp (by omega) hs
  have hi : ∀ a b, IntervalIntegrable s volume a b := by
    intro a b
    simpa  using intervalIntegrable_mul_rootStepDensity p hp (by omega) hs
      (g := fun _ => 1) continuous_const a b
  have hsym : p (Fin.last k) = -p 0 := by
    have h := hp.2.2 (0 : Fin _)
    assumption
  have hfirstpos : 0 < p 0 + Real.pi := by linarith [(hp.1 0).1]
  have hzero : rootPartitionPoint _ p (by omega) (0 : Fin _).castSucc =
      p (Fin.last k) - 2 * Real.pi := by
    rfl
  have hfirst : rootPartitionPoint _ p (by omega) (0 : Fin _).succ = p 0 := by
    rfl
  have hlast : rootPartitionPoint _ p (by omega) (Fin.last _).castSucc =
      p (Fin.last k) := by
    convert rootPartitionPoint_root p (by omega) _ using 1
    congr 1
  have hend : rootPartitionPoint _ p (by omega) (Fin.last _).succ =
      p 0 + 2 * Real.pi := by
    convert rootPartitionPoint_end p (by omega) using 1 <;> congr 1
  have hnat : N + 1 - 2 * (k + 1) = 2 * r + 1 := by omega
  have hmult (j : Fin _) (hj : j.val = 0 ∨ j.val = k + 1) :
      rootGapMultiplicity N _ hs j = (2 * r + 1) := by
    simp_all [rootGapMultiplicity]
  have hleft : (∫ x in (-Real.pi)..p 0, s x) = (2 * r + 1) / (2 * N) := by
    grind [root_step_subcell_mass]
  have hright : (∫ x in p (Fin.last k)..Real.pi, s x) =
      (2 * r + 1) / (2 * N) := by
    grind [root_step_subcell_mass]
  have hcell (j : Fin k) : (∫ x in p j.castSucc..p j.succ, s x) = 1 / N := by
    let cell : Fin (k + 2) := ⟨j.val + 1, by omega⟩
    have ha : rootPartitionPoint _ p (by omega) cell.castSucc = p j.castSucc := by
      convert rootPartitionPoint_root p (by omega) j.castSucc using 1
      congr 1
    have hb : rootPartitionPoint _ p (by omega) cell.succ = p j.succ := by
      convert rootPartitionPoint_root p (by omega) j.succ using 1
      congr 1
    grind [rootGapMultiplicity, root_step_full_cell_mass]
  have hmiddle : (∫ x in p 0..p (Fin.last k), s x) = k / N := by
    rw [← sum_fin_step_integrals_adjacent k p hi]
    simp_rw [hcell]
    simp
    ring
  have hsplit : (∫ x in (-Real.pi)..Real.pi, s x) =
      (∫ x in (-Real.pi)..p 0, s x) + (∫ x in p 0..p (Fin.last k), s x) +
        (∫ x in p (Fin.last k)..Real.pi, s x) := by
    grind [integral_add_adjacent_intervals]
  have hcountc : N = 2 * (k + 1 + (r : ℝ)) := by exact_mod_cast hcount
  grind 

theorem integral_Rsech {lam : ℝ} (hlam : 0 < lam) :
    (∫ α in (-Real.pi)..Real.pi, Rsech lam α) = Real.pi := by
  have heq  :=
    funext (Rsech_eq_trigSeries hlam)
  grind [cosCoeff_trigSeries_zero, summable_secCoeff, summable_zero, cosCoeff_zero]

theorem integral_rho_mass {Δ : ℝ} (hΔ : Δ < -1) :
    (∫ x in (-Real.pi)..Real.pi, rho Δ x) = 1 / 2 := by
  have hlam := lamOf_pos hΔ
  rw [integral_Icc_comp_kMap hlam]
  have heq : (fun α => Xi (lamOf Δ) α * rho Δ (kMap (lamOf Δ) α)) =
      fun α => (2 * Real.pi)⁻¹ * Rsech (lamOf Δ) α := by
    funext α
    have h := Rtrans_rho hΔ α
    rw [Rtrans_eq hΔ] at h
    field_simp
    linarith
  rw [heq, intervalIntegral.integral_const_mul, integral_Rsech hlam]
  field_simp

end PottsDiscontinuity.Bethe
