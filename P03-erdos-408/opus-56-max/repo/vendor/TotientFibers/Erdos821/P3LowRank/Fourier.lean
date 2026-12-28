module

public import Erdos821.P3Clean.TiltedIdealKernel
public import Erdos821.Blueprint.Graph
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.RingTheory.SimpleRing.Principal

/-! A birth event is an average of products of local modulus-at-most-one multipliers.

Each block keeps a pivot; every other address of the block carries an additive character
of `Fin Q`, and the pivot carries the opposite total frequency.  The performed indicator
multiplies each local phase.  Distinct blocks use independent frequency families. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Lowrank

open Erdos821.Blueprint.Graph

section
variable (t : ℝ)

theorem phase_eq_exp :
    phase t = Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
  unfold phase
  push_cast
  ring_nf

theorem norm_phase : ‖phase t‖ = 1 := by
  rw [phase_eq_exp, Complex.norm_exp_ofReal_mul_I]

end

theorem phase_zero : phase 0 = 1 := by
  simp [phase]

theorem phase_sum {ι } (S) (f : ι → ℝ) :
    phase (∑ i ∈ S, f i) = ∏ i ∈ S, phase (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, Erdos821.P3Clean.phase_add, ih]

theorem phase_nat_mul (k : ℕ) (t : ℝ) : phase (k * t) = phase t ^ k := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem phase_int (k : ℤ) : phase k = 1 := by
  unfold phase
  rw [Complex.exp_eq_one_iff]
  exact ⟨k, by push_cast; ring⟩

theorem phase_eq_one_imp (t) (h : phase t = 1) : ∃ k : ℤ, t = k := by
  unfold phase at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have h2 : 2 * Real.pi * Complex.I ≠ 0 := by
    simp
  have : (t : ℂ) = k := by
    grind
  exact_mod_cast this

/-- Orthogonality of the additive characters of `Fin Q`. -/
theorem sum_phase (Q) (hQ : 0 < Q) (d : ℤ) :
    ∑ x : Fin Q, phase (((x : ℕ) : ℝ) * ((d : ℝ) / Q)) = if (Q : ℤ) ∣ d then (Q : ℂ) else 0 := by
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  simp_rw [phase_nat_mul]
  rw [Fin.sum_univ_eq_sum_range (fun x => phase ((d : ℝ) / Q) ^ x) Q]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    have : ((Q * k : ℤ) : ℝ) / Q = (k : ℝ) := by
      push_cast
      field_simp
    rw [this, phase_int]
    simp
  · have hz : phase ((d : ℝ) / Q) ≠ 1 := by
      intro h
      obtain ⟨k, hk⟩ := phase_eq_one_imp _ h
      apply hd
      refine ⟨k, ?_⟩
      have : (d : ℝ) = Q * k := by
        grind
      exact_mod_cast this
    rw [geom_sum_eq hz, ← phase_nat_mul]
    grind [phase_int]

theorem dvd_sub_iff_eq (Q x y : ℕ) (hx : x < Q) (hy : y < Q) :
    (Q : ℤ) ∣ x - y ↔ x = y := by
  constructor
  · intro h
    have h0 := Int.eq_zero_of_abs_lt_dvd h (by grind)
    omega
  · intro h
    subst h
    simp

/-- The averaged-product representation of a birth event. -/
def Represents {a } (π) (Q) (Ξ : Type) [Fintype Ξ]
    (m : Ξ → Fin a → Prop → ℕ → ℂ)  :=
  (∀ ξ j p v, ‖m ξ j p v‖ ≤ 1) ∧ 0 < Fintype.card Ξ ∧
  ∀ perf value, (∀ j, value j < Q) →
    (if birthEvent perf value π then 1 else 0) =
      (Fintype.card Ξ : ℂ)⁻¹ * ∑ ξ, ∏ j ∈ π.biUnion id, m ξ j (j ∈ perf) (value j)

theorem prod_ite_mem_univ {α M } [Fintype α] [CommMonoid M] (s)
    [∀ k, Decidable (k ∈ s)] (f : α → M) :
    ∏ k, (if k ∈ s then f k else 1) = ∏ k ∈ s, f k := by
  simp

/-- A performed-address gate, kept opaque so decidability instances never need to agree. -/
def gate (P : Prop) (z : ℂ)  := if P then z else 0

section
variable {P : Prop}

theorem gate_pos (h : P) (z) : gate P z = z := ite_eq_left h

theorem gate_neg (h : ¬ P) (z) : gate P z = 0 := ite_eq_right h

end

theorem norm_gate_le (P) {z } (hz : ‖z‖ ≤ 1) : ‖gate P z‖ ≤ 1 := by
  by_cases h : P
  · rwa [gate_pos h]
  · rw [gate_neg h, norm_zero]
    exact zero_le_one

theorem exists_represents {a } (Q) (hQ : 0 < Q) (π)
    (hπ : BirthCollection π) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (m : Ξ → Fin a → Prop → ℕ → ℂ), Represents π Q Ξ m := by
  induction π using Finset.induction_on with
  | empty =>
      refine ⟨Unit, inferInstance, fun _ _ _ _ => 1, ?_, ?_, ?_⟩
      · intros
        simp
      · simp
      · intro perf value _
        simp [birthEvent]
  | @insert B π hB ih =>
      have hπ' : BirthCollection π :=
        ⟨fun B' hB' => hπ.1 B' (Finset.mem_insert_of_mem hB'),
          hπ.2.mono (Finset.coe_subset.mpr (Finset.subset_insert B π))⟩
      have hBcard := hπ.1 B (Finset.mem_insert_self B π)
      have hdisj : ∀ B' ∈ π, Disjoint B B' := fun B' hB' =>
        hπ.2 (Finset.mem_coe.mpr (Finset.mem_insert_self B π))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hB')) (fun h => hB (h ▸ hB'))
      have hdU : Disjoint B (π.biUnion id) := (Finset.disjoint_biUnion_right _ _ _).mpr hdisj
      obtain ⟨Ξ, hΞ, m', hm', hcard', hrep'⟩ := ih hπ'
      obtain ⟨mB, hmB, hrepB⟩ := show ∃ m : (Fin a → Fin Q) → Fin a → Prop → ℕ → ℂ, (∀ ξ j p v, ‖m ξ j p v‖ ≤ 1) ∧ ∀ (perf : Finset (Fin a)) (value : Fin a → ℕ), (∀ j, value j < Q) → (if B ⊆ perf ∧ ∀ i ∈ B, ∀ j ∈ B, value i = value j then (1 : ℂ) else 0) = ((Q : ℂ) ^ a)⁻¹ * ∑ ξ : Fin a → Fin Q, ∏ j ∈ B, m ξ j (j ∈ perf) (value j) by
          have hB : B.Nonempty := (Finset.card_pos.mp (by omega))
          obtain ⟨p, hp⟩ := hB
          let cf : (Fin a → Fin Q) → Fin a → ℤ := fun ξ j =>
            if j = p then - ∑ k ∈ B.erase p, ((ξ k : ℕ) : ℤ) else ((ξ j : ℕ) : ℤ)
          refine ⟨fun ξ j P v => gate P (phase ((cf ξ j : ℝ) * v / Q)), ?_, ?_⟩
          · grind [norm_gate_le, norm_phase]
          intro perf value hv
          dsimp only
          have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
          by_cases hsub : B ⊆ perf
          · let D : Fin a → ℝ := fun k => (value k - value p : ℤ) / Q
            have hiff : (B ⊆ perf ∧ ∀ i ∈ B, ∀ j ∈ B, value i = value j) ↔
                ∀ k, k ∈ B.erase p → value k = value p := by
              grind
            simp only [show ∀ ξ : Fin a → Fin Q, ∏ j ∈ B, gate (j ∈ perf) (phase ((cf ξ j : ℝ) * (value j : ℝ) / Q)) = ∏ k, if k ∈ B.erase p then phase (((ξ k : ℕ) : ℝ) * D k) else 1 by
                intro ξ
                rw [Finset.prod_congr rfl (fun j hj => gate_pos (hsub hj) _), prod_ite_mem_univ,
                  ← phase_sum, ← phase_sum]
                congr 1
                rw [← Finset.add_sum_erase B _ hp]
                have hcf : ∀ k ∈ B.erase p, cf ξ k = ((ξ k : ℕ) : ℝ) := by
                  intro k hk
                  simp only [cf, ite_eq_right (Finset.ne_of_mem_erase hk)]
                  push_cast
                  rfl
                rw [show ∑ x ∈ B.erase p, (cf ξ x : ℤ) * (value x : ℕ) / (Q : ℝ) = ∑ x ∈ B.erase p, ((ξ x : ℕ) : ℝ) * ((value x : ℕ) : ℝ) / (Q : ℝ) from Finset.sum_congr rfl (fun k hk => by grind), show (cf ξ p : ℤ) = - ∑ k ∈ B.erase p, ((ξ k : ℕ) : ℝ) by
                    simp only [cf, ite_eq_left rfl]
                    push_cast
                    rfl]
                simp only [D]
                push_cast
                rw [neg_mul, neg_div, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib,
                  ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                grind]
            rw [← Fintype.prod_sum (fun (k : Fin a) (x : Fin Q) =>
              if k ∈ B.erase p then phase (x * D k) else 1)]
            simp only [show ∀ k : Fin a, ∑ x : Fin Q, (if k ∈ B.erase p then phase ((x : ℕ) * D k) else 1) = (Q : ℂ) * if k ∈ B.erase p → value k = value p then 1 else 0 by
                intro k
                by_cases hkB : k ∈ B.erase p
                · simp only [ite_eq_left hkB, D]
                  rw [sum_phase Q hQ]
                  by_cases he : value k = value p
                  · grind [dvd_sub_iff_eq]
                  grind [dvd_sub_iff_eq]
                · simp [hkB]]
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Finset.prod_boole, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero a hQ'), one_mul]
            grind
          · obtain ⟨j, hjB, hjp⟩ := Finset.not_subset.mp hsub
            rw [ite_eq_right (fun h => hsub h.1)]
            simp only [show ∀ ξ : Fin a → Fin Q, ∏ j ∈ B, gate (j ∈ perf) (phase (cf ξ j * value j / Q)) = 0 from fun ξ => Finset.prod_eq_zero hjB (gate_neg hjp _), Finset.sum_const_zero, mul_zero]
      refine ⟨(Fin a → Fin Q) × Ξ, inferInstance,
        fun ξ j P v => if j ∈ B then mB ξ.1 j P v else m' ξ.2 j P v, ?_, ?_, ?_⟩
      · grind
      · rw [Fintype.card_prod]
        exact Nat.mul_pos (by simp [hQ]) hcard'
      · intro perf value hv
        have hev : birthEvent perf value (insert B π) ↔
            (B ⊆ perf ∧ ∀ i ∈ B, ∀ j ∈ B, value i = value j) ∧ birthEvent perf value π := by
          simp only [birthEvent, Finset.forall_mem_insert]
        rw [show (if birthEvent perf value (insert B π) then 1 else 0) = (if B ⊆ perf ∧ ∀ i ∈ B, ∀ j ∈ B, value i = value j then 1 else 0) * if birthEvent perf value π then (1 : ℂ) else 0 by grind, hrepB perf value hv, hrep' perf value hv]
        have hsplit : ∀ ξ : (Fin a → Fin Q) × Ξ,
            ∏ j ∈ B ∪ π.biUnion id,
              (if j ∈ B then mB ξ.1 j (j ∈ perf) (value j) else m' ξ.2 j (j ∈ perf) (value j)) =
            (∏ j ∈ B, mB ξ.1 j (j ∈ perf) (value j)) *
              ∏ j ∈ π.biUnion id, m' ξ.2 j (j ∈ perf) (value j) := by
          intro ξ
          rw [Finset.prod_union hdU]
          congr 1
          · exact Finset.prod_congr rfl fun j hj => ite_eq_left hj
          · exact Finset.prod_congr rfl fun j hj =>
              ite_eq_right (Finset.disjoint_right.mp hdU hj)
        rw [Finset.biUnion_insert, id_eq]
        simp only [hsplit]
        rw [Fintype.sum_prod_type]
        dsimp only
        rw [← Finset.sum_mul_sum, Fintype.card_prod, Fintype.card_fun]
        simp only [Fintype.card_fin]
        grind
