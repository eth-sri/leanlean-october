module

public import Erdos821.S34.MajorCharacter
public import Erdos821.S34.DyadicMultiplier
public import Erdos821.S34.TupleBilinear

@[expose] public noncomputable section

namespace Erdos821.S34Core

open Blueprint.Analytic

def comparisonScalar (G) (a b)
    (Q) (h ξ θ ζ : ℝ) (X) (Y)  :=
  expect G a (fun D => expect G b (fun E =>
    cellKernel G a Q h ξ (product G a D) (product G a X) *
    cellKernel G b Q h ξ (product G b E) (product G b Y) * tuplePhase G a b θ ζ D E))

theorem major_retained_comparison (hfourier : RationalFourierTask) (hind : PrimitiveInductionTask)
    (G) (a b) (Q r : ℕ) (u : ℤ)
    (h ξ U V S θ β ζ ε : ℝ) (hr : 1 ≤ r) (hrQ : r ≤ Q)
    (hh : 0 < h) (hh2 : h ≤ Real.log 2) (hξ : 0 < ξ)
    (hU : 0 < U) (hV : 0 < V) (hS : 0 ≤ S)
    (hθ : θ = (u : ℝ) / r + β) (hβ : |β| * (U * V) ≤ 2 * S)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (X) (Y)
    (hX : U ≤ product G a X ∧ product G a X ≤ 2 * U)
    (hY : V ≤ product G b Y ∧ product G b Y ≤ 2 * V)
    (hcopA : ∀ D : Tuple G a, Nat.Coprime (product G a D) r)
    (hcopB : ∀ E : Tuple G b, Nat.Coprime (product G b E) r)
    (hrepA : ∀ χ ∈ primitiveCharacters Q,
      ‖cellApply G a Q h ξ (fun D => charValue χ (product G a D)) X - charValue χ (product G a X)‖ ≤ ε)
    (hrepB : ∀ χ ∈ primitiveCharacters Q,
      ‖cellApply G b Q h ξ (fun E => charValue χ (product G b E)) Y - charValue χ (product G b Y)‖ ≤ ε) :
    ‖tuplePhase G a b θ ζ X Y - comparisonScalar G a b Q h ξ θ ζ X Y‖ ≤
      Q ^ 4 * (2 * h * (|ζ| + 64 * Real.pi * S)) + 3 * ε * Real.sqrt r.totient := by
  let rational := fun D : Tuple G a => fun E : Tuple G b =>
    e ((u : ℝ) * (product G a D * product G b E) / r)
  let M := fun D : Tuple G a => fun E : Tuple G b =>
    logMultiplier ζ β (Real.log (product G a D * product G b E))
  let I := expect G a (fun D => expect G b (fun E =>
    cellKernel G a Q h ξ (product G a D) (product G a X) *
    cellKernel G b Q h ξ (product G b E) (product G b Y) * rational D E))
  have hsplit (D : Tuple G a) (E : Tuple G b) : tuplePhase G a b θ ζ D E = M D E * rational D E := by
    have hD : (0 : ℝ) < product G a D := by exact_mod_cast tuple_product_pos G a D
    have hE : (0 : ℝ) < product G b E := by exact_mod_cast tuple_product_pos G b E
    simpa only [tuplePhase, M, rational, mul_assoc] using
      by
          unfold Blueprint.Analytic.mellin e logMultiplier unitPhase
          rw [Real.exp_log (mul_pos hD hE), ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          rw [hθ]
          push_cast
          ring
  have hfreeze : ‖comparisonScalar G a b Q h ξ θ ζ X Y - M X Y * I‖ ≤
      Q ^ 4 * (2 * h * (|ζ| + 64 * Real.pi * S)) := by
    rw [show comparisonScalar G a b Q h ξ θ ζ X Y - M X Y * I = expect G a (fun D => expect G b (fun E => cellKernel G a Q h ξ (product G a D) (product G a X) * cellKernel G b Q h ξ (product G b E) (product G b Y) * (M D E - M X Y) * rational D E)) by
        simp only [comparisonScalar, I, expect, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro D _
        rw [← Finset.sum_sub_distrib]
        grind]
    convert kernel_multiplier_freeze (tupleWeight G a) (tupleWeight G b) (Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) a) (Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) b)
          (fun D => cellKernel G a Q h ξ (product G a D) (product G a X))
          (fun E => cellKernel G b Q h ξ (product G b E) (product G b Y))
          (fun D E => logMultiplier ζ β (Real.log (product G a D * product G b E)))
          (fun D E => e (u * (product G a D * product G b E) / r))
          (logMultiplier ζ β (Real.log (product G a X * product G b Y)))
          (2 * h * (|ζ| + 64 * Real.pi * S)) (Q ^ 2) (Q ^ 2)
          (by positivity) (sq_nonneg _)
          (kernel_l1_bound G a Q h ξ hξ _) (kernel_l1_bound G b Q h ξ hξ _)
          (fun D E => (norm_e _).le)
          (fun D E hK hH => by
              have hD := kernel_dyadic_localization G a Q h ξ U hh hh2 _ _
                (tuple_product_pos G a D) (tuple_product_pos G a X) hX.1 hX.2 hK
              have hE := kernel_dyadic_localization G b Q h ξ V hh hh2 _ _
                (tuple_product_pos G b E) (tuple_product_pos G b Y) hY.1 hY.2 hH
              have ppos (k : Fin G.size → ℕ) (z : Tuple G k) : (0 : ℝ) < product G k z := by
                exact_mod_cast tuple_product_pos G k z
              have ht := logMultiplier_difference ζ β _ _ (Real.log (16 * (U * V))) (Real.log_le_log (mul_pos (ppos a X) (ppos b Y)) (by nlinarith)) (Real.log_le_log (mul_pos (ppos a D) (ppos b E)) (by nlinarith))
              have he := mul_le_mul (show |ζ| + 2 * Real.pi * |β| * Real.exp (Real.log (16 * (U * V))) ≤ |ζ| + 64 * Real.pi * S by
                  rw [Real.exp_log (by positivity)]
                  have ht := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 32 * Real.pi)
                  nlinarith) (show |Real.log (product G a D * product G b E) - Real.log (product G a X * product G b Y)| ≤ 2 * h by
                  rw [Real.log_mul (ppos a D).ne' (ppos b E).ne', Real.log_mul (ppos a X).ne' (ppos b Y).ne']
                  have hlA := (kernel_log_localization G a Q h ξ hh _ _ hK).le
                  have hlB := (kernel_log_localization G b Q h ξ hh _ _ hH).le
                  grind) (abs_nonneg _) (by positivity : 0 ≤ |ζ| + 64 * Real.pi * S)
              linarith) using 1
    · simp only [expect, Finset.mul_sum]
      grind
    · ring
  have hrepro : ‖I - rational X Y‖ ≤ 3 * ε * Real.sqrt r.totient :=
    show ‖expect G a (fun D => expect G b (fun E => cellKernel G a Q h ξ (product G a D) (product G a X) * cellKernel G b Q h ξ (product G b E) (product G b Y) * e ((u : ℝ) * (product G a D * product G b E) / r))) - e ((u : ℝ) * (product G a X * product G b Y) / r)‖ ≤ 3 * ε * Real.sqrt (r.totient : ℝ) by
        obtain ⟨coeff, hcoeff, hexp⟩ := hfourier r u hr
        let A := fun ψ : DirichletCharacter ℂ r =>
          expect G a (fun D => cellKernel G a Q h ξ (product G a D) (product G a X) * ψ (product G a D : ZMod r))
        let B := fun ψ : DirichletCharacter ℂ r =>
          expect G b (fun E => cellKernel G b Q h ξ (product G b E) (product G b Y) * ψ (product G b E : ZMod r))
        let vA := fun ψ : DirichletCharacter ℂ r => ψ (product G a X : ZMod r)
        let vB := fun ψ : DirichletCharacter ℂ r => ψ (product G b Y : ZMod r)
        have ha (ψ : DirichletCharacter ℂ r) : ‖A ψ - vA ψ‖ ≤ ε := by
          obtain ⟨χ, hχ, hψ⟩ := hind Q r hr hrQ ψ
          have he (D : Tuple G a) : charValue χ (product G a D) = ψ (product G a D : ZMod r) := by grind
          have ht := hrepA χ hχ
          simpa only [cellApply, A, vA, he] using ht
        have hb (ψ : DirichletCharacter ℂ r) : ‖B ψ - vB ψ‖ ≤ ε := by
          obtain ⟨χ, hχ, hψ⟩ := hind Q r hr hrQ ψ
          have he (E : Tuple G b) : charValue χ (product G b E) = ψ (product G b E : ZMod r) := by grind
          have ht := hrepB χ hχ
          simpa only [cellApply, B, vB, he] using ht
        have hphase (D : Tuple G a) (E : Tuple G b) :
            e ((u : ℝ) * (product G a D * product G b E) / r) =
              ∑ ψ, coeff ψ * ψ (product G a D : ZMod r) * ψ (product G b E : ZMod r) := by
          have ht := hexp (product G a D * product G b E) ((hcopA D).mul_left (hcopB E))
          simpa only [Nat.cast_mul, map_mul, mul_assoc] using ht
        rw [show expect G a (fun D => expect G b (fun E => cellKernel G a Q h ξ (product G a D) (product G a X) * cellKernel G b Q h ξ (product G b E) (product G b Y) * e ((u : ℝ) * (product G a D * product G b E) / r))) = ∑ ψ, coeff ψ * A ψ * B ψ by
            simp only [hphase, expect, Finset.mul_sum]
            simpa only [A, B, expect, Finset.mul_sum, mul_assoc] using by
                simp only [Finset.mul_sum, Finset.sum_mul]
                rw [sum_triple_reorder]
                apply Finset.sum_congr rfl
                intro c _
                rw [Finset.sum_comm]
                grind, hphase X Y]
        exact (finite_character_reproduction_error coeff vA vB A B ε hε hε1
          (fun ψ => ψ.norm_le_one _) (fun ψ => ψ.norm_le_one _) ha hb).trans
            (mul_le_mul_of_nonneg_left hcoeff (by positivity))
  rw [show tuplePhase G a b θ ζ X Y - comparisonScalar G a b Q h ξ θ ζ X Y = M X Y * (rational X Y - I) - (comparisonScalar G a b Q h ξ θ ζ X Y - M X Y * I) by grind]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ = _ := by
      rw [norm_mul, norm_logMultiplier _ _ _, one_mul, norm_sub_rev]
    _ ≤ _ := by linarith
