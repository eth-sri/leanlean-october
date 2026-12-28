module

public import Erdos821.S2.MemoryIndices

/-! The inserted memory damping parameter cancels over every valid history. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def pendingZeroCount {M } (s : P.MemoryState M)  :=
  ∑ g : P.BigGroup, (zeroMemoryIndices (s.2.2 g)).card

theorem edgeChoiceCoefficient_rho_factor (A : Model F P J m) (n)
    (rho theta) (i) (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) :
    edgeChoiceCoefficient A n rho theta i s t c =
      (rho ^ (pendingZeroCount s + pendingZeroCount t) : ℝ) *
        edgeChoiceCoefficient A n 1 theta i s t c := by
  dsimp only [edgeChoiceCoefficient]
  rw [show rawEdgeWeight A n rho (A.pattern c.2.2.1) c.2.2.2.1 (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 = rho ^ (pendingZeroCount (permuteActive c.1 s) + pendingZeroCount (permuteActive c.2.1 t)) * rawEdgeWeight A n 1 (A.pattern c.2.2.1) c.2.2.2.1 (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 by
      simp only [rawEdgeWeight, pendingZeroCount, one_pow, mul_one]
      ring]
  simp only [pendingZeroCount, permuteActive, Complex.ofReal_mul]
  ring

namespace MemoryHistory

variable {A : Model F P J m} {n : ℕ} (H : MemoryHistory A n)

theorem weight_rho_independent (rho theta) (hρ : rho ≠ 0) (hH : H.Valid) :
    H.Weight rho theta = H.Weight 1 theta := by
  let u (i : Fin (n + 1)) : ℂ := (rho ^ pendingZeroCount (H.before i) : ℝ)
  let v (i : Fin (n + 1)) : ℂ := (rho ^ pendingZeroCount (H.after i) : ℝ)
  let g (i : Fin (n + 1)) : ℂ := (ghostChoiceWeight F n rho i (H.ghost i) : ℝ)
  let e (i : Fin n) : ℂ := (edgeSymmetryFactor P (J + F.ell) : ℂ) *
    edgeChoiceCoefficient A n 1 theta i (H.after i.castSucc) (H.before i.succ) (H.edge i)
  have hU : u 0 = 1 := by
    simp [u, pendingZeroCount, zeroMemoryIndices_card, hH.1]
  have hV : v (Fin.last n) = 1 := by
    simp [v, pendingZeroCount, zeroMemoryIndices_card, hH.2.1]
  have hG (i : Fin (n + 1)) : u i * g i * v i = (ghostChoiceWeight F n 1 i (H.ghost i) : ℝ) := by
    have he := show rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices ((H.before i).2.2 g)).card) * ghostChoiceWeight F n rho i (H.ghost i) * rho ^ ∑ g : P.BigGroup, (zeroMemoryIndices ((H.after i).2.2 g)).card = ghostChoiceWeight F n 1 i (H.ghost i) by
        have hc := (hH.2.2.1 i).2.2
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
        simp only [ghostChoiceWeight, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro g _
        have hn := congrArg (fun Z => rho ^ Z) (by
            have he := congrArg (fun z => (zeroMemoryIndices z).card) (hc g).2
            simpa only [zeroMemoryIndices_add_card,
              zeroMemoryIndices_delete_card _ _ (hc g).1, zeroMemoryIndices_birth_card] using he.symm)
        calc
          _ = rho ^ (zeroMemoryIndices ((H.before i).2.2 g)).card * (-eta F n i / rho) ^ ((H.ghost i).1 g).card *
              (visitQ F.q n i / rho ^ 2) ^ ((zeroMemoryIndices ((H.before i).2.2 g)).card - ((H.ghost i).1 g).card) *
              (-eta F n i * P.V g.val / rho) ^ ((H.ghost i).2.1 g).val *
              rho ^ (zeroMemoryIndices ((H.after i).2.2 g)).card *
              ((((H.ghost i).2.1 g).val.factorial : ℝ)⁻¹ *
                ∏ h : Fin ((H.ghost i).2.1 g).val, tiltedMu F P n g.val ((H.ghost i).2.2 g h)) := by ring
          _ = _ := by
            rw [hn, local_rho_cancellation rho _ _ _ hρ _ _ _ (Finset.card_le_card (hc g).1)]
            ring
    dsimp only [u, v, g, pendingZeroCount]
    exact_mod_cast he
  have hE (i : Fin n) :
      (edgeSymmetryFactor P (J + F.ell) : ℂ) *
        edgeChoiceCoefficient A n rho theta i (H.after i.castSucc) (H.before i.succ) (H.edge i) =
      v i.castSucc * e i * u i.succ := by
    rw [edgeChoiceCoefficient_rho_factor]
    dsimp only [u, v, e]
    simp only [pow_add, Complex.ofReal_mul]
    ring
  unfold Weight
  simp_rw [hE]
  rw [mul_assoc, show (∏ i, g i) * ∏ i : Fin n, v i.castSucc * e i * u i.succ = (∏ i, u i * g i * v i) * ∏ i, e i by
      have hU : ∏ i, u i = ∏ i : Fin n, u i.succ := by
        rw [Fin.prod_univ_succ, hU, one_mul]
      have hV : ∏ i, v i = ∏ i : Fin n, v i.castSucc := by
        rw [Fin.prod_univ_castSucc, hV, mul_one]
      simp only [Finset.prod_mul_distrib]
      grind]
  grind
