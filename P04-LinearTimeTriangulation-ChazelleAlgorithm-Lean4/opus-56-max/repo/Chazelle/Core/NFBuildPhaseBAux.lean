module

public import Chazelle.Auto
public import Chazelle.Core.NFBuildPhaseBSetup

/-!
# WP-C (BuildNF), RAM part 21: auxiliary facts for phase B

* the size of the list table: `offF_R_le` (`off R ≤ A + 2K`);
* congruence of the counting functions (`lstF_congr`, …);
* `twice_m_le`: the counted interval of a chain descriptor fits the word bound.
-/

namespace Chazelle.Core.BuildRam

open NFLoc

@[expose] public section

variable {n R A K W D : ℕ} {key key' w w' u v u' v' m : ℕ → ℕ}

theorem sum_ind (k R : ℕ) :
    ((List.range R).map fun r => if k = r then 1 else 0).sum = if k < R then 1 else 0 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    grind

theorem sum_cntF (key : ℕ → ℕ) (h : ∀ j, j < n → key j < R) :
    ((List.range R).map (cntF key n)).sum = n := by
  induction n with
  | zero => simp [show cntF key 0 = fun _ => 0 from funext fun r => rfl]
  | succ n ih =>
    rw [show (List.range R).map (cntF key (n + 1)) =
        (List.range R).map fun r => cntF key n r + (if key n = r then 1 else 0) by
        apply List.map_congr_left; intro r _; exact cntF_succ key n r, List.sum_map_add, auto ih, sum_ind, auto ite_eq_left]

theorem sum_cnt2F_le (u v : ℕ → ℕ) (n R : ℕ) : ((List.range R).map (cnt2F u v n)).sum ≤ 2 * n := by
  induction n with
  | zero => simp [show cnt2F u v 0 = fun _ => 0 from funext fun r => rfl]
  | succ n ih =>
    have hle : ((List.range R).map fun r => if u n = r ∨ v n = r then 1 else 0).sum ≤ 2 := by
      calc _ ≤ ((List.range R).map fun r =>
              (if u n = r then 1 else 0) + (if v n = r then 1 else 0)).sum :=
            auto List.sum_le_sum
        _ = _ := by rw [List.sum_map_add]
        _ ≤ 2 := by rw [sum_ind, sum_ind]; grind
    rw [show (List.range R).map (cnt2F u v (n + 1)) =
        (List.range R).map fun r => cnt2F u v n r + (if u n = r ∨ v n = r then 1 else 0) by
        apply List.map_congr_left; intro r _; exact cnt2F_succ u v n r, List.sum_map_add]
    omega

theorem offF_eq (cA cC : ℕ → ℕ) (R : ℕ) :
    offF cA cC R = ((List.range R).map cA).sum + ((List.range R).map cC).sum := by
  unfold offF; rw [List.sum_map_add]

/-- **The size of the list table.** -/
theorem offF_R_le (key u v : ℕ → ℕ) (h : ∀ j, j < A → key j < R) :
    offF (cntF key A) (cnt2F u v K) R ≤ A + 2 * K := by
  grind [offF_eq, sum_cnt2F_le, sum_cntF]

section
variable (h : sameBelow n key key')
include h

theorem lstF_congr (r : ℕ) :
    lstF key n r = lstF key' n r := by
  apply List.filter_congr
  grind

theorem cntF_congr :
    cntF key n = cntF key' n := by
  grind [lstF_congr, cntF]

theorem wmaxF_congr
    (hw : sameBelow n w w') : wmaxF key w n = wmaxF key' w' n := by
  funext r
  unfold wmaxF
  rw [lstF_congr h]
  congr 1
  apply List.map_congr_left
  grind [lstF]

end

section
variable (hu : sameBelow n u u') (hv : sameBelow n v v')
include hu hv

theorem lst2F_congr
    (r : ℕ) : lst2F u v n r = lst2F u' v' n r := by
  apply List.filter_congr
  grind

theorem cnt2F_congr : cnt2F u v n = cnt2F u' v' n := by
  grind [cnt2F, lst2F_congr]

end

/-- The counted interval of a chain descriptor fits the word bound. -/
theorem twice_m_le {P : Polygon} {M : Model}
    (hM : ModelDescAt m D P.sheared M) (hCW : LocChainWF P W m D) (h0 : m D = 0) :
    2 * m (D + 3) ≤ W := by
  rcases hM with ⟨-, H, C, hC, -⟩ | ⟨h1, -⟩
  · obtain ⟨-, -, -, -, h2⟩ := hCW h0 H C hC
    rw [show D + 3 = D + 1 + 2 by omega, hC.2.2.2.1]
    have := C.m_lt
    omega
  omega
