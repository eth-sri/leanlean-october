module

public import ThreeSumApsp.Programs.Tasks
public import ThreeSumApsp.Spec.Sec3.Theorem17.Instances

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

def bit (b : Bool) : ℤ := if b then 1 else 0

theorem flag_eq_bit (b : Bool) : flag (b = true) = bit b := by
  cases b <;> simp [bit, flag_of_not, flag_of]

structure Weights (lim : Limits) (μ : ℕ → ℤ) (ab bc ac n U : ℕ) (AB BC AC : List ℤ) : Prop where
  hw : (lim.space : ℤ) ≤ lim.word
  hU : 3 * (U : ℤ) + 1 ≤ lim.word
  arrAB : ArrayAt μ ab AB (n * n) U lim.space
  arrBC : ArrayAt μ bc BC (n * n) U lim.space
  arrAC : ArrayAt μ ac AC (n * n) U lim.space

def scanRound : Stmt :=
  .ite (v 10 +' M (v 11 +' v 8) +' M (v 12 +' v 8) =' k 0) (.set 9 (k 1)) .skip ;; .set 8 (v 8 +' k 1)

def scanBody : Stmt :=
  .set 9 (k 0) ;; .set 10 (M (v 0 +' v 4 *' v 3 +' v 5)) ;;
  .set 11 (v 1 +' v 5 *' v 3 +' v 6) ;; .set 12 (v 2 +' v 4 *' v 3 +' v 6) ;;
  .set 8 (k 0) ;; .while (v 8 <' v 7) scanRound ;; .set 0 (v 9)

def tScan (len : ℕ) : ℕ := 24 * len + 35

theorem scan_meets {p : ℕ} {μ : ℕ → ℤ} {ab bc ac n a b c0 len U : ℕ} {AB BC AC : List ℤ}
    (hP : P[p]? = some scanBody) (C : Weights lim μ ab bc ac n U AB BC AC) (ha : a < n) (hb : b < n)
    (hc : c0 + len ≤ n) :
    Meets lim P p d [ab, bc, ac, n, a, b, c0, len] μ (tScan len) fun r μ' =>
      r = flag (scanHit n AB BC AC a b c0 len = true) ∧ μ' = μ := by
  refine .of_body hP ?_
  light_facts C C.arrAB C.arrBC C.arrAC
  have iab : a * n + b < n * n := Nat.mul_add_lt_mul ha hb
  have ibc : b * n + (c0 + len) ≤ n * n := Nat.mul_add_le_mul hb hc
  have iac : a * n + (c0 + len) ≤ n * n := Nat.mul_add_le_mul ha hc
  obtain ⟨wab, hwab⟩ : ∃ z, z = AB.getD (a * n + b) 0 := ⟨_, rfl⟩
  obtain ⟨rowB, hrowB⟩ : ∃ r, r = bc + b * n + c0 := ⟨_, rfl⟩
  obtain ⟨rowA, hrowA⟩ : ∃ r, r = ac + a * n + c0 := ⟨_, rfl⟩
  have hreadAB : μ (ab + (a * n + b)) = wab := (C.arrAB.read iab).trans hwab.symm
  have haddrAB : ((ab : ℤ) + (a : ℤ) * (n : ℤ) + (b : ℤ)).toNat = ab + (a * n + b) := by
    rw [show (ab : ℤ) + (a : ℤ) * (n : ℤ) + (b : ℤ) = ((ab + (a * n + b) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have leAB := abs_le.1 (hwab ▸ AbsLe.abs_getD_le (Int.natCast_nonneg U) C.arrAB.bound _)
  unfold scanBody tScan
  light_set (0 : ℕ); light_set wab using haddrAB, hreadAB; light_set rowB; light_set rowA; light_set (0 : ℕ)
  exact Ends.next _ (Ends.whileBlock (fun c σ => σ = ⟨frame [ab, bc, ac, n, a, b, c0, len, c,
      bit (scanHit n AB BC AC a b c0 c), wab, rowB, rowA], μ⟩) len (by simp [scanHit, bit])
    (fun c _ hcl hσ => by
      subst hσ
      have hreadBC : μ (rowB + c) = BC.getD (b * n + c0 + c) 0 := by rw [← C.arrBC.read (by omega), hrowB, Nat.add_assoc bc, Nat.add_assoc bc]
      have hreadAC : μ (rowA + c) = AC.getD (a * n + c0 + c) 0 := by rw [← C.arrAC.read (by omega), hrowA, Nat.add_assoc ac, Nat.add_assoc ac]
      have leBC := abs_le.1 (AbsLe.abs_getD_le (Int.natCast_nonneg U) C.arrBC.bound (b * n + c0 + c))
      have leAC := abs_le.1 (AbsLe.abs_getD_le (Int.natCast_nonneg U) C.arrAC.bound (a * n + c0 + c))
      have hB : rowB + c < lim.space := by omega
      have hA : rowA + c < lim.space := by omega
      refine ⟨by light_side, by light_side, ?_⟩
      rw [show scanHit n AB BC AC a b c0 (c + 1) = (scanHit n AB BC AC a b c0 c || decide (wab + BC.getD (b * n + c0 + c) 0 + AC.getD (a * n + c0 + c) 0 = 0)) by simp [scanHit, List.range_succ, List.any_append, hwab]]
      generalize BC.getD (b * n + c0 + c) 0 = wbc at *; generalize AC.getD (a * n + c0 + c) 0 = wac at *
      by_cases hz : wab + wbc + wac = 0 <;>
        exact ⟨by simp [scanRound, Limits.Addr, abs_le, update_frame_setLocal, hreadBC, hreadAC, hz]; omega,
          by simp [scanRound, update_frame_setLocal, hreadBC, hreadAC, hz, bit]⟩)
    (fun _ hσ => by subst hσ; exact ⟨by light_side, by light_side, Ends.setTo (bit (scanHit n AB BC AC a b c0 len)) ⟨(flag_eq_bit _).symm, rfl⟩ (hT := by simp [scanRound]; omega)⟩) le_rfl)
    (by simp [scanRound]; omega)

end Light.Sec3
