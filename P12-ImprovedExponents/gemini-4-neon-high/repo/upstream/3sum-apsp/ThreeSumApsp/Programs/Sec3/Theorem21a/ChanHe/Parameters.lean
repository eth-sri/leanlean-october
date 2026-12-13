module

public import ThreeSumApsp.Lang.Lib.Sqrt
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.HostContracts

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

def paramsBody (pLog2 pClog2 pSqrt : ℕ) : Stmt :=
  .call pLog2 [v 1 +' v 1] 3 ;; .set 4 (v 3 +' k 1) ;;
  .call pSqrt [v 0] 5 ;; .set 6 (k 5 *' v 4 *' (v 5 +' k 1) +' k 1) ;;
  .call pLog2 [v 6] 7 ;; .set 8 (v 6 *' (k 2 *' v 7 +' k 4)) ;;
  .call pLog2 [v 0] 9 ;; .call pClog2 [v 9 +' k 2] 10 ;; .set 11 (k 3 *' v 10 -' k 2) ;;
  .store (v 2) (v 4) ;; .store (v 2 +' k 1) (v 8) ;; .store (v 2 +' k 2) (v 11)

theorem params_spec {lim : Limits} {P : Program} {p pLog2 pClog2 pSqrt : ℕ}
    (hP : P[p]? = some (paramsBody pLog2 pClog2 pSqrt))
    (hL : Log2Spec lim P pLog2) (hC : Clog2Spec lim P pClog2) (hS : P[pSqrt]? = some sqrtBody) :
    ParamsSpec lim P p := by
  intro d n V out μ hout hw hword hdep
  refine Meets.of_body hP ?_
  have eΛ : (Lam V : ℤ) = Nat.log 2 (2 * V) + 1 := by simp [Lam]
  have ew : 5 * (Lam V : ℤ) * ((Nat.sqrt n : ℤ) + 1) = wPar n V := by simp [wPar]
  have em : ((wPar n V : ℤ) + 1) * (2 * (Nat.log 2 (wPar n V + 1) : ℤ) + 4) = mPar n V := by simp [mPar]
  have eh : height n = Nat.clog 2 (Nat.log 2 n + 2) := rfl
  have ef : 3 * (height n : ℤ) - 2 = fuel n := by have := height_pos n; simp only [fuel]; omega
  have h1 : 5 * Lam V ≤ wPar n V := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h2 : wPar n V + 1 ≤ mPar n V := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : 2 * Nat.log 2 (wPar n V + 1) + 4 ≤ mPar n V := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h4 : height n ≤ Nat.log 2 n + 2 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h5 := Nat.sqrt_le_self n; have h6 := Nat.log_le_self 2 n
  have h7 : mPar n V + 1 ≤ (mPar n V + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hword' : ((8 * (mPar n V + 1) + 8 * V + 4 * n + 64 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega)) hword
  push_cast at hword'
  unfold tParams paramsBody
  light_call (hL (d + 1) (2 * V) μ (by push_cast; omega)) with _ μ ⟨rfl, rfl⟩
  light_set (Lam V)
  light_call (sqrt_meets (K := n) hS μ (by push_cast; omega)) with _ μ ⟨rfl, rfl⟩
  light_set (wPar n V + 1 : ℕ) using ew
  light_call (hL (d + 1) (wPar n V + 1) μ (by push_cast; omega)) with _ μ ⟨rfl, rfl⟩
  light_set (mPar n V) using em
  light_call (hL (d + 1) n μ (by omega)) with _ μ ⟨rfl, rfl⟩
  light_call (hC (d + 1) (Nat.log 2 n + 2) μ (by push_cast; omega)) with _ μ ⟨rfl, rfl⟩
  light_set (fuel n)
  light_store out (Lam V); light_store (out + 1) (mPar n V); light_store (out + 2) (fuel n)
  exact ⟨by simp [seg_cons], fun c hc => by simp [show c ≠ out by omega, show c ≠ out + 1 by omega, show c ≠ out + 2 by omega]⟩

end Light.Sec3.ChanHe
