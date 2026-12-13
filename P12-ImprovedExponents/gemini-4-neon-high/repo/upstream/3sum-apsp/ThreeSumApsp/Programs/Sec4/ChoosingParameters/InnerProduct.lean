module

public import ThreeSumApsp.Programs.Sec4.ChoosingParameters.Contracts

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec Finset

def ipAtBody : Stmt :=
  .set 6 (k 0) ;; .set 7 (k 0) ;; .set 8 (v 4 +' v 0 *' v 3) ;; .set 9 (v 5 +' v 1) ;;
  .while (v 6 <' v 3) (.set 7 (v 7 +' M (v 8 +' v 6) *' M (v 9 +' v 6 *' v 2)) ;; .set 6 (v 6 +' k 1)) ;;
  .set 0 (v 7)

section
variable {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (I J : Fin N)

def ipPart (s : ℕ) : ℤ := ∑ i ∈ range s, if h : i < D₀ then X I ⟨i, h⟩ * Y ⟨i, h⟩ J else 0

theorem ipPart_full : ipPart X Y I J D₀ = (X * Y) I J := by
  rw [Matrix.mul_apply, ipPart, Finset.sum_range]; exact Finset.sum_congr rfl fun i _ => by simp

theorem ipPart_succ {s : ℕ} (hs : s < D₀) : ipPart X Y I J (s + 1) = ipPart X Y I J s + X I ⟨s, hs⟩ * Y ⟨s, hs⟩ J := by
  rw [ipPart, Finset.sum_range_succ, dif_pos hs]; rfl

variable {X Y}

theorem abs_mul_entry_le {U : ℤ} (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U) (s : Fin D₀) :
    |X I s * Y s J| ≤ U * U :=
  (abs_mul _ _).trans_le (mul_le_mul (hX _ _) (hY _ _) (abs_nonneg _) ((abs_nonneg _).trans (hX I s)))

theorem abs_ipPart_le {U : ℤ} (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U) :
    ∀ s ≤ D₀, |ipPart X Y I J s| ≤ s * (U * U)
  | 0, _ => by simp [ipPart]
  | s + 1, hs => by
    rw [ipPart_succ X Y I J hs]
    have := abs_ipPart_le hX hY s (by omega); have := abs_mul_entry_le I J hX hY ⟨s, hs⟩
    refine (abs_add_le _ _).trans ?_; push_cast; linarith

end

theorem ipAt_meets {lim : Limits} {P : Program} (hP : P[Proc.ipAt]? = some ipAtBody) (hstd : Std lim) :
    IpAtSpec lim P := by
  intro N D₀ aX aY X Y U μ I J hD hmX hmY hX hY sX sY hU d _
  refine ⟨ipAtBody, hP, ?_⟩
  have hw := hstd.space_le; have h100 := hstd.const_le
  have hrow : (I : ℕ) * D₀ + D₀ ≤ N * D₀ := Nat.mul_add_le_mul I.isLt le_rfl
  have hcol : (J : ℕ) < N := J.isLt; have hN : N ≤ D₀ * N := Nat.le_mul_of_pos_left _ hD
  have hU0 : 0 ≤ U * U := (abs_nonneg _).trans (abs_mul_entry_le I J hX hY ⟨0, hD⟩)
  have hfits : ∀ s ≤ D₀, |ipPart X Y I J s| ≤ lim.word := fun s hs =>
    (abs_ipPart_le I J hX hY s hs).trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hU0).trans hU)
  have hprod : ∀ s : Fin D₀, |X I s * Y s J| ≤ lim.word := fun s =>
    (abs_mul_entry_le I J hX hY s).trans ((le_mul_of_one_le_left hU0 (by exact_mod_cast hD)).trans hU)
  unfold ipAtBody tIpAt; light_set 0; light_set 0; light_set (aX + (I : ℕ) * D₀ : ℕ); light_set (aY + (J : ℕ) : ℕ)
  refine Ends.next _ (Ends.whileBlock (fun s σ => σ = ⟨frame [(I : ℕ), (J : ℕ), N, D₀, aX, aY, s,
      ipPart X Y I J s, ((aX + (I : ℕ) * D₀ : ℕ) : ℤ), ((aY + (J : ℕ) : ℕ) : ℤ)], μ⟩) D₀ (by simp [ipPart])
    (fun s _ hs hσ => by
      subst hσ; have hcell : s * N + N ≤ D₀ * N := Nat.mul_add_le_mul hs le_rfl
      have hx : μ (aX + (I : ℕ) * D₀ + s) = X I ⟨s, hs⟩ := hmX I ⟨s, hs⟩
      have hy : μ (aY + (J : ℕ) + s * N) = Y ⟨s, hs⟩ J := by rw [← hmY ⟨s, hs⟩ J]; congr 1; change _ = aY + s * N + (J : ℕ); omega
      have haddrX : ((aX : ℤ) + (I : ℕ) * D₀ + s).toNat = aX + (I : ℕ) * D₀ + s := by rw [← Int.toNat_natCast (aX + (I : ℕ) * D₀ + s)]; push_cast; rfl
      have haddrY : ((aY : ℤ) + (J : ℕ) + s * N).toNat = aY + (J : ℕ) + s * N := by rw [← Int.toNat_natCast (aY + (J : ℕ) + s * N)]; push_cast; rfl
      have hsum := abs_le.1 (hfits (s + 1) hs); have hxy := abs_le.1 (hprod ⟨s, hs⟩)
      rw [ipPart_succ X Y I J hs] at hsum ⊢
      generalize ipPart X Y I J s = S at hsum ⊢; generalize X I ⟨s, hs⟩ = x at hx hsum hxy ⊢; generalize Y ⟨s, hs⟩ J = y at hy hsum hxy ⊢
      exact ⟨by light_side, by simp; omega, by light_side [haddrX, haddrY, hx, hy], by simp [update_frame_setLocal, haddrX, haddrY, hx, hy]⟩)
    (fun _ hσ => by subst hσ; exact ⟨by light_side, by simp, Ends.setTo (ipPart X Y I J D₀) ⟨ipPart_full X Y I J, rfl⟩⟩)
    (hT := le_rfl))

end Light.Sec4
