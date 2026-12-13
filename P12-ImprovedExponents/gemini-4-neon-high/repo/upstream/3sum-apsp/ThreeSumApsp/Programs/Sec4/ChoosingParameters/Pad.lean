module

public import ThreeSumApsp.Programs.Sec4.ChoosingParameters.Contracts

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

def padXBody : Stmt :=
  .for 5 (v 0) (
    .call Proc.copy [v 3 +' v 5 *' v 1, v 4 +' v 5 *' v 2, v 1] 6 ;;
    .call Proc.fill [v 4 +' v 5 *' v 2 +' v 1, v 2 -' v 1, k 0] 6)

private def padRows {N D₀ : ℕ} (μ : ℕ → ℤ) (aX' D' : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (i : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ (r : Fin N) (j : Fin D'), (r : ℕ) < i → μ' (aX' + r * D' + j) = padInnerCols D' X r j) ∧ SameOutside μ μ' aX' (i * D')

theorem padX_meets {lim : Limits} {P : Program} (hP : P[Proc.padX]? = some padXBody)
    (hcopy : CopySpec lim P) (hfill : FillSpec lim P) (hstd : Std lim) : PadXSpec lim P := by
  intro N D₀ D' aX aX' X μ hDD hD1 hX hsep hsp d hd
  refine ⟨padXBody, hP, ?_⟩
  have hw := hstd.space_le; have h100 := hstd.const_le
  have hN : N ≤ N * D' := Nat.le_mul_of_pos_right _ hD1
  have hsub : (D' : ℤ) - D₀ = ((D' - D₀ : ℕ) : ℤ) := (Nat.cast_sub hDD).symm
  unfold padXBody tPadX
  refine Ends.for (fun i σ => ∃ (r : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [N, D₀, D', aX, aX', i, r], μ'⟩ ∧ padRows μ aX' D' X i μ') N (16 * D' + 60)
    ⟨0, μ, by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl, fun _ _ hr => absurd hr (Nat.not_lt_zero _), fun _ _ => rfl⟩
    (fun i _ hi _ ⟨r, μ', hσ, hrows⟩ => by
      subst hσ
      have hsrc : i * D₀ + D₀ ≤ N * D₀ := Nat.mul_add_le_mul hi le_rfl
      have hdst : i * D' + D' ≤ N * D' := Nat.mul_add_le_mul hi le_rfl
      refine Ends.callToThen (hcopy (aX + i * D₀) (aX' + i * D') D₀ μ' (by omega) (by omega) (by omega) (.inl (by omega)) _ (by omega)) ?_ (hT := by simp [tCopy]; omega)
      rintro - μ₁ ⟨hc, hout₁⟩
      refine Ends.callTo (hfill (aX' + i * D' + D₀) (D' - D₀) 0 μ₁ (by omega) (by omega) _ (by omega)) ?_ (by light_side [hsub]) (hT := by simp [tCopy, tFill]; omega)
      rintro r' μ₂ ⟨hf, hout₂⟩
      refine ⟨by simp, r', μ₂, by rw [update_frame_setLocal]; rfl, fun r j hr => ?_, fun b hb => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hlt | heq
        · have := Nat.mul_add_lt_mul hlt j.isLt; rw [hout₂ _ (.inl (by omega)), hout₁ _ (.inl (by omega))]; exact hrows.1 r j hlt
        · by_cases hj : (j : ℕ) < D₀
          · rw [heq, hout₂ _ (.inl (by omega)), hc _ hj, hrows.2 _ (.inl (by omega)), padInnerCols, dif_pos hj, ← heq]; exact hX r ⟨j, hj⟩
          · rw [show aX' + (r : ℕ) * D' + (j : ℕ) = aX' + i * D' + D₀ + ((j : ℕ) - D₀) by rw [heq]; omega,
              hf _ (by have := j.isLt; omega), padInnerCols, dif_neg hj]
      · rw [Nat.succ_mul] at hb; rw [hout₂ b (by omega), hout₁ b (by omega), hrows.2 b (by omega)])
    (fun _ _ ⟨_, _, hσ, hrows, hout⟩ => by subst hσ; exact ⟨fun r j => hrows r j r.isLt, hout⟩)
    (fun _ _ _ _ ⟨_, _, hσ, _⟩ => by subst hσ; simp)

end Light.Sec4
