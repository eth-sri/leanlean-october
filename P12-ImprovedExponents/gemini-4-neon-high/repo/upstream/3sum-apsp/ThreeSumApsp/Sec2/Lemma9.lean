module

public import ThreeSumApsp.Sec2.Lemma7_8
public import ThreeSumApsp.Sec2.Levels

public section

open Finset

namespace ThreeSumApsp

@[simp]
theorem arrayL_leftStrOf {L m : ℕ} (X : Finset (Fin L) → LeftMat L m) (Q : Finset (Fin L))
    (hQ : Q.card = m) (r : OuterStr L m) (π : InnerStr m) :
    arrayL m X (leftStrOf Q hQ r π) = X Q r π := by
  rw [arrayL, dif_pos (by rw [innerSetL_leftStrOf, hQ]), outerPartL_leftStrOf,
    innerPartL_leftStrOf, innerSetL_leftStrOf]

@[simp]
theorem arrayR_rightStrOf {L m : ℕ} (Y : Finset (Fin L) → RightMat L m) (Q : Finset (Fin L))
    (hQ : Q.card = m) (π : InnerStr m) (c : OuterStr L m) :
    arrayR m Y (rightStrOf Q hQ π c) = Y Q π c := by
  rw [arrayR, dif_pos (by rw [innerSetR_rightStrOf, hQ]), innerPartR_rightStrOf,
    outerPartR_rightStrOf, innerSetR_rightStrOf]

private theorem gamma_z0 (s : LeftVar) (t : RightVar) :
    gamma s t .z0 = if ∃ i j, s = .p i j ∧ t = .q i j then 1 else 0 := by decide +revert

private theorem gamma_x_y_z (i' j' i j : Fin 3) :
    gamma (.x i') (.y j') (.z i j) = if i' = i ∧ j' = j then 1 else 0 := by decide +revert

theorem Mult_arrays_eq_mul {L m : ℕ} (X : Finset (Fin L) → LeftMat L m)
    (Y : Finset (Fin L) → RightMat L m) (Q : Finset (Fin L)) (hQ : Q.card = m)
    (r c : OuterStr L m) :
    Mult (arrayL m X) (arrayR m Y) (outStrOf Q hQ r c) = (X Q * Y Q) r c := by
  rw [lemma_8, Matrix.mul_apply, ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun π => (leftStrOf Q hQ r π, rightStrOf Q hQ π c))
    (fun _ _ h => (leftStrOf_inj.mp (congrArg Prod.fst h)).2) _ _ ?_ ?_
  · rintro ⟨u, v⟩ hnot
    by_contra hne
    obtain ⟨⟨hγ, ha⟩, hb⟩ := by simpa only [mul_ne_zero_iff] using hne
    have hγ' : ∀ ℓ, gamma (u ℓ) (v ℓ) (outStrOf Q hQ r c ℓ) ≠ 0 :=
      fun ℓ => prod_ne_zero_iff.mp hγ ℓ (mem_univ ℓ)
    simp only [outStrOf, forall_level_iff Q hQ, glue_innerLevel, glue_outerLevel] at hγ'
    have hin : ∀ k, ∃ ij : Fin 2 × Fin 2,
        u (innerLevel Q hQ k) = .p ij.1 ij.2 ∧ v (innerLevel Q hQ k) = .q ij.1 ij.2 := fun k => by
      by_contra h
      exact hγ'.1 k ((gamma_z0 _ _).trans (if_neg fun ⟨i, j, hij⟩ => h ⟨(i, j), hij⟩))
    choose π hπ using hin
    have huQ : innerSetL u = Q :=
      filter_eq_of_forall_innerLevel Q hQ (fun k => by rw [(hπ k).1]; trivial)
        (by_contra fun h => ha (dif_neg h))
    have hvQ : innerSetR v = Q :=
      filter_eq_of_forall_innerLevel Q hQ (fun k => by rw [(hπ k).2]; trivial)
        (by_contra fun h => hb (dif_neg h))
    have hout : ∀ k, u (outerLevel Q hQ k) = .x (r k) ∧ v (outerLevel Q hQ k) = .y (c k) := fun k => by
      have huo := ((filter_eq_iff_forall_level Q hQ).mp huQ).2 k
      have hvo := ((filter_eq_iff_forall_level Q hQ).mp hvQ).2 k
      rcases hu : u (outerLevel Q hQ k) with i' | _
      · rcases hv : v (outerLevel Q hQ k) with j' | _
        · have hnz := hγ'.2 k
          rw [hu, hv, gamma_x_y_z] at hnz
          by_contra hne; exact hnz (if_neg fun ⟨hi, hj⟩ => hne ⟨hi ▸ rfl, hj ▸ rfl⟩)
        · exact (hvo (hv ▸ trivial)).elim
      · exact (huo (hu ▸ trivial)).elim
    exact hnot ⟨π, Prod.ext
      ((eq_glue_iff Q hQ).mpr ⟨fun k => (hπ k).1, fun k => (hout k).1⟩).symm
      ((eq_glue_iff Q hQ).mpr ⟨fun k => (hπ k).2, fun k => (hout k).2⟩).symm⟩
  · intro π
    have hone : ∀ ℓ, gamma (leftStrOf Q hQ r π ℓ) (rightStrOf Q hQ π c ℓ)
        (outStrOf Q hQ r c ℓ) = 1 := by
      simp only [forall_level_iff Q hQ, leftStrOf, rightStrOf, outStrOf, glue_innerLevel,
        glue_outerLevel]
      exact ⟨fun _ => (gamma_z0 _ _).trans (if_pos ⟨_, _, rfl, rfl⟩),
        fun _ => (gamma_x_y_z _ _ _ _).trans (if_pos ⟨rfl, rfl⟩)⟩
    rw [prod_eq_one fun ℓ _ => hone ℓ, one_mul, arrayL_leftStrOf, arrayR_rightStrOf]

end ThreeSumApsp
