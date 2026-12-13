module

public import ThreeSumApsp.Programs.Sec2.Theorem5.Contracts

@[expose] public section

namespace Light.Sec2

variable {lim : Limits} {P : Program} {d : ℕ}

def binomPlace : Stmt :=
  .store (v 2 +' v 4) (M (v 2 +' v 4) +' M (v 2 +' v 4 -' k 1)) ;; .set 4 (v 4 -' k 1)

def binomRow : Stmt := .set 4 (v 0) ;; .while (k 0 <' v 4) binomPlace ;; .set 3 (v 3 +' k 1)

def binomBody : Stmt :=
  .store (v 2) (k 1) ;; .set 4 (k 1) ;;
  .while (v 4 <' v 0 +' k 1) (.store (v 2 +' v 4) (k 0) ;; .set 4 (v 4 +' k 1)) ;;
  .while (v 3 <' v 0) binomRow ;; .set 0 (M (v 2 +' v 1))

private def BinomRowAt (μ : ℕ → ℤ) (L m pas i : ℕ) (σ : State) : Prop :=
  ∃ (p : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [L, m, pas, i, p], μ'⟩ ∧
    (∀ j ≤ L, μ' (pas + j) = (i.choose j : ℕ)) ∧ SameOutside μ μ' pas (L + 2)

theorem binom_entry (std : Std lim) (hP : P[pBinom]? = some binomBody) {c : ℕ} (hc : 30 ≤ c) :
    BinomSpec lim P c := by
  intro L m pas μ hsp hm hw d _
  refine .mono_const (.of_body hP ?_) hc
  light_facts std
  light_store pas 1; light_set (0 + 1 : ℕ)
  refine Ends.next (15 * L + 6) (Ends.whileBlock (fun q σ => σ = ⟨frame [L, m, pas, 0, (q + 1 : ℕ)], wrote (Function.update μ pas 1) (pas + 1) (fun _ => 0) q⟩) L
    (by rw [wrote_zero]; rfl)
    (fun q _ hq hσ => by subst hσ; have haddr : ((pas : ℤ) + ((q : ℤ) + 1)).toNat = pas + 1 + q := by omega
                         exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal, ← wrote_succ, haddr]⟩)
    ?done (by simp; omega)) (by simp; ring_nf; omega)
  rintro _ rfl; refine ⟨by light_side, by light_side, ?_⟩
  have hfirst : BinomRowAt μ L m pas 0 ⟨frame [L, m, pas, 0, (L + 1 : ℕ)], wrote (Function.update μ pas 1) (pas + 1) (fun _ => 0) L⟩ :=
    ⟨_, _, rfl, fun j hj => by
      cases j with
      | zero => rw [wrote_rest (Or.inl (by omega)), Nat.add_zero, Function.update_self]; rfl
      | succ j => rw [← Nat.add_assoc, Nat.add_right_comm, wrote_done (by omega)]; rfl,
     (SameOutside.refl.update ⟨by omega, by omega⟩ 1).trans ((sameOutside_wrote le_rfl).mono (by omega) (by omega))⟩
  refine Ends.next _ (Ends.whileConst (BinomRowAt μ L m pas) L (23 * L + 10) hfirst
    (fun i _ hi ⟨p₀, μ', hσ, hrow, same⟩ => by
      subst hσ; refine ⟨by light_side, by light_side, ?_⟩
      unfold binomRow; light_set L
      refine Ends.next (23 * L + 4) (Ends.whileConst
        (fun r σ => ∃ μ₁ : ℕ → ℤ, σ = ⟨frame [L, m, pas, i, (L - r : ℕ)], μ₁⟩ ∧
          (∀ j ≤ L, μ₁ (pas + j) = if L - r < j then (((i + 1).choose j : ℕ) : ℤ) else (i.choose j : ℕ)) ∧
          SameOutside μ' μ₁ pas (L + 2)) L binomPlace.blockCost
        ⟨μ', rfl, fun j hj => by rw [if_neg (by omega), hrow j hj], .refl⟩
        (fun r _ hr ⟨μ₁, hσ₁, hcells, hsame⟩ => by
          subst hσ₁; refine ⟨by light_side, by light_side, ?_⟩
          obtain ⟨p, hp⟩ : ∃ p, L - r = p + 1 := ⟨L - r - 1, by omega⟩
          rw [hp] at hcells ⊢; rw [show L - (r + 1) = p by omega]
          have habove : μ₁ (pas + (p + 1)) = (i.choose (p + 1) : ℕ) := by rw [hcells (p + 1) (by omega), if_neg (by omega)]
          have hleft : μ₁ (pas + p) = (i.choose p : ℕ) := by rw [hcells p (by omega), if_neg (by omega)]
          have hsum : (i + 1).choose (p + 1) = i.choose p + i.choose (p + 1) := Nat.choose_succ_succ' i p
          have hfits : (i + 1).choose (p + 1) ≤ 2 ^ L := (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hi)
          have haddr : ((pas : ℤ) + ((p : ℤ) + 1) - 1).toNat = pas + p := by omega
          have haddr' : ((pas : ℤ) + ((p : ℤ) + 1)).toNat = pas + (p + 1) := by omega
          unfold binomPlace
          light_store (pas + (p + 1)) ((i + 1).choose (p + 1) : ℕ) using habove, hleft, haddr, haddr', hsum
          light_set p
          refine ⟨_, rfl, fun j hj => ?_, hsame.update ⟨by omega, by omega⟩ _⟩
          by_cases hjp : j = p + 1
          · rw [hjp, Function.update_self, if_pos (by omega)]
          · rw [Function.update_of_ne (by omega), hcells j hj]; exact if_congr (by omega) rfl rfl)
        (fun _ ⟨μ₁, hσ₁, hcells, same'⟩ => by
          subst hσ₁; refine ⟨by light_side, by light_side, ?_⟩
          rw [Nat.sub_self]; light_set (i + 1 : ℕ)
          refine ⟨_, _, rfl, fun j hj => ?_, same.trans same'⟩
          rw [hcells j hj, Nat.sub_self]; split_ifs with hj0
          · rfl
          · rw [show j = 0 by omega, Nat.choose_zero_right, Nat.choose_zero_right])
        (by simp [binomPlace]; omega)))
    (fun _ ⟨_, μ', hσ, hrow, same⟩ => by
      subst hσ
      exact ⟨by light_side, by light_side, Ends.setTo (L.choose m : ℕ) ⟨by simp, same⟩ (by light_side [hrow m hm]) (by simp; ring_nf; omega)⟩)
    le_rfl) (by simp; ring_nf; omega)

end Light.Sec2
