module

public import ThreeSumApsp.Programs.Sec2.Theorem5.Contracts

@[expose] public section

open ThreeSumApsp

namespace Light.Sec2

variable {lim : Limits} {P : Program} {d : ℕ}

private def placeDigit (b j x : ℕ) : ℕ := x / b ^ j % b

private def carryInto (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j + 1, x => if placeDigit b j x + carryInto b j x < b then 0 else 1

private theorem carryInto_le_one (b j x : ℕ) : carryInto b j x ≤ 1 := by
  cases j with | zero => exact le_rfl | succ j => rw [carryInto]; split_ifs <;> omega

private theorem add_carry {b : ℕ} (hb : 0 < b) (q : ℕ) {c : ℕ} (hc : c ≤ 1) :
    (q + c) / b = q / b + (if q % b + c < b then 0 else 1) ∧
      (q + c) % b = if q % b + c < b then q % b + c else 0 := by
  have hlt := Nat.mod_lt q hb
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · simp [hlt]
  · split_ifs with h
    · exact Nat.succ_div_mod_of_lt h
    · exact Nat.succ_div_mod_of_eq (by omega)

private theorem placeDigit_succ {b : ℕ} (hb : 0 < b) (j x : ℕ) :
    placeDigit b j (x + 1) = if placeDigit b j x + carryInto b j x < b then placeDigit b j x + carryInto b j x else 0 := by
  have hdiv : ∀ k, (x + 1) / b ^ k = x / b ^ k + carryInto b k x := fun k => by
    induction k with
    | zero => simp [carryInto]
    | succ k ih => rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, (add_carry hb _ (carryInto_le_one b k x)).1, Nat.div_div_eq_div_mul]; rfl
  rw [placeDigit, hdiv j, (add_carry hb _ (carryInto_le_one b j x)).2]; rfl

def digitsPlace : Stmt :=
  .set 7 (v 7 -' k 1) ;; .set 9 (M (v 6 +' v 7) +' v 8) ;;
  .ite (v 9 <' v 1) (.store (v 5 +' v 7) (v 9) ;; .set 8 (k 0)) (.store (v 5 +' v 7) (k 0))

def digitsRow : Stmt :=
  .set 7 (v 2) ;; .set 8 (k 1) ;; .while (k 0 <' v 7) digitsPlace ;;
  .set 4 (v 4 +' k 1) ;; .set 6 (v 5) ;; .set 5 (v 5 +' v 2)

def digitsBody : Stmt :=
  .ite (k 0 <' v 0)
    (.while (v 7 <' v 2) (.store (v 3 +' v 7) (k 0) ;; .set 7 (v 7 +' k 1)) ;;
     .set 4 (k 1) ;; .set 6 (v 3) ;; .set 5 (v 3 +' v 2) ;; .while (v 4 <' v 0) digitsRow) .skip

private def DigitsInv (μ : ℕ → ℤ) (n b len dst row cur prev y r : ℕ) (σ : State) : Prop :=
  ∃ (x : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [n, b, len, dst, row, cur, prev, (len - r : ℕ), carryInto b r y, x], μ'⟩ ∧
    (∀ j < r, μ' (cur + (len - 1 - j)) = (placeDigit b j (y + 1) : ℕ)) ∧ SameOutside μ μ' cur len

private def DigitsRows (μ : ℕ → ℤ) (n b len dst i : ℕ) (σ : State) : Prop :=
  ∃ (p c x : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [n, b, len, dst, (i + 1 : ℕ), (dst + (i + 1) * len : ℕ), (dst + i * len : ℕ), p, c, x], μ'⟩ ∧
    (∀ y < i + 1, ∀ q < len, μ' (dst + y * len + q) = (placeDigit b (len - 1 - q) y : ℕ)) ∧
    SameOutside μ μ' dst (n * len)

theorem digits_entry (std : Std lim) (hP : P[pDigits]? = some digitsBody) {c : ℕ} (hc : 60 ≤ c) :
    DigitsSpec lim P c := by
  intro n b len dst μ hsp hb hbw hnw d _
  refine .mono_const (.of_body hP ?_) hc
  light_facts std
  refine Ends.iteLast (fun hpos => ?_) fun hzero => Ends.skip ⟨fun x hx => absurd hx (by simp at hzero; omega), .refl⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by simp at hpos; omega⟩
  have hlen : (t + 1) * len = t * len + len := Nat.succ_mul t len
  refine Ends.next (13 * len + 4) (Ends.whileBlock (fun q σ => σ = ⟨frame [t + 1, b, len, dst, 0, 0, 0, q], wrote μ dst (fun _ => 0) q⟩) len
    (by rw [wrote_zero, ← frame_append_zeros _ 4]; rfl)
    (fun q _ hq hσ => by subst hσ; exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal, ← wrote_succ]⟩)
    ?done (by simp; omega)) (by simp; ring_nf; omega)
  rintro _ rfl; refine ⟨by light_side, by light_side, ?_⟩
  light_set (0 + 1 : ℕ); light_set (dst + 0 * len : ℕ); light_set (dst + (0 + 1) * len : ℕ)
  refine Ends.whileConst (DigitsRows μ (t + 1) b len dst) t (26 * len + 18)
    ⟨len, 0, 0, wrote μ dst (fun _ => 0) len, by rw [← frame_append_zeros _ 2]; rfl,
     fun y hy q hq => by obtain rfl : y = 0 := (by omega); rw [Nat.zero_mul, Nat.add_zero, wrote_done hq]; simp [placeDigit],
     sameOutside_wrote (hlen ▸ Nat.le_add_left ..)⟩
    (fun i σ hi h => ?_) (fun _ ⟨_, _, _, μ', hσ, hrows, same⟩ => ?_) (by simp; ring_nf; omega)
  · obtain ⟨p, c0, x, μ', rfl, hrows, same⟩ := h
    have hroom : (i + 1) * len + len ≤ (t + 1) * len := Nat.mul_add_le_mul (by omega : i + 1 < t + 1) le_rfl
    have hsucc : (i + 1) * len = i * len + len := Nat.succ_mul i len
    have hsuccZ : ((i : ℤ) + 1) * len = (i * len : ℕ) + len := by push_cast; ring
    refine ⟨by light_side, by light_side, ?_⟩
    unfold digitsRow; light_set len; light_set 1
    refine Ends.next (26 * len + 4) (Ends.whileConst (DigitsInv μ' (t + 1) b len dst (i + 1) (dst + (i + 1) * len) (dst + i * len) i)
      len digitsPlace.blockCost ⟨x, μ', rfl, fun _ hj => absurd hj (by omega), .refl⟩
      (fun r _ hr ⟨x', μ'', hσ, hcells, hsame⟩ => by
        subst hσ
        have hdigit : placeDigit b r i < b := Nat.mod_lt _ (by omega)
        have hcarry := carryInto_le_one b r i
        have hnew := placeDigit_succ (show 0 < b by omega) r i
        have hstep : (∀ j < r + 1, Function.update μ'' (dst + (i + 1) * len + (len - (r + 1))) (if placeDigit b r i + carryInto b r i < b then (placeDigit b r i + carryInto b r i : ℕ) else (0 : ℕ)) (dst + (i + 1) * len + (len - 1 - j)) = (placeDigit b j (i + 1) : ℕ)) ∧
            SameOutside μ' (Function.update μ'' (dst + (i + 1) * len + (len - (r + 1))) (if placeDigit b r i + carryInto b r i < b then (placeDigit b r i + carryInto b r i : ℕ) else (0 : ℕ))) (dst + (i + 1) * len) len :=
          ⟨fun j hj => by
              rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
              · rw [Function.update_of_ne (by omega)]; exact hcells j hj
              · rw [show len - 1 - j = len - (j + 1) by omega, Function.update_self, hnew]; split_ifs <;> rfl,
           hsame.update ⟨by omega, by omega⟩ _⟩
        have hread : μ'' (dst + i * len + (len - (r + 1))) = (placeDigit b r i : ℕ) := by
          rw [hsame _ (Or.inl (by omega)), hrows i (by omega) _ (by omega), show len - 1 - (len - (r + 1)) = r by omega]
        have haddr : ((dst : ℤ) + i * len + (len - (r + 1) : ℕ)).toNat = dst + i * len + (len - (r + 1)) := by
          rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast]
        refine ⟨by light_side, by light_side, ?_⟩
        unfold digitsPlace; light_set (len - (r + 1) : ℕ); light_set (placeDigit b r i + carryInto b r i : ℕ) using hread, haddr
        refine Ends.iteLast
          (fun hc => by
            have hlt : placeDigit b r i + carryInto b r i < b := (by simp at hc; omega)
            rw [if_pos hlt] at hstep
            exact Ends.storeToThen (dst + (i + 1) * len + (len - (r + 1))) ((placeDigit b r i + carryInto b r i : ℕ) : ℤ)
              (Ends.setTo ((0 : ℕ) : ℤ) ⟨_, _, by rw [carryInto, if_pos hlt]; rfl, hstep⟩))
          (fun hc => by
            have hlt : ¬ placeDigit b r i + carryInto b r i < b := (by simp at hc; omega)
            rw [if_neg hlt] at hstep
            exact Ends.storeTo (dst + (i + 1) * len + (len - (r + 1))) ((0 : ℕ) : ℤ)
              ⟨_, _, by rw [carryInto, if_neg hlt, show carryInto b r i = 1 by omega]; rfl, hstep⟩))
      (fun _ ⟨x', μ'', hσ, hcells, same'⟩ => by
        subst hσ; refine ⟨by light_side, by light_side, ?_⟩
        rw [Nat.sub_self]; light_set (i + 1 + 1 : ℕ); light_set (dst + (i + 1) * len : ℕ)
        light_set (dst + (i + 1 + 1) * len : ℕ) using Nat.succ_mul
        refine ⟨_, _, _, _, rfl, fun y hy q hq => ?_, same.trans (same'.mono (by omega) (by omega))⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hy with hy | rfl
        · have := Nat.mul_add_le_mul hy (le_refl len); rw [same' _ (Or.inl (by omega))]; exact hrows y hy q hq
        · rw [← hcells (len - 1 - q) (by omega), show len - 1 - (len - 1 - q) = q by omega])
      (by simp [digitsPlace]; omega))
  · subst hσ; refine ⟨by light_side, by light_side, fun y hy q hq => ?_, same⟩
    have hq' : q < len := by simpa [ThreeSumApsp.digitList] using hq
    rw [List.getElem_map]; simp only [ThreeSumApsp.digitList, ThreeSumApsp.digit, List.getElem_map, List.getElem_range]
    have hmod : y % b ^ len / b ^ (len - 1 - q) % b = placeDigit b (len - 1 - q) y := by
      obtain ⟨e, he⟩ : ∃ e, len = (len - 1 - q) + (e + 1) := ⟨q, by omega⟩
      have hpow : b ^ len = b ^ (len - 1 - q) * b ^ (e + 1) := by rw [← Nat.pow_add, ← he]
      rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self b e.succ_ne_zero)]; rfl
    rw [hmod]; exact hrows y hy q hq'

end Light.Sec2
