module

public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec3.Theorem21a.ChanHe.FrontFacts
public import ThreeSumApsp.Spec.Sec3.Theorem21a.Passes
public import ThreeSumApsp.Spec.Sec3.Theorem21b.NegativeTriangle

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.Spec ThreeSumApsp.ChanHe

variable {lim : Limits} {P : Program}

def pickBody : Stmt :=
  .set 10 (k 0) ;; .set 11 (k 0) ;; .set 12 (v 2) ;;
  .while (v 10 <' v 0) (
    .ite (M (v 12 +' v 4) =' v 5)
      (.ite (v 8 =' k 0) (.store (v 9 +' v 11) (M (v 1 +' v 10)) ;; .set 11 (v 11 +' k 1))
        (.ite (M (v 12 +' v 6) =' v 7) (.store (v 9 +' v 11) (M (v 1 +' v 10)) ;; .set 11 (v 11 +' k 1)) .skip))
      .skip ;;
    .set 12 (v 12 +' v 3) ;; .set 10 (v 10 +' k 1)) ;;
  .set 0 (v 11)

theorem pick_spec {p : ℕ} (hP : P[p]? = some pickBody) : PickSpec lim P p := by
  intro d s bt out Λ β β' x x' two L BT μ C
  light_facts C
  refine Meets.of_body hP ?_
  let pp := fun i => passList
    (fun j => decide (BT.getD (j * Λ + β) 0 = x ∧ (two = 0 ∨ BT.getD (j * Λ + β') 0 = x')))
    (fun j => L.getD j 0) (List.range L.length) i
  have hpLen : pp L.length = pickList Λ β β' x x' two L BT := by
    have h := passList_length
      (fun j => decide (BT.getD (j * Λ + β) 0 = x ∧ (two = 0 ∨ BT.getD (j * Λ + β') 0 = x')))
      (fun j => L.getD j 0) (List.range L.length)
    rwa [List.length_range] at h
  unfold tPick pickBody
  light_set (0 : ℕ); light_set (0 : ℕ); light_set bt
  refine Ends.next _ (Ends.whileBlock (fun i σ => ∃ (μ' : ℕ → ℤ) (row : ℕ), row = bt + i * Λ ∧
      σ = ⟨frame [L.length, s, bt, Λ, β, x, β', x', two, out, i, (pp i).length, row], μ'⟩ ∧
      Seg μ' out (pp i) ∧ SameOutside μ μ' out L.length)
    L.length ⟨μ, bt, by simp, by simp [pp], by simp [pp], .refl⟩ ?_ ?_ (hT := le_rfl)) (by simp; omega)
  · rintro i _ hi ⟨μ', row, hrow, rfl, hseg, hsame⟩
    have hnext : row + Λ = bt + (i + 1) * Λ := by rw [hrow, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have hle : (pp i).length ≤ i := length_passList_le _ _ _ _
    have hrows : i * Λ + Λ ≤ L.length * Λ := Nat.mul_add_le_mul hi le_rfl
    have hread : ∀ γ < Λ, μ' (row + γ) = BT.getD (i * Λ + γ) 0 := fun γ hγ => by
      rw [hrow, hsame _ (by omega), Nat.add_assoc]; exact C.segTable.getD (by have := C.lenTable; omega) 0
    have hsrc : μ' (s + i) = L.getD i 0 := by rw [hsame (s + i) (by omega), C.segSrc.getD hi 0]
    have hstep : pp (i + 1) = if μ' (row + β) = x ∧ (two = 0 ∨ μ' (row + β') = x') then pp i ++ [μ' (s + i)] else pp i := by
      rw [hread β C.posA, hread β' C.posB, hsrc]
      have hi' : i < (List.range L.length).length := by simpa using hi
      split_ifs with h
      · exact (passList_succ_of _ hi' (by simpa using h)).trans (by simp [pp])
      · exact passList_succ_of_not _ hi' (by simpa using h)
    refine ⟨by light_side, by light_side, ?_⟩
    by_cases hA : μ' (row + β) ≠ x
    · rw [if_neg (by simp [hA])] at hstep
      exact ⟨by light_side [hA], μ', row + Λ, hnext, by simp [update_frame_setLocal, hA, hstep], hstep ▸ hseg, hsame⟩
    rw [not_not] at hA
    by_cases hsel : two = 0 ∨ μ' (row + β') = x'
    · rw [if_pos ⟨hA, hsel⟩] at hstep
      refine ⟨?_, _, row + Λ, hnext, ?_, hstep ▸ hseg.snoc _, hsame.write (by omega) _⟩
      · by_cases h2 : two = 0
        · simp [hA, eq_true h2, Limits.Addr, abs_le]; omega
        · simp [hA, h2, hsel.resolve_left h2, Limits.Addr, abs_le]; omega
      · by_cases h2 : two = 0
        · simp [update_frame_setLocal, hA, eq_true h2, hstep]
        · simp [update_frame_setLocal, hA, h2, hsel.resolve_left h2, hstep]
    · rw [if_neg (by simp [hsel])] at hstep; rw [not_or] at hsel
      exact ⟨by light_side [hA, hsel.1, hsel.2], μ', row + Λ, hnext,
        by simp [update_frame_setLocal, hA, hsel.1, hsel.2, hstep], hstep ▸ hseg, hsame⟩
  · rintro _ ⟨μ', _, -, rfl, hseg, hsame⟩
    rw [hpLen] at hseg
    exact ⟨by light_side, by light_side, Ends.setTo ((pickList Λ β β' x x' two L BT).length : ℕ)
      ⟨rfl, hseg, hsame⟩ (by simp [hpLen]) (by simp; omega)⟩

def bitsBody : Stmt :=
  .set 7 (k 1) ;; .set 11 (k 0) ;;
  .while (v 11 <' v 3) (.set 7 (k 2 *' v 7) ;; .set 11 (v 11 +' k 1)) ;;
  .set 8 (v 4) ;;
  .for 6 (v 0) (
    .set 10 (M (v 1 +' v 6) +' v 2) ;; .set 9 (v 8 +' v 3) ;;
    .while (v 8 <' v 9) (
      .set 9 (v 9 -' k 1) ;; .set 10 (k 2 *' v 10) ;;
      .ite (v 10 <' v 7) (.store (v 9) (k 0)) (.store (v 9) (k 1) ;; .set 10 (v 10 -' v 7))) ;;
    .set 8 (v 8 +' v 3))

theorem bits_spec {p : ℕ} (hP : P[p]? = some bitsBody) : BitsSpec lim P p := by
  intro d fr s bt V Λ L μ C
  light_facts C
  refine Meets.of_body hP ?_
  unfold tBits bitsBody
  have hB1 : (1 : ℤ) ≤ 4 * V + 4 := by omega
  have hB' : (2 : ℤ) ^ Λ ≤ 4 * V + 4 := by exact_mod_cast C.pow_le
  light_set 1; light_set (0 : ℕ)
  refine Ends.next (12 * Λ + 8)
    (Ends.whileBlock (fun j σ => σ = ⟨frame [L.length, s, V, Λ, bt, fr, 0, 2 ^ j, 0, 0, 0, j], μ⟩)
      Λ (by simp) ?_ ?_ (hT := by simp; omega))
    (by simp; omega)
  · rintro j _ hj rfl
    have hpow : 2 ^ (j + 1) ≤ 4 * V + 4 := (Nat.pow_le_pow_right (by norm_num) hj).trans C.pow_le
    have hpow' : (2 : ℤ) ^ j * 2 ≤ 4 * V + 4 := by exact_mod_cast hpow
    have hj' : ((j + 1 : ℕ) : ℤ) ≤ 4 * V + 4 := by exact_mod_cast Nat.lt_two_pow_self.le.trans hpow
    have : (0 : ℤ) < 2 ^ j := by positivity
    push_cast at hj'
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal, pow_succ, mul_comm]⟩
  rintro _ rfl
  refine ⟨by light_side, by light_side, ?_⟩
  light_set bt
  have htime := Nat.mul_le_mul_left L.length (show 1 + (23 * Λ + 19) + 7 ≤ 60 * Λ + 40 by omega)
  refine Ends.for (fun i σ => ∃ (μ' : ℕ → ℤ) (row : ℕ) (cur rest : ℤ), row = bt + i * Λ ∧
      σ = ⟨frame [L.length, s, V, Λ, bt, fr, i, 2 ^ Λ, row, cur, rest, Λ], μ'⟩ ∧
      Seg μ' bt (bitTable V Λ (L.take i)) ∧ SameOutside μ μ' bt (L.length * Λ))
    L.length (23 * Λ + 19) ⟨μ, bt, 0, 0, by simp, by simp [update_frame_setLocal], by simp [bitTable], .refl⟩
    ?_ (by rintro _ - ⟨μ', _, _, _, -, rfl, hseg, hsame⟩; rw [List.take_length] at hseg; exact ⟨hseg, hsame⟩)
    (by rintro _ _ - - ⟨_, _, _, _, -, rfl, -⟩; light_side) (hT := by simp only [Expr.cost]; omega)
  rintro i _ hi - ⟨μ', row, cur, rest, hrow, rfl, hseg, hsame⟩
  have hrows : i * Λ + Λ ≤ L.length * Λ := Nat.mul_add_le_mul hi le_rfl
  have hnext : row + Λ = bt + (i + 1) * Λ := by rw [hrow, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have hread : μ' (s + i) = L.getD i 0 := (hsame _ (by omega)).trans (C.seg.getD hi 0)
  have hfits := abs_le.1 (C.bounded.getElem hi)
  rw [← List.getD_eq_getElem _ 0 hi, ← hread] at hfits
  obtain ⟨z, hz⟩ : ∃ z, z = lab V (L.getD i 0) := ⟨_, rfl⟩
  have hlab : (z : ℤ) = μ' (s + i) + V := by rw [hz, ← hread]; exact Int.toNat_of_nonneg (by omega)
  have hzlt : z < 2 ^ Λ := by omega
  light_set z; light_set (row + Λ : ℕ)
  refine Ends.next (23 * Λ + 4) (Ends.whileBlock (fun t σ => ∃ (μ'' : ℕ → ℤ) (ℓ cur : ℕ), ℓ + t = Λ ∧ cur = row + ℓ ∧
      σ = ⟨frame [L.length, s, V, Λ, bt, fr, i, 2 ^ Λ, row, cur, prefR Λ ℓ z, Λ], μ''⟩ ∧
      (∀ β, ℓ ≤ β → β < Λ → μ'' (row + β) = if z.testBit β then 1 else 0) ∧ SameOutside μ' μ'' row Λ)
    Λ ⟨μ', Λ, row + Λ, rfl, rfl, by rw [prefR_start (by positivity) (by exact_mod_cast hzlt)]; rfl,
      fun _ _ h₂ => absurd h₂ (by omega), .refl⟩ ?_ ?_ (hT := by simp; omega)) (by simp)
  · rintro t _ ht ⟨μ'', ℓ', cur, hℓ, hcur, rfl, hdig, hds⟩
    obtain ⟨ℓ, rfl⟩ : ∃ ℓ, ℓ' = ℓ + 1 := ⟨ℓ' - 1, by omega⟩
    have hfits1 := prefR_nonneg Λ (ℓ + 1) (z : ℤ)
    have hfits2 := prefR_lt (show ℓ + 1 ≤ Λ by omega) (z : ℤ)
    have hstep := (pref_step (show ℓ + 1 ≤ Λ by omega) (z : ℤ)).2
    have hbit := testBit_iff_shift (show ℓ + 1 ≤ Λ by omega) z
    generalize prefR Λ (ℓ + 1) (z : ℤ) = r at hfits1 hfits2 hstep hbit
    have hpred : ((cur - 1 : ℕ) : ℤ) = (cur : ℤ) - 1 := by omega
    have haddr : ((cur : ℤ) - 1).toNat = row + ℓ := by omega
    refine ⟨by light_side, by light_side, ?_⟩
    have hwr : ∀ b : ℤ, (b = if z.testBit ℓ then 1 else 0) →
        (∀ β, ℓ ≤ β → β < Λ → Function.update μ'' (row + ℓ) b (row + β) = if z.testBit β then 1 else 0) ∧
        SameOutside μ' (Function.update μ'' (row + ℓ) b) row Λ := fun b hb =>
      ⟨fun β h₁ h₂ => by
        by_cases hβ : β = ℓ
        · rw [hβ, Function.update_self, hb]
        · rw [Function.update_of_ne (by omega)]; exact hdig β (by omega) h₂,
       hds.write (by omega) _⟩
    by_cases hc : 2 * r < 2 ^ Λ
    · exact ⟨by light_side [hc], _, ℓ, cur - 1, by omega, by omega,
        by simp [update_frame_setLocal, hc, hpred, haddr, hstep, shiftR],
        hwr 0 (by rw [if_neg fun h => hbit.1 h hc])⟩
    · exact ⟨by light_side [hc], _, ℓ, cur - 1, by omega, by omega,
        by simp [update_frame_setLocal, hc, hpred, haddr, hstep, shiftR],
        hwr 1 (by rw [if_pos (hbit.2 hc)])⟩
  · rintro _ ⟨μ'', ℓ, cur, hℓ, hcur, rfl, hdig, hds⟩
    have hℓ0 : ℓ = 0 := by omega
    have hcur0 : cur = row := by omega
    subst hℓ0; rw [hcur0] at *
    refine ⟨by light_side, by light_side, ?_⟩
    have hrowSeg : Seg μ'' row (bitRow Λ z) := fun β hβ => by
      simp only [bitRow, List.getElem_map, List.getElem_range]
      exact hdig β (Nat.zero_le β) (by simpa [bitRow] using hβ)
    light_set (row + Λ : ℕ)
    refine ⟨by simp, μ'', row + Λ, row, prefR Λ 0 z, hnext, by simp [update_frame_setLocal], ?_,
      hsame.trans (hds.mono (by omega) (by omega))⟩
    have hlen : (bitTable V Λ (L.take i)).length = i * Λ := by rw [length_bitTable, List.length_take, min_eq_left hi.le]
    rw [List.take_succ_getD L hi 0, bitTable_append, seg_append, hlen, ← hrow, ← hz]
    exact ⟨hseg.keep, hrowSeg⟩

end Light.Sec3.ChanHe
