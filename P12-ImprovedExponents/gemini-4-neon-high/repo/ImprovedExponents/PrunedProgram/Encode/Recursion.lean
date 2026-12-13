module

public import ThreeSumApsp.Programs.Sec2.Theorem5.Encode.Recursion
public import ImprovedExponents.PrunedProgram.SegOn
public import ImprovedExponents.PrunedProgram.Work
import all ThreeSumApsp.Programs.Sec2.Theorem5.Encode.Recursion

@[expose] public section

namespace Light.Sec2

open Finset ThreeSumApsp ThreeSumApsp.Spec ImprovedExponents

def encodeTermP (pS pE dec : ℕ) : Stmt :=
  .call pS [v 2, v 4, v 8, v 10, v 5] 11 ;;
  .call pE [v 0 -' k 1, v 1 -' k dec, v 4, v 3 +' v 10 *' v 9, v 4 +' v 8, v 5, v 6, v 7] 11

def encodePBody (pS pE : ℕ) : Stmt :=
  .ite (v 0 =' k 0) (.store (v 3) (M (v 2)))
    (.set 8 (M (v 6 +' v 0 -' k 1)) ;; .set 9 (M (v 7 +' v 0 -' k 1)) ;;
     .for 10 (k 9) (encodeTermP pS pE 0) ;;
     .ite (v 1 =' k 0) .skip (encodeTermP pS pE 1))

def cEncP : ℕ := 778

open private EncodePre.toStep EncodePre.toRec
  from ThreeSumApsp.Programs.Sec2.Theorem5.Encode.Recursion

private def tEnc : ℕ → ℕ → ℕ
  | 0, _ => 8
  | L + 1, 0 => 104 + 9 * (27 + tEncStep (7 ^ L) + tEnc L 0) + 4
  | L + 1, j + 1 => 104 + 9 * (27 + tEncStep (7 ^ L) + tEnc L (j + 1)) + (31 + tEncStep (7 ^ L) + tEnc L j)

theorem encodeP_spec {lim : Limits} {P : Program} {d pS pE src out scr tab p7 p10 L j : ℕ}
    {μ : ℕ → ℤ} {V : ℤ} {a c : ℕ → ℤ}
    (hS : P[pS]? = some encStepBody) (hE : P[pE]? = some (encodePBody pS pE))
    (hd : d + L ≤ lim.depth) (hj : (j : ℤ) ≤ lim.word)
    (pre : EncodePre lim μ src out scr tab p7 p10 V L a c) :
    Ends lim P d (encodePBody pS pE) ⟨frame [L, j, src, out, scr, tab, p7, p10], μ⟩
      (cEncP * encWorkP L j) fun σ' =>
      (∀ τ : Leaf L, (P0Levels τ).card ≤ j → σ'.mem (out + codeT τ) = encIdx c L a (codeT τ)) ∧
        SameOutside2 μ σ'.mem out (10 ^ L) scr (scrSize L) := by
  have hle : ∀ L j, tEnc L j + 724 * 7 ^ L + 46 ≤ cEncP * encWorkP L j := by
    have hpc0 : ∀ j, prefCount 0 j = 1 := fun j => by simp [prefCount, sum_range_succ', Nat.choose_zero_succ]
    have hpc_s0 : ∀ k, prefCount (k + 1) 0 = 9 * prefCount k 0 := fun k => by
      simp [prefCount, pow_succ, mul_comm]
    have hpc_ss : ∀ k j, prefCount (k + 1) (j + 1) = 9 * prefCount k (j + 1) + prefCount k j := by
      intro k j; unfold prefCount
      rw [sum_range_succ' (fun i => (k + 1).choose i * 9 ^ (k + 1 - i)),
        sum_range_succ' (fun i => k.choose i * 9 ^ (k - i)) (j + 1)]
      simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul, Nat.choose_succ_succ, add_mul,
        Nat.succ_sub_succ_eq_sub, sum_add_distrib, mul_add, mul_sum]
      have h : ∀ i ∈ range (j + 1), k.choose (i + 1) * 9 ^ (k - i) =
          9 * (k.choose (i + 1) * 9 ^ (k - (i + 1))) := fun i _ => by
        rcases Nat.lt_or_ge i k with h | h
        · rw [show k - i = k - (i + 1) + 1 by omega, pow_succ]; ring
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [sum_congr rfl h, pow_succ]; ring
    unfold cEncP
    intro L; induction L with
    | zero => intro j; simp [tEnc, encWorkP, hpc0]
    | succ L ih =>
      intro j; have h7 : 1 ≤ 7 ^ L := Nat.one_le_pow _ _ (by norm_num)
      cases j with
      | zero =>
        have hw : encWorkP (L + 1) 0 = 7 ^ (L + 1) + 9 * encWorkP L 0 := by
          unfold encWorkP; rw [sum_range_succ' (fun k => prefCount k 0 * 7 ^ (L + 1 - k)),
            mul_sum, hpc0, Nat.sub_zero, one_mul]
          rw [sum_congr rfl (g := fun k => 9 * (prefCount k 0 * 7 ^ (L - k))) fun k _ => by
            rw [Nat.succ_sub_succ_eq_sub, hpc_s0]; ring]; ring
        have h0 := ih 0; simp only [tEnc, tEncStep, hw, pow_succ]; omega
      | succ j =>
        have hw : encWorkP (L + 1) (j + 1) = 7 ^ (L + 1) + 9 * encWorkP L (j + 1) + encWorkP L j := by
          unfold encWorkP; rw [sum_range_succ' (fun k => prefCount k (j + 1) * 7 ^ (L + 1 - k)),
            mul_sum, hpc0, Nat.sub_zero, one_mul]
          rw [sum_congr rfl (g := fun k => 9 * (prefCount k (j + 1) * 7 ^ (L - k)) +
              prefCount k j * 7 ^ (L - k)) fun k _ => by
            rw [Nat.succ_sub_succ_eq_sub, hpc_ss]; ring, sum_add_distrib]; ring
        have h1 := ih (j + 1); have h0 := ih j; simp only [tEnc, tEncStep, hw, pow_succ]; omega
  refine (?_ : Ends lim P d (encodePBody pS pE) _ (tEnc L j) _).mono
    (by have := hle L j; omega) fun _ h => h
  have hterm9 : ∀ lam : Term, ((termIdx lam : Fin 10) : ℕ) = 9 ↔ lam = .P0 := fun lam => by
    cases lam with
    | P i j => simp only [termIdx]; exact ⟨fun h => by omega, fun h => by cases h⟩
    | P0 => simp [termIdx_P0]
  induction L generalizing d μ src out scr V a j with
  | zero =>
    light_facts pre.lay pre.lay.std
    have hread : μ src = a 0 := pre.srcV 0 (by norm_num)
    refine Ends.iteLast (fun _ => ?_) (fun h => absurd (by simp) h) (hT := by simp [tEnc])
    refine Ends.storeTo out (a 0) ⟨fun τ _ => ?_, by light_keep⟩ (by light_side [hread]) (by simp [tEnc])
    have h0 : codeT τ = 0 := by have := codeT_lt τ; simpa using this
    rw [h0, Nat.add_zero]; exact Function.update_self ..
  | succ L ih =>
    let TD : ℕ → (ℕ → ℤ) → Prop := fun lam μ' =>
      (∀ τ : Leaf (L + 1), (P0Levels τ).card ≤ j → ((termIdx (τ 0) : Fin 10) : ℕ) < lam →
        μ' (out + codeT τ) = encIdx c (L + 1) a (codeT τ)) ∧
        SameOutside2 μ μ' out (10 ^ (L + 1)) scr (scrSize (L + 1))
    have hplaces := pre.lay.places_succ
    have hstep : ∀ {lam dec : ℕ} {μ' : ℕ → ℤ} (r : ℤ), lam < 10 → dec ≤ j → dec ≤ 1 →
        (lam ≠ 9 → dec = 0) → TD lam μ' →
        Ends lim P d (encodeTermP pS pE dec)
          ⟨frame [(L + 1 : ℕ), j, src, out, scr, tab, p7, p10, (7 ^ L : ℕ), (10 ^ L : ℕ), lam, r], μ'⟩
          (27 + tEncStep (7 ^ L) + tEnc L (j - dec)) fun σ' =>
          ∃ (r' : ℤ) (μ'' : ℕ → ℤ),
            σ' = ⟨frame [(L + 1 : ℕ), j, src, out, scr, tab, p7, p10, (7 ^ L : ℕ), (10 ^ L : ℕ), lam, r'], μ''⟩ ∧
            TD (lam + 1) μ'' := by
      intro lam dec μ' r hlam hdec hdec1 hdec' ⟨hdone, same⟩
      have hpart : lam * 10 ^ L + 10 ^ L ≤ 10 * 10 ^ L := Nat.mul_add_le_mul hlam le_rfl
      have hprod : ((lam * 10 ^ L : ℕ) : ℤ) = lam * 10 ^ L := by push_cast; rfl
      have hpow : ((7 ^ L : ℕ) : ℤ) = 7 ^ L := by push_cast; rfl
      have hsub : ((j - dec : ℕ) : ℤ) = j - dec := by omega
      have hj' : j ≤ (j - dec) + if lam = 9 then 1 else 0 := by
        split_ifs with h9
        · omega
        · rw [hdec' h9]; omega
      unfold encodeTermP
      light_call (encStep_meets hS (EncodePre.toStep pre hlam same)) with r₁ μ₁ ⟨hstep', same₁⟩
      have hrec : Meets lim P pE (d + 1)
          [L, (j - dec : ℕ), scr, (out + lam * 10 ^ L : ℕ), (scr + 7 ^ L : ℕ), tab, p7, p10] μ₁
          (tEnc L (j - dec)) fun _ μ₂ =>
          (∀ τ : Leaf L, (P0Levels τ).card ≤ j - dec →
            μ₂ (out + lam * 10 ^ L + codeT τ) = encIdx c L (encSlice c a L lam) (codeT τ)) ∧
            SameOutside2 μ₁ μ₂ (out + lam * 10 ^ L) (10 ^ L) (scr + 7 ^ L) (scrSize L) :=
        Meets.of_body hE (ih (by omega) (by omega) (EncodePre.toRec pre hlam same hstep' same₁))
      refine Ends.callTo hrec ?_
      rintro r₂ μ₂ ⟨hnew, same₂⟩
      have hkept : SameOutside2 μ μ' out (10 * 10 ^ L) scr (7 ^ L + scrSize L) := by
        simpa only [pow_succ', scrSize] using same
      refine ⟨r₂, μ₂, rfl, fun τ hτ hlt => ?_, by simp only [pow_succ', scrSize]; clear same; light_keep⟩
      have hcode := codeT_lt τ; have hcons := Fin.cons_self_tail τ
      have hcodeT : codeT τ = ((termIdx (τ 0) : Fin 10) : ℕ) * 10 ^ L + codeT (Fin.tail τ) := by
        rw [← hcons, codeT_cons, Fin.cons_zero, Fin.tail_cons]
      have htail := codeT_lt (Fin.tail τ)
      by_cases hold : ((termIdx (τ 0) : Fin 10) : ℕ) < lam
      · have hi : codeT τ < lam * 10 ^ L := by rw [hcodeT]; exact Nat.mul_add_lt_mul hold htail
        rw [same₂ _ (by omega), same₁ _ (by omega), hdone τ hτ hold]
      · have heq : ((termIdx (τ 0) : Fin 10) : ℕ) = lam := by omega
        have hcard : (P0Levels τ).card = (if τ 0 = .P0 then 1 else 0) + (P0Levels (Fin.tail τ)).card := by
          rw [← hcons]; simp only [P0Levels, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]
        have hbud : (P0Levels (Fin.tail τ)).card ≤ j - dec := by
          by_cases h9 : lam = 9
          · have : τ 0 = .P0 := (hterm9 _).1 (heq.trans h9)
            simp only [this, ite_true, h9] at hcard hj'; omega
          · have : τ 0 ≠ .P0 := fun h => h9 (heq.symm.trans ((hterm9 _).2 h))
            simp only [this, ite_false, h9] at hcard hj'; omega
        rw [hcodeT, heq, ← Nat.add_assoc, hnew _ hbud, encIdx, Nat.mul_add_div_of_lt htail,
          Nat.mul_add_mod_of_lt htail]
    have haddr7 : ((p7 : ℤ) + ((L : ℤ) + 1) - 1).toNat = p7 + L := by omega
    have haddr10 : ((p10 : ℤ) + ((L : ℤ) + 1) - 1).toNat = p10 + L := by omega
    have hread7 := pre.p7V L (by omega); have hread10 := pre.p10V L (by omega)
    have htime : tEnc (L + 1) j = 104 + 9 * (27 + tEncStep (7 ^ L) + tEnc L j) +
        (4 + if j = 0 then 0 else 27 + tEncStep (7 ^ L) + tEnc L (j - 1)) := by
      cases j with
      | zero => dsimp only [tEnc]; rfl
      | succ j => dsimp only [tEnc]; simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]; omega
    rw [htime]
    refine Ends.iteLast (fun h => absurd h (by simp; omega)) (fun _ => ?_)
    light_set (7 ^ L : ℕ) using haddr7, hread7
    light_set (10 ^ L : ℕ) using haddr10, hread10
    refine Ends.next (9 * (1 + (27 + tEncStep (7 ^ L) + tEnc L j) + 7) + 1 + 5) ?_
    refine Ends.forShape
      (fun lam r μ' => ⟨frame [(L + 1 : ℕ), j, src, out, scr, tab, p7, p10, (7 ^ L : ℕ), (10 ^ L : ℕ), lam, r], μ'⟩)
      TD 9 (27 + tEncStep (7 ^ L) + tEnc L j) 0 ⟨fun _ _ h => absurd h (by omega), .refl⟩
      (fun lam r μ' hlam h => by
        simpa using hstep r (by omega) (Nat.zero_le j) (Nat.zero_le 1) (fun _ => rfl) h)
      (fun r μ' h => ?_) (by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl)
    refine Ends.iteLast (fun hc => ?_) (fun hc => ?_)
    · have hj0 : j = 0 := by simpa using hc
      subst hj0
      refine Ends.skip ⟨fun τ hτ => h.1 τ hτ ?_, h.2⟩
      by_contra hge
      have h9 : ((termIdx (τ 0) : Fin 10) : ℕ) = 9 := by have := (termIdx (τ 0)).isLt; omega
      have hmem : (0 : Fin (L + 1)) ∈ P0Levels τ := mem_filter.2 ⟨mem_univ _, (hterm9 _).1 h9⟩
      have := card_pos.2 ⟨_, hmem⟩; omega
    · have hjne : j ≠ 0 := by simpa using hc
      refine (hstep r (by omega) (Nat.one_le_iff_ne_zero.2 hjne) le_rfl (fun h => absurd rfl h) h).mono
        (by simp [hjne]; omega) ?_
      rintro _ ⟨_, _, rfl, h'⟩; exact ⟨fun τ hτ => h'.1 τ hτ (termIdx (τ 0)).isLt, h'.2⟩

end Light.Sec2
