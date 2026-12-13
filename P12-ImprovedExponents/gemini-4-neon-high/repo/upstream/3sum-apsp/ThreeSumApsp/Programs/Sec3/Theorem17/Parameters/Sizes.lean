module

public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Spec.Sec3.Theorem17.Parameters

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

def capPow (g t : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => if capPow g t i < t then capPow g t i * g else capPow g t i

theorem capPow_spec {g : ℕ} (hg : 1 ≤ g) (t i : ℕ) :
    (capPow g t i < t → capPow g t i = g ^ i) ∧ (t ≤ capPow g t i → t ≤ g ^ i) := by
  induction i with
  | zero => simp [capPow]
  | succ i ih =>
    dsimp only [capPow]; split_ifs with h
    · rw [ih.1 h, pow_succ]; exact ⟨fun _ => rfl, id⟩
    · exact ⟨fun h' => absurd h' h, fun _ => (ih.2 (not_lt.1 h)).trans (Nat.pow_le_pow_right hg (Nat.le_succ i))⟩

def powLtBody : Stmt :=
  .set 3 (k 0) ;; .set 4 (k 1) ;;
  .while (v 3 <' v 1) (.ite (v 4 <' v 2) (.set 4 (v 4 *' v 0)) .skip ;; .set 3 (v 3 +' k 1)) ;;
  .ite (v 4 <' v 2) (.set 0 (k 1)) (.set 0 (k 0))

theorem powLt_meets {μ : ℕ → ℤ} {pPow g e t : ℕ} (hP : P[pPow]? = some powLtBody) (hg : 1 ≤ g)
    (hword : ((t * g + e + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P pPow d [g, e, t] μ (16 * e + 14) fun r μ' => r = (if g ^ e < t then 1 else 0) ∧ μ' = μ := by
  refine .of_body hP ?_
  push_cast at hword; have htg : (0 : ℤ) ≤ (t : ℤ) * g := by positivity
  light_set (0 : ℕ); light_set (1 : ℕ)
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [g, e, t, i, (capPow g t i : ℕ)], μ⟩) e
    (by simp [capPow]) (fun i _ hi hσ => by
      subst hσ; dsimp only [capPow]; generalize capPow g t i = c
      by_cases hlt : c < t
      · have hmul : (c : ℤ) * g ≤ t * g := by exact_mod_cast Nat.mul_le_mul_right g hlt.le
        have hmul0 : (0 : ℤ) ≤ (c : ℤ) * g := by positivity
        exact ⟨by light_side, by light_side, by light_side [hlt], by simp [update_frame_setLocal, hlt]⟩
      · exact ⟨by light_side, by light_side, by simp [abs_le, hlt]; omega, by simp [update_frame_setLocal, hlt]⟩)
    (fun _ hσ => by
      subst hσ
      have hiff : capPow g t e < t ↔ g ^ e < t :=
        let ⟨hl, hh⟩ := capPow_spec hg t e; ⟨fun h => hl h ▸ h, fun h => not_le.1 fun hc => absurd (hh hc) (not_le.2 h)⟩
      exact ⟨by light_side, by light_side, Ends.iteLast
        (fun h => Ends.setTo 1 (by simp [hiff.1 (by simpa using h)]) (hT := by simp; omega))
        (fun h => Ends.setTo 0 (by simp [show ¬ g ^ e < t from fun h' => h (by simpa using hiff.2 h')]) (hT := by simp; omega))
        (hT := by simp; omega)⟩) le_rfl) (by simp; omega)

def rootCeilBody (pPow : ℕ) : Stmt :=
  .set 2 (k 1) ;; .call pPow [v 2, v 0, v 1] 3 ;;
  .while (v 3 =' k 1) (.set 2 (v 2 +' k 1) ;; .call pPow [v 2, v 0, v 1] 3) ;; .set 0 (v 2)

def tRootCeil (e t : ℕ) : ℕ := rootCeil e t * (16 * e + 27)

theorem rootCeil_meets {μ : ℕ → ℤ} {pRoot pPow e t : ℕ} (hR : P[pRoot]? = some (rootCeilBody pPow))
    (hP : P[pPow]? = some powLtBody) (he : e ≠ 0) (ht : 1 ≤ t)
    (hword : ((t * rootCeil e t + e + 1 : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim P pRoot d [e, t] μ (tRootCeil e t) fun r μ' => r = (rootCeil e t : ℕ) ∧ μ' = μ := by
  refine .of_body hR ?_
  have key : ∀ g, g ^ e < t ↔ g < rootCeil e t := fun g => by rw [← not_le, ← not_le, rootCeil_le_iff he ht]
  have hpos : 1 ≤ rootCeil e t := Nat.succ_le_succ (Nat.zero_le _)
  unfold tRootCeil; generalize rootCeil e t = G at key hpos hword
  obtain ⟨y, rfl⟩ : ∃ y, G = y + 1 := ⟨G - 1, by omega⟩
  have hyt : y + 1 ≤ t * (y + 1) := Nat.le_mul_of_pos_left _ ht
  have test : ∀ g, 1 ≤ g → g ≤ y + 1 → Meets lim P pPow (d + 1) [g, e, t] μ (16 * e + 14)
      fun r μ' => r = (if g < y + 1 then 1 else 0) ∧ μ' = μ := fun g hg hgy => by
    have := Nat.mul_le_mul_left t hgy
    simpa only [key] using powLt_meets hP hg ((Int.ofNat_le.2 (show t * g + e + 1 ≤ t * (y + 1) + e + 1 by omega)).trans hword)
  light_set (1 : ℕ); light_call (test 1 le_rfl hpos) with _ μ' ⟨rfl, hμ⟩; rw [hμ]
  refine Ends.next _ (Ends.whileConst
    (fun i σ => σ = ⟨frame [e, t, (i + 1 : ℕ), if i + 1 < y + 1 then 1 else 0], μ⟩) y (16 * e + 23) (by simp)
    (fun i _ hi hσ => by
      subst hσ
      exact ⟨by light_side, by simp [hi], Ends.setToThen (i + 1 + 1 : ℕ)
        (Ends.callTo (test (i + 1 + 1) (by omega) (by omega)) fun _ _ ⟨h1, h2⟩ => by simp [h1, h2])⟩)
    (fun _ hσ => by subst hσ; exact ⟨by light_side, by simp, Ends.setTo (y + 1 : ℕ) (by simp) (hT := by simp; ring_nf; omega)⟩)
    le_rfl) (by simp; ring_nf; omega)

theorem rootCeil_succ {e : ℕ} (he : e ≠ 0) (t : ℕ) : rootCeil e (t + 1) = rootFloor e t + 1 := by
  have h : ∀ g, rootCeil e (t + 1) ≤ g ↔ rootFloor e t + 1 ≤ g := fun g => by
    rw [rootCeil_le_iff he (by omega), Nat.succ_le_iff, Nat.succ_le_iff, ← not_le, ← not_le, le_rootFloor_iff he]
  exact le_antisymm ((h _).2 le_rfl) ((h _).1 le_rfl)

def queryCapNatBody : Stmt :=
  .set 2 (v 0 *' v 0 *' v 0 *' v 0) ;; .set 3 (k 0) ;;
  .while ((v 3 +' k 1) *' (v 3 +' k 1) *' v 1 ≤' v 2) (.set 3 (v 3 +' k 1)) ;; .set 0 (v 3)

def tQueryCapNat (n D : ℕ) : ℕ := 18 * queryCapNat n D + 26

theorem queryCapNat_meets {μ : ℕ → ℤ} {q n D : ℕ} (hP : P[q]? = some queryCapNatBody) (hD : 1 ≤ D)
    (hword : ((4 * n ^ 4 + D + 2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P q d [n, D] μ (tQueryCapNat n D) fun r μ' => r = (queryCapNat n D : ℕ) ∧ μ' = μ := by
  refine .of_body hP ?_
  have test : ∀ c : ℕ, c + 1 ≤ queryCapNat n D ↔ ((c : ℤ) + 1) * ((c : ℤ) + 1) * D ≤ ((n ^ 4 : ℕ) : ℤ) :=
    fun c => (queryCapNat_succ_le_iff hD c).trans (by exact_mod_cast Iff.rfl)
  have hmax := queryCapNat_succ_sq_mul_le (n := n) hD
  have bounds : ∀ {c}, c ≤ queryCapNat n D → (c : ℤ) + 1 ≤ ((c : ℤ) + 1) * ((c : ℤ) + 1) ∧
      ((c : ℤ) + 1) * ((c : ℤ) + 1) ≤ ((c : ℤ) + 1) * ((c : ℤ) + 1) * D ∧
      ((c : ℤ) + 1) * ((c : ℤ) + 1) * D ≤ 4 * ((n ^ 4 : ℕ) : ℤ) + D := fun {c} hc =>
    ⟨by exact_mod_cast Nat.le_mul_of_pos_right (c + 1) (Nat.succ_pos c),
     by exact_mod_cast Nat.le_mul_of_pos_right ((c + 1) * (c + 1)) hD,
     by exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))).trans hmax⟩
  unfold tQueryCapNat; generalize queryCapNat n D = C at test bounds
  rw [show ((4 * n ^ 4 + D + 2 : ℕ) : ℤ) = 4 * ((n ^ 4 : ℕ) : ℤ) + D + 2 by push_cast; ring] at hword
  have hsq : (n : ℤ) * n ≤ ((n ^ 4 : ℕ) : ℤ) := by exact_mod_cast (show n * n ≤ n ^ 4 by rw [show n ^ 4 = n * n * (n * n) by ring]; exact Nat.le_mul_self _)
  have hcube : (n : ℤ) * n * n ≤ ((n ^ 4 : ℕ) : ℤ) := by exact_mod_cast (show n * n * n ≤ n ^ 4 by rw [show n ^ 4 = n * n * (n * n) by ring]; exact Nat.mul_le_mul_left _ (Nat.le_mul_self _))
  have hfour : (n : ℤ) * n * n * n = ((n ^ 4 : ℕ) : ℤ) := by push_cast; ring
  have hsq0 : (0 : ℤ) ≤ (n : ℤ) * n := by positivity
  have hcube0 : (0 : ℤ) ≤ (n : ℤ) * n * n := by positivity
  generalize ((n ^ 4 : ℕ) : ℤ) = N at *
  light_set N using hfour; light_set (0 : ℕ)
  exact Ends.next _ (Ends.whileBlock (fun c σ => σ = ⟨frame [n, D, N, c], μ⟩) C (by simp)
    (fun c _ hc hσ => by subst hσ; have := bounds hc.le; have := (test c).1 hc; exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩)
    (fun _ hσ => by subst hσ; have := bounds le_rfl; have := mt (test C).2 (Nat.not_succ_le_self C); exact ⟨by light_side, by light_side, Ends.setTo C (by simp)⟩) le_rfl)

def ceilDivBody : Stmt :=
  .set 2 (k 0) ;; .set 3 (k 0) ;; .while (v 3 <' v 0) (.set 3 (v 3 +' v 1) ;; .set 2 (v 2 +' k 1)) ;; .set 0 (v 2)

def tCeilDiv (a b : ℕ) : ℕ := 12 * (a ⌈/⌉ b) + 10

theorem ceilDiv_meets {μ : ℕ → ℤ} {q a b : ℕ} (hP : P[q]? = some ceilDivBody) (hb : 1 ≤ b)
    (hword : ((a + b + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P q d [a, b] μ (tCeilDiv a b) fun r μ' => r = (a ⌈/⌉ b : ℕ) ∧ μ' = μ := by
  refine .of_body hP ?_
  have test : ∀ i, i < a ⌈/⌉ b ↔ i * b < a := fun _ => Nat.lt_ceilDiv_iff hb
  unfold tCeilDiv; generalize a ⌈/⌉ b = q at test
  light_set (0 : ℕ); light_set (0 : ℕ)
  exact Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [a, b, i, (i * b : ℕ)], μ⟩) q (by simp)
    (fun i _ hi hσ => by
      subst hσ; have hlt := (test i).1 hi; have hle : i ≤ i * b := Nat.le_mul_of_pos_right i hb
      rw [Nat.succ_mul]; generalize i * b = m at hlt hle
      exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩)
    (fun _ hσ => by subst hσ; have hnot := mt (test q).2 (lt_irrefl q); generalize q * b = m at hnot; exact ⟨by light_side, by light_side, Ends.setTo q (by simp)⟩) le_rfl)

end Light.Sec3
