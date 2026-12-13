module

public import ThreeSumApsp.Lang.Lib.Pass
public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Spec.Sec3.Theorem21b.NegativeTriangle

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

def affineBody : Stmt := pass 5 (v 0) (v 4) (v 2 *' M (v 1 +' v 5) +' v 3)

def prefDownRound : Stmt :=
  .set 5 (k 2 *' M (v 2 +' v 4)) ;;
  .ite (v 5 <' v 3)
    (.store (v 1 +' v 4) (k 2 *' M (v 1 +' v 4)) ;; .store (v 2 +' v 4) (v 5))
    (.store (v 1 +' v 4) (k 2 *' M (v 1 +' v 4) +' k 1) ;; .store (v 2 +' v 4) (v 5 -' v 3))

def prefDownBody : Stmt := .for 4 (v 0) prefDownRound

theorem affine_meets {p : ℕ} (hp : P[p]? = some affineBody) {μ : ℕ → ℤ} {src dst : ℕ} {m c : ℤ}
    {l : List ℤ} (hl : Seg μ src l) (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src + l.length ≤ lim.space) (hdst : dst + l.length ≤ lim.space)
    (hsep : src + l.length ≤ dst ∨ dst + l.length ≤ src)
    (hb : ∀ x ∈ l, |m * x| ≤ lim.word ∧ |m * x + c| ≤ lim.word) :
    Meets lim P p d [l.length, src, m, c, dst] μ (20 * l.length + 6) fun _ μ' =>
      Seg μ' dst (affL m c l) ∧ SameOutside μ μ' dst l.length := by
  refine .of_body hp (Ends.pass (fun i => m * l.getD i 0 + c) (fun j hj => ?_)
    (by dsimp only; exact ⟨seg_wrote_map (fun x => m * x + c) l, sameOutside_wrote le_rfl⟩) hw hdst rfl rfl)
  have hread : wrote μ dst (fun i => m * l.getD i 0 + c) j (src + j) = l[j] := (wrote_rest (by omega)).trans (hl j hj)
  obtain ⟨hfits, haddr⟩ := Limits.addr_of_lt hw (x := src + j) (by omega); push_cast at hfits haddr
  obtain ⟨hprod, hsum⟩ := hb _ (List.getElem_mem hj)
  have h1 : frame [(l.length : ℤ), src, m, c, dst] 1 = src := rfl
  have h2 : frame [(l.length : ℤ), src, m, c, dst] 2 = m := rfl
  have h3 : frame [(l.length : ℤ), src, m, c, dst] 3 = c := rfl
  light_norm [h1, h2, h3, toNat_natCast_add_natCast, hread, List.getD_eq_getElem _ _ hj]
  exact ⟨⟨⟨haddr, hfits⟩, hprod⟩, hsum⟩

private def prefMem (μ : ℕ → ℤ) (q r : ℕ) (Pw : ℤ) (Q R : List ℤ) (j : ℕ) : ℕ → ℤ :=
  wrote (wrote μ q (fun i => shiftQ Pw (Q.getD i 0) (R.getD i 0)) j) r (fun i => shiftR Pw (R.getD i 0)) j

structure PrefPre (lim : Limits) (μ : ℕ → ℤ) (q r : ℕ) (Pw : ℤ) (Q R : List ℤ) : Prop where
  segQ : Seg μ q Q
  segR : Seg μ r R
  len : R.length = Q.length
  space : (lim.space : ℤ) ≤ lim.word
  inQ : q + Q.length ≤ lim.space
  inR : r + Q.length ≤ lim.space
  apart : q + Q.length ≤ r ∨ r + Q.length ≤ q
  two_le : 2 ≤ lim.word
  fitsQ : ∀ x ∈ Q, |2 * x| ≤ lim.word ∧ |2 * x + 1| ≤ lim.word
  fitsR : ∀ x ∈ R, |2 * x| ≤ lim.word ∧ |2 * x - Pw| ≤ lim.word

theorem prefDown_meets {p : ℕ} (hp : P[p]? = some prefDownBody) {μ : ℕ → ℤ} {q r : ℕ} {Pw : ℤ}
    {Q R : List ℤ} (C : PrefPre lim μ q r Pw Q R) :
    Meets lim P p d [Q.length, q, r, Pw] μ (38 * Q.length + 6) fun _ μ' =>
      Seg μ' q (List.zipWith (shiftQ Pw) Q R) ∧ Seg μ' r (R.map (shiftR Pw)) ∧
        ∀ a, (a < q ∨ q + Q.length ≤ a) → (a < r ∨ r + Q.length ≤ a) → μ' a = μ a := by
  refine .of_body hp ?_
  have hlen := C.len; have hw := C.space; have hq := C.inQ; have hr := C.inR
  have hsep := C.apart; have h2 := C.two_le
  have hfits : (Q.length : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (Nat.le_add_left _ q).trans hq) hw
  refine Ends.forShape (fun j s μ' => ⟨frame [Q.length, q, r, Pw, j, s], μ'⟩)
    (fun j μ' => μ' = prefMem μ q r Pw Q R j) Q.length prefDownRound.blockCost 0
    (by rw [prefMem, wrote_zero, wrote_zero]) (fun j s _ hj hμ => ?_) (fun _ _ hμ => ?_)
    (first := by rw [update_frame_setLocal]; exact congrArg (State.mk · μ) (frame_append_zeros _ 1).symm)
    (hT := by simp [prefDownRound]; omega)
  · subst hμ
    have hreadQ : prefMem μ q r Pw Q R j (q + j) = Q.getD j 0 := ((wrote_rest (by omega)).trans (wrote_rest (by omega))).trans (C.segQ.getD hj 0)
    have hreadR : prefMem μ q r Pw Q R j (r + j) = R.getD j 0 := ((wrote_rest (by omega)).trans (wrote_rest (by omega))).trans (C.segR.getD (hlen ▸ hj) 0)
    obtain ⟨hQ2, hQ3⟩ := C.fitsQ _ (List.getD_eq_getElem Q 0 hj ▸ List.getElem_mem hj)
    obtain ⟨hR2, hR3⟩ := C.fitsR _ (List.getD_eq_getElem R 0 (hlen ▸ hj) ▸ List.getElem_mem (hlen ▸ hj))
    have hnext : Function.update (Function.update (prefMem μ q r Pw Q R j) (q + j)
        (shiftQ Pw (Q.getD j 0) (R.getD j 0))) (r + j) (shiftR Pw (R.getD j 0)) = prefMem μ q r Pw Q R (j + 1) := by
      unfold prefMem; rw [update_wrote (by omega), wrote_succ, wrote_succ]
    generalize Q.getD j 0 = x at hreadQ hQ2 hQ3 hnext
    generalize R.getD j 0 = y at hreadR hR2 hR3 hnext
    rw [abs_mul, abs_two] at hQ2 hR2; rw [abs_le] at hQ3 hR3; unfold prefDownRound
    refine Ends.setToThen (2 * y) (Ends.iteLast
      (fun hc => by
        have hc' : 2 * y < Pw := (by simpa using hc); rw [shiftQ, shiftR, if_pos hc', if_pos hc'] at hnext
        refine Ends.storeToThen (q + j) (2 * x) ?_ (by simp [Limits.Addr, abs_le, hreadQ]; omega)
        light_store (r + j) (2 * y); exact ⟨_, _, by rw [hnext]; rfl, rfl⟩)
      (fun hc => by
        have hc' : ¬ 2 * y < Pw := (by simpa using hc); rw [shiftQ, shiftR, if_neg hc', if_neg hc'] at hnext
        refine Ends.storeToThen (q + j) (2 * x + 1) ?_ (by simp [Limits.Addr, abs_le, hreadQ]; omega)
        light_store (r + j) (2 * y - Pw); exact ⟨_, _, by rw [hnext]; rfl, rfl⟩))
      (by simp [Limits.Addr, abs_le, hreadR]; omega)
  · subst hμ
    exact ⟨fun i hi => by
        have hi' : i < Q.length := (by simp at hi; omega)
        change prefMem μ q r Pw Q R Q.length (q + i) = _
        rw [prefMem, wrote_rest (by omega), wrote_done hi', List.getElem_zipWith, List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ (hlen ▸ hi')],
      fun i hi => by
        have hi' : i < Q.length := (by simp at hi; omega)
        change prefMem μ q r Pw Q R Q.length (r + i) = _
        rw [prefMem, wrote_done hi', List.getElem_map, List.getD_eq_getElem _ _ (hlen ▸ hi')],
      fun a ha hb => by dsimp only [prefMem]; exact (wrote_rest hb).trans (wrote_rest ha)⟩

end Light.Sec3
