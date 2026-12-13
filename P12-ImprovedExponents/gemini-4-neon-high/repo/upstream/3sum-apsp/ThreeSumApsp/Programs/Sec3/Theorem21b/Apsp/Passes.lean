module

public import ThreeSumApsp.Lang.Lib.Pass
public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Spec.Sec3.Theorem21b.RepeatedSquaring

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

def clipBody : Stmt :=
  .for 5 (v 0) (.ite (v 1 <' M (v 3 +' v 5)) (.store (v 4 +' v 5) (v 2)) (.store (v 4 +' v 5) (M (v 3 +' v 5))))

theorem clip_meets {p : ℕ} (hp : P[p]? = some clipBody) {μ : ℕ → ℤ} {src dst : ℕ} {thr INF : ℤ}
    {L : List ℤ} (hL : Seg μ src L) (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src + L.length ≤ lim.space) (hdst : dst + L.length ≤ lim.space)
    (hsep : src + L.length ≤ dst ∨ dst + L.length ≤ src) :
    Meets lim P p d [L.length, thr, INF, src, dst] μ (23 * L.length + 6) fun _ μ' =>
      Seg μ' dst (L.map (clip thr INF)) ∧ SameOutside μ μ' dst L.length := by
  refine .of_body hp (Ends.forFrame (fun j μ' => μ' = wrote μ dst (fun i => clip thr INF (L.getD i 0)) j)
    L.length wrote_zero.symm (fun j μ' hj hμ => by
      have hread : μ' (src + j) = L.getD j 0 := hμ ▸ (wrote_rest (by omega)).trans (hL.getD hj 0)
      have hnext : Function.update μ' (dst + j) (clip thr INF (L.getD j 0)) = _ := hμ ▸ wrote_succ
      generalize L.getD j 0 = x at hread hnext
      refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by light_side)
      · rw [clip, if_pos (by simpa [hread] using hc : thr < x)] at hnext; light_store (dst + j) INF; exact ⟨rfl, hnext⟩
      · rw [clip, if_neg (by simpa [hread] using hc : ¬ thr < x)] at hnext; light_store (dst + j) x using hread; exact ⟨rfl, hnext⟩)
    (fun _ hμ => hμ ▸ ⟨seg_wrote_map _ L, by dsimp only; exact sameOutside_wrote le_rfl⟩) (hT := by simp; omega))

def apInitBody : Stmt :=
  .set 6 (v 0 *' v 0) ;;
  .for 5 (v 6) (.ite (M (v 2 +' v 5) =' k 1) (.store (v 4 +' v 5) (M (v 3 +' v 5))) (.store (v 4 +' v 5) (v 1))) ;;
  .set 6 (v 4) ;;
  .for 5 (v 0) (.store (v 6) (k 0) ;; .set 6 (v 6 +' v 0 +' k 1))

private def apInitCell (INF : ℤ) (ADJ W : List ℤ) (q : ℕ) : ℤ :=
  if ADJ.getD q 0 = 1 then W.getD q 0 else INF

private def zeroedDiag (μ : ℕ → ℤ) (A n j : ℕ) : ℕ → ℤ :=
  fun a => if ∃ i < j, a = A + i * (n + 1) then 0 else μ a

theorem apInit_meets {p : ℕ} (hp : P[p]? = some apInitBody) {μ : ℕ → ℤ} {n adj w A : ℕ} {INF : ℤ}
    {ADJ W : List ℤ} (hn : 1 ≤ n) (lenADJ : ADJ.length = n * n) (lenW : W.length = n * n)
    (segADJ : Seg μ adj ADJ) (segW : Seg μ w W) (hw : (lim.space : ℤ) ≤ lim.word)
    (hadj : adj + n * n ≤ lim.space) (hwt : w + n * n ≤ lim.space)
    (hA : A + 2 * (n * n) ≤ lim.space) (sepADJ : adj + n * n ≤ A ∨ A + n * n ≤ adj)
    (sepW : w + n * n ≤ A ∨ A + n * n ≤ w) :
    Meets lim P p d [n, INF, adj, w, A] μ (23 * (n * n) + 17 * n + 18) fun _ μ' =>
      Seg μ' A (weightList n INF ADJ W) ∧ SameOutside μ μ' A (n * n) := by
  refine .of_body hp ?_
  have hnn : n ≤ n * n := Nat.le_mul_of_pos_left n hn
  have hword : (n : ℤ) * n ≤ lim.word := by exact_mod_cast (show ((n * n : ℕ) : ℤ) ≤ _ by omega)
  have hpos : 0 ≤ (n : ℤ) * n := by positivity
  unfold apInitBody
  light_set (n * n : ℕ)
  refine Ends.next _ (Ends.forFrame (fun j μ' => μ' = wrote μ A (apInitCell INF ADJ W) j)
    (n * n) wrote_zero.symm
    (fun j _ hj hμ => by
      subst hμ
      have hx : wrote μ A (apInitCell INF ADJ W) j (adj + j) = ADJ.getD j 0 := (wrote_rest (by omega)).trans (segADJ.getD (lenADJ ▸ hj) 0)
      have hy : wrote μ A (apInitCell INF ADJ W) j (w + j) = W.getD j 0 := (wrote_rest (by omega)).trans (segW.getD (lenW ▸ hj) 0)
      refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by light_side)
      · have hc' : ADJ.getD j 0 = 1 := by simpa [hx] using hc
        light_store (A + j) (W.getD j 0) using hy; exact ⟨rfl, by rw [← wrote_succ, apInitCell, if_pos hc']⟩
      · have hc' : ADJ.getD j 0 ≠ 1 := by simpa [hx] using hc
        light_store (A + j) INF; exact ⟨rfl, by rw [← wrote_succ, apInitCell, if_neg hc']⟩)
    (fun _ hμ => by
      subst hμ
      refine Ends.setToThen A (Ends.for (fun j σ => σ = ⟨frame [n, INF, adj, w, A, j, (A + j * (n + 1) : ℕ)],
          zeroedDiag (wrote μ A (apInitCell INF ADJ W) (n * n)) A n j⟩) n 9
        (by rw [show zeroedDiag (wrote μ A (apInitCell INF ADJ W) (n * n)) A n 0 = wrote μ A (apInitCell INF ADJ W) (n * n) from funext fun _ => by simp [zeroedDiag], Nat.zero_mul, Nat.add_zero]; exact congrArg (State.mk · _) (update_frame_setLocal _ _ _))
        (fun j _ hj _ hσ => by
          subst hσ
          have hrow := Nat.mul_add_le_mul hj (le_refl (n + 1)); rw [Nat.mul_succ n n] at hrow
          have hcast : (j : ℤ) * ((n : ℤ) + 1) = ((j * (n + 1) : ℕ) : ℤ) := by push_cast; ring
          light_store (A + j * (n + 1)) 0; light_set (A + j * (n + 1) + (n + 1) : ℕ)
          have hz : Function.update (zeroedDiag (wrote μ A (apInitCell INF ADJ W) (n * n)) A n j) (A + j * (n + 1)) 0 =
              zeroedDiag (wrote μ A (apInitCell INF ADJ W) (n * n)) A n (j + 1) :=
            funext fun a => by simp only [zeroedDiag, Nat.exists_lt_succ_right, Function.update_apply]; by_cases h : a = A + j * (n + 1) <;> simp [h]
          exact ⟨rfl, by rw [update_frame_setLocal, Nat.cast_succ, hz, Nat.succ_mul, Nat.add_assoc]; rfl⟩)
        (fun _ _ hσ => hσ ▸ ⟨fun q hq => by
          have hq' : q < n * n := by simpa [weightList] using hq
          have hdiag : (∃ i < n, A + q = A + i * (n + 1)) ↔ q / n = q % n :=
            ⟨fun ⟨i, hi, h⟩ => by obtain ⟨h1, h2⟩ := (Nat.eq_mul_succ_iff hi).1 (Nat.add_left_cancel h); rw [h1, h2],
             fun h => ⟨q % n, Nat.mod_lt_of_lt_mul hq', congrArg (A + ·) ((Nat.eq_mul_succ_iff (Nat.mod_lt_of_lt_mul hq')).2 ⟨h, rfl⟩)⟩⟩
          simp only [zeroedDiag, hdiag, wrote_done hq', weightList, List.getElem_map, List.getElem_range, apInitCell],
          fun a ha => by
            have hno : ¬ ∃ i < n, a = A + i * (n + 1) := by
              rintro ⟨i, hi, rfl⟩; have := Nat.mul_add_lt_mul hi hi; rw [Nat.mul_succ] at ha; simp only [Outside] at ha; omega
            simp only [zeroedDiag, hno, if_false]; exact sameOutside_wrote le_rfl a ha⟩)
        (fun _ _ _ _ hσ => hσ ▸ ⟨trivial, rfl⟩) (by omega) (by simp; omega)) (hT := by simp; omega))
    (hT := le_rfl)) (by simp; omega)

def apOutBody : Stmt :=
  .set 5 (v 3) ;;
  .for 4 (v 0) (
    .ite (M (v 2 +' v 4) =' v 1) (.store (v 5) (k 0) ;; .store (v 5 +' k 1) (k 0))
      (.store (v 5) (k 1) ;; .store (v 5 +' k 1) (M (v 2 +' v 4))) ;;
    .set 5 (v 5 +' k 2))

private def apOutCell (INF : ℤ) (L : List ℤ) (c : ℕ) : ℤ :=
  if L.getD (c / 2) 0 = INF then 0 else if c % 2 = 0 then 1 else L.getD (c / 2) 0

def PairsAt (μ' : ℕ → ℤ) (out : ℕ) (INF : ℤ) (L : List ℤ) : Prop :=
  ∀ i (hi : i < L.length), (L[i] = INF → μ' (out + 2 * i) = 0) ∧
    (L[i] ≠ INF → μ' (out + 2 * i) = 1 ∧ μ' (out + 2 * i + 1) = L[i])

theorem apOut_meets {p : ℕ} (hp : P[p]? = some apOutBody) {μ : ℕ → ℤ} {A out : ℕ} {INF : ℤ}
    {L : List ℤ} (hL : Seg μ A L) (hw : (lim.space : ℤ) ≤ lim.word)
    (hA : A + L.length ≤ lim.space) (hout : out + 2 * L.length ≤ lim.space)
    (hsep : A + L.length ≤ out ∨ out + 2 * L.length ≤ A) :
    Meets lim P p d [L.length, INF, A, out] μ (30 * L.length + 8) fun _ μ' =>
      PairsAt μ' out INF L ∧ SameOutside μ μ' out (2 * L.length) := by
  refine .of_body hp ?_
  unfold apOutBody
  light_set out
  refine Ends.for (fun j σ => σ = ⟨frame [L.length, INF, A, out, j, (out + 2 * j : ℕ)], wrote μ out (apOutCell INF L) (2 * j)⟩)
    L.length 22 (by rw [wrote_zero]; exact congrArg (State.mk · μ) (update_frame_setLocal _ _ _))
    (fun j _ hj _ hσ => by
      subst hσ
      have hread : wrote μ out (apOutCell INF L) (2 * j) (A + j) = L.getD j 0 := (wrote_rest (by omega)).trans (hL.getD hj 0)
      have hw2 : Function.update (Function.update (wrote μ out (apOutCell INF L) (2 * j)) (out + 2 * j)
          (if L.getD j 0 = INF then 0 else 1)) (out + 2 * j + 1) (if L.getD j 0 = INF then 0 else L.getD j 0) =
          wrote μ out (apOutCell INF L) (2 * (j + 1)) := by
        have he : apOutCell INF L (2 * j) = if L.getD j 0 = INF then 0 else 1 := by simp [apOutCell]
        have ho : apOutCell INF L (2 * j + 1) = if L.getD j 0 = INF then 0 else L.getD j 0 := by
          simp only [apOutCell, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega, one_ne_zero, if_false]
        rw [← he, wrote_succ, Nat.add_assoc, ← ho, wrote_succ]; rfl
      refine Ends.next 18 (Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by light_side))
      · have hc' : L.getD j 0 = INF := by simpa [hread] using hc
        light_store (out + 2 * j) 0; light_store (out + 2 * j + 1) 0
        exact Ends.setTo (out + 2 * (j + 1) : ℕ) ⟨rfl, by rw [if_pos hc', if_pos hc'] at hw2; rw [hw2, update_frame_setLocal, Nat.cast_succ]; rfl⟩
      · have hc' : L.getD j 0 ≠ INF := by simpa [hread] using hc
        light_store (out + 2 * j) 1; light_store (out + 2 * j + 1) (L.getD j 0) using Function.update_of_ne (by omega : A + j ≠ out + 2 * j), hread
        exact Ends.setTo (out + 2 * (j + 1) : ℕ) ⟨rfl, by rw [if_neg hc', if_neg hc'] at hw2; rw [hw2, update_frame_setLocal, Nat.cast_succ]; rfl⟩)
    (fun _ _ hσ => hσ ▸ ⟨fun i hi => by
      change (_ → wrote μ out (apOutCell INF L) (2 * L.length) (out + 2 * i) = 0) ∧
        (_ → wrote μ out (apOutCell INF L) (2 * L.length) (out + 2 * i) = 1 ∧ wrote μ out (apOutCell INF L) (2 * L.length) (out + 2 * i + 1) = L[i])
      rw [wrote_done (by omega), Nat.add_assoc, wrote_done (by omega), apOutCell, apOutCell,
        show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega, List.getD_eq_getElem _ _ hi]
      exact ⟨fun h => if_pos h, fun h => ⟨by simp [h], by simp [h]⟩⟩, sameOutside_wrote le_rfl⟩)
    (fun _ _ _ _ hσ => hσ ▸ ⟨trivial, rfl⟩) (by omega) (by simp; omega)

end Light.Sec3
