module

public import ThreeSumApsp.Lang.Lib.ArrayAt
public import ThreeSumApsp.Lang.Lib.Pass
public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Spec.Sec3.Theorem17.Cyclic

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

def vlinBody : Stmt := pass 5 (v 3) (v 0) (M (v 1 +' v 5) +' v 4 *' M (v 2 +' v 5))

def vlinList (s : ℤ) (A B : List ℤ) : List ℤ := List.zipWith (fun x y => x + s * y) A B

theorem vlinList_one (A B : List ℤ) : vlinList 1 A B = vadd A B := by simp [vlinList, vadd]

theorem vlinList_neg_one (A B : List ℤ) : vlinList (-1) A B = vsub A B := by
  unfold vlinList vsub; congr 1; funext x y; ring

structure VlinPre (lim : Limits) (μ : ℕ → ℤ) (dst a b n : ℕ) (s V : ℤ) (A B : List ℤ) : Prop where
  opA : ArrayAt μ a A n V lim.space
  opB : ArrayAt μ b B n V lim.space
  sign : |s| ≤ 1
  word : 2 * V ≤ lim.word := by light_arith
  space : dst + n ≤ lim.space := by light_arith
  apartA : dst = a ∨ dst + n ≤ a ∨ a + n ≤ dst := by light_arith
  apartB : dst + n ≤ b ∨ b + n ≤ dst := by light_arith

theorem vlin_meets {μ : ℕ → ℤ} {pVlin dst a b n : ℕ} {s V : ℤ} {A B : List ℤ}
    (hP : P[pVlin]? = some vlinBody) (hw : (lim.space : ℤ) ≤ lim.word) (pre : VlinPre lim μ dst a b n s V A B) :
    Meets lim P pVlin d [dst, a, b, n, s] μ (23 * n + 6) fun _ μ' =>
      Seg μ' dst (vlinList s A B) ∧ SameOutside μ μ' dst n := by
  refine Meets.of_body hP ?_
  light_facts pre pre.opA pre.opB
  refine Ends.pass (x := 3) (y := 0) (dst := dst) (n := n) (fun j => A.getD j 0 + s * B.getD j 0)
    (fun j hj => by
      have hreadA : wrote μ dst (fun j => A.getD j 0 + s * B.getD j 0) j (a + j) = A.getD j 0 := (wrote_rest (by omega)).trans (pre.opA.read hj)
      have hreadB : wrote μ dst (fun j => A.getD j 0 + s * B.getD j 0) j (b + j) = B.getD j 0 := (wrote_rest (by omega)).trans (pre.opB.read hj)
      have hx := abs_le.1 (pre.opA.read hj ▸ pre.opA.abs_read_le hj)
      have hsy_abs : |s * B.getD j 0| ≤ V := (abs_mul s _).symm ▸ (mul_le_of_le_one_left (abs_nonneg _) pre.sign).trans (pre.opB.read hj ▸ pre.opB.abs_read_le hj)
      have hsy := abs_le.1 hsy_abs
      have hsy_mul : |s| * |B.getD j 0| ≤ V := (abs_mul s _).symm ▸ hsy_abs
      generalize A.getD j 0 = x at hreadA hx; generalize B.getD j 0 = y at hreadB hsy hsy_mul
      simp only [List.getD_eq_getElem?_getD] at hreadA hreadB
      simp [Limits.Addr, abs_le, hreadA, hreadB]; omega)
    ⟨fun i hi => by
      have hi' : i < n := by simp only [vlinList, List.length_zipWith] at hi; omega
      simp only [vlinList, List.getElem_zipWith]
      rw [wrote_done hi', List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)],
     by dsimp only; exact sameOutside_wrote (j := n) le_rfl⟩ hw pre.space rfl rfl

def convTerm (p : ℕ) (A B : List ℤ) (r i : ℕ) : ℤ :=
  A.getD i 0 * B.getD (if i ≤ r then r - i else r + p - i) 0

def convPartialSum (p : ℕ) (A B : List ℤ) (r j : ℕ) : ℤ := ((List.range j).map (convTerm p A B r)).sum

theorem abs_convPartialSum_le {p : ℕ} {A B : List ℤ} {α β : ℤ} (leA : AbsLe A α) (leB : AbsLe B β)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (r j : ℕ) : |convPartialSum p A B r j| ≤ j * (α * β) := by
  simpa [convPartialSum] using List.abs_sum_map_le (List.range j) (convTerm p A B r) fun i _ => by
    rw [convTerm, abs_mul]; exact mul_le_mul (AbsLe.abs_getD_le hα leA _) (AbsLe.abs_getD_le hβ leB _) (abs_nonneg _) hα

def cconvBody : Stmt :=
  .for 4 (v 3) (
    (.set 6 (k 0) ;; .for 5 (v 3) (
      .ite (v 5 ≤' v 4) (.set 7 (v 4 -' v 5)) (.set 7 (v 4 +' v 3 -' v 5)) ;;
      .set 6 (v 6 +' M (v 1 +' v 5) *' M (v 2 +' v 7)))) ;;
    .store (v 0 +' v 4) (v 6))

structure CconvPre (lim : Limits) (μ : ℕ → ℤ) (a b p : ℕ) (α β : ℤ) (A B : List ℤ) : Prop where
  opA : ArrayAt μ a A p α lim.space
  opB : ArrayAt μ b B p β lim.space
  word : p * (α * β) ≤ lim.word
  nonnegA : 0 ≤ α := by light_arith
  nonnegB : 0 ≤ β := by light_arith
  room : 2 * p < lim.space := by light_arith

theorem cconv_meets {μ : ℕ → ℤ} {pCconv dst a b p : ℕ} {α β : ℤ} {A B : List ℤ}
    (hP : P[pCconv]? = some cconvBody) (hw : (lim.space : ℤ) ≤ lim.word) (pre : CconvPre lim μ a b p α β A B)
    (spaceDst : dst + p ≤ lim.space := by light_arith)
    (apartA : dst + p ≤ a ∨ a + p ≤ dst := by light_arith)
    (apartB : dst + p ≤ b ∨ b + p ≤ dst := by light_arith) :
    Meets lim P pCconv d [dst, a, b, p] μ (32 * p * p + 21 * p + 6) fun _ μ' =>
      Seg μ' dst (cconv p A B) ∧ SameOutside μ μ' dst p := by
  refine Meets.of_body hP ?_
  have room := pre.room
  unfold cconvBody
  refine Ends.for (fun r σ => ∃ (i s t : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [dst, a, b, p, r, i, s, t], μ'⟩ ∧
      (∀ e < r, μ' (dst + e) = convPartialSum p A B e p) ∧ SameOutside μ μ' dst p) p (32 * p + 13)
    ⟨0, 0, 0, μ, congrArg (fun l => State.mk l μ) ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 3).symm),
      fun _ he => absurd he (by omega), .refl⟩
    (fun r _ hr _ ⟨i0, s0, t0, μ', hσ, filled, rest⟩ => by
      subst hσ
      have opA := pre.opA.keep; have opB := pre.opB.keep
      light_facts opA opB
      have hα := pre.nonnegA; have hβ := pre.nonnegB; have hword := pre.word
      have hentry : Ends lim P d (.set 6 (k 0) ;; .for 5 (v 3) (
            .ite (v 5 ≤' v 4) (.set 7 (v 4 -' v 5)) (.set 7 (v 4 +' v 3 -' v 5)) ;;
            .set 6 (v 6 +' M (v 1 +' v 5) *' M (v 2 +' v 7))))
          ⟨frame [dst, a, b, p, r, i0, s0, t0], μ'⟩ (32 * p + 8)
          fun σ' => ∃ t, σ' = ⟨frame [dst, a, b, p, r, p, convPartialSum p A B r p, t], μ'⟩ := by
        light_set 0
        refine Ends.for (fun i σ => ∃ t, σ = ⟨frame [dst, a, b, p, r, i, convPartialSum p A B r i, t], μ'⟩) p 24
          ⟨t0, by simp [update_frame_setLocal, convPartialSum]⟩
          (fun i _ hi _ ⟨t, hσ⟩ => by
            subst hσ
            have hreadA := opA.read hi
            have hterm : |convTerm p A B r i| ≤ α * β := by
              rw [convTerm, abs_mul]; exact mul_le_mul (AbsLe.abs_getD_le hα opA.bound _) (AbsLe.abs_getD_le hβ opB.bound _) (abs_nonneg _) hα
            have hterm' := abs_le.1 hterm
            have hsum := abs_le.1 (abs_convPartialSum_le (p := p) opA.bound opB.bound hα hβ r (i + 1))
            have hfits : ((i + 1 : ℕ) : ℤ) * (α * β) ≤ lim.word := (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (mul_nonneg hα hβ)).trans hword
            have hone : α * β ≤ ((i + 1 : ℕ) : ℤ) * (α * β) := le_mul_of_one_le_left (mul_nonneg hα hβ) (by push_cast; omega)
            have hsucc : convPartialSum p A B r (i + 1) = convPartialSum p A B r i + convTerm p A B r i := List.sum_range_succ _ _
            rw [hsucc] at hsum
            have add : ∀ j < p, convTerm p A B r i = A.getD i 0 * B.getD j 0 →
                Ends lim P d (.set 6 (v 6 +' M (v 1 +' v 5) *' M (v 2 +' v 7)))
                  ⟨frame [dst, a, b, p, r, i, convPartialSum p A B r i, j], μ'⟩ 12
                  fun σ' => σ'.loc 5 = i ∧ ∃ t', { σ' with loc := Function.update σ'.loc 5 (i + 1) } =
                    ⟨frame [dst, a, b, p, r, (i + 1 : ℕ), convPartialSum p A B r (i + 1), t'], μ'⟩ := by
              intro j hj hc; have hreadB := opB.read hj
              rw [hsucc]; rw [hc] at hterm' hsum ⊢
              generalize A.getD i 0 = x at hreadA hterm' hsum; generalize B.getD j 0 = y at hreadB hterm' hsum
              exact Ends.setTo (convPartialSum p A B r i + x * y) ⟨by simp, j, by simp [update_frame_setLocal]⟩ (by light_side [hreadA, hreadB])
            refine Ends.next 12 (Ends.iteLast (fun hc => ?_) fun hc => ?_)
            · have hir : i ≤ r := by simpa using hc
              exact Ends.setTo (r - i : ℕ) (add _ (by omega) (by rw [convTerm, if_pos hir]))
            · have hir : ¬ i ≤ r := by simpa using hc
              exact Ends.setTo (r + p - i : ℕ) (add _ (by omega) (by rw [convTerm, if_neg hir])))
          (fun _ _ h => h) (fun _ _ _ _ ⟨_, hσ⟩ => by subst hσ; simp)
      refine Ends.next (32 * p + 8) (hentry.mono le_rfl fun _ ⟨t', hσ'⟩ => by
        subst hσ'
        have hsum := abs_le.1 (abs_convPartialSum_le (p := p) opA.bound opB.bound hα hβ r p)
        exact Ends.storeTo (dst + r) (convPartialSum p A B r p)
          ⟨by simp, p, convPartialSum p A B r p, t', Function.update μ' (dst + r) (convPartialSum p A B r p),
            by simp [update_frame_setLocal], fun e he => by
              rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
              · exact (Function.update_of_ne (by omega) _ _).trans (filled e he)
              · exact Function.update_self ..,
            rest.update ⟨by omega, by omega⟩ _⟩))
    (fun _ _ ⟨_, _, _, μ', hσ, filled, rest⟩ => hσ ▸ ⟨fun e he => by
      have he' : e < p := by simpa [cconv] using he
      simp only [cconv, List.getElem_map, List.getElem_range]; exact filled e he', rest⟩)
    (fun _ _ _ _ ⟨_, _, _, _, hσ, _⟩ => by subst hσ; simp)

end Light.Sec3
