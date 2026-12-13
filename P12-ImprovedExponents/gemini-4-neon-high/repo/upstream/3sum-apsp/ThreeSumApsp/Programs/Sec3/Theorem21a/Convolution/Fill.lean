module

public import ThreeSumApsp.Lang.Lib.NextPair
public import ThreeSumApsp.Lang.Lib.Pass
public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Spec.Sec3.Theorem21a.Convolution

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

def putStmt (ze : Expr) (f dst : ℕ) (neg : Bool) : Stmt :=
  .set 11 ze ;; .set 12 (v f) ;;
  .ite (v 11 <' k 0) .skip (.ite (v 11 <' v 1) (.set 12 (M (v 4 +' v 11))) .skip) ;;
  .store (v dst +' v 10) (if neg then k 0 -' v 12 else v 12)

def fillRound : Stmt :=
  (putStmt (v 10) 3 5 false ;;
   putStmt (v 9 *' v 0 +' v 2 -' v 8) 3 6 false ;;
   putStmt ((v 8 +' v 9) *' v 0 +' v 2) 13 7 true) ;;
  .set 10 (v 10 +' k 1) ;; nextPair 8 9 0

def convFillBody : Stmt :=
  .set 13 (k 0 -' v 3) ;; .set 14 (v 0 *' v 0) ;; .set 8 (k 0) ;; .set 9 (k 0) ;; .set 10 (k 0) ;;
  .while (v 10 <' v 14) fillRound

def convFillTime (t : ℕ) : ℕ := 106 * (t * t) + 18

namespace ConvFill

structure Args : Type where
  (t N s : ℕ)
  F : ℤ
  (x ab bc ac : ℕ)
  X : List ℤ

structure Ctx (lim : Limits) (μ : ℕ → ℤ) (A : Args) (V : ℕ) : Prop where
  side : 1 ≤ A.t
  addr : (lim.space : ℤ) ≤ lim.word
  input : Seg μ A.x A.X
  len : A.X.length = A.N
  belowAB : A.x + A.N ≤ A.ab
  belowBC : A.ab + A.t * A.t ≤ A.bc
  belowAC : A.bc + A.t * A.t ≤ A.ac
  space : A.ac + A.t * A.t ≤ lim.space
  inputLe : AbsLe A.X V
  fillerLe : |A.F| ≤ V
  valueLe : (V : ℤ) ≤ lim.word
  indexLe : ((2 * (A.t * A.t) + A.s + 1 : ℕ) : ℤ) ≤ lim.word

structure Post (A : Args) (μ μ' : ℕ → ℤ) : Prop where
  segAB : Seg μ' A.ab (convAB A.t A.N A.F A.X)
  segBC : Seg μ' A.bc (convBC A.t A.N A.s A.F A.X)
  segAC : Seg μ' A.ac (convAC A.t A.N A.s A.F A.X)
  same : SameOutside μ μ' A.ab (A.ac + A.t * A.t - A.ab)

private def Args.idxBC (A : Args) (q : ℕ) : ℤ := ((q % A.t : ℕ) : ℤ) * A.t + A.s - ((q / A.t : ℕ) : ℤ)
private def Args.idxAC (A : Args) (q : ℕ) : ℤ := (((q / A.t : ℕ) : ℤ) + ((q % A.t : ℕ) : ℤ)) * A.t + A.s

private def Args.filled (A : Args) (μ : ℕ → ℤ) (q : ℕ) : ℕ → ℤ :=
  wrote (wrote (wrote μ A.ab (fun i => cellOr A.N A.F A.X i) q)
    A.bc (fun i => cellOr A.N A.F A.X (A.idxBC i)) q)
    A.ac (fun i => -cellOr A.N (-A.F) A.X (A.idxAC i)) q

private abbrev Args.locals (A : Args) (q : ℕ) (z w : ℤ) : List ℤ :=
  [A.t, A.N, A.s, A.F, A.x, A.ab, A.bc, A.ac, (q / A.t : ℕ), (q % A.t : ℕ), q, z, w, -A.F, (A.t * A.t : ℕ)]

private theorem put_runs {μ : ℕ → ℤ} {R : State → Prop} {N x : ℕ} {F : ℤ} {X : List ℤ}
    {l : List ℤ} {ze : Expr} {f dst : ℕ} {neg : Bool} (z : ℤ) (D q : ℕ)
    (h : R ⟨frame (setLocal (setLocal l 11 z) 12 (cellOr N F X z)),
      Function.update μ (D + q) (if neg then -cellOr N F X z else cellOr N F X z)⟩)
    (hseg : Seg μ x X) (hlen : X.length = N) (hspace : x + N ≤ lim.space) (haddr : (lim.space : ℤ) ≤ lim.word)
    (hD : D + q < lim.space) (hV : |cellOr N F X z| ≤ lim.word)
    (hze : ze.Gives lim ⟨frame l, μ⟩ z := by light_side)
    (hN : frame l 1 = N := by rfl) (hx : frame l 4 = x := by rfl) (hq : frame l 10 = q := by rfl)
    (hf : frame l f = F := by rfl) (hdst : frame l dst = D := by rfl)
    (hne : f ≠ 11 ∧ dst ≠ 11 ∧ dst ≠ 12 := by decide) :
    (putStmt ze f dst neg).Runs lim ⟨frame l, μ⟩ R := by
  rw [← update_frame_setLocal, ← update_frame_setLocal] at h
  generalize frame l = loc at *
  obtain ⟨hfI, hdI, hdV⟩ := hne; obtain ⟨hsafe, hval⟩ := hze
  have hst : (Stmt.store (v dst +' v 10) (if neg then k 0 -' v 12 else v 12)).Runs lim
      ⟨Function.update (Function.update loc 11 z) 12 (cellOr N F X z), μ⟩ R := by
    cases neg
    · exact ⟨by simp [hdI, hdV, hdst, hq, Limits.Addr, abs_le]; omega, by simpa [hdI, hdV, hdst, hq] using h⟩
    · rw [abs_le] at hV; exact ⟨by simp [hdI, hdV, hdst, hq, Limits.Addr, abs_le]; omega, by simpa [hdI, hdV, hdst, hq] using h⟩
  unfold putStmt
  refine .seq ⟨hsafe, .seq ⟨trivial, .seq ?_⟩⟩
  by_cases hneg : z < 0
  · rw [cellOr_of_not (by omega)] at hst; exact .ite_pos ⟨trivial, by simpa [hval, hfI, hf] using hst⟩ (by simpa [hval] using hneg) (by simp; omega)
  refine .ite_neg ?_ (by simpa [hval] using hneg) (by simp; omega)
  by_cases hlt : z < N
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hneg)
    rw [cellOr_of_lt rfl (by omega), ← hseg.getD (by omega)] at hst
    exact .ite_pos ⟨by simp [hval, hx, Limits.Addr, abs_le]; omega, by simpa [hval, hx] using hst⟩ (by simpa [hval, hN] using hlt) (by simp)
  · rw [cellOr_of_not (by omega)] at hst; exact .ite_neg ⟨trivial, by simpa [hval, hfI, hf] using hst⟩ (by simpa [hval, hN] using hlt) (by simp)

end ConvFill

open ConvFill in
theorem convFill_meets {p : ℕ} (hp : P[p]? = some convFillBody) {μ : ℕ → ℤ} {A : Args} {V : ℕ}
    (C : Ctx lim μ A V) :
    Meets lim P p d [A.t, A.N, A.s, A.F, A.x, A.ab, A.bc, A.ac] μ (convFillTime A.t)
      fun _ μ' => Post A μ μ' := by
  have hidx := C.indexLe; have hF := abs_le.1 (C.fillerLe.trans C.valueLe)
  have hBC := C.belowBC; have hAC := C.belowAC; have hspace := C.space; have hAB := C.belowAB; have hlen := C.len
  have hsame : ∀ q ≤ A.t * A.t, SameOutside μ (A.filled μ q) A.ab (A.ac + A.t * A.t - A.ab) := fun q hq b hb => by
    have off : ∀ dst, A.ab ≤ dst → dst ≤ A.ac → b < dst ∨ dst + q ≤ b := fun _ _ _ => by unfold Outside at hb; omega
    rw [Args.filled, wrote_rest (off _ (by omega) le_rfl), wrote_rest (off _ (by omega) (by omega)), wrote_rest (off _ le_rfl (by omega))]
  have hcell : ∀ z, |cellOr A.N A.F A.X z| ≤ lim.word ∧ |cellOr A.N (-A.F) A.X z| ≤ lim.word := fun z =>
    ⟨(abs_cellOr_le C.inputLe C.fillerLe z).trans C.valueLe,
     (abs_cellOr_le C.inputLe (by rw [abs_neg]; exact C.fillerLe) z).trans C.valueLe⟩
  refine .of_body hp ?_
  unfold convFillBody convFillTime
  light_set (-A.F); light_set (A.t * A.t : ℕ); light_set 0; light_set 0; light_set 0
  refine Ends.whileConst (fun q σ => ∃ z w : ℤ, σ = ⟨frame (A.locals q z w), A.filled μ q⟩) (A.t * A.t) fillRound.blockCost
    ⟨0, 0, by simp [Args.filled, wrote_zero, Args.locals]⟩
    (fun q _ hq ⟨z, w, hσ⟩ => by
      subst hσ
      have hside : A.t ≤ A.t * A.t := Nat.le_mul_self _
      have hrow : q / A.t < A.t := Nat.div_lt_of_lt_mul hq
      have hcol : q % A.t < A.t := Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by simp [h] at hq)
      have : (0 : ℤ) ≤ (q : ℤ) / A.t ∧ (q : ℤ) / A.t < A.t := by exact_mod_cast And.intro (Nat.zero_le _) hrow
      have : (0 : ℤ) ≤ (q : ℤ) % A.t ∧ (q : ℤ) % A.t < A.t := by exact_mod_cast And.intro (Nat.zero_le _) hcol
      have : (0 : ℤ) ≤ (q : ℤ) % A.t * A.t ∧ (q : ℤ) % A.t * A.t ≤ A.t * A.t := by exact_mod_cast And.intro (Nat.zero_le _) (Nat.mul_le_mul_right A.t hcol.le)
      have : (0 : ℤ) ≤ ((q : ℤ) / A.t + (q : ℤ) % A.t) * A.t ∧ ((q : ℤ) / A.t + (q : ℤ) % A.t) * A.t ≤ 2 * (A.t * A.t) := by
        exact_mod_cast And.intro (Nat.zero_le _) ((Nat.mul_le_mul_right A.t (show q / A.t + q % A.t ≤ 2 * A.t by omega)).trans_eq (Nat.mul_assoc ..))
      have hseg0 : Seg (A.filled μ q) A.x A.X := C.input.keep (by light_keep [hsame q hq.le])
      have hseg1 : Seg (Function.update (A.filled μ q) (A.ab + q) (cellOr A.N A.F A.X q)) A.x A.X := hseg0.update_out (Or.inr (by omega)) _
      have hseg2 : Seg (Function.update (Function.update (A.filled μ q) (A.ab + q) (cellOr A.N A.F A.X q)) (A.bc + q) (cellOr A.N A.F A.X (A.idxBC q))) A.x A.X :=
        hseg1.update_out (Or.inr (by omega)) _
      have hsucc : Function.update (Function.update (Function.update (A.filled μ q) (A.ab + q) (cellOr A.N A.F A.X q))
          (A.bc + q) (cellOr A.N A.F A.X (A.idxBC q))) (A.ac + q) (-cellOr A.N (-A.F) A.X (A.idxAC q)) = A.filled μ (q + 1) := by
        unfold Args.filled
        rw [update_wrote (by omega), update_wrote (by omega), wrote_succ, update_wrote (by omega), wrote_succ, wrote_succ]
      refine ⟨by light_side, by light_side, Ends.next _ (Ends.block (.seq (put_runs (q : ℤ) A.ab q
        (.seq (put_runs (A.idxBC q) A.bc q
          (put_runs (A.idxAC q) A.ac q (hsucc.symm ▸ Ends.setToThen ((q + 1 : ℕ) : ℤ)
            (Ends.nextPair ⟨_, _, rfl⟩ C.side (by omega) (by omega) rfl rfl rfl (hT := by simp [fillRound, nextPair]))
            (by light_side) (by simp [fillRound, nextPair]))
            hseg2 hlen (by omega) C.addr (by omega) (hcell _).2 (by light_side [Args.idxAC]))
          hseg1 hlen (by omega) C.addr (by omega) (hcell _).1 (by light_side [Args.idxBC])))
        hseg0 hlen (by omega) C.addr (by omega) (hcell _).1)) le_rfl) (by simp [fillRound, putStmt, nextPair])⟩)
    (fun _ ⟨z, w, hσ⟩ => by
      subst hσ
      exact ⟨by light_side, by light_side,
        ⟨fun i hi => by dsimp only; rw [length_convAB] at hi; rw [Args.filled, wrote_rest (by omega), wrote_rest (by omega), wrote_done hi]; simp [convAB],
         fun i hi => by dsimp only; rw [length_convBC] at hi; rw [Args.filled, wrote_rest (by omega), wrote_done hi]; simp [convBC, Args.idxBC],
         fun i hi => by dsimp only; rw [length_convAC] at hi; rw [Args.filled, wrote_done hi]; simp [convAC, Args.idxAC],
         hsame _ le_rfl⟩⟩)
    (by simp [fillRound, putStmt, nextPair]; omega)

end Light.Sec3
