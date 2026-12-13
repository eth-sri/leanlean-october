module

public import ThreeSumApsp.Lang.Lib.Sqrt
public import ThreeSumApsp.Lang.PolyBounded
public import ThreeSumApsp.Programs.Sec3.Theorem21a.Convolution.Fill
public import ThreeSumApsp.Programs.Tasks

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

def c3Round (pET pFill : ℕ) : Stmt :=
  .call pFill [v 4, v 0, v 5, v 9, v 2, v 3, v 3 +' v 8, v 3 +' k 2 *' v 8] 7 ;;
  .call pET [v 4, v 9, v 3, v 3 +' v 8, v 3 +' k 2 *' v 8, v 3 +' k 3 *' v 8] 7 ;;
  .ite (v 7 =' k 1) (.set 6 (k 1)) .skip

def c3Body (pET pSqrt pFill : ℕ) : Stmt :=
  .call pSqrt [v 0] 4 ;; .set 4 (v 4 +' k 1) ;; .set 8 (v 4 *' v 4) ;;
  .set 9 (k 2 *' v 1 +' k 1) ;; .set 6 (k 0) ;; .for 5 (k 2 *' v 4) (c3Round pET pFill) ;; .set 0 (v 6)

def c3RoundTime (T : ℕ → ℕ → ℕ) (t U : ℕ) : ℕ := convFillTime t + 40 + T t (2 * U + 1)

def c3Time (T : ℕ → ℕ → ℕ) (N U : ℕ) : ℕ :=
  18 * Nat.sqrt N + 41 + 2 * (Nat.sqrt N + 1) * (c3RoundTime T (Nat.sqrt N + 1) U + 10)

def c3Need (r : ℕ → ℕ → Need) (N U : ℕ) : Need where
  word := (r (Nat.sqrt N + 1) (2 * U + 1)).word + 3 * N + 2 * U +
    2 * ((Nat.sqrt N + 1) * (Nat.sqrt N + 1)) + 2 * (Nat.sqrt N + 1) + 5
  cells := 3 * ((Nat.sqrt N + 1) * (Nat.sqrt N + 1)) + (r (Nat.sqrt N + 1) (2 * U + 1)).cells
  depth := (r (Nat.sqrt N + 1) (2 * U + 1)).depth + 1

private def c3Inst (x : VecInst) (fr t s : ℕ) : TriInst :=
  ⟨t, 2 * x.U + 1, fr, fr + t * t, fr + 2 * (t * t), convAB t x.N (2 * x.U + 1) x.X,
    convBC t x.N s (2 * x.U + 1) x.X, convAC t x.N s (2 * x.U + 1) x.X⟩

private def c3Hit (x : VecInst) (t s : ℕ) : Prop :=
  (triOf t (c3Inst x 0 t s).AB (c3Inst x 0 t s).BC (c3Inst x 0 t s).AC).HasZeroTriangle

private abbrev c3Loc (x : VecInst) (fr t s : ℕ) (found res : ℤ) : List ℤ :=
  [x.N, x.U, x.a, fr, t, s, found, res, (t * t : ℕ), 2 * x.U + 1]

private theorem c3_spec {P R : Program} {pET pSqrt pFill : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
    (hsol : Solves etTask P pET T r) (hsqrt : (P ++ R)[pSqrt]? = some sqrtBody)
    (hfill : (P ++ R)[pFill]? = some convFillBody)
    {lim : Limits} {d : ℕ} {x : VecInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hok : (c3Need r x.N x.U).Ok lim fr d) :
    Ends lim (P ++ R) d (c3Body pET pSqrt pFill) ⟨frame [(x.N : ℤ), x.U, x.a, fr], μ⟩
      (c3Time T x.N x.U) fun σ' => σ'.loc 0 = flag (Convolution3SUM (vecOf x.N x.X)) ∧ Kept μ σ'.mem fr := by
  have hroot : Nat.sqrt x.N ≤ x.N := Nat.sqrt_le_self _
  have hlenLt : x.N < (Nat.sqrt x.N + 1) * (Nat.sqrt x.N + 1) := Nat.lt_succ_sqrt x.N
  have hword : ((r (Nat.sqrt x.N + 1) (2 * x.U + 1)).word : ℤ) + 3 * x.N + 2 * x.U +
      2 * ((Nat.sqrt x.N + 1 : ℕ) * (Nat.sqrt x.N + 1 : ℕ)) + 2 * (Nat.sqrt x.N + 1 : ℕ) + 5 ≤ lim.word := by
    have := hok.word; simp only [c3Need] at this; push_cast at this ⊢; omega
  have hcells := hok.cells; have haddr := hok.space; have hdepth := hok.depth
  simp only [c3Need] at hcells hdepth
  unfold c3Time; obtain ⟨t, ht⟩ : ∃ t, t = Nat.sqrt x.N + 1 := ⟨_, rfl⟩
  rw [← ht] at hlenLt hword hcells hdepth ⊢
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h => by simp [h] at hlenLt
  have harea := mul_self_nonneg (t : ℤ)
  have hXle : AbsLe x.X ((2 * x.U + 1 : ℕ) : ℤ) := fun e he => (hpre.le e he).trans (by push_cast; omega)
  have hFille : |2 * (x.U : ℤ) + 1| ≤ ((2 * x.U + 1 : ℕ) : ℤ) := by rw [abs_of_nonneg (by positivity)]; push_cast; exact le_rfl
  unfold c3Body
  light_call (sqrt_meets (K := x.N) hsqrt μ (by push_cast; omega)) with _ μ₀ ⟨rfl, hμ⟩
  obtain rfl := hμ.symm
  light_set t; light_set (t * t : ℕ); light_set (2 * (x.U : ℤ) + 1); light_set 0
  refine Ends.next _ (Ends.for (fun s σ => ∃ (res : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame (c3Loc x fr t s (flag (∃ s' < s, c3Hit x t s')) res), μ'⟩ ∧ Kept μ μ' fr)
    (2 * t) (c3RoundTime T t x.U)
    ⟨0, μ, by simp [update_frame_setLocal, c3Loc, flag_of_not], SameOn.refl⟩
    (fun s _ hs _ ⟨res, μ', hσ, hk⟩ => by
      subst hσ; unfold c3Round c3RoundTime
      let fa : ConvFill.Args := ⟨t, x.N, s, 2 * x.U + 1, x.a, fr, fr + t * t, fr + 2 * (t * t), x.X⟩
      refine Ends.callToThen (T' := convFillTime t) (convFill_meets hfill (A := fa) (V := 2 * x.U + 1)
        ⟨ht1, haddr, hpre.seg.of_sameOn hk fun _ _ => by have := hpre.below; have := hpre.len; omega,
          hpre.len, hpre.below, le_rfl, by simp only [fa]; omega, by simp only [fa]; omega,
          hXle, hFille, by push_cast; omega, by simp only [fa]; push_cast; omega⟩) ?_ (by light_side [fa])
      rintro - μ₁ hpost
      refine Ends.callToThen (T' := T t (2 * x.U + 1)) (hsol.meets R (c3Inst x fr t s) (fr + 3 * (t * t))
        ⟨ht1, by simp [c3Inst], by simp [c3Inst], by simp [c3Inst], by simp [c3Inst],
          hpost.segAB, hpost.segBC, hpost.segAC, abs_convAB_le hXle hFille, abs_convBC_le hXle hFille, abs_convAC_le hXle hFille,
          by simp only [c3Inst]; omega, by simp only [c3Inst]; omega, by simp only [c3Inst]; omega⟩
        ⟨by simp only [etTask, c3Inst]; omega, by simp only [etTask, c3Inst]; omega, haddr, by simp only [etTask, c3Inst]; omega⟩) ?_ (by light_side [etTask, c3Inst])
      rintro res' μ₂ ⟨hres, hk₂⟩
      replace hres : res' = flag (c3Hit x t s) := hres
      have hkept : Kept μ μ₂ fr := (hk.then hpost.same fun _ hb => ⟨hb, Or.inl hb⟩).then hk₂ fun _ hb => ⟨hb, by omega⟩
      exact Ends.iteLast
        (fun hyes => Ends.setTo 1 ⟨rfl, res', μ₂, by rw [flag_of (Nat.exists_lt_succ_right.2 (Or.inr (flag_eq_one_iff.1 (by simpa [hres] using hyes))))]; simp [update_frame_setLocal, c3Loc], hkept⟩)
        (fun hno => Ends.skip ⟨rfl, res', μ₂, by rw [flag_congr (Nat.exists_lt_succ_right.trans (or_iff_left fun hit => hno (by simp [hres, flag_of hit])))]; simp [update_frame_setLocal, c3Loc], hkept⟩))
    (fun _ _ ⟨_, _, hσ, hk⟩ => by
      subst hσ
      exact Ends.setTo (flag (∃ s' < 2 * t, c3Hit x t s'))
        ⟨flag_congr (convolution3SUM_vecOf_iff hpre.N_pos hlenLt (by positivity) hpre.le).symm, hk⟩)
    (fun _ _ _ _ ⟨_, _, hσ, _⟩ => by subst hσ; exact ⟨by light_side, by simp⟩) (hT := le_rfl))

theorem isHost_c3 : IsHost etTask c3Task c3Time c3Need :=
  ⟨fun P p T r hsol => ⟨[sqrtBody, convFillBody, c3Body p P.length (P.length + 1)], P.length + 2,
    c3Body p P.length (P.length + 1), by simp, fun R lim d x μ fr hpre hok => by
      rw [List.append_assoc]; exact c3_spec hsol (by simp) (by simp) hpre hok⟩,
   fun _ hr => by unfold c3Need; poly_need [hr.word, hr.cells, hr.depth]⟩

end Light.Sec3
