module

public import ThreeSumApsp.Programs.Sec2.Theorem5.Instance

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

open ThinArg

def bruteInner : Stmt :=
  .while (v 11 <' v Cols)
    (.set 14 (v 14 +' M (v 12) *' M (v 13)) ;; .set 12 (v 12 +' k 1) ;; .set 13 (v 13 +' v Rows) ;; .set 11 (v 11 +' k 1))

def bruteRound : Stmt :=
  .set 11 (k 0) ;; .set 12 (v AdrX +' M (v AdrWI +' v 10) *' v Cols) ;;
  .set 13 (v AdrY +' M (v AdrWJ +' v 10)) ;; .set 14 (k 0) ;;
  bruteInner ;; .store (v AdrOut +' v 10) (v 14) ;; .set 10 (v 10 +' k 1)

def thinBruteBody : Stmt := .while (v 10 <' v Wanted) bruteRound

private abbrev bruteLocs (x : ThinInst) (u : ℤ) (fr i t px py : ℕ) (s : ℤ) : List ℤ :=
  [(x.N : ℤ), x.D, x.w, u, x.x, x.y, x.wi, x.wj, x.out, fr, i, t, px, py, s]

private def brutePartial (N D : ℕ) (X Y : List ℤ) (I J n : ℕ) : ℤ :=
  ((List.range n).map fun t => X.getD (I * D + t) 0 * Y.getD (t * N + J) 0).sum

private theorem abs_bruteTerm_le {X Y : List ℤ} {U : ℕ} (hX : AbsLe X U) (hY : AbsLe Y U) (a b : ℕ) :
    |X.getD a 0 * Y.getD b 0| ≤ (U * U : ℕ) := by
  rw [abs_mul]; push_cast
  exact mul_le_mul (hX.abs_getD_le (by positivity) a) (hY.abs_getD_le (by positivity) b) (abs_nonneg _) (by positivity)

private theorem abs_brutePartial_le {N D : ℕ} {X Y : List ℤ} {U : ℕ} (hX : AbsLe X U) (hY : AbsLe Y U)
    (I J n : ℕ) : |brutePartial N D X Y I J n| ≤ n * (U * U : ℕ) := by
  induction n with
  | zero => simp [brutePartial]
  | succ n ih =>
    rw [show brutePartial N D X Y I J (n + 1) = brutePartial N D X Y I J n + X.getD (I * D + n) 0 * Y.getD (n * N + J) 0 by simp [brutePartial, List.range_succ]]
    calc |brutePartial N D X Y I J n + X.getD (I * D + n) 0 * Y.getD (n * N + J) 0|
        ≤ |brutePartial N D X Y I J n| + |X.getD (I * D + n) 0 * Y.getD (n * N + J) 0| := abs_add_le _ _
      _ ≤ n * (U * U : ℕ) + (U * U : ℕ) := add_le_add ih (abs_bruteTerm_le hX hY _ _)
      _ = ((n + 1 : ℕ) : ℤ) * (U * U : ℕ) := by push_cast; ring

theorem thinBrute_spec (std : Std lim) (x : ThinInst) (μ : ℕ → ℤ) (fr : ℕ) (u : ℤ)
    (hpre : x.Pre μ fr) (hsp : fr + x.N + 1 ≤ lim.space) (hword : ((x.D * (x.U * x.U) : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d thinBruteBody ⟨frame [(x.N : ℤ), x.D, x.w, u, x.x, x.y, x.wi, x.wj, x.out, fr], μ⟩
      (40 * ((x.w + 1) * (x.D + 1))) fun σ' => thinTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  have hw := std.space_le; have h100 := std.const_le
  have hbelow := And.intro hpre.belowX (And.intro hpre.belowY (And.intro hpre.belowWI (And.intro hpre.belowWJ hpre.belowOut)))
  have hND : x.N ≤ x.D * x.N := Nat.le_mul_of_pos_left _ hpre.D_pos
  unfold thinBruteBody
  refine Ends.whileConst (fun i σ => ∃ (t px py : ℕ) (s : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame (bruteLocs x u fr i t px py s), μ'⟩ ∧
      (∀ j < i, μ' (x.out + j) = thinEntry x.N x.D x.X x.Y (thinI x j) (thinJ x j)) ∧
      SameOutside μ μ' x.out x.w) x.w (24 * x.D + 33)
    ⟨0, 0, 0, 0, μ, by rw [← frame_append_zeros _ 5]; rfl, fun _ hj => absurd hj (by omega), SameOutside.refl⟩
    (fun i σ hi ⟨t, px, py, s, μ', hσ, hdone, hfr⟩ => ?_)
    (fun _ ⟨_, _, _, _, μ', hσ, hdone, hfr⟩ => ?_)
    (by have : x.w * (4 + (24 * x.D + 33)) = 24 * (x.w * x.D) + 37 * x.w := by ring
        have : (x.w + 1) * (x.D + 1) = x.w * x.D + x.w + x.D + 1 := by ring
        simp; omega)
  · subst hσ
    refine ⟨by simp, by simpa [bruteLocs] using hi, ?_⟩
    have hI := thinI_lt hpre hi; have hJ := thinJ_lt hpre hi
    have segX : Seg μ' x.x x.X := hpre.segX.of_sameOutside hfr (by rw [hpre.lenX]; exact hpre.apartX.symm)
    have segY : Seg μ' x.y x.Y := hpre.segY.of_sameOutside hfr (by rw [hpre.lenY]; exact hpre.apartY.symm)
    have rI : μ' (x.wi + i) = (thinI x i : ℕ) := by rw [hfr _ (by rcases hpre.apartWI with h | h <;> omega)]; exact mem_thinI hpre hi
    have rJ : μ' (x.wj + i) = (thinJ x i : ℕ) := by rw [hfr _ (by rcases hpre.apartWJ with h | h <;> omega)]; exact mem_thinJ hpre hi
    have hID := Nat.mul_add_le_mul hI (le_refl x.D); have hlX := hpre.lenX; have hlY := hpre.lenY
    unfold bruteRound bruteInner
    light_set 0; light_set (x.x + thinI x i * x.D : ℕ) using rI; light_set (x.y + thinJ x i : ℕ) using rJ; light_set 0
    refine Ends.next (24 * x.D + 4) (Ends.whileBlock (fun k σ => σ = ⟨frame (bruteLocs x u fr i k (x.x + thinI x i * x.D + k)
        (x.y + k * x.N + thinJ x i) (brutePartial x.N x.D x.X x.Y (thinI x i) (thinJ x i) k)), μ'⟩) x.D
      (by simp [brutePartial, bruteLocs])
      (fun k _ hk hσ' => by
        subst hσ'; have htN := Nat.mul_add_le_mul hk (le_refl x.N)
        have rX : μ' (x.x + thinI x i * x.D + k) = x.X.getD (thinI x i * x.D + k) 0 := by rw [Nat.add_assoc]; exact segX.getD (by omega) 0
        have rY : μ' (x.y + k * x.N + thinJ x i) = x.Y.getD (k * x.N + thinJ x i) 0 := by rw [Nat.add_assoc]; exact segY.getD (by omega) 0
        have hmono : ∀ n ≤ x.D, ((n : ℤ) * (x.U * x.U : ℕ)) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast Nat.mul_le_mul_right (x.U * x.U) hn) hword
        have hsum := abs_le.1 ((abs_brutePartial_le (N := x.N) (D := x.D) hpre.leX hpre.leY (thinI x i) (thinJ x i) (k + 1)).trans (by exact_mod_cast hmono (k + 1) (by omega)))
        have hterm := abs_le.1 ((abs_bruteTerm_le hpre.leX hpre.leY (thinI x i * x.D + k) (k * x.N + thinJ x i)).trans (by simpa using hmono 1 (by omega)))
        have hnext : brutePartial x.N x.D x.X x.Y (thinI x i) (thinJ x i) (k + 1) =
            brutePartial x.N x.D x.X x.Y (thinI x i) (thinJ x i) k + x.X.getD (thinI x i * x.D + k) 0 * x.Y.getD (k * x.N + thinJ x i) 0 := by
          simp [brutePartial, List.range_succ]
        rw [hnext] at hsum
        generalize x.X.getD (thinI x i * x.D + k) 0 = a, x.Y.getD (k * x.N + thinJ x i) 0 = b at *
        generalize hpx : x.x + thinI x i * x.D + k = px' at *
        generalize hpy : x.y + k * x.N + thinJ x i = py' at *
        have hpx' : (px' : ℤ) + 1 = x.x + thinI x i * x.D + (k + 1) := by rw [← hpx]; push_cast; ring
        have hpy' : (py' : ℤ) + x.N = x.y + (k + 1) * x.N + thinJ x i := by rw [← hpy]; push_cast; ring
        exact ⟨by simp, by simp [bruteLocs]; omega, by light_side [bruteLocs, rX, rY], by simp [bruteLocs, update_frame_setLocal, rX, rY, hnext, hpx', hpy']⟩)
      ?done)
    rintro _ rfl; refine ⟨by simp, by simp [bruteLocs], ?_⟩
    light_store (x.out + i) (brutePartial x.N x.D x.X x.Y (thinI x i) (thinJ x i) x.D); light_set (i + 1 : ℕ)
    refine ⟨_, _, _, _, _, rfl, fun j hj => ?_, hfr.update ⟨by omega, by omega⟩ _⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
    · rw [Function.update_of_ne (by omega)]; exact hdone j hlt
    · rw [Function.update_self]; rfl
  · subst hσ
    refine ⟨by simp, by simp [bruteLocs], fun i hi => ?_, fun a ha => hfr a ha.2⟩
    have hi' : i < x.w := by rwa [length_thinOut hpre] at hi
    change μ' (x.out + i) = _; rw [hdone i hi', ← getD_thinOut hpre hi', List.getD_eq_getElem _ _ hi]

end Light.Sec2
