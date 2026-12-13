module

public import ThreeSumApsp.Programs.Sec4.Corollary26.Claim
public import ThreeSumApsp.Programs.LightModel
public import ImprovedExponents.Pipeline.OfflineWithin

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp ThreeSumApsp.Spec Light Light.Sec4

def ThinClaim (M : DetTimeModel) (ε γ q : ℝ) : Prop :=
  ∃ (C : ℝ) (T : ℕ → ℕ → ℕ → ℝ → ℝ), M.thinProduct T ∧
    ∀ (N D w : ℕ) (u : ℝ), 1 ≤ N → 1 ≤ D → (D : ℝ) ≤ (N : ℝ) ^ ε →
      T N D w u ≤ C * (preBound31 γ N D + (w : ℝ) * queryBound31 q D)

structure RegimeTest where
  Reg : ℕ → ℕ → Prop
  proc : ℕ
  body : Stmt
  aux : Program → Prop
  aux_append : ∀ P R, aux P → aux (P ++ R)
  time : ℕ
  word : ℕ → ℕ → ℕ
  word_poly : ∃ k e : ℕ, ∀ N D : ℕ, word N D ≤ 2 ^ k * ((N + 1) * (D + 1)) ^ e
  meets : ∀ {lim : Limits} {P : Program} {d : ℕ}, aux P → P[proc]? = some body →
    d + 1 ≤ lim.depth → ∀ N D : ℕ, 1 ≤ N → 1 ≤ D → ((word N D : ℕ) : ℤ) ≤ lim.word →
    ∀ μ : ℕ → ℤ, Meets lim P proc d [N, D] μ time fun r μ' =>
      μ' = μ ∧ ((r = 1 ∧ Reg N D) ∨ (r = 0 ∧ ¬ Reg N D))

structure OfflineRoutine where
  Ok : ℕ → ℕ → Prop
  proc : ℕ
  body : Stmt
  aux : Program → Prop
  aux_append : ∀ P Q, aux P → aux (P ++ Q)
  time : ℕ → ℕ → ℕ → ℕ
  time_mono : ∀ N D w w' : ℕ, w ≤ w' → time N D w ≤ time N D w'
  need : ℕ → ℕ → ℕ → Need
  need_poly : ∃ s k : ℕ, ∀ N D U : ℕ,
    (need N D U).word ≤ 2 ^ s * ((N + 1) * (D + 1) * (U + 1)) ^ k ∧
    (need N D U).cells ≤ 2 ^ s * ((N + 1) * (D + 1) * (U + 1)) ^ k ∧
    (need N D U).depth ≤ 2 ^ s * ((N + 1) * (D + 1) * (U + 1)) ^ k
  meets : ∀ {lim : Limits} {P : Program} {d : ℕ} {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ},
    aux P → P[proc]? = some body → x.Pre μ fr → Ok x.N x.D → (need x.N x.D x.U).Ok lim fr d →
    Meets lim P proc (d + 1) [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out, fr] μ
      (time x.N x.D x.w) fun r μ' => thinTask.Post x μ fr r μ'

def allBody (test off : ℕ) : Stmt :=
  .call test [v 0, v 1] 10 ;;
  .ite (k 0 <' v 10)
    (.call off [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] 0)
    (.call Sec2.pThinBrute [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9] 0)

open Classical in
noncomputable def allInstancesTimeR (R : RegimeTest) (O : OfflineRoutine) : List ℕ → ℕ
  | [N, D, w, _] => R.time + 64 + (if R.Reg N D then O.time N D w else 40 * ((w + 1) * (D + 1)))
  | _ => 0

def allInstancesNeedR (R : RegimeTest) (O : OfflineRoutine) : List ℕ → Need
  | [N, D, _, U] =>
    ⟨R.word N D + (100 + D * (U * U)) + (O.need N D U).word, N + 1 + (O.need N D U).cells,
      2 + (O.need N D U).depth⟩
  | _ => ⟨0, 0, 0⟩

theorem ratParams_L_le_mul (G : RatParams) (m : ℕ) : G.L m ≤ G.a * m := by
  have hb := G.hb
  rw [RatParams.L, Nat.div_le_iff_le_mul_add_pred (by omega)]
  have := Nat.le_mul_of_pos_left (G.a * m) (by omega : 0 < G.b)
  omega

def offline32Need (G : RatParams) (N D U : ℕ) : Need :=
  ⟨1000 + 100 * D + N * D + D * (U * U) + ((N + 1) ^ 5) ^ 3 * (U * U)
      + 7 * ((N + 1) ^ 5 * U) + 10 * (N + 1) ^ 5
      + (G.a * (4 * D) + G.p * (4 * D) + G.b + G.q + G.m₀),
    4 + N + 8 * (N * D) + 222 * ((N + 1) ^ 5) ^ 4, G.a * (4 * D) + 12⟩

theorem lim31_of_need {lim : Limits} {G : RatParams} {N D₀ U fr d : ℕ} (hD : 1 ≤ D₀)
    (hfit : G.m₀ ≤ logFour D₀ → Hyp30 (parOf G N D₀) (switchOf31 G D₀))
    (ok : (offline32Need G N D₀ U).Ok lim fr d) : Lim31 lim G N D₀ fr (U : ℤ) := by
  have hcells := ok.cells; simp only [offline32Need] at hcells
  have fits {n : ℕ} (hn : n ≤ (offline32Need G N D₀ U).word) : (n : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hn) ok.word
  have h4 : 4 ^ logFour D₀ ≤ 4 * D₀ := Nat.pow_clog_le_mul (b := 4) (by norm_num) hD
  have hm4 : logFour D₀ ≤ 4 * D₀ := logFour_le_four_mul hD
  have ha := Nat.mul_le_mul_left G.a hm4
  have hp := Nat.mul_le_mul_left G.p hm4
  have std : Std lim :=
    ⟨ok.space, by exact_mod_cast fits (n := 100) (by simp only [offline32Need]; omega)⟩
  have large (hm : G.m₀ ≤ logFour D₀) : Lim30 lim (parOf G N D₀) (switchOf31 G D₀)
      (blockAt N D₀ fr) (U : ℤ) := by
    have H := hfit hm
    have hB := below H
    have hT : 10 ^ (parOf G N D₀).L ≤ (N + 1) ^ 5 := hB.T
    have hS : 7 ^ (parOf G N D₀).L ≤ (N + 1) ^ 5 := hB.S7
    have htm : 10 ^ (parOf G N D₀).m ≤ (N + 1) ^ 5 := hB.tenm
    have hblock : top (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr) - blockAt N D₀ fr
        ≤ 222 * ((N + 1) ^ 5) ^ 4 := top_sub_le_pow H hB _
    have hpad : N * D (logFour D₀) ≤ 4 * (N * D₀) :=
      (Nat.mul_le_mul_left N h4).trans_eq (by ring)
    have hval : 10 ^ (parOf G N D₀).m * ((7 ^ (parOf G N D₀).L * U) * (7 ^ (parOf G N D₀).L * U))
        ≤ ((N + 1) ^ 5) ^ 3 * (U * U) :=
      (by gcongr : _ ≤ (N + 1) ^ 5 * (((N + 1) ^ 5 * U) * ((N + 1) ^ 5 * U))).trans_eq (by ring)
    have henc : 7 ^ ((parOf G N D₀).L + 1) * U ≤ 7 * ((N + 1) ^ 5 * U) := by
      rw [pow_succ', mul_assoc]; exact Nat.mul_le_mul_left 7 (Nat.mul_le_mul_right U hS)
    have hpow : 10 ^ ((parOf G N D₀).L + 1) ≤ 10 * (N + 1) ^ 5 := by
      rw [pow_succ']; exact Nat.mul_le_mul_left 10 hT
    exact ⟨std, by unfold blockAt at *; omega,
      by exact_mod_cast fits (hval.trans (by simp only [offline32Need]; omega)),
      by exact_mod_cast fits (henc.trans (by simp only [offline32Need]; omega)),
      fits (hpow.trans (by simp only [offline32Need]; omega))⟩
  exact ⟨std, by unfold structEnd; split_ifs with h <;> [omega; exact (large (not_lt.mp h)).space],
    fits (by simp only [offline32Need]; omega), fits (by simp only [offline32Need]; omega),
    fits (n := G.m₀) (by simp only [offline32Need]; omega),
    by exact_mod_cast fits (n := D₀ * (U * U)) (by simp only [offline32Need]; omega), large⟩

theorem offline32Need_poly (G : RatParams) : ∃ s k : ℕ, ∀ N D U : ℕ,
    (offline32Need G N D U).word ≤ 2 ^ s * ((N + 1) * (D + 1) * (U + 1)) ^ k ∧
    (offline32Need G N D U).cells ≤ 2 ^ s * ((N + 1) * (D + 1) * (U + 1)) ^ k ∧
    (offline32Need G N D U).depth ≤ 2 ^ s * ((N + 1) * (D + 1) * (U + 1)) ^ k := by
  set κ := 4 * G.a + 4 * G.p + G.b + G.q + G.m₀ + 12
  refine ⟨12 + κ, 20, fun N D U => ?_⟩
  have hN : N + 1 ≤ (N + 1) * (D + 1) * (U + 1) :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hD : D ≤ (N + 1) * (D + 1) * (U + 1) := (Nat.le_succ D).trans <|
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hU : U ≤ (N + 1) * (D + 1) * (U + 1) :=
    (Nat.le_succ U).trans (Nat.le_mul_of_pos_left _ (by positivity))
  generalize (N + 1) * (D + 1) * (U + 1) = Q at *
  have hQ : 1 ≤ Q := by omega
  have h1 : 1 ≤ Q ^ 20 := Nat.one_le_pow _ _ hQ
  have hle {i x : ℕ} (hi : i ≤ 20) (h : x ≤ Q ^ i) : x ≤ Q ^ 20 :=
    h.trans (Nat.pow_le_pow_right hQ hi)
  have hD20 : D ≤ Q ^ 20 := hle (i := 1) (by omega) (by simpa)
  have hND : N * D ≤ Q ^ 20 := hle (i := 2) (by omega) (by nlinarith)
  have hDUU : D * (U * U) ≤ Q ^ 20 := hle (i := 3) (by omega) <|
    (by gcongr : _ ≤ Q * (Q * Q)).trans_eq (by ring)
  have hV : ((N + 1) ^ 5) ^ 3 * (U * U) ≤ Q ^ 20 := hle (i := 17) (by omega) <|
    (by gcongr : _ ≤ (Q ^ 5) ^ 3 * (Q * Q)).trans_eq (by ring)
  have hE : (N + 1) ^ 5 * U ≤ Q ^ 20 := hle (i := 6) (by omega) <|
    (by gcongr : _ ≤ Q ^ 5 * Q).trans_eq (by ring)
  have hP5 : (N + 1) ^ 5 ≤ Q ^ 20 := hle (i := 5) (by omega) (by gcongr)
  have hB : ((N + 1) ^ 5) ^ 4 ≤ Q ^ 20 := (by gcongr : _ ≤ (Q ^ 5) ^ 4).trans_eq (by ring)
  have hK : 2 ^ 11 + κ ≤ 2 ^ (12 + κ) := by
    have := Nat.lt_two_pow_self (n := κ)
    have : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
    rw [pow_add]; nlinarith
  have htot : (2 ^ 11 + (4 * G.a + 4 * G.p + G.b + G.q + G.m₀ + 12)) * Q ^ 20 ≤
      2 ^ (12 + κ) * Q ^ 20 := Nat.mul_le_mul_right (Q ^ 20) hK
  have hN20 : N ≤ Q ^ 20 := hle (i := 1) (by omega) (by simpa using (by omega : N ≤ Q))
  simp only [offline32Need]
  refine ⟨?_, ?_, ?_⟩ <;>
    nlinarith [Nat.mul_le_mul_left G.a hD20, Nat.mul_le_mul_left G.p hD20]

open Classical in
theorem allInstances_solves {P : Program} {R : RegimeTest} {O : OfflineRoutine} {pAll : ℕ}
    (hfit : ∀ N D : ℕ, R.Reg N D → O.Ok N D) (hall : P[pAll]? = some (allBody R.proc O.proc))
    (htest : P[R.proc]? = some R.body) (haux : R.aux P) (hoff : P[O.proc]? = some O.body)
    (hauxO : O.aux P) (hbrute : P[Sec2.pThinBrute]? = some Sec2.thinBruteBody) :
    SolvesN thinTask P pAll (allInstancesTimeR R O) (allInstancesNeedR R O) := by
  refine ⟨allBody R.proc O.proc, hall, fun Q lim d x μ fr hpre hok => ?_⟩
  have ok : (allInstancesNeedR R O [x.N, x.D, x.w, x.U]).Ok lim fr d := hok
  have okO : (O.need x.N x.D x.U).Ok lim fr d := ok.mono
    (by simp only [allInstancesNeedR]; omega) (by simp only [allInstancesNeedR]; omega)
    (by simp only [allInstancesNeedR]; omega)
  have hw := ok.word; have hc := ok.cells; have hd := ok.depth
  simp only [allInstancesNeedR] at hw hc hd
  have hfits {n : ℕ} (hn : n ≤ R.word x.N x.D + (100 + x.D * (x.U * x.U))) : (n : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega)) hw
  change Ends lim (P ++ Q) d (allBody R.proc O.proc)
    ⟨frame [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out, fr], μ⟩
    (R.time + 64 + if R.Reg x.N x.D then O.time x.N x.D x.w
      else 40 * ((x.w + 1) * (x.D + 1))) _
  refine Ends.callToThen (R.meets (R.aux_append P Q haux) (getElem?_append_of_eq_some htest Q)
    (by omega) x.N x.D hpre.N_pos hpre.D_pos (hfits (by omega)) μ) ?_ (hT := by simp; omega)
  rintro r μ ⟨rfl, hr⟩
  refine Ends.iteLast (fun hpos => ?_) (fun hneg => ?_)
  · have hreg : R.Reg x.N x.D := hr.elim (·.2) fun ⟨h, _⟩ => by simp [h] at hpos
    rw [ite_eq_left hreg]
    exact Ends.callTo (O.meets (O.aux_append P Q hauxO) (getElem?_append_of_eq_some hoff Q) hpre
      (hfit _ _ hreg) okO) fun _ _ h => h
  · have hreg : ¬ R.Reg x.N x.D := hr.elim (fun ⟨h, _⟩ => by simp [h] at hneg) (·.2)
    rw [ite_eq_right hreg]
    exact Ends.callTo (.of_body (getElem?_append_of_eq_some hbrute Q) (Sec2.thinBrute_spec
      ⟨ok.space, by exact_mod_cast hfits (n := 100) (by omega)⟩ x μ fr (x.U : ℤ) hpre (by omega)
      (hfits (by omega)))) fun _ _ h => h

theorem allInstancesNeedR_poly (R : RegimeTest) (O : OfflineRoutine) :
    PolyNeedN (allInstancesNeedR R O) := by
  obtain ⟨kR, e, hwp⟩ := R.word_poly
  obtain ⟨s, k, hnp⟩ := O.need_poly
  refine ⟨9 + kR + s, 3 + e + k, fun ps => ?_⟩
  match ps with
  | [N, D, w, U] =>
    obtain ⟨hOw, hOc, hOd⟩ := hnp N D U
    have hRw := hwp N D
    simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      allInstancesNeedR]
    have hND : (N + 1) * (D + 1) ≤ (N + 1) * ((D + 1) * ((w + 1) * (U + 1))) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
    have hNDU : (N + 1) * (D + 1) * (U + 1) ≤ (N + 1) * ((D + 1) * ((w + 1) * (U + 1))) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.le_mul_of_pos_left _ (by positivity)))
    have hN : N + 1 ≤ (N + 1) * ((D + 1) * ((w + 1) * (U + 1))) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have hD : D ≤ (N + 1) * ((D + 1) * ((w + 1) * (U + 1))) := (Nat.le_succ D).trans <|
      (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hU : U ≤ (N + 1) * ((D + 1) * ((w + 1) * (U + 1))) := (Nat.le_succ U).trans <|
      (Nat.le_mul_of_pos_left _ (by positivity)).trans <|
      (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ (by positivity))
    generalize (N + 1) * ((D + 1) * ((w + 1) * (U + 1))) = Q at *
    have hQ : 1 ≤ Q := by omega
    have h3 : Q ^ 3 ≤ Q ^ (3 + e + k) := Nat.pow_le_pow_right hQ (by omega)
    have h1 : 1 ≤ Q ^ (3 + e + k) := Nat.one_le_pow _ _ hQ
    have hRQ : R.word N D ≤ 2 ^ kR * Q ^ (3 + e + k) := hRw.trans <| Nat.mul_le_mul_left _ <|
      (Nat.pow_le_pow_left hND e).trans (Nat.pow_le_pow_right hQ (by omega))
    have hOQ {n : ℕ} (h : n ≤ 2 ^ s * ((N + 1) * (D + 1) * (U + 1)) ^ k) :
        n ≤ 2 ^ s * Q ^ (3 + e + k) := h.trans <| Nat.mul_le_mul_left _ <|
      (Nat.pow_le_pow_left hNDU k).trans (Nat.pow_le_pow_right hQ (by omega))
    have hDUU : D * (U * U) ≤ Q ^ (3 + e + k) :=
      ((by gcongr : D * (U * U) ≤ Q * (Q * Q)).trans_eq (by ring)).trans h3
    have hN1 : N + 1 ≤ Q ^ (3 + e + k) := hN.trans ((Nat.le_self_pow (by omega) Q).trans h3)
    have hpow : 2 ^ (9 + kR + s) * Q ^ (3 + e + k) = 512 * (2 ^ kR * 2 ^ s * Q ^ (3 + e + k)) := by
      rw [pow_add, pow_add]; ring
    have hA : 2 ^ kR ≤ 2 ^ kR * 2 ^ s := Nat.le_mul_of_pos_right _ (by positivity)
    have hB : 2 ^ s ≤ 2 ^ kR * 2 ^ s := Nat.le_mul_of_pos_left _ (by positivity)
    have hC : 1 ≤ 2 ^ kR * 2 ^ s := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [hpow]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hOQ hOw, hOQ hOc, hOQ hOd]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem thinClaimR_of_offlineWithin {P : Program} {R : RegimeTest} {O : OfflineRoutine}
    {pAll : ℕ} {ε γ q : ℝ} (hfit : ∀ N D : ℕ, R.Reg N D → O.Ok N D)
    (hall : P[pAll]? = some (allBody R.proc O.proc)) (htest : P[R.proc]? = some R.body)
    (haux : R.aux P) (hoff : P[O.proc]? = some O.body) (hauxO : O.aux P)
    (hbrute : P[Sec2.pThinBrute]? = some Sec2.thinBruteBody)
    (hreg : ∀ N D₀ : ℕ, 1 ≤ N → 1 ≤ D₀ → (D₀ : ℝ) ≤ (N : ℝ) ^ ε → R.Reg N D₀)
    (h : OfflineWithinT O.time ε γ q) : ThinClaim lightModel ε γ q := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A * (1 + (R.time + 64 : ℕ) / 400),
    fun N D₀ w _ => (allInstancesTimeR R O [N, D₀, w, 0] : ℝ),
    ⟨_, _, _, _, allInstancesNeedR_poly R O,
      allInstances_solves hfit hall htest haux hoff hauxO hbrute,
      fun N D₀ w w' U u _ _ _ hw _ => ?_⟩,
    fun N D₀ w u hN hD hDN => ?_⟩
  · change (allInstancesTimeR R O [N, D₀, w, U] : ℝ) ≤ (allInstancesTimeR R O [N, D₀, w', 0] : ℝ)
    exact_mod_cast by
      simp only [allInstancesTimeR]; split_ifs
      · have := O.time_mono N D₀ w w' hw; omega
      · have := Nat.mul_le_mul_right (D₀ + 1) (show w + 1 ≤ w' + 1 by omega); omega
  · have hA' := hA N D₀ w hN hD hDN
    simp only [allInstancesTimeR, ite_eq_left (hreg N D₀ hN hD hDN)]
    have h0 : (0 : ℝ) ≤ O.time N D₀ w := Nat.cast_nonneg _
    have hK : (0 : ℝ) ≤ (R.time + 64 : ℕ) := Nat.cast_nonneg _
    push_cast; nlinarith

theorem pow_le_pow_of_le_rpow {N D₀ r s : ℕ} {ε : ℝ} (hr : 1 ≤ r) (hε : ε ≤ (s : ℝ) / r)
    (hN : 1 ≤ N) (hDN : (D₀ : ℝ) ≤ (N : ℝ) ^ ε) : D₀ ^ r ≤ N ^ s := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h : (D₀ : ℝ) ^ r ≤ (N : ℝ) ^ s := calc
    (D₀ : ℝ) ^ r ≤ ((N : ℝ) ^ ε) ^ r := pow_le_pow_left₀ (by positivity) hDN r
    _ = (N : ℝ) ^ (ε * r) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    _ ≤ (N : ℝ) ^ (s : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hNR ((le_div_iff₀ (by exact_mod_cast hr)).1 hε)
    _ = (N : ℝ) ^ s := Real.rpow_natCast _ _
  exact_mod_cast h

end ImprovedExponents
