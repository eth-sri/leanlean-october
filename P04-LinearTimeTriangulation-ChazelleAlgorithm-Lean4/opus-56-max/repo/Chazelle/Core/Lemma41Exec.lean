module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Lemma41ExecB
public import Chazelle.Core.Lemma41Levels

/-!
# WP-J, part 26: Lemma 4.1 on the RAM, executed

`l41_exec`: from the precondition of `Lemma41Spec` (and a word budget `A + l41Big`), the program
`l41S sM` computes a `γ'_λ`-canonical normal form of the chain `v_a … v_{a+L}` of `Q`, robust
below the new allocator, within `l41Big` steps and the frame of `l41Bands`: the prologue
(`l41A_exec`), the leaves (`l41B_exec`), the merge tree (`tree_exec`) and the output.
-/

namespace Chazelle.Core.L41

open Machine Programs Chazelle

@[expose] public section

section proofs

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 16000000 in
/-- **Lemma 4.1 on the RAM.** -/
theorem l41_exec {O : OracleIface} (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W)
    {sM : Stmt} {κ F G H : ℕ → ℕ} (hMM : MergeMeets sM κ F G H O.gradeCtx OkModel)
    (hF : Monotone F) (hGm : Monotone G) (hH : Monotone H)
    {c : Config} (hw : WordsBounded W c) {A h a L lam : ℕ}
    (hA : c.nreg ALLOC = A) (r0 : c.nreg 160000 = h) (r1 : c.nreg 160001 = a)
    (r2 : c.nreg 160002 = L) (r3 : c.nreg 160003 = lam)
    (hX : O.gradeCtx.holds P c.nmem h A) (hlΛ : lam ≤ c.nmem h) (h7 : 7 ≤ lam)
    (han : a + L + 1 ≤ P.n) (hL1 : 2 ^ (lam - 1) < L) (hL2 : L ≤ 2 ^ lam)
    (hbud : A + l41Big κ F G H lam a L ≤ W) :
    ∃ c' k, Exec P W (l41S sM) c c' k ∧ k ≤ l41Big κ F G H lam a L ∧
      (∃ C : Chain, ∃ N, C.P = P.sheared ∧ C.s = a ∧ C.m = L ∧
        Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (c'.nreg 160004) N) ∧
        IsCanonicalNF C.model P.sheared N (gradeGran lam) 4) ∧
      Frame l41Bands c c' k := by
  have_hAl
  have_hWn_2
  have hBig0 : 40 * lam ^ 2 + 169 * lam + 84 + 11 * (cover lam (a + L) a).length ≤
      l41Big κ F G H lam a L := by unfold l41Big; omega
  obtain ⟨c5, k5, e5, hk5, hk5', hw5, h5A, hhost, m5c, rr5, rm5, o5, fr5, s00, s10, s11, s14, s15, s20,
      s21, s22, s24, s26, s27, s32, s33, s80, s81, s82, s83, s84, s87⟩ :=
    auto l41A_exec
  -- the leaves
  obtain ⟨c8, k8, e8, hk8, hw8, h8A, h8Ak, hLev, m8c, s8_14, s8_66, fr8, rr8⟩ :=
    auto l41B_exec
  have hj2l : (cover lam (a + L) a).length ≤ 2 * lam := auto cover_length_le
  have hj2 : 2 ≤ (cover lam (a + L) a).length := auto two_le_cover
  obtain ⟨j, hj⟩ : ∃ j, (cover lam (a + L) a).length = j := by grind
  rw [hj] at hk8 h8A hLev s8_14 s8_66 hj2l hj2 hBig0
  have c85 : agreesOn r c8 c5, 160000 ≤ r → r < 160090 → ¬ CovRG r → ¬ L0RG r → r ≠ 160066 := by grind
  have s8 : agreesOn r c8 c5, (r = 160000 ∨ r = 160024 ∨ r = 160032 ∨ r = 160033 ∨ r = 160080 ∨
      r = 160081 ∨ r = 160083 ∨ r = 160084) := by grind
  -- the merge tree
  have hlen0 : (leafShp lam (a + L) a).length = j := by grind [leafShp]
  have hgran0 := leafShp_gran (lam := lam) (b := a + L) (a := a)
  have hstep := gradeGran_step (lam - 1)
  rw [show lam - 1 + 1 = lam by omega] at hstep
  have hcj := clog_le_of_le_two_mul hj2l
  have hfl : fuseLoss = 1 := rfl
  have hGcap := gradeGran_cap h7
  have hG0cl : gradeGran (lam - 1) + Nat.clog 2 j ≤ gradeGran lam := by
    grind
  have hst0 : TreeSt P W O.gradeCtx c8 (c8.nreg ALLOC) A h (gradeGran lam) a L
      (leafShp lam (a + L) a) (gradeGran (lam - 1)) c8 := by
    refine ⟨hw8, by omega, by grind,
      by grind,
      leafShp_consec _ _ _, by omega, auto leafShp_first,
      by rw [leafShp_sum]; omega, fun k hk => (hgran0 k hk).1,
      fun k hk => (hgran0 k hk).2, by omega, by grind, le_rfl,
      by omega, by grind, rfl, by omega, by grind, by
        exact O.gradeCtx.mono _ _ _ _ _ (by omega)
          (O.gradeCtx.local_ _ _ _ _ _ (by grind) hX), rfl⟩
  have hTC := auto totCost_le κ F G H hF hGm hH (Gl := gradeGran lam)
    (J := j) (L := L)
    (LS0 := leafKb lam a L) j (leafShp lam (a + L) a) (gradeGran (lam - 1)) _ (by
      refine ⟨by omega, by omega, by rw [leafShp_sum]; omega, by grind,
        le_rfl, le_rfl, fun x hx hxl => ?_⟩
      grind)
  rw [hlen0] at hTC
  have hBig2 : 40 * lam ^ 2 + 169 * lam + 84 + 11 * j +
      Nat.clog 2 j * (lvBound κ F G H (gradeGran lam) (gradeGran (lam - 1)) j L (leafKb lam a L) + 2) =
      l41Big κ F G H lam a L := by grind [l41Big]
  have hGcapX : gradeGran lam ≤ O.gradeCtx.cap P c8.nmem h := by
    show gradeGran lam ≤ 2 ^ (c8.nmem h - 1)
    rw [m8c h (le_lt hX fun m' _ hm' => hm'.1)]
    have hGcap := by omega
    have : 2 ^ (lam - 1) ≤ 2 ^ (c.nmem h - 1) :=
      auto Nat.pow_le_pow_right
    omega
  obtain ⟨c9, k9, ns', γ', e9, hk9, h9A, hlen', hst9⟩ :=
    auto tree_exec hG hWh hWn hMM (gradeCtx_capLocal O) (fun C hC => okModel_chain hG C hC)
      _ _
      _ _
      _ _
      _ hGcapX _ j (leafShp lam (a + L) a)
      (gradeGran (lam - 1)) c8
  obtain ⟨hw9, -, -, ⟨B9, h9_66, hB9, hLev9⟩, -, -, hfirst, hsum, -, -, hone, -, hAs9, hm98,
    hrm98, ho98, fr98, frr98, -⟩ := hst9
  -- the single node
  obtain ⟨C, hCs, hCm, hN⟩ := auto hLev9 0
  have nLv : ∀ r, (r < 160000 ∨ 170000 ≤ r) → ¬ LvRG r := fun r hr => by
    unfold LvRG PairRG DescRG RbRG; omega
  obtain ⟨c10, k10, e10, hk10, hw10, t04, fr10, hm10, hrr10⟩ :=
    auto epiB_exec (P := P) hw9 h9_66 (by
      rw [auto fr98 _ (bandOK_l41 (by decide) (by decide)) (by unfold LvRG PairRG DescRG RbRG; decide), auto s8]; omega)
  have c10A : c10.nreg ALLOC = c9.nreg ALLOC :=
    auto fr10
  obtain ⟨-, hCP, -, -, -, -, N, hNW, hc⟩ := hN
  rw [hone hlen'] at hc
  refine ⟨c10, k5 + (k8 + (k9 + k10)), e5 ;; e8 ;; e9 ;; e10, ?_,
    ⟨C, N, hCP, by omega, by
      rw [hCm]
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen'
      subst hx
      simpa [nd] using hsum, ?_, hc⟩, ?_⟩
  · omega
  · rwa [c10A, hm10, t04]
  · refine ⟨fun r hr hra => ?_, fun r hr => ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_, ?_⟩
    · obtain ⟨hr1, hr2⟩ := bandOf_not_l41 hr
      rwd [fr10, fr98 r hr2 (nLv r hr1) hra,
        auto fr8 r (by unfold CovRG AscRG; omega)]
      grind
    all_goals grind
