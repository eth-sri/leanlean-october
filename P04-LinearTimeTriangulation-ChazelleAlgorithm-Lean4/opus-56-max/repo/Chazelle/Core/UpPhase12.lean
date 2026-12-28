module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.UpPhase11
public import Chazelle.Core.MergeAsmMath

/-!
# WP-J up phase, part 12: the normal form of a chain from the grade record

`nfU_exec`: the three cases of `nfU` with a uniform result, the cost bound `nfB g` depending on
the grade only (the coarsened child has at most `FB g` chords by Lemma 2.3).
-/

namespace Chazelle.Core.Up

open Machine Programs Chazelle Chazelle.Core.L41

@[expose] public section

variable {γ g x y n i κB κL hp h R A d : ℕ}

/-- The constant of Lemma 2.3, explicitly: `l23c D = 140 (D + 2)` (the witness of `lemma23`;
named explicitly, not chosen, so that the constants of the named program are explicit). -/
def l23c : ℕ → ℕ := fun D => 140 * (D + 2)

/-- A bound on the chord count of the child coarsened at grade `g`. -/
noncomputable def FB (g : ℕ) : ℕ := l23c 4 * (2 ^ g + 8) / (gradeGran (g - 1) + 1)

attribute [grind =] l23c FB

/-- **The cost bound of the normal form of a chain of grade `g`.** -/
noncomputable def nfB (κB κL : ℕ) (κG : ℕ → ℕ) (g : ℕ) : ℕ :=
  if g < 7 then κB * (2 ^ g + 1) ^ 3 + 5 else
    κL * (lemma41Nat g + 1) + 8 + (κG 4 * (FB g * (Nat.clog 2 (FB g) + 1) + 1) + 37)

section proofs

/-- **Lemma 2.3 with the explicit constant `l23c`** (the proof of `lemma23`). -/
theorem l23c_spec (M : Model) (Q : Polygon) (F : Set (Set Point)) (γ D : ℕ) (hM : M.GoodModel)
    (hF : M.ChordFamily Q F) (hdeg : M.DegLe F D) (hgran : M.Granular F γ) :
    F.ncard * (γ + 1) ≤ l23c D * (M.size + 1) := by
  have_hW_3
  obtain ⟨hn, p₀, hp₀, hc₀⟩ := goodModel_walk M hM
  rcases Nat.eq_zero_or_pos γ with rfl | hγ
  · rcases F.eq_empty_or_nonempty with rfl | hne
    · simp
    · exact_absurd
  · calc F.ncard * (γ + 1) ≤ 2 * (F.ncard * γ) := by nlinarith
      _ ≤ 2 * (2 * (D + 2) * (5 * M.W.n)) := Nat.mul_le_mul_left _ (auto hW.lemma23_walk)
      _ ≤ 2 * (2 * (D + 2) * (5 * (7 * (M.size + 1)))) := by gcongr
      _ = l23c D * (M.size + 1) := by grind

variable {O : OracleIface} {P : Polygon} {W : ℕ}

/-- **Lemma 2.3 for a canonical normal form of a chain.** -/
theorem nChords_mul_le {C : Chain} (hP : C.P.Simple) {Q : Polygon} {N : NF}
    (hN : IsCanonicalNF C.model Q N γ 4) : N.nChords * (γ + 1) ≤ l23c 4 * (2 * C.m + 8) := by
  obtain ⟨hnf, hdeg, hgr, -⟩ := hN
  have h := l23c_spec _ Q _ γ 4 (auto Or.inl) hnf.1 hdeg hgr
  rw [Gran.ncard_F hnf] at h
  have hs := MergeAsm.size_le_n C.model
  rw [MergeAsm.chainModel_n] at hs
  grind

theorem one_le_gradeGran (g : ℕ) : 1 ≤ gradeGran g := by
  grind

theorem two_le_gradeGran (hg : 1 ≤ g) : 2 ≤ gradeGran g := by
  grind

theorem clogCost_mono (κ : ℕ) (h : x ≤ y) :
    κ * (x * (Nat.clog 2 x + 1) + 1) ≤ κ * (y * (Nat.clog 2 y + 1) + 1) := by
  apply Nat.mul_le_mul_left
  have := Nat.clog_mono_right 2 h
  have := Nat.mul_le_mul h (Nat.add_le_add_right this 1)
  omega

/-- A short last chain of grade `g ≥ 1` is the single child `2i`. -/
theorem single_child (hn : 2 ≤ n) (hg : 1 ≤ g) (hi : i < gradeCount n g)
    (hl : gradeLen n g i ≤ 2 ^ (g - 1)) :
    gradeCount n (g - 1) ≤ 2 * i + 1 ∧ gradeLen n (g - 1) (2 * i) = gradeLen n g i := by
  have hgg : g - 1 + 1 = g := by omega
  by_cases h : 2 * i + 1 < gradeCount n (g - 1)
  · exfalso
    obtain ⟨h1, h2, -⟩ := gradeLen_succ_two hn h
    rw [hgg] at h2
    have := gradeLen_pos hn h
    omega
  grind

set_option maxHeartbeats 32000000 in
/-- **The normal form of chain `(g, i)`**, all three cases. -/
theorem nfU_exec {sB sL sG : Stmt} {κG : ℕ → ℕ}
    (hB : BruteOn sB κB)
    (hL : Lemma41On O sL κL)
    (hGr : GranularizeOn sG κG)
    (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W) (hn : 2 ≤ P.n) {c : Config}
    (hw : WordsBounded W c)
    (hu : URegs c P.n hp h g (gradeCount P.n g) (gradeGran g) (gradeCount P.n (g - 1)) R)
    (hA : c.nreg ALLOC = A) (h16 : c.nreg 170016 = gradeStart g i)
    (h17 : c.nreg 170017 = gradeLen P.n g i) (h35 : c.nreg 170035 = 6 * i)
    (hi : i < gradeCount P.n g)
    (hT : Robust A c.nmem fun m => UpTab O P m h hp A ∧ m h = g ∧
      (1 ≤ g → m (m (h + 2) + (g - 1)) = R))
    (h30 : c.nreg 170030 = d) (hd5 : d + 5 ≤ A) (hdh : c.nmem d = hp)
    (hdesc : ∀ C : Chain, C.P = P.sheared → C.s = gradeStart g i → C.m = gradeLen P.n g i →
      ChainDescAt c.nmem d P.sheared (Host.whole P.n) C)
    (hW : A + nfB κB κL κG g + 6 ≤ W) :
    ∃ c' k, Exec P W (nfU sB sL sG) c c' k ∧ k ≤ nfB κB κL κG g ∧ WordsBounded W c' ∧
      A ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ A + k ∧
      (∀ C : Chain, C.P = P.sheared → C.s = gradeStart g i → C.m = gradeLen P.n g i →
        ∃ N, NFWithin c'.nmem (c'.nreg 170031) (c'.nreg ALLOC) N ∧
          IsCanonicalNF C.model P.sheared N (gradeGran g) 4) ∧
      sameBelow A c'.nmem c.nmem ∧
      sameBelow A c'.rmem c.rmem ∧ c'.output = c.output ∧
      (agreesOn r c' c, Kept r ∨ r = 170030) ∧
      (∀ r, OutB (bandOf r) → c'.rreg r = c.rreg r) := by
  have_hAl
  have_hQn
  have hfit := gradeLen_fit hn hi
  have hl1 := gradeLen_pos hn hi
  have hl2 := gradeLen_le P.n g i
  have hk0 : ∀ r, Kept r ∨ r = 170030 → bandOf r ∉ pkgBands := fun r hr => by
    rcases hr with hr | rfl
    · exact hr.not_mem (by decide) (by decide) (by decide)
    · decide
  have hkm : ∀ r, Kept r ∨ r = 170030 → ¬ MdRG r := fun r hr => by
    rcases hr with hr | rfl
    · grind
    grind
  have hk31 : ∀ r, Kept r ∨ r = 170030 → r ≠ 170031 := fun r hr => by
    rcases hr with hr | rfl
    · have := hr.range; omega
    omega
  have hk34 : ∀ r, Kept r ∨ r = 170030 → r ≠ 170034 := fun r hr => by
    rcases hr with hr | rfl
    · have := hr.range; omega
    omega
  have hkA : ∀ r, Kept r ∨ r = 170030 → r ≠ ALLOC := fun r hr => by
    rcases hr with hr | rfl
    all_goals grind
  have hb0 : ∀ r, OutB (bandOf r) → bandOf r ∉ pkgBands := fun r hr => hr.not_mem (by decide)
  -- the chain of the case analysis
  let C0 := gChain P g i hn hi
  rcases Nat.lt_or_ge g 7 with hg7 | hg7
  · -- brute force
    rw [show nfB κB κL κG g = κB * (2 ^ g + 1) ^ 3 + 5 by grind [nfB]] at hW ⊢
    have hpow : κB * (gradeLen P.n g i + 1) ^ 3 ≤ κB * (2 ^ g + 1) ^ 3 :=
      Nat.mul_le_mul_left _ (auto Nat.pow_le_pow_left _ 3)
    obtain ⟨c', k, e, hk, hw', a1, a2, ⟨C, N, hCP, hCs, hCm, hNW⟩, m1, m2, o, fr⟩ :=
      auto nfU_brute (sL := sL) (sG := sG) hB hG hWh hw hu.r07 hu.r37 hg7 h16 h17 hu.r11
        hl1 _ (one_le_gradeGran g)
        (by grind [two_le_gradeGran])
    refine ⟨c', k, e, by omega, hw', by omega, by omega, fun C' a b f => ?_,
      by grind, by grind, o,
      by grind,
      by grind⟩
    have := chain_eq (hCP.trans a.symm) (hCs.trans b.symm) (hCm.trans f.symm)
    grind
  · rw [show nfB κB κL κG g = κL * (lemma41Nat g + 1) + 8 +
        (κG 4 * (FB g * (Nat.clog 2 (FB g) + 1) + 1) + 37) by
        grind [nfB]] at hW ⊢
    have hTh := hT.holds
    obtain ⟨hTab, hmh, hR⟩ := hTh
    by_cases hlen : 2 ^ (g - 1) < gradeLen P.n g i
    · -- Lemma 4.1
      have hX :=
        holds_of_upTab hn (robust_of hT le_rfl fun m' h' => h'.1)
      obtain ⟨c', k, e, hk, hw', a1, a2, ⟨C, N, hCP, hCs, hCm, hNW⟩, m1, m2, o, fr⟩ :=
        auto nfU_l41 (sB := sB) (sG := sG) hL hG hWh hw hu.r07 hu.r37 hg7 hu.r19 hu.r05
      refine ⟨c', k, e, by omega, hw', by omega, by omega, fun C' a b f => ?_,
      by grind, by grind, o,
        by grind,
        by grind⟩
      have := chain_eq (hCP.trans a.symm) (hCs.trans b.symm) (hCm.trans f.symm)
      grind
    · -- coarsening the child
      have hg1 : 1 ≤ g := by omega
      obtain ⟨hsc, hlc⟩ := auto single_child
      have h2i := two_mul_lt_gradeCount hg1 hi
      obtain ⟨-, -, -, hH, hhp, -, -, hrow, hE⟩ := hTab
      have_hrw
      obtain ⟨-, -, -, -, -, -, N, hNW, hc⟩ := hNL C0 rfl (show gradeStart (g - 1) (2 * i) = gradeStart g i by
          rw [← gradeStart_succ, show g - 1 + 1 = g by omega]).symm hlc.symm
      have hcm := clogCost_mono (κG 4) (show c.nmem (c.nmem (R + 6 * i + 1)) ≤ FB g by
          rw [hNW.holds.1]
          unfold FB
          rwd [Nat.le_div_iff_mul_le]
          refine le_trans (nChords_mul_le ((shearInvariance P.epsOf P).1 hG.1) hc) (Nat.mul_le_mul_left _ ?_)
          show 2 * gradeLen P.n g i + 8 ≤ 2 ^ g + 8
          have : 2 ^ g = 2 * 2 ^ (g - 1) := by
            rw [← pow_succ', show g - 1 + 1 = g by omega]
          omega)
      obtain ⟨c', k, e, hk, hw', a1, a2, ⟨N'⟩, m1, m2, o, fr, frr⟩ :=
        nfU_gran
          hGr hG hWh hw hu.r07 hu.r37 hg7 hu.r19 h17 (by omega) hu.r14 h35 (by omega) rfl hA
          h30 hu.r11 hu.r20 hu.r25 hu.r26 hu.r29 (hdesc C0 rfl rfl rfl) hdh hd5 (by omega) rfl
          (by show gradeStart g i + gradeLen P.n g i + 1 ≤ P.n; omega) hNW hc
          (auto gradeGran_mono) (by omega)
      refine ⟨c', k, e, by omega, hw', a1, a2, fun C' a b f => ?_,
      by omega, by omega, o,
        by grind,
        fun r hr => frr r (hb0 r hr)⟩
      have : C0 = C' := chain_eq a.symm b.symm f.symm
      grind
