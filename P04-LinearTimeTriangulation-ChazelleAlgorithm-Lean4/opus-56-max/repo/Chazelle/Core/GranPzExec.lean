module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranPzRam
public import Chazelle.Core.NFLocateSpec
public import Chazelle.Core.ShearInv

/-!
# WP-F, init part 3: correctness of `pzStmt`

`pz_exec`: for a model described at `r50000` and a walk edge `e < n`, code `h ≤ n`, the bit in
`r112` is `1` iff the edge `e` is counted and the position `⟨e, h⟩` has a nonzero parameter.
-/

namespace Chazelle.Core.Gran

open Machine Machine.Stmt Programs SignK NFLoc
open Chazelle.Chain (sideE)

@[expose] public section

variable {W MD e h : ℕ}

theorem wr_intIdx : wr Bdir intIdx = true := by decide

theorem pz_exec {P : Polygon} {M : Model} (hG : P.GoodEnv) (hW : P.n + 3 ≤ W)
    (c : Config) (hw : WordsBounded W c) (h50 : c.nreg 50000 = MD)
    (hMD : ModelDescAt c.nmem MD P.sheared M) (h23 : c.nreg 90023 = c.nmem MD)
    (h19 : c.nreg 90019 = 1) (h110 : c.nreg 90110 = e) (h111 : c.nreg 90111 = h)
    (he : e < M.W.n) (hh : h ≤ P.n) (hDW : MD + 6 ≤ W) (hCW : LocChainWF P W c.nmem MD) :
    runs P W pzStmt c 6000 c', FrameB Bpz c c' ∧ c'.nreg 90112 ≤ 1 ∧
      (c'.nreg 90112 = 1 ↔ M.counted e ∧ M.param P.sheared ⟨e, h⟩ ≠ 0) := by
  suffices hh' : ∃ c' k, Exec P W pzStmt c c' k ∧ k ≤ 6000 ∧ c'.nreg 90112 ≤ 1 ∧
      (c'.nreg 90112 = 1 ↔ M.counted e ∧ M.param P.sheared ⟨e, h⟩ ≠ 0) by
    obtain ⟨c', k, ex, hk, h1, h2⟩ := hh'
    exact ⟨c', k, ex, hk, exec_frameB ex wr_pzStmt, h1, h2⟩
  have_hQn
  have hgs := goodShear_epsOf hG.2
  have hdh : P.sheared.DistinctHeights := hgs.2.1
  have_hW1
  -- copy the edge
  have e₀ := Exec.copyN (P := P) hw 50002 90110
  set c₀ : Config := { c with nreg := upd c.nreg 50002 (c.nreg 90110) } with hc₀
  have w₀ : WordsBounded W c₀ := e₀.wb_right
  have r₀ : keeps c₀ c [50002] := by grind
  have x₀ : c₀.nreg 50002 = e := by grind
  have m₀ : c₀.nmem = c.nmem := rfl
  have d₀ : c₀.nreg 50000 = MD := by grind
  rcases hMD with ⟨hk0, H, C, hC, rfl⟩ | ⟨hk1, hbit, rfl⟩
  · -- the chain model
    obtain ⟨hlen, hwf, hHW, hs, hNW⟩ := hCW hk0 H C hC
    obtain ⟨hHost, hP, hs', hm', hT', hb'⟩ := hC
    have hNlen : C.P.n = (H.pts P.n).length := by
      grind [Polygon.n, Host.poly]
    have hmN := C.m_lt
    have hT := C.topIdx_le
    have hen : e < 2 * C.m + 7 := by simpa [Chain.model, C.sideWalk_n] using he
    have t0 : c₀.nreg 90023 < c₀.nreg 90019 := by
      grind
    obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W chHead c₀ 16 c₁,
      (c₁.nreg 50032 = 1 ∧ c₁.nreg 50060 = c.nmem (MD + 1) ∧ c₁.nreg 50052 = C.s ∧
          c₁.nreg 50053 = C.m ∧ c₁.nreg 50054 = C.topIdx ∧ c₁.nreg 50055 = c.nmem (MD + 5) ∧
          c₁.nreg 50081 = 6 ∧ c₁.nreg 50002 = e ∧ c₁.nreg 90111 = h ∧ c₁.nreg 90019 = 1 ∧
          c₁.nmem = c.nmem) := by
      unfold chHead
      exec_block
      all_goals try omega
      all_goals try (config_simp; rw [d₀]; omega)
      refine ⟨rfl, ?_⟩
      config_simp
      grind
    obtain ⟨q32, q60, q52, q53, q54, q55, q81, q02, q111, q19, qm⟩ := q
    have w₁ := e₁.wb_right
    by_cases hsm : e < 6
    · refine ⟨_, _, e₀ ;; .ifLtN_true t0 (e₁ ;; auto .ifLtN_true _
        (auto Exec.constN w₁ 90112 0)), by omega, by grind, ?_⟩
      grind [Chain.model]
    obtain_c₂_4
    have p53 : c₂.nreg 50053 = C.m := by grind
    by_cases hg : e - 6 - C.m < C.m
    · have hi : e - 6 < 2 * C.m := by omega
      have f₂ := auto exec_frameB e₂ (B := Bl [50056, 50057])
      obtain ⟨c₃, k₃, e₃, hk₃, -, sp₁, sp₂, hsp₁, hsp₂, a₃, b₃, l₁, l₂⟩ := auto chPts_exec (P := P) hG
        hW c₂ e₂.wb_right _ hwf hHW (by rw [← hNlen]; exact hNW) (by rw [← hNlen]; exact hs)
        (by rw [← hNlen]; exact hmN) hT hi (by rw [auto r₂, q32])
        (by rw [auto r₂, q60]) (by rw [auto r₂, q52]) p53
        (by rw [auto r₂, q54]) (by rw [auto r₂, q55])
      have c32 : c₃.nreg 50032 = 1 := by
        rw [auto (exec_frameB e₃ wr_chPts_fine).1, auto r₂, q32]
      obtain ⟨c₄, k₄, e₄, hk₄, v₄, r₄, m₄⟩ := hvS_exec (P := P) (dst := 90113) c₃ e₃.wb_right
        c32 a₃
      obtain ⟨c₅, k₅, e₅, hk₅, v₅, r₅, m₅⟩ := hvS_exec (P := P) (dst := 90114) c₄ e₄.wb_right
        (by rw [auto r₄, c32])
        (symPtIn_copy b₃ (auto r₄) (auto r₄) (auto r₄))
      have h111₅ : c₅.nreg 90111 = h := by
        rw [auto r₅, auto r₄, (exec_frameB e₃ wr_chPts_fine).1 _ (by decide), auto r₂,
          q111]
      have h19₅ : c₅.nreg 90019 = 1 := by
        rw [auto r₅, auto r₄, (exec_frameB e₃ wr_chPts_fine).1 _ (by decide), auto r₂,
          q19]
      obtain ⟨c₆, k₆, e₆, hk₆, q⟩ : runsEq P W (block [.constN 90112 0,
          .subN 90115 90111 90019]) c₅ 2 c₆,
        (c₆.nreg 90112 = 0 ∧
          c₆.nreg 90115 = h - 1 ∧ c₆.nreg 90111 = h ∧ c₆.nreg 90113 = hv sp₁ ∧
          c₆.nreg 90114 = hv sp₂ ∧ c₆.nreg 90019 = 1) := by
        have hw₅ := e₅.wb_right
        exec_block
        · omega
        · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> config_simp
          · rw [h111₅, h19₅]
          · exact h111₅
          · rw [auto r₅, v₄]
          · exact v₅
          · exact h19₅
      obtain ⟨q112, q115, q111', q113, q114, q19'⟩ := q
      obtain ⟨c₇, k₇, e₇, hk₇, b₇, i₇, -, -⟩ := tail3_exec (P := P) c₆ e₆.wb_right hW1
        90113 90114 90115 90113 q19' q112
      refine ⟨c₇, _, e₀ ;; .ifLtN_true t0 (e₁ ;; auto .ifLtN_false _ (e₂ ;;
        .ifLtN_true (by rw [q57, p53]; exact hg)
          (e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇))), ?_, b₇, ?_⟩
      · omega
      rw [i₇, q111', q113, q114, q115]
      -- the mathematics
      have hS : (if c.nmem (MD + 5) = 1 then C.topIdx else 2 * C.m - C.topIdx) =
          C.sideS C.sideBeta := by
        unfold Chain.sideS
        by_cases hb : C.sideBeta = true
        · rw [ite_eq_left (hb'.2 hb), ite_eq_left hb]
        · rw [ite_eq_right (mt hb'.1 hb), ite_eq_right hb]
      obtain ⟨i1, i2⟩ := sideIdx_pair C (e - 6)
      rw_hS
      have key := pz_chain C hdh hi (h := h) (by rw [hQn]; exact hh) (chain_vertex_host C hP _ (by rw [hQn]; exact hsp₁)) (chain_vertex_host C hP _ (by rw [hQn]; exact hsp₂))
        (by rw [hQn]; exact l₁) (by rw [hQn]; exact l₂)
      rw [show e - 6 + 6 = e by omega] at key
      rw [key]
      simp only [Chain.model]
      constructor
      · intro h'; exact ⟨⟨by omega, by omega⟩, h'⟩
      · intro h'; exact h'.2
    · refine ⟨_, _, e₀ ;; .ifLtN_true t0 (e₁ ;; auto .ifLtN_false _ (e₂ ;;
        .ifLtN_false (by rw [q57, p53]; exact hg) (auto Exec.constN e₂.wb_right 90112 0))),
        by omega, by simp [upd], ?_⟩
      simp only [upd, ite_true, Chain.model]
      constructor
      · intro h; exact auto absurd
      · rintro ⟨⟨-, h6⟩, -⟩; omega
  · -- the interior model
    have_hQ
    have hen : e < P.n := by
      simp only [Polygon.interiorModel] at he
      rw [interiorWalk_n P.sheared, hQn] at he
      exact he
    obtain ⟨c₁, k₁, e₁, hk₁, i41, -⟩ := intIdx_exec (P := P) hW c₀ w₀ (by rw [x₀]; exact hen)
      (by rw [d₀]; omega)
    have F₁ := exec_frameB e₁ wr_intIdx
    obtain ⟨c₂, k₂, e₂, hk₂, q⟩ : runsEq P W (block [.constN 90112 0,
        .subN 90115 90111 90019]) c₁ 2 c₂, (c₂.nreg 90112 = 0 ∧
        c₂.nreg 90115 = h - 1 ∧ c₂.nreg 90111 = h ∧ c₂.nreg 50041 = c₁.nreg 50041 ∧
        c₂.nreg 90019 = 1) := by
      have hw₁ := e₁.wb_right
      have a : c₁.nreg 90111 = h := by
        rw [F₁.1 _ (by decide), auto r₀, h111]
      have b : c₁.nreg 90019 = 1 := by rw [F₁.1 _ (by decide), auto r₀, h19]
      exec_block
      · omega
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> config_simp
        · rw [a, b]
        · exact a
        · exact b
    obtain ⟨q112, q115, q111', q41, q19'⟩ := q
    obtain ⟨c₃, k₃, e₃, hk₃, b₃, i₃, -, -⟩ := tail3_exec (P := P) c₂ e₂.wb_right hW1
      90115 50041 90115 50041 q19' q112
    refine ⟨c₃, _, e₀ ;; .ifLtN_false (by rw [auto r₀, auto r₀, h23, h19, hk1]; omega) (e₁ ;; e₂ ;; e₃), by omega, b₃, ?_⟩
    rw [i₃, q111', q115, q41, i41, x₀, d₀, m₀]
    have key := pz_int hQ hdh (e := e) (h := h) (by rw [hQn]; exact hen) (by rw [hQn]; exact hh)
    rw [show OutWalk.wv P.sheared.revOf P.sheared.n e =
        (if c.nmem (MD + 1) = 1 then e else P.n - 1 - e) by
        unfold OutWalk.wv Polygon.revOf
        rw [hQn]
        by_cases hl : P.sheared.LeftInside
        · rw [ite_eq_left (hbit.2 hl)]; simp [hl]
        · rw [ite_eq_right fun h' => hl (hbit.1 h')]; simp [hl]] at key
    rw [key]
    simp only [Polygon.interiorModel, true_and, and_self]
