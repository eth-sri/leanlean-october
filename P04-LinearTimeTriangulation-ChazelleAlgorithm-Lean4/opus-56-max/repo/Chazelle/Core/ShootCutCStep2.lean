module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutCStep

/-!
# WP-G, part 20: one step of the main loop on the RAM

* `runStep_exec`: at a walk vertex whose host point lies in a run: a stretch (climbing or
  descending) or, at a breakpoint, a single edge;
* `cStep_exec`: **a step on the double boundary** from the walk vertex `c ≠ f`: the host item of
  `c` (`locV`), the limit `lim` (the distance to the final vertex `f`, or to the top `2m + 6`),
  then a stretch or a single edge (`StepPost`).
-/

namespace Chazelle.Core.ShootCut

open Machine Programs SignK NFLoc
open Chazelle.Chain (sideE)

@[expose] public section

variable {a t n K c lim J r ℓ B E MD mode f : ℕ} {emit : Stmt} {I : List Pc → Config → Prop}
  {ps : List Pc}

variable {O : OracleIface} {P : Polygon} {C : Chain} {H : Host} {Hh h γ : ℕ} {m₀ : ℕ → ℕ}
  {A₀ W : ℕ}

/-- The limit of a step from `c` towards the final vertex `f`. -/
def limOf (C : Chain) (c f : ℕ) : ℕ := if f < c then 2 * C.m + 6 - c else f - c

/-- `q = (a + t) mod n` by one conditional subtraction. -/
theorem qOf_exec {P : Polygon} {W : ℕ} (e : Config) (hw : WordsBounded W e)
    (h68 : e.nreg 150068 = a) (h66 : e.nreg 150066 = t) (h27 : e.nreg 150027 = n)
    (hat : a + t < 2 * n) (hW : a + t ≤ W) :
    runs P W (.instr (.addN 150075 150068 150066) ;;
      .ifLtN 150075 150027 (.instr (.copyN 150070 150075))
        (.instr (.subN 150070 150075 150027))) e 4 e', e'.nreg 150070 = (a + t) % n ∧
      keeps e' e [150070, 150075] ∧ e'.nmem = e.nmem := by
  refine spec_seq (spec_instr (auto Exec.addN) fun w' => ?_)
  by_cases hlt : a + t < n
  · refine spec_ifLtN_true (by grind)
      (spec_instr (auto Exec.copyN) fun _ => ⟨by omega, ?_, by grind,
        rfl⟩)
    config_simp; rw [h68, h66, Nat.mod_eq_of_lt hlt]
  · refine spec_ifLtN_false (by grind)
      (spec_instr (auto Exec.subN) fun _ => ⟨by omega, ?_, by grind,
        rfl⟩)
    config_simp; rwd [h68, h66, h27, Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]

set_option hygiene false

local macro "obtain_d_2" : tactic => `(tactic| (
    obtain ⟨d', k, ex, hk', post⟩ := hC (K' := 0) (auto brk_run C)))

/-- **A step at a run point.** -/
theorem runStep_exec (S : SEnv O P C H Hh h γ m₀ A₀ W)
 (hE : EmitOK P W emit A₀ (VPc P C m₀ h γ) I K)
 (d e : Config) (hw : WordsBounded W e)
    (hm : sameBelow A₀ e.nmem m₀) (h40 : e.nreg 150040 = c)
    (h90 : e.nreg 150090 = 0) (h91 : e.nreg 150091 = 1) (h92 : e.nreg 150092 = 2)
    (h93 : e.nreg 150093 = 3) (h96 : e.nreg 150096 = 6)
    (h34 : e.nreg 150034 = m₀ (h + 2)) (h35 : e.nreg 150035 = m₀ (h + 3))
    (h36 : e.nreg 150036 = m₀ (h + 1) + 2) (h23 : e.nreg 150023 = C.m)
    (h27 : e.nreg 150027 = P.n) (h29 : e.nreg 150029 = 2 * C.m) (h61 : e.nreg 150061 = J)
    (h63 : e.nreg 150063 = 1 ↔ J < C.m) (h63' : e.nreg 150063 ≤ 1)
    (h66 : e.nreg 150066 = t) (h68 : e.nreg 150068 = a) (h69 : e.nreg 150069 = ℓ)
    (h72 : e.nreg 150072 = lim)
    (hk : agreesOn r e d, 150000 ≤ r → r < 150044 → r ≠ 150040)
    (hc6 : 6 ≤ c) (hc : c < 2 * C.m + 6) (hlim1 : 1 ≤ lim) (hlim : c + lim ≤ 2 * C.m + 6)
    (hlimγ : lim ≤ γ) (hJ : tJ C (c - 6) = J) (hr : r < H.length) (hrun : H[r] = .run a ℓ)
    (hu : uOf C (c - 6) = NFLoc.preLen P.sheared.n H r + t) (ht : t ≤ ℓ) (ha : a < P.n)
    (hℓ : ℓ < P.n) (hI : I ps e) :
    ∃ d' k L ps', Exec P W (runStep emit) e d' k ∧
      k ≤ (2 * K + 90) * (Nat.log 2 γ + 1) + 60 ∧
      StepPost (VPc P C m₀ h γ) I ps A₀ W m₀ (Brk C P.sheared.n H) c lim d d' ps' L := by
  have hQn := S.hQn
  have hn := S.hn
  have_hWn
  obtain ⟨e₂, k₂, ex₂, hk₂, o70, r₂, m₂⟩ := auto qOf_exec (P := P) e
  set q := (a + t) % P.n with hqdef
  have hq : (a + t) % P.sheared.n = q := by grind
  have hqn : q < P.n := auto Nat.mod_lt
  have hm₂ : sameBelow A₀ e₂.nmem m₀ := by grind
  have hI₂ := hE.stable _ _ _ hI (auto exec_frameB)
  have hC : ∀ {K' : ℕ}, Brk C P.sheared.n H (c - 6) → runs P W (single emit) e₂ (K + 7) d',
    StepPost (VPc P C m₀ h γ) I ps A₀ W m₀ (Brk C P.sheared.n H) c lim d d'
        [sgPc c] 1 := fun hb =>
    auto single_post S hE d e₂ ex₂.wb_right
  have hcost : K + 7 ≤ (2 * K + 90) * (Nat.log 2 γ + 1) := by
    grind
  have e91 : e₂.nreg 150091 = 1 := by grind
  have e90 : e₂.nreg 150090 = 0 := by grind
  have e66 : e₂.nreg 150066 = t := by grind
  have e69 : e₂.nreg 150069 = ℓ := by grind
  have e27 : e₂.nreg 150027 = P.n := by grind
  unfold runStep
  by_cases hb : e₂.nreg 150063 < e₂.nreg 150091
  · -- descending
    by_cases ht0 : e₂.nreg 150090 < e₂.nreg 150066
    · by_cases hq0 : e₂.nreg 150090 < e₂.nreg 150070
      · obtain ⟨d', k, L, ps', ex, hk', post⟩ := auto dn_post S hE d e₂ ex₂.wb_right hm₂
          _ e90 e91
          _ _
          _ _
          _ e66 o70
          _ _ hc6 hlim1 hlim hlimγ hJ _ hr hrun
          hu ht _ hq _ hI₂
        exact ⟨d', _, L, ps', ex₂ ;; .ifLtN_true hb (.ifLtN_true ht0 (.ifLtN_true hq0 ex)),
          by omega, post⟩
      · obtain_d_2
        exact ⟨d', _, 1, _, ex₂ ;; .ifLtN_true hb (.ifLtN_true ht0 (.ifLtN_false hq0 ex)),
          by omega, post⟩
    · obtain_d_2
      exact ⟨d', _, 1, _, ex₂ ;; .ifLtN_true hb (.ifLtN_false ht0 ex), by omega, post⟩
  · -- climbing
    have hJm : J < C.m := by
      grind
    by_cases htl : e₂.nreg 150066 < e₂.nreg 150069
    · rw [e66, e69] at htl
      have e₃ := auto Exec.addN (P := P) ex₂.wb_right 150075 150070 150091
      set e₃c := ({ e₂ with nreg := upd e₂.nreg 150075 (e₂.nreg 150070 + e₂.nreg 150091) } :
        Config) with he₃c
      have w₃ := e₃.wb_right
      have hI₃ := hE.stable _ _ _ hI₂ (auto exec_frameB)
      have hm₃ : sameBelow A₀ e₃c.nmem m₀ := by omega
      have hk₃ : agreesOn r e₃c d, 150000 ≤ r → r < 150044 → r ≠ 150040 :=
        by grind
      by_cases hq1 : e₃c.nreg 150075 < e₃c.nreg 150027
      · obtain ⟨d', k, L, ps', ex, hk', post⟩ := auto up_post S hE (ps := ps) d e₃c w₃ hm₃
          _ _
          _
          _ _
          _ _
          _ _
          _ _
          _ _ hk₃ hc6
          hlim1 hlim hlimγ hJ hJm hr hrun hu htl hq
          _ hI₃
        exact ⟨d', _, L, ps', ex₂ ;; .ifLtN_false hb (auto .ifLtN_true _
          (e₃ ;; .ifLtN_true hq1 ex)), by omega, post⟩
      · obtain ⟨d', k, ex, hk', post⟩ := auto single_post (K := K) S hE (ps := ps) d e₃c w₃ hm₃
          _ _
          _ _
          _ _
          hk₃ hc hlim1 (auto brk_run C)
        exact ⟨d', _, 1, _, ex₂ ;; .ifLtN_false hb (auto .ifLtN_true _
          (e₃ ;; .ifLtN_false hq1 ex)), by omega, post⟩
    · obtain_d_2
      exact ⟨d', _, 1, _, ex₂ ;; .ifLtN_false hb (.ifLtN_false htl ex), by omega, post⟩


theorem bloc_false (h : r < 150060 ∨ 150080 ≤ r) : Bloc r = false := by
  unfold Bloc Bl; simp; omega

/-- A host layout depends only on the memory below its end. -/
theorem hostAt_agree' {m m' : ℕ → ℕ} {H : Host} (h : HostAt m B H)
    (hE : B + 3 * H.length + 4 ≤ E) (hm : sameBelow E m' m) : HostAt m' B H := by
  grind [HostAt]

/-- **A step on the double boundary** from the walk vertex `c ≠ f`. -/
theorem cStep_exec (S : SEnv O P C H Hh h γ m₀ A₀ W)
 (hE : EmitOK P W emit A₀ (VPc P C m₀ h γ) I K)
 {s e : WPos} (d : Config) (hw : WordsBounded W d)
    (R : CoreRegs P C H Hh MD h γ mode s e m₀ d) (hm : sameBelow A₀ d.nmem m₀)
 (h40 : d.nreg 150040 = c) (h41 : d.nreg 150041 = f) (hc6 : 6 ≤ c)
    (hc : c < 2 * C.m + 6) (hf : f ≤ 2 * C.m + 5) (hcf : c ≠ f) (hlimγ : limOf C c f ≤ γ)
    (hI : I ps d) :
    ∃ d' k L ps', Exec P W (cStep emit) d d' k ∧
      k ≤ (2 * K + 90) * (Nat.log 2 γ + 1) + 1600 ∧
      StepPost (VPc P C m₀ h γ) I ps A₀ W m₀ (Brk C P.sheared.n H) c (limOf C c f) d d' ps' L := by
  have hQn := S.hQn
  have hN := S.hN
  have hNn := S.hNn
  have_hWn
  have hmN := C.m_lt
  have hsN := S.hs
  rw [hN] at hmN hsN
  have hHA := S.hHA
  have hAW := S.hAW
  -- `44 := c`
  have e₀ := Exec.copyN (P := P) hw 150044 150040
  set d₀ := ({ d with nreg := upd d.nreg 150044 (d.nreg 150040) } : Config) with hd₀
  have g₀ : keeps d₀ d [150044] := by grind
  obtain ⟨d₁, k₁, ex₁, hk₁, fr₁, o60, o61, o62, o63, o63', o64, found⟩ :=
    auto locV_exec (P := P) (W := W) (v := c) d₀ e₀.wb_right rfl (auto hostAt_agree' S.hH) (R.chain.of_frame fun r hr => g₀ r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega))
  have g₁ : agreesOn x d₁ d₀, (x < 150060 ∨ 150080 ≤ x) := fun x hx =>
    fr₁.1 x (bloc_false hx)
  have m₁ : d₁.nmem = d.nmem := fr₁.2.2.1
  -- the limit
  obtain ⟨d₂, k₂, ex₂, hk₂, o72, g₂, m₂⟩ : runs P W (.ifLtN 150041 150040
      (.instr (.subN 150072 150032 150040)) (.instr (.subN 150072 150041 150040))) d₁ 3 d₂,
    d₂.nreg 150072 = limOf C c f ∧ keeps d₂ d₁ [150072] ∧
      d₂.nmem = d₁.nmem := by
    have a41 : d₁.nreg 150041 = f := by grind
    have a40 : d₁.nreg 150040 = c := by grind
    unfold limOf
    by_cases hfc : f < c
    · refine spec_ifLtN_true (by omega) (spec_instr (Exec.subN ex₁.wb_right _ _ _)
        fun _ => ⟨by omega, ?_, fun x hx => by simp [hx], rfl⟩)
      config_simp; rw [show d₁.nreg 150032 = 2 * C.m + 6 by rw [auto g₁, auto g₀, R.h32], a40, ite_eq_left hfc]
    · refine spec_ifLtN_false (by omega) (spec_instr (Exec.subN ex₁.wb_right _ _ _)
        fun _ => ⟨by omega, ?_, fun x hx => by simp [hx], rfl⟩)
      config_simp; rw [a41, a40, ite_eq_right hfc]
  have g : agreesOn x d₂ d, (x < 150060 ∨ 150080 ≤ x) → x ≠ 150072 → x ≠ 150044 :=
    by grind
  have hI₂ := hE.stable _ _ _ hI ((exec_frameB e₀ (by decide)).trans ((exec_frameB ex₁ (by decide)).trans
        (auto exec_frameB)))
  have b40 : d₂.nreg 150040 = c := by grind
  have b90 : d₂.nreg 150090 = 0 := by rw [auto g, R.h90]
  have b91 : d₂.nreg 150091 = 1 := by rw [auto g, R.chain.h91]
  have b92 : d₂.nreg 150092 = 2 := by rw [auto g, R.h92]
  have b93 : d₂.nreg 150093 = 3 := by rw [auto g, R.chain.h93]
  have b96 : d₂.nreg 150096 = 6 := by rw [auto g, R.chain.h96]
  -- the item
  have hlim1 : 1 ≤ limOf C c f := by unfold limOf; split_ifs <;> omega
  obtain ⟨hr, hp1, hp2, h66, h67⟩ := found
  set r := d₁.nreg 150065 with hrdef
  set u := d₁.nreg 150064 with hudef
  have huOf : uOf C (c - 6) = u := by
    unfold uOf tJ; grind
  have hlo : Hh + 3 + 3 * r < A₀ := by omega
  have e67 : d₂.nreg 150067 = m₀ (Hh + 1 + 3 * r) := by
    grind
  have e68 : d₂.nreg 150068 = m₀ (Hh + 2 + 3 * r) := by
    grind
  have e69 : d₂.nreg 150069 = m₀ (Hh + 3 + 3 * r) := by
    grind
  obtain ⟨hit, -⟩ := NFLoc.hostAt_item S.hH hr
  have hsucc := NFLoc.preLen_succ P.n H hr
  have hcost : K + 7 ≤ (2 * K + 90) * (Nat.log 2 γ + 1) := by
    grind
  have hcore : ∀ (d' : Config) (k k' : ℕ) (L : ℕ) (ps' : List Pc),
      Exec P W (.ifLtN 150067 150091 (runStep emit) (single emit)) d₂ d' k' →
      k' ≤ (2 * K + 90) * (Nat.log 2 γ + 1) + 62 → k = 1 + (k₁ + (k₂ + k')) →
      StepPost (VPc P C m₀ h γ) I ps A₀ W m₀ (Brk C P.sheared.n H) c (limOf C c f) d d' ps' L →
      ∃ d' k L ps', Exec P W (cStep emit) d d' k ∧
        k ≤ (2 * K + 90) * (Nat.log 2 γ + 1) + 1600 ∧
        StepPost (VPc P C m₀ h γ) I ps A₀ W m₀ (Brk C P.sheared.n H) c (limOf C c f) d d' ps'
          L := by
    intro d' k k' L ps' ex hk' hk post
    refine ⟨d', k, L, ps', ?_, ?_, post⟩
    · rw [hk]; exact e₀ ;; ex₁ ;; ex₂ ;; ex
    · have := S.hlen; omega
  by_cases hcode : d₂.nreg 150067 < d₂.nreg 150091
  · -- a run
    set a := m₀ (Hh + 2 + 3 * r)
    set ℓ := m₀ (Hh + 3 + 3 * r)
    have hrun : H[r] = .run a ℓ := by rw [hit, show m₀ (Hh + 1 + 3 * r) = 0 by omega]; rfl
    have hwf := S.hwf _ (List.getElem_mem hr)
    rw [hrun] at hwf hsucc
    simp only [NFLoc.itemCnt] at hsucc
    obtain ⟨ha, hℓ⟩ := hwf
    obtain ⟨d', k', L, ps', ex, hk', post⟩ := auto runStep_exec S hE (ps := ps) (a := a) (ℓ := ℓ)
      (t := u - NFLoc.preLen P.n H r) (r := r) d d₂ ex₂.wb_right _ b40 b90 b91 b92 b93 b96
      (by rw [auto g, R.h34])
      (by rw [auto g, R.h35])
      (by rw [auto g, R.h36])
      (by rw [auto g, R.chain.h23])
      (by rw [auto g, R.h27])
      (by rw [auto g, R.chain.h29])
      (by rw [auto g₂, o61]) (by rw [auto g₂]; omega)
      (by rw [auto g₂]; omega) (by rw [auto g₂, h66]) e68 e69 o72 (fun r h1 h2 _ => auto g r)
      hc6 hc hlim1 (by unfold limOf; split_ifs <;> omega) hlimγ (by unfold tJ; rw [auto jOf_eq (C.sideS_lt C.sideBeta)])
    exact auto hcore d' _ (k' + 1) L ps' (.ifLtN_true hcode ex) _ rfl
  · -- a point item: a breakpoint
    have hpt : ∃ x, H[r] = .pt x := by
      rw [hit]; unfold NFLoc.itemOf
      rw [auto ite_eq_right]
      split_ifs <;> grind
    obtain ⟨x, hx⟩ := hpt
    have hb : Brk C P.sheared.n H (c - 6) := auto brk_pt C
    obtain ⟨d', k', ex, hk', post⟩ := auto single_post (K := K) S hE (ps := ps) d d₂ ex₂.wb_right _ b40 b90
      b91 b92 b93 b96 fun r h1 h2 _ => auto g r
    exact auto hcore d' _ (k' + 2) 1 _ (.ifLtN_false hcode ex) _ rfl
