module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvPFront

/-!
# Down-phase pieces (D4), part 11: the normal form of a leaf and the chord list of a piece

* `bruteCall_exec`: brute force on the leaf `v_a … v_{a+m}` (`m ≤ 64`), `γ' = 1` or `2`;
* `l41Call_exec`: Lemma 4.1 on the leaf (`m > 64`) at grade `g = ⌈log₂ m⌉ ≤ μ`;
* `listS_exec`: the chord list of a piece: empty for a connector, the wall-filtered chords of
  the leaf's normal form for a leaf (`leaf_list`), with its validity in the chain model of the
  piece, degree `≤ 4`, `γ`-semigranularity and the size bound against `lemma41Nat μ`.
-/

namespace Chazelle.Core.DrvP

open Machine Machine.Stmt Programs SignK

@[expose] public section

section exec

variable {s sB sL : Stmt} {k κB m κL μ γ' : ℕ} {O : OracleIface}

variable {P : Polygon} {W : ℕ}

/-- A store-free piece of the program writing registers of the driver's bands only. -/
theorem frame_of_wr {B : ℕ → Bool} {c c' : Config} (e : Exec P W s c c' k)
    (hs : wr B s = true) (hB : ∀ r, B r = true → bandOf r ∈ DrvR.drvBands)
    (hA : B ALLOC = false) : Frame DrvR.drvBands c c' k :=
  let F := exec_frameB e hs
  (by grind)

theorem band21_not_brute : 21 ∉ bruteBands := by decide
theorem band21_not_l41 : 21 ∉ l41Bands := by decide
theorem brute_sub : bruteBands ⊆ DrvR.drvBands := by decide
theorem l41_sub : l41Bands ⊆ DrvR.drvBands := by decide

section
variable (c : Config)

theorem rdB0 : rd c bBrute 0 = c.nreg 180000 := rfl
theorem rdB1 : rd c bBrute 1 = c.nreg 180001 := rfl
theorem rdB2 : rd c bBrute 2 = c.nreg 180002 := rfl
theorem rdB3 : rd c bBrute 3 = c.nreg 180003 := rfl
theorem rdL0 : rd c bL41 0 = c.nreg 160000 := rfl
theorem rdL1 : rd c bL41 1 = c.nreg 160001 := rfl
theorem rdL2 : rd c bL41 2 = c.nreg 160002 := rfl
theorem rdL3 : rd c bL41 3 = c.nreg 160003 := rfl
theorem rdL4 : rd c bL41 4 = c.nreg 160004 := rfl

end

/-- **Brute force on a short leaf.** -/
theorem bruteCall_exec (hBm : BruteM sB κB) (c : Config)
    (hw : WordsBounded W c) (hG : P.GoodEnv) (hW : hostWords P.n ≤ W)
    (h21 : c.nreg 218021 = 1) (hm1 : 1 ≤ c.nreg 218002) (hm64 : c.nreg 218002 ≤ 64)
    (ham : c.nreg 218004 + c.nreg 218002 + 1 ≤ P.n)
    (hroom : c.nreg ALLOC + κB * 274625 + 10 ≤ W) :
    ∃ c' k, Exec P W (bruteCall sB) c c' k ∧ k ≤ κB * 274625 + 10 ∧
      Frame DrvR.drvBands c c' k ∧
      (agreesOn r c' c, bandOf r = 21 → r ≠ 218015) ∧
      ∃ CQ : Chain, ∃ N₀ γ', CQ.P = P.sheared ∧ CQ.s = c.nreg 218004 ∧ CQ.m = c.nreg 218002 ∧
        Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (c'.nreg 218015) N₀) ∧
        IsCanonicalNF CQ.model P.sheared N₀ γ' 4 ∧
        ((c.nreg 218002 = 1 ∧ γ' = 1) ∨ (2 ≤ c.nreg 218002 ∧ γ' = 2)) := by
  have hW1 : 10 ≤ W := by omega
  -- the granularity
  obtain ⟨c₁, k₁, e₁, hk₁⟩ : runs P W (.ifLtN 218021 218002 (block [.constN 180002 2]) (block [.constN 180002 1])) c 3 c₁,
    ((c.nreg 218002 = 1 ∧ c₁.nreg 180002 = 1) ∨
        (2 ≤ c.nreg 218002 ∧ c₁.nreg 180002 = 2)) ∧
      keeps c₁ c [180002] ∧ FrameB (fun r => r == 180002) c c₁ := by
    by_cases h : c.nreg 218021 < c.nreg 218002
    · obtain ⟨c₁, k₁, e₁, hk₁, v, r⟩ : runsEq P W (block [.constN 180002 2]) c 1 c₁,
      c₁.nreg 180002 = 2 ∧ keeps c₁ c [180002] := by
        exec_block
        all_goals grind
      have ex := Exec.ifLtN_true (e := block [.constN 180002 1]) h e₁
      exact ⟨c₁, _, ex, by omega, by omega, r, auto exec_frameB⟩
    · obtain ⟨c₁, k₁, e₁, hk₁, v, r⟩ : runsEq P W (block [.constN 180002 1]) c 1 c₁,
      c₁.nreg 180002 = 1 ∧ keeps c₁ c [180002] := by
        exec_block
        all_goals grind
      have ex := Exec.ifLtN_false (t := block [.constN 180002 2]) h e₁
      exact ⟨c₁, _, ex, by omega, by omega, r, auto exec_frameB⟩
  have w₁ := e₁.wb_right
  -- the inputs
  obtain ⟨c₂, k₂, e₂, hk₂, v00, v01, v02'⟩ : runsEq P W (block [.copyN 180000 218004, .copyN 180001 218002]) c₁ 2 c₂,
    c₂.nreg 180000 = c.nreg 218004 ∧ c₂.nreg 180001 = c.nreg 218002 ∧
      c₂.nreg 180002 = c₁.nreg 180002 := by
    exec_block
    grind
  have F₁₂ :=
    (auto exec_frameB (Exec.seq e₁ e₂) : FrameB (fun r => decide (180000 ≤ r ∧ r < 180003))
      c c₂)
  have hA₂ : c₂.nreg ALLOC = c.nreg ALLOC := by grind
  -- the call
  have hγ1 : 1 ≤ c₂.nreg 180002 ∧ (c₂.nreg 180001 = 1 ∨ 2 ≤ c₂.nreg 180002) := by
    omega
  have hcost : κB * (c₂.nreg 180001 + 1) ^ 3 ≤ κB * 274625 := Nat.mul_le_mul_left _ (by
      rw [v01]
      calc (c.nreg 218002 + 1) ^ 3 ≤ 65 ^ 3 := auto Nat.pow_le_pow_left _ 3
        _ = 274625 := by norm_num)
  obtain ⟨c₃, k₃, e₃, hk₃, ⟨CQ, N₀, hCQ, hCs, hCm, hN₀, hcan⟩, F₃⟩ := hBm P W c₂ e₂.wb_right
    (by grind [rdB1, rdB2, rdB0])
    (by grind [rdB1])
  replace hk₃ : k₃ ≤ κB * 274625 := by grind [rdB1]
  have w₃ := e₃.wb_right
  -- the output
  obtain ⟨c₄, k₄, e₄, hk₄, v15, r₄⟩ : runsEq P W (block [.copyN 218015 180003]) c₃ 1 c₄,
    c₄.nreg 218015 = c₃.nreg 180003 ∧
      c₄ = { c₃ with nreg := upd c₃.nreg 218015 (c₃.nreg 180003) } := by
    exec_block
    grind
  have G₁ : Frame DrvR.drvBands c c₂ (k₁ + k₂) := auto DrvT.frame_drv
    ⟨F₁₂.1, F₁₂.2.1, F₁₂.2.2.2.1, F₁₂.2.2.2.2⟩
    fun r hr => by rw [DrvT.mem_drvBands]; grind
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, by omega, auto (G₁.trans ((F₃.mono brute_sub le_rfl).trans (frame_of_wr e₄ (B := fun r => r == 218015)
      (by decide) (fun r hr => by simp only [beq_iff_eq] at hr; subst hr; decide) (by decide)))).mono (by simp), ?_,
    CQ, N₀, c₂.nreg 180002, hCQ, by grind [rdB0], by grind [rdB1], ?_, ?_, ?_⟩
  · intro r hr h15
    rw [r₄]; simp only [upd, ite_eq_right h15]
    rw [auto F₃.1 r (by grind [band21_not_brute]),
      auto F₁₂.1 r]
  · rw [r₄]; simp only [upd_same]
    rw [show upd c₃.nreg 218015 (c₃.nreg 180003) ALLOC = c₃.nreg ALLOC by simp [upd, ALLOC]]
    rw [rdB3] at hN₀
    omega
  · rw [rdB2] at hcan; omega
  omega

theorem seven_le_clog (hm : 65 ≤ m) : 7 ≤ Nat.clog 2 m := by
  by_contra h
  push Not at h
  have h1 : m ≤ 2 ^ Nat.clog 2 m := auto Nat.le_pow_clog _ m
  have h2 : 2 ^ Nat.clog 2 m ≤ 2 ^ 6 := auto Nat.pow_le_pow_right
  omega

/-- **Lemma 4.1 on a long leaf.** -/
theorem l41Call_exec (hLm : L41M O sL κL) (c : Config)
    (hw : WordsBounded W c) (hG : P.GoodEnv) (hW : hostWords P.n ≤ W)
    (hgr : O.gradeCtx.holds P c.nmem (c.nreg 218008) (c.nreg ALLOC))
    (h21 : c.nreg 218021 = 1) (hm65 : 65 ≤ c.nreg 218002)
    (hμm : c.nreg 218002 ≤ 2 ^ μ) (hμΛ : μ ≤ c.nmem (c.nreg 218008))
    (ham : c.nreg 218004 + c.nreg 218002 + 1 ≤ P.n)
    (hroom : c.nreg ALLOC + 4 * μ + 9 + κL * (lemma41Nat μ + 1) ≤ W) :
    ∃ c' k, Exec P W (l41Call sL) c c' k ∧ k ≤ 4 * μ + 9 + κL * (lemma41Nat μ + 1) ∧
      Frame DrvR.drvBands c c' k ∧
      (agreesOn r c' c, bandOf r = 21 → r ≠ 218015 → r ≠ 218019 → r ≠ 218023) ∧
      ∃ CQ : Chain, ∃ N₀ g, CQ.P = P.sheared ∧ CQ.s = c.nreg 218004 ∧ CQ.m = c.nreg 218002 ∧
        Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (c'.nreg 218015) N₀) ∧
        IsCanonicalNF CQ.model P.sheared N₀ (gradeGran g) 4 ∧ 1 ≤ g ∧ g ≤ μ ∧
        c.nreg 218002 ≤ 2 ^ g := by
  obtain ⟨m, hm⟩ : ∃ m, c.nreg 218002 = m := by grind
  rw [hm] at hm65 hμm ham ⊢
  set g := Nat.clog 2 m with hg
  have hg7 := seven_le_clog hm65
  have hgμ : g ≤ μ := Nat.clog_le_of_le_pow hμm
  have hmg : m ≤ 2 ^ g := auto Nat.le_pow_clog _ m
  have hgm : 2 ^ (g - 1) < m := by
    have := auto Nat.pow_pred_clog_lt_self (b := 2) _ (x := m)
    omega
  -- the grade
  obtain ⟨c₁, k₁, e₁, hk₁, v19, r₁, m₁⟩ := auto clogS_exec (P := P) c
  rw [← hg] at v19 hk₁
  have w₁ := e₁.wb_right
  -- the inputs
  obtain ⟨c₂, k₂, e₂, hk₂, v0, v1, v2, v3, r₂, m₂⟩ : runsEq P W (block [.copyN 160000 218008, .copyN 160001 218004, .copyN 160002 218002,
        .copyN 160003 218019]) c₁ 4 c₂,
    c₂.nreg 160000 = c.nreg 218008 ∧ c₂.nreg 160001 = c.nreg 218004 ∧
      c₂.nreg 160002 = m ∧ c₂.nreg 160003 = g ∧
      (agreesOn r c₂ c₁, (r < 160000 ∨ 160004 ≤ r)) ∧ c₂.nmem = c₁.nmem ∧
      sameRest c₂ c₁ := by
    exec_block
    grind
  have_hA₂
  have hcost : κL * (lemma41Nat g + 1) ≤ κL * (lemma41Nat μ + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (lemma41Nat_mono hgμ) 1)
  -- the call
  obtain ⟨c₃, k₃, e₃, hk₃, ⟨CQ, N₀, hCQ, hCs, hCm, hN₀, hcan⟩, F₃⟩ := hLm P W c₂ e₂.wb_right
    (by grind [rdL2, rdL3, rdL1, rdL0])
    (by grind [rdL3])
  replace hk₃ : k₃ ≤ κL * (lemma41Nat μ + 1) := by grind [rdL3]
  rw [rdL1, v1] at hCs
  rw [rdL2, v2] at hCm
  rw [rdL3, v3] at hcan
  rw [rdL4] at hN₀
  have w₃ := e₃.wb_right
  -- the output
  obtain ⟨c₄, k₄, e₄, hk₄, v15, r₄⟩ : runsEq P W (block [.copyN 218015 160004]) c₃ 1 c₄,
    c₄.nreg 218015 = c₃.nreg 160004 ∧
      c₄ = { c₃ with nreg := upd c₃.nreg 218015 (c₃.nreg 160004) } := by
    exec_block
    grind
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, by omega, ((show Frame DrvR.drvBands c c₂ (k₁ + k₂) by
      refine ⟨fun r hr hra => ?_, by grind, by grind,
        (by grind), by grind⟩
      rw [r₂ r (by
          by_contra h; exact hr (by rw [DrvT.mem_drvBands]; unfold bandOf; omega)), r₁ r (fun h => hr (by rw [h]; decide)) fun h => hr (by rw [h]; decide)]).trans ((F₃.mono l41_sub le_rfl).trans (frame_of_wr e₄ (B := fun r => r == 218015)
      (by decide) (fun r hr => by simp only [beq_iff_eq] at hr; subst hr; decide) (by decide)))).mono (by simp) (by omega), ?_,
    CQ, N₀, g, hCQ, hCs, hCm, ?_, hcan, by omega, hgμ, hmg⟩
  · intro r hr h15 h19 h23
    rw [r₄]; simp only [upd, ite_eq_right h15]
    rw [auto F₃.1 r (by grind [band21_not_l41]),
      auto r₂ r, r₁ r h19 h23]
  · rw [r₄]; simp only [upd_same]
    grind

/-- Lemma 2.3 on the normal form of a leaf. -/
theorem k0_count {Q : Polygon} {CQ : Chain} {N₀ : NF} (hP : CQ.P.Simple)
    (hcan : IsCanonicalNF CQ.model Q N₀ γ' 4) :
    N₀.chords.length * (γ' + 1) ≤ 840 * (2 * CQ.m + 1) := by
  have := DownMath.trans_count hP hcan
  rwa [DrvT.ncard_F hcan.1.2.1] at this

/-- **The normal form of a leaf** (brute force or Lemma 4.1) and the facts of its wall-filtered
chord list in the chain model of the piece. -/
theorem nf0_exec (hLm : L41M O sL κL)
    (hBm : BruteM sB κB) (c : Config) (hw : WordsBounded W c) (hG : P.GoodEnv)
    (hW : hostWords P.n ≤ W)
    (hgr : O.gradeCtx.holds P c.nmem (c.nreg 218008) (c.nreg ALLOC))
    (h21 : c.nreg 218021 = 1) (h22 : c.nreg 218022 = 65) (hm1 : 1 ≤ c.nreg 218002)
    (hμm : c.nreg 218002 ≤ 2 ^ c.nreg 218005) (hμΛ : c.nreg 218005 ≤ c.nmem (c.nreg 218008))
    (ham : c.nreg 218004 + c.nreg 218002 + 1 ≤ P.n)
    (hγ : 2 * gradeGran (c.nreg 218005) ≤ c.nreg 218007)
    (CH : Chain) (hCHs : CH.P.Simple)
    (htwin : ∀ CQ : Chain, CQ.P = P.sheared → CQ.s = c.nreg 218004 → CQ.m = c.nreg 218002 →
      BoxT.Twin CQ CH)
    (hroom : c.nreg ALLOC + κB * 274625 + 12 + 4 * c.nreg 218005 +
      κL * (lemma41Nat (c.nreg 218005) + 1) ≤ W) :
    ∃ c' k, Exec P W (.ifLtN 218002 218022 (bruteCall sB) (l41Call sL)) c c' k ∧
      k ≤ κB * 274625 + 12 + 4 * c.nreg 218005 + κL * (lemma41Nat (c.nreg 218005) + 1) ∧
      Frame DrvR.drvBands c c' k ∧
      (agreesOn r c' c, bandOf r = 21 → r ≠ 218015 → r ≠ 218019 → r ≠ 218023) ∧
      ∃ N₀ : NF, Robust (c'.nreg ALLOC) c'.nmem (fun m => NFAt m (c'.nreg 218015) N₀) ∧
        CH.model.ChordTriplesOK P.sheared (BoxT.dropWalls N₀.triplesOf) ∧
        CH.model.DegLe
          (CH.model.famOf P.sheared (BoxT.dropWalls N₀.triplesOf)) 4 ∧
        CH.model.Semigranular
          (CH.model.famOf P.sheared (BoxT.dropWalls N₀.triplesOf)) (c.nreg 218007) ∧
        N₀.chords.length * (Nat.clog 2 N₀.chords.length + 1) ≤
          1950480 * (lemma41Nat (c.nreg 218005) + 1) ∧
        N₀.chords.length ≤ 108360 * (lemma41Nat (c.nreg 218005) + 1) := by
  obtain_μ
  rw [hμ] at hμm hμΛ hγ hroom ⊢
  have hQs : P.sheared.Simple := (shearInvariance P.epsOf P).1 hG.1
  by_cases h64 : c.nreg 218002 < c.nreg 218022
  · rw [h22] at h64
    obtain ⟨c₁, k₁, e₁, hk₁, F₁, r₁, CQ, N₀, γ', hCQ, hCs, hCm, hN₀, hcan, hγ'⟩ :=
      auto bruteCall_exec hBm c
    obtain ⟨hok, hdeg, hwt⟩ := leaf_list hG hCQ (auto htwin CQ) hCHs hcan
    have hK := k0_count (by grind) hcan
    rw [hCm] at hK
    have hK₀ : N₀.chords.length ≤ 108360 := by
      grind
    have hKc : N₀.chords.length * (Nat.clog 2 N₀.chords.length + 1) ≤ 1950480 := by
      have h1 := kcost_mono hK₀
      have h2 : Nat.clog 2 108360 ≤ 17 := auto Nat.clog_le_of_le_pow
      omega
    refine ⟨c₁, _, auto Exec.ifLtN_true, by omega,
      by grind, by grind, N₀, hN₀, hok, hdeg,
      semigranular_mono hwt (by grind), ?_, ?_⟩
    all_goals omega
  · rw [h22] at h64
    obtain ⟨c₁, k₁, e₁, hk₁, F₁, r₁, CQ, N₀, g, hCQ, hCs, hCm, hN₀, hcan, hg1, hgμ, hmg⟩ :=
      auto l41Call_exec hLm c
    obtain ⟨hok, hdeg, hwt⟩ := leaf_list hG hCQ (auto htwin CQ) hCHs hcan
    have hK := k0_count (by grind) hcan
    have hK2 : N₀.chords.length * 2 ^ Cost.ceilBeta g ≤ 2520 * 2 ^ g := by
      have h1 : N₀.chords.length * 2 ^ Cost.ceilBeta g ≤ N₀.chords.length * (gradeGran g + 1) :=
        auto Nat.mul_le_mul_left
      omega
    have hKc := kcost_le hg1 hK2
    have hmono := lemma41Nat_mono hgμ
    refine ⟨c₁, _, auto Exec.ifLtN_false, by omega,
      by grind, r₁, N₀, hN₀, hok, hdeg, semigranular_mono hwt ((Nat.mul_le_mul_left 2 (gradeGran_mono hgμ)).trans hγ), ?_, ?_⟩
    all_goals grind

/-- The constant of the chord list of a piece. -/
def κLst (κL κB : ℕ) : ℕ := κB * 274625 + κL + 4659540

attribute [grind =] κLst

set_option maxRecDepth 100000 in
theorem lst_cost (κL κB μ X : ℕ) (hX : μ + 1 ≤ X) :
    κB * 274625 + 12 + 4 * μ + κL * X + 43 * (108360 * X) + 22 ≤ κLst κL κB * X := by
  unfold κLst
  rw [show (κB * 274625 + κL + 4659540) * X = κB * 274625 * X + κL * X + 4659540 * X by ring, show 43 * (108360 * X) = 4659480 * X by ring]
  have h1 : κB * 274625 ≤ κB * 274625 * X := auto Nat.le_mul_of_pos_right
  grind

set_option maxHeartbeats 4000000 in
/-- **The chord list of a piece**: empty (connector) or the wall-filtered chords of the normal
form of the leaf, at `218016` (length `218017`), below the allocator. -/
theorem listS_exec (hLm : L41M O sL κL)
    (hBm : BruteM sB κB) (c : Config) (hw : WordsBounded W c) (hG : P.GoodEnv)
    (hW : hostWords P.n ≤ W)
    (hgr : O.gradeCtx.holds P c.nmem (c.nreg 218008) (c.nreg ALLOC))
    (h21 : c.nreg 218021 = 1) (h22 : c.nreg 218022 = 65)
    (hm1 : 1 ≤ c.nreg 218002) (hkind : c.nreg 218003 ≤ 1)
    (hleaf : c.nreg 218003 = 1 → c.nreg 218002 ≤ 2 ^ c.nreg 218005 ∧
      c.nreg 218005 ≤ c.nmem (c.nreg 218008) ∧ c.nreg 218004 + c.nreg 218002 + 1 ≤ P.n ∧
      2 * gradeGran (c.nreg 218005) ≤ c.nreg 218007)
    (hconn : c.nreg 218003 = 0 → c.nreg 218002 ≤ 64 ∧ 2 * c.nreg 218002 ≤ c.nreg 218007)
    (CH : Chain) (hCHs : CH.P.Simple) (hCm : CH.m = c.nreg 218002)
    (htwin : c.nreg 218003 = 1 → ∀ CQ : Chain, CQ.P = P.sheared → CQ.s = c.nreg 218004 →
      CQ.m = c.nreg 218002 → BoxT.Twin CQ CH)
    (hroom : c.nreg ALLOC + κLst κL κB * (lemma41Nat (c.nreg 218005) + 1) ≤ W) :
    ∃ c' k, Exec P W (listS sL sB) c c' k ∧
      k ≤ κLst κL κB * (lemma41Nat (c.nreg 218005) + 1) ∧ Frame DrvR.drvBands c c' k ∧
      (agreesOn r c' c, bandOf r = 21 → (r < 218015 ∨ 218024 ≤ r) → (r < 218070 ∨ 218081 ≤ r)) ∧
      ∃ L : List (ℕ × ℕ × ℕ), ChordListAt c'.nmem (c'.nreg 218016) L ∧
        c'.nreg 218017 = L.length ∧ c'.nreg 218016 + 3 * L.length ≤ c'.nreg ALLOC ∧
        CH.model.ChordTriplesOK P.sheared L ∧
        CH.model.DegLe (CH.model.famOf P.sheared L) 4 ∧
        CH.model.Semigranular (CH.model.famOf P.sheared L) (c.nreg 218007) ∧
        L.length * (Nat.clog 2 L.length + 1) ≤ 1950480 * (lemma41Nat (c.nreg 218005) + 1) := by
  obtain_μ
  rw [hμ] at hleaf hroom ⊢
  have hμl := le_lemma41Nat μ
  unfold listS
  by_cases hk : c.nreg 218003 < c.nreg 218021
  · -- a connector
    obtain ⟨c₁, k₁, e₁, hk₁, v16, v17, r₁⟩ : runsEq P W connS c 2 c₁,
      c₁.nreg 218016 = 0 ∧ c₁.nreg 218017 = 0 ∧
        keeps c₁ c [218016, 218017] := by
      exec_block
      all_goals grind
    obtain ⟨hok, hdeg, hwt⟩ := auto conn_list (P := P) hCHs (γ := c.nreg 218007)
    have G₁ := auto frame_of_wr e₁
      (B := fun r => decide (218016 ≤ r ∧ r < 218018))
    refine ⟨c₁, _, Exec.ifLtN_true hk e₁, ?_, by grind, by grind,
      [], fun i hi => by grind, by omega, by grind, hok, hdeg, hwt,
      by simp⟩
    grind
  · -- a leaf
    obtain ⟨hμm, hμΛ, ham, hγ⟩ := auto hleaf
    refine spec_ifLtN_false hk ?_
    unfold leafS
    obtain ⟨c₁, k₁, e₁, hk₁, F₁, r₁, N₀, hN₀, hok, hdeg, hwt, hKc, hK₀⟩ := auto nf0_exec hLm hBm c hw
      hG hW hgr h21 h22 hm1 _ _ ham
      _ CH hCHs (htwin (by omega)) (by
        rw [hμ]
        have := auto lst_cost κL κB μ (lemma41Nat μ + 1)
        omega)
    rw [hμ] at hk₁ hKc hK₀
    have hA₁ := F₁.2.2.2.2.2.2
    obtain ⟨c₂, k₂, e₂, hk₂⟩ :=
      dropS_exec c₁ e₁.wb_right hN₀ (by grind) (by
        have := auto lst_cost κL κB μ (lemma41Nat μ + 1)
        omega)
    set L := BoxT.dropWalls N₀.triplesOf with hL
    refine ⟨c₂, k₁ + k₂, e₁ ;; e₂, ?_, auto (F₁.trans (show Frame DrvR.drvBands c₁ c₂ k₂ by
        grind)).mono (by simp), ?_, L, ?_, ?_, ?_,
      hok, hdeg, hwt, (kcost_mono (by grind [BoxT.dropWalls, Core.NF.triplesOf])).trans hKc⟩
    · have := auto lst_cost κL κB μ (lemma41Nat μ + 1)
      omega
    all_goals grind
