module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutCore

/-!
# WP-G, part 15: the upward dyadic sweep on the RAM

`dyUp emit` hands the blocks of a dyadic cover of `[q₀, q₀ + L)` to `emit`, as pieces of the walk
from the vertex `c₀` (`dyUp_exec`): at most `2 (log₂ L + 1)` pieces, chained from `c₀` to
`c₀ + L`, each valid by the hypothesis `hblk` on blocks.
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {P : Polygon} {W g L tg A₀ Pb x Tb Hb q₀ c₀ K qq : ℕ} {m₀ : ℕ → ℕ} {Pv : Pc → Prop}
  {I : List Pc → Config → Prop} {ps₀ ps : List Pc} {cc d : Config} {emit : Stmt}

/-- **A block piece** in the registers. -/
theorem pcBlock_exec (c : Config) (hw : WordsBounded W c) (x dir : ℕ)
    (hx : x < 150050 ∨ 150059 ≤ x) (hdir : dir ≤ W)
    (h90 : c.nreg 150090 = 0)
    (hwW : c.nreg 150085 + c.nreg 150084 ≤ W)
    (hent : 0 < c.nreg 150082 → c.nreg 150034 + c.nreg 150082 ≤ W ∧
      c.nmem (c.nreg 150034 + c.nreg 150082) + 3 * c.nreg 150077 ≤ W) :
    runs P W (pcBlock x dir) c 15 c', c'.nreg 150050 = c.nreg 150085 ∧ c'.nreg 150051 = 0 ∧
      c'.nreg 150052 = c.nreg 150085 + c.nreg 150084 ∧ c'.nreg 150053 = 0 ∧
      c'.nreg 150054 = (if 0 < c.nreg 150082 then 1 else 0) ∧
      (0 < c.nreg 150082 → c'.nreg 150055 =
        c.nmem (c.nreg 150034 + c.nreg 150082) + 3 * c.nreg 150077) ∧
      c'.nreg 150056 = c.nreg x ∧ c'.nreg 150057 = dir ∧ c'.nreg 150058 = c.nreg 150084 ∧
      (agreesOn r c' c, (r < 150050 ∨ 150059 ≤ r) → r ≠ 150075 → r ≠ 150076) ∧
      c'.nmem = c.nmem := by
  obtain ⟨c₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.copyN 150050 150085, .constN 150051 0, .addN 150052 150085 150084,
        .constN 150053 0, .copyN 150056 x, .constN 150057 dir, .copyN 150058 150084]) c 7 c₁,
    c₁.nreg 150050 = c.nreg 150085 ∧ c₁.nreg 150051 = 0 ∧
      c₁.nreg 150052 = c.nreg 150085 + c.nreg 150084 ∧ c₁.nreg 150053 = 0 ∧
      c₁.nreg 150056 = c.nreg x ∧ c₁.nreg 150057 = dir ∧ c₁.nreg 150058 = c.nreg 150084 ∧
      (agreesOn r c₁ c, (r < 150050 ∨ 150059 ≤ r)) ∧ c₁.nmem = c.nmem := by
    exec_block
    all_goals first | (config_simp; omega) | exact hdir | skip
    · refine ⟨rfl, by config_simp, by config_simp, by config_simp, by config_simp, ?_, by config_simp,
        by config_simp, fun r hr => ?_, rfl⟩
      · grind
      · simp only [upd]; grind
  have w₁ := e₁.wb_right
  have a90 : c₁.nreg 150090 = 0 := by grind
  have a82 : c₁.nreg 150082 = c.nreg 150082 := by grind
  by_cases hg : 0 < c.nreg 150082
  · obtain ⟨c₂, k₂, e₂, hk₂, v54, v55, r₂⟩ : runsEq P W (block [.constN 150054 1,
        .addN 150075 150034 150082, .loadN 150076 150075, .addN 150055 150076 150077,
        .addN 150055 150055 150077, .addN 150055 150055 150077]) c₁ 6 c₂,
    c₂.nreg 150054 = 1 ∧
        c₂.nreg 150055 = c.nmem (c.nreg 150034 + c.nreg 150082) + 3 * c.nreg 150077 ∧
        keeps c₂ c₁ [150054, 150055, 150075, 150076] ∧
        c₂.nmem = c₁.nmem := by
      exec_block
      all_goals grind
    refine ⟨c₂, k₁ + (k₂ + 1), e₁ ;; auto .ifLtN_true, by omega,
      (by grind), by grind, by grind, ?_, ?_, fun _ => v55, ?_, ?_, ?_, by grind⟩
    all_goals grind
  · refine ⟨_, k₁ + (1 + 2), e₁ ;; auto .ifLtN_false _
      (auto Exec.constN w₁ 150054 0), by omega, ?_, ?_, ?_, ?_, ?_, by omega,
      ?_, ?_, ?_, by grind⟩
    all_goals config_simp
    · omega
    · omega
    · omega
    all_goals grind

/-! ## The static context of a sweep -/

/-- The tables and bounds a sweep reads: the halving table at `Hb`, the powers of two at `Pb`
(up to `2^(tg + 1)`), all below `A₀ ≤ W`; the registers `34 … 36`, `90`, `91`. -/
structure SwEnv (n W A₀ Tb Hb Pb tg : ℕ) (m₀ : ℕ → ℕ) : Prop where
  half : ∀ x, x ≤ n → m₀ (Hb + x) = x / 2 ∧ Hb + x < A₀
  pow : ∀ j, j ≤ tg + 1 → m₀ (Pb + j) = 2 ^ j ∧ Pb + j < A₀
  aW : A₀ ≤ W

/-- The registers of the sweep that stay fixed. -/
def SwRegs (Tb Hb Pb : ℕ) (m₀ : ℕ → ℕ) (A₀ : ℕ) (c₀c : Config) (d : Config) : Prop :=
  (sameBelow A₀ d.nmem m₀) ∧ (agreesOn r d c₀c, 150000 ≤ r → r < 150044) ∧
    d.nreg 150090 = 0 ∧ d.nreg 150091 = 1 ∧ d.nreg 150034 = Tb ∧ d.nreg 150035 = Hb ∧
    d.nreg 150036 = Pb

/-- The piece of the block `(g, b)` of an upward sweep from `q₀` at the walk vertex `c₀`. -/
def upPc (c₀ q₀ g b e : ℕ) : Pc :=
  ⟨⟨c₀ + (b * 2 ^ g - q₀), 0⟩, ⟨c₀ + (b * 2 ^ g - q₀) + 2 ^ g, 0⟩, if 0 < g then 1 else 0, e,
    b * 2 ^ g, 1, 2 ^ g⟩

/-- The validity of the blocks, as the sweep needs it. -/
def UpBlocks (Pv : Pc → Prop) (m₀ : ℕ → ℕ) (W A₀ Tb c₀ q₀ L : ℕ) : Prop :=
  ∀ g b, q₀ ≤ b * 2 ^ g → (b + 1) * 2 ^ g ≤ q₀ + L →
    (0 < g → Tb + g < A₀ ∧ m₀ (Tb + g) + 3 * b ≤ W) ∧
      ∀ e, (0 < g → e = m₀ (Tb + g) + 3 * b) → Pv (upPc c₀ q₀ g b e)

/-- The invariant of the ascending sweep. -/
def UpA (W : ℕ) (Pv : Pc → Prop) (I : List Pc → Config → Prop) (ps₀ : List Pc)
    (m₀ : ℕ → ℕ) (A₀ Tb Hb Pb tg q₀ L c₀ : ℕ) (cc d : Config) : Prop :=
  WordsBounded W d ∧ SwRegs Tb Hb Pb m₀ A₀ cc d ∧
    ∃ x g ps', d.nreg 150080 = x ∧ d.nreg 150081 = q₀ + L ∧ d.nreg 150082 = g ∧
      x = d.nreg 150083 * 2 ^ g ∧ d.nreg 150084 = 2 ^ g ∧ d.nreg 150085 = c₀ + (x - q₀) ∧
      d.nreg 150087 = x + 2 ^ g ∧ d.nreg 150088 = q₀ + L + 1 ∧ q₀ ≤ x ∧ x ≤ q₀ + L ∧
      I (ps₀ ++ ps') d ∧ Chained ⟨c₀, 0⟩ ps' ⟨c₀ + (x - q₀), 0⟩ ∧ (∀ pc ∈ ps', Pv pc) ∧
      ps'.length ≤ g ∧ (g = 0 ∨ 2 ^ (g - 1) ≤ L) ∧ g ≤ tg + 1

theorem pow_le_of_le (h : 2 ^ g ≤ L) (hL : L ≤ 2 ^ tg) : g ≤ tg :=
  (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (h.trans hL)

/-- The end of a step of the ascending sweep: double the block size. -/
theorem upATail_exec (d : Config)
    (hw : WordsBounded W d) (hm : sameBelow A₀ d.nmem m₀) (h36 : d.nreg 150036 = Pb)
    (h82 : d.nreg 150082 = g) (h80 : d.nreg 150080 = x) (h91 : d.nreg 150091 = 1)
    (hpow : m₀ (Pb + (g + 1)) = 2 ^ (g + 1) ∧ Pb + (g + 1) < A₀) (hA : A₀ ≤ W)
    (hxW : x + 2 ^ (g + 1) ≤ W) :
    runsEq P W (block [.addN 150082 150082 150091, .addN 150075 150036 150082,
        .loadN 150084 150075, .copyN 150083 150086, .addN 150087 150080 150084]) d 5 d',
      d'.nreg 150082 = g + 1 ∧ d'.nreg 150084 = 2 ^ (g + 1) ∧
      d'.nreg 150083 = d.nreg 150086 ∧ d'.nreg 150087 = x + 2 ^ (g + 1) ∧
      keeps d' d [150075, 150082, 150083, 150084, 150087] ∧ d'.nmem = d.nmem := by
  exec_block
  all_goals grind


/-- Building the invariant of the ascending sweep. -/
theorem mkUpA
    (x g : ℕ) (ps' : List Pc)
    (hw : WordsBounded W d) (hm : sameBelow A₀ d.nmem m₀)
    (hk : agreesOn r d cc, 150000 ≤ r → r < 150044) (h90 : d.nreg 150090 = 0)
    (h91 : d.nreg 150091 = 1) (h34 : d.nreg 150034 = Tb) (h35 : d.nreg 150035 = Hb)
    (h36 : d.nreg 150036 = Pb) (h80 : d.nreg 150080 = x) (h81 : d.nreg 150081 = q₀ + L)
    (h82 : d.nreg 150082 = g) (hx : x = d.nreg 150083 * 2 ^ g) (h84 : d.nreg 150084 = 2 ^ g)
    (h85 : d.nreg 150085 = c₀ + (x - q₀)) (h87 : d.nreg 150087 = x + 2 ^ g)
    (h88 : d.nreg 150088 = q₀ + L + 1) (hqx : q₀ ≤ x) (hxy : x ≤ q₀ + L)
    (hI : I (ps₀ ++ ps') d) (hch : Chained ⟨c₀, 0⟩ ps' ⟨c₀ + (x - q₀), 0⟩)
    (hv : ∀ pc ∈ ps', Pv pc) (hlen : ps'.length ≤ g) (hg : g = 0 ∨ 2 ^ (g - 1) ≤ L)
    (hgt : g ≤ tg + 1) : UpA W Pv I ps₀ m₀ A₀ Tb Hb Pb tg q₀ L c₀ cc d :=
  ⟨hw, ⟨hm, hk, h90, h91, h34, h35, h36⟩, x, g, ps', h80, h81, h82, hx, h84, h85, h87, h88, hqx,
    hxy, hI, hch, hv, hlen, hg, hgt⟩

/-- The tail block of a step of the ascending sweep. -/
def upATail : Stmt := block [.addN 150082 150082 150091, .addN 150075 150036 150082,
  .loadN 150084 150075, .copyN 150083 150086, .addN 150087 150080 150084]

/-- The odd branch of a step of the ascending sweep. -/
def upAOdd (emit : Stmt) : Stmt :=
  .instr (.copyN 150077 150083) ;;
    pcBlock 150080 1 ;;
      emit ;; block [.addN 150080 150080 150084, .addN 150085 150085 150084,
        .addN 150086 150086 150091]

theorem upABody_eq (emit : Stmt) : upABody emit =
    block [.addN 150075 150035 150083, .loadN 150086 150075, .addN 150075 150086 150086] ;;
      .ifLtN 150075 150083 (upAOdd emit) .skip ;; upATail := rfl

section
variable (hE : EmitOK P W emit A₀ Pv I K)
include hE

/-- **After the optional block**: the tail re-establishes the invariant with `g + 1`. -/
theorem upA_after
    (env : SwEnv P.n W A₀ Tb Hb Pb tg m₀) (hW : c₀ + L + 2 ≤ W) (hW' : 3 * L + 2 * P.n + 4 ≤ W)
    (hqL : q₀ + L ≤ P.n) (d₅ : Config) (w₅ : WordsBounded W d₅) (x' h' g : ℕ) (ps'' : List Pc)
    (hgt : g ≤ tg) (hgL : 2 ^ g ≤ L)
    (m₅ : sameBelow A₀ d₅.nmem m₀) (s₅ : agreesOn r d₅ cc, 150000 ≤ r → r < 150044)
    (a90 : d₅.nreg 150090 = 0) (a91 : d₅.nreg 150091 = 1) (a34 : d₅.nreg 150034 = Tb)
    (a35 : d₅.nreg 150035 = Hb) (a36 : d₅.nreg 150036 = Pb) (a82 : d₅.nreg 150082 = g)
    (a80 : d₅.nreg 150080 = x') (a81 : d₅.nreg 150081 = q₀ + L)
    (a85 : d₅.nreg 150085 = c₀ + (x' - q₀)) (a88 : d₅.nreg 150088 = q₀ + L + 1)
    (hx' : x' = h' * 2 ^ (g + 1)) (a86 : d₅.nreg 150086 = h') (hq' : q₀ ≤ x') (hx'L : x' ≤ q₀ + L)
    (hI₅ : I (ps₀ ++ ps'') d₅) (hch₅ : Chained ⟨c₀, 0⟩ ps'' ⟨c₀ + (x' - q₀), 0⟩)
    (hv₅ : ∀ pc ∈ ps'', Pv pc) (hl₅ : ps''.length ≤ g + 1) :
    runsEq P W upATail d₅ 5 d₆,
      UpA W Pv I ps₀ m₀ A₀ Tb Hb Pb tg q₀ L c₀ cc d₆ ∧ d₆.nreg 150082 = g + 1 := by
  obtain ⟨hp1⟩ := auto env.pow (g + 1)
  obtain ⟨d₆, k₆, e₆, hk₆, b82, b84, b83, b87, r₆⟩ := auto upATail_exec (P := P) d₅ w₅
    m₅ a36 a82 a80 a91 _ env.aW
  refine ⟨d₆, k₆, e₆, hk₆, auto mkUpA x' (g + 1) ps'' e₆.wb_right
    _
    _
    _
    _
    _
    _
    _
    _
    _
    b82 _ b84
    _ b87
    _ hq' hx'L
    (hE.stable _ _ _ hI₅ (auto exec_frameB)) hch₅ hv₅ hl₅ ((by grind)), b82⟩

/-- **The odd branch**: the block `(g, qq)` is handed to `emit`. -/
theorem upA_odd
    (hblk : UpBlocks Pv m₀ W A₀ Tb c₀ q₀ L)
    (hW : c₀ + L + 2 ≤ W) (hW' : 3 * L + 4 ≤ W) (hA : A₀ ≤ W) (hqW : q₀ + L ≤ W)
    (d₁ : Config) (w₁ : WordsBounded W d₁) (hm : sameBelow A₀ d₁.nmem m₀)
    (h90 : d₁.nreg 150090 = 0) (h91 : d₁.nreg 150091 = 1) (h34 : d₁.nreg 150034 = Tb)
    (h80 : d₁.nreg 150080 = x) (h82 : d₁.nreg 150082 = g) (h83 : d₁.nreg 150083 = qq)
    (h84 : d₁.nreg 150084 = 2 ^ g) (h85 : d₁.nreg 150085 = c₀ + (x - q₀))
    (hx : x = qq * 2 ^ g) (hqx : q₀ ≤ x) (hxy : x + 2 ^ g ≤ q₀ + L) (hI : I ps d₁)
    (h86 : d₁.nreg 150086 + 1 ≤ W) :
    ∃ d₅ k₅ e, Exec P W (upAOdd emit) d₁ d₅ k₅ ∧ k₅ ≤ K + 20 ∧ Pv (upPc c₀ q₀ g qq e) ∧
      I (ps ++ [upPc c₀ q₀ g qq e]) d₅ ∧ d₅.nreg 150080 = x + 2 ^ g ∧
      d₅.nreg 150085 = c₀ + (x - q₀) + 2 ^ g ∧ d₅.nreg 150086 = d₁.nreg 150086 + 1 ∧
      (agreesOn r d₅ d₁, ((150000 ≤ r ∧ r < 150044) ∨ r = 150081 ∨ r = 150082 ∨ r = 150088 ∨
        r = 150090 ∨ r = 150091 ∨ r = 150083)) ∧
      (sameBelow A₀ d₅.nmem d₁.nmem) := by
  obtain ⟨hblk1⟩ := auto hblk g qq
  have ex₂ := Exec.copyN (P := P) w₁ 150077 150083
  set d₂ := ({ d₁ with nreg := upd d₁.nreg 150077 (d₁.nreg 150083) }) with hd₂
  have g2 : keeps d₂ d₁ [150077] := by grind
  have n77 : d₂.nreg 150077 = qq := by grind
  obtain ⟨d₃, k₃, e₃, hk₃⟩ :=
    auto pcBlock_exec (P := P) d₂ ex₂.wb_right 150080 1
  set pc := upPc c₀ q₀ g qq (d₃.nreg 150055) with hpc
  obtain ⟨d₄, k₄, e₄, hk₄, hI₄, kp⟩ := auto hE.run _ pc d₃ e₃.wb_right (hE.stable _ _ _ hI ((exec_frameB ex₂ (by decide)).trans (auto exec_frameB))) (by grind [PcRegs, upPc])
  have w₄ := e₄.wb_right
  have q86 : d₄.nreg 150086 = d₁.nreg 150086 := by
    grind
  obtain ⟨d₅, k₅, e₅, hk₅, a80, a85, a86⟩ : runsEq P W (block [.addN 150080 150080 150084, .addN 150085 150085 150084,
        .addN 150086 150086 150091]) d₄ 3 d₅,
    d₅.nreg 150080 = x + 2 ^ g ∧
      d₅.nreg 150085 = c₀ + (x - q₀) + 2 ^ g ∧ d₅.nreg 150086 = d₄.nreg 150086 + 1 ∧
      keeps d₅ d₄ [150080, 150085, 150086] ∧
      d₅.nmem = d₄.nmem := by
    exec_block
    all_goals grind
  refine ⟨d₅, 1 + (k₃ + (k₄ + k₅)), d₃.nreg 150055, ex₂ ;; e₃ ;; e₄ ;; e₅, by omega,
    by grind, hE.stable _ _ _ hI₄ (auto exec_frameB), a80, a85, by omega, ?_, ?_⟩
  all_goals grind

/-- **One step of the ascending sweep.** -/
theorem upABody_exec
    (env : SwEnv P.n W A₀ Tb Hb Pb tg m₀) (hblk : UpBlocks Pv m₀ W A₀ Tb c₀ q₀ L)
    (hqL : q₀ + L ≤ P.n) (hLtg : L ≤ 2 ^ tg) (hW : c₀ + L + 2 ≤ W) (hW' : 3 * L + 2 * P.n + 4 ≤ W)
    (hI : UpA W Pv I ps₀ m₀ A₀ Tb Hb Pb tg q₀ L c₀ cc d)
    (ht : d.nreg 150087 < d.nreg 150088) :
    ∃ d' k, Exec P W (upABody emit) d d' k ∧ UpA W Pv I ps₀ m₀ A₀ Tb Hb Pb tg q₀ L c₀ cc d' ∧
      k ≤ K + 40 ∧ Nat.log 2 L + 1 - d'.nreg 150082 < Nat.log 2 L + 1 - d.nreg 150082 := by
  obtain ⟨hw, ⟨hm, hk0, h90⟩, x, g, ps', h80, h81, h82, hx, h84, h85, h87,
    h88, hqx, hxy, hI', hch, hv, hlen⟩ := hI
  rw [h87, h88] at ht
  have hp := Nat.two_pow_pos g
  have hgL : 2 ^ g ≤ L := by omega
  have hgt := pow_le_of_le hgL hLtg
  have hgl := Nat.le_log_of_pow_le (by norm_num) hgL
  have hqqx : d.nreg 150083 ≤ x := by rw [hx]; exact Nat.le_mul_of_pos_right _ hp
  have hA := env.aW
  obtain ⟨hh1⟩ := auto env.half (d.nreg 150083)
  -- the half of `qq`
  obtain ⟨d₁, k₁, e₁, hk₁, o75, o86, r₁, m₁⟩ : runsEq P W (block [.addN 150075 150035 150083,
      .loadN 150086 150075, .addN 150075 150086 150086]) d 3 d₁,
    d₁.nreg 150075 = d.nreg 150083 / 2 + d.nreg 150083 / 2 ∧
      d₁.nreg 150086 = d.nreg 150083 / 2 ∧
      keeps d₁ d [150075, 150086] ∧ d₁.nmem = d.nmem := by
    exec_block
    all_goals grind
  have fr₁ : FrameB Scr d d₁ := auto exec_frameB
  rw [upABody_eq]
  by_cases hodd : d.nreg 150083 / 2 + d.nreg 150083 / 2 < d.nreg 150083
  · obtain ⟨d₅, k₅, e, e₅, hk₅, hpv, hI₅, a80, a85⟩ := auto upA_odd hE
      hblk _ _ hA _ d₁ e₁.wb_right _
      _ _
      _ _
      _ _
      _ _
      hx hqx _ (auto hE.stable)
    have kk : agreesOn r d₅ d, ((150000 ≤ r ∧ r < 150044) ∨ r = 150081 ∨ r = 150082 ∨ r = 150088 ∨
        r = 150090 ∨ r = 150091) := by grind
    have w₅ := e₅.wb_right
    obtain ⟨d₆, k₆, e₆, hk₆, hU, b82⟩ := upA_after hE env hW hW' hqL d₅ w₅ (x + 2 ^ g)
      (d.nreg 150083 / 2 + 1) g (ps' ++ [upPc c₀ q₀ g (d.nreg 150083) e]) hgt hgL
      (by grind)
      (fun r h1 h2 => (kk r (Or.inl ⟨h1, h2⟩)).trans (hk0 r h1 h2))
      (by grind) (by grind)
      (by grind) (by grind)
      (by grind) (by grind) a80
      (by grind) (by grind)
      (by grind)
      (by rw [hx, pow_succ]; have : d.nreg 150083 = 2 * (d.nreg 150083 / 2) + 1 := by omega
          grind)
      (by omega) (by omega) (by omega) (by rwa [← List.append_assoc])
      (by
        have h2 := hch.append (upPc c₀ q₀ g (d.nreg 150083) e) (by grind [upPc])
        grind [upPc])
      (by grind)
      (by grind)
    exact ⟨d₆, k₁ + ((k₅ + 1) + k₆), e₁ ;; auto .ifLtN_true ;; e₆, hU, by grind⟩
  · obtain ⟨d₆, k₆, e₆, hk₆, hU, b82⟩ := auto upA_after hE env hW hW' hqL d₁ e₁.wb_right x
      (d.nreg 150083 / 2) g ps' hgt hgL _
      (fun r h1 h2 => (auto r₁ r).trans (hk0 r h1 h2))
      _ _
      _ _
      _ _
      _ _
      _ _
      (by rw [hx, pow_succ]; have : d.nreg 150083 = 2 * (d.nreg 150083 / 2) := by omega
          grind)
      o86 hqx hxy (auto hE.stable)
    exact ⟨d₆, k₁ + ((0 + 2) + k₆), e₁ ;; auto .ifLtN_false _ (.skip e₁.wb_right) ;; e₆, hU, by grind⟩

end

/-! ## The descending sweep of the upward cover -/

/-- The invariant of the descending sweep. -/
def UpB (W : ℕ) (Pv : Pc → Prop) (I : List Pc → Config → Prop) (ps₀ : List Pc)
    (m₀ : ℕ → ℕ) (A₀ Tb Hb Pb tg q₀ L c₀ : ℕ) (cc d : Config) : Prop :=
  WordsBounded W d ∧ SwRegs Tb Hb Pb m₀ A₀ cc d ∧
    ∃ x g ps', d.nreg 150080 = x ∧ d.nreg 150081 = q₀ + L ∧ d.nreg 150082 = g ∧
      x = d.nreg 150083 * 2 ^ g ∧ d.nreg 150085 = c₀ + (x - q₀) ∧
      d.nreg 150088 = q₀ + L + 1 ∧ q₀ ≤ x ∧ x ≤ q₀ + L ∧ q₀ + L < x + 2 ^ g ∧
      I (ps₀ ++ ps') d ∧ Chained ⟨c₀, 0⟩ ps' ⟨c₀ + (x - q₀), 0⟩ ∧ (∀ pc ∈ ps', Pv pc) ∧
      ps'.length + g ≤ 2 * (Nat.log 2 L + 1) ∧ g ≤ tg + 1 ∧ 2 ^ g ≤ 2 * L + 1

theorem upBBody_eq (emit : Stmt) : upBBody emit =
    block [.subN 150082 150082 150091, .addN 150075 150036 150082, .loadN 150084 150075,
      .addN 150083 150083 150083, .copyN 150086 150083, .addN 150087 150080 150084] ;;
    .ifLtN 150087 150088 (upAOdd emit) .skip ;; .instr (.copyN 150083 150086) := rfl

/-- **One step of the descending sweep.** -/
theorem upBBody_exec
    (hE : EmitOK P W emit A₀ Pv I K)
    (env : SwEnv P.n W A₀ Tb Hb Pb tg m₀) (hblk : UpBlocks Pv m₀ W A₀ Tb c₀ q₀ L)
    (hqL : q₀ + L ≤ P.n) (hW : c₀ + L + 2 ≤ W) (hW' : 3 * L + 2 * P.n + 4 ≤ W)
    (hI : UpB W Pv I ps₀ m₀ A₀ Tb Hb Pb tg q₀ L c₀ cc d)
    (ht : d.nreg 150090 < d.nreg 150082) :
    ∃ d' k, Exec P W (upBBody emit) d d' k ∧ UpB W Pv I ps₀ m₀ A₀ Tb Hb Pb tg q₀ L c₀ cc d' ∧
      k ≤ K + 40 ∧ d'.nreg 150082 < d.nreg 150082 := by
  obtain ⟨hw, ⟨hm, hk0, h90, h91⟩, x, g, ps', h80, h81, h82, hx, h85,
    h88, hqx, hxy, hyx, hI', hch, hv, hlen⟩ := hI
  rw [h90, h82] at ht
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  have hp := Nat.two_pow_pos g'
  have hA := env.aW
  obtain ⟨hp1⟩ := auto env.pow g'
  set qq := d.nreg 150083 with hqq
  have hx2 : x = (qq + qq) * 2 ^ g' := by grind
  have hqqx : qq + qq ≤ x := by rw [hx2]; exact Nat.le_mul_of_pos_right _ hp
  have hxn : x ≤ P.n := by omega
  obtain ⟨d₁, k₁, e₁, hk₁, o82, o84, o83, o86, o87, r₁⟩ : runsEq P W (block [.subN 150082 150082 150091, .addN 150075 150036 150082, .loadN 150084 150075,
        .addN 150083 150083 150083, .copyN 150086 150083, .addN 150087 150080 150084]) d 6 d₁,
    d₁.nreg 150082 = g' ∧ d₁.nreg 150084 = 2 ^ g' ∧
      d₁.nreg 150083 = qq + qq ∧ d₁.nreg 150086 = qq + qq ∧ d₁.nreg 150087 = x + 2 ^ g' ∧
      keeps d₁ d [150075, 150082, 150083, 150084, 150086, 150087] ∧ d₁.nmem = d.nmem := by
    exec_block
    all_goals grind
  have fr₁ : FrameB Scr d d₁ := auto exec_frameB
  have k : agreesOn r d₁ d, ((150000 ≤ r ∧ r < 150044) ∨ r = 150080 ∨ r = 150081 ∨ r = 150085 ∨ r = 150088 ∨
      r = 150090 ∨ r = 150091) := by grind
  rw [upBBody_eq]
  -- the final copy
  have fin : ∀ (d₅ : Config) (k₅ x' : ℕ) (ps'' : List Pc),
      Exec P W (.ifLtN 150087 150088 (upAOdd emit) .skip) d₁ d₅ k₅ → k₅ ≤ K + 22 →
      (sameBelow A₀ d₅.nmem m₀) →
      (agreesOn r d₅ d₁, ((150000 ≤ r ∧ r < 150044) ∨ r = 150081 ∨ r = 150082 ∨ r = 150088 ∨ r = 150090 ∨
        r = 150091)) →
      d₅.nreg 150080 = x' → d₅.nreg 150085 = c₀ + (x' - q₀) → x' = d₅.nreg 150086 * 2 ^ g' →
      q₀ ≤ x' → x' ≤ q₀ + L → q₀ + L < x' + 2 ^ g' → I (ps₀ ++ ps'') d₅ →
      Chained ⟨c₀, 0⟩ ps'' ⟨c₀ + (x' - q₀), 0⟩ → (∀ pc ∈ ps'', Pv pc) →
      ps''.length ≤ ps'.length + 1 →
      ∃ d' k, Exec P W (block [.subN 150082 150082 150091, .addN 150075 150036 150082,
        .loadN 150084 150075, .addN 150083 150083 150083, .copyN 150086 150083,
        .addN 150087 150080 150084] ;;
        .ifLtN 150087 150088 (upAOdd emit) .skip ;; .instr (.copyN 150083 150086))
        d d' k ∧ UpB W Pv I ps₀ m₀ A₀ Tb Hb Pb tg q₀ L c₀ cc d' ∧ k ≤ K + 40 ∧
        d'.nreg 150082 < g' + 1 := by
    intro d₅ k₅ x' ps'' e₅ hk₅ m₅ k₅' a80 a85 hx' hq' hx'L hy' hI₅ hch₅ hv₅ hl₅
    have e₆ := Exec.copyN (P := P) e₅.wb_right 150083 150086
    set d₆ := ({ d₅ with nreg := upd d₅.nreg 150083 (d₅.nreg 150086) }) with hd₆
    have g6 : keeps d₆ d₅ [150083] := by grind
    have kk : agreesOn r d₆ d, ((150000 ≤ r ∧ r < 150044) ∨ r = 150081 ∨ r = 150088 ∨
        r = 150090 ∨ r = 150091) := by grind
    refine ⟨d₆, k₁ + (k₅ + 1), e₁ ;; e₅ ;; e₆, ⟨e₆.wb_right,
      ⟨by omega, by grind,
        by grind, by grind,
        by grind, by grind,
        by grind⟩,
      x', g', ps'', by grind, by grind,
      by grind,
      by grind, by grind,
      by grind, hq', hx'L, hy',
      hE.stable _ _ _ hI₅ (auto exec_frameB), hch₅, hv₅, by grind⟩,
      by grind⟩
  by_cases hodd : d₁.nreg 150087 < d₁.nreg 150088
  · rwd [o87, k, h88] at hodd
    obtain ⟨d₅, k₅, e, e₅, hk₅, hpv, hI₅, a80, a85⟩ := auto upA_odd hE hblk _ _ hA _ d₁ e₁.wb_right _
      _ _
      _ _ o82 o83 o84
      _ hx2 hqx _ (auto hE.stable)
    obtain ⟨d'⟩ := fin d₅ (k₅ + 1) (x + 2 ^ g')
      (ps' ++ [upPc c₀ q₀ g' (qq + qq) e])
      (auto .ifLtN_true) (by omega)
      (by grind) (by grind) a80
      (by grind) (by grind) (by omega) (by omega)
      (by omega) (by grind)
      (by
        have h2 := hch.append (upPc c₀ q₀ g' (qq + qq) e) (by grind [upPc])
        grind [upPc])
      (by grind)
      (by simp)
    grind
  · obtain ⟨d'⟩ := auto fin d₁ 2 x ps' (.ifLtN_false hodd (.skip e₁.wb_right)) _
      _ ((by omega)) _ _
      _ hqx hxy _ (auto hE.stable)
    grind

/-! ## The upward cover -/

theorem dyUp_eq (emit : Stmt) : dyUp emit =
    block [.copyN 150080 150070, .addN 150081 150070 150071, .addN 150088 150081 150091,
      .constN 150082 0, .copyN 150083 150070, .constN 150084 1, .copyN 150085 150040,
      .addN 150087 150080 150084] ;;
    .whileLtN 150087 150088 (upABody emit) ;;
      .whileLtN 150090 150082 (upBBody emit) ;; .instr (.copyN 150040 150085) := rfl

/-- **The upward dyadic cover** of `[q₀, q₀ + L)` from the walk vertex `c₀`. -/
theorem dyUp_exec
    (hE : EmitOK P W emit A₀ Pv I K)
 (c : Config)
    (env : SwEnv P.n W A₀ Tb Hb Pb tg m₀) (hblk : UpBlocks Pv m₀ W A₀ Tb c₀ q₀ L)
    (hqL : q₀ + L ≤ P.n) (hLtg : L ≤ 2 ^ tg) (hW : c₀ + L + 2 ≤ W) (hW' : 3 * L + 2 * P.n + 4 ≤ W)
    (hw : WordsBounded W c) (hm : sameBelow A₀ c.nmem m₀)
    (h90 : c.nreg 150090 = 0) (h91 : c.nreg 150091 = 1) (h34 : c.nreg 150034 = Tb)
    (h35 : c.nreg 150035 = Hb) (h36 : c.nreg 150036 = Pb) (h70 : c.nreg 150070 = q₀)
    (h71 : c.nreg 150071 = L) (h40 : c.nreg 150040 = c₀) (hI : I ps₀ c) :
    ∃ c' k ps', Exec P W (dyUp emit) c c' k ∧ k ≤ (2 * K + 90) * (Nat.log 2 L + 1) + 20 ∧
      I (ps₀ ++ ps') c' ∧ Chained ⟨c₀, 0⟩ ps' ⟨c₀ + L, 0⟩ ∧ (∀ pc ∈ ps', Pv pc) ∧
      ps'.length ≤ 2 * (Nat.log 2 L + 1) ∧ c'.nreg 150040 = c₀ + L ∧
      (agreesOn r c' c, 150000 ≤ r → r < 150044 → r ≠ 150040) ∧
      c'.nreg 150090 = 0 ∧ c'.nreg 150091 = 1 ∧ (sameBelow A₀ c'.nmem m₀) := by
  obtain ⟨c₁, k₁, e₁, hk₁, o80, o81, o88, o82, o83⟩ : runsEq P W (block [.copyN 150080 150070, .addN 150081 150070 150071,
        .addN 150088 150081 150091, .constN 150082 0, .copyN 150083 150070, .constN 150084 1,
        .copyN 150085 150040, .addN 150087 150080 150084]) c 8 c₁,
    c₁.nreg 150080 = q₀ ∧ c₁.nreg 150081 = q₀ + L ∧ c₁.nreg 150088 = q₀ + L + 1 ∧
      c₁.nreg 150082 = 0 ∧ c₁.nreg 150083 = q₀ ∧ c₁.nreg 150084 = 1 ∧ c₁.nreg 150085 = c₀ ∧
      c₁.nreg 150087 = q₀ + 1 ∧
      (agreesOn r c₁ c, r < 150080 ∨ 150089 ≤ r) ∧ c₁.nmem = c.nmem := by
    exec_block
    all_goals first | (grind; omega) | (grind; omega) |
      (config_simp; rw [h70]; omega) | omega | skip
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, rfl⟩
    all_goals first | (config_simp; rw [h70, h71, h91]) | grind |
      (config_simp; rw [h70]) | grind | config_simp | skip
    simp_upd
  obtain ⟨c₂, k₂, e₂, hA2, hx₂, hk₂⟩ := Exec.whileLtN_bounded (P := P) (a := 150087) (b := 150088)
    (body := upABody emit) (UpA W Pv I ps₀ m₀ A₀ Tb Hb Pb tg q₀ L c₀ c)
    (fun d => Nat.log 2 L + 1 - d.nreg 150082) (K + 40) (fun d hd => hd.1) (by grind [upABody_exec]) (auto mkUpA q₀ 0 [] e₁.wb_right ((by grind))
        _ _
        _ _
        _ _ o80 o81 o82
        _ _ _ _ o88 le_rfl
        _ (by rw [List.append_nil]; exact hE.stable _ _ _ hI (auto exec_frameB))
        (by simp [Chained]) (by simp) (by simp) (Or.inl rfl))
  obtain ⟨w₂, ⟨m₂, s₂, a90, a91, a34, a35, a36⟩, x, g, ps', a80, a81, a82, ax, a84, a85, a87, a88,
    aqx, axy, aI, ach, av, alen, ag1, agt⟩ := hA2
  rw_a87
  obtain ⟨c₃, k₃, e₃, hB3, hx₃, hk₃⟩ := Exec.whileLtN_bounded (P := P) (a := 150090) (b := 150082)
    (body := upBBody emit) (UpB W Pv I ps₀ m₀ A₀ Tb Hb Pb tg q₀ L c₀ c)
    (fun d => d.nreg 150082) (K + 40) (fun d hd => hd.1) (by grind [upBBody_exec]) ⟨w₂, ⟨m₂, s₂, a90, a91, a34, a35, a36⟩, x, g, ps', a80, a81, a82, ax, a85, a88, aqx, axy,
        by omega, aI, ach, av, by omega, agt, by
          rcases Nat.eq_zero_or_pos g with h0 | h0
          · grind
          · rcases ag1 with h | h
            · omega
            · have : 2 ^ g = 2 * 2 ^ (g - 1) := by rw [← pow_succ']; grind
              omega⟩
  obtain ⟨w₃, ⟨m₃, s₃, b90, b91, b34⟩, x₃, g₃, ps₃, b80, b81, b82, bx, b85, b88,
    bqx, bxy, byx, bI, bch, bv, blen, bgt⟩ := hB3
  rw [b90, b82] at hx₃
  rw [show g₃ = 0 by omega] at byx blen
  have hxL : x₃ = q₀ + L := by grind
  have e₄ := Exec.copyN (P := P) w₃ 150040 150085
  refine ⟨_, k₁ + (k₂ + (k₃ + 1)), ps₃, ?_, ?_,
    hE.stable _ _ _ bI (auto exec_frameB), by rw [hxL] at bch; simpa using bch, bv,
    by omega, by config_simp; rw [b85, hxL]; omega, fun r h1 h2 h3 => ?_, ?_, ?_, ?_⟩
  · exact e₁ ;; e₂ ;; e₃ ;; e₄
  · have_l1
    have_hk3
    grind
  · config_simp
    rw [auto upd_other, s₃ r h1 h2]
  · exact b90
  · exact b91
  · intro a ha; exact m₃ a ha
