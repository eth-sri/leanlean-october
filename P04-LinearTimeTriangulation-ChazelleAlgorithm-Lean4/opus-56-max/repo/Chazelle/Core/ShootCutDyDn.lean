module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutDyUp

/-!
# WP-G, part 16: the downward dyadic sweep on the RAM

`dyDn emit` hands the blocks of a dyadic cover of `[q₀ - L, q₀)`, from the top `q₀` down, to
`emit`, as pieces of the walk from the vertex `c₀` (`dyDn_exec`): at most `2 (log₂ L + 1)`
pieces, chained from `c₀` to `c₀ + L`, each valid by the hypothesis `hblk` on blocks.
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {P : Polygon} {W A₀ K Tb q₀ L c₀ y g qq Pb x Hb tg : ℕ} {emit : Stmt} {Pv : Pc → Prop}
  {I : List Pc → Config → Prop} {m₀ : ℕ → ℕ} {ps ps₀ : List Pc} {cc d : Config}

/-- The piece of the block `(g, b)` of a downward sweep from the top `q₀` at the walk vertex
`c₀`. -/
def dnPc (c₀ q₀ g b e : ℕ) : Pc :=
  ⟨⟨c₀ + (q₀ - (b + 1) * 2 ^ g), 0⟩, ⟨c₀ + (q₀ - (b + 1) * 2 ^ g) + 2 ^ g, 0⟩,
    if 0 < g then 1 else 0, e, b * 2 ^ g, 0, 2 ^ g⟩

/-- The validity of the blocks of a downward sweep. -/
def DnBlocks (Pv : Pc → Prop) (m₀ : ℕ → ℕ) (W A₀ Tb c₀ q₀ L : ℕ) : Prop :=
  ∀ g b, q₀ - L ≤ b * 2 ^ g → (b + 1) * 2 ^ g ≤ q₀ →
    (0 < g → Tb + g < A₀ ∧ m₀ (Tb + g) + 3 * b ≤ W) ∧
      ∀ e, (0 < g → e = m₀ (Tb + g) + 3 * b) → Pv (dnPc c₀ q₀ g b e)

/-- **The odd branch**: the block `(g, qq - 1)` below `y` is handed to `emit`. -/
theorem dn_odd
    (hE : EmitOK P W emit A₀ Pv I K)
 (hblk : DnBlocks Pv m₀ W A₀ Tb c₀ q₀ L)
    (hW : c₀ + L + 2 ≤ W) (hA : A₀ ≤ W) (hLq : L ≤ q₀)
    (d₁ : Config) (w₁ : WordsBounded W d₁) (hm : sameBelow A₀ d₁.nmem m₀)
    (h90 : d₁.nreg 150090 = 0) (h91 : d₁.nreg 150091 = 1) (h34 : d₁.nreg 150034 = Tb)
    (h81 : d₁.nreg 150081 = y) (h82 : d₁.nreg 150082 = g) (h83 : d₁.nreg 150083 = qq)
    (h84 : d₁.nreg 150084 = 2 ^ g) (h85 : d₁.nreg 150085 = c₀ + (q₀ - y))
    (hy : y = qq * 2 ^ g) (hyq : y ≤ q₀) (hxy : q₀ - L + 2 ^ g ≤ y) (hI : I ps d₁) :
    ∃ d₅ k₅ e, Exec P W (dnOdd emit) d₁ d₅ k₅ ∧ k₅ ≤ K + 20 ∧ Pv (dnPc c₀ q₀ g (qq - 1) e) ∧
      I (ps ++ [dnPc c₀ q₀ g (qq - 1) e]) d₅ ∧ d₅.nreg 150081 = y - 2 ^ g ∧
      d₅.nreg 150085 = c₀ + (q₀ - y) + 2 ^ g ∧
      (agreesOn r d₅ d₁, ((150000 ≤ r ∧ r < 150044) ∨ r = 150080 ∨ r = 150082 ∨ r = 150083 ∨
        r = 150086 ∨ r = 150090 ∨ r = 150091)) ∧
      (sameBelow A₀ d₅.nmem d₁.nmem) := by
  have hp := Nat.two_pow_pos g
  have hq1 : 1 ≤ qq := by
    grind
  have hyb : (qq - 1 + 1) * 2 ^ g = y := by grind
  have hyl : (qq - 1) * 2 ^ g = y - 2 ^ g := by grind
  obtain ⟨hblk1⟩ := auto hblk g (qq - 1)
  obtain ⟨d₂, k₂, e₂, hk₂⟩ : runsEq P W (block [.subN 150077 150083 150091, .subN 150078 150081 150084]) d₁ 2 d₂,
    d₂.nreg 150077 = qq - 1 ∧ d₂.nreg 150078 = y - 2 ^ g ∧
      keeps d₂ d₁ [150077, 150078] ∧ d₂.nmem = d₁.nmem := by
    exec_block
    grind
  obtain ⟨d₃, k₃, e₃, hk₃⟩ :=
    auto pcBlock_exec (P := P) d₂ e₂.wb_right 150078 0
  set pc := dnPc c₀ q₀ g (qq - 1) (d₃.nreg 150055) with hpc
  obtain ⟨d₄, k₄, e₄, hk₄, hI₄, kp⟩ := auto hE.run _ pc d₃ e₃.wb_right (hE.stable _ _ _ hI ((exec_frameB e₂ (by decide)).trans (auto exec_frameB))) (by grind [PcRegs, dnPc])
  have w₄ := e₄.wb_right
  obtain ⟨d₅, k₅, e₅, hk₅, a81, a85, r₅⟩ : runsEq P W (block [.subN 150081 150081 150084, .addN 150085 150085 150084]) d₄ 2 d₅,
    d₅.nreg 150081 = y - 2 ^ g ∧ d₅.nreg 150085 = c₀ + (q₀ - y) + 2 ^ g ∧
      keeps d₅ d₄ [150081, 150085] ∧ d₅.nmem = d₄.nmem := by
    exec_block
    all_goals grind
  refine ⟨d₅, k₂ + (k₃ + (k₄ + k₅)), d₃.nreg 150055, e₂ ;; e₃ ;; e₄ ;; e₅,
    by omega, by grind, hE.stable _ _ _ hI₄ (auto exec_frameB), a81, a85, ?_, ?_⟩
  all_goals grind

/-! ## The ascending sweep of the downward cover -/

/-- The invariant of the ascending sweep of the downward cover. -/
def DnA (W : ℕ) (Pv : Pc → Prop) (I : List Pc → Config → Prop) (ps₀ : List Pc)
    (m₀ : ℕ → ℕ) (A₀ Tb Hb Pb tg q₀ L c₀ : ℕ) (cc d : Config) : Prop :=
  WordsBounded W d ∧ SwRegs Tb Hb Pb m₀ A₀ cc d ∧
    ∃ y g ps', d.nreg 150080 = q₀ - L ∧ d.nreg 150081 = y ∧ d.nreg 150082 = g ∧
      y = d.nreg 150083 * 2 ^ g ∧ d.nreg 150084 = 2 ^ g ∧ d.nreg 150085 = c₀ + (q₀ - y) ∧
      d.nreg 150087 = q₀ - L + 2 ^ g ∧ d.nreg 150088 = y + 1 ∧ q₀ - L ≤ y ∧ y ≤ q₀ ∧
      I (ps₀ ++ ps') d ∧ Chained ⟨c₀, 0⟩ ps' ⟨c₀ + (q₀ - y), 0⟩ ∧ (∀ pc ∈ ps', Pv pc) ∧
      ps'.length ≤ g ∧ (g = 0 ∨ 2 ^ (g - 1) ≤ L) ∧ g ≤ tg + 1

/-- The tail block of a step of the ascending sweep of the downward cover. -/
def dnATail : Stmt := block [.addN 150082 150082 150091, .addN 150075 150036 150082,
  .loadN 150084 150075, .copyN 150083 150086, .addN 150087 150080 150084,
  .addN 150088 150081 150091]

theorem dnABody_eq (emit : Stmt) : dnABody emit =
    block [.addN 150075 150035 150083, .loadN 150086 150075, .addN 150075 150086 150086] ;;
      .ifLtN 150075 150083 (dnOdd emit) .skip ;; dnATail := rfl

theorem dnATail_exec (d : Config)
    (hw : WordsBounded W d) (hm : sameBelow A₀ d.nmem m₀) (h36 : d.nreg 150036 = Pb)
    (h82 : d.nreg 150082 = g) (h80 : d.nreg 150080 = x) (h81 : d.nreg 150081 = y)
    (h91 : d.nreg 150091 = 1)
    (hpow : m₀ (Pb + (g + 1)) = 2 ^ (g + 1) ∧ Pb + (g + 1) < A₀) (hA : A₀ ≤ W)
    (hxW : x + 2 ^ (g + 1) ≤ W) (hyW : y + 1 ≤ W) :
    runsEq P W dnATail d 6 d', d'.nreg 150082 = g + 1 ∧
      d'.nreg 150084 = 2 ^ (g + 1) ∧ d'.nreg 150083 = d.nreg 150086 ∧
      d'.nreg 150087 = x + 2 ^ (g + 1) ∧ d'.nreg 150088 = y + 1 ∧
      keeps d' d [150075, 150082, 150083, 150084, 150087, 150088] ∧ d'.nmem = d.nmem := by
  exec_block
  all_goals grind

section
variable (hE : EmitOK P W emit A₀ Pv I K) (env : SwEnv P.n W A₀ Tb Hb Pb tg m₀)
include hE env

/-- **After the optional block** of the ascending sweep of the downward cover. -/
theorem dnA_after
    (hW : c₀ + L + 2 ≤ W) (hW' : 3 * L + 2 * P.n + 4 ≤ W)
    (hq : q₀ ≤ P.n) (d₅ : Config) (w₅ : WordsBounded W d₅) (y' h' g : ℕ) (ps'' : List Pc)
    (hgt : g ≤ tg) (hgL : 2 ^ g ≤ L)
    (m₅ : sameBelow A₀ d₅.nmem m₀) (s₅ : agreesOn r d₅ cc, 150000 ≤ r → r < 150044)
    (a90 : d₅.nreg 150090 = 0) (a91 : d₅.nreg 150091 = 1) (a34 : d₅.nreg 150034 = Tb)
    (a35 : d₅.nreg 150035 = Hb) (a36 : d₅.nreg 150036 = Pb) (a82 : d₅.nreg 150082 = g)
    (a80 : d₅.nreg 150080 = q₀ - L) (a81 : d₅.nreg 150081 = y')
    (a85 : d₅.nreg 150085 = c₀ + (q₀ - y'))
    (hy' : y' = h' * 2 ^ (g + 1)) (a86 : d₅.nreg 150086 = h') (hq' : q₀ - L ≤ y') (hy'q : y' ≤ q₀)
    (hI₅ : I (ps₀ ++ ps'') d₅) (hch₅ : Chained ⟨c₀, 0⟩ ps'' ⟨c₀ + (q₀ - y'), 0⟩)
    (hv₅ : ∀ pc ∈ ps'', Pv pc) (hl₅ : ps''.length ≤ g + 1) :
    runsEq P W dnATail d₅ 6 d₆,
      DnA W Pv I ps₀ m₀ A₀ Tb Hb Pb tg q₀ L c₀ cc d₆ ∧ d₆.nreg 150082 = g + 1 := by
  obtain ⟨hp1⟩ := auto env.pow (g + 1)
  obtain ⟨d₆, k₆, e₆, hk₆, b82, b84, b83, b87, b88, r₆⟩ := auto dnATail_exec (P := P) d₅ w₅ m₅ a36 a82 a80 a81 a91 _ env.aW
  refine ⟨d₆, k₆, e₆, hk₆, ⟨e₆.wb_right, ⟨by grind,
    by grind,
    by grind,
    by grind,
    by grind,
    by grind,
    by grind⟩,
    y', g + 1, ps'',
    by grind,
    by grind,
    b82, by grind, b84,
    by grind,
    b87, b88, hq', hy'q, hE.stable _ _ _ hI₅ (auto exec_frameB), hch₅, hv₅, hl₅, by grind⟩, b82⟩

/-- **One step of the ascending sweep of the downward cover.** -/
theorem dnABody_exec
    (hblk : DnBlocks Pv m₀ W A₀ Tb c₀ q₀ L)
    (hq : q₀ ≤ P.n) (hLq : L ≤ q₀) (hLtg : L ≤ 2 ^ tg) (hW : c₀ + L + 2 ≤ W) (hW' : 3 * L + 2 * P.n + 4 ≤ W)
    (hI : DnA W Pv I ps₀ m₀ A₀ Tb Hb Pb tg q₀ L c₀ cc d)
    (ht : d.nreg 150087 < d.nreg 150088) :
    ∃ d' k, Exec P W (dnABody emit) d d' k ∧ DnA W Pv I ps₀ m₀ A₀ Tb Hb Pb tg q₀ L c₀ cc d' ∧
      k ≤ K + 40 ∧ Nat.log 2 L + 1 - d'.nreg 150082 < Nat.log 2 L + 1 - d.nreg 150082 := by
  obtain ⟨hw, ⟨hm, hk0, h90⟩, y, g, ps', h80, h81, h82, hy, h84, h85, h87,
    h88, hqy, hyq, hI', hch, hv, hlen⟩ := hI
  rw [h87, h88] at ht
  have hp := Nat.two_pow_pos g
  have hgL : 2 ^ g ≤ L := by omega
  have hgt := pow_le_of_le hgL hLtg
  have hgl := Nat.le_log_of_pow_le (by norm_num) hgL
  have hqqy : d.nreg 150083 ≤ y := by rw [hy]; exact Nat.le_mul_of_pos_right _ hp
  have hA := env.aW
  obtain ⟨hh1⟩ := auto env.half (d.nreg 150083)
  obtain ⟨d₁, k₁, e₁, hk₁, o75, o86, r₁, m₁⟩ : runsEq P W (block [.addN 150075 150035 150083,
      .loadN 150086 150075, .addN 150075 150086 150086]) d 3 d₁,
    d₁.nreg 150075 = d.nreg 150083 / 2 + d.nreg 150083 / 2 ∧
      d₁.nreg 150086 = d.nreg 150083 / 2 ∧
      keeps d₁ d [150075, 150086] ∧ d₁.nmem = d.nmem := by
    exec_block
    all_goals grind
  have fr₁ : FrameB Scr d d₁ := auto exec_frameB
  rw [dnABody_eq]
  by_cases hodd : d.nreg 150083 / 2 + d.nreg 150083 / 2 < d.nreg 150083
  · obtain ⟨d₅, k₅, e, e₅, hk₅, hpv, hI₅, a81, a85⟩ := auto dn_odd hE
      hblk _ hA hLq d₁ e₁.wb_right _
      _ _
      _ _
      _ _
      _ _
      hy hyq _ (auto hE.stable)
    have kk : agreesOn r d₅ d, ((150000 ≤ r ∧ r < 150044) ∨ r = 150080 ∨ r = 150082 ∨
        r = 150090 ∨ r = 150091) := by grind
    have w₅ := e₅.wb_right
    obtain ⟨d₆, k₆, e₆, hk₆, hU, b82⟩ := dnA_after hE env hW hW' hq d₅ w₅ (y - 2 ^ g)
      (d.nreg 150083 / 2) g (ps' ++ [dnPc c₀ q₀ g (d.nreg 150083 - 1) e]) hgt hgL
      (by grind)
      (fun r h1 h2 => (kk r (Or.inl ⟨h1, h2⟩)).trans (hk0 r h1 h2))
      (by grind) (by grind)
      (by grind) (by grind)
      (by grind) (by grind)
      (by grind) a81 (by omega)
      (by rw [hy, pow_succ]; nth_rewrite 1 [show d.nreg 150083 = 2 * (d.nreg 150083 / 2) + 1 by omega]; grind)
      (by grind) (by omega) (by omega)
      (by rwa [← List.append_assoc])
      (by
        have hq1 : 1 ≤ d.nreg 150083 := by
          omega
        have h2 := hch.append (dnPc c₀ q₀ g (d.nreg 150083 - 1) e) (by grind [dnPc])
        grind [dnPc])
      (by grind)
      (by grind)
    exact ⟨d₆, k₁ + ((k₅ + 1) + k₆), e₁ ;; auto .ifLtN_true ;; e₆, hU, by grind⟩
  · obtain ⟨d₆, k₆, e₆, hk₆, hU, b82⟩ := auto dnA_after hE env hW hW' hq d₁ e₁.wb_right y
      (d.nreg 150083 / 2) g ps' hgt hgL _
      (fun r h1 h2 => (auto r₁ r).trans (hk0 r h1 h2))
      _ _
      _ _
      _ _
      _ _
      _
      (by rw [hy, pow_succ]; have : d.nreg 150083 = 2 * (d.nreg 150083 / 2) := by omega
          grind)
      o86 hqy hyq (auto hE.stable)
    exact ⟨d₆, k₁ + ((0 + 2) + k₆), e₁ ;; auto .ifLtN_false _ (.skip e₁.wb_right) ;; e₆, hU, by grind⟩

end


/-! ## The descending sweep of the downward cover -/

/-- The invariant of the descending sweep of the downward cover. -/
def DnB (W : ℕ) (Pv : Pc → Prop) (I : List Pc → Config → Prop) (ps₀ : List Pc)
    (m₀ : ℕ → ℕ) (A₀ Tb Hb Pb tg q₀ L c₀ : ℕ) (cc d : Config) : Prop :=
  WordsBounded W d ∧ SwRegs Tb Hb Pb m₀ A₀ cc d ∧
    ∃ y g ps', d.nreg 150080 = q₀ - L ∧ d.nreg 150081 = y ∧ d.nreg 150082 = g ∧
      y = d.nreg 150083 * 2 ^ g ∧ d.nreg 150085 = c₀ + (q₀ - y) ∧
      q₀ - L ≤ y ∧ y ≤ q₀ ∧ y < q₀ - L + 2 ^ g ∧
      I (ps₀ ++ ps') d ∧ Chained ⟨c₀, 0⟩ ps' ⟨c₀ + (q₀ - y), 0⟩ ∧ (∀ pc ∈ ps', Pv pc) ∧
      ps'.length + g ≤ 2 * (Nat.log 2 L + 1) ∧ g ≤ tg + 1 ∧ 2 ^ g ≤ 2 * L + 1

theorem dnBBody_eq (emit : Stmt) : dnBBody emit =
    block [.subN 150082 150082 150091, .addN 150075 150036 150082, .loadN 150084 150075,
      .addN 150083 150083 150083, .addN 150087 150080 150084, .addN 150088 150081 150091] ;;
    .ifLtN 150087 150088 (dnOdd emit ;; .instr (.subN 150083 150083 150091)) .skip :=
  rfl

/-- **One step of the descending sweep of the downward cover.** -/
theorem dnBBody_exec
    (hE : EmitOK P W emit A₀ Pv I K)
    (env : SwEnv P.n W A₀ Tb Hb Pb tg m₀) (hblk : DnBlocks Pv m₀ W A₀ Tb c₀ q₀ L)
    (hq : q₀ ≤ P.n) (hLq : L ≤ q₀) (hW : c₀ + L + 2 ≤ W) (hW' : 3 * L + 2 * P.n + 4 ≤ W)
    (hI : DnB W Pv I ps₀ m₀ A₀ Tb Hb Pb tg q₀ L c₀ cc d)
    (ht : d.nreg 150090 < d.nreg 150082) :
    ∃ d' k, Exec P W (dnBBody emit) d d' k ∧ DnB W Pv I ps₀ m₀ A₀ Tb Hb Pb tg q₀ L c₀ cc d' ∧
      k ≤ K + 40 ∧ d'.nreg 150082 < d.nreg 150082 := by
  obtain ⟨hw, ⟨hm, hk0, h90, h91⟩, y, g, ps', h80, h81, h82, hy, h85,
    hxy, hyq, hyx, hI', hch, hv, hlen⟩ := hI
  rw [h90, h82] at ht
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  have hp := Nat.two_pow_pos g'
  have hA := env.aW
  obtain ⟨hp1⟩ := auto env.pow g'
  set qq := d.nreg 150083 with hqq
  have hy2 : y = (qq + qq) * 2 ^ g' := by grind
  have hqqy : qq + qq ≤ y := by rw [hy2]; exact Nat.le_mul_of_pos_right _ hp
  obtain ⟨d₁, k₁, e₁, hk₁, o82, o84, o83, o87⟩ : runsEq P W (block [.subN 150082 150082 150091, .addN 150075 150036 150082, .loadN 150084 150075,
        .addN 150083 150083 150083, .addN 150087 150080 150084, .addN 150088 150081 150091]) d 6 d₁,
    d₁.nreg 150082 = g' ∧ d₁.nreg 150084 = 2 ^ g' ∧
      d₁.nreg 150083 = qq + qq ∧ d₁.nreg 150087 = q₀ - L + 2 ^ g' ∧ d₁.nreg 150088 = y + 1 ∧
      keeps d₁ d [150075, 150082, 150083, 150084, 150087, 150088] ∧ d₁.nmem = d.nmem := by
    exec_block
    all_goals grind
  have fr₁ : FrameB Scr d d₁ := auto exec_frameB
  have k : agreesOn r d₁ d, ((150000 ≤ r ∧ r < 150044) ∨ r = 150080 ∨ r = 150081 ∨ r = 150085 ∨
      r = 150090 ∨ r = 150091) := by grind
  rw [dnBBody_eq]
  by_cases hodd : d₁.nreg 150087 < d₁.nreg 150088
  · obtain ⟨d₅, k₅, e, e₅, hk₅⟩ := auto dn_odd hE
      hblk _ hA hLq d₁ e₁.wb_right _
      _ _
      _ _ o82 o83 o84
      _ hy2 hyq _ (auto hE.stable)
    have e₆ := Exec.subN (P := P) e₅.wb_right 150083 150083 150091
    set d₆ := ({ d₅ with nreg := upd d₅.nreg 150083 (d₅.nreg 150083 - d₅.nreg 150091) } :
      Config) with hd₆
    have g6 : keeps d₆ d₅ [150083] := by grind
    have b83 : d₆.nreg 150083 = qq + qq - 1 := by
      grind
    have kk : agreesOn r d₆ d, ((150000 ≤ r ∧ r < 150044) ∨ r = 150080 ∨ r = 150090 ∨ r = 150091) := by grind
    have hq1 : 1 ≤ qq + qq := by
      grind
    have hyl : (qq + qq - 1) * 2 ^ g' = y - 2 ^ g' := by rw [Nat.sub_mul, one_mul, hy2]
    refine ⟨d₆, k₁ + ((k₅ + 1) + 1), e₁ ;; .ifLtN_true hodd (e₅ ;; e₆), ⟨e₆.wb_right,
      ⟨by grind,
        by grind,
        by grind, by grind,
        by grind, by grind,
        by grind⟩,
      y - 2 ^ g', g', ps' ++ [dnPc c₀ q₀ g' (qq + qq - 1) e],
      by grind, by grind,
      by grind,
      by grind, by grind, by omega, by omega, by omega,
      auto hE.stable _ _ _ _ (auto exec_frameB),
      ?_, ?_, by grind⟩, by omega, ?_⟩
    · have h2 := hch.append (dnPc c₀ q₀ g' (qq + qq - 1) e) (by grind [dnPc])
      grind [dnPc]
    all_goals grind
  · refine ⟨d₁, k₁ + (0 + 2), e₁ ;; .ifLtN_false hodd (.skip e₁.wb_right), ⟨e₁.wb_right,
      ⟨by grind, by grind,
        by grind⟩,
      y, g', ps', by grind, by grind, o82,
      by grind, by grind, hxy, hyq, by omega,
      auto hE.stable, hch, hv, by grind⟩, by grind⟩

/-! ## The downward cover -/

theorem dyDn_eq (emit : Stmt) : dyDn emit =
    block [.copyN 150081 150070, .subN 150080 150070 150071, .addN 150088 150081 150091,
      .constN 150082 0, .copyN 150083 150070, .constN 150084 1, .copyN 150085 150040,
      .addN 150087 150080 150084] ;;
    .whileLtN 150087 150088 (dnABody emit) ;;
      .whileLtN 150090 150082 (dnBBody emit) ;; .instr (.copyN 150040 150085) := rfl

/-- **The downward dyadic cover** of `[q₀ - L, q₀)` from the walk vertex `c₀`. -/
theorem dyDn_exec
    (hE : EmitOK P W emit A₀ Pv I K)
 (c : Config)
    (env : SwEnv P.n W A₀ Tb Hb Pb tg m₀) (hblk : DnBlocks Pv m₀ W A₀ Tb c₀ q₀ L)
    (hq : q₀ ≤ P.n) (hLq : L ≤ q₀) (hLtg : L ≤ 2 ^ tg) (hW : c₀ + L + 2 ≤ W) (hW' : 3 * L + 2 * P.n + 4 ≤ W)
    (hw : WordsBounded W c) (hm : sameBelow A₀ c.nmem m₀)
    (h90 : c.nreg 150090 = 0) (h91 : c.nreg 150091 = 1) (h34 : c.nreg 150034 = Tb)
    (h35 : c.nreg 150035 = Hb) (h36 : c.nreg 150036 = Pb) (h70 : c.nreg 150070 = q₀)
    (h71 : c.nreg 150071 = L) (h40 : c.nreg 150040 = c₀) (hI : I ps₀ c) :
    ∃ c' k ps', Exec P W (dyDn emit) c c' k ∧ k ≤ (2 * K + 90) * (Nat.log 2 L + 1) + 20 ∧
      I (ps₀ ++ ps') c' ∧ Chained ⟨c₀, 0⟩ ps' ⟨c₀ + L, 0⟩ ∧ (∀ pc ∈ ps', Pv pc) ∧
      ps'.length ≤ 2 * (Nat.log 2 L + 1) ∧ c'.nreg 150040 = c₀ + L ∧
      (agreesOn r c' c, 150000 ≤ r → r < 150044 → r ≠ 150040) ∧
      c'.nreg 150090 = 0 ∧ c'.nreg 150091 = 1 ∧ (sameBelow A₀ c'.nmem m₀) := by
  obtain ⟨c₁, k₁, e₁, hk₁, o81, o80, o88, o82, o83⟩ : runsEq P W (block [.copyN 150081 150070, .subN 150080 150070 150071,
        .addN 150088 150081 150091, .constN 150082 0, .copyN 150083 150070, .constN 150084 1,
        .copyN 150085 150040, .addN 150087 150080 150084]) c 8 c₁,
    c₁.nreg 150081 = q₀ ∧ c₁.nreg 150080 = q₀ - L ∧ c₁.nreg 150088 = q₀ + 1 ∧
      c₁.nreg 150082 = 0 ∧ c₁.nreg 150083 = q₀ ∧ c₁.nreg 150084 = 1 ∧ c₁.nreg 150085 = c₀ ∧
      c₁.nreg 150087 = q₀ - L + 1 ∧
      (agreesOn r c₁ c, r < 150080 ∨ 150089 ≤ r) ∧ c₁.nmem = c.nmem := by
    exec_block
    all_goals first | (grind; omega) | (omega; omega) |
      (config_simp; rw [h70]; omega) | omega | skip
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, rfl⟩
    all_goals first | (config_simp; rw [h70, h71]) | grind |
      (config_simp; rw [h70]) | grind | config_simp | skip
    grind
  obtain ⟨c₂, k₂, e₂, hA2, hx₂, hk₂⟩ := Exec.whileLtN_bounded (P := P) (a := 150087) (b := 150088)
    (body := dnABody emit) (DnA W Pv I ps₀ m₀ A₀ Tb Hb Pb tg q₀ L c₀ c)
    (fun d => Nat.log 2 L + 1 - d.nreg 150082) (K + 40) (fun d hd => hd.1) (by grind [dnABody_exec]) ⟨e₁.wb_right, ⟨by grind, by grind,
        by grind, by grind,
        by grind, by grind,
        by grind⟩, q₀, 0, [], o80, o81, o82, by omega,
        by omega, by omega, by omega, o88, by omega, le_rfl,
        by rw [List.append_nil]; exact hE.stable _ _ _ hI (auto exec_frameB),
        by simp [Chained], by simp, by simp, Or.inl rfl, by omega⟩
  obtain ⟨w₂, ⟨m₂, s₂, a90, a91, a34, a35, a36⟩, y, g, ps', a80, a81, a82, ay, a84, a85, a87, a88,
    aqy, ayq, aI, ach, av, alen, ag1, agt⟩ := hA2
  rw_a87
  obtain ⟨c₃, k₃, e₃, hB3, hx₃, hk₃⟩ := Exec.whileLtN_bounded (P := P) (a := 150090) (b := 150082)
    (body := dnBBody emit) (DnB W Pv I ps₀ m₀ A₀ Tb Hb Pb tg q₀ L c₀ c)
    (fun d => d.nreg 150082) (K + 40) (fun d hd => hd.1) (by grind [dnBBody_exec]) ⟨w₂, ⟨m₂, s₂, a90, a91, a34, a35, a36⟩, y, g, ps', a80, a81, a82, ay, a85, aqy, ayq,
        by omega, aI, ach, av, by omega, agt, by
          rcases Nat.eq_zero_or_pos g with h0 | h0
          · grind
          · rcases ag1 with h | h
            · omega
            · have : 2 ^ g = 2 * 2 ^ (g - 1) := by rw [← pow_succ']; grind
              omega⟩
  obtain ⟨w₃, ⟨m₃, s₃, b90, b91⟩, y₃, g₃, ps₃, b80, b81, b82, by₃, b85,
    bqy, byq, byx, bI, bch, bv, blen, bgt⟩ := hB3
  rw [b90, b82] at hx₃
  rw [show g₃ = 0 by omega] at byx blen
  have hyL : q₀ - y₃ = L := by grind
  have e₄ := Exec.copyN (P := P) w₃ 150040 150085
  refine ⟨_, k₁ + (k₂ + (k₃ + 1)), ps₃, ?_, ?_,
    hE.stable _ _ _ bI (auto exec_frameB), by grind, bv,
    by omega, by grind, by grind, ?_, ?_, ?_⟩
  · exact e₁ ;; e₂ ;; e₃ ;; e₄
  · have_l1
    have_hk3
    grind
  all_goals grind
