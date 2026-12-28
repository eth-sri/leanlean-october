module

public import Chazelle.Auto
public import Chazelle.Core.ShootCutRun

/-!
# WP-G, part 18: the pieces of one step of the main loop on the RAM

* `single_exec`: the single walk edge `[c, c + 1]` handed to `emit`;
* `minTo_exec`: `150071 := min 150071 r`;
* `upStretch_exec`, `dnStretch_exec`: a climbing (descending) stretch of length
  `L = min (m - J) (ℓ - t) (n - 1 - q) lim` (`L = min (2m - J) t q lim`) and its dyadic cover.
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {P : Polygon} {W A₀ K c mC J ℓ t n q lim m2 Tb Hb Pb tg : ℕ} {emit : Stmt}
  {Pv : Pc → Prop} {I : List Pc → Config → Prop} {ps ps₀ : List Pc} {m₀ : ℕ → ℕ}

/-- The single-edge piece from the walk vertex `c`. -/
def sgPc (c : ℕ) : Pc := ⟨⟨c, 0⟩, ⟨c + 1, 0⟩, 0, 0, 0, 0, 0⟩

/-- **A single edge** handed to `emit`. -/
theorem single_exec
    (hE : EmitOK P W emit A₀ Pv I K)
    (d : Config) (hw : WordsBounded W d) (h40 : d.nreg 150040 = c)
    (h91 : d.nreg 150091 = 1) (hcW : c + 1 ≤ W) (hI : I ps d) (hpv : Pv (sgPc c)) :
    runs P W (single emit) d (K + 7) d', I (ps ++ [sgPc c]) d' ∧
      d'.nreg 150040 = c + 1 ∧ (agreesOn r d' d, Keep r → r ≠ 150040) ∧
      (sameBelow A₀ d'.nmem d.nmem) := by
  obtain ⟨d₁, k₁, e₁, hk₁, v50, v51, v52, v53, v54, r₁⟩ : runsEq P W pcSingle d 5 d₁,
    d₁.nreg 150050 = c ∧ d₁.nreg 150051 = 0 ∧ d₁.nreg 150052 = c + 1 ∧
      d₁.nreg 150053 = 0 ∧ d₁.nreg 150054 = 0 ∧
      (agreesOn r d₁ d, (r < 150050 ∨ 150055 ≤ r)) ∧ d₁.nmem = d.nmem := by
    exec_block
    all_goals grind
  obtain ⟨d₂, k₂, e₂, hk₂, hI₂, kp⟩ := hE.run _ (sgPc c) d₁ e₁.wb_right (hE.stable _ _ _ hI (auto exec_frameB)) ⟨v50, v51, v52, v53, v54, fun h => by grind [sgPc]⟩ hpv
  have q40 : d₂.nreg 150040 = c := by
    grind
  have q91 : d₂.nreg 150091 = 1 := by
    grind
  refine ⟨_, k₁ + (k₂ + 1), e₁ ;; e₂ ;; auto Exec.addN e₂.wb_right 150040 150040 150091, by omega,
    hE.stable _ _ _ hI₂ ((by grind)), by grind⟩
  all_goals grind

section
variable (d : Config) (hw : WordsBounded W d)
include hw

/-- **`150071 := min 150071 r`.** -/
theorem minTo_exec (r : ℕ) :
    runs P W (minTo r) d 2 d', d'.nreg 150071 = min (d.nreg 150071) (d.nreg r) ∧
      keeps d' d [150071] ∧ d'.nmem = d.nmem := by
  unfold minTo
  by_cases h : d.nreg r < d.nreg 150071
  · refine spec_ifLtN_true h (spec_instr (auto Exec.copyN) fun _ => ⟨by omega, ?_,
      fun x hx => by simp [hx], rfl⟩)
    config_simp; omega
  · refine spec_ifLtN_false h (auto spec_skip)

/-- The straight part of a climbing stretch: `L` into `150071`. -/
theorem upLen_exec
    (h23 : d.nreg 150023 = mC) (h61 : d.nreg 150061 = J) (h69 : d.nreg 150069 = ℓ)
    (h66 : d.nreg 150066 = t) (h27 : d.nreg 150027 = n) (h70 : d.nreg 150070 = q)
    (h72 : d.nreg 150072 = lim) (h91 : d.nreg 150091 = 1) :
    runs P W upLen d 10 d', d'.nreg 150071 = min (min (min (mC - J) (ℓ - t)) (n - q - 1)) lim ∧
      keeps d' d [150071, 150075] ∧ d'.nmem = d.nmem := by
  obtain ⟨d₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.subN 150071 150023 150061, .subN 150075 150069 150066]) d 2 d₁,
    d₁.nreg 150071 = mC - J ∧ d₁.nreg 150075 = ℓ - t ∧
      keeps d₁ d [150071, 150075] ∧ d₁.nmem = d.nmem := by
    exec_block
    grind
  obtain ⟨d₂, k₂, e₂, hk₂⟩ := minTo_exec (P := P) d₁ e₁.wb_right 150075
  obtain ⟨d₃, k₃, e₃, hk₃⟩ : runsEq P W (block [.subN 150075 150027 150070, .subN 150075 150075 150091]) d₂ 2 d₃,
    d₃.nreg 150075 = n - q - 1 ∧ keeps d₃ d₂ [150075] ∧
      d₃.nmem = d₂.nmem := by
    have w₂ := e₂.wb_right
    exec_block
    grind
  obtain ⟨d₄, k₄, e₄, hk₄⟩ := minTo_exec (P := P) d₃ e₃.wb_right 150075
  obtain ⟨d₅, k₅, e₅, hk₅⟩ := minTo_exec (P := P) d₄ e₄.wb_right 150072
  refine ⟨d₅, k₁ + (k₂ + (k₃ + (k₄ + k₅))), e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, by omega,
    ?_, by grind⟩
  all_goals grind

/-- The straight part of a descending stretch: `L` into `150071`. -/
theorem dnLen_exec
    (h29 : d.nreg 150029 = m2) (h61 : d.nreg 150061 = J) (h66 : d.nreg 150066 = t)
    (h70 : d.nreg 150070 = q) (h72 : d.nreg 150072 = lim) :
    runs P W dnLen d 7 d', d'.nreg 150071 = min (min (min (m2 - J) t) q) lim ∧
      keeps d' d [150071] ∧ d'.nmem = d.nmem := by
  have e₁ := Exec.subN (P := P) hw 150071 150029 150061
  set d₁ := ({ d with nreg := upd d.nreg 150071 (d.nreg 150029 - d.nreg 150061) })
    with hd₁
  have r₁ : keeps d₁ d [150071] := by grind
  obtain ⟨d₂, k₂, e₂, hk₂⟩ := minTo_exec (P := P) d₁ e₁.wb_right 150066
  obtain ⟨d₃, k₃, e₃, hk₃⟩ := minTo_exec (P := P) d₂ e₂.wb_right 150070
  obtain ⟨d₄, k₄, e₄, hk₄⟩ := minTo_exec (P := P) d₃ e₃.wb_right 150072
  refine ⟨d₄, 1 + (k₂ + (k₃ + k₄)), e₁ ;; e₂ ;; e₃ ;; e₄, by omega, ?_,
    by grind⟩
  grind


/-- **The constants.** -/
theorem cInit_exec (hW : 6 ≤ W) :
    runsEq P W cInit d 5 d', d'.nreg 150090 = 0 ∧ d'.nreg 150091 = 1 ∧
      d'.nreg 150092 = 2 ∧ d'.nreg 150093 = 3 ∧ d'.nreg 150096 = 6 ∧
      keeps d' d [150090, 150091, 150092, 150093, 150096] ∧ d'.nmem = d.nmem := by
  exec_block <;> config_simp <;> grind

end

set_option hygiene false

local macro "obtain_d₃" : tactic => `(tactic| (
    obtain ⟨d₃, k₃, e₃, hk₃, b90, b91, b92, b93, b96, r₃⟩ :=
      auto cInit_exec (P := P) d₂ e₂.wb_right
    refine ⟨d₃, k₁ + (k₂ + k₃), ps', e₁ ;; e₂ ;; e₃, by omega,
      hE.stable _ _ _ hI₂ (auto exec_frameB), hch, hv, hlen,
      by grind,
      fun r h1 h2 h3 => ?_, b90, b91, b92, b93, b96, e₃.wb_right,
      by grind⟩
    grind))

section
variable (hE : EmitOK P W emit A₀ Pv I K) (env : SwEnv P.n W A₀ Tb Hb Pb tg m₀) (d : Config)
  (hw : WordsBounded W d) (hm : sameBelow A₀ d.nmem m₀) (h90 : d.nreg 150090 = 0)
  (h91 : d.nreg 150091 = 1) (h34 : d.nreg 150034 = Tb) (h35 : d.nreg 150035 = Hb)
  (h36 : d.nreg 150036 = Pb)
include hE env hw hm h90 h91 h34 h35 h36

/-- **A climbing stretch** on the RAM: its length `L` and its upward cover. -/
theorem upStretch_exec
    (h23 : d.nreg 150023 = mC) (h61 : d.nreg 150061 = J) (h69 : d.nreg 150069 = ℓ)
    (h66 : d.nreg 150066 = t) (h27 : d.nreg 150027 = P.n) (h70 : d.nreg 150070 = q)
    (h72 : d.nreg 150072 = lim) (h40 : d.nreg 150040 = c) (hI : I ps₀ d)
    (hqn : q + 1 < P.n) (hJ : J < mC) (ht : t < ℓ) (htg : P.n - 1 ≤ 2 ^ tg)
    (hW : c + lim + 2 ≤ W) (hW' : 5 * P.n + 6 ≤ W)
    (hblk : UpBlocks Pv m₀ W A₀ Tb c q (min (min (min (mC - J) (ℓ - t)) (P.n - q - 1)) lim)) :
    ∃ d' k ps', Exec P W (upStretch emit) d d' k ∧
      k ≤ (2 * K + 90) * (Nat.log 2 (min (min (min (mC - J) (ℓ - t)) (P.n - q - 1)) lim) + 1)
        + 40 ∧
      I (ps₀ ++ ps') d' ∧
      Chained ⟨c, 0⟩ ps' ⟨c + min (min (min (mC - J) (ℓ - t)) (P.n - q - 1)) lim, 0⟩ ∧
      (∀ pc ∈ ps', Pv pc) ∧
      ps'.length ≤ 2 * (Nat.log 2 (min (min (min (mC - J) (ℓ - t)) (P.n - q - 1)) lim) + 1) ∧
      d'.nreg 150040 = c + min (min (min (mC - J) (ℓ - t)) (P.n - q - 1)) lim ∧
      (agreesOn r d' d, 150000 ≤ r → r < 150044 → r ≠ 150040) ∧
      d'.nreg 150090 = 0 ∧ d'.nreg 150091 = 1 ∧ d'.nreg 150092 = 2 ∧ d'.nreg 150093 = 3 ∧
      d'.nreg 150096 = 6 ∧ WordsBounded W d' ∧ (sameBelow A₀ d'.nmem m₀) := by
  set L := min (min (min (mC - J) (ℓ - t)) (P.n - q - 1)) lim with hL
  obtain ⟨d₁, k₁, e₁, hk₁, o71, r₁⟩ := auto upLen_exec (P := P) d
  obtain ⟨d₂, k₂, ps', e₂, hk₂, hI₂, hch, hv, hlen, o40⟩ :=
    auto dyUp_exec hE d₁ env hblk _
      _ _ _ e₁.wb_right
      _
      _ _
      _ _
      _ _
      o71 _ (hE.stable _ _ _ hI (auto exec_frameB))
  obtain_d₃

/-- **A descending stretch** on the RAM: its length `L` and its downward cover. -/
theorem dnStretch_exec
    (h29 : d.nreg 150029 = m2) (h61 : d.nreg 150061 = J)
    (h66 : d.nreg 150066 = t) (h70 : d.nreg 150070 = q)
    (h72 : d.nreg 150072 = lim) (h40 : d.nreg 150040 = c) (hI : I ps₀ d)
    (hq : q < P.n) (htg : P.n - 1 ≤ 2 ^ tg)
    (hW : c + lim + 2 ≤ W) (hW' : 5 * P.n + 6 ≤ W)
    (hblk : DnBlocks Pv m₀ W A₀ Tb c q (min (min (min (m2 - J) t) q) lim)) :
    ∃ d' k ps', Exec P W (dnStretch emit) d d' k ∧
      k ≤ (2 * K + 90) * (Nat.log 2 (min (min (min (m2 - J) t) q) lim) + 1) + 40 ∧
      I (ps₀ ++ ps') d' ∧
      Chained ⟨c, 0⟩ ps' ⟨c + min (min (min (m2 - J) t) q) lim, 0⟩ ∧
      (∀ pc ∈ ps', Pv pc) ∧
      ps'.length ≤ 2 * (Nat.log 2 (min (min (min (m2 - J) t) q) lim) + 1) ∧
      d'.nreg 150040 = c + min (min (min (m2 - J) t) q) lim ∧
      (agreesOn r d' d, 150000 ≤ r → r < 150044 → r ≠ 150040) ∧
      d'.nreg 150090 = 0 ∧ d'.nreg 150091 = 1 ∧ d'.nreg 150092 = 2 ∧ d'.nreg 150093 = 3 ∧
      d'.nreg 150096 = 6 ∧ WordsBounded W d' ∧ (sameBelow A₀ d'.nmem m₀) := by
  set L := min (min (min (m2 - J) t) q) lim with hL
  obtain ⟨d₁, k₁, e₁, hk₁, o71, r₁⟩ := auto dnLen_exec (P := P) d
  obtain ⟨d₂, k₂, ps', e₂, hk₂, hI₂, hch, hv, hlen, o40⟩ :=
    auto dyDn_exec hE d₁ env hblk _
      _ _ _ _ e₁.wb_right
      _
      _ _
      _ _
      _ _
      o71 _ (hE.stable _ _ _ hI (auto exec_frameB))
  obtain_d₃
