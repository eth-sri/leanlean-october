module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutShOrg
public import Chazelle.Core.ShootCutCutter2

/-!
# WP-G, part 56: the ray-shooter's piece records

The ray-shooter runs the core of the arc-cutter with `shEmit`, which writes the record of each
piece (nine words: the two ends, the kind, the grade-table entry, the first edge, the direction,
the length) at the pointer `140100`, from the list base `A₀ + 1` on; the pieces are shot at
afterwards, when the core is done (a query of a Lemma 3.6 structure may write the registers of
the core).  A guard `ptr < LIM` keeps the pointer below the word bound.

* `Rec9`: the records in memory; `ShI`: the invariant of `shEmit`; `shEmit_ok`: its contract;
* `shInit_exec`: the set-up (`LIM = A₀ + 1 + 18900 (t + 1)`, `2^t ≥ γ`);
* `shFin_exec`: the allocator raised to the end of the records.
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## The programs -/

variable {mem mem' m₀ : ℕ → ℕ} {L W p A₀ γ Nmax : ℕ} {ps : List Pc} {P : Polygon} {c₀ : Config}

/-- The first five words of a piece. -/
def shStoreA : Stmt := block [.storeN 140100 150050, .addN 140100 140100 140103,
  .storeN 140100 150051, .addN 140100 140100 140103, .storeN 140100 150052,
  .addN 140100 140100 140103, .storeN 140100 150053, .addN 140100 140100 140103,
  .storeN 140100 150054, .addN 140100 140100 140103]

/-- The last four words of a piece. -/
def shStoreB : Stmt := block [.storeN 140100 150055,
  .addN 140100 140100 140103, .storeN 140100 150056, .addN 140100 140100 140103,
  .storeN 140100 150057, .addN 140100 140100 140103, .storeN 140100 150058,
  .addN 140100 140100 140103]

/-- The nine words of a piece. -/
def shStore : Stmt := shStoreA ;; shStoreB

/-- **The ray-shooter's `emit`**: the record of the piece, if there is room. -/
def shEmit : Stmt := .ifLtN 140100 140107 shStore .skip

/-- The doubling loop of the limit. -/
def shLimBody : Stmt := block [.addN 140109 140109 140109, .addN 140107 140107 140108]

/-- The constants of the set-up. -/
def shInitA : Stmt := block [.constN 140103 1, .constN 140108 18900, .constN 140109 1]

/-- The pointers of the set-up. -/
def shInitB : Stmt := block [.copyN 140101 ALLOC, .addN 140100 ALLOC 140103]

/-- The set-up of the records. -/
def shInit : Stmt :=
  shInitA ;; shInitB ;; .instr (.addN 140107 140100 140108) ;;
    .whileLtN 140109 150009 shLimBody

/-- Raise the allocator one by one to the end of the records. -/
def shFin : Stmt := .whileLtN ALLOC 140100 (.instr (.addN ALLOC ALLOC 140103))

/-! ## The records -/

/-- The records of the pieces `ps` from the list base `L + 1` on. -/
def Rec9 (mem : ℕ → ℕ) (L : ℕ) (ps : List Pc) : Prop :=
  ∀ i hi,
    mem (L + 1 + 9 * i) = (ps[i]'hi).s.edge ∧ mem (L + 1 + 9 * i + 1) = (ps[i]'hi).s.hgt ∧
    mem (L + 1 + 9 * i + 2) = (ps[i]'hi).e.edge ∧ mem (L + 1 + 9 * i + 3) = (ps[i]'hi).e.hgt ∧
    mem (L + 1 + 9 * i + 4) = (ps[i]'hi).kind ∧
    ((ps[i]'hi).kind = 1 → mem (L + 1 + 9 * i + 5) = (ps[i]'hi).entry ∧
      mem (L + 1 + 9 * i + 6) = (ps[i]'hi).x0 ∧ mem (L + 1 + 9 * i + 7) = (ps[i]'hi).dir ∧
      mem (L + 1 + 9 * i + 8) = (ps[i]'hi).pw)

/-- **The invariant of `shEmit`** (`Nmax` records fit below `LIM = A₀ + 1 + 9 Nmax`); the
registers `140000 … 140099` keep their values in `c₀`. -/
structure ShI (W A₀ Nmax : ℕ) (m₀ : ℕ → ℕ) (c₀ : Config) (ps : List Pc) (c : Config) : Prop where
  alloc : c.nreg ALLOC = A₀
  base : c.nreg 140101 = A₀
  one : c.nreg 140103 = 1
  lim : c.nreg 140107 = A₀ + 1 + 9 * Nmax
  limW : A₀ + 1 + 9 * Nmax + 9 ≤ W
  mem : ∀ a, a < A₀ → c.nmem a = m₀ a
  ptr : c.nreg 140100 = A₀ + 1 + 9 * min ps.length Nmax
  recs : Rec9 c.nmem A₀ (ps.take Nmax)
  keep : ∀ r, 140000 ≤ r → r < 140100 → c.nreg r = c₀.nreg r

theorem rec9_append {pc : Pc}
    (hold : Rec9 mem L ps) (hsame : sameBelow (L + 1 + 9 * ps.length) mem' mem)
    (h0 : mem' (L + 1 + 9 * ps.length) = pc.s.edge)
    (h1 : mem' (L + 1 + 9 * ps.length + 1) = pc.s.hgt)
    (h2 : mem' (L + 1 + 9 * ps.length + 2) = pc.e.edge)
    (h3 : mem' (L + 1 + 9 * ps.length + 3) = pc.e.hgt)
    (h4 : mem' (L + 1 + 9 * ps.length + 4) = pc.kind)
    (h58 : pc.kind = 1 → mem' (L + 1 + 9 * ps.length + 5) = pc.entry ∧
      mem' (L + 1 + 9 * ps.length + 6) = pc.x0 ∧ mem' (L + 1 + 9 * ps.length + 7) = pc.dir ∧
      mem' (L + 1 + 9 * ps.length + 8) = pc.pw) :
    Rec9 mem' L (ps ++ [pc]) := by
  intro_i

/-! ## The contract of `shEmit` -/

section
variable (c : Config) (hw : WordsBounded W c) (h00 : c.nreg 140100 = p) (h03 : c.nreg 140103 = 1)
include hw h00 h03

theorem shStoreA_exec
    (hp : p + 9 ≤ W) :
    runsEq P W shStoreA c 10 c', c'.nreg 140100 = p + 5 ∧
      c'.nmem p = c.nreg 150050 ∧ c'.nmem (p + 1) = c.nreg 150051 ∧
      c'.nmem (p + 2) = c.nreg 150052 ∧ c'.nmem (p + 3) = c.nreg 150053 ∧
      c'.nmem (p + 4) = c.nreg 150054 ∧ sameBelow p c'.nmem c.nmem ∧
      keeps c' c [140100] := by
  exec_block
  all_goals_h00

theorem shStoreB_exec
    (hp : p + 4 ≤ W) :
    runsEq P W shStoreB c 8 c', c'.nreg 140100 = p + 4 ∧
      c'.nmem p = c.nreg 150055 ∧ c'.nmem (p + 1) = c.nreg 150056 ∧
      c'.nmem (p + 2) = c.nreg 150057 ∧ c'.nmem (p + 3) = c.nreg 150058 ∧
      sameBelow p c'.nmem c.nmem ∧
      keeps c' c [140100] := by
  exec_block
  all_goals first | (config_simp; rw [h00, h03]; omega) | skip
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, by grind⟩
  all_goals grind
  all_goals grind

theorem shStore_exec
    (hp : p + 9 ≤ W) :
    runsEq P W shStore c 18 c', c'.nreg 140100 = p + 9 ∧
      c'.nmem p = c.nreg 150050 ∧ c'.nmem (p + 1) = c.nreg 150051 ∧
      c'.nmem (p + 2) = c.nreg 150052 ∧ c'.nmem (p + 3) = c.nreg 150053 ∧
      c'.nmem (p + 4) = c.nreg 150054 ∧ c'.nmem (p + 5) = c.nreg 150055 ∧
      c'.nmem (p + 6) = c.nreg 150056 ∧ c'.nmem (p + 7) = c.nreg 150057 ∧
      c'.nmem (p + 8) = c.nreg 150058 ∧ sameBelow p c'.nmem c.nmem ∧
      keeps c' c [140100] := by
  obtain ⟨c₁, k₁, e₁, hk₁, q00, q0⟩ := auto shStoreA_exec (P := P) c
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto shStoreB_exec (P := P) c₁ e₁.wb_right
  refine ⟨c₂, _, e₁ ;; e₂, by omega, by omega, by grind,
    by grind, by grind, by grind,
    by grind, by grind, ?_, ?_, ?_,
    by grind⟩
  all_goals grind

end

/-- **The contract of the ray-shooter's `emit`.** -/
theorem shEmit_ok (Pv : Pc → Prop)
    (Nmax : ℕ) : EmitOK P W shEmit A₀ Pv (ShI W A₀ Nmax m₀ c₀) 30 := by
  refine ⟨fun ps c c' hI fr => ?_, fun ps pc c hw hI hR hv => ?_⟩
  · exact ⟨by grind [ShI.alloc], by grind [ShI.base],
      by grind [ShI.one], by grind [ShI.lim], hI.limW,
      fun a ha => by rw [fr.2.2.1]; exact hI.mem a ha, by grind [ShI.ptr],
      by grind [ShI.recs],
      by grind [ShI.keep]⟩
  · obtain ⟨hA, hB, h1, hL, hLW, hm, hp, hrec, hkeep⟩ := hI
    obtain ⟨r50⟩ := hR
    by_cases hlt : ps.length < Nmax
    · rw [min_eq_left hlt.le] at hp
      rw [List.take_of_length_le hlt.le] at hrec
      set p := A₀ + 1 + 9 * ps.length with hpdef
      obtain ⟨c₁, k₁, e₁, hk₁, q00, q0, q1, q2, q3, q4, q5, q6, q7, q8, qm, qr⟩ :=
        auto shStore_exec (P := P) c
      refine ⟨c₁, _, auto .ifLtN_true, by omega, ⟨?_, ?_, ?_, ?_, hLW,
        by grind, ?_, ?_,
        by grind⟩, fun r hr => ?_,
        by grind⟩
      · grind
      · grind
      · grind
      · grind
      · grind
      · rw [auto List.take_of_length_le]
        grind [rec9_append]
      · unfold Keep at hr
        exact auto qr r
    · rw [show min ps.length Nmax = Nmax by omega] at hp
      refine ⟨c, _, auto .ifLtN_false _ (.skip hw), by omega, ⟨hA, hB, h1, hL, hLW, hm, ?_, ?_,
        hkeep⟩, by grind⟩
      all_goals grind

/-! ## The set-up and the finish -/

section
variable (d : Config) (hw : WordsBounded W d)
include hw

/-- **The set-up of the records.** -/
theorem shInit_exec
    (hm : sameBelow A₀ d.nmem m₀) (h09 : d.nreg 150009 = γ)
    (hA : d.nreg ALLOC = A₀) (hγW : 2 * γ ≤ W)
    (hroom : A₀ + 18900 * Nat.clog 2 γ + 18910 ≤ W) :
    ∃ d' k Nmax, Exec P W shInit d d' k ∧ k ≤ 5 * Nat.clog 2 γ + 20 ∧
      ShI W A₀ Nmax m₀ d [] d' ∧ 2100 * Nat.log 2 γ + 2100 ≤ Nmax ∧
      (agreesOn x d' d, ¬ (140100 ≤ x ∧ x < 140110)) ∧ d'.nmem = d.nmem ∧
      sameRest d' d := by
  have_hAl
  have hW1 : A₀ + 18910 ≤ W := by omega
  obtain ⟨da, ka, ea, hka, a03, a08, a09, ra, ma⟩ : runsEq P W shInitA d 3 d₁,
    d₁.nreg 140103 = 1 ∧ d₁.nreg 140108 = 18900 ∧ d₁.nreg 140109 = 1 ∧
      (agreesOn x d₁ d, ¬ (140100 ≤ x ∧ x < 140110)) ∧ d₁ = { d with nreg := d₁.nreg } := by
    clear hroom hγW hm hA h09
    exec_block
    all_goals grind
  have hAa : da.nreg 9999 = A₀ := by grind
  obtain ⟨db, kb, eb, hkb⟩ : runsEq P W shInitB da 2 d₁,
    d₁.nreg 140101 = A₀ ∧ d₁.nreg 140100 = A₀ + 1 ∧
      keeps d₁ da [140101, 140100] ∧ d₁ = { da with nreg := d₁.nreg } := by
    have ew := ea.wb_right
    clear hroom hγW hm hA h09 ea ra
    unfold shInitB
    rw [hAl]
    exec_block
    all_goals grind
  have b08 : db.nreg 140108 = 18900 := by grind
  have ec := auto Exec.addN (P := P) eb.wb_right 140107 140100 140108
  set d₁ := ({ db with nreg := upd db.nreg 140107 (db.nreg 140100 + db.nreg 140108) })
    with hd₁
  have r₁ : agreesOn x d₁ d, ¬ (140100 ≤ x ∧ x < 140110) := by grind
  have o03 : d₁.nreg 140103 = 1 := by grind
  have o08 : d₁.nreg 140108 = 18900 := by grind
  have o01 : d₁.nreg 140101 = A₀ := by grind
  have o00 : d₁.nreg 140100 = A₀ + 1 := by grind
  have o09 : d₁.nreg 140109 = 1 := by grind
  have o07 : d₁.nreg 140107 = A₀ + 1 + 18900 := by
    grind
  have m₁ : d₁ = { d with nreg := d₁.nreg } := by
    grind
  -- the doubling loop
  obtain ⟨T, hT⟩ : ∃ T, Nat.clog 2 γ = T := by grind
  rw [hT] at hroom
  let Inv : Config → Prop := fun c => WordsBounded W c ∧ c = { d with nreg := c.nreg } ∧
    (agreesOn x c d, ¬ (140100 ≤ x ∧ x < 140110)) ∧ c.nreg 140103 = 1 ∧
    c.nreg 140108 = 18900 ∧ c.nreg 140101 = A₀ ∧ c.nreg 140100 = A₀ + 1 ∧
    ∃ t, c.nreg 140109 = 2 ^ t ∧ c.nreg 140107 = A₀ + 1 + (18900 * t + 18900) ∧ t ≤ T
  have I₁ : Inv d₁ := ⟨ec.wb_right, m₁, r₁, o03, o08, o01, o00, 0, by omega,
    by omega, Nat.zero_le _⟩
  obtain ⟨d₂, k₂, e₂, I₂, hx₂, hk₂⟩ := Exec.whileLtN_bounded (b := 150009)
    (body := shLimBody) Inv
    (fun c => T + 1 - (Nat.log 2 (c.nreg 140109))) 2 (fun c hc => hc.1)
    (fun c ⟨hw', hm', hr', h3, h8, h1, h0, t, h9, h7, ht⟩ hlt => by
      have_g9_2
      have hW7 : A₀ + 1 + (18900 * t + 18900) + 18900 ≤ W := by
        grind
      unfold shLimBody
      obtain ⟨c', k, e, hk, o9, o7⟩ : runsEq P W (block [.addN 140109 140109 140109,
          .addN 140107 140107 140108]) c 2 c',
        c'.nreg 140109 = 2 ^ (t + 1) ∧
          c'.nreg 140107 = A₀ + 1 + (18900 * t + 18900) + 18900 ∧
          keeps c' c [140109, 140107] ∧
          c' = { c with nreg := c'.nreg } := by
        have h2W : 2 ^ t + 2 ^ t ≤ W := by omega
        clear hroom hγW hm hmul hlt
        exec_block
        all_goals grind
      refine ⟨c', k, e, ⟨e.wb_right, by grind, by grind, by grind,
        by grind, by grind,
        by grind, t + 1, o9, by grind⟩,
        by omega, ?_⟩
      rw [o9, h9, Nat.log_pow (by norm_num), Nat.log_pow (by norm_num)]
      omega) I₁
  obtain ⟨hw₂, hm₂, hr₂, h3, h8, h1, h0, t, h9, h7⟩ := I₂
  have_g9
  have hmem : d₂.nmem = d.nmem := by grind
  refine ⟨d₂, ka + (kb + (1 + k₂)), 2100 * t + 2100, ea ;; eb ;; ec ;; e₂, ?_,
    ⟨by grind, h1, h3, by grind, by linarith,
    by grind,
    by grind,
    fun i hi => by grind, by grind⟩, by omega, hr₂, hmem,
    by grind⟩
  omega

/-- **The finish**: the allocator raised to the end of the records. -/
theorem shFin_exec
    (hI : ShI W A₀ Nmax m₀ c₀ ps d)
    (hq : ps.length ≤ Nmax) :
    ∃ d' k, Exec P W shFin d d' k ∧ k ≤ 3 * (1 + 9 * ps.length) + 2 ∧
      d'.nreg ALLOC = A₀ + 1 + 9 * ps.length ∧ d'.nreg ALLOC ≤ d.nreg ALLOC + k ∧
      keeps d' d [ALLOC] ∧ d' = { d with nreg := d'.nreg } := by
  obtain ⟨hA, -, h1, -, hLW, -, hp, -, -⟩ := hI
  rw [min_eq_left hq] at hp
  set E := A₀ + 1 + 9 * ps.length with hE
  let Inv : Config → Prop := fun c => WordsBounded W c ∧ c.nreg ALLOC ≤ E ∧
    keeps c d [ALLOC] ∧ c = { d with nreg := c.nreg }
  obtain ⟨d₂, k₂, e₂, ⟨hw₂, hA₂, hr₂, hm₂⟩, hx₂, hk₂⟩ :=
    auto whileLtN_potential_lb' (P := P) (W := W) (a := ALLOC)
    (body := .instr (.addN ALLOC ALLOC 140103)) Inv (fun c => 3 * (E - c.nreg ALLOC))
    (fun c => c.nreg ALLOC) _
    (fun c ⟨hw', hA', hr', hm'⟩ ht => by
      have e3 : c.nreg 140103 = 1 := by grind
      rw [show c.nreg 140100 = E by grind] at ht
      have ex := auto Exec.addN (P := P) hw' ALLOC ALLOC 140103
      refine (by grind [WordsBounded])
      all_goals grind)
    ⟨hw, by omega, fun _ _ => rfl, rfl⟩
  rw [show d₂.nreg 140100 = E by grind] at hx₂
  refine ⟨d₂, k₂, e₂, ?_, by omega, by omega, hr₂, hm₂⟩
  omega
