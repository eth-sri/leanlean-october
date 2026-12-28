module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFLocateDir

/-!
# Reading a host polygon on the RAM (WP-C, target 2: chain model)

The chain model of a chain `C` of a host polygon `H.poly Q` (`HostAt` layout: the number of
items, then three words per item) needs the symbolic points of `H` at given indices.  Two loops
over the items (at most `64` in the down phase, `HostOk`):

* `cntLoop`: the number `N = (H.pts n).length` of symbolic points (`cnt_exec`);
* `lookLoop`: the symbolic point of index `p < N` (`look_exec`), into `lr 46 … lr 48`
  (`SymPtIn` layout).

Well-formedness needed (`HostWF`): runs `run a ℓ` with `a, ℓ < n` (so that `(a + k) mod n` is
one conditional subtraction), points in range (`SymPt.Lt n`, for the sign kernel).

Registers: `lr 60` the host handle, `lr 61` the number of items, `lr 62` the item index, `lr 63`
the running count, `lr 64` the address of the item, `lr 65 … lr 76` scratch, `lr 67 = 1`,
`lr 68 = 2`, `lr 69 = 3`, `lr 71` the target index.
-/

namespace Chazelle.Core.NFLoc

open Machine Machine.Stmt Programs SignK

@[expose] public section

/-! ## Hosts as lists -/

variable {i j p k B n W Hh len r a : ℕ} {m : ℕ → ℕ} {H H' : Host} {P : Polygon} {c d : Config}
  {l l' : List ℕ}

/-- The number of symbolic points of a host item. -/
def itemCnt : HostItem → ℕ
  | .run _ ℓ => ℓ + 1
  | .pt _ => 1

theorem pts_length_item (n : ℕ) (it : HostItem) : (it.pts n).length = itemCnt it := by
  cases it <;> simp [HostItem.pts, itemCnt]

/-- The number of symbolic points of the first `i` items. -/
def preLen (n : ℕ) (H : Host) (i : ℕ) : ℕ := ((H.take i).flatMap (HostItem.pts n)).length

theorem preLen_zero (n : ℕ) (H : Host) : preLen n H 0 = 0 := by simp [preLen]

theorem preLen_succ (n : ℕ) (H : Host) (hi : i < H.length) :
    preLen n H (i + 1) = preLen n H i + itemCnt H[i] := by
  unfold preLen
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.flatMap_append,
    List.length_append]
  simp [pts_length_item]

theorem preLen_length (n : ℕ) (H : Host) : preLen n H H.length = (H.pts n).length := by
  grind [preLen, Host.pts]

theorem preLen_le_succ (n : ℕ) (H : Host) (i : ℕ) : preLen n H i ≤ preLen n H (i + 1) := by
  grind [preLen]

theorem preLen_mono (n : ℕ) (H : Host) (hij : i ≤ j) : preLen n H i ≤ preLen n H j := by
  induction j, hij using Nat.le_induction with
  | base => omega
  | succ j _ ih => grind [preLen_le_succ]

/-- **The point of index `p`** lies in item `i` when `p` is in its range. -/
theorem pts_getElem? (n : ℕ) (H : Host) (hi : i < H.length) (h1 : preLen n H i ≤ p)
    (h2 : p < preLen n H i + itemCnt H[i]) :
    (H.pts n)[p]? = (H[i].pts n)[p - preLen n H i]? := by
  have e : H.pts n = (H.take i).flatMap (HostItem.pts n) ++
      (H[i].pts n ++ (H.drop (i + 1)).flatMap (HostItem.pts n)) := by
    unfold Host.pts
    conv_lhs => rw [← List.take_append_drop i H, List.drop_eq_getElem_cons hi]
    grind
  grind [preLen, pts_length_item]

/-- The points of a run. -/
theorem run_pts_getElem? (n a ℓ : ℕ) (hk : k ≤ ℓ) :
    ((HostItem.run a ℓ).pts n)[k]? = some (SymPt.vtx ((a + k) % n)) := by
  grind [HostItem.pts]

/-! ## Decoding the layout -/

/-- The item coded by the words `k, a, b`. -/
def itemOf (k a b : ℕ) : HostItem :=
  if k = 0 then .run a b else if k = 1 then .pt (.vtx a) else .pt (.onEdge a b)

section
variable (h : HostAt m B H)
include h

/-- **The layout determines the items.** -/
theorem hostAt_item
    (hi : i < H.length) :
    H[i] = itemOf (m (B + 1 + 3 * i)) (m (B + 2 + 3 * i)) (m (B + 3 + 3 * i)) ∧
      m (B + 1 + 3 * i) ≤ 2 := by
  have hh := h.2 i hi
  grind [itemOf]

/-- The layout determines the host. -/
theorem hostAt_unique
    (h' : HostAt m B H') : H = H' := by
  apply List.ext_getElem (h.1.symm.trans h'.1)
  grind [hostAt_item]

end

/-- All symbolic points of a well-formed host are in range. -/
theorem hostWF_pts (h : HostWF n H) (hn : 0 < n) :
    ∀ x ∈ H.pts n, x.Lt n := by
  intro x hx
  obtain ⟨it, hit, hx⟩ := List.mem_flatMap.1 hx
  have := h it hit
  cases it with
  | run a l =>
    simp only [HostItem.pts, List.mem_map, List.mem_range] at hx
    obtain ⟨k, -, rfl⟩ := hx
    exact Nat.mod_lt _ hn
  | pt y =>
    grind [HostItem.pts]

/-! ## Counting the points -/

/-- One item of the count. -/
def cntBody : Stmt :=
  .instr (.loadN 50065 50064) ;;
    .ifLtN 50065 50067 (block [.addN 50070 50064 50068, .loadN 50066 50070,
        .addN 50063 50063 50066, .addN 50063 50063 50067])
      (.instr (.addN 50063 50063 50067)) ;;
      block [.addN 50062 50062 50067, .addN 50064 50064 50069]

/-- Constants, `i := 0`, count `:= 0`, address of item `0`. -/
def hostInit : Stmt := block [.constN 50067 1, .constN 50068 2, .constN 50069 3,
  .loadN 50061 50060, .constN 50062 0, .constN 50063 0, .addN 50064 50060 50067]

/-- **The number of symbolic points of the host at `lr 60`**, into `lr 63`. -/
def cntStmt : Stmt := hostInit ;; .whileLtN 50062 50061 cntBody

/-- The registers written by the host routines. -/
def Bhost (r : ℕ) : Bool := decide (50046 ≤ r ∧ r < 50049) || decide (50061 ≤ r ∧ r < 50077)

attribute [grind =] Bhost

theorem wr_cntStmt : wr Bhost cntStmt = true := by decide

/-- The facts the host loops keep. -/
structure HostEnv (W Hh len : ℕ) (m : ℕ → ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  h60 : c.nreg 50060 = Hh
  h61 : c.nreg 50061 = len
  h67 : c.nreg 50067 = 1
  h68 : c.nreg 50068 = 2
  h69 : c.nreg 50069 = 3
  mem : c.nmem = m

/-- One step of the count. -/
theorem cntBody_exec
    (h : HostEnv W Hh len m c) (hi : c.nreg 50062 = i) (hil : i < len)
    (ha : c.nreg 50064 = Hh + 1 + 3 * i) (haW : Hh + 3 * len + 4 ≤ W)
    (hacc : c.nreg 50063 + (if m (Hh + 1 + 3 * i) < 1 then m (Hh + 3 + 3 * i) + 1 else 1) ≤ W) :
    runs P W cntBody c 10 c', HostEnv W Hh len m c' ∧
      c'.nreg 50062 = i + 1 ∧ c'.nreg 50064 = Hh + 1 + 3 * (i + 1) ∧
      c'.nreg 50063 = c.nreg 50063 +
        (if m (Hh + 1 + 3 * i) < 1 then m (Hh + 3 + 3 * i) + 1 else 1) ∧
      (agreesOn r c' c, (r < 50061 ∨ 50077 ≤ r)) := by
  have h60 := h.h60
  have h61 := h.h61
  have h67 := h.h67
  have h68 := h.h68
  have h69 := h.h69
  have hm := h.mem
  have ad : Hh + 1 + 3 * i + 2 = Hh + 3 + 3 * i := by omega
  refine spec_seq (spec_instr (Exec.loadN h.wb 50065 50064) fun hw₁ => ?_)
  by_cases hk : m (Hh + 1 + 3 * i) < 1
  · rw [ite_eq_left hk] at hacc ⊢
    refine spec_seq (spec_ifLtN_true (by grind) ?_)
    exec_block
    · grind
    · config_simp; rw [ha, h68, hm, ad]; omega
    · config_simp; rw [ha, h68, hm, ad, h67]; omega
    · grind
    · grind
    refine ⟨by omega, ⟨‹_›, by grind, by grind,
      by grind, by grind, by grind,
      by omega⟩, by grind, by grind,
      by config_simp; rw [ha, h68, hm, ad, h67]; ring, fun r hr => ?_⟩
    simp_upd_2
  · rw [ite_eq_right hk] at hacc ⊢
    refine spec_seq (spec_ifLtN_false (by grind)
      (spec_instr (auto Exec.addN) fun hw₂ => ?_))
    exec_block
    · grind
    · grind
    refine ⟨by omega, ⟨‹_›, by grind, by grind,
      by grind, by grind, by grind,
      by omega⟩, by grind, by grind,
      by grind, fun r hr => ?_⟩
    simp_upd_2

/-- The count the machine adds for item `i` is the number of its points. -/
theorem machineCnt_eq (hH : HostAt m Hh H)
    (hi : i < H.length) :
    (if m (Hh + 1 + 3 * i) < 1 then m (Hh + 3 + 3 * i) + 1 else 1) = itemCnt H[i] := by
  grind [itemCnt, hostAt_item, itemOf]

/-- **The count of the symbolic points of a host** (at most `12 |H| + 12` steps). -/
theorem cnt_exec (c : Config) (hw : WordsBounded W c)
    (hH : HostAt c.nmem Hh H) (h60 : c.nreg 50060 = Hh) (haW : Hh + 3 * H.length + 4 ≤ W)
    (hN : (H.pts n).length ≤ W) :
    runs P W cntStmt c (12 * H.length + 12) c', FrameB Bhost c c' ∧
      c'.nreg 50063 = (H.pts n).length ∧ HostEnv W Hh H.length c.nmem c' := by
  have hlen := hH.1
  obtain ⟨c₁, k₁, e₁, hk₁, I₁⟩ : runsEq P W hostInit c 7 c₁,
    (HostEnv W Hh H.length c.nmem c₁ ∧ c₁.nreg 50062 = 0 ∧ c₁.nreg 50063 = 0 ∧
        c₁.nreg 50064 = Hh + 1) := by
    exec_block
    · omega
    · omega
    · omega
    · omega
    · omega
    · grind
    · refine ⟨rfl, ⟨‹_›, by grind, by grind,
        by config_simp, by config_simp, by config_simp, rfl⟩, by config_simp, by config_simp,
        by grind⟩
  obtain ⟨E₁⟩ := I₁
  let I : Config → Prop := fun d => HostEnv W Hh H.length c.nmem d ∧ d.nreg 50062 ≤ H.length ∧
    d.nreg 50063 = preLen n H (d.nreg 50062) ∧ d.nreg 50064 = Hh + 1 + 3 * d.nreg 50062
  have hI₁ : I c₁ := by grind [preLen_zero]
  obtain ⟨c₂, k₂, e₂, I₂, hx₂, hk₂⟩ := Exec.whileLtN_bounded (P := P) (a := 50062)
    (body := cntBody) I (fun d => H.length - d.nreg 50062) 10 (fun d hd => hd.1.wb)
    (fun d hd ht => by
      obtain ⟨E, hi, ha, hd'⟩ := hd
      rw [E.h61] at ht
      have hcnt := machineCnt_eq hH ht
      have hpre := preLen_succ n H ht
      have hle := preLen_mono n H (show d.nreg 50062 + 1 ≤ H.length by omega)
      rw [preLen_length] at hle
      obtain ⟨d', k, e, hk, E', i', a', c', -⟩ := auto cntBody_exec (P := P) E rfl
      grind) hI₁
  obtain ⟨E₂, i₂, a₂, -⟩ := I₂
  rw [E₂.h61] at hx₂
  refine ⟨c₂, _, e₁ ;; e₂, ?_, exec_frameB (e₁ ;; e₂) wr_cntStmt, by grind [preLen_length], E₂⟩
  omega

/-! ## Looking up a point -/

/-- Membership in a list of registers, as a write set. -/
def Bl (l : List ℕ) (r : ℕ) : Bool := l.contains r

attribute [grind =] Bl

theorem ne_of_Bl (h : Bl l r = false) (ha : a ∈ l) : r ≠ a := by
  grind

theorem Bl_mono (h : Bl l' r = false) (hs : l ⊆ l') : Bl l r = false := by
  grind

/-- Advance to the next item: count `:= lr 73`, `i := i + 1`, address `+ 3`. -/
def advance : Stmt := block [.copyN 50063 50073, .addN 50062 50062 50067, .addN 50064 50064 50069]

/-- Found in a run `run a ℓ` (`a` in `lr 66`): the vertex `(a + (p - count)) mod n`; exit. -/
def foundRun : Stmt :=
  block [.subN 50074 50071 50063, .inputSize 50075, .subN 50076 50075 50066] ;;
    .ifLtN 50074 50076 (.instr (.addN 50047 50066 50074)) (.instr (.subN 50047 50074 50076)) ;;
      block [.constN 50046 0, .copyN 50062 50061]

/-- Found a point item (kind `1` vertex, `2` edge point): copy it; exit. -/
def foundPt : Stmt :=
  block [.subN 50046 50065 50067, .copyN 50047 50066, .copyN 50048 50072, .copyN 50062 50061]

/-- Read item `i` (kind, two arguments), then decide. -/
def lookBody : Stmt :=
  block [.loadN 50065 50064, .addN 50070 50064 50067, .loadN 50066 50070,
      .addN 50070 50070 50067, .loadN 50072 50070] ;;
    .ifLtN 50065 50067
      (block [.addN 50073 50063 50072, .addN 50073 50073 50067] ;;
        .ifLtN 50071 50073 foundRun advance)
      (.instr (.addN 50073 50063 50067) ;; .ifLtN 50071 50073 foundPt advance)

/-- **The symbolic point of index `lr 71`** of the host at `lr 60` (after `hostInit`), into
`lr 46 … lr 48`. -/
def lookStmt : Stmt :=
  block [.constN 50062 0, .constN 50063 0, .addN 50064 50060 50067] ;;
    .whileLtN 50062 50061 lookBody

theorem wr_lookStmt : wr Bhost lookStmt = true := by decide

/-- The invariant of the lookup. -/
def LkI (W n Hh p : ℕ) (H : Host) (m : ℕ → ℕ) (d : Config) : Prop :=
  HostEnv W Hh H.length m d ∧ d.nreg 50071 = p ∧ d.nreg 50062 ≤ H.length ∧
    ((d.nreg 50063 = preLen n H (d.nreg 50062) ∧ preLen n H (d.nreg 50062) ≤ p ∧
        d.nreg 50064 = Hh + 1 + 3 * d.nreg 50062) ∨
      (d.nreg 50062 = H.length ∧ ∃ sp, (H.pts n)[p]? = some sp ∧ d.SymPtIn 50046 sp))

/-- `(a + k) mod n` by one conditional subtraction. -/
theorem mod_of_lt_two (ha : a < n) (hk : k < n) :
    (a + k) % n = if k < n - a then a + k else k - (n - a) := by
  split_ifs with h
  · exact auto Nat.mod_eq_of_lt
  · rw_auto_3
    omega

set_option hygiene false

local macro "obtain_E₃" : tactic => `(tactic| (
    obtain ⟨E₃, p₃⟩ := env d₃ e₃.wb_right (f₃.2.2.1.trans f₂.2.2.1) fun r hr => by
      rw [f₃.1 r (Bl_mono hr (by intro x hx; simp at hx ⊢; omega)),
        h2 r (ne_of_Bl hr (by simp))]))

/-- One step of the lookup. -/
theorem lookBody_exec
    (hH : HostAt m Hh H) (hwf : HostWF P.n H) (hW : P.n ≤ W) (haW : Hh + 3 * H.length + 4 ≤ W)
    (hN : (H.pts P.n).length ≤ W) (hI : LkI W P.n Hh p H m d) (ht : d.nreg 50062 < d.nreg 50061) :
    ∃ d' k, Exec P W lookBody d d' k ∧ LkI W P.n Hh p H m d' ∧ k ≤ 25 ∧
      H.length - d'.nreg 50062 < H.length - d.nreg 50062 := by
  obtain ⟨E, h71, hil, hs⟩ := hI
  have hw := E.wb
  rw [E.h61] at ht
  set i := d.nreg 50062 with hi
  rcases hs with ⟨hacc, hpi, ha⟩ | ⟨hdone, -⟩
  swap
  · omega
  have hitem := hostAt_item hH ht
  have_hcnt
  have hmem : H[i] ∈ H := List.getElem_mem ht
  set_k_2
  -- the loads
  obtain ⟨d₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.loadN 50065 50064,
      .addN 50070 50064 50067, .loadN 50066 50070, .addN 50070 50070 50067,
      .loadN 50072 50070]) d 5 d₁,
    d₁.nreg 50065 = k ∧ d₁.nreg 50066 = a ∧
      d₁.nreg 50072 = b := by
    exec_block
    · config_simp; rw [ha, E.h67]; omega
    · config_simp; rw [ha, E.h67]; omega
    · refine ⟨rfl, by grind [HostEnv.mem], ?_, ?_⟩
      · config_simp; rw [ha, E.h67, E.mem]; grind
      · config_simp; rw [ha, E.h67, E.mem]; grind
  have f₁ := auto exec_frameB e₁ (B := Bl [50065, 50066, 50070, 50072])
  have w₁ := e₁.wb_right
  have g := fun r hr => f₁.1 r hr
  have g60 := (g _ (by decide)).trans E.h60
  have g61 := (g _ (by decide)).trans E.h61
  have g62 : d₁.nreg 50062 = i := by grind
  have g63 : d₁.nreg 50063 = preLen P.n H i := by grind
  have g64 : d₁.nreg 50064 = Hh + 1 + 3 * i := by grind
  have g67 := (g _ (by decide)).trans E.h67
  have g68 := (g _ (by decide)).trans E.h68
  have g69 := (g _ (by decide)).trans E.h69
  have g71 := (g _ (by decide)).trans h71
  have gm := f₁.2.2.1.trans E.mem
  -- the environment is kept by the rest (they write only `Bhost` registers other than these)
  have env : ∀ d' : Config, WordsBounded W d' → d'.nmem = d₁.nmem →
      (agreesOn r d' d₁, Bl [50046, 50047, 50048, 50062, 50063, 50064, 50073, 50074, 50075, 50076] r = false) → HostEnv W Hh H.length m d' ∧ d'.nreg 50071 = p :=
    fun d' hw' hm' hr' => ⟨⟨hw', (hr' _ (by decide)).trans g60, (hr' _ (by decide)).trans g61,
      (hr' _ (by decide)).trans g67, (hr' _ (by decide)).trans g68,
      (hr' _ (by decide)).trans g69, hm'.trans gm⟩, (hr' _ (by decide)).trans g71⟩
  by_cases hkind : k < 1
  · -- a run
    have hk0 : k = 0 := by omega
    have hrun : H[i] = .run a b := by grind [itemOf]
    have hab : a < P.n ∧ b < P.n := by have := hwf _ hmem; grind
    rw [ite_eq_left hkind] at hcnt
    obtain ⟨d₂, k₂, e₂, hk₂⟩ : runsEq P W (block [.addN 50073 50063 50072,
        .addN 50073 50073 50067]) d₁ 2 d₂,
      d₂.nreg 50073 = preLen P.n H i + (b + 1) := by
      exec_block
      all_goals grind
    have f₂ := auto exec_frameB e₂ (B := Bl [50073])
    have w₂ := e₂.wb_right
    have h2 : keeps d₂ d₁ [50073] := fun r hr =>
      auto f₂.1 r
    by_cases hf : p < preLen P.n H i + (b + 1)
    · -- found
      have off : p - preLen P.n H i ≤ b := by omega
      obtain ⟨d₃, k₃, e₃, hk₃, o46, o47, o62⟩ : runs P W foundRun d₂ 8 d₃,
        d₃.nreg 50046 = 0 ∧ d₃.nreg 50047 = (a + (p - preLen P.n H i)) % P.n ∧
          d₃.nreg 50062 = H.length := by
        refine spec_seq ?_
        exec_block
        · omega
        rwd [mod_of_lt_two]
        by_cases hc : p - preLen P.n H i < P.n - a
        · refine spec_seq (spec_ifLtN_true (by
            grind) (spec_instr (auto Exec.addN ‹_›) fun _ => ?_))
          exec_block
          all_goals grind
        · refine spec_seq (spec_ifLtN_false (by
            grind) (spec_instr (Exec.subN ‹_› _ _ _) fun _ => ?_))
          exec_block
          all_goals grind
      have f₃ := auto exec_frameB e₃ (B := Bl [50046, 50047, 50062, 50074, 50075, 50076])
      obtain_E₃
      have t1 : d₁.nreg 50065 < d₁.nreg 50067 := by omega
      refine ⟨d₃, k₁ + ((k₂ + (k₃ + 1)) + 1),
        e₁ ;; .ifLtN_true t1 (e₂ ;; auto .ifLtN_true),
        ⟨E₃, p₃, by omega, Or.inr ⟨o62, .vtx ((a + (p - preLen P.n H i)) % P.n), ?_,
          ⟨o46, o47⟩⟩⟩, by grind⟩
      grind [run_pts_getElem?, pts_getElem?]
    · -- not in this item
      obtain ⟨d₃, k₃, e₃, hk₃⟩ : runsEq P W advance d₂ 3 d₃,
        d₃.nreg 50063 = preLen P.n H i + (b + 1) ∧ d₃.nreg 50062 = i + 1 ∧
          d₃.nreg 50064 = Hh + 1 + 3 * (i + 1) := by
        exec_block
        all_goals grind
      have f₃ := auto exec_frameB e₃ (B := Bl [50062, 50063, 50064])
      obtain_E₃
      have hpre' : preLen P.n H (i + 1) = preLen P.n H i + (b + 1) := by
        omega
      have t1 : d₁.nreg 50065 < d₁.nreg 50067 := by omega
      refine ⟨d₃, k₁ + ((k₂ + (k₃ + 2)) + 1),
        e₁ ;; .ifLtN_true t1 (e₂ ;; auto .ifLtN_false),
        ⟨E₃, p₃, by grind⟩, by grind⟩
      all_goals grind
  · -- a point
    rw [ite_eq_right hkind] at hcnt
    have hk12 : k = 1 ∨ k = 2 := by omega
    have e₂ := auto Exec.addN (P := P) w₁ 50073 50063 50067
    have w₂ := e₂.wb_right
    by_cases hf : p < preLen P.n H i + 1
    · -- found
      have hp0 : p - preLen P.n H i = 0 := by omega
      obtain ⟨d₃, k₃, e₃, hk₃, o46, o47, o48, o62⟩ : ∃ d₃ k₃, Exec P W foundPt
          { d₁ with nreg := upd d₁.nreg 50073 (d₁.nreg 50063 + d₁.nreg 50067) } d₃ k₃ ∧
          k₃ = 4 ∧ d₃.nreg 50046 = k - 1 ∧ d₃.nreg 50047 = a ∧ d₃.nreg 50048 = b ∧
          d₃.nreg 50062 = H.length := by
        exec_block
        grind
      have f₃ := auto exec_frameB e₃ (B := Bl [50046, 50047, 50048, 50062])
      obtain ⟨E₃, p₃⟩ := env d₃ e₃.wb_right f₃.2.2.1 fun r hr => by
        rw [f₃.1 r (Bl_mono hr (by intro x hx; grind))]
        simp only [upd]
        rw [ite_eq_right (ne_of_Bl hr (by simp))]
      refine ⟨d₃, k₁ + ((1 + (k₃ + 1)) + 2),
        e₁ ;; auto .ifLtN_false _ (e₂ ;; auto .ifLtN_true),
        ⟨E₃, p₃, by omega, Or.inr ⟨o62, _, (show (H.pts P.n)[p]? = some (if k = 1 then SymPt.vtx a else SymPt.onEdge a b) by
          rw [auto pts_getElem? P.n H, hp0, hitem.1]
          rcases hk12 with h1 | h1 <;> simp [itemOf, HostItem.pts, h1]), ?_⟩⟩, by grind⟩
      grind [Config.SymPtIn]
    · -- not in this item
      obtain ⟨d₃, k₃, e₃, hk₃⟩ : ∃ d₃ k₃, Exec P W advance
          { d₁ with nreg := upd d₁.nreg 50073 (d₁.nreg 50063 + d₁.nreg 50067) } d₃ k₃ ∧
          k₃ = 3 ∧ d₃.nreg 50063 = preLen P.n H i + 1 ∧ d₃.nreg 50062 = i + 1 ∧
          d₃.nreg 50064 = Hh + 1 + 3 * (i + 1) := by
        exec_block
        all_goals grind
      have f₃ := auto exec_frameB e₃ (B := Bl [50062, 50063, 50064])
      obtain ⟨E₃, p₃⟩ := env d₃ e₃.wb_right f₃.2.2.1 fun r hr => by
        rw [f₃.1 r (Bl_mono hr (by intro x hx; simp at hx ⊢; omega))]
        simp only [upd]
        rw [ite_eq_right (ne_of_Bl hr (by simp))]
      refine ⟨d₃, k₁ + ((1 + (k₃ + 2)) + 2),
        e₁ ;; auto .ifLtN_false _ (e₂ ;; auto .ifLtN_false),
        ⟨E₃, p₃, by grind⟩, by grind⟩
      all_goals grind

/-- **The lookup of the symbolic point of index `p`** of the host (at most `27 |H| + 5`
steps). -/
theorem look_exec (c : Config)
    (E : HostEnv W Hh H.length m c) (h71 : c.nreg 50071 = p) (hH : HostAt m Hh H)
    (hwf : HostWF P.n H) (hW : P.n ≤ W) (haW : Hh + 3 * H.length + 4 ≤ W)
    (hN : (H.pts P.n).length ≤ W) (hp : p < (H.pts P.n).length) :
    runs P W lookStmt c (27 * H.length + 5) c', FrameB Bhost c c' ∧
      HostEnv W Hh H.length m c' ∧ c'.nreg 50071 = p ∧
      ∃ sp, (H.pts P.n)[p]? = some sp ∧ c'.SymPtIn 50046 sp := by
  have hw := E.wb
  obtain ⟨c₁, k₁, e₁, hk₁, I₁⟩ : runsEq P W (block [.constN 50062 0, .constN 50063 0,
      .addN 50064 50060 50067]) c 3 c₁,
    LkI W P.n Hh p H m c₁ := by
    exec_block
    · omega
    · omega
    · grind [HostEnv.h60, HostEnv.h67]
    · refine ⟨rfl, ⟨⟨‹_›, by exact E.h60, by exact E.h61,
        by exact E.h67, by exact E.h68, by exact E.h69,
        E.mem⟩, by grind, by grind, Or.inl ⟨?_, ?_, ?_⟩⟩⟩
      all_goals grind [HostEnv.h60, preLen_zero, HostEnv.h67]
  obtain ⟨c₂, k₂, e₂, I₂, hx₂, hk₂⟩ := Exec.whileLtN_bounded (P := P) (a := 50062) (b := 50061)
    (body := lookBody) (LkI W P.n Hh p H m) (fun d => H.length - d.nreg 50062) 25
    (fun d hd => hd.1.wb) (by grind [lookBody_exec]) I₁
  obtain ⟨E₂, p₂, hi₂⟩ := I₂
  rw [E₂.h61] at hx₂
  refine ⟨c₂, _, e₁ ;; e₂, ?_, exec_frameB (e₁ ;; e₂) wr_lookStmt, E₂, p₂, ?_⟩
  all_goals grind [preLen, Host.pts]
