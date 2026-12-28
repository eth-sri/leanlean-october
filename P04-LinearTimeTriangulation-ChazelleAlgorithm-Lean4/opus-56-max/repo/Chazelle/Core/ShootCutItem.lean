module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutProg

/-!
# WP-G, part 10: the host item of a host point on the RAM

`itLook` finds the item of the host point `u` (register `150064`): the item index (`150065`), the
offset in the item (`150066`) and the three words of the item (`150067 … 150069`), in at most
`20 |H| + 10` steps (`itLook_exec`).
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK NFLoc

@[expose] public section

variable {P : Polygon} {W Hh u S i m2 N v : ℕ} {H : Host} {m : ℕ → ℕ} {d c c' : Config}
  {C : Chain}

/-- The registers written by `itLook`. -/
def Bit : ℕ → Bool := Bl [150065, 150066, 150067, 150068, 150069, 150073, 150074, 150075,
  150077, 150078, 150079]

attribute [grind =] Bit

theorem wr_itLook : wr Bit itLook = true := by decide

/-- What the item search keeps. -/
structure ItEnv (W Hh u L : ℕ) (m : ℕ → ℕ) (d : Config) : Prop where
  wb : WordsBounded W d
  mem : d.nmem = m
  h21 : d.nreg 150021 = Hh
  h91 : d.nreg 150091 = 1
  h93 : d.nreg 150093 = 3
  h64 : d.nreg 150064 = u
  h77 : d.nreg 150077 = L

/-- The item found for `u`. -/
def ItFound (n Hh u : ℕ) (H : Host) (m : ℕ → ℕ) (d : Config) (r : ℕ) : Prop :=
  r < H.length ∧ preLen n H r ≤ u ∧ u < preLen n H (r + 1) ∧
    d.nreg 150066 = u - preLen n H r ∧ d.nreg 150067 = m (Hh + 1 + 3 * r) ∧
    d.nreg 150068 = m (Hh + 2 + 3 * r) ∧ d.nreg 150069 = m (Hh + 3 + 3 * r)

/-- The invariant of the item search. -/
def ItI (W n Hh u : ℕ) (H : Host) (m : ℕ → ℕ) (d : Config) : Prop :=
  ItEnv W Hh u H.length m d ∧ d.nreg 150065 ≤ H.length ∧
    ((d.nreg 150073 = preLen n H (d.nreg 150065) ∧ preLen n H (d.nreg 150065) ≤ u ∧
        d.nreg 150074 = Hh + 1 + 3 * d.nreg 150065) ∨
      (d.nreg 150065 = H.length ∧ ItFound n Hh u H m d (d.nreg 150079)))

theorem itBody_exec
    (hH : HostAt m Hh H) (haW : Hh + 3 * H.length + 4 ≤ W) (hN : (H.pts P.n).length ≤ W)
    (_hu : u < (H.pts P.n).length) (hI : ItI W P.n Hh u H m d)
    (ht : d.nreg 150065 < d.nreg 150077) :
    ∃ d' k, Exec P W itBody d d' k ∧ ItI W P.n Hh u H m d' ∧ k ≤ 20 ∧
      H.length - d'.nreg 150065 < H.length - d.nreg 150065 := by
  obtain ⟨E, hil, hs⟩ := hI
  have hw := E.wb
  rw [E.h77] at ht
  set i := d.nreg 150065 with hi
  rcases hs with ⟨hacc, hpi, ha⟩ | ⟨hdone, -⟩
  swap
  · omega
  have hitem := hostAt_item hH ht
  have_hcnt
  set_k_2
  obtain ⟨d₁, k₁, e₁, hk₁⟩ : runsEq P W (block [.loadN 150067 150074,
      .addN 150075 150074 150091, .loadN 150068 150075, .addN 150075 150075 150091,
      .loadN 150069 150075]) d 5 d₁,
    d₁.nreg 150067 = k ∧ d₁.nreg 150068 = a ∧
      d₁.nreg 150069 = b := by
    exec_block
    · grind [ItEnv.h91]
    · grind [ItEnv.h91]
    · refine ⟨rfl, by grind [ItEnv.mem], ?_, ?_⟩
      · config_simp; rw [ha, E.h91, E.mem]; grind
      · config_simp; rw [ha, E.h91, E.mem]; grind
  have f₁ := auto exec_frameB e₁ (B := Bl [150067, 150068, 150069, 150075])
  have g := fun r hr => f₁.1 r hr
  have g21 := (g _ (by decide)).trans E.h21
  have g64 := (g _ (by decide)).trans E.h64
  have g65 : d₁.nreg 150065 = i := by grind
  have g73 : d₁.nreg 150073 = preLen P.n H i := by grind
  have g74 : d₁.nreg 150074 = Hh + 1 + 3 * i := by grind
  have g77 := (g _ (by decide)).trans E.h77
  have g91 := (g _ (by decide)).trans E.h91
  have g93 := (g _ (by decide)).trans E.h93
  have gm := f₁.2.2.1.trans E.mem
  have w₁ := e₁.wb_right
  -- the count of the item
  obtain ⟨d₂, k₂, e₂, hk₂⟩ : runs P W (.ifLtN 150067 150091
      (block [.addN 150078 150073 150069, .addN 150078 150078 150091])
      (.instr (.addN 150078 150073 150091))) d₁ 3 d₂,
    d₂.nreg 150078 = preLen P.n H (i + 1) := by
    rw [hpre, ← hcnt]
    by_cases hkind : k < 1
    · rw [ite_eq_left hkind]
      refine_spec_ifLtN_true
      all_goals grind
    · refine auto spec_ifLtN_false _
        (auto spec_instr (auto Exec.addN e₁.wb_right))
  have f₂ := auto exec_frameB e₂ (B := Bl [150078])
  have w₂ := e₂.wb_right
  by_cases hf : u < preLen P.n H (i + 1)
  · -- found
    obtain ⟨d₃, k₃, e₃, hk₃, o66, o79, o65⟩ : runsEq P W itFound d₂ 3 d₃,
      d₃.nreg 150066 = u - preLen P.n H i ∧ d₃.nreg 150079 = i ∧
        d₃.nreg 150065 = H.length := by
      exec_block
      grind
    have f₃ := auto exec_frameB e₃ (B := Bl [150065, 150066, 150079])
    have h3 : keeps d₃ d₂ [150065, 150066, 150079] :=
      fun r h1 h2' h3' => f₃.1 r (by simp [Bl, h1, h2', h3'])
    refine ⟨d₃, k₁ + (k₂ + (k₃ + 1)), e₁ ;; e₂ ;; auto .ifLtN_true,
      ⟨⟨e₃.wb_right, by grind, ?_, ?_, ?_, ?_, ?_⟩, by omega,
        Or.inr ⟨o65, ?_⟩⟩, by grind⟩
    all_goals grind [ItFound]
  · -- the next item
    obtain ⟨d₃, k₃, e₃, hk₃⟩ : runsEq P W itNext d₂ 3 d₃,
      d₃.nreg 150073 = preLen P.n H (i + 1) ∧ d₃.nreg 150065 = i + 1 ∧
        d₃.nreg 150074 = Hh + 1 + 3 * (i + 1) := by
      exec_block
      all_goals grind
    have f₃ := auto exec_frameB e₃ (B := Bl [150065, 150073, 150074])
    have h3 : keeps d₃ d₂ [150065, 150073, 150074] :=
      fun r h1 h2' h3' => f₃.1 r (by simp [Bl, h1, h2', h3'])
    refine ⟨d₃, k₁ + (k₂ + (k₃ + 2)), e₁ ;; e₂ ;; auto .ifLtN_false,
      ⟨⟨e₃.wb_right, by grind, ?_, ?_, ?_, ?_, ?_⟩, by grind⟩, by grind⟩
    all_goals grind

/-- **The item of a host point** (at most `22 |H| + 10` steps). -/
theorem itLook_exec (c : Config)
    (hw : WordsBounded W c) (hm : c.nmem = m) (hH : HostAt m Hh H) (h21 : c.nreg 150021 = Hh)
    (h91 : c.nreg 150091 = 1) (h93 : c.nreg 150093 = 3) (h64 : c.nreg 150064 = u)
    (haW : Hh + 3 * H.length + 4 ≤ W) (hN : (H.pts P.n).length ≤ W)
    (hu : u < (H.pts P.n).length) :
    runs P W itLook c (22 * H.length + 10) c', FrameB Bit c c' ∧
      ItFound P.n Hh u H m c' (c'.nreg 150065) := by
  have hlen := hH.1
  obtain ⟨c₁, k₁, e₁, hk₁, I₁⟩ : runsEq P W itInit c 4 c₁, ItI W P.n Hh u H m c₁ := by
    exec_block
    · omega
    · omega
    · grind
    · refine ⟨rfl, ⟨⟨‹_›, by omega, by grind,
        by grind, by grind, by grind, ?_⟩,
        by grind, Or.inl ⟨?_, ?_, ?_⟩⟩⟩
      all_goals grind [preLen]
  obtain ⟨c₂, k₂, e₂, I₂, hx₂, hk₂⟩ := Exec.whileLtN_bounded (P := P) (a := 150065)
    (b := 150077) (body := itBody) (ItI W P.n Hh u H m) (fun d => H.length - d.nreg 150065) 20
    (fun d hd => hd.1.wb) (by grind [itBody_exec]) I₁
  obtain ⟨E₂, hil₂, hs₂⟩ := I₂
  rw [E₂.h77] at hx₂
  rcases hs₂ with ⟨hacc, hpi, -⟩ | ⟨-, hfound⟩
  · -- the search cannot run out: `u` is below the number of points
    exfalso
    grind [preLen, Host.pts]
  obtain ⟨c₃, k₃, e₃, o65⟩ : ∃ c₃ k₃, Exec P W (.instr (.copyN 150065 150079)) c₂ c₃ k₃ ∧
      c₃.nreg 150065 = c₂.nreg 150079 ∧ k₃ = 1 ∧ keeps c₃ c₂ [150065] ∧
      c₃.nmem = c₂.nmem := by
    refine ⟨_, 1, Exec.copyN E₂.wb _ _, by config_simp, rfl, by grind, rfl⟩
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, ?_, exec_frameB (e₁ ;; e₂ ;; e₃) wr_itLook, ?_⟩
  all_goals grind [ItFound]

/-! ## A walk vertex -/

/-- The registers written by `locV`. -/
def Bloc : ℕ → Bool := Bl [150060, 150061, 150062, 150063, 150064, 150065, 150066, 150067,
  150068, 150069, 150073, 150074, 150075, 150077, 150078, 150079]

attribute [grind =] Bloc

theorem wr_locV : wr Bloc locV = true := by decide

/-- The tour coordinate by one conditional subtraction. -/
def jOf (S i m2 : ℕ) : ℕ := if S + i < m2 then S + i else S + i - m2

attribute [grind =] jOf

theorem jOf_eq (hS : S ≤ m2) (hi : i < m2) : jOf S i m2 = (S + i) % m2 := by
  unfold jOf
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]

theorem sideE_jOf {m : ℕ} (hS : S ≤ 2 * m) (hi : i ≤ 2 * m) (hm : 1 ≤ m) :
    Chazelle.Chain.sideE m (jOf S i (2 * m)) = Chazelle.Chain.sideE m ((S + i) % (2 * m)) := by
  rcases hi.lt_or_eq with hi | rfl
  · grind [jOf_eq]
  · unfold jOf
    rwd [ite_eq_right, Nat.add_mod_right]
    rcases hS.lt_or_eq with hS | rfl
    · rw [Nat.mod_eq_of_lt hS, show S + 2 * m - 2 * m = S by omega]
    · rw [Nat.mod_self, show 2 * m + 2 * m - 2 * m = 2 * m by omega]
      grind

/-- The facts `locV` needs about the chain registers. -/
structure ChainRegs (C : Chain) (N Hh : ℕ) (c : Config) : Prop where
  h21 : c.nreg 150021 = Hh
  h22 : c.nreg 150022 = C.s
  h23 : c.nreg 150023 = C.m
  h26 : c.nreg 150026 = N
  h28 : c.nreg 150028 = C.sideS C.sideBeta
  h29 : c.nreg 150029 = 2 * C.m
  h91 : c.nreg 150091 = 1
  h93 : c.nreg 150093 = 3
  h96 : c.nreg 150096 = 6

theorem ChainRegs.of_frame (h : ChainRegs C N Hh c)
    (hr : agreesOn r c' c, r ∈ [150021, 150022, 150023, 150026, 150028, 150029, 150091, 150093, 150096]) : ChainRegs C N Hh c' :=
  ⟨(hr _ (by simp)).trans h.h21, (hr _ (by simp)).trans h.h22, (hr _ (by simp)).trans h.h23,
    (hr _ (by simp)).trans h.h26, (hr _ (by simp)).trans h.h28, (hr _ (by simp)).trans h.h29,
    (hr _ (by simp)).trans h.h91, (hr _ (by simp)).trans h.h93, (hr _ (by simp)).trans h.h96⟩

/-- **A walk vertex of the double boundary**: tour position `i = v - 6`, coordinate `J`, chain
index `k = sideE m J`, climbing bit, host point `u = (C.s + k) mod N` and its item. -/
theorem locV_exec
    (c : Config) (hw : WordsBounded W c) (hm : c.nmem = m) (hH : HostAt m Hh H)
    (R : ChainRegs C (H.pts P.n).length Hh c) (h44 : c.nreg 150044 = v) (hv6 : 6 ≤ v)
    (hv : v ≤ 2 * C.m + 6) (hs : C.s < (H.pts P.n).length) (hmN : C.m < (H.pts P.n).length)
    (haW : Hh + 3 * H.length + 4 ≤ W) (hNW : 2 * (H.pts P.n).length ≤ W) :
    runs P W locV c (22 * H.length + 30) c', FrameB Bloc c c' ∧
      c'.nreg 150060 = v - 6 ∧ c'.nreg 150061 = jOf (C.sideS C.sideBeta) (v - 6) (2 * C.m) ∧
      c'.nreg 150062 = Chazelle.Chain.sideE C.m ((C.sideS C.sideBeta + (v - 6)) % (2 * C.m)) ∧
      (c'.nreg 150063 = 1 ↔ jOf (C.sideS C.sideBeta) (v - 6) (2 * C.m) < C.m) ∧
      c'.nreg 150063 ≤ 1 ∧
      c'.nreg 150064 = (C.s + Chazelle.Chain.sideE C.m
        ((C.sideS C.sideBeta + (v - 6)) % (2 * C.m))) % (H.pts P.n).length ∧
      ItFound P.n Hh (c'.nreg 150064) H m c' (c'.nreg 150065) := by
  have hS := C.sideS_lt C.sideBeta
  have hm1 := C.one_le
  set S := C.sideS C.sideBeta with hSdef
  set i := v - 6 with hi
  set J := jOf S i (2 * C.m) with hJ
  have hk := sideE_jOf hS (show i ≤ 2 * C.m by omega) hm1
  rw [← hJ] at hk
  set k := Chazelle.Chain.sideE C.m ((S + i) % (2 * C.m)) with hkdef
  have hkm : k ≤ C.m := by grind
  set N := (H.pts P.n).length with hN
  -- straight part
  obtain ⟨c₁, k₁, e₁, hk₁, o60, o75⟩ : runsEq P W (block [.subN 150060 150044 150096,
      .subN 150075 150029 150028]) c 2 c₁,
    c₁.nreg 150060 = i ∧
      c₁.nreg 150075 = 2 * C.m - S := by
    exec_block
    grind [ChainRegs.h28, ChainRegs.h29, ChainRegs.h96]
  have f₁ := auto exec_frameB e₁ (B := Bl [150060, 150075])
  have R₁ := R.of_frame fun r hr => f₁.1 r (by
    simp_mem_cons_5
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  obtain ⟨c₂, k₂, e₂, hk₂, o61, r₂⟩ : runs P W (.ifLtN 150060 150075
      (.instr (.addN 150061 150028 150060)) (.instr (.subN 150061 150060 150075))) c₁ 3 c₂,
    c₂.nreg 150061 = J ∧ keeps c₂ c₁ [150061] := by
    by_cases h : i < 2 * C.m - S
    · refine spec_ifLtN_true (by omega) (spec_instr (Exec.addN e₁.wb_right _ _ _
        (by grind [ChainRegs.h28])) fun _ => ⟨by omega, ?_, by grind⟩)
      grind [ChainRegs.h28]
    · refine spec_ifLtN_false (by omega) (spec_instr (Exec.subN e₁.wb_right _ _ _)
        fun _ => ⟨by omega, ?_, by grind⟩)
      grind
  have w₂ := e₂.wb_right
  -- `k` and the climbing bit
  obtain ⟨c₃, k₃, e₃, hk₃, o62, o63, o63', r₃⟩ : runs P W (.ifLtN 150061 150023
      (block [.constN 150063 1, .copyN 150062 150061])
      (block [.constN 150063 0, .subN 150062 150029 150061])) c₂ 4 c₃,
    c₃.nreg 150062 = k ∧ (c₃.nreg 150063 = 1 ↔ J < C.m) ∧ c₃.nreg 150063 ≤ 1 ∧
      keeps c₃ c₂ [150062, 150063] := by
    have e23 : c₂.nreg 150023 = C.m := by grind [ChainRegs.h23]
    have e29 : c₂.nreg 150029 = 2 * C.m := by grind [ChainRegs.h29]
    by_cases h : J < C.m
    · refine_spec_ifLtN_true
      all_goals grind
    · refine_spec_ifLtN_false_2
      all_goals grind
  have e22 : c₃.nreg 150022 = C.s := by
    grind [ChainRegs.h22]
  have e26 : c₃.nreg 150026 = N := by
    grind [ChainRegs.h26]
  -- `u`
  obtain ⟨c₄, k₄, e₄, hk₄, o64, r₄⟩ : runs P W (.instr (.addN 150075 150022 150062) ;;
      .ifLtN 150075 150026 (.instr (.copyN 150064 150075))
        (.instr (.subN 150064 150075 150026))) c₃ 4 c₄,
    c₄.nreg 150064 = (C.s + k) % N ∧
      keeps c₄ c₃ [150064, 150075] := by
    refine spec_seq (spec_instr (auto Exec.addN e₃.wb_right) fun w' => ?_)
    by_cases h : C.s + k < N
    · refine spec_ifLtN_true (by grind)
        (spec_instr (auto Exec.copyN) fun _ => ⟨by omega, ?_, by grind⟩)
      config_simp; rw [e22, o62, Nat.mod_eq_of_lt h]
    · refine spec_ifLtN_false (by grind)
        (spec_instr (auto Exec.subN) fun _ => ⟨by omega, ?_, by grind⟩)
      config_simp; rwd [e22, o62, e26, Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]
  have f₄₃ : agreesOn r c₄ c₁, Bl [150061, 150062, 150063, 150064, 150075] r = false := by
    grind
  have R₄ := R₁.of_frame fun r hr => f₄₃ r (by
    simp_mem_cons_5
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  obtain ⟨c₅, k₅, e₅, hk₅, f₅, found⟩ := auto itLook_exec c₄ e₄.wb_right (by
      rw [← hm, ← f₁.2.2.1]
      exact (auto exec_frameB (e₂ ;; e₃ ;; e₄) (B := Bl [150061, 150062, 150063, 150064, 150075])).2.2.1) hH R₄.h21 R₄.h91 R₄.h93
    o64 haW _ (auto Nat.mod_lt)
  have ex : Exec P W locV c c₅ (k₁ + (k₂ + (k₃ + (k₄ + k₅)))) := by
    exact e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅
  refine ⟨c₅, _, ex, by omega, exec_frameB ex wr_locV, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwd [f₅.1, f₄₃, o60]
  · rwd [f₅.1, r₄, r₃, o61]
  · rwd [f₅.1, r₄, o62]
  · rwd [f₅.1, r₄, o63]
  · rw [auto f₅.1, auto r₄]; omega
  · rwd [f₅.1, o64]
  · rw [show c₅.nreg 150064 = (C.s + k) % N by rwd [f₅.1, o64]]
    omega
