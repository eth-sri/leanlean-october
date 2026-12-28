module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvXRamA

/-!
# Down phase, extraction (D6), RAM part 2: register-step helpers, host points

* `NRegs d d' f`: `d'` differs from `d` only in its natural registers, which are `f`; the step
  lemmas `x_const`, `x_copy`, `x_sub`, `x_add`, `x_skipR`, `x_ifR`, `x_if` (conditionals as one
  step whose effect is an `if`).
* `Enc d s`: the registers `217070 … 217072` encode the symbolic point `s`.
* `lookS_exec`: `lookS` finds host point `k` of a well-formed host.
-/

namespace Chazelle.Core.DrvX

open Machine Machine.Stmt Programs BuildRam SignK

@[expose] public section

/-! ## Register steps -/

variable {s t e : Stmt} {d d' : Config} {K K' a b r v₁ v₂ K₁ K₂ B i n j k ℓ cum p HB : ℕ}
  {Q Q₁ Q₂ : Config → Prop} {f g m : ℕ → ℕ} {H : Host}

/-- `d'` differs from `d` only in the natural registers, which are `f`. -/
def NRegs (d d' : Config) (f : ℕ → ℕ) : Prop :=
  d'.nreg = f ∧ d'.rreg = d.rreg ∧ d'.nmem = d.nmem ∧ d'.rmem = d.rmem ∧ d'.output = d.output

set_option hygiene false

local macro "obtain_i0" : tactic => `(tactic| (
    obtain ⟨i0⟩ := hit
    obtain ⟨d2, k2, e2, hk2, r93, r1, r2, rf⟩ := lookPt_exec d1 e1.wb_right b27 b93
      (by grind [HostItem.pts])
    refine ⟨d2, k2 + 2, auto .ifLtN_false, by omega,
      by grind [HostItem.pts], fun h => ?_, fun h h' => ?_, rf⟩
    all_goals grind [Enc, HostItem.pts]))

local macro "exact_spec_nil" : tactic => `(tactic| (
    exact spec_nil hw₁ ⟨le_rfl, rfl, rfl, rfl, rfl, rfl⟩))

section steps

variable {P : Polygon} {W : ℕ}

theorem x_const (d : Config) (hw : WordsBounded W d) (r v : ℕ) (hv : v ≤ W) :
    runs P W (block [.constN r v]) d 1 d', NRegs d d' (upd d.nreg r v) := by
  refine spec_step (auto Machine.Exec.constN) fun hw₁ => ?_
  exact_spec_nil

theorem x_copy (d : Config) (hw : WordsBounded W d) (r a : ℕ) :
    runs P W (block [.copyN r a]) d 1 d', NRegs d d' (upd d.nreg r (d.nreg a)) := by
  refine spec_step (auto Machine.Exec.copyN) fun hw₁ => ?_
  exact_spec_nil

theorem x_sub (d : Config) (hw : WordsBounded W d) (r a b : ℕ) :
    runs P W (block [.subN r a b]) d 1 d', NRegs d d' (upd d.nreg r (d.nreg a - d.nreg b)) := by
  refine spec_step (auto Machine.Exec.subN) fun hw₁ => ?_
  exact_spec_nil

theorem x_skipR (d : Config) (hw : WordsBounded W d) (r : ℕ) :
    runs P W .skip d 1 d', NRegs d d' (upd d.nreg r (d.nreg r)) :=
  ⟨d, 0, .skip hw, by omega, by grind, rfl, rfl, rfl, rfl⟩

theorem x_mono
    (h : runs P W s d K d', Q d') (hK : K ≤ K') :
    runs P W s d K' d', Q d' := by
  grind

theorem x_if
    (ht : d.nreg a < d.nreg b → runs P W t d K d', NRegs d d' f)
    (he : ¬ d.nreg a < d.nreg b → runs P W e d K d', NRegs d d' g) :
    runs P W (.ifLtN a b t e) d (K + 2) d',
      NRegs d d' (if d.nreg a < d.nreg b then f else g) := by
  by_cases h : d.nreg a < d.nreg b
  · obtain ⟨d', k, ex, hk⟩ := ht h
    exact ⟨d', k + 1, .ifLtN_true h ex, by grind⟩
  · obtain ⟨d', k, ex, hk⟩ := he h
    exact ⟨d', k + 2, .ifLtN_false h ex, by grind⟩

theorem x_ifR
    (ht : d.nreg a < d.nreg b → runs P W t d K d', NRegs d d' (upd d.nreg r v₁))
    (he : ¬ d.nreg a < d.nreg b → runs P W e d K d', NRegs d d' (upd d.nreg r v₂)) :
    runs P W (.ifLtN a b t e) d (K + 2) d',
      NRegs d d' (upd d.nreg r (if d.nreg a < d.nreg b then v₁ else v₂)) := by
  obtain ⟨d'⟩ := x_if ht he
  grind

/-- Sequencing with an `NRegs` first part. -/
theorem x_seq
    (h₁ : runs P W s d K₁ d₁, Q₁ d₁)
    (h₂ : ∀ d₁, WordsBounded W d₁ → Q₁ d₁ → runs P W t d₁ K₂ d₂, Q₂ d₂) :
    runs P W (s ;; t) d (K₁ + K₂) d₂, Q₂ d₂ := by
  obtain ⟨d₁, k₁, e₁, hk₁, q₁⟩ := h₁
  obtain ⟨d₂, k₂, e₂, hk₂, q₂⟩ := h₂ d₁ e₁.wb_right q₁
  exact ⟨d₂, k₁ + k₂, e₁ ;; e₂, by omega, q₂⟩

end steps

/-! ## Host points -/

/-- The registers `217070 … 217072` encode the symbolic point `s`. -/
def Enc (d : Config) : SymPt → Prop
  | .vtx j => d.nreg 217070 = 1 ∧ d.nreg 217071 = j
  | .onEdge e h => d.nreg 217070 = 2 ∧ d.nreg 217071 = e ∧ d.nreg 217072 = h

theorem Enc.congr {s : SymPt} (h : Enc d s) (h0 : d'.nreg 217070 = d.nreg 217070)
    (h1 : d'.nreg 217071 = d.nreg 217071) (h2 : d'.nreg 217072 = d.nreg 217072) : Enc d' s := by
  cases s <;> grind [Enc] <;> omega

/-- A host item at address `p` (three words). -/
def ItemAt (m : ℕ → ℕ) (p : ℕ) : HostItem → Prop
  | .run a ℓ => m p = 0 ∧ m (p + 1) = a ∧ m (p + 2) = ℓ
  | .pt (.vtx j) => m p = 1 ∧ m (p + 1) = j
  | .pt (.onEdge e h) => m p = 2 ∧ m (p + 1) = e ∧ m (p + 2) = h

/-- A well-formed host item. -/
def ItemWF (n : ℕ) : HostItem → Prop
  | .run a ℓ => a < n ∧ ℓ < n
  | .pt x => x.Lt n

theorem itemAt_of_hostAt (hH : HostAt m B H)
    (hi : i < H.length) : ItemAt m (B + 1 + 3 * i) (H.getD i (.run 0 0)) := by
  have h := hH.2 i hi
  grind [ItemAt]

theorem itemWF_of_hostWF (hH : HostWF n H) (hi : i < H.length) :
    ItemWF n (H.getD i (.run 0 0)) := by
  have h := hH _ (show H.getD i (.run 0 0) ∈ H by
      grind)
  grind [ItemWF]

theorem pts_take_succ (hj : j < H.length) :
    Host.pts n (H.take (j + 1)) = Host.pts n (H.take j) ++ (H.getD j (.run 0 0)).pts n := by
  unfold Host.pts
  rw [List.take_add_one, List.flatMap_append, List.getElem?_eq_getElem hj,
    auto List.getD_eq_getElem]
  simp

theorem hpt_take (hk : k < (Host.pts n (H.take j)).length) :
    hpt n H k = (Host.pts n (H.take j)).getD k (.vtx 0) := by
  unfold hpt
  conv_lhs => rw [← List.take_append_drop j H]
  grind [Host.pts]

theorem run_pts_length (n a ℓ : ℕ) : ((HostItem.run a ℓ).pts n).length = ℓ + 1 := by
  simp [HostItem.pts]

theorem run_pts_getD (n a ℓ : ℕ) {t : ℕ} (ht : t ≤ ℓ) :
    ((HostItem.run a ℓ).pts n).getD t (.vtx 0) = .vtx ((a + t) % n) := by
  grind [HostItem.pts]

/-! ## `lookS` -/

/-- The run case of `lookBody`. -/
def lookRun : Stmt :=
  .ifLtN 217090 217093 .skip
      (block [.subN 217097 217090 217093] ;;
        .ifLtN 217096 217097 .skip
          (block [.constN 217070 1, .addN 217071 217095 217097] ;;
            .ifLtN 217071 217020 .skip (block [.subN 217071 217071 217020]))) ;;
    block [.addN 217093 217093 217096, .addN 217093 217093 217027]

/-- The point case of `lookBody`. -/
def lookPt : Stmt :=
  .ifLtN 217090 217093 .skip
      (.ifLtN 217093 217090 .skip
        (block [.copyN 217070 217094, .copyN 217071 217095, .copyN 217072 217096])) ;;
    block [.addN 217093 217093 217027]

/-- The first block of `lookBody`. -/
def lookRd : Stmt :=
  block [.loadN 217094 217092, .addN 217097 217092 217027, .loadN 217095 217097,
    .addN 217097 217097 217027, .loadN 217096 217097]

/-- The last block of `lookBody`. -/
def lookNx : Stmt :=
  block [.addN 217092 217092 217027, .addN 217092 217092 217027, .addN 217092 217092 217027,
    .addN 217091 217091 217027]

theorem lookBody_eq : lookBody = lookRd ;; .ifLtN 217094 217027 lookRun lookPt ;; lookNx :=
  rfl

/-- The registers `lookS` writes. -/
def Blook (r : ℕ) : Bool :=
  decide (r = 217070 ∨ r = 217071 ∨ r = 217072 ∨ (217091 ≤ r ∧ r ≤ 217097))

/-- The registers the item cases write. -/
def Bitem (r : ℕ) : Bool :=
  decide (r = 217070 ∨ r = 217071 ∨ r = 217072 ∨ r = 217093 ∨ r = 217097)

attribute [grind =] Blook Bitem

theorem wr_lookRun : wr Bitem lookRun = true := by decide
theorem wr_lookPt : wr Bitem lookPt = true := by decide

section look

variable {P : Polygon} {W : ℕ}

theorem lookRun_exec (d : Config) (hw : WordsBounded W d)
    (h20 : d.nreg 217020 = n) (h27 : d.nreg 217027 = 1) (h93 : d.nreg 217093 = cum)
    (h95 : d.nreg 217095 = a) (h96 : d.nreg 217096 = ℓ) (ha : a < n) (hℓ : ℓ < n)
    (hnW : 2 * n ≤ W) (hcW : cum + ℓ + 1 ≤ W) :
    runs P W lookRun d 14 d', d'.nreg 217093 = cum + (ℓ + 1) ∧
      (d.nreg 217090 < cum → d'.nreg 217070 = d.nreg 217070 ∧ d'.nreg 217071 = d.nreg 217071 ∧
        d'.nreg 217072 = d.nreg 217072) ∧
      (cum ≤ d.nreg 217090 → d.nreg 217090 ≤ cum + ℓ →
        Enc d' (.vtx ((a + (d.nreg 217090 - cum)) % n))) ∧ FrameB Bitem d d' := by
  obtain ⟨d', k, ex, hk, h1, h2, h3⟩ : runs P W lookRun d 14 d', d'.nreg 217093 = cum + (ℓ + 1) ∧
      (d.nreg 217090 < cum → d'.nreg 217070 = d.nreg 217070 ∧ d'.nreg 217071 = d.nreg 217071 ∧
        d'.nreg 217072 = d.nreg 217072) ∧
      (cum ≤ d.nreg 217090 → d.nreg 217090 ≤ cum + ℓ →
        Enc d' (.vtx ((a + (d.nreg 217090 - cum)) % n))) := by
    refine spec_seq ?_
    by_cases c1 : d.nreg 217090 < d.nreg 217093
    · refine spec_ifLtN_true c1 ?_
      refine spec_skip hw ?_
      exec_block
      all_goals grind
    · refine spec_ifLtN_false c1 ?_
      refine spec_seq ?_
      exec_block
      by_cases c2 : ℓ < d.nreg 217090 - cum
      · refine_spec_ifLtN_true_2
        exec_block
        all_goals grind
      · refine spec_ifLtN_false (by grind) ?_
        refine spec_seq ?_
        exec_block
        · omega
        · grind
        by_cases c3 : a + (d.nreg 217090 - cum) < n
        · refine_spec_ifLtN_true_2
          exec_block
          · grind
          · grind
          · refine ⟨by omega, by grind, by omega,
              fun _ _ => ?_⟩
            simp only [Enc]
            config_simp
            rw [Nat.mod_eq_of_lt c3]; omega
        · refine_spec_ifLtN_false
          · grind
          · grind
          · refine ⟨by omega, by grind, by omega,
              fun _ _ => ?_⟩
            simp only [Enc]
            config_simp
            rw_auto_3
            omega
  exact ⟨d', k, ex, hk, h1, h2, h3, exec_frameB ex wr_lookRun⟩

theorem lookPt_exec (d : Config) (hw : WordsBounded W d)
    (h27 : d.nreg 217027 = 1) (h93 : d.nreg 217093 = cum) (hcW : cum + 1 ≤ W) :
    runs P W lookPt d 8 d', d'.nreg 217093 = cum + 1 ∧
      (d.nreg 217090 ≠ cum → d'.nreg 217070 = d.nreg 217070 ∧ d'.nreg 217071 = d.nreg 217071 ∧
        d'.nreg 217072 = d.nreg 217072) ∧
      (d.nreg 217090 = cum → d'.nreg 217070 = d.nreg 217094 ∧ d'.nreg 217071 = d.nreg 217095 ∧
        d'.nreg 217072 = d.nreg 217096) ∧ FrameB Bitem d d' := by
  obtain ⟨d', k, ex, hk, h1, h2, h3⟩ : runs P W lookPt d 8 d', d'.nreg 217093 = cum + 1 ∧
      (d.nreg 217090 ≠ cum → d'.nreg 217070 = d.nreg 217070 ∧ d'.nreg 217071 = d.nreg 217071 ∧
        d'.nreg 217072 = d.nreg 217072) ∧
      (d.nreg 217090 = cum → d'.nreg 217070 = d.nreg 217094 ∧ d'.nreg 217071 = d.nreg 217095 ∧
        d'.nreg 217072 = d.nreg 217096) := by
    refine spec_seq ?_
    by_cases c1 : d.nreg 217090 < d.nreg 217093
    · refine spec_ifLtN_true c1 ?_
      refine spec_skip hw ?_
      exec_block
      all_goals grind
    · refine spec_ifLtN_false c1 ?_
      by_cases c2 : d.nreg 217093 < d.nreg 217090
      · refine spec_ifLtN_true c2 ?_
        refine spec_skip hw ?_
        exec_block
        all_goals grind
      · refine spec_ifLtN_false c2 ?_
        exec_block
        all_goals grind
  exact ⟨d', k, ex, hk, h1, h2, h3, exec_frameB ex wr_lookPt⟩

set_option maxHeartbeats 2000000 in
/-- **One host item of `lookS`.** -/
theorem lookBody_exec (d : Config) (hw : WordsBounded W d) {it : HostItem}
    (h20 : d.nreg 217020 = n) (h27 : d.nreg 217027 = 1) (h92 : d.nreg 217092 = p)
    (h93 : d.nreg 217093 = cum) (hit : ItemAt d.nmem p it) (hwf : ItemWF n it)
    (hpW : p + 3 ≤ W) (hcW : cum + (it.pts n).length ≤ W) (h91W : d.nreg 217091 + 1 ≤ W)
    (hnW : 2 * n ≤ W) :
    runs P W lookBody d 30 d', d'.nreg 217091 = d.nreg 217091 + 1 ∧ d'.nreg 217092 = p + 3 ∧
      d'.nreg 217093 = cum + (it.pts n).length ∧
      (d.nreg 217090 < cum → d'.nreg 217070 = d.nreg 217070 ∧ d'.nreg 217071 = d.nreg 217071 ∧
        d'.nreg 217072 = d.nreg 217072) ∧
      (cum ≤ d.nreg 217090 → d.nreg 217090 < cum + (it.pts n).length →
        Enc d' ((it.pts n).getD (d.nreg 217090 - cum) (.vtx 0))) ∧
      FrameB Blook d d' := by
  rw [lookBody_eq]
  -- read the item
  obtain ⟨d1, k1, e1, hk1, a94, a95, a96, f1, -⟩ : runs P W lookRd d 5 d1,
    d1.nreg 217094 = d.nmem p ∧ d1.nreg 217095 = d.nmem (p + 1) ∧
      d1.nreg 217096 = d.nmem (p + 2) ∧
      keeps d1 d [217094, 217095, 217096, 217097] ∧
      d1.nmem = d.nmem ∧ sameRest d1 d := by
    exec_block
    all_goals grind
  obtain ⟨d2, k2, e2, hk2⟩ : runs P W (.ifLtN 217094 217027 lookRun lookPt) d1 16 d2,
    d2.nreg 217093 = cum + (it.pts n).length ∧
      (d.nreg 217090 < cum → d2.nreg 217070 = d.nreg 217070 ∧ d2.nreg 217071 = d.nreg 217071 ∧
        d2.nreg 217072 = d.nreg 217072) ∧
      (cum ≤ d.nreg 217090 → d.nreg 217090 < cum + (it.pts n).length →
        Enc d2 ((it.pts n).getD (d.nreg 217090 - cum) (.vtx 0))) ∧ FrameB Bitem d1 d2 := by
    have b27 : d1.nreg 217027 = 1 := by
      grind
    have b93 : d1.nreg 217093 = cum := by
      grind
    rcases it with ⟨a⟩ | ⟨j | ⟨e, h⟩⟩
    · obtain ⟨i0⟩ := hit
      obtain ⟨ha, hℓ⟩ := hwf
      rw [run_pts_length] at hcW ⊢
      obtain ⟨d2, k2, e2, hk2, r93, r1, r2, rf⟩ := lookRun_exec d1 e1.wb_right (by grind) b27 b93
        (by omega) (by omega) ha hℓ hnW (by omega)
      refine ⟨d2, k2 + 1, auto .ifLtN_true, by omega, r93,
        fun h => ?_, fun h h' => ?_, rf⟩
      all_goals grind [run_pts_getD]
    · obtain_i0
    · obtain_i0
  have hw2 := e2.wb_right
  -- advance
  obtain ⟨d3, k3, e3, hk3, a91, a92, f3⟩ : runs P W lookNx d2 4 d3,
    d3.nreg 217091 = d.nreg 217091 + 1 ∧ d3.nreg 217092 = p + 3 ∧
      keeps d3 d2 [217091, 217092] := by
    exec_block
    all_goals grind
  refine ⟨d3, k1 + (k2 + k3), e1 ;; e2 ;; e3, by omega, a91, a92, ?_, fun h => ?_,
    fun h h' => ?_, (exec_frameB e1 (by decide)).trans ((exec_frameB e2 (by decide)).trans (auto exec_frameB))⟩
  all_goals grind [Enc.congr]

/-- **`lookS`: host point `k = 217090`** of a well-formed host of at most `64` items. -/
theorem lookS_exec (d : Config) (hw : WordsBounded W d)
    (hH : HostAt d.nmem HB H) (hwf : HostWF n H) (hlen : H.length ≤ 64)
    (hHB : HB + 3 * H.length + 1 ≤ W) (hpW : 64 * n ≤ W) (hnW : 2 * n ≤ W)
    (h20 : d.nreg 217020 = n) (h27 : d.nreg 217027 = 1) (h34 : d.nreg 217034 = H.length)
    (h35 : d.nreg 217035 = HB + 1) :
    runs P W lookS d 2100 d',
      (d.nreg 217090 < (H.pts n).length → Enc d' (hpt n H (d.nreg 217090))) ∧
      FrameB Blook d d' := by
  have hptsW : (H.pts n).length ≤ 64 * n :=
    (Host.pts_length_le hwf).trans (Nat.mul_le_mul_right _ hlen)
  -- initialisation
  obtain ⟨d0, k0, e0, hk0, a91, a92, a93, f0⟩ : runs P W (block [.constN 217091 0,
      .copyN 217092 217035, .constN 217093 0]) d 3 d0,
    d0.nreg 217091 = 0 ∧ d0.nreg 217092 = HB + 1 ∧ d0.nreg 217093 = 0 ∧ FrameB Blook d d0 := by
    obtain ⟨d0, k0, e0, hk0, a91, a92, a93⟩ : runs P W (block [.constN 217091 0,
        .copyN 217092 217035, .constN 217093 0]) d 3 d0,
      d0.nreg 217091 = 0 ∧ d0.nreg 217092 = HB + 1 ∧ d0.nreg 217093 = 0 := by
      exec_block
      all_goals grind
    exact ⟨d0, k0, e0, hk0, a91, a92, a93, auto exec_frameB⟩
  -- the loop
  set k := d.nreg 217090 with hkdef
  let Inv : ℕ → Config → Prop := fun j c => WordsBounded W c ∧ c.nreg 217091 = j ∧
    c.nreg 217034 = H.length ∧ c.nreg 217092 = HB + 1 + 3 * j ∧
    c.nreg 217093 = (Host.pts n (H.take j)).length ∧
    (k < (Host.pts n (H.take j)).length → Enc c (hpt n H k)) ∧ FrameB Blook d c
  obtain ⟨d', k', e', ⟨-, -, -, -, -, henc, f'⟩, hk'⟩ := auto DrvR.forLoop (W := W) (ir := 217091)
    (nr := 217034) Inv 30 H.length
    _
    (fun j c hj hc => by
      obtain ⟨hwc, c91, c34, c92, c93, cenc, cf⟩ := hc
      have hlen' : (Host.pts n (H.take (j + 1))).length ≤ (H.pts n).length := by
        have := List.take_append_drop (j + 1) H
        grind [Host.pts]
      rw [pts_take_succ hj, List.length_append] at hlen'
      obtain ⟨c', kb, eb, hkb, b91, b92, b93, bkeep, benc, bf⟩ := auto lookBody_exec (P := P) c hwc _
        _ c92 c93
        (by grind [itemAt_of_hostAt]) (itemWF_of_hostWF hwf hj)
      refine ⟨c', kb, eb, ⟨eb.wb_right, by omega, by grind,
        by omega, by grind [pts_take_succ], fun hk => ?_,
        cf.trans bf⟩, hkb⟩
      grind [Enc.congr, hpt_take, pts_take_succ])
    ⟨e0.wb_right, a91, by grind, by omega,
      by grind [Host.pts], fun h => by grind [Host.pts], f0⟩ (Nat.zero_le _)
  refine ⟨d', k0 + k', e0 ;; e', by omega, fun hk => ?_, f'⟩
  grind
