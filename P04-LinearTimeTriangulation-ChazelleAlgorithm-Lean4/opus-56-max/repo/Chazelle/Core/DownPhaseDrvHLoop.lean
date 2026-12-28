module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvHArc

/-!
# Down-phase driver, host RAM (D3a), part 7: the loops

* `arcLoop_exec`: the arc loop writes `walkItems li n N r` into the buffer at `T`;
* `finS_exec`: the host handle `T + 3 K` after the buffer and its count word;
* `cpyLoop_exec`: the items copied to the host layout, reversed when `li = false`;
* `padLoopH_exec`: the allocator raised one by one to the end of the host (exact cost, so that
  the allocation is at most the step count).
-/

namespace Chazelle.Core.DrvH

open Machine Programs BuildRam DrvR

@[expose] public section

variable {n r T S D u w i K : ℕ} {li : Bool} {l xs : List HostItem}

/-- The registers of the copy loop. -/
def Bcp (q : ℕ) : Bool := decide (215080 ≤ q ∧ q ≤ 215086)

attribute [grind =] Bcp

section exec

variable {P : Polygon} {W : ℕ}

/-- **The arc loop** writes `walkItems li n N r` into the buffer. -/
theorem arcLoop_exec (d : Config) (hw : WordsBounded W d) {N : NF}
 (hE : HEnv W n N r li T d) (h41 : d.nreg 215041 = 0) (hB : Buf n T [] d) :
    runs P W arcLoop d 1512 d', Buf n T (walkItems li n N r) d' ∧
      HEnv W n N r li T d' ∧ sameBelow T d'.nmem d.nmem ∧ FrameM Bdyn d d' := by
  have hA5 := hE.F.hA
  let Inv : ℕ → Config → Prop := fun t e => WordsBounded W e ∧ e.nreg 215041 = t ∧
    e.nreg 215030 = (N.region r).arcs.length ∧ HEnv W n N r li T e ∧ Buf n T (pre li n N r t) e ∧
    sameBelow T e.nmem d.nmem ∧ FrameM Bdyn d e
  obtain ⟨d', k, ex, ⟨w', -, -, E', B', m', f'⟩, hk⟩ := auto DrvR.forLoop (W := W)
    (ir := 215041) (nr := 215030) Inv 300 (N.region r).arcs.length
    _
    (fun t e ht ⟨hwe, e41, e30, Ee, Be, me, fe⟩ => by
      obtain ⟨e', k, ex, hk, v41, B', m', f'⟩ := auto arcBody_exec (P := P) e
      exact ⟨e', k, ex, ⟨ex.wb_right, v41, by grind, Ee.keep f' m', B',
        by grind, fe.trans f'⟩, hk⟩) ⟨hw, h41, hE.aR, hE, hB, by omega, FrameM.refl _ _⟩ (Nat.zero_le _)
  exact ⟨d', k, ex, by omega, by rw [← pre_full]; omega, E', m', f'⟩

/-- One item of the copy. -/
theorem cpyBody_exec (e : Config) (hw : WordsBounded W e)
    (hK : Kst n li e) (h81 : e.nreg 215081 = S) (h82 : e.nreg 215082 = D)
    (h83 : e.nreg 215083 = u) (h84 : e.nreg 215084 = w) (h80 : e.nreg 215080 = i)
    (hSD : S + 2 < D) (hDW : D + 3 ≤ W) (hSW : S + u ≤ W) (hiW : i + 1 ≤ W) :
    runsEq P W cpyBody e 14 e', e'.nreg 215080 = i + 1 ∧
      e'.nreg 215081 = S + u - w ∧ e'.nreg 215082 = D + 3 ∧
      e'.nmem = wr3 e.nmem D (e.nmem S) (e.nmem (S + 1)) (e.nmem (S + 2)) ∧
      FrameM (fun q => decide (215080 ≤ q ∧ q ≤ 215082) || decide (215085 ≤ q ∧ q ≤ 215086)) e e' := by
  obtain ⟨e', k, ex, hk, h1, h2, h3, hm⟩ : runsEq P W cpyBody e 14 e',
    e'.nreg 215080 = i + 1 ∧ e'.nreg 215081 = S + u - w ∧ e'.nreg 215082 = D + 3 ∧
      e'.nmem = wr3 e.nmem D (e.nmem S) (e.nmem (S + 1)) (e.nmem (S + 2)) := by
    exec_block
    all_goals
      try (config_simp; (try simp only [h81, h82, h83, h84, h80, hK.one, hK.two, hK.three]); omega)
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> config_simp <;>
      simp only [h81, h82, h83, h84, h80, hK.one, hK.two, hK.three]
    grind [wr3]
  exact ⟨e', k, ex, hk, h1, h2, h3, hm, auto exec_frameM⟩

theorem take_add_one_getD (h : i < l.length) (x : HostItem) :
    l.take (i + 1) = l.take i ++ [l.getD i x] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
    auto List.getD_eq_getElem]

section
variable (d : Config) (hw : WordsBounded W d) (hK : Kst n li d)
include hw hK

set_option maxHeartbeats 1000000 in
/-- **The copy of the items** to the host layout (reversed when `li = false`). -/
theorem cpyLoop_exec
    (hI : ItemsAt d.nmem T xs)
    (h11 : d.nreg 215011 = xs.length) (h80 : d.nreg 215080 = 0)
    (h82 : d.nreg 215082 = T + 3 * xs.length + 1)
    (h81 : d.nreg 215081 = if li then T else T + 3 * xs.length - 3)
    (h83 : d.nreg 215083 = if li then 3 else 0) (h84 : d.nreg 215084 = if li then 0 else 3)
    (hW : T + 6 * xs.length + 4 ≤ W) :
    runs P W cpyLoop d (16 * xs.length + 2) d',
      ItemsAt d'.nmem (T + 3 * xs.length + 1) (if li then xs else xs.reverse) ∧
      d'.nreg 215082 = T + 6 * xs.length + 1 ∧
      sameBelow (T + 3 * xs.length + 1) d'.nmem d.nmem ∧ FrameM Bcp d d' := by
  set K := xs.length with hKdef
  set H := if li then xs else xs.reverse with hH
  have hHl : H.length = K := by grind
  have hHget : ∀ i, i < K → H.getD i (.run 0 0) =
      xs.getD (if li then i else K - 1 - i) (.run 0 0) := by grind
  let Inv : ℕ → Config → Prop := fun i e => WordsBounded W e ∧ e.nreg 215080 = i ∧
    e.nreg 215011 = K ∧ e.nreg 215082 = T + 3 * K + 1 + 3 * i ∧
    (i < K → e.nreg 215081 = T + 3 * (if li then i else K - 1 - i)) ∧
    e.nreg 215083 = (if li then 3 else 0) ∧ e.nreg 215084 = (if li then 0 else 3) ∧
    Kst n li e ∧ sameBelow (T + 3 * K + 1) e.nmem d.nmem ∧
    ItemsAt e.nmem (T + 3 * K + 1) (H.take i) ∧ FrameM Bcp d e
  obtain ⟨d', k, ex, ⟨w', -, -, v82, -, -, -, -, m', I', f'⟩, hk⟩ := auto DrvR.forLoop (P := P)
    (W := W) (ir := 215080) (nr := 215011) Inv 14 K
    _
    (fun i e hi ⟨hwe, e80, e11, e82, e81, e83, e84, Ke, me, Ie, fe⟩ => by
      set si := if li then i else K - 1 - i with hsi
      have hsiK : si < K := by grind
      obtain ⟨e', k, ex, hk, v80, v81, v82, vm, fe'⟩ := auto cpyBody_exec (P := P) e hwe Ke
        (e81 hi) e82 e83 e84 e80 _ _ (by split_ifs at e83 ⊢ <;> omega)
      refine ⟨e', k, ex, ⟨ex.wb_right, v80, by grind, by omega,
        fun hi' => ?_, by grind, by grind,
        auto Ke.frame, fun a ha => ?_, ?_, by grind⟩, by omega⟩
      · cases li <;> grind <;> omega
      · rwd [vm, wr3_lt, me a ha]
      · rw [auto take_add_one_getD _ (.run 0 0), vm]
        obtain ⟨a1⟩ := hI si hsiK
        have := Ie.snoc (H.getD i (.run 0 0))
        rw [show (H.take i).length = i by grind, ← show e.nmem (T + 3 * si) = encK (H.getD i (.run 0 0)) by
            grind, ← show e.nmem (T + 3 * si + 1) = encA (H.getD i (.run 0 0)) by
            grind, ← show e.nmem (T + 3 * si + 2) = encB (H.getD i (.run 0 0)) by
            grind] at this
        omega)
    (j := 0) ⟨hw, h80, h11, by omega, by grind,
      h83, h84, hK, by omega, by grind [ItemsAt],
      FrameM.refl _ _⟩ (Nat.zero_le _)
  refine ⟨d', k, ex, by omega, ?_, by rw [v82]; ring, m', f'⟩
  rw [show H.take K = H by rw [← hHl, List.take_length]] at I'
  exact I'

/-- **The end of the host**: the host handle after the buffer, the count word, the copy
arguments. -/
theorem finS_exec
    (h40 : d.nreg 215040 = T + 3 * K) (h11 : d.nreg 215011 = K) (h32 : d.nreg 215032 = T)
    (hW : T + 3 * K + 2 ≤ W) :
    runs P W finS d 9 d', d'.nreg 215010 = T + 3 * K ∧
      d'.nmem = upd d.nmem (T + 3 * K) K ∧ d'.nreg 215080 = 0 ∧
      d'.nreg 215082 = T + 3 * K + 1 ∧ d'.nreg 215081 = (if li then T else T + 3 * K - 3) ∧
      d'.nreg 215083 = (if li then 3 else 0) ∧ d'.nreg 215084 = (if li then 0 else 3) ∧
      FrameM (fun q => decide (q = 215010) || decide (215080 ≤ q ∧ q ≤ 215084)) d d' := by
  obtain ⟨d', k, ex, hk, v10, vm, v80, v82, v81, v83, v84⟩ : runs P W finS d 9 d',
    d'.nreg 215010 = T + 3 * K ∧
      d'.nmem = upd d.nmem (T + 3 * K) K ∧ d'.nreg 215080 = 0 ∧
      d'.nreg 215082 = T + 3 * K + 1 ∧ d'.nreg 215081 = (if li then T else T + 3 * K - 3) ∧
      d'.nreg 215083 = (if li then 3 else 0) ∧ d'.nreg 215084 = (if li then 0 else 3) := by
    refine spec_seq ?_
    exec_block
    all_goals try (config_simp; (try simp only [h40, hK.one]); omega)
    cases li with
    | true =>
      refine spec_ifLtN_true (by config_simp; rw [hK.zero, hK.li]; decide) ?_
      exec_block
      · omega
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> config_simp <;>
        simp only [h40, h11, h32, hK.one, hK.three, ↓reduceIte]
    | false =>
      refine spec_ifLtN_false (by config_simp; rw [hK.zero, hK.li]; decide) ?_
      exec_block
      · omega
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> config_simp <;>
        simp only [h40, h11, hK.one, hK.three, Bool.false_eq_true, ↓reduceIte]
  exact ⟨d', k, ex, hk, v10, vm, v80, v82, v81, v83, v84, auto exec_frameM⟩

end

/-- **The padding loop** runs exactly `3 (r215082 - r9999) + 2` steps. -/
theorem padLoopH_exec : ∀ (m : ℕ) (c : Config), WordsBounded W c → c.nreg 215020 = 1 →
    c.nreg 9999 ≤ c.nreg 215082 → c.nreg 215082 - c.nreg 9999 = m →
    Exec P W padLoopH c { c with nreg := upd c.nreg 9999 (c.nreg 215082) } (3 * m + 2)
  | 0, c, hw, _, hle, hd => by
    refine ((Exec.whileLtN_false (by omega) hw).cast_end ?_)
    rw [← show c.nreg 9999 = c.nreg 215082 by omega, upd_eq_self]
  | m + 1, c, hw, h20, hle, hd => by
    have e := Exec.addN (P := P) hw 9999 9999 215020 (by rw [h20]; have := hw.1 215082; omega)
    have h3 : (upd c.nreg 9999 (c.nreg 9999 + c.nreg 215020)) 9999 = c.nreg 9999 + 1 := by
      grind
    refine ((auto Exec.whileLtN_true _ (Exec.seq e (.skip e.wb_right)) (auto padLoopH_exec m _ e.wb_right)).cast
      (by ring)).cast_end ?_
    simp only [show (upd c.nreg 9999 (c.nreg 9999 + c.nreg 215020)) 215082 = c.nreg 215082 by grind, upd_upd_same]
