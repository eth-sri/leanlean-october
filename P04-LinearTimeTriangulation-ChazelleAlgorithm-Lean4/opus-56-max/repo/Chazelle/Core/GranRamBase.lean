module

public import Chazelle.Auto
public import Chazelle.Core.GranAlgo
public import Chazelle.Programs.Tactics

/-!
# WP-F, RAM part 1: the memory layout of the worklist state

The state `St` of the granularity procedure lives in one area of memory from the base `b0`
(the allocator at entry), with the dimensions `K` (chords), `A` (ring positions), `R` (regions,
the class ids) and `D` (the degree cap, the number of exit slots per class):

| offset | size | content |
|---|---|---|
| `0` | `K` | `live` |
| `oS0`, `oS1` | `K` each | `s0`, `s1` |
| `oNd0`, `oNd1` | `K` each | `nd0`, `nd1` |
| `oDeg`, `oWt` | `R` each | `deg`, `wt` |
| `oExb` | `R` | the absolute base `b0 + oEx + D x` of the exit slots of class `x` |
| `oEx` | `R D` | exit slots: `ex x t` at `oEx + D x + t` |
| `oCnt`, `oNxt`, `oPrv`, `oEg`, `oPz` | `A` each | ring data |
| `oStk` | `K + D K` | the worklist |
| `oTmp` | `D + 1` | scratch (not part of the state) |
| `oList` | `3 K` | the output chord list (not part of the state) |

`Enc m d st`: the memory `m` holds the state `st` in the layout `d` (one field per array); the
write lemmas `Enc.set_live`, … relate stores to updates of the fields.
-/

namespace Chazelle.Core.Gran

@[expose] public section

variable {D x t R k x₀ t₀ : ℕ}

/-- The dimensions and base of the layout. -/
structure Dm where
  K : ℕ
  A : ℕ
  R : ℕ
  D : ℕ
  b0 : ℕ

namespace Dm

variable (d : Dm)

def oS0 : ℕ := d.K
def oS1 : ℕ := 2 * d.K
def oNd0 : ℕ := 3 * d.K
def oNd1 : ℕ := 4 * d.K
def oDeg : ℕ := 5 * d.K
def oWt : ℕ := 5 * d.K + d.R
def oExb : ℕ := 5 * d.K + 2 * d.R
def oEx : ℕ := 5 * d.K + 3 * d.R
def oCnt : ℕ := d.oEx + d.R * d.D
def oNxt : ℕ := d.oCnt + d.A
def oPrv : ℕ := d.oNxt + d.A
def oEg : ℕ := d.oPrv + d.A
def oPz : ℕ := d.oEg + d.A
def oStk : ℕ := d.oPz + d.A
def cap : ℕ := d.K + d.D * d.K
def oTmp : ℕ := d.oStk + d.cap
def oList : ℕ := d.oTmp + d.D + 1
def oEnd : ℕ := d.oList + 3 * d.K

end Dm

/-- Unfold the layout offsets. -/
macro "dm_simp" : tactic =>
  `(tactic| simp (config := { failIfUnchanged := false }) only [Dm.oS0, Dm.oS1, Dm.oNd0, Dm.oNd1, Dm.oDeg, Dm.oWt, Dm.oExb, Dm.oEx,
    Dm.oCnt, Dm.oNxt, Dm.oPrv, Dm.oEg, Dm.oPz, Dm.oStk, Dm.cap, Dm.oTmp, Dm.oList,
    Dm.oEnd] at *)

/-- **The memory holds the state.** -/
structure Enc (m : ℕ → ℕ) (d : Dm) (st : St) : Prop where
  live : ∀ i, i < d.K → m (d.b0 + i) = st.live i
  s0 : ∀ i, i < d.K → m (d.b0 + d.oS0 + i) = st.s0 i
  s1 : ∀ i, i < d.K → m (d.b0 + d.oS1 + i) = st.s1 i
  nd0 : ∀ i, i < d.K → m (d.b0 + d.oNd0 + i) = st.nd0 i
  nd1 : ∀ i, i < d.K → m (d.b0 + d.oNd1 + i) = st.nd1 i
  deg : ∀ x, x < d.R → m (d.b0 + d.oDeg + x) = st.deg x
  wt : ∀ x, x < d.R → m (d.b0 + d.oWt + x) = st.wt x
  exb : ∀ x, x < d.R → m (d.b0 + d.oExb + x) = d.b0 + d.oEx + d.D * x
  ex : ∀ x t, x < d.R → t < d.D → m (d.b0 + d.oEx + d.D * x + t) = st.ex x t
  cnt : ∀ j, j < d.A → m (d.b0 + d.oCnt + j) = st.cnt j
  nxt : ∀ j, j < d.A → m (d.b0 + d.oNxt + j) = st.nxt j
  prv : ∀ j, j < d.A → m (d.b0 + d.oPrv + j) = st.prv j
  eg : ∀ j, j < d.A → m (d.b0 + d.oEg + j) = st.eg j
  pz : ∀ j, j < d.A → m (d.b0 + d.oPz + j) = st.pz j
  stk : ∀ t, t < d.cap → m (d.b0 + d.oStk + t) = st.stk t

variable {m : ℕ → ℕ} {d : Dm} {st : St}

/-! ## The slot arithmetic -/

theorem slot_lt (hx : x < R) (ht : t < D) : D * x + t < R * D := by
  have : D * (x + 1) ≤ D * R := auto Nat.mul_le_mul_left
  grind

theorem slot_div (ht : t < D) : (D * x + t) / D = x := by
  rwd [Nat.add_comm, Nat.add_mul_div_left, Nat.div_eq_of_lt ht, Nat.zero_add]

/-! ## Writing -/

set_option hygiene false

local macro "rw_upd_other_2" : tactic => `(tactic| (
    rw [Machine.upd_other _ _ _ (by dm_simp; omega)]))

local macro "refine_script_5" : tactic => `(tactic| (
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))

section
variable (h : Enc m d st)
include h

/-- Store into `live`. -/
theorem Enc.set_live (hk : k < d.K) (v : ℕ) :
    Enc (upd m (d.b0 + k) v) d { st with live := Function.update st.live k v } := by
  refine_script_5
  · grind [live]
  · grind [Dm.oS0, s0]
  · grind [Dm.oS1, s1]
  · grind [nd0, Dm.oNd0]
  · grind [Dm.oNd1, nd1]
  · grind [Dm.oDeg, deg]
  · grind [Dm.oWt, wt]
  · grind [Dm.oExb, exb]
  · grind [ex, Dm.oEx]
  · intro j hj
    rw_upd_other_2
    exact h.cnt j hj
  · intro j hj
    rw_upd_other_2
    exact h.nxt j hj
  · intro j hj
    rw_upd_other_2
    exact h.prv j hj
  · intro j hj
    rw_upd_other_2
    exact h.eg j hj
  · intro j hj
    rw_upd_other_2
    exact h.pz j hj
  · intro t ht
    rw_upd_other_2
    exact h.stk t ht

/-- Store into `s0`. -/
theorem Enc.set_s0 (hk : k < d.K) (v : ℕ) :
    Enc (upd m (d.b0 + d.oS0 + k) v) d { st with s0 := Function.update st.s0 k v } := by
  refine_script_5
  · grind [Dm.oS0, live]
  · grind [s0]
  · grind [Dm.oS0, Dm.oS1, s1]
  · grind [nd0, Dm.oNd0, Dm.oS0]
  · grind [Dm.oNd1, Dm.oS0, nd1]
  · grind [Dm.oS0, Dm.oDeg, deg]
  · grind [Dm.oS0, Dm.oWt, wt]
  · grind [Dm.oS0, Dm.oExb, exb]
  · grind [ex, Dm.oS0, Dm.oEx]
  · intro j hj
    rw_upd_other_2
    exact h.cnt j hj
  · intro j hj
    rw_upd_other_2
    exact h.nxt j hj
  · intro j hj
    rw_upd_other_2
    exact h.prv j hj
  · intro j hj
    rw_upd_other_2
    exact h.eg j hj
  · intro j hj
    rw_upd_other_2
    exact h.pz j hj
  · intro t ht
    rw_upd_other_2
    exact h.stk t ht

/-- Store into `s1`. -/
theorem Enc.set_s1 (hk : k < d.K) (v : ℕ) :
    Enc (upd m (d.b0 + d.oS1 + k) v) d { st with s1 := Function.update st.s1 k v } := by
  refine_script_5
  · grind [Dm.oS1, live]
  · grind [Dm.oS0, Dm.oS1, s0]
  · grind [s1]
  · grind [nd0, Dm.oNd0, Dm.oS1]
  · grind [Dm.oNd1, Dm.oS1, nd1]
  · grind [Dm.oS1, Dm.oDeg, deg]
  · grind [Dm.oS1, Dm.oWt, wt]
  · grind [Dm.oS1, Dm.oExb, exb]
  · grind [ex, Dm.oS1, Dm.oEx]
  · intro j hj
    rw_upd_other_2
    exact h.cnt j hj
  · intro j hj
    rw_upd_other_2
    exact h.nxt j hj
  · intro j hj
    rw_upd_other_2
    exact h.prv j hj
  · intro j hj
    rw_upd_other_2
    exact h.eg j hj
  · intro j hj
    rw_upd_other_2
    exact h.pz j hj
  · intro t ht
    rw_upd_other_2
    exact h.stk t ht

/-- Store into `deg`. -/
theorem Enc.set_deg (hk : k < d.R) (v : ℕ) :
    Enc (upd m (d.b0 + d.oDeg + k) v) d { st with deg := Function.update st.deg k v } := by
  refine_script_5
  · grind [Dm.oDeg, live]
  · grind [Dm.oS0, Dm.oDeg, s0]
  · grind [Dm.oS1, Dm.oDeg, s1]
  · grind [nd0, Dm.oNd0, Dm.oDeg]
  · grind [Dm.oNd1, Dm.oDeg, nd1]
  · grind [deg]
  · grind [Dm.oDeg, Dm.oWt, wt]
  · grind [Dm.oExb, Dm.oDeg, exb]
  · grind [ex, Dm.oDeg, Dm.oEx]
  · intro j hj
    rw_upd_other_2
    exact h.cnt j hj
  · intro j hj
    rw_upd_other_2
    exact h.nxt j hj
  · intro j hj
    rw_upd_other_2
    exact h.prv j hj
  · intro j hj
    rw_upd_other_2
    exact h.eg j hj
  · intro j hj
    rw_upd_other_2
    exact h.pz j hj
  · intro t ht
    rw_upd_other_2
    exact h.stk t ht

/-- Store into `wt`. -/
theorem Enc.set_wt (hk : k < d.R) (v : ℕ) :
    Enc (upd m (d.b0 + d.oWt + k) v) d { st with wt := Function.update st.wt k v } := by
  refine_script_5
  · grind [Dm.oWt, live]
  · grind [Dm.oS0, Dm.oWt, s0]
  · grind [Dm.oS1, s1, Dm.oWt]
  · grind [nd0, Dm.oNd0, Dm.oWt]
  · grind [Dm.oNd1, Dm.oWt, nd1]
  · grind [Dm.oDeg, Dm.oWt, deg]
  · grind [wt]
  · grind [Dm.oExb, Dm.oWt, exb]
  · grind [ex, Dm.oWt, Dm.oEx]
  · intro j hj
    rw_upd_other_2
    exact h.cnt j hj
  · intro j hj
    rw_upd_other_2
    exact h.nxt j hj
  · intro j hj
    rw_upd_other_2
    exact h.prv j hj
  · intro j hj
    rw_upd_other_2
    exact h.eg j hj
  · intro j hj
    rw_upd_other_2
    exact h.pz j hj
  · intro t ht
    rw_upd_other_2
    exact h.stk t ht

/-- Store into `cnt`. -/
theorem Enc.set_cnt (hk : k < d.A) (v : ℕ) :
    Enc (upd m (d.b0 + d.oCnt + k) v) d { st with cnt := Function.update st.cnt k v } := by
  refine_script_5
  · intro i hi
    rw_upd_other_2
    exact h.live i hi
  · intro i hi
    rw_upd_other_2
    exact h.s0 i hi
  · intro i hi
    rw_upd_other_2
    exact h.s1 i hi
  · intro i hi
    rw_upd_other_2
    exact h.nd0 i hi
  · intro i hi
    rw_upd_other_2
    exact h.nd1 i hi
  · intro x hx
    rw_upd_other_2
    exact h.deg x hx
  · intro x hx
    rw_upd_other_2
    exact h.wt x hx
  · grind [Dm.oExb, exb, Dm.oEx, Dm.oCnt]
  · intro x t hx ht
    have := slot_lt hx ht
    grind [ex, Dm.oCnt]
  · grind [cnt]
  · grind [nxt, Dm.oNxt]
  · intro j hj
    rw_upd_other_2
    exact h.prv j hj
  · intro j hj
    rw_upd_other_2
    exact h.eg j hj
  · intro j hj
    rw_upd_other_2
    exact h.pz j hj
  · intro t ht
    rw_upd_other_2
    exact h.stk t ht

/-- Store into `nxt`. -/
theorem Enc.set_nxt (hk : k < d.A) (v : ℕ) :
    Enc (upd m (d.b0 + d.oNxt + k) v) d { st with nxt := Function.update st.nxt k v } := by
  refine_script_5
  · intro i hi
    rw_upd_other_2
    exact h.live i hi
  · intro i hi
    rw_upd_other_2
    exact h.s0 i hi
  · intro i hi
    rw_upd_other_2
    exact h.s1 i hi
  · intro i hi
    rw_upd_other_2
    exact h.nd0 i hi
  · intro i hi
    rw_upd_other_2
    exact h.nd1 i hi
  · intro x hx
    rw_upd_other_2
    exact h.deg x hx
  · intro x hx
    rw_upd_other_2
    exact h.wt x hx
  · intro x hx
    rw_upd_other_2
    exact h.exb x hx
  · intro x t hx ht
    have := slot_lt hx ht
    rw_upd_other_2
    grind [ex]
  · grind [cnt, Dm.oNxt]
  · grind [nxt]
  · grind [prv, Dm.oPrv]
  · intro j hj
    rw_upd_other_2
    exact h.eg j hj
  · intro j hj
    rw_upd_other_2
    exact h.pz j hj
  · intro t ht
    rw_upd_other_2
    exact h.stk t ht

/-- Store into `prv`. -/
theorem Enc.set_prv (hk : k < d.A) (v : ℕ) :
    Enc (upd m (d.b0 + d.oPrv + k) v) d { st with prv := Function.update st.prv k v } := by
  refine_script_5
  · intro i hi
    rw_upd_other_2
    exact h.live i hi
  · intro i hi
    rw_upd_other_2
    exact h.s0 i hi
  · intro i hi
    rw_upd_other_2
    exact h.s1 i hi
  · intro i hi
    rw_upd_other_2
    exact h.nd0 i hi
  · intro i hi
    rw_upd_other_2
    exact h.nd1 i hi
  · intro x hx
    rw_upd_other_2
    exact h.deg x hx
  · intro x hx
    rw_upd_other_2
    exact h.wt x hx
  · intro x hx
    rw_upd_other_2
    exact h.exb x hx
  · intro x t hx ht
    have := slot_lt hx ht
    rw_upd_other_2
    grind [ex]
  · intro j hj
    rw_upd_other_2
    exact h.cnt j hj
  · grind [nxt, Dm.oPrv]
  · grind [prv]
  · grind [eg, Dm.oEg]
  · intro j hj
    rw_upd_other_2
    exact h.pz j hj
  · intro t ht
    rw_upd_other_2
    exact h.stk t ht

/-- Store into `stk`. -/
theorem Enc.set_stk (hk : k < d.cap) (v : ℕ) :
    Enc (upd m (d.b0 + d.oStk + k) v) d { st with stk := Function.update st.stk k v } := by
  refine_script_5
  · intro i hi
    rw_upd_other_2
    exact h.live i hi
  · intro i hi
    rw_upd_other_2
    exact h.s0 i hi
  · intro i hi
    rw_upd_other_2
    exact h.s1 i hi
  · intro i hi
    rw_upd_other_2
    exact h.nd0 i hi
  · intro i hi
    rw_upd_other_2
    exact h.nd1 i hi
  · intro x hx
    rw_upd_other_2
    exact h.deg x hx
  · intro x hx
    rw_upd_other_2
    exact h.wt x hx
  · intro x hx
    rw_upd_other_2
    exact h.exb x hx
  · intro x t hx ht
    have := slot_lt hx ht
    rw_upd_other_2
    grind [ex]
  all_goals grind [Dm.oPz, cnt, stk, nxt, eg, Dm.oStk, prv, Dm.oNxt, Dm.oPrv, Dm.oEg, pz]

/-- Store into an exit slot. -/
theorem Enc.set_ex (hx₀ : x₀ < d.R) (ht₀ : t₀ < d.D) (v : ℕ) :
    Enc (upd m (d.b0 + d.oEx + d.D * x₀ + t₀) v) d
      { st with ex := fun x t => if x = x₀ ∧ t = t₀ then v else st.ex x t } := by
  have hs₀ := slot_lt hx₀ ht₀
  refine_script_5
  · grind [Dm.oEx, live]
  · grind [Dm.oS0, s0, Dm.oEx]
  · grind [Dm.oS1, s1, Dm.oEx]
  · grind [nd0, Dm.oNd0, Dm.oEx]
  · grind [Dm.oNd1, nd1, Dm.oEx]
  · grind [Dm.oDeg, Dm.oEx, deg]
  · grind [Dm.oWt, wt, Dm.oEx]
  · grind [Dm.oExb, exb, Dm.oEx]
  · grind [slot_div, ex]
  · grind [cnt, Dm.oCnt]
  · intro j hj
    rw_upd_other_2
    exact h.nxt j hj
  · intro j hj
    rw_upd_other_2
    exact h.prv j hj
  · intro j hj
    rw_upd_other_2
    exact h.eg j hj
  · intro j hj
    rw_upd_other_2
    exact h.pz j hj
  · intro t ht
    rw_upd_other_2
    exact h.stk t ht
