module

public import Chazelle.Core.GranAlgo
public import Chazelle.Programs.Tactics

namespace Chazelle.Core

namespace Gran

@[expose] public section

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

macro "dm_simp" : tactic =>
  `(tactic| simp (config := { failIfUnchanged := false }) only [Dm.oS0, Dm.oS1, Dm.oNd0, Dm.oNd1, Dm.oDeg, Dm.oWt, Dm.oExb, Dm.oEx,
    Dm.oCnt, Dm.oNxt, Dm.oPrv, Dm.oEg, Dm.oPz, Dm.oStk, Dm.cap, Dm.oTmp, Dm.oList,
    Dm.oEnd] at *)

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

theorem slot_lt {D x t R : ℕ} (hx : x < R) (ht : t < D) : D * x + t < R * D := by
  have : D * (x + 1) ≤ D * R := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_comm R D]; nlinarith

theorem slot_div {D x t : ℕ} (ht : t < D) : (D * x + t) / D = x := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]

theorem slot_mod {D x t : ℕ} (ht : t < D) : (D * x + t) % D = t := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

local macro "enc_upd" h:ident : tactic =>
  `(tactic| (
    constructor
    all_goals
      intros
      try (have := slot_lt (R := d.R) ‹_ < d.R› ‹_ < d.D›)
      first
      | (rw [Machine.upd_other _ _ _ (by dm_simp; omega)]
         first | exact Enc.live $h _ ‹_› | exact Enc.s0 $h _ ‹_› | exact Enc.s1 $h _ ‹_›
               | exact Enc.nd0 $h _ ‹_› | exact Enc.nd1 $h _ ‹_› | exact Enc.deg $h _ ‹_›
               | exact Enc.wt $h _ ‹_› | exact Enc.exb $h _ ‹_› | exact Enc.ex $h _ _ ‹_› ‹_›
               | exact Enc.cnt $h _ ‹_› | exact Enc.nxt $h _ ‹_› | exact Enc.prv $h _ ‹_›
               | exact Enc.eg $h _ ‹_› | exact Enc.pz $h _ ‹_› | exact Enc.stk $h _ ‹_›)
      | (simp [Function.update]; split_ifs with hq
         · subst hq; simp
         · rw [Machine.upd_other _ _ _ (by omega)]
           first | exact Enc.live $h _ ‹_› | exact Enc.s0 $h _ ‹_› | exact Enc.s1 $h _ ‹_›
                 | exact Enc.deg $h _ ‹_› | exact Enc.wt $h _ ‹_› | exact Enc.cnt $h _ ‹_›
                 | exact Enc.nxt $h _ ‹_› | exact Enc.prv $h _ ‹_› | exact Enc.stk $h _ ‹_›)))

theorem Enc.set_live (h : Enc m d st) {k : ℕ} (hk : k < d.K) (v : ℕ) :
    Enc (upd m (d.b0 + k) v) d { st with live := Function.update st.live k v } := by enc_upd h

theorem Enc.set_s0 (h : Enc m d st) {k : ℕ} (hk : k < d.K) (v : ℕ) :
    Enc (upd m (d.b0 + d.oS0 + k) v) d { st with s0 := Function.update st.s0 k v } := by enc_upd h

theorem Enc.set_s1 (h : Enc m d st) {k : ℕ} (hk : k < d.K) (v : ℕ) :
    Enc (upd m (d.b0 + d.oS1 + k) v) d { st with s1 := Function.update st.s1 k v } := by enc_upd h

theorem Enc.set_deg (h : Enc m d st) {k : ℕ} (hk : k < d.R) (v : ℕ) :
    Enc (upd m (d.b0 + d.oDeg + k) v) d { st with deg := Function.update st.deg k v } := by enc_upd h

theorem Enc.set_wt (h : Enc m d st) {k : ℕ} (hk : k < d.R) (v : ℕ) :
    Enc (upd m (d.b0 + d.oWt + k) v) d { st with wt := Function.update st.wt k v } := by enc_upd h

theorem Enc.set_cnt (h : Enc m d st) {k : ℕ} (hk : k < d.A) (v : ℕ) :
    Enc (upd m (d.b0 + d.oCnt + k) v) d { st with cnt := Function.update st.cnt k v } := by enc_upd h

theorem Enc.set_nxt (h : Enc m d st) {k : ℕ} (hk : k < d.A) (v : ℕ) :
    Enc (upd m (d.b0 + d.oNxt + k) v) d { st with nxt := Function.update st.nxt k v } := by enc_upd h

theorem Enc.set_prv (h : Enc m d st) {k : ℕ} (hk : k < d.A) (v : ℕ) :
    Enc (upd m (d.b0 + d.oPrv + k) v) d { st with prv := Function.update st.prv k v } := by enc_upd h

theorem Enc.set_stk (h : Enc m d st) {k : ℕ} (hk : k < d.cap) (v : ℕ) :
    Enc (upd m (d.b0 + d.oStk + k) v) d { st with stk := Function.update st.stk k v } := by enc_upd h

theorem Enc.set_ex (h : Enc m d st) {x₀ t₀ : ℕ} (hx₀ : x₀ < d.R) (ht₀ : t₀ < d.D) (v : ℕ) :
    Enc (upd m (d.b0 + d.oEx + d.D * x₀ + t₀) v) d
      { st with ex := fun x t => if x = x₀ ∧ t = t₀ then v else st.ex x t } := by
  have hs₀ := slot_lt (R := d.R) hx₀ ht₀
  constructor
  all_goals
    intros
    first
    | (rw [Machine.upd_other _ _ _ (by dm_simp; omega)]
       first | exact h.live _ ‹_› | exact h.s0 _ ‹_› | exact h.s1 _ ‹_›
             | exact h.nd0 _ ‹_› | exact h.nd1 _ ‹_› | exact h.deg _ ‹_›
             | exact h.wt _ ‹_› | exact h.exb _ ‹_› | exact h.cnt _ ‹_›
             | exact h.nxt _ ‹_› | exact h.prv _ ‹_› | exact h.eg _ ‹_›
             | exact h.pz _ ‹_› | exact h.stk _ ‹_›)
    | (rename_i x t hx ht; dsimp only; split_ifs with hq
       · obtain ⟨rfl, rfl⟩ := hq; simp
       · rw [Machine.upd_other _ _ _ fun he => hq ⟨by have := congrArg (· / d.D) (show d.D * x + t = d.D * x₀ + t₀ by omega); rwa [slot_div ht, slot_div ht₀] at this,
           by have := congrArg (· % d.D) (show d.D * x + t = d.D * x₀ + t₀ by omega); rwa [slot_mod ht, slot_mod ht₀] at this⟩]
         exact h.ex x t hx ht)

end

end Gran

end Chazelle.Core
