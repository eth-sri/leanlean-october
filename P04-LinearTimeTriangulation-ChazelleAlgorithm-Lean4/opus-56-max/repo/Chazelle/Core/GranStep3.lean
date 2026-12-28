module

public import Chazelle.Auto
public import Chazelle.Core.GranStep2

/-!
# WP-F, part 9: the removal preserves the invariant

`Inv.remove`: if the live chord `c` on top of the worklist is removable, then
`st.remove c (st.mu E c)` satisfies the invariant.  The pieces: the class of every referenced
class after the removal (`ref_cases`: the merged class `s0 c`, or an old class not touched by
`c`), the sides of the live chords (`rm_s0`, `rm_s1`: the chords of `s1 c` are relabelled), the
counts and the ring (`cnt_rm`, `ring_rm`), and the worklist (`work_rm`, via
`Merge.removable_of_removable_sdiff`).
-/

namespace Chazelle.Core.Gran

@[expose] public section

open Set
open Chazelle.Chain (sideInArc ChordSystem freeIn regionsIn TouchesIn)

variable {Lv : ℕ → Prop} {A d i x y : ℕ}

variable {E : Env} {st : St}

/-- A position whose predecessor and successor coincide sees only that other live position. -/
theorem only_live {nxt prv : ℕ → ℕ} (h : RingOK Lv A nxt prv)
    (hd : d < A) (hdL : Lv d) (he : prv d = nxt d) (hi : i < A) (hiL : Lv i)
    (hid : i ≠ d) : i = prv d := by
  have hp := h.pred hd hdL
  have hs := h.succ hd hdL
  rw [← he] at hs
  by_contra hip
  rcases cyc_cover (natCast_ne hp.2.2.1) (natCast_ne hip) with h1 | h1 | h1
  · exact auto hp.2.2.2 i
  · exact hid (by exact_mod_cast h1)
  · exact auto hs.2.2.2 i

/-- Unlinking a live position when two other live positions remain. -/
theorem ringOK_unl {r : (ℕ → ℕ) × (ℕ → ℕ)} (h : RingOK Lv A r.1 r.2)
 (hd : d < A) (hdL : Lv d)
    (h2 : ∃ a b, a < A ∧ b < A ∧ Lv a ∧ Lv b ∧ a ≠ d ∧ b ≠ d ∧ a ≠ b) :
    RingOK (fun j => Lv j ∧ j ≠ d) A (St.unl r d).1 (St.unl r d).2 := by
  exact ringOK_unlink h hd hdL (by grind [only_live])

section Rm3

variable (hE : E.Good) (h : Inv E st) {c : ℕ} (hc : c ∈ st.L E) {P : Set Point}
  (hs : Merge.IsSplit E.M.D (st.F E \ {cs E.M E.Q E.N c}) (cs E.M E.Q E.N c) P
    (st.cl E (st.s0 c)) (st.cl E (st.s1 c)))
include hE h hc hs

omit hE h hc hs in
/-- The relabelling of the first side. -/
theorem rm_s0 (hE : E.Good) (h : Inv E st) (hc : c ∈ st.L E)
    (_hs : Merge.IsSplit E.M.D (st.F E \ {cs E.M E.Q E.N c})
    (cs E.M E.Q E.N c) P (st.cl E (st.s0 c)) (st.cl E (st.s1 c))) (hi : i ∈ st.L E)
    (hic : i ≠ c) (μ : ℕ) :
    (st.remove c μ).s0 i = if st.s0 i = st.s1 c then st.s0 c else st.s0 i := by
  show (if i ∈ st.exl (st.s1 c) ∧ i ≠ c ∧ st.s0 i = st.s1 c then st.s0 c else st.s0 i) = _
  by_cases e : st.s0 i = st.s1 c
  · have hmem : i ∈ st.exl (st.s1 c) := by
      refine (exl_Y hE h hc i).2 ⟨hi, ?_⟩
      rw [← e]
      exact ((h.sides i hi).2.2.2 _ (St.cl_spec hE (h.sides i hi).1).1).2 (Or.inl rfl)
    grind
  grind

omit hE h hc hs in
/-- The relabelling of the second side. -/
theorem rm_s1 (hE : E.Good) (h : Inv E st) (hc : c ∈ st.L E)
    (_hs : Merge.IsSplit E.M.D (st.F E \ {cs E.M E.Q E.N c})
    (cs E.M E.Q E.N c) P (st.cl E (st.s0 c)) (st.cl E (st.s1 c))) (hi : i ∈ st.L E)
    (hic : i ≠ c) (μ : ℕ) :
    (st.remove c μ).s1 i = if st.s1 i = st.s1 c then st.s0 c else st.s1 i := by
  show (if i ∈ st.exl (st.s1 c) ∧ i ≠ c ∧ st.s1 i = st.s1 c then st.s0 c else st.s1 i) = _
  by_cases e : st.s1 i = st.s1 c
  · have hmem : i ∈ st.exl (st.s1 c) := by
      refine (exl_Y hE h hc i).2 ⟨hi, ?_⟩
      rw [← e]
      exact ((h.sides i hi).2.2.2 _ (St.cl_spec hE (h.sides i hi).2.1).1).2
        (Or.inr rfl)
    grind
  grind

/-- The class after the removal of an old class. -/
theorem rm_cl_g (hx : x < E.R) (μ : ℕ) :
    (st.remove c μ).cl E x = if st.cl E x = st.cl E (st.s0 c) ∨ st.cl E x = st.cl E (st.s1 c)
      then P else st.cl E x := by
  split_ifs with hxc
  · exact rm_cl_in hE h hc hs hx hxc μ
  · push Not at hxc
    exact rm_cl_out hE h hc hs hx hxc.1 hxc.2 μ

set_option hygiene false

local macro "split_ifs_e" : tactic => `(tactic| (
    split_ifs with e
    · rw [e, rm_cl_in hE h hc hs (h.sides c hc).1 (Or.inl rfl),
        rm_cl_in hE h hc hs (h.sides c hc).2.1 (Or.inr rfl)]
    grind))

section
variable (hi : i ∈ st.L E) (hic : i ≠ c) (μ : ℕ)
include hi hic

/-- The class of a relabelled side is the class of the old side. -/
theorem rm_cl_s0 :
    (st.remove c μ).cl E ((st.remove c μ).s0 i) = (st.remove c μ).cl E (st.s0 i) := by
  rw [rm_s0 hE h hc hs hi hic]
  split_ifs_e

theorem rm_cl_s1 :
    (st.remove c μ).cl E ((st.remove c μ).s1 i) = (st.remove c μ).cl E (st.s1 i) := by
  rw [rm_s1 hE h hc hs hi hic]
  split_ifs_e

end

omit hE h hc hs in
/-- The merged region is not an old region. -/
theorem g_eq_P_iff (_hE : E.Good) (_h : Inv E st) (hc : c ∈ st.L E)
    (hs : Merge.IsSplit E.M.D (st.F E \ {cs E.M E.Q E.N c}) (cs E.M E.Q E.N c) P (st.cl E (st.s0 c))
    (st.cl E (st.s1 c))) {W : Set Point} (hW : W ∈ E.M.regions (st.F E)) :
    (if W = st.cl E (st.s0 c) ∨ W = st.cl E (st.s1 c) then P else W) = P ↔
      W = st.cl E (st.s0 c) ∨ W = st.cl E (st.s1 c) := by
  split_ifs with hw
  · grind
  · rcases split_cases (St.cs_mem_F hc) hs hW with e | e | ⟨-, e⟩
    all_goals grind

/-- **The sides after the removal.** -/
theorem sides_rm (hi : i ∈ st.L E) (hic : i ≠ c) (μ : ℕ) :
    (st.remove c μ).s0 i < E.R ∧ (st.remove c μ).s1 i < E.R ∧
      (st.remove c μ).cl E ((st.remove c μ).s0 i) ≠ (st.remove c μ).cl E ((st.remove c μ).s1 i) ∧
      ∀ Z ∈ E.M.regions ((st.remove c μ).F E), (TouchesIn E.M.D (cs E.M E.Q E.N i) Z ↔
        Z = (st.remove c μ).cl E ((st.remove c μ).s0 i) ∨
          Z = (st.remove c μ).cl E ((st.remove c μ).s1 i)) := by
  obtain ⟨hs0, hs1, hne, htouch⟩ := h.sides i hi
  obtain ⟨hc0, hc1, -, htc⟩ := h.sides c hc
  have hW0 := (St.cl_spec (st := st) hE hs0).1
  have hW1 := (St.cl_spec (st := st) hE hs1).1
  rw [rm_cl_s0 hE h hc hs hi hic, rm_cl_s1 hE h hc hs hi hic, rm_cl_g hE h hc hs hs0,
    rm_cl_g hE h hc hs hs1, rm_F hE h hc]
  refine ⟨by grind [rm_s0],
    by grind [rm_s1], ?_, fun Z hZ => ?_⟩
  · intro he
    by_cases hP : (if st.cl E (st.s0 i) = st.cl E (st.s0 c) ∨ st.cl E (st.s0 i) = st.cl E (st.s1 c)
        then P else st.cl E (st.s0 i)) = P
    · have e0 := (g_eq_P_iff hE h hc hs hW0).1 hP
      have e1 := (g_eq_P_iff hE h hc hs hW1).1 (he ▸ hP)
      -- `i` touches both classes of `c`
      have t0 : TouchesIn E.M.D (cs E.M E.Q E.N i) (st.cl E (st.s0 i)) :=
        by grind
      have t1 : TouchesIn E.M.D (cs E.M E.Q E.N i) (st.cl E (st.s1 i)) :=
        by grind
      rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1
      · grind
      · rw [e0] at t0; rw [e1] at t1; exact not_both hE h hc hs hi hic t0 t1
      · rw [e0] at t0; rw [e1] at t1; exact not_both hE h hc hs hi hic t1 t0
      grind
    grind
  · by_cases hZP : Z = P
    · subst hZP
      rw [touch_P hE h hc hs hi hic, htouch _ (h.cl_mem hE hc).1, htouch _ (h.cl_mem hE hc).2,
        eq_comm (a := Z), eq_comm (a := Z), auto g_eq_P_iff, auto g_eq_P_iff]
      tauto
    · obtain ⟨hZS⟩ := other_ne hE h hc hs hZ hZP
      grind

/-- **The referenced classes after the removal**: the merged class `s0 c`, or an old class not
touched by `c`. -/
theorem ref_cases (μ : ℕ) (hx : (st.remove c μ).Ref E x) :
    x = st.s0 c ∨ (st.Ref E x ∧ x < E.R ∧ st.cl E x ≠ st.cl E (st.s0 c) ∧
      st.cl E x ≠ st.cl E (st.s1 c)) := by
  obtain ⟨i, hi, hx⟩ := hx
  rw [rm_L hE h hc] at hi
  have hiL := hi.1
  have key : ∀ w, st.Ref E w → w < E.R → x = w → w ≠ st.s1 c →
      x = st.s0 c ∨ (st.Ref E x ∧ x < E.R ∧ st.cl E x ≠ st.cl E (st.s0 c) ∧
        st.cl E x ≠ st.cl E (st.s1 c)) := by
    intro w hw hwR hxw hwY
    subst hxw
    by_cases hwX : x = st.s0 c
    · omega
    · exact Or.inr ⟨hw, hwR, fun e => hwX (h.refInj _ _ hw ⟨c, hc, Or.inl rfl⟩ e),
        fun e => hwY (h.refInj _ _ hw ⟨c, hc, Or.inr rfl⟩ e)⟩
  rcases hx with hx | hx
  · rw [rm_s0 hE h hc hs hiL (by grind)] at hx
    split_ifs at hx with e
    · omega
    · exact key _ ⟨i, hiL, Or.inl rfl⟩ (h.sides i hiL).1 hx e
  · rw [rm_s1 hE h hc hs hiL (by grind)] at hx
    split_ifs at hx with e
    · omega
    · exact key _ ⟨i, hiL, Or.inr rfl⟩ (h.sides i hiL).2.1 hx e

section
variable (hlow : st.deg (st.s0 c) < 3 ∨ st.deg (st.s1 c) < 3)
include hlow

/-- The new exit list has at most `D` entries. -/
theorem newEx_le :
    (st.newEx c).length ≤ E.D := by
  have l := auto newEx_length
  have dX := (h.cls _ ⟨c, hc, Or.inl rfl⟩).2.2.2.2
  have dY := (h.cls _ ⟨c, hc, Or.inr rfl⟩).2.2.2.2
  omega

/-- **The class data after the removal.** -/
theorem cls_rm
    (hx : (st.remove c (st.mu E c)).Ref E x) :
    (st.remove c (st.mu E c)).deg x =
        E.M.deg ((st.remove c (st.mu E c)).F E) ((st.remove c (st.mu E c)).cl E x) ∧
      (st.remove c (st.mu E c)).wt x =
        E.M.weight ((st.remove c (st.mu E c)).F E) ((st.remove c (st.mu E c)).cl E x) ∧
      ((st.remove c (st.mu E c)).exl x).Nodup ∧
      (∀ i, i ∈ (st.remove c (st.mu E c)).exl x ↔ i ∈ (st.remove c (st.mu E c)).L E ∧
        TouchesIn E.M.D (cs E.M E.Q E.N i) ((st.remove c (st.mu E c)).cl E x)) ∧
      (st.remove c (st.mu E c)).deg x ≤ E.D := by
  set μ := st.mu E c
  rw [rm_F hE h hc, rm_L hE h hc]
  rcases ref_cases hE h hc hs μ hx with rfl | ⟨hxR, hxlt, h1, h2⟩
  · have hdeg : (st.remove c μ).deg (st.s0 c) = (st.newEx c).length := by
      show Function.update st.deg (st.s0 c) _ (st.s0 c) = _
      grind
    rw [rm_cl_in hE h hc hs (h.sides c hc).1 (Or.inl rfl) μ, hdeg, show (st.remove c μ).exl (st.s0 c) = st.newEx c by
        refine exl_of_list _ _ hdeg fun t ht => ?_
        grind [St.remove]]
    refine ⟨(auto deg_P).symm, ?_, auto newEx_nodup, fun i => ?_,
      auto newEx_le⟩
    · show Function.update st.wt (st.s0 c) μ (st.s0 c) = _
      rw [Function.update_self]
      exact auto h.mu_eq
    · rw [mem_newEx hE h hc hs]
      grind
  · obtain ⟨hcx, hxP⟩ := auto cl_out
    have hdeg : (st.remove c μ).deg x = st.deg x := by
      show Function.update st.deg (st.s0 c) _ x = _
      grind
    obtain ⟨d1, w1, n1, m1, l1⟩ := h.cls x hxR
    rw [rm_cl_out hE h hc hs hxlt h1 h2 μ, hdeg, show (st.remove c μ).exl x = st.exl x by
        unfold St.exl
        rw [hdeg]
        congr 1
        funext t
        grind [St.remove]]
    refine ⟨by rw [auto deg_other]; omega, ?_, n1, fun i => ?_, l1⟩
    · show Function.update st.wt (st.s0 c) μ x = _
      rw [Function.update_of_ne (by grind), auto weight_other']
      omega
    · rw [m1]
      simp only [mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨hi, ht⟩
        refine ⟨⟨hi, fun e => ?_⟩, ht⟩
        subst e
        have := (split_touches_iff hE.hM (St.F_adm hE) (St.F_finite hE)
          (St.cs_mem_F hc) hs (St.cl_spec hE hxlt).1).1 ht
        grind
      grind

end

/-- **Referenced classes stay distinct.** -/
theorem refInj_rm (μ : ℕ) (hx : (st.remove c μ).Ref E x)
    (hy : (st.remove c μ).Ref E y)
    (he : (st.remove c μ).cl E x = (st.remove c μ).cl E y) : x = y := by
  have hP :=
    rm_cl_in hE h hc hs (h.sides c hc).1 (Or.inl rfl) μ
  rcases ref_cases hE h hc hs μ hx with rfl | ⟨hxR, hxlt, h1, h2⟩ <;>
    rcases ref_cases hE h hc hs μ hy with rfl | ⟨hyR, hylt, h1', h2'⟩
  · rfl
  · rw [hP, rm_cl_out hE h hc hs hylt h1' h2'] at he
    exact absurd he.symm (auto cl_out).2
  · rw [hP, rm_cl_out hE h hc hs hxlt h1 h2] at he
    exact absurd he (auto cl_out).2
  · rw [rm_cl_out hE h hc hs hxlt h1 h2, rm_cl_out hE h hc hs hylt h1' h2'] at he
    exact auto h.refInj
