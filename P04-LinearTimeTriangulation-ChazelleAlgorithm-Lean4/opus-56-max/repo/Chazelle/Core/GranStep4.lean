module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranStep3

/-!
# WP-F, part 10: the removal preserves the invariant (counts, ring, worklist) — `Inv.remove`
-/

namespace Chazelle.Core.Gran

@[expose] public section

open Set
open Chazelle.Chain (sideInArc ChordSystem freeIn regionsIn TouchesIn)

variable {j : ℕ}

variable {E : Env} {st : St}

section Rm4

variable (hE : E.Good) (h : Inv E st) {c : ℕ} (hc : c ∈ st.L E)
include hE h hc

section
variable (μ : ℕ) (hj : j < E.A)
include hj

/-- **The counts after the removal.** -/
theorem cnt_rm :
    (st.remove c μ).cnt j = (st.remove c μ).cntOf E j := by
  have hne := h.nd_ne hE hc
  unfold St.cntOf
  rw [show ((Finset.range E.K).filter fun i => (st.remove c μ).live i = 1 ∧
      (st.remove c μ).nd0 i = j) =
      ((Finset.range E.K).filter fun i => st.live i = 1 ∧ st.nd0 i = j).erase c by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
      show (_ ∧ Function.update st.live c 0 i = 1 ∧ st.nd0 i = j) ↔ _
      grind, show ((Finset.range E.K).filter fun i => (st.remove c μ).live i = 1 ∧
      (st.remove c μ).nd1 i = j) =
      ((Finset.range E.K).filter fun i => st.live i = 1 ∧ st.nd1 i = j).erase c by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
      show (_ ∧ Function.update st.live c 0 i = 1 ∧ st.nd1 i = j) ↔ _
      grind]
  show Function.update (Function.update st.cnt (st.nd0 c) (st.cnt (st.nd0 c) - 1)) (st.nd1 c)
      (st.cnt (st.nd1 c) - 1) j = _
  have e := h.cnt j hj
  unfold St.cntOf at e
  have m0 : c ∈ ((Finset.range E.K).filter fun i => st.live i = 1 ∧ st.nd0 i = j) ↔
      st.nd0 c = j := by simp [hc.1, hc.2]
  have m1 : c ∈ ((Finset.range E.K).filter fun i => st.live i = 1 ∧ st.nd1 i = j) ↔
      st.nd1 c = j := by simp [hc.1, hc.2]
  by_cases h1 : j = st.nd1 c
  · subst h1
    rw [Function.update_self, Finset.card_erase_of_mem (m1.2 rfl),
      auto Finset.erase_eq_of_notMem, h.cnt _ hj]
    grind [St.cntOf]
  · rw [Function.update_of_ne h1]
    by_cases h0 : j = st.nd0 c
    · subst h0
      rw [Function.update_self, Finset.card_erase_of_mem (m0.2 rfl),
        auto Finset.erase_eq_of_notMem, h.cnt _ hj]
      grind [St.cntOf]
    · rw [Function.update_of_ne h0, auto Finset.erase_eq_of_notMem,
        auto Finset.erase_eq_of_notMem, e]

/-- The live positions after the removal. -/
theorem lv_rm :
    (st.remove c μ).Lv j ↔ st.Lv j ∧ st.dd c j = false := by
  unfold St.Lv
  show 0 < Function.update (Function.update st.cnt (st.nd0 c) (st.cnt (st.nd0 c) - 1))
      (st.nd1 c) (st.cnt (st.nd1 c) - 1) j ↔ _
  grind

end

/-- **The ring after the removal.** -/
theorem ring_rm (μ : ℕ) :
    RingOK (st.remove c μ).Lv E.A (st.remove c μ).nxt (st.remove c μ).prv := by
  have hne := h.nd_ne hE hc
  have hl := fun {j : ℕ} (hj : j < E.A) => lv_rm hE h hc μ hj
  by_cases hemp : ∀ j, j < E.A → ¬ (st.remove c μ).Lv j
  · exact ringOK_empty hemp _ _
  push Not at hemp
  obtain ⟨j₀, hj₀, hL₀⟩ := hemp
  -- two distinct surviving positions
  obtain ⟨hL₀', hd₀⟩ := (hl hj₀).1 hL₀
  have hcut₀ := (h.cut_sdiff_iff hE hc _).2 ⟨j₀, hj₀, hL₀', hd₀, rfl⟩
  obtain ⟨k₁, k₂, hk₁, hk₂, hk⟩ := hE.hM.two_cuts
    (sdiff_subset.trans (St.F_adm hE)) (by
      obtain ⟨d, hd, -⟩ := hcut₀
      exact ⟨d, hd⟩)
  obtain ⟨a, ha, haL, had, rfl⟩ := (h.cut_sdiff_iff hE hc _).1 hk₁
  obtain ⟨b, hb, hbL, hbd, rfl⟩ := (h.cut_sdiff_iff hE hc _).1 hk₂
  have hn1 := h.key_nd_cut hE hc (Or.inl rfl)
  have hn2 := h.key_nd_cut hE hc (Or.inr rfl)
  -- positions that die are not `a`, `b`
  set Lv1 : ℕ → Prop := fun j => st.Lv j ∧ (st.cnt (st.nd0 c) = 1 → j ≠ st.nd0 c)
  set r1 := if st.cnt (st.nd0 c) = 1 then St.unl (st.nxt, st.prv) (st.nd0 c)
    else (st.nxt, st.prv)
  have hR1 : RingOK Lv1 E.A r1.1 r1.2 := by
    by_cases d1 : st.cnt (st.nd0 c) = 1
    · have hd1 : st.dd c (st.nd0 c) = true := by grind
      rw [show r1 = St.unl (st.nxt, st.prv) (st.nd0 c) from ite_eq_left d1]
      refine (ringOK_unl (r := (st.nxt, st.prv)) h.ring hn1.1 hn1.2.1
        ⟨a, b, ha, hb, haL, hbL, by grind⟩).congr
        (fun j _ => ?_) (by omega) (by omega)
      exact ⟨fun h' => ⟨h'.1, h'.2 d1⟩, fun h' => ⟨h'.1, fun _ => h'.2⟩⟩
    · rw [show r1 = (st.nxt, st.prv) from ite_eq_right d1]
      exact h.ring.congr (by grind) ((by grind)) (by grind)
  -- the second unlink
  refine (show RingOK (fun j => Lv1 j ∧ (st.cnt (st.nd1 c) = 1 → j ≠ st.nd1 c)) E.A
      (st.ring2 c).1 (st.ring2 c).2 by
      rw [show (st.ring2 c) = if st.cnt (st.nd1 c) = 1 then St.unl r1 (st.nd1 c) else r1 from rfl]
      by_cases d2 : st.cnt (st.nd1 c) = 1
      · have hd2 : st.dd c (st.nd1 c) = true := by grind
        rw [ite_eq_left d2]
        refine (ringOK_unl hR1 hn2.1 (by grind)
          ⟨a, b, ha, hb, by grind⟩).congr
          (fun j _ => ?_) (by omega) (by omega)
        exact ⟨fun h' => ⟨h'.1, h'.2 d2⟩, fun h' => ⟨h'.1, fun _ => h'.2⟩⟩
      grind).congr (fun j hj => ?_) (fun _ _ _ => rfl) fun _ _ _ => rfl
  rw [hl hj]
  simp only [Lv1]
  constructor
  · rintro ⟨hL, hdd⟩
    refine ⟨⟨hL, fun d1 e => ?_⟩, fun d2 e => ?_⟩
    · rw [e, (h.dd_iff hE hc (Or.inl rfl)).2 d1] at hdd; exact Bool.noConfusion hdd
    · rw [e, (h.dd_iff hE hc (Or.inr rfl)).2 d2] at hdd; exact Bool.noConfusion hdd
  · rintro ⟨⟨hL, h1⟩, h2⟩
    refine ⟨hL, ?_⟩
    by_contra hdd
    simp only [Bool.not_eq_false] at hdd
    obtain ⟨hj', hcnt⟩ := auto h.dd_cases
    rcases hj' with e | e
    · exact h1 (e ▸ hcnt) e
    · exact h2 (e ▸ hcnt) e

end Rm4

/-- **The removal preserves the invariant.** -/
theorem Inv.remove (hE : E.Good) (h : Inv E st) (htop : 0 < st.top)
    (hc : st.cur ∈ st.L E)
    (hrem : Merge.Removable E.M.D E.M.weight E.γ (st.F E) (cs E.M E.Q E.N st.cur)) :
    Inv E (st.remove st.cur (st.mu E st.cur)) := by
  set c := st.cur with hcdef
  obtain_P
  obtain ⟨hlow, hw⟩ := (auto h.removable_iff).1 hrem
  have hmu : st.mu E c ≤ E.γ := by rw [auto h.mu_eq]; omega
  set μ := st.mu E c
  set st' := st.remove c μ
  have hnl : 1 ≤ st.nlive := by
    rw [h.nlive]; exact (Set.ncard_pos ((Set.finite_lt_nat E.K).subset fun i hi => hi.1)).2 ⟨c, hc⟩
  have hlen := auto newEx_le
  refine ⟨h.stat.congr rfl rfl rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- live bits
    intro i hi
    show Function.update st.live c 0 i ≤ 1
    by_cases hic : i = c
    · grind
    · rw [Function.update_of_ne hic]; exact h.live01 i hi
  · -- the number of live chords
    show st.nlive - 1 = (st'.L E).ncard
    rw [rm_L hE h hc μ, ncard_sdiff_singleton_of_mem hc, h.nlive]
  · -- degrees
    rw [rm_F hE h hc μ]
    intro Z hZ
    by_cases hZP : Z = P
    · subst hZP; rw [auto deg_P]; omega
    · rw [auto deg_other]
      exact h.degLe Z (auto other_ne).1
  · -- weights
    rw [rm_F hE h hc μ]
    intro Z hZ
    by_cases hZP : Z = P
    · grind
    · rw [auto weight_other']
      exact h.semi Z (auto other_ne).1
  · -- sides
    intro i hi
    rw [rm_L hE h hc μ] at hi
    exact auto sides_rm hE h hc hs hi.1 _ μ
  · -- classes
    intro x hx
    exact auto cls_rm
  · -- distinct classes
    intro x y hx hy he
    exact auto refInj_rm hE h hc hs μ
  · -- counts
    grind [cnt_rm]
  · -- ring
    grind [ring_rm]
  · -- worklist entries
    intro t ht
    show (if st.top - 1 ≤ t ∧ t < st.top - 1 + (st.newEx c).length then
      (st.newEx c).getD (t - (st.top - 1)) 0 else st.stk t) < E.K
    change t < st.top - 1 + (st.newEx c).length at ht
    split_ifs with h1
    · rw [List.getD_eq_getElem?_getD, auto List.getElem?_eq_getElem]
      exact ((mem_newEx hE h hc hs _).1 (auto List.getElem_mem)).1.1
    · exact auto h.stk t
  · -- the worklist bound
    show st.top - 1 + (st.newEx c).length + E.D * (st.nlive - 1) ≤ E.K + E.D * E.K
    have := h.topLe
    have e : E.D * st.nlive = E.D * (st.nlive - 1) + E.D := by
      rw [← Nat.mul_succ]; grind
    omega
  · -- the worklist property
    intro i hi hno
    rw [rm_L hE h hc μ] at hi
    have hic : i ≠ c := by grind
    have hnr := h.work i hi.1 (by
        intro t ht
        by_cases htt : t = st.top - 1
        · subst htt; exact fun e => hic e.symm
        · have := hno t (by show _ < st.top - 1 + (st.newEx c).length; omega)
          grind [St.remove])
    rw [rm_F hE h hc μ]
    intro hr
    apply hnr
    refine Merge.removable_of_removable_sdiff (auto hsys_F)
      (weightLocal hE.hM (St.F_adm hE) (St.F_finite hE)) subset_rfl
      (St.cs_mem_F hc) (by grind) (fun Z hZ hcZ hiZ => ?_) hr
    have hZ12 := (split_touches_iff hE.hM (St.F_adm hE) (St.F_finite hE)
      (St.cs_mem_F hc) hs hZ).1 hcZ
    apply (show i ∉ st.newEx c by
        intro hm
        obtain ⟨k, hk, hki⟩ := List.getElem_of_mem hm
        refine hno (st.top - 1 + k) (by show _ < st.top - 1 + (st.newEx c).length; omega) ?_
        show (if st.top - 1 ≤ st.top - 1 + k ∧ st.top - 1 + k < st.top - 1 + (st.newEx c).length
          then (st.newEx c).getD (st.top - 1 + k - (st.top - 1)) 0 else st.stk _) = i
        grind)
    rw [mem_newEx hE h hc hs]
    refine ⟨hi.1, hic, (touch_P hE h hc hs hi.1 hic).2 ?_⟩
    grind
