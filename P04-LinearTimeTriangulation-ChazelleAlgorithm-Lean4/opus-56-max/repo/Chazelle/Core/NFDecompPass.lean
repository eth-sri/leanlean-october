module

public import Chazelle.Auto
public import Chazelle.Core.NFDecompRooted

/-!
# Tree decomposition (WP-C), part 2: the size and top passes

The two array passes of one round of the decomposition, as functions mirroring the RAM loops,
with their characterisations:

* `p1` (reverse search order): accumulates subtree sizes into parents; after all `R` steps from
  the all-ones array, entry `u` is `sz rem u` (`p1_full`).
* `p2` (search order): the top of every region, and for every top the best cut candidate: a
  region `c` of its component maximising `min (sz c) (sz t - sz c)` (`p2_full`).
-/

namespace Chazelle.Core.Dec

@[expose] public section

open Relation Finset

/-! ## Pass 1: sizes -/

variable {v p r j u t c i : ℕ}

/-- Step `j` of the size pass: region `r = ord (R - 1 - j)`, if it is not a top, adds its size
into its parent's. -/
def p1 (R : ℕ) (ord prg pch rem : ℕ → ℕ) (s : ℕ → ℕ) (j : ℕ) : ℕ → ℕ :=
  if ord (R - 1 - j) ≠ 0 ∧ rem (pch (ord (R - 1 - j))) ≠ 1 then
    Function.update s (prg (ord (R - 1 - j))) (s (prg (ord (R - 1 - j))) + s (ord (R - 1 - j)))
  else s

/-- The all-ones array. -/
def ones : ℕ → ℕ := fun _ => 1

attribute [grind =] ones

section p1

variable {R K : ℕ} {up dn ord pos prg pch : ℕ → ℕ} (h : Rooted R K up dn ord pos prg pch)
include h

variable {rem : ℕ → ℕ}

open Classical in
/-- Splitting the children sum at one position of the search order. -/
theorem sum_kids_split (hr : r < R) (hpr : pos r = p) :
    ∑ c ∈ (kids R prg pch rem v).filter fun c => p ≤ pos c, sz R prg pch rem c =
      (if ChX R prg pch rem v r then sz R prg pch rem r else 0) +
        ∑ c ∈ (kids R prg pch rem v).filter fun c => p + 1 ≤ pos c, sz R prg pch rem c := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [Finset.sum_congr rfl (show ∀ c ∈ kids R prg pch rem v,
      (if p ≤ pos c then sz R prg pch rem c else 0) =
        (if c = r then sz R prg pch rem c else 0) +
          (if p + 1 ≤ pos c then sz R prg pch rem c else 0) by
      intro c hc
      rw [mem_kids] at hc
      by_cases hcr : c = r
      · grind
      · have hne : pos c ≠ p := fun e => hcr (h.pos_inj hc.1 hr (e.trans hpr.symm))
        grind), Finset.sum_add_distrib, Finset.sum_ite_eq']
  grind [kids]

/-- **The size pass**, partial: after `j` steps, entry `u` is `1` plus the sizes of its children
at search positions `≥ R - j`. -/
theorem p1_fold (hj : j ≤ R) (hu : u < R) :
    ((List.range j).foldl (p1 R ord prg pch rem) ones) u =
      1 + ∑ c ∈ (kids R prg pch rem u).filter fun c => R - j ≤ pos c, sz R prg pch rem c := by
  classical
  induction j generalizing u with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, ones, Nat.sub_zero]
    have : (kids R prg pch rem u).filter (fun c => R ≤ pos c) = ∅ := by
      ext c
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
      intro hc
      exact h.pos_lt c ((mem_kids).1 hc).1
    grind
  | succ j ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hp : R - 1 - j < R := by omega
    have hr := h.ord_lt _ hp
    have hpr : pos (ord (R - 1 - j)) = R - (j + 1) := by rw [h.pos_ord _ hp]; omega
    have ih' : ∀ v, v < R → ((List.range j).foldl (p1 R ord prg pch rem) ones) v =
        1 + ∑ c ∈ (kids R prg pch rem v).filter fun c => R - j ≤ pos c, sz R prg pch rem c :=
      by grind
    generalize (List.range j).foldl (p1 R ord prg pch rem) ones = s at ih' ⊢
    unfold p1
    generalize ord (R - 1 - j) = r at hr hpr ⊢
    have hsplit := fun v => sum_kids_split h (rem := rem) (v := v) hr hpr
    have hth : R - (j + 1) + 1 = R - j := by omega
    -- the size of `r` is final
    by_cases hc : r ≠ 0 ∧ rem (pch r) ≠ 1
    · rw [ite_eq_left hc]
      by_cases hu' : u = prg r
      · subst hu'
        rw [Function.update_self, show s r = sz R prg pch rem r by
            rw [ih' r hr, sz_rec h hr]
            congr 1
            apply Finset.sum_congr _ (by omega)
            ext c
            simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hc
            rw [mem_kids] at hc
            have := h.pos_prg c hc.1 hc.2.1
            rw [hc.2.2.1, hpr] at this
            omega, ih' _ hu, hsplit, ite_eq_left ⟨hr, hc.1, rfl, hc.2⟩, hth]
        ring
      · rw [Function.update_of_ne hu', ih' u hu, hsplit,
          ite_eq_right fun hh : ChX R prg pch rem u r => hu' hh.2.2.1.symm, hth, zero_add]
    · rw [ite_eq_right hc, ih' u hu, hsplit,
        ite_eq_right fun hh : ChX R prg pch rem u r => hc ⟨hh.2.1, hh.2.2.2⟩, hth, zero_add]

/-- **The size pass**: after all `R` steps, entry `u` is `sz rem u`. -/
theorem p1_full (hu : u < R) :
    ((List.range R).foldl (p1 R ord prg pch rem) ones) u = sz R prg pch rem u := by
  rw [auto p1_fold, sz_rec h hu, Nat.sub_self]
  congr 1
  apply Finset.sum_congr _ (by omega)
  grind

end p1

/-! ## Pass 2: tops and cut candidates -/

/-- The state of the top pass: tops, best candidates and their values. -/
structure T3 where
  /-- The top of each region. -/
  top : ℕ → ℕ
  /-- The best cut candidate of each top (the top itself if none). -/
  best : ℕ → ℕ
  /-- The value of the best candidate. -/
  bestv : ℕ → ℕ

/-- Step `i` of the top pass (region `r = ord i`, sizes `S`). -/
def p2 (ord prg pch rem S : ℕ → ℕ) (st : T3) (i : ℕ) : T3 :=
  if ord i = 0 ∨ rem (pch (ord i)) = 1 then
    ⟨Function.update st.top (ord i) (ord i), Function.update st.best (ord i) (ord i),
      Function.update st.bestv (ord i) 0⟩
  else if st.bestv (st.top (prg (ord i))) <
      min (S (ord i)) (S (st.top (prg (ord i))) - S (ord i)) then
    ⟨Function.update st.top (ord i) (st.top (prg (ord i))),
      Function.update st.best (st.top (prg (ord i))) (ord i),
      Function.update st.bestv (st.top (prg (ord i)))
        (min (S (ord i)) (S (st.top (prg (ord i))) - S (ord i)))⟩
  else ⟨Function.update st.top (ord i) (st.top (prg (ord i))), st.best, st.bestv⟩

/-- The value of a cut candidate `c` of the component of `t`. -/
noncomputable def cval (R : ℕ) (prg pch rem : ℕ → ℕ) (t c : ℕ) : ℕ :=
  min (sz R prg pch rem c) (sz R prg pch rem t - sz R prg pch rem c)

/-- The invariant of the top pass after `i` steps. -/
def P2Inv (R : ℕ) (pos prg pch rem : ℕ → ℕ) (i : ℕ) (st : T3) : Prop :=
  (∀ u, u < R → pos u < i → st.top u < R ∧ IsTop pch rem (st.top u) ∧
      AncX R prg pch rem (st.top u) u) ∧
  (∀ t, t < R → IsTop pch rem t → pos t < i →
    (∀ c, c < R → AncX R prg pch rem t c → c ≠ t → pos c < i →
        cval R prg pch rem t c ≤ st.bestv t) ∧
    ((st.best t = t ∧ st.bestv t = 0 ∧ ∀ c, c < R → AncX R prg pch rem t c → c ≠ t → i ≤ pos c) ∨
      (st.best t < R ∧ AncX R prg pch rem t (st.best t) ∧ st.best t ≠ t ∧ pos (st.best t) < i ∧
        st.bestv t = cval R prg pch rem t (st.best t))))

section p2

variable {R K : ℕ} {up dn ord pos prg pch : ℕ → ℕ} (h : Rooted R K up dn ord pos prg pch)
include h

variable {rem S : ℕ → ℕ}

/-- A proper member of a component has a positive value. -/
theorem cval_pos (hc : c < R) (htc : AncX R prg pch rem t c) (hne : c ≠ t) :
    1 ≤ cval R prg pch rem t c := by
  unfold cval
  have h1 := sz_pos h (rem := rem) hc
  have h2 := sz_lt h htc (Ne.symm hne) hc
  omega

set_option hygiene false

local macro "refine_c_3" : tactic => `(tactic| (
    refine ⟨fun c hc htc hct hpc => ?_, ?_⟩))

local macro "rcases_hB2" : tactic => `(tactic| (
    rcases hB2 with ⟨b1⟩ | ⟨b1⟩
    all_goals grind))

theorem p2_step (hi : i < R) (hS : ∀ u, u < R → S u = sz R prg pch rem u) {st : T3}
    (hI : P2Inv R pos prg pch rem i st) : P2Inv R pos prg pch rem (i + 1) (p2 ord prg pch rem S st i) := by
  obtain ⟨hA, hB⟩ := hI
  have hr := h.ord_lt i hi
  have hpr := h.pos_ord i hi
  unfold p2
  generalize ord i = r at hr hpr ⊢
  -- positions `< i + 1` are positions `< i` or `r`
  have hlt : ∀ u, u < R → pos u < i + 1 → pos u < i ∨ u = r := by
    intro u hu hpu
    by_cases e : pos u = i
    · exact Or.inr (h.pos_inj hu hr (e.trans hpr.symm))
    omega
  by_cases htop : r = 0 ∨ rem (pch r) = 1
  · rw [ite_eq_left htop]
    refine ⟨fun u hu hpu => ?_, fun t ht htt hpt => ?_⟩
    · rcases hlt u hu hpu with h1 | e
      · have hne : u ≠ r := by grind
        grind
      · subst e
        dsimp only
        rw [Function.update_self]
        exact ⟨hr, htop, ReflTransGen.refl⟩
    · rcases hlt t ht hpt with h1 | e
      · simp only [Function.update_of_ne (show t ≠ r by grind)]
        obtain ⟨hB1, hB2⟩ := auto hB t
        -- `r` is a top, so it is no proper member of the component of `t`
        have hnm : ∀ c, AncX R prg pch rem t c → c ≠ t → c ≠ r := by
          intro c hc hct e
          rw [e] at hc hct
          exact AncX.not_top hc (Ne.symm hct) htop
        refine_c_3
        · rcases hlt c hc hpc with h2 | h2
          · exact auto hB1 c
          · exact absurd h2 (hnm c htc hct)
        · rcases_hB2
      · subst e
        dsimp only
        rw [Function.update_self, Function.update_self]
        refine ⟨fun c hc htc hct hpc => ?_, Or.inl ⟨rfl, rfl, fun c hc htc hct => ?_⟩⟩
        · have := (auto AncX.pos_le).2.2 (Ne.symm hct)
          omega
        · have := (auto AncX.pos_le).2.2 (Ne.symm hct)
          omega
  · rw [ite_eq_right htop]
    have hrnt : ¬ IsTop pch rem r := htop
    simp only [not_or] at htop
    obtain ⟨htR, httop, htanc⟩ := hA (prg r) (h.prg_lt r hr htop.1) (by rw [← hpr]; exact h.pos_prg r hr htop.1)
    generalize st.top (prg r) = t at htR httop htanc ⊢
    have htr : AncX R prg pch rem t r := htanc.tail ⟨hr, htop.1, rfl, htop.2⟩
    have htne : t ≠ r := by
      grind
    have hpt : pos t < i := by
      have := (auto AncX.pos_le).2.2 htne
      omega
    rw [show min (S r) (S t - S r) = cval R prg pch rem t r by
        grind [cval]]
    -- the top of `r`
    have hA' : ∀ u, u < R → pos u < i + 1 → Function.update st.top r t u < R ∧
        IsTop pch rem (Function.update st.top r t u) ∧
          AncX R prg pch rem (Function.update st.top r t u) u := by
      intro u hu hpu
      rcases hlt u hu hpu with h1 | e
      · have hne : u ≠ r := by grind
        grind
      grind
    -- members of other components are unaffected
    have hother : ∀ t', t' < R → IsTop pch rem t' → t' ≠ t → ¬ AncX R prg pch rem t' r := by
      intro t' ht' htt' hne hanc
      exact hne (auto top_unique)
    have hvpos := cval_pos h hr htr (Ne.symm htne)
    by_cases hbig : st.bestv t < cval R prg pch rem t r
    · rw [ite_eq_left hbig]
      refine ⟨hA', fun t' ht' htt' hpt' => ?_⟩
      rcases hlt t' ht' hpt' with h1 | e2
      · obtain ⟨hB1, hB2⟩ := auto hB t'
        by_cases e : t' = t
        · subst e
          dsimp only
          grind
        · simp only [Function.update_of_ne e]
          refine_c_3
          · grind
          · rcases_hB2
      grind
    · rw [ite_eq_right hbig]
      unfold P2Inv
      dsimp only
      refine ⟨hA', fun t' ht' htt' hpt' => ?_⟩
      rcases hlt t' ht' hpt' with h1 | e2
      · obtain ⟨hB1, hB2⟩ := auto hB t'
        by_cases e : t' = t
        · refine_c_3
          · grind
          · rcases_hB2
        · refine_c_3
          · grind
          · rcases_hB2
      grind

theorem p2_fold (hi : i ≤ R) (hS : ∀ u, u < R → S u = sz R prg pch rem u) (st : T3) :
    P2Inv R pos prg pch rem i ((List.range i).foldl (p2 ord prg pch rem S) st) := by
  induction i with
  | zero =>
    grind [P2Inv]
  | succ i ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact auto p2_step

/-- **The top pass**: after all `R` steps, `top u` is the top of `u`, and for every top `t`,
either its component is `{t}` and `best t = t`, or `best t` is a proper member of the component
of maximal value. -/
theorem p2_full (hS : ∀ u, u < R → S u = sz R prg pch rem u) (st : T3) :
    let st' := (List.range R).foldl (p2 ord prg pch rem S) st
    (∀ u, u < R → st'.top u < R ∧ IsTop pch rem (st'.top u) ∧ AncX R prg pch rem (st'.top u) u) ∧
    (∀ t, t < R → IsTop pch rem t →
      (∀ c, c < R → AncX R prg pch rem t c → c ≠ t → cval R prg pch rem t c ≤ st'.bestv t) ∧
      ((st'.best t = t ∧ ∀ c, c < R → AncX R prg pch rem t c → c = t) ∨
        (st'.best t < R ∧ AncX R prg pch rem t (st'.best t) ∧ st'.best t ≠ t ∧
          st'.bestv t = cval R prg pch rem t (st'.best t)))) := by
  intro st'
  obtain ⟨hA, hB⟩ := p2_fold h le_rfl hS st
  refine ⟨fun u hu => hA u hu (h.pos_lt u hu), fun t ht htt => ?_⟩
  obtain ⟨hB1, hB2⟩ := hB t ht htt (h.pos_lt t ht)
  refine ⟨fun c hc htc hct => hB1 c hc htc hct (h.pos_lt c hc), ?_⟩
  rcases hB2 with ⟨b1, -, b3⟩ | ⟨b1, b2, b3, -, b5⟩
  · refine Or.inl ⟨b1, fun c hc htc => ?_⟩
    by_contra hct
    have := h.pos_lt c hc
    grind
  grind
