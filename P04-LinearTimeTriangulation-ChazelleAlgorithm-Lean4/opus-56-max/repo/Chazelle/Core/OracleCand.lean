module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleGraph
public import Chazelle.Core.Facts2

/-!
# Lemma 3.6 (WP-H), part 8: candidate arcs, scanned edges, the empty family

Three facts used by the query program.

* **Candidate arcs** (`candidate`): if the closed key interval of the arc at spine position `t`
  contains the key `κ`, and `j` is an answer of double identification for `κ` (`LocateSpec`: an
  arc containing `κ` in its interior, or, at a cut, starting or ending at `κ`), then `t` is `j`,
  its successor or its predecessor on the spine.  Built on `interior_unique`, `start_unique`,
  `end_start_adj` (the arc ending at a cut is followed by the arc starting there) and `end_unique`.
* **Scanned edges** (`mem_scan`): every point of the chain on (the closed point set of) an arc
  lies on a tour edge whose walk index is among `scanIdx p k`, `k ≤ scanLen p` (the walk edges
  from the one before the start edge to the one after the end edge).
* **The empty family** (`valid_of_graphOK'`): the book data is valid without assuming the family
  nonempty.
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)

namespace OracleQ

/-! ## Candidate arcs -/

section Cand

variable {A p q t j : ℕ} {κ : ℝ}

variable {M : Model} {Q : Polygon} {N : NF}

/-- The next spine position (cyclically). -/
def succP (A p : ℕ) : ℕ := if p + 1 < A then p + 1 else 0

/-- The previous spine position (cyclically). -/
def predP (A p : ℕ) : ℕ := if p = 0 then A - 1 else p - 1

attribute [grind =] succP predP

section
variable (hp : p < A)
include hp

theorem succP_lt : succP A p < A := by grind

theorem predP_lt : predP A p < A := by grind

theorem succP_inj (hq : q < A) (h : succP A p = succP A q) : p = q := by
  grind

end

variable (hN : M.IsNF Q N) (hGM : M.GoodModel) (hne : (N.F M Q).Nonempty)
include hN hGM hne

omit hGM hne in
theorem sk_mono (hpq : p ≤ q) (hq : q < N.arcs.length) : sk M Q N p ≤ sk M Q N q :=
  NFLoc.seq_sorted hN hpq hq

section
variable (hp : p < N.arcs.length)
include hp

omit hGM in
/-- The arc at a spine position is an arc of a nonempty family: its ends are distinct cuts. -/
theorem arc_facts :
    M.IsCut (N.F M Q) (sk M Q N p) ∧ M.IsCut (N.F M Q) (ek M Q N p) ∧ sk M Q N p ≠ ek M Q N p ∧
      (∀ x, sideInArc (sk M Q N p) (ek M Q N p) x → ¬ M.IsCut (N.F M Q) x) := by
  obtain ⟨reg, -, -, harc⟩ := isArc_sj hN hp
  obtain ⟨h1, h2, h3⟩ := WalkAx.arc_cuts hne harc
  exact ⟨h1, h2, h3, harc.2.2.2.2.2.1⟩

/-- **Distinct arcs have disjoint interiors.** -/
theorem interior_unique (hq : q < N.arcs.length)
    (h1 : sideInArc (sk M Q N p) (ek M Q N p) κ) (h2 : sideInArc (sk M Q N q) (ek M Q N q) κ) :
    p = q := by
  by_contra hpq
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · have a := auto interior_lt_start
    have b := start_lt_interior hN hGM hne hlt hq h1
    rcases auto last_interior with c | c <;> linarith
  · have a := auto interior_lt_start
    have b := start_lt_interior hN hGM hne hlt hp h2
    rcases auto last_interior with c | c <;> linarith

/-- **Distinct arcs have distinct starts.** -/
theorem start_unique (hq : q < N.arcs.length)
    (h : sk M Q N p = sk M Q N q) : p = q := by
  by_contra hpq
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · exact absurd h (auto starts_lt).ne
  · exact absurd h (auto starts_lt).ne'

/-- **The arc ending at a cut is followed by the arc starting there.** -/
theorem end_start_adj (hq : q < N.arcs.length)
    (h : ek M Q N p = sk M Q N q) : q = succP N.arcs.length p := by
  set A := N.arcs.length
  obtain ⟨-, -, hne'⟩ := arc_facts hN hne hp
  unfold succP
  split_ifs with hr
  · set_r
    -- the arc `p` does not wrap
    rcases eq_or_lt_of_le (show ek M Q N p ≤ sk M Q N r by
        grind [sideInArc]) with e | e
    · grind [start_unique]
    · exfalso
      rcases le_or_gt q p with hqp | hqp
      · have := auto sk_mono; grind [sideInArc]
      · have := sk_mono hN (show r ≤ q by omega) hq; linarith
  · rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · omega
    · have h0 : 0 < A := by omega
      have hcr := (auto arc_facts).1
      have hqp := sk_mono hN (show q ≤ p by omega) hp
      have h0q := sk_mono hN (Nat.zero_le q) hq
      grind [start_unique, sideInArc]

/-- **Distinct arcs have distinct ends** (every cut starts an arc, `arcCover`). -/
theorem end_unique (hq : q < N.arcs.length)
    (h : ek M Q N p = ek M Q N q) : p = q := by
  obtain ⟨-, hc, -⟩ := arc_facts hN hne hp
  obtain_U_2
  obtain ⟨r, hr⟩ := NFLoc.seq_surj hN hj
  have_hsr
  grind [end_start_adj, succP_inj]

end

/-- **Candidate arcs.**  If the key `κ` is in the closed arc at spine position `t`, and `j` is an
answer of double identification for `κ`, then `t` is `j`, its successor or its predecessor. -/
theorem candidate (ht : t < N.arcs.length) (hj : j < N.arcs.length)
    (hin : sideInArc (sk M Q N t) (ek M Q N t) κ ∨ κ = sk M Q N t ∨ κ = ek M Q N t)
    (hloc1 : ¬ M.IsCut (N.F M Q) κ → N.F M Q = ∅ ∨ sideInArc (sk M Q N j) (ek M Q N j) κ)
    (hloc2 : M.IsCut (N.F M Q) κ → sk M Q N j = κ ∨ ek M Q N j = κ) :
    t = j ∨ t = succP N.arcs.length j ∨ t = predP N.arcs.length j := by
  obtain ⟨hct, hcte, -, hfree⟩ := arc_facts hN hne ht
  rcases hin with h | h | h
  · grind [interior_unique, Model.IsCut]
  · grind [end_start_adj, start_unique]
  · rcases hloc2 (h ▸ hcte) with h' | h'
    · have := end_start_adj hN hGM hne ht hj (h.symm.trans h'.symm)
      grind
    grind [end_unique]

end Cand

/-! ## Scanned edges -/

section Scan

variable (C : Chain) (Q : Polygon) (N : NF)

/-- The number of walk edges scanned for the arc at spine position `p`, minus one: from the edge
before the start edge to the edge after the end edge (the whole walk for a wrapping arc). -/
noncomputable def scanLen (p : ℕ) : ℕ :=
  (if sk C.model Q N p < ek C.model Q N p
    then (N.arc (sj N p)).e.edge - (N.arc (sj N p)).s.edge
    else (N.arc (sj N p)).e.edge + C.model.W.n - (N.arc (sj N p)).s.edge) + 2

/-- The `k`-th scanned walk edge of the arc at spine position `p`. -/
def scanIdx (n : ℕ) (N : NF) (p k : ℕ) : ℕ := ((N.arc (sj N p)).s.edge + n - 1 + k) % n

/-- **The scanned points** of the arc at spine position `p`: the tour edges among the scanned
walk edges. -/
noncomputable def scanSet (p : ℕ) : Set Point :=
  {x | ∃ k, k ≤ scanLen C Q N p ∧ ∃ i, i < 2 * C.m ∧
    scanIdx C.model.W.n N p k = i + 6 ∧
    x ∈ Chazelle.segment (C.sideTour C.sideBeta i) (C.sideTour C.sideBeta (i + 1))}

theorem scanSet_subset (p : ℕ) : scanSet C Q N p ⊆ C.set := by
  rintro x ⟨k, -, i, hi, -, hx⟩
  unfold Chain.sideTour at hx
  rcases C.sideTour_step C.sideBeta i with h | h
  · refine ⟨_, (show C.sideIdx C.sideBeta i < C.m by
        grind [Chain.sideIdx]), ?_⟩
    rw [C.chainEdge_eq]
    grind
  · refine ⟨_, (show C.sideIdx C.sideBeta (i + 1) < C.m by
        grind [Chain.sideIdx]), ?_⟩
    rw [C.chainEdge_eq, h]
    obtain ⟨s, hs0, hs1, rfl⟩ := hx
    exact ⟨1 - s, by linarith, by linarith, by grind⟩

set_option hygiene false

local macro "refine_q_3" : tactic => `(tactic| (
    refine ⟨q' - se + 1, by omega, by omega, ?_⟩
    rw [show se + n - 1 + (q' - se + 1) = q' + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hq']))

/-- **The scanned edges cover the chain points of an arc**: a point of the chain on the closed
point set of the arc at spine position `p` (whose ends are proper positions) lies on a scanned
tour edge. -/
theorem mem_scan {p : ℕ}
    (hs : C.model.ProperPos Q Q.n (N.arc (sj N p)).s)
    (he : C.model.ProperPos Q Q.n (N.arc (sj N p)).e)
    (hse : (N.arc (sj N p)).s.edge < C.model.W.n)
    (hee : (N.arc (sj N p)).e.edge < C.model.W.n)
    {x : Point} (hxC : x ∈ C.set)
    (hx : x ∈ C.model.arcSet (sk C.model Q N p) (ek C.model Q N p)) :
    x ∈ scanSet C Q N p := by
  set n := C.model.W.n with hn
  have hn7 : n = 2 * C.m + 7 := walk_n C
  set se := (N.arc (sj N p)).s.edge
  set ee := (N.arc (sj N p)).e.edge
  set a := sk C.model Q N p with ha
  set b := ek C.model Q N p with hb
  have hak : a = se + C.model.param Q (N.arc (sj N p)).s := rfl
  have hbk : b = ee + C.model.param Q (N.arc (sj N p)).e := rfl
  obtain ⟨hs0, hs1, -⟩ := hs
  obtain ⟨he0, he1, -⟩ := he
  obtain ⟨q, t, hq, ht0, ht1, hkey, rfl⟩ := hx
  -- normalise to a parameter in `[0, 1)`
  obtain ⟨q', t', hq', ht0', ht1', hpt, hkey'⟩ : ∃ q' t', q' < n ∧ 0 ≤ t' ∧ t' < 1 ∧
      C.model.W.sidePt q' t' = Geometry.lerp (C.model.wa q) (C.model.wb q) t ∧
      q' + t' = q + t := by
    rcases eq_or_lt_of_le ht1 with h1 | h1
    · subst h1
      by_cases hlast : q + 1 < n
      · refine ⟨q + 1, 0, hlast, le_rfl, one_pos, ?_, by grind⟩
        rw [Chazelle.Chain.sidePt_zero, Geometry.lerp_one]
        show C.model.W.vtx (q + 1) = C.model.W.vtx ((q + 1) % n)
        rw [Nat.mod_eq_of_lt hlast]
      · exfalso
        rw [show Geometry.lerp (C.model.wa q) (C.model.wb q) 1 = C.slitTop by
            rw [Geometry.lerp_one]
            show (C.sideWalk C.sideBeta).vtx ((q + 1) % (C.sideWalk C.sideBeta).n) = C.slitTop
            rw [show (q + 1) % (C.sideWalk C.sideBeta).n = 0 by
                show (q + 1) % n = 0
                rw [show q + 1 = n by omega, Nat.mod_self], C.sideWalk_vtx_zero]] at hxC
        have := C.snd_le_top_of_mem_set hxC
        simp only [Chain.slitTop] at this
        linarith [C.top_snd_lt_radius]
    grind_wa
  rw [← hkey'] at hkey
  rw [← hpt] at hxC ⊢
  -- the edge `q'` is among the scanned ones, at index `k ≥ 1`
  have hq'R : q' ≤ q' + t' := by linarith
  have hfl : ∀ (e : ℕ) u (v : ℕ) w, 0 ≤ u → u < 1 → 0 ≤ w → w < 1 →
      (e : ℝ) + u ≤ v + w → e ≤ v := by
    intro e u v w hu hu1 hw hw1 h
    by_contra hc
    push Not at hc
    have : (v : ℝ) + 1 ≤ e := by exact_mod_cast hc
    linarith
  obtain ⟨k, hk1, hkl, hidx⟩ : ∃ k, 1 ≤ k ∧ k + 1 ≤ scanLen C Q N p ∧
      scanIdx n N p k = q' := by
    unfold scanLen scanIdx
    by_cases hab : a < b
    · rw [ite_eq_left hab]
      have hk' : a ≤ q' + t' ∧ q' + t' ≤ b := by
        unfold sideInArc at hkey
        grind
      have h1 := hfl se _ q' t' hs0 hs1 ht0' ht1' (hak ▸ hk'.1)
      have h2 := hfl q' t' ee _ ht0' ht1' he0 he1 (hbk ▸ hk'.2)
      refine_q_3
    · rw [ite_eq_right hab]
      have hk' : a ≤ q' + t' ∨ q' + t' ≤ b := by
        unfold sideInArc at hkey
        grind
      rcases hk' with h | h
      · have h1 := hfl se _ q' t' hs0 hs1 ht0' ht1' (hak ▸ h)
        refine_q_3
      · have h2 := hfl q' t' ee _ ht0' ht1' he0 he1 (hbk ▸ h)
        refine ⟨q' + n - se + 1, by omega, by omega, ?_⟩
        rw [show se + n - 1 + (q' + n - se + 1) = q' + n + n by omega, Nat.add_mod_right,
          Nat.add_mod_right, Nat.mod_eq_of_lt hq']
  -- the edge is a tour edge (or the closing vertex, the top)
  rw [hn7] at hq'
  rcases auto pos_on_chain C with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨k, by omega, q' - 6, by omega, by grind, ?_⟩
    have := auto C.sidePt_tour C.sideBeta (i := q' - 6) _ t'
    grind [Chain.model, segment]
  · subst h1; subst h2
    refine ⟨k - 1, by omega, 2 * C.m - 1, by have := C.one_le; omega, ?_, ?_⟩
    · unfold scanIdx at hidx ⊢
      rwd [show (se + n - 1 + (k - 1)) % n = (se + n - 1 + k + n - 1) % n by
          rw [show se + n - 1 + k + n - 1 = se + n - 1 + (k - 1) + n by omega, Nat.add_mod_right], Nat.add_sub_assoc, Nat.add_mod, hidx, hn7]
      have := C.one_le
      rwd [Nat.mod_eq_of_lt (show 2 * C.m + 7 - 1 < 2 * C.m + 7 by omega),
        show 2 * C.m + 6 + (2 * C.m + 7 - 1) = (2 * C.m - 1 + 6) + (2 * C.m + 7) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt]
    · show (C.sideWalk C.sideBeta).sidePt (2 * C.m + 6) 0 ∈ _
      rw [Chazelle.Chain.sidePt_zero, C.sideWalk_vtx_tour C.sideBeta le_rfl,
        show 2 * C.m - 1 + 1 = 2 * C.m by have := C.one_le; omega]
      exact Geometry.right_mem_segment _ _

end Scan

/-! ## The empty family -/

/-- With the empty family, a normal form has at most one arc. -/
theorem arcs_le_one_of_empty {M : Model} {Q : Polygon} {N : NF} (hN : M.IsNF Q N)
    (hGM : M.GoodModel) (hF : N.F M Q = ∅) : N.arcs.length ≤ 1 := by
  obtain_reg_3
  obtain ⟨-, hcard, -⟩ := regionTree M Q (N.F M Q) hGM hN.1
  rw [hF, Set.ncard_empty, zero_add] at hcard
  obtain ⟨U, hU⟩ := Set.ncard_eq_one.1 hcard
  by_contra hc
  push Not at hc
  have h0 := auto hA.1 0
  have h1 := auto hA.1 1
  have hk : ∀ j, j < N.arcs.length → M.key Q (N.arc j).s = 0 := by
    intro j hj
    rcases (hA.1 j hj).2.2.2.2.2.1 with ⟨hc, -⟩ | ⟨-, h, -⟩
    all_goals grind [Model.IsCut]
  have := auto hA.2.1 0 1 _ _ (hR.2.1 _ _ h0.1 h1.1 ((show reg (N.arc 0).reg = U by
        have := hR.1 _ h0.1; grind).trans (show reg (N.arc 1).reg = U by
        have := hR.1 _ h1.1; grind).symm))
  omega
