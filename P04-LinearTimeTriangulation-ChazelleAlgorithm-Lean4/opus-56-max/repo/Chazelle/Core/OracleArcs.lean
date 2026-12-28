module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleFold
public import Chazelle.Core.NFLocateMath
public import Chazelle.Core.FactsArcs
public import Chazelle.Core.OracleBook

/-!
# Lemma 3.6 (WP-H), part 5: the arcs of a normal form on the spine

The graph handed to `ClusterSpec` is a two-page book (`OracleBook`) whose spine is the list of
arcs of the normal form in the order of the arc-sequence table (sorted by start key).  This file
proves the order facts behind the non-crossing of its two pages.

* `interleave_absurd`, `sideInArc_interleave`: a chord of the walk (a cyclic interval) cannot
  separate two interleaved pairs of keys.
* `mirror_noncross`: two pairs of keys of chain points (`OracleQ.mirror_sum`: the sums are
  congruent modulo `2 m`, or the pair is the slit pair `6, 2 m + 6`) do not interleave.
* `starts_lt`, `interior_lt_start`, `start_lt_interior`, `order4`: the interiors of the arcs
  follow the order of the table, except the last arc, which may wrap around the start of the
  walk.
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)

namespace OracleQ

/-! ## Interleaving keys -/

variable {a b x₁ x₂ x₃ x₄ k₁ k₂ k₃ k₄ κ κ₁ κ₂ κ₃ κ₄ t : ℝ} {L : List (ℕ × ℕ)}
  {p q p₁ p₂ p₃ p₄ pp : ℕ}

/-- **A chord of the walk cannot separate interleaved pairs of keys** (none of the keys at its
ends). -/
theorem sideInArc_interleave
    (hord : (x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < x₄) ∨ (x₄ < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃))
    (h13 : sideInArc a b x₁ ↔ sideInArc a b x₃) (h24 : sideInArc a b x₂ ↔ sideInArc a b x₄)
    (h12 : sideInArc a b x₁ ↔ ¬ sideInArc a b x₂) : False := by
  grind [sideInArc]

/-- **Pairs of keys of chain points do not interleave.**  Keys lie in `[lo, lo + L]`; each pair
has its sum congruent to `K` modulo `L`, or is the pair of the two ends `lo`, `lo + L`. -/
theorem mirror_noncross {L K lo : ℝ} (hL : 0 < L)
    (hr : ∀ k ∈ ({k₁, k₂, k₃, k₄} : Set ℝ), lo ≤ k ∧ k ≤ lo + L)
    (P13 : (∃ n : ℤ, k₁ + k₃ = K + L * n) ∨ (k₁ = lo ∧ k₃ = lo + L) ∨ (k₁ = lo + L ∧ k₃ = lo))
    (P24 : (∃ n : ℤ, k₂ + k₄ = K + L * n) ∨ (k₂ = lo ∧ k₄ = lo + L) ∨ (k₂ = lo + L ∧ k₄ = lo))
    (hord : (k₁ < k₂ ∧ k₂ < k₃ ∧ k₃ < k₄) ∨ (k₄ < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃)) : False := by
  have r1 := hr k₁ (by simp)
  have r2 := hr k₂ (by simp)
  have r3 := hr k₃ (by simp)
  have r4 := hr k₄ (by simp)
  rcases P13 with ⟨n, hn⟩ | ⟨e1⟩ | ⟨e1⟩
  · rcases P24 with ⟨n', hn'⟩ | ⟨e2, e4⟩ | ⟨e2, e4⟩
    · -- the two sums differ by a multiple of `L` strictly between `-L` and `L`, and not by `0`
      have key : ∀ z : ℤ, 0 < L * z → L * z < L → False := by
        intro z h1 h2
        have h5 : 0 < z := by exact_mod_cast (show (0 : ℝ) < z by
                                        by_contra hc; nlinarith)
        have h6 : z < 1 := by exact_mod_cast (show (z : ℝ) < 1 by
                                        by_contra hc; nlinarith)
        omega
      rcases hord with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · exact auto key (n' - n) _ (by push_cast; linarith)
      · exact auto key (n - n') _ (by push_cast; nlinarith [show (k₂ + k₄) - (k₁ + k₃) = L * (n' - n) by grind])
    · rcases hord with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> linarith
    · rcases hord with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> linarith
  all_goals grind

/-! ## The arcs of a normal form in the order of the table -/

section ArcOrder

variable {M : Model} {Q : Polygon} {N : NF}

/-- The arc at spine position `p`. -/
def sj (N : NF) (p : ℕ) : ℕ := N.seq.getD p 0

/-- The start key of the arc at spine position `p`. -/
noncomputable def sk (M : Model) (Q : Polygon) (N : NF) (p : ℕ) : ℝ :=
  M.key Q (N.arc (sj N p)).s

/-- The end key of the arc at spine position `p`. -/
noncomputable def ek (M : Model) (Q : Polygon) (N : NF) (p : ℕ) : ℝ :=
  M.key Q (N.arc (sj N p)).e

section
variable (hN : M.IsNF Q N)
include hN

/-- The arc at a spine position is an arc of the region it records. -/
theorem isArc_sj (hp : p < N.arcs.length) :
    ∃ reg, RegionCorr M Q N reg ∧ ArcsOK M Q N reg ∧
      M.IsArc (N.F M Q) (reg (N.arc (sj N p)).reg) (sk M Q N p) (ek M Q N p) := by
  obtain_reg_3
  exact ⟨reg, hR, hA, (hA.1 _ (NFLoc.seq_lt hN hp)).2⟩

/-- The table has no repetition. -/
theorem seq_nodup : N.seq.Nodup := by
  obtain ⟨-, -, -, hS⟩ := NFLoc.isNF_arcs hN
  exact hS.1.nodup_iff.2 List.nodup_range

theorem sj_inj (hp : p < N.arcs.length) (hq : q < N.arcs.length)
    (h : sj N p = sj N q) : p = q := by
  have hl := NFLoc.seq_length hN
  unfold sj at h
  grind [seq_nodup]

/-- **Start keys strictly increase along the table** (nonempty family). -/
theorem starts_lt (_hGM : M.GoodModel) (hne : (N.F M Q).Nonempty)
    (hpq : p < q) (hq : q < N.arcs.length) : sk M Q N p < sk M Q N q := by
  refine lt_of_le_of_ne (NFLoc.seq_sorted hN hpq.le hq) fun heq => ?_
  obtain ⟨reg, hR, hA, harc⟩ := isArc_sj hN (hpq.trans hq)
  have harc' : M.IsArc (N.F M Q) (reg (N.arc (sj N q)).reg) (sk M Q N q) (ek M Q N q) :=
    (hA.1 _ (NFLoc.seq_lt hN hq)).2
  set a := sk M Q N p
  set b := ek M Q N p
  set b' := ek M Q N q
  rw [← heq] at harc'
  obtain ⟨hca⟩ := WalkAx.arc_cuts hne harc
  obtain ⟨-, hcb'⟩ := WalkAx.arc_cuts hne harc'
  have hfree := harc.2.2.2.2.2.1
  have hfree' := harc'.2.2.2.2.2.1
  -- the two ends coincide
  rw [← show b = b' by
      grind [sideInArc]] at harc'
  -- a common position faced by both regions
  obtain ⟨pp, hpp, t, ht, hin, -, hfac⟩ := WalkAx.exists_pos_in_arc hne harc
  exact absurd (sj_inj hN (hpq.trans hq) hq (hA.2.1 _ _ (NFLoc.seq_lt hN (hpq.trans hq)) (NFLoc.seq_lt hN hq) (hR.2.1 _ _ (hA.1 _ (NFLoc.seq_lt hN (hpq.trans hq))).1
        (hA.1 _ (NFLoc.seq_lt hN hq)).1 (WalkAx.faces_unique (hR.1 _ (hA.1 _ (NFLoc.seq_lt hN (hpq.trans hq))).1) (hR.1 _ (hA.1 _ (NFLoc.seq_lt hN hq)).1) hfac (harc'.2.2.2.2.2.2 pp t hpp ht.1 ht.2 hin))) heq)) hpq.ne

end

set_option hygiene false

local macro "obtain_reg_6" : tactic => `(tactic| (
    obtain ⟨reg, -, -, harc⟩ := isArc_sj hN (hpq.trans hq)
    obtain ⟨reg', -, -, harc'⟩ := isArc_sj hN hq
    have hfree := harc.2.2.2.2.2.1
    have hcq := (WalkAx.arc_cuts hne harc').1
    grind [sideInArc, starts_lt]))

section
variable (hN : M.IsNF Q N) (hGM : M.GoodModel) (hne : (N.F M Q).Nonempty) (hpq : p < q)
  (hq : q < N.arcs.length)
include hN hGM hne hpq hq

/-- **The interior of an arc lies before the starts of later arcs.** -/
theorem interior_lt_start
    (hκ : sideInArc (sk M Q N p) (ek M Q N p) κ) : κ < sk M Q N q := by
  obtain_reg_6

/-- **The interior of an arc that is not the last lies after its start.** -/
theorem start_lt_interior
    (hκ : sideInArc (sk M Q N p) (ek M Q N p) κ) : sk M Q N p < κ := by
  obtain_reg_6

/-- **The last arc**: its interior lies after its start or before every start. -/
theorem last_interior
    (hκ : sideInArc (sk M Q N q) (ek M Q N q) κ) : sk M Q N q < κ ∨ κ < sk M Q N p := by
  obtain ⟨reg, -, -, harc⟩ := isArc_sj hN hq
  obtain ⟨reg', -, -, harc'⟩ := isArc_sj hN (hpq.trans hq)
  have hfree := harc.2.2.2.2.2.1
  have hcp := (WalkAx.arc_cuts hne harc').1
  grind [sideInArc]

end

/-- **Four arcs in the order of the table**: their interior keys are in cyclic order. -/
theorem order4 (hN : M.IsNF Q N) (hGM : M.GoodModel) (hne : (N.F M Q).Nonempty)
 (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄)
    (h4 : p₄ < N.arcs.length)
    (hκ₁ : sideInArc (sk M Q N p₁) (ek M Q N p₁) κ₁) (hκ₂ : sideInArc (sk M Q N p₂) (ek M Q N p₂) κ₂)
    (hκ₃ : sideInArc (sk M Q N p₃) (ek M Q N p₃) κ₃) (hκ₄ : sideInArc (sk M Q N p₄) (ek M Q N p₄) κ₄)
     :
    (κ₁ < κ₂ ∧ κ₂ < κ₃ ∧ κ₃ < κ₄) ∨ (κ₄ < κ₁ ∧ κ₁ < κ₂ ∧ κ₂ < κ₃) := by
  have a1 := start_lt_interior hN hGM hne h12 (by omega) hκ₁
  have b1 := interior_lt_start hN hGM hne h12 (by omega) hκ₁
  have a2 := start_lt_interior hN hGM hne h23 (by omega) hκ₂
  have b2 := interior_lt_start hN hGM hne h23 (by omega) hκ₂
  have a3 := start_lt_interior hN hGM hne h34 h4 hκ₃
  have b3 := interior_lt_start hN hGM hne h34 h4 hκ₃
  rcases last_interior hN hGM hne (h12.trans (h23.trans h34)) h4 hκ₄ with c | c
  · left; exact ⟨by linarith, by linarith, by linarith⟩
  · right; exact ⟨by linarith, by linarith, by linarith⟩

end ArcOrder

/-! ## The two pages do not cross -/

section Pages

variable {M : Model} {Q : Polygon} {N : NF}

/-- The region index of the arc at spine position `p`. -/
def _root_.Chazelle.Core.NF.rgi (N : NF) (p : ℕ) : ℕ := (N.arc (sj N p)).reg

/-- **An inner (star) chord**: two spine positions of arcs of the same region, the first being
the first arc of the region on the spine. -/
def StarOK (N : NF) (c : ℕ × ℕ) : Prop :=
  c.1 < c.2 ∧ c.2 < N.arcs.length ∧ N.rgi c.1 = N.rgi c.2 ∧
    ∀ q, q < N.arcs.length → N.rgi q = N.rgi c.1 → c.1 ≤ q

theorem key_lt_n {M : Model} (hpp : pp < M.W.n) (ht : t < 1) :
    pp + t < M.W.n := by
  have : (pp : ℝ) + 1 ≤ M.W.n := by exact_mod_cast hpp
  linarith

section
variable (hN : M.IsNF Q N) (hGM : M.GoodModel) (hne : (N.F M Q).Nonempty)
include hN hGM hne

/-- **The regions of the arcs do not interleave on the spine** (non-crossing partition, from the
cut structure: a chord separating two regions separates their keys). -/
theorem regions_noninterleave
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄)
    (h4 : p₄ < N.arcs.length) (hr13 : N.rgi p₁ = N.rgi p₃) (hr24 : N.rgi p₂ = N.rgi p₄) :
    N.rgi p₁ = N.rgi p₂ := by
  have hp1 : p₁ < N.arcs.length := by omega
  have hp2 : p₂ < N.arcs.length := by omega
  have hp3 : p₃ < N.arcs.length := by omega
  obtain_reg_3
  -- interior positions of the four arcs (facing the regions of the common witness `reg`)
  have pick : ∀ p, p < N.arcs.length → ∃ pp < M.W.n, ∃ t ∈ Ioo (0 : ℝ) 1,
      sideInArc (sk M Q N p) (ek M Q N p) (pp + t) ∧ ¬ M.IsCut (N.F M Q) (pp + t) ∧
        M.Faces pp t (reg (N.rgi p)) := by
    intro p hp
    have harc := (hA.1 _ (NFLoc.seq_lt hN hp)).2
    obtain ⟨pp, hpp, t, ht, h1, h2, h3⟩ := WalkAx.exists_pos_in_arc hne harc
    exact ⟨pp, hpp, t, ht, h1, h2, h3⟩
  obtain ⟨q₁, hq₁, t₁, ht₁, i₁, c₁, f₁⟩ := pick p₁ hp1
  obtain ⟨q₂, hq₂, t₂, ht₂, i₂, c₂, f₂⟩ := pick p₂ hp2
  obtain ⟨q₃, hq₃, t₃, ht₃, i₃, c₃, f₃⟩ := pick p₃ hp3
  obtain ⟨q₄, hq₄, t₄, ht₄, i₄, c₄, f₄⟩ := pick p₄ h4
  have hord := order4 hN hGM hne h12 h23 h34 h4 i₁ i₂ i₃ i₄
    
  by_contra hne12
  have hRg : ∀ p, p < N.arcs.length → reg (N.rgi p) ∈ M.regions (N.F M Q) := fun p hp =>
    hR.1 _ (hA.1 _ (NFLoc.seq_lt hN hp)).1
  have hlt : ∀ p, p < N.arcs.length → N.rgi p < N.nRegions := fun p hp =>
    (hA.1 _ (NFLoc.seq_lt hN hp)).1
  have hCS := (cutStructure M Q (N.F M Q) hGM hN.1).2.2
  -- the regions of the first two arcs differ
  have hdiff : reg (N.rgi p₁) ≠ reg (N.rgi p₂) := fun h =>
    hne12 (hR.2.1 _ _ (hlt p₁ hp1) (hlt p₂ hp2) h)
  have hsep := mt (hCS q₁ q₂ t₁ t₂ _ _ (hRg p₁ hp1) (hRg p₂ hp2) hq₁ hq₂ ht₁.1 ht₁.2 ht₂.1 ht₂.2
    c₁ c₂ f₁ f₂).2 hdiff
  push Not at hsep
  obtain ⟨c, hc, pa, pb, ta, tb, hAa, hAb, hpt, hiff⟩ := hsep
  have h13 := (hCS q₁ q₃ t₁ t₃ _ _ (hRg p₁ hp1) (hRg p₃ hp3) hq₁ hq₃ ht₁.1 ht₁.2 ht₃.1 ht₃.2
    c₁ c₃ f₁ f₃).1 (by grind) c hc
  have h24 := (hCS q₂ q₄ t₂ t₄ _ _ (hRg p₂ hp2) (hRg p₄ h4) hq₂ hq₄ ht₂.1 ht₂.2 ht₄.1 ht₄.2
    c₂ c₄ f₂ f₄).1 (by grind) c hc
  have e13 : sideInArc (pa + ta) (pb + tb) (q₁ + t₁) ↔ sideInArc (pa + ta) (pb + tb) (q₃ + t₃) := by
    by_contra h
    exact h13 ⟨pa, pb, ta, tb, hAa, hAb, hpt, by tauto⟩
  have e24 : sideInArc (pa + ta) (pb + tb) (q₂ + t₂) ↔ sideInArc (pa + ta) (pb + tb) (q₄ + t₄) := by
    by_contra h
    exact h24 ⟨pa, pb, ta, tb, hAa, hAb, hpt, by tauto⟩
  have hcutA : M.IsCut (N.F M Q) (pa + ta) := ⟨c, hc, pa, ta, hAa, rfl⟩
  have hcutB : M.IsCut (N.F M Q) (pb + tb) := ⟨c, hc, pb, tb, hAb, rfl⟩
  refine sideInArc_interleave (a := pa + ta) (b := pb + tb) hord e13 e24 hiff

/-- **The inner (star) page does not cross.** -/
theorem stars_nonCross
    (hL : ∀ c ∈ L, StarOK N c) : OracleBook.NonCross L := by
  intro c hc c' hc' ⟨h1, h2, h3⟩
  grind [StarOK, regions_noninterleave]

end

/-- **An outer (zipper) chord**: two spine positions whose arcs contain, in their interiors, keys
of two positions at the same point of the chain. -/
def ZipOK (C : Chain) (Q : Polygon) (N : NF) (c : ℕ × ℕ) : Prop :=
  c.1 < c.2 ∧ c.2 < N.arcs.length ∧
    ∃ p₁ p₂, ∃ t₁ t₂, p₁ < C.model.W.n ∧ p₂ < C.model.W.n ∧
      0 ≤ t₁ ∧ t₁ < 1 ∧ 0 ≤ t₂ ∧ t₂ < 1 ∧
      C.model.W.sidePt p₁ t₁ ∈ C.set ∧
      C.model.W.sidePt p₁ t₁ = C.model.W.sidePt p₂ t₂ ∧
      sideInArc (sk C.model Q N c.1) (ek C.model Q N c.1) (p₁ + t₁) ∧
      sideInArc (sk C.model Q N c.2) (ek C.model Q N c.2) (p₂ + t₂)

/-- The keys of positions at a point of the chain lie in `[6, 2 m + 6]`. -/
theorem key_range (C : Chain) (hp : p < 2 * C.m + 7) (ht : 0 ≤ t) (ht1 : t < 1)
    (hx : (C.sideWalk C.sideBeta).sidePt p t ∈ C.set) :
    6 ≤ p + t ∧ p + t ≤ 6 + 2 * C.m := by
  rcases auto pos_on_chain C with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have_a
  · subst h1; grind

/-- **The outer (zipper) page does not cross.** -/
theorem zips_nonCross (C : Chain) (hP : C.P.Simple) {Q : Polygon} {N : NF}
    (hN : C.model.IsNF Q N) (hne : (N.F C.model Q).Nonempty)
 (hL : ∀ c ∈ L, ZipOK C Q N c) : OracleBook.NonCross L := by
  intro c hc c' hc' ⟨h1, h2, h3⟩
  obtain ⟨hc12, hc2, pa, pb, ta, tb, hpa, hpb, hta, hta1, htb, htb1, hxa, hab, ia, ib⟩ := hL c hc
  obtain ⟨hc'12, hc'2, pc, pd, tc, td, hpc, hpd, htc, htc1, htd, htd1, hxc, hcd, ic, id⟩ :=
    hL c' hc'
  have hord := order4 hN (Or.inl (by grind)) hne h1 h2 h3 hc'2 ia ic ib id
    
  rw [walk_n C] at hpa hpb hpc hpd
  have ra := key_range C hpa hta hta1 hxa
  have rb := key_range C hpb htb htb1 (hab ▸ hxa)
  have rc := key_range C hpc htc htc1 hxc
  have rd := key_range C hpd htd htd1 (hcd ▸ hxc)
  have m1 := mirror_sum C hP hpa hpb hta hta1 htb htb1 hxa hab (by grind)
  have m2 := mirror_sum C hP hpc hpd htc htc1 htd htd1 hxc hcd (by grind)
  refine mirror_noncross (L := 2 * C.m) (K := 12 - 2 * C.sideS C.sideBeta) (lo := 6)
    (by grind) ?_ ?_ ?_ hord
  all_goals grind
