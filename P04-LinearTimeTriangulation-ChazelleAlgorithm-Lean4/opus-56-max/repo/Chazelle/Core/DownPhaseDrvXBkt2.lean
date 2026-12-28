module

public import Chazelle.Core.DownPhaseDrvXBkt

/-!
# Down phase, extraction (D6): buckets and arc tests by comparisons

For `N = buildNF I Q L E` in the setting `XHyp`:

* `arc_facts`: the arc records of `N` have proper end positions at vertex heights on walk edges
  `< n`, strictly increasing start keys, each ending where the next starts, and no arc start inside
  an arc;
* `OnArcP`, `onArc_iff`: the test `OnArcKey` by the comparisons `PosEq`, `PosLt`;
* `bkt_spec`: the bucket `keyBkt` of a position on arc `j` by the formula `bktF` on comparisons;
* `hlt_iff`: heights of the vertices of `Q` compare like the `(y, x)`-lexicographic order of the
  input `P`.
-/

namespace Chazelle.Core.DrvX

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)
open BuildNF (wposOf buildNF)
open DrvR (keyBkt OnArcKey ivB)

variable {A j u v : ℕ} {N : NF} {x : WPos}

/-- **The arc test by comparisons.** -/
def OnArcP (Q : Polygon) (li : Bool) (N : NF) (j : ℕ) (x : WPos) : Prop :=
  PosEq x (N.arc j).s ∨ PosEq x (N.arc j).e ∨
    ((PosLt Q li (N.arc j).s (N.arc j).e → PosLt Q li (N.arc j).s x ∧ PosLt Q li x (N.arc j).e) ∧
      (¬ PosLt Q li (N.arc j).s (N.arc j).e → PosLt Q li (N.arc j).s x ∨ PosLt Q li x (N.arc j).e))

/-- A position fit for comparisons: proper, at a vertex height, on a walk edge `< n`. -/
def GoodPos (Q : Polygon) (x : WPos) : Prop :=
  Q.interiorModel.ProperPos Q Q.n x ∧ 1 ≤ x.hgt ∧ x.edge < Q.n

theorem bktF_congr {a a' b b' c c' : Prop} [Decidable a] [Decidable a']
    [Decidable b] [Decidable b'] [Decidable c] [Decidable c'] (ha : a ↔ a') (hb : b ↔ b')
    (hc : c ↔ c') : bktF A j a b c = bktF A j a' b' c' := by
  grind

instance (x y : WPos) : Decidable (PosEq x y) := by unfold PosEq; infer_instance

section

variable {Q : Polygon} {li : Bool} (hli : li = true ↔ Q.LeftInside)
  (hdh : Q.DistinctHeights) (hn : 2 ≤ Q.n)
include hli hdh hn

/-- **The arc test by comparisons.** -/
theorem onArc_iff (hx : GoodPos Q x) (hs : GoodPos Q (N.arc j).s)
    (he : GoodPos Q (N.arc j).e) : OnArcKey Q N j x ↔ OnArcP Q li N j x := by
  unfold OnArcKey OnArcP
  rw [key_eq_iff hli hdh hn hx.1 hs.1 hx.2.1 hs.2.1 hx.2.2 hs.2.2,
    key_eq_iff hli hdh hn hx.1 he.1 hx.2.1 he.2.1 hx.2.2 he.2.2]
  apply or_congr_right; apply or_congr_right
  have h1 := key_lt_iff hli hdh hn hs.1 he.1 hs.2.1 he.2.1 hs.2.2
  have h2 := key_lt_iff hli hdh hn hs.1 hx.1 hs.2.1 hx.2.1 hs.2.2
  have h3 := key_lt_iff hli hdh hn hx.1 he.1 hx.2.1 he.2.1 hx.2.2
  grind [sideInArc]

open Classical in
/-- **The bucket by comparisons.** -/
theorem bkt_spec (hA : N.arcs.length = A)
    (hinc : ∀ j j', j < j' → j' < A →
      Q.interiorModel.key Q (N.arc j).s < Q.interiorModel.key Q (N.arc j').s)
    (hnext : ∀ j, j < A →
      Q.interiorModel.key Q (N.arc j).e = Q.interiorModel.key Q (N.arc ((j + 1) % A)).s)
    (hfree : ∀ j j', j < A → j' < A → ¬ sideInArc (Q.interiorModel.key Q (N.arc j).s)
      (Q.interiorModel.key Q (N.arc j).e) (Q.interiorModel.key Q (N.arc j').s))
 (hj : j < A) (hx : GoodPos Q x) (hs : GoodPos Q (N.arc j).s)
    (he : GoodPos Q (N.arc j).e) (hon : OnArcP Q li N j x) :
    keyBkt Q N x = bktF A j (PosEq x (N.arc j).s) (PosEq x (N.arc j).e)
      (PosLt Q li (N.arc j).s x) := by
  classical
  rw [keyBkt_eq hA hinc hnext hfree hj ((onArc_iff hli hdh hn hx hs he).2 hon)]
  exact bktF_congr (key_eq_iff hli hdh hn hx.1 hs.1 hx.2.1 hs.2.1 hx.2.2 hs.2.2)
    (key_eq_iff hli hdh hn hx.1 he.1 hx.2.1 he.2.1 hx.2.2 he.2.2)
    (key_lt_iff hli hdh hn hs.1 hx.1 hs.2.1 hx.2.1 hs.2.2)

end

/-! ## The arcs of the interior normal form -/

section

variable {P : Polygon} {li : Bool} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {reg : ℕ → Set Point}
  {r : ℕ} {C : Chain} {NR : NF}

namespace XHyp

variable (X : XHyp P li L E reg r C NR)
include X

theorem hE : E.length = 2 * L.length := by rw [X.hperm.length_eq, List.length_range]

/-- **The arcs of the interior normal form.** -/
theorem arc_facts :
    (∀ j, j < (buildNF P.sheared.interiorModel P.sheared L E).arcs.length →
      GoodPos P.sheared ((buildNF P.sheared.interiorModel P.sheared L E).arc j).s ∧
      GoodPos P.sheared ((buildNF P.sheared.interiorModel P.sheared L E).arc j).e) ∧
    (∀ j j', j < j' → j' < (buildNF P.sheared.interiorModel P.sheared L E).arcs.length →
      P.sheared.interiorModel.key P.sheared ((buildNF P.sheared.interiorModel P.sheared L E).arc j).s <
        P.sheared.interiorModel.key P.sheared ((buildNF P.sheared.interiorModel P.sheared L E).arc j').s) ∧
    (∀ j, j < (buildNF P.sheared.interiorModel P.sheared L E).arcs.length →
      P.sheared.interiorModel.key P.sheared ((buildNF P.sheared.interiorModel P.sheared L E).arc j).e =
        P.sheared.interiorModel.key P.sheared ((buildNF P.sheared.interiorModel P.sheared L E).arc
          ((j + 1) % (buildNF P.sheared.interiorModel P.sheared L E).arcs.length)).s) ∧
    (∀ j j', j < (buildNF P.sheared.interiorModel P.sheared L E).arcs.length →
      j' < (buildNF P.sheared.interiorModel P.sheared L E).arcs.length →
      ¬ sideInArc
        (P.sheared.interiorModel.key P.sheared ((buildNF P.sheared.interiorModel P.sheared L E).arc j).s)
        (P.sheared.interiorModel.key P.sheared ((buildNF P.sheared.interiorModel P.sheared L E).arc j).e)
        (P.sheared.interiorModel.key P.sheared
          ((buildNF P.sheared.interiorModel P.sheared L E).arc j').s)) := by
  set N := buildNF P.sheared.interiorModel P.sheared L E with hNdef
  have hN := X.hN
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hprop⟩ := hN
  have hWn : P.sheared.interiorModel.W.n = P.sheared.n := DownMath.walk_n _
  -- every arc is an arc of its region
  have harc : ∀ j, j < N.arcs.length → P.sheared.interiorModel.IsArc
      (N.F P.sheared.interiorModel P.sheared) (reg (N.arc j).reg)
      (P.sheared.interiorModel.key P.sheared (N.arc j).s)
      (P.sheared.interiorModel.key P.sheared (N.arc j).e) := fun j hj => (X.hregs.2.2.1.1 j hj).2
  -- the ends of the arcs are chord positions
  have hhgt : ∀ j, j < N.arcs.length → 1 ≤ (N.arc j).s.hgt ∧ 1 ≤ (N.arc j).e.hgt := by
    intro j hj
    obtain ⟨⟨i, -, hi⟩, ⟨i', -, hi'⟩⟩ := DownMath.arc_pos X.hQ X.hL X.hperm X.hsort X.hK hj
    grind [CRec.rpos, CRec.lpos]
  have hedge : ∀ x : WPos, P.sheared.interiorModel.ProperPos P.sheared P.sheared.n x →
      P.sheared.interiorModel.key P.sheared x < P.sheared.n → x.edge < P.sheared.n := by
    intro x hx hk
    have : (x.edge : ℝ) < P.sheared.n := by
      have := hx.1; unfold Model.key at hk; linarith
    exact_mod_cast this
  refine ⟨fun j hj => ?_, fun j j' hjj hj' => key_s_strict X.hK X.hsort X.hE hjj hj',
    fun j hj => key_e_next X.hK X.hsort X.hE hj, fun j j' hj hj' hin => ?_⟩
  all_goals grind [sideInArc, Model.IsArc, GoodPos]

end XHyp

end

/-! ## Heights by the lexicographic order of the input -/

/-- **Heights of the geometry polygon** compare like the `(y, x)` order of the input. -/
theorem hlt_iff {P : Polygon} (hG : P.GoodEnv) (hu : u < P.sheared.n) (hv : v < P.sheared.n) :
    (P.sheared.vtx u).2 < (P.sheared.vtx v).2 ↔ Mountain.ylexLT (P.vtx u) (P.vtx v) := by
  have hgood := goodShear_epsOf hG.2
  have hn : P.sheared.n = P.n := shear_n _ P
  rwd [hgood.2.2.1]
  show _ ↔ (P.sheared.vtx u).2 < (P.sheared.vtx v).2 ∨
    ((P.sheared.vtx u).2 = (P.sheared.vtx v).2 ∧ (P.sheared.vtx u).1 < (P.sheared.vtx v).1)
  constructor
  · grind
  · rintro (h | ⟨h, h'⟩)
    · omega
    · by_cases huv : u = v
      · grind
      · exact absurd h (hgood.2.1 u v hu hv huv)
