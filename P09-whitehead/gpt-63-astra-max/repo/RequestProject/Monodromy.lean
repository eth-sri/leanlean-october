module

public import RequestProject.Spines

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open scoped Classical

namespace FiniteChains.Comb.OrdCocycle

variable {P : Type u} [Preorder P] {G : Type v} [Group G] {Ω : Type w} [MulAction G Ω]
  (c : OrdCocycle P G) (s : P → Ω)

/-! Extending a flat boundary section across the actual triangulated collar. -/

theorem flat_edge_trans {a b d : P} (hab : a ≤ b) (hbd : b ≤ d)
    (h₁ : c.val a b • s b = s a) (h₂ : c.val b d • s d = s b) :
    c.val a d • s d = s a := by
  rw [← c.comp hab hbd, mul_smul, h₂, h₁]

theorem flat_edge_of_top {a b d : P} (hab : a ≤ b) (hbd : b ≤ d)
    (h₁ : c.val a d • s d = s a) (h₂ : c.val b d • s d = s b) :
    c.val a b • s b = s a := by
  rw [← h₂, ← mul_smul, c.comp hab hbd, h₁]

theorem flat_edge_of_bottom {a b d : P} (hab : a ≤ b) (hbd : b ≤ d)
    (h₁ : c.val a b • s b = s a) (h₂ : c.val a d • s d = s a) :
    c.val b d • s d = s b := by
  calc
    c.val b d • s d = (c.val a b)⁻¹ • (c.val a d • s d) := by
      rw [← c.comp hab hbd, mul_smul, inv_smul_smul]
    _ = (c.val a b)⁻¹ • s a := by simp_all
    _ = s b := by rw [← h₁, inv_smul_smul]

end FiniteChains.Comb.OrdCocycle

namespace FiniteChains.Davis.SurfaceSection

open RACG Mirror Comb Cell
variable {κ ι : Type u} {M : ℕ} [NeZero M] {vc : Fin M → κ} {ec : Fin M → ι} (hc : Compat vc ec)
  {G : Type v} [Group G] {Ω : Type w} [MulAction G Ω] (c : OrdCocycle (SCell vc ec hc) G)
  (rv : κ → Ω) (re : ι → Ω)

def collarValue p :=
  c.val (cW hc p) (cD hc p) • ((c.val (cV hc p) (cD hc p))⁻¹ • rv (vc p))

/-- Values on all actual surface cells. The centre is chosen after proving
that the collar data propagate consistently through the fan. -/
def surfaceSection (centre : Ω) : SCell vc ec hc → Ω
  | .vtx v => rv v
  | .bed e => re e
  | .cvx p => collarValue hc c rv p
  | .ced p => (c.val (cW hc p) (cF hc p))⁻¹ • collarValue hc c rv p
  | .dia p => (c.val (cV hc p) (cD hc p))⁻¹ • rv (vc p)
  | .gdi p => (c.val (cV hc p) (cG hc p))⁻¹ • rv (vc p)
  | .tr1 p => (c.val (cE hc p) (cT1 hc p))⁻¹ • re (ec p)
  | .tr2 p => (c.val (cV hc p) (cT2 hc p))⁻¹ • rv (vc p)
  | .ctr => centre
  | .rad p => (c.val (cC hc) (cR hc p))⁻¹ • centre
  | .inn p => (c.val (cC hc) (cI hc p))⁻¹ • centre

section
variable (k : Ω)
local notation "s" => surfaceSection hc c rv re k

theorem v_d p : c.val (cV hc p) (cD hc p) • s (cD hc p) = s (cV hc p) := smul_inv_smul ..

theorem w_d p : c.val (cW hc p) (cD hc p) • s (cD hc p) = s (cW hc p) := rfl

theorem v_g p : c.val (cV hc p) (cG hc p) • s (cG hc p) = s (cV hc p) := smul_inv_smul ..

theorem w_f p : c.val (cW hc p) (cF hc p) • s (cF hc p) = s (cW hc p) := smul_inv_smul ..

theorem e_t1 p : c.val (cE hc p) (cT1 hc p) • s (cT1 hc p) = s (cE hc p) := smul_inv_smul ..

theorem v_t2 p : c.val (cV hc p) (cT2 hc p) • s (cT2 hc p) = s (cV hc p) := smul_inv_smul ..

variable (hb : ∀ p : Fin M,
  c.val (cV hc p) (cE hc p) • re (ec p) = rv (vc p) ∧
  c.val (cV hc (p + 1)) (cE hc p) • re (ec p) = rv (vc (p + 1)))

section

include hb

theorem v_t1 p : c.val (cV hc p) (cT1 hc p) • s (cT1 hc p) = s (cV hc p) :=
  c.flat_edge_trans s (cV_le_cE hc p) (cE_le_cT1 hc p)
    (hb p).1 (e_t1 hc c rv re k p)

theorem v1_t1 p :
    c.val (cV hc (p + 1)) (cT1 hc p) • s (cT1 hc p) = s (cV hc (p + 1)) :=
  c.flat_edge_trans s (cV1_le_cE hc p) (cE_le_cT1 hc p)
    (hb p).2 (e_t1 hc c rv re k p)

theorem d1_t1 p :
    c.val (cD hc (p + 1)) (cT1 hc p) • s (cT1 hc p) = s (cD hc (p + 1)) :=
  c.flat_edge_of_bottom s (cV_le_cD hc (p + 1)) (cD1_le_cT1 hc p)
    (v_d hc c rv re k (p + 1)) (v1_t1 hc c rv re k hb p)

theorem w1_t1 p :
    c.val (cW hc (p + 1)) (cT1 hc p) • s (cT1 hc p) = s (cW hc (p + 1)) :=
  c.flat_edge_trans s (cW_le_cD hc (p + 1)) (cD1_le_cT1 hc p)
    (w_d hc c rv re k (p + 1)) (d1_t1 hc c rv re k hb p)

theorem g_t1 p : c.val (cG hc p) (cT1 hc p) • s (cT1 hc p) = s (cG hc p) :=
  c.flat_edge_of_bottom s (cV_le_cG hc p) (cG_le_cT1 hc p)
    (v_g hc c rv re k p) (v_t1 hc c rv re k hb p)

theorem w1_g p :
    c.val (cW hc (p + 1)) (cG hc p) • s (cG hc p) = s (cW hc (p + 1)) :=
  c.flat_edge_of_top s (cW1_le_cG hc p) (cG_le_cT1 hc p)
    (w1_t1 hc c rv re k hb p) (g_t1 hc c rv re k hb p)

end

theorem d_t2 p : c.val (cD hc p) (cT2 hc p) • s (cT2 hc p) = s (cD hc p) :=
  c.flat_edge_of_bottom s (cV_le_cD hc p) (cD_le_cT2 hc p)
    (v_d hc c rv re k p) (v_t2 hc c rv re k p)

theorem w_t2 p : c.val (cW hc p) (cT2 hc p) • s (cT2 hc p) = s (cW hc p) :=
  c.flat_edge_trans s (cW_le_cD hc p) (cD_le_cT2 hc p)
    (w_d hc c rv re k p) (d_t2 hc c rv re k p)

theorem g_t2 p : c.val (cG hc p) (cT2 hc p) • s (cT2 hc p) = s (cG hc p) :=
  c.flat_edge_of_bottom s (cV_le_cG hc p) (cG_le_cT2 hc p)
    (v_g hc c rv re k p) (v_t2 hc c rv re k p)

include hb in
theorem w1_t2 p :
    c.val (cW hc (p + 1)) (cT2 hc p) • s (cT2 hc p) = s (cW hc (p + 1)) :=
  c.flat_edge_trans s (cW1_le_cG hc p) (cG_le_cT2 hc p)
    (w1_g hc c rv re k hb p) (g_t2 hc c rv re k p)

theorem f_t2 p : c.val (cF hc p) (cT2 hc p) • s (cT2 hc p) = s (cF hc p) :=
  c.flat_edge_of_bottom s (cW_le_cF hc p) (cF_le_cT2 hc p)
    (w_f hc c rv re k p) (w_t2 hc c rv re k p)

include hb in
theorem w1_f p :
    c.val (cW hc (p + 1)) (cF hc p) • s (cF hc p) = s (cW hc (p + 1)) :=
  c.flat_edge_of_top s (cW1_le_cF hc p) (cF_le_cT2 hc p)
    (w1_t2 hc c rv re k hb p) (f_t2 hc c rv re k p)

end

/-! A flat section on the boundary extends through the actual polygon fan. -/

def radialValue p :=
  c.val (cC hc) (cR hc p) •
    ((c.val (cW hc p) (cR hc p))⁻¹ • collarValue hc c rv p)

theorem bridge_to_top {a b r t : SCell vc ec hc}
    (har : a ≤ r) (hbr : b ≤ r) (hrt : r ≤ t) :
    c.val a r * (c.val b r)⁻¹ = c.val a t * (c.val b t)⁻¹ := by
  rw [← c.comp har hrt, ← c.comp hbr hrt]
  group

section
variable (hb : ∀ p : Fin M,
  c.val (cV hc p) (cE hc p) • re (ec p) = rv (vc p) ∧
  c.val (cV hc (p + 1)) (cE hc p) • re (ec p) = rv (vc (p + 1)))

include hb in
theorem radialValue_step p : radialValue hc c rv p = radialValue hc c rv (p + 1) := by
  let f := surfaceSection hc c rv re (rv (vc p)) (cF hc p)
  have h₀ : c.val (cW hc p) (cF hc p) • f = collarValue hc c rv p :=
    w_f hc c rv re (rv (vc p)) p
  have h₁ : c.val (cW hc (p + 1)) (cF hc p) • f = collarValue hc c rv (p + 1) :=
    w1_f hc c rv re (rv (vc p)) hb p
  have left : radialValue hc c rv p =
      (c.val (cC hc) (cI hc p) * (c.val (cF hc p) (cI hc p))⁻¹) • f := by
    rw [radialValue, ← mul_smul,
      bridge_to_top hc c (cC_le_cR hc p) (cW_le_cR hc p) (cR_le_cI hc p),
      ← h₀, ← c.comp (cW_le_cF hc p) (cF_le_cI hc p), mul_inv_rev]
    simp only [mul_smul, inv_smul_smul]
  have right : radialValue hc c rv (p + 1) =
      (c.val (cC hc) (cI hc p) * (c.val (cF hc p) (cI hc p))⁻¹) • f := by
    rw [radialValue, ← mul_smul,
      bridge_to_top hc c (cC_le_cR hc (p + 1)) (cW_le_cR hc (p + 1)) (cR1_le_cI hc p),
      ← h₁, ← c.comp (cW1_le_cF hc p) (cF_le_cI hc p), mul_inv_rev]
    simp only [mul_smul, inv_smul_smul]
  exact left.trans right.symm

def centreValue := radialValue hc c rv (cyc M 0)

include hb in
theorem radialValue_eq_centre p : radialValue hc c rv p = centreValue hc c rv := by
  have hn : ∀ n : ℕ, radialValue hc c rv (cyc M n) = radialValue hc c rv (cyc M 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [cyc_succ, ← radialValue_step hc c rv re hb, ih]
  have hp : cyc M p.val = p := Fin.ext (Nat.mod_eq_of_lt p.isLt)
  rw [centreValue, ← hp]
  exact hn p.val

local notation "s" => surfaceSection hc c rv re (centreValue hc c rv)

theorem c_r p : c.val (cC hc) (cR hc p) • s (cR hc p) = s (cC hc) := smul_inv_smul ..

include hb in
theorem w_r p : c.val (cW hc p) (cR hc p) • s (cR hc p) = s (cW hc p) := by
  change c.val .. • ((c.val ..)⁻¹ • centreValue hc c rv) = collarValue hc c rv p
  rw [← radialValue_eq_centre hc c rv re hb p, radialValue, inv_smul_smul, smul_inv_smul]

theorem c_i p : c.val (cC hc) (cI hc p) • s (cI hc p) = s (cC hc) := smul_inv_smul ..

theorem r_i p : c.val (cR hc p) (cI hc p) • s (cI hc p) = s (cR hc p) :=
  c.flat_edge_of_bottom s (cC_le_cR hc p) (cR_le_cI hc p)
    (c_r hc c rv re p) (c_i hc c rv re p)

theorem r1_i p :
    c.val (cR hc (p + 1)) (cI hc p) • s (cI hc p) = s (cR hc (p + 1)) :=
  c.flat_edge_of_bottom s (cC_le_cR hc (p + 1)) (cR1_le_cI hc p)
    (c_r hc c rv re (p + 1)) (c_i hc c rv re p)

include hb

theorem w_i p : c.val (cW hc p) (cI hc p) • s (cI hc p) = s (cW hc p) :=
  c.flat_edge_trans s (cW_le_cR hc p) (cR_le_cI hc p)
    (w_r hc c rv re hb p) (r_i hc c rv re p)

theorem w1_i p :
    c.val (cW hc (p + 1)) (cI hc p) • s (cI hc p) = s (cW hc (p + 1)) :=
  c.flat_edge_trans s (cW_le_cR hc (p + 1)) (cR1_le_cI hc p)
    (w_r hc c rv re hb (p + 1)) (r1_i hc c rv re p)

theorem f_i p : c.val (cF hc p) (cI hc p) • s (cI hc p) = s (cF hc p) :=
  c.flat_edge_of_bottom s (cW_le_cF hc p) (cF_le_cI hc p)
    (w_f hc c rv re (centreValue hc c rv) p) (w_i hc c rv re hb p)

end

variable (hb : ∀ p : Fin M,
    c.val (cV hc p) (cE hc p) • re (ec p) = rv (vc p) ∧
    c.val (cV hc (p + 1)) (cE hc p) • re (ec p) = rv (vc (p + 1)))
include hb

/-! Boundary flat sections extend across the actual closed polygon surface. -/

theorem section_flat : c.IsFlatSection (surfaceSection hc c rv re (centreValue hc c rv)) := by
  intro a b hab
  rcases hab with heq | h
  · subst b
    rw [c.val_refl, one_smul]
  change plt vc ec a b at h
  cases a <;> cases b <;> simp only [plt] at h
  case vtx.bed v e =>
    obtain ⟨p, hp, hv⟩ := h
    subst e
    rcases hv with hv | hv
    · subst v; exact (hb p).1
    · subst v; exact (hb p).2
  case vtx.dia v p =>
    subst v
    exact v_d hc c rv re (centreValue hc c rv) p
  case vtx.gdi v p =>
    subst v
    exact v_g hc c rv re (centreValue hc c rv) p
  case cvx.ced x p =>
    rcases h with h | h
    · subst x; exact w_f hc c rv re (centreValue hc c rv) p
    · subst x; exact w1_f hc c rv re (centreValue hc c rv) hb p
  case cvx.dia x p =>
    subst x
    exact w_d hc c rv re (centreValue hc c rv) p
  case cvx.gdi x p =>
    subst x
    exact w1_g hc c rv re (centreValue hc c rv) hb p
  case cvx.rad x p =>
    subst x
    exact w_r hc c rv re hb p
  case ctr.rad p => exact c_r hc c rv re p
  case bed.tr1 e p =>
    subst e
    exact e_t1 hc c rv re (centreValue hc c rv) p
  case ced.tr2 x p =>
    subst x
    exact f_t2 hc c rv re (centreValue hc c rv) p
  case ced.inn x p =>
    subst x
    exact f_i hc c rv re hb p
  case dia.tr1 x p =>
    subst x
    exact d1_t1 hc c rv re (centreValue hc c rv) hb p
  case dia.tr2 x p =>
    subst x
    exact d_t2 hc c rv re (centreValue hc c rv) p
  case gdi.tr1 x p =>
    subst x
    exact g_t1 hc c rv re (centreValue hc c rv) hb p
  case gdi.tr2 x p =>
    subst x
    exact g_t2 hc c rv re (centreValue hc c rv) p
  case rad.inn x p =>
    rcases h with h | h
    · subst x; exact r_i hc c rv re p
    · subst x; exact r1_i hc c rv re p
  case vtx.tr1 v p =>
    rcases h with h | h
    · subst v; exact v_t1 hc c rv re (centreValue hc c rv) hb p
    · subst v; exact v1_t1 hc c rv re (centreValue hc c rv) hb p
  case vtx.tr2 v p =>
    subst v
    exact v_t2 hc c rv re (centreValue hc c rv) p
  case cvx.tr1 x p =>
    subst x
    exact w1_t1 hc c rv re (centreValue hc c rv) hb p
  case cvx.tr2 x p =>
    rcases h with h | h
    · subst x; exact w_t2 hc c rv re (centreValue hc c rv) p
    · subst x; exact w1_t2 hc c rv re (centreValue hc c rv) hb p
  case cvx.inn x p =>
    rcases h with h | h
    · subst x; exact w_i hc c rv re hb p
    · subst x; exact w1_i hc c rv re hb p
  case ctr.inn p => exact c_i hc c rv re p

/-- No new monodromy is introduced by the collar and the interior fan. All
flat boundary data extend for an arbitrary group action. -/
theorem exists_flat_section : ∃ s : SCell vc ec hc → Ω,
    c.IsFlatSection s ∧
    (∀ v, s (toS vc ec hc (.vtx v)) = rv v) ∧
    (∀ e, s (toS vc ec hc (.bed e)) = re e) :=
  ⟨surfaceSection hc c rv re (centreValue hc c rv), section_flat hc c rv re hb,
    fun _ => rfl, fun _ => rfl⟩

end FiniteChains.Davis.SurfaceSection

namespace FiniteChains.Davis.Genus

section

open RACG Mirror Comb Cell
variable (q : ℕ) [NeZero q] {G : Type v} [Group G] {Ω : Type w} [MulAction G Ω]
  (d : OrdCocycle (SCell (gvc q) (gec q) (gc q)) G) (x₀ : Ω)

/-! The actual marked loops control all nonabelian surface monodromy. -/

def boundaryVertexSection : KVtx q → Ω
  | none => x₀
  | some x => d.val (.vtx (some x)) (.bed (x.1, x.2, false)) •
      ((d.val (.vtx none) (.bed (x.1, x.2, false)))⁻¹ • x₀)

def boundaryEdgeSection e := (d.val (.vtx none) (.bed e))⁻¹ • x₀

theorem boundarySection_none e :
    d.val (.vtx none) (.bed e) • boundaryEdgeSection q d x₀ e =
      boundaryVertexSection q d x₀ none :=
  smul_inv_smul ..

theorem boundarySection_midpoint
    (hm : ∀ x : Fin q × Bool, boundaryMarkValue q d x • x₀ = x₀) e :
    d.val (.vtx (some (e.1, e.2.1))) (.bed e) • boundaryEdgeSection q d x₀ e =
      boundaryVertexSection q d x₀ (some (e.1, e.2.1)) := by
  obtain ⟨h, b, t⟩ := e
  cases t with
  | false => rfl
  | true =>
    have he := congrArg (fun z => d.val (.vtx (some (h, b))) (.bed (h, b, false)) •
      ((d.val (.vtx none) (.bed (h, b, false)))⁻¹ • z)) (hm (h, b))
    simp_all [boundaryMarkValue, boundaryVertexSection, boundaryEdgeSection, mul_smul, inv_smul_smul, smul_inv_smul]

theorem boundarySection_incident
    (hm : ∀ x : Fin q × Bool, boundaryMarkValue q d x • x₀ = x₀)
    v e (hv : v = none ∨ v = some (e.1, e.2.1)) :
    d.val (.vtx v) (.bed e) • boundaryEdgeSection q d x₀ e = boundaryVertexSection q d x₀ v := by
  rcases hv with rfl | rfl
  · exact boundarySection_none q d x₀ e
  · exact boundarySection_midpoint q d x₀ hm e

theorem boundarySection_compatible
    (hm : ∀ x : Fin q × Bool, boundaryMarkValue q d x • x₀ = x₀) p :
    d.val (cV (gc q) p) (cE (gc q) p) • boundaryEdgeSection q d x₀ (gec q p) =
      boundaryVertexSection q d x₀ (gvc q p) ∧
    d.val (cV (gc q) (p + 1)) (cE (gc q) p) • boundaryEdgeSection q d x₀ (gec q p) =
      boundaryVertexSection q d x₀ (gvc q (p + 1)) :=
  ⟨boundarySection_incident q d x₀ hm _ _ (gvc_endpoint q p),
    boundarySection_incident q d x₀ hm _ _ (gvc_succ_endpoint q p)⟩

variable (c : OrdCocycle (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q)))) G) in
/-- A point fixed by the actual marked loops extends to a flat section on the
actual subdivided surface. This is a statement for every group action. -/
theorem genus_exists_flat_section
    (hm : ∀ x : Fin q × Bool, c.readPath (gSig q (x.1.val, x.2)) • x₀ = x₀) :
    ∃ s : NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))) → Ω,
      c.IsFlatSection s ∧ s (gBase q) = x₀ := by
  let d := barycentricCocycle c
  have hd : ∀ x : Fin q × Bool, boundaryMarkValue q d x • x₀ = x₀ := by
    intro x
    rw [← read_gSig_boundaryMarkValue]
    exact hm x
  obtain ⟨s, hs, hv, _⟩ := SurfaceSection.exists_flat_section (gc q) d
    (boundaryVertexSection q d x₀) (boundaryEdgeSection q d x₀)
    (boundarySection_compatible q d x₀ hd)
  refine ⟨barycentricSection c s, barycentricSection_flat c s hs, ?_⟩
  rw [gBase, barycentricSection_spx1]
  change s (toS (gvc q) (gec q) (gc q) (.vtx (gvc q (cyc (8 * q) 0)))) = x₀
  rw [gvc_even q (k := 0) rfl]
  exact hv none

end

/-! Agreement on the genuine genus markings determines all surface monodromy. -/

open RACG Mirror Comb in
variable (q : ℕ) [NeZero q] {G : Type v} [Group G]
  (c d : OrdCocycle (NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q)))) G) in
/-- The marked equalities give the actual vertex gauge needed to glue the old
and base cocycles along the surface in the geometric mapping cylinder. -/
theorem genus_cocycle_gauge_of_marked
    (hm : ∀ x : Fin q × Bool,
      c.readPath (gSig q (x.1.val, x.2)) = d.readPath (gSig q (x.1.val, x.2))) :
    ∃ k : NeSpx (cmpRel (SCell (gvc q) (gec q) (gc q))) → G,
      k (gBase q) = 1 ∧ ∀ {a b}, a ≤ b → c.val a b * k b = k a * d.val a b := by
  have hf : ∀ x : Fin q × Bool, (OrdCocycle.product c d).readPath (gSig q (x.1.val, x.2)) •
      (OrdCocycle.comparisonOne : OrdCocycle.ComparisonPoint G) = OrdCocycle.comparisonOne := by
    intro x
    rw [OrdCocycle.product_readPath, OrdCocycle.comparisonOne_fixed_iff]
    exact hm x
  obtain ⟨s, hs, hb⟩ := genus_exists_flat_section q
    OrdCocycle.comparisonOne (OrdCocycle.product c d) hf
  refine ⟨fun a => (s a).val, congrArg OrdCocycle.ComparisonPoint.val hb, ?_⟩
  intro a b hab
  have h := congrArg OrdCocycle.ComparisonPoint.val (hs hab)
  change c.val a b * (s b).val * (d.val a b)⁻¹ = (s a).val at h
  exact mul_inv_eq_iff_eq_mul.mp h

end FiniteChains.Davis.Genus

namespace FiniteChains.Comb.OrdCocycle

variable {P Q : Type u} [Preorder P] [Preorder Q] {G : Type v} [Group G] {H : Type w} [Group H]

/-! Explicit nonabelian cocycle gluing on the actual quotient Q.

The transition function comes from the marked surface theorem, not an assumed
presentation of its fundamental group. This is the geometric construction
needed for the reverse substituted-group comparison. -/

theorem eq_of_val_eq {c d : OrdCocycle P G} (h : ∀ a b, c.val a b = d.val a b) :
    c = d := by
  cases c with
  | mk cv cc =>
    cases d <;> aesop

theorem comap_readPath (c : OrdCocycle Q G) (f : P → Q) hf
    p :
    (c.comap f hf).readPath p = c.readPath (mapPath (orderCxMap f hf) p) := by
  induction p <;> aesop

def postcompose (c : OrdCocycle P G) (φ : G →* H) : OrdCocycle P H where
  val a b := φ (c.val a b)
  comp hab hbc := by rw [← map_mul, c.comp hab hbc]

theorem postcompose_readPath (c : OrdCocycle P G) (φ : G →* H)
    p :
    (c.postcompose φ).readPath p = φ (c.readPath p) := by
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [readPath_cons, readPath_cons, map_mul, ih]
    congr 1
    obtain ⟨e, b⟩ := e
    cases b <;> simp [readGerm, postcompose]

end FiniteChains.Comb.OrdCocycle

namespace FiniteChains.Davis

open RACG Mirror Comb
variable {V : Type u} [DecidableEq V] {A : CommRel V} {X : Type u} [Preorder X]
  {att : NeSpx A →o X} {G : Type v} [Group G]

def positiveOldSimplex (d : QOld A) (hd : d.1.sgn = 0) : NeSpx A :=
  ⟨d.1.spx, Finset.nonempty_iff_ne_empty.mpr fun h => d.2 ⟨h, hd⟩,
    d.1.isSimplex⟩

theorem posQCube_positiveOldSimplex (d : QOld A) hd :
    posQCube (positiveOldSimplex d hd) = d := by
  apply Subtype.ext
  apply QCube.ext'
  · rfl
  · aesop

omit [DecidableEq V] in
theorem positiveOldSimplex_posQCube (s : NeSpx A) :
    positiveOldSimplex (posQCube s) rfl = s := rfl

theorem positiveOld_upward {d e : QOld A} (hde : d ≤ e) (hd : d.1.sgn = 0) :
    e.1.sgn = 0 := by
  funext z
  change e.1.sgn z = 0
  by_cases hz : z ∈ e.1.spx
  · exact e.1.sgn_eq_zero z hz
  · rw [← hde.2 z hz]
    exact congrFun hd z

theorem new_le_positiveOld {x : X} {d : QOld A}
    (h : qNew (att := att) x ≤ qOldIncl d) :
    x ≤ att (positiveOldSimplex d h.1) := by
  obtain ⟨_, hn, hx⟩ := h
  exact hx

variable (old : OrdCocycle (QOld A) G) (base : OrdCocycle X G) (k : NeSpx A → G)

def quotientCocycleValue : Qpos A X att → Qpos A X att → G
  | .inl d, .inl e => old.val d e
  | .inl _, .inr _ => 1
  | .inr x, .inl e => if he : e.1.sgn = 0 then
      base.val x (att (positiveOldSimplex e he)) * (k (positiveOldSimplex e he))⁻¹
    else 1
  | .inr x, .inr y => base.val x y

theorem quotientCocycleValue_mixed x e he :
    quotientCocycleValue (att := att) old base k (.inr x) (.inl e) =
      base.val x (att (positiveOldSimplex e he)) * (k (positiveOldSimplex e he))⁻¹ := by
  simp_all [quotientCocycleValue]

variable (hk : ∀ {s t : NeSpx A}, s ≤ t →
  old.val (posQCube s) (posQCube t) * k t = k s * base.val (att s) (att t))

include hk in
theorem quotientCocycleValue_comp {a b c : Qpos A X att} (hab : a ≤ b) (hbc : b ≤ c) :
    quotientCocycleValue old base k a b * quotientCocycleValue old base k b c =
      quotientCocycleValue old base k a c := by
  cases a with
  | inl d =>
    cases b with
    | inl e =>
      cases c with
      | inl f => exact old.comp hab hbc
      | inr z => exact False.elim hbc
    | inr y => exact False.elim hab
  | inr x =>
    cases b with
    | inl e =>
      cases c with
      | inr z => exact False.elim hbc
      | inl f =>
        have he := hab.1
        have hf := positiveOld_upward hbc he
        have hef : positiveOldSimplex e he ≤ positiveOldSimplex f hf := hbc.1
        have hx := new_le_positiveOld hab
        have hg := hk hef
        rw [posQCube_positiveOldSimplex, posQCube_positiveOldSimplex] at hg
        have ht : (k (positiveOldSimplex e he))⁻¹ * old.val e f =
            base.val (att (positiveOldSimplex e he)) (att (positiveOldSimplex f hf)) *
              (k (positiveOldSimplex f hf))⁻¹ := by
          calc
            _ = (k (positiveOldSimplex e he))⁻¹ *
                (old.val e f * k (positiveOldSimplex f hf)) *
                  (k (positiveOldSimplex f hf))⁻¹ := by group
            _ = _ := by rw [hg]; group
        rw [quotientCocycleValue_mixed,
          quotientCocycleValue_mixed]
        change (base.val x (att (positiveOldSimplex e he)) *
            (k (positiveOldSimplex e he))⁻¹) * old.val e f = _
        rw [mul_assoc, ht, ← mul_assoc, base.comp hx (att.monotone hef)]
    | inr y =>
      cases c with
      | inr z => exact base.comp hab hbc
      | inl f =>
        have hf := hbc.1
        have hy := new_le_positiveOld hbc
        rw [quotientCocycleValue_mixed,
          quotientCocycleValue_mixed]
        erw [← mul_assoc, base.comp hab hy]

def gluedQuotientCocycle : OrdCocycle (Qpos A X att) G where
  val := quotientCocycleValue old base k
  comp := quotientCocycleValue_comp old base k hk

theorem gluedQuotientCocycle_old d e :
    (gluedQuotientCocycle old base k hk).val
      (qOldIncl d) (qOldIncl e) = old.val d e := rfl

theorem gluedQuotientCocycle_base x y :
    (gluedQuotientCocycle old base k hk).val
      (qNew x) (qNew y) = base.val x y := rfl

theorem gluedQuotientCocycle_cylinder s :
    (gluedQuotientCocycle old base k hk).val
      (qNew (att s)) (qOldIncl (posQCube s)) = (k s)⁻¹ := by
  change quotientCocycleValue old base k (.inr (att s)) (.inl (posQCube s)) = _
  rw [quotientCocycleValue_mixed old base k (att s) (posQCube s) rfl,
    positiveOldSimplex_posQCube, base.val_refl, one_mul]

def quotientOldBasedInclusion s :=
  (pi1Conj (isPath_ordPos (qNew_att_le_qOldIncl s))).comp
    (pi1Map (orderCxMap (qOldIncl (att := att)) qOldIncl_monotone) (posQCube s))

/-- The normalized cylinder edge makes the reverse reading on the based old
inclusion equal to the original old reading, without a conjugation factor. -/
theorem monodromy_quotientOldBasedInclusion s
    (c : OrdCocycle (Qpos A X att) G) χ
    (hcyl : c.val (qNew (att s)) (qOldIncl (posQCube s)) = 1)
    (hread : ∀ p : Loop (orderCx (QOld A)) (posQCube s),
      c.readPath (mapPath (orderCxMap qOldIncl qOldIncl_monotone) p.1) =
        χ (Pi1.mk p)) :
    (c.monodromy (qNew (att s))).comp (quotientOldBasedInclusion s) = χ := by
  apply MonoidHom.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro p
  change c.readPath
    (([ordPos (qNew_att_le_qOldIncl s)] ++
      mapPath (orderCxMap qOldIncl qOldIncl_monotone) p.1) ++
      revPath [ordPos (qNew_att_le_qOldIncl s)]) = _
  simp only [OrdCocycle.readPath_append, OrdCocycle.readPath_revPath,
    OrdCocycle.readPath_cons, OrdCocycle.readPath_nil,
    OrdCocycle.readGerm_ordPos, hcyl, one_mul, mul_one, inv_one]
  exact hread p

theorem monodromy_quotientBaseInclusion (x : X)
    (c : OrdCocycle (Qpos A X att) G) (d : OrdCocycle X G)
    (hd : ∀ a b, c.val (qNew a) (qNew b) = d.val a b) :
    (c.monodromy (qNew (att := att) x)).comp
      (pi1Map (orderCxMap (qNew (att := att)) qNew_monotone) x) =
        d.monodromy x := by
  have he : c.comap (qNew (A := A) (att := att)) qNew_monotone = d :=
    OrdCocycle.eq_of_val_eq hd
  apply MonoidHom.ext
  intro z
  refine Quotient.inductionOn z ?_
  intro p
  change c.readPath (mapPath (orderCxMap qNew qNew_monotone) p.1) = _
  rw [← OrdCocycle.comap_readPath, he]
  rfl

end FiniteChains.Davis

namespace FiniteChains.Davis.Genus

open RACG Mirror Comb in
variable (q : ℕ) [NeZero q] {X : Type} [Preorder X] (att : NeSpx (cmpRel (GenusVertex q)) →o X)
  {G : Type v} [Group G] (old : OrdCocycle (QOld (cmpRel (GenusVertex q))) G)
  (base : OrdCocycle X G) in
/-- The actual standard marked equalities suffice to glue on Q, preserving
both original cocycles and giving value 1 to the base cylinder edge. -/
theorem exists_quotientCocycle_of_marked
    (hm : ∀ x : Fin q × Bool,
      old.readPath (mapPath (surfCx (cmpRel (GenusVertex q)))
        (gSig q (x.1.val, x.2))) =
      base.readPath (mapPath (orderCxMap att att.monotone) (gSig q (x.1.val, x.2)))) :
    ∃ c : OrdCocycle (Qpos (cmpRel (GenusVertex q)) X att) G,
      (∀ d e, c.val (qOldIncl d) (qOldIncl e) = old.val d e) ∧
      (∀ x y, c.val (qNew x) (qNew y) = base.val x y) ∧
      c.val (qNew (att (gBase q))) (qOldIncl (posQCube (gBase q))) = 1 := by
  have hm' : ∀ x : Fin q × Bool,
      (old.comap posQCube posQCube_monotone).readPath (gSig q (x.1.val, x.2)) =
      (base.comap att att.monotone).readPath (gSig q (x.1.val, x.2)) := fun x => hm x
  obtain ⟨k, hb, hk⟩ := genus_cocycle_gauge_of_marked q
    (old.comap posQCube posQCube_monotone) (base.comap att att.monotone) hm'
  refine ⟨gluedQuotientCocycle old base k hk, ?_, ?_, ?_⟩
  · exact gluedQuotientCocycle_old old base k hk
  · exact gluedQuotientCocycle_base old base k hk
  · rw [gluedQuotientCocycle_cylinder, hb, inv_one]

end FiniteChains.Davis.Genus
