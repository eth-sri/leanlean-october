module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvTShift

/-!
# Down-phase transition (D2), part 2: which chain positions see the interior

For the top chain `C` of `Q` and a chord `c` of the chain model attached at the chain walk
position `(p, t)`: if the points of `c` near the end are interior points of `Q`, then the
position lies on the inner run of the chain walk: `c₀ ≤ p ≤ c₀ + m`, and `t = 0` when
`p = c₀ + m` (`inner_of_interior`).  The proof finds the interior walk position `(j, s)` of the
end (a boundary point of `Q`), exhibits the matching chain walk position on the inner run
(`Trans.Shift.sec_eq` inside the run, `sideLeft_uturn` at its two ends, which are turns of the
walk unless they are the top vertex) and concludes by the uniqueness of attachment positions
of the chain model (`pos_eq_of_sector`, from the walk axiom `ends`).  The open last edge
`e_{n-1}` lies in the domain of the chain (`openLast_mem_dom`), so no chain walk position is
there.
-/

namespace Chazelle.Core.DrvT

@[expose] public section

open Set Metric
open Chazelle.Chain (sideLeft IsHChordIn)
open Chazelle.Visibility (hseg)
open Chazelle.Geometry (lerp)

variable {y a b r t t' s : ℝ} {e x A B : Point} {c : Set Point} {p p' j k : ℕ}

/-- **Points of a horizontal segment near any of its points.** -/
theorem hseg_near (hab : a < b) (he : e ∈ hseg y a b)
    (hr : 0 < r) : ∃ x ∈ hseg y a b, x ≠ e ∧ dist x e < r := by
  obtain ⟨hy, hae, heb⟩ := he
  have hdist : ∀ δ : ℝ, dist ((e.1 + δ, y) : Point) e = |δ| := by
    intro δ
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hy, sub_self, abs_zero,
      show e.1 + δ - e.1 = δ by ring]
    grind
  rcases heb.lt_or_eq with h | h
  · set δ := min (r / 2) ((b - e.1) / 2) with hδ
    have hδ0 : 0 < δ := by grind
    have hδ2 : δ ≤ (b - e.1) / 2 := min_le_right _ _
    refine ⟨(e.1 + δ, y), ⟨rfl, by grind⟩, (show ∀ δ : ℝ, δ ≠ 0 → ((e.1 + δ, y) : Point) ≠ e by
        grind) δ hδ0.ne',
      ?_⟩
    grind
  · set δ := min (r / 2) ((e.1 - a) / 2) with hδ
    have hδ0 : 0 < δ := by grind
    have hδ2 : δ ≤ (e.1 - a) / 2 := min_le_right _ _
    refine ⟨(e.1 + -δ, y), ⟨rfl, by grind⟩,
      by grind, ?_⟩
    grind

/-- **Uniqueness of attachment positions** in a model with the walk axioms: a position with the
same point whose left sector contains the points of the chord near it is the attachment
position. -/
theorem pos_eq_of_sector {M : Model} (hM : WalkAx M) (hc : c ∈ M.Adm)
 (hA : M.W.SideAttach c p t) (hp' : p' < M.W.n) (ht' : 0 ≤ t')
    (ht1' : t' < 1) (hpt : M.W.sidePt p' t' = M.W.sidePt p t)
    (hsec : ∃ r > 0, ∀ x ∈ c, x ≠ M.W.sidePt p t → dist x (M.W.sidePt p t) < r →
      sideLeft M.W p' t' x)
    (hnear : ∀ r > 0, ∃ x ∈ c, x ≠ M.W.sidePt p t ∧ dist x (M.W.sidePt p t) < r) :
    p' = p ∧ t' = t := by
  obtain ⟨hp, ht0, ht1, hmem, rA, hrA⟩ := hA
  obtain ⟨rS, hrS⟩ := hsec
  obtain ⟨a, b, hab, hcab, -, hopen⟩ := hM.ends c hc
  set e := M.W.sidePt p t with he
  have heD : e ∉ M.D := hM.trace p hp t ht0 ht1.le
  by_contra hne
  obtain ⟨r, hr, hdis⟩ := auto (show WalkEnd M.W c e by
      rw [hcab] at hmem
      obtain ⟨s⟩ := Chazelle.Geometry.mem_segment_iff_lerp.1 hmem
      grind).2 p p' t t' hp ht0 ht1 hp' ht' ht1' _ rfl
  obtain ⟨x, hx⟩ := auto hnear (min r (min rA rS))
  have h2 : dist x e < rA := by grind
  exact auto hdis x (auto mem_ball.2)

variable {Q : Polygon} {C : Chain}

/-- **Interior points lie strictly below the top vertex.** -/
theorem int_lt_top (hQ : Q.Simple) (T : Trans.Top Q C)
    (hx : x ∈ Q.filled \ Q.boundary) : x.2 < C.top.2 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (Chazelle.Jordan.isOpen_filled_sdiff_boundary hQ) x hx
  have hmem : ((x.1, x.2 + ε / 2) : Point) ∈ Q.filled \ Q.boundary := hball (by
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
      show x.2 + ε / 2 - x.2 = ε / 2 by ring, abs_of_pos (by linarith)]
    grind)
  have := T.filled_below_top hQ hmem.1
  grind

/-- A point strictly inside a segment with ends at distinct heights has neither end's
height. -/
theorem lerp_snd_ne (h : A.2 ≠ B.2) (hs : s ∈ Ioo 0 1) :
    (lerp A B s).2 ≠ A.2 ∧ (lerp A B s).2 ≠ B.2 ∧
      (lerp A B s).2 < max A.2 B.2 := by
  rw [Chazelle.Geometry.lerp_snd]
  obtain ⟨h0, h1⟩ := hs
  have hd : B.2 - A.2 ≠ 0 := by grind
  refine ⟨fun e => hd ?_, fun e => hd ?_, ?_⟩
  · have : s * (B.2 - A.2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact h'
  · have : (s - 1) * (B.2 - A.2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact h'
  · rcases lt_or_gt_of_ne h with h' | h'
    · rw [max_eq_right h'.le]; nlinarith
    · rw [max_eq_left h'.le]; nlinarith

variable (hQ : Q.Simple) (T : Trans.Top Q C) (hD : Trans.DistinctH Q) {li : Bool}
  (hli : li = true ↔ Q.LeftInside)
include hQ T hD hli

omit hQ T hD hli in
/-- Distinct interior walk vertices have distinct heights. -/
theorem iw_snd_ne (_T : Trans.Top Q C) (hD : Trans.DistinctH Q)
    (hli : li = true ↔ Q.LeftInside) (hj : j < Q.n) (hk : k < Q.n)
    (hjk : j ≠ k) :
    (Q.interiorWalk.vtx j).2 ≠ (Q.interiorWalk.vtx k).2 := by
  rw [iw_vtx_idx hli hj, iw_vtx_idx hli hk]
  refine hD _ _ (idxI_lt hj) (idxI_lt hk) ?_
  grind [idxI]

omit hli in
/-- **The open last edge lies in the domain of the top chain.** -/
theorem openLast_mem_dom (hs : s ∈ Ioo 0 1) :
    lerp (Q.vtx C.m) (Q.vtx 0) s ∈ C.dom := by
  have_hmn_2
  obtain ⟨hne1⟩ := lerp_snd_ne (hD C.m 0 (by omega) (by omega) (by omega)) hs
  set e := lerp (Q.vtx C.m) (Q.vtx 0) s with he
  have heE : e ∈ Q.edge C.m := by
    rw [T.last_edge]; exact Chazelle.Geometry.lerp_mem_segment _ _ hs.1.le hs.2.le
  refine C.mem_dom_iff.2 ⟨?_, ?_, ?_⟩
  · have hsq := Chazelle.Jordan.filled_subset_square Q (Or.inl ⟨C.m, by omega, heE⟩)
    have := C.coordBound_lt_radius
    rw [T.hP] at this
    exact ⟨lt_of_le_of_lt hsq.1 this, lt_of_le_of_lt hsq.2 this⟩
  · rintro ⟨k, hk, hek⟩
    rw [T.chainEdge_eq' hk] at hek
    have hint := auto hQ.2.2 k C.m
    rcases (show e ∈ Q.commonEndpoints k C.m by grind).2 with h | h
    · grind
    · rw [show (C.m + 1) % Q.n = 0 by rw [hmn, Nat.mod_self]] at h
      grind
  · intro hsl
    have h2 := (C.mem_slit_iff.1 hsl).2.1
    have hv1 := T.vtx_le_top (show C.m < Q.n by omega)
    have hv2 := T.vtx_le_top (show 0 < Q.n by omega)
    grind

/-- **A chord of the chain model whose points near its end are interior is attached on the
inner run.** -/
theorem inner_of_interior (hc : c ∈ C.model.Adm)
    (hA : (C.sideWalk C.sideBeta).SideAttach c p t)
    (hnear : ∃ r > 0, ∀ x ∈ c, x ≠ (C.sideWalk C.sideBeta).sidePt p t →
      dist x ((C.sideWalk C.sideBeta).sidePt p t) < r → x ∈ Q.filled \ Q.boundary) :
    c0 C li ≤ p ∧ p ≤ c0 C li + C.m ∧ (p = c0 C li + C.m → t = 0) := by
  have hP : C.P.Simple := by rw [T.hP]; omega
  have hMC := walkAx_chainModel hP
  have_hmn_2
  obtain_hWs
  have H := shift_c0 hQ T hD hli
  have hle := i0_le hQ T hD hli
  have hWn : (C.sideWalk C.sideBeta).n = 2 * C.m + 7 := Chain.sideWalk_n _ _
  have_hIn
  set W := C.sideWalk C.sideBeta with hW
  set e := W.sidePt p t with he
  have hc' := hc
  obtain ⟨y, a, b, hch, -, rfl⟩ := hc'
  have hA' := hA
  obtain ⟨hp, ht0, ht1, hemem, -⟩ := hA'
  obtain ⟨rN, hrN, hN⟩ := hnear
  have hnearc : ∀ r > 0, ∃ x ∈ hseg y a b, x ≠ e ∧ dist x e < r :=
    fun r hr => hseg_near hch.lt hemem hr
  -- the end is a boundary point of `Q`
  have heD : e ∉ C.dom := hMC.trace p hp t ht0 ht1.le
  have hefill : e ∈ Q.filled := by
    have : e ∈ closure (Q.filled \ Q.boundary) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨x, hx⟩ := hnearc _ (lt_min hε hrN)
      exact ⟨x, by grind, by
        rw [dist_comm]; grind⟩
    exact auto closure_minimal _ (Chazelle.Jordan.isClosed_filled Q) this
  have hebd : e ∈ Q.boundary := by
    by_contra h
    exact heD (T.interior_sub_dom hQ (by grind))
  -- its interior walk position
  obtain ⟨j, hj, s, hs0, hs1, hjs⟩ :=
    FactsInterior.exists_pos_of_mem_boundary (by rw [hWb]; omega)
  rw [hIn] at hj
  obtain ⟨rI, hrI, hI⟩ := FactsInterior.interior_left hWs hWo (by rw [hIn]; omega) hs0 hs1
  -- the points of the chord near the end are in the interior walk's sector
  have hsecI : ∃ r > 0, ∀ x ∈ hseg y a b, x ≠ e → dist x e < r →
      sideLeft Q.interiorWalk j s x := by
    refine ⟨min rN rI, lt_min hrN hrI, fun x hx hxe hxd => ?_⟩
    refine hI x ?_ ?_
    · rw [mem_ball, hjs]; grind
    grind
  obtain ⟨rS, hrS, hS⟩ := hsecI
  -- points of the chord have the height of the end
  have hey : e.2 = y := hemem.1
  have hxy : ∀ x ∈ hseg y a b, x.2 = e.2 := fun x hx => by rw [hey]; exact hx.1
  -- an interior point near the end, for the top cases
  have htopc : e ≠ C.top := by
    intro het
    obtain ⟨x, hx, hxe, hxd⟩ := hnearc rN hrN
    have h1 := int_lt_top hQ T (auto hN x)
    grind
  rcases (show j < C.m ∨ j = C.m by omega) with hjm | rfl
  · by_cases hj0 : j = 0 ∧ s = 0
    · -- the first vertex of the run
      obtain ⟨rfl, rfl⟩ := hj0
      have hev : e = Q.interiorWalk.vtx 0 := by grind [Polygon.sidePt]
      obtain ⟨hi1⟩ := auto uturn_zero hQ T hD hli
      have hv0 : W.vtx (c0 C li) = Q.interiorWalk.vtx 0 := by
        have := auto vtx_c0 hQ T hD hli (j := 0); grind
      have hv1 : W.vtx (c0 C li + 1) = Q.interiorWalk.vtx 1 := by
        have := vtx_c0 hQ T hD hli hm1; grind
      have hc0 : 7 ≤ c0 C li := by unfold c0; omega
      have hpt : W.sidePt (c0 C li) 0 = e := by grind [Polygon.sidePt]
      have hpos := pos_eq_of_sector hMC hc hA (by grind [c0, Chain.model]) le_rfl one_pos hpt
        ⟨1, one_pos, fun x hx hxe _ => auto sideLeft_uturn (W := W) (a := Q.interiorWalk.vtx 1)
          (by rw [hWn, show c0 C li + (2 * C.m + 7) - 1 = (c0 C li - 1) + (2 * C.m + 7) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by unfold c0; omega)]; omega)
          (by rw [hWn, Nat.mod_eq_of_lt (by unfold c0; omega)]; omega)
          (by rw [hv0]; exact iw_snd_ne T hD hli (by omega) (by omega) (by omega))
          _ (by rwa [hv0, ← hev])⟩ hnearc
      omega
    · -- inside the run
      have hsj : s = 0 → 1 ≤ j := by grind
      have hpt : W.sidePt (j + c0 C li) s = e := by rw [H.pt_eq T hjm s, hjs]
      have hpos := pos_eq_of_sector hMC hc hA (by grind [c0, Chain.model]) hs0 hs1 hpt
        ⟨rS, hrS, fun x hx hxe hxd =>
          (H.sec_eq T hQ hjm hs0 hs1 hsj x).2 (auto hS x)⟩ hnearc
      omega
  · rcases hs0.lt_or_eq with hs | hs
    · -- the open last edge: impossible
      exfalso
      apply heD
      have hlast : Q.interiorWalk.sidePt C.m s = lerp (Q.vtx C.m) (Q.vtx 0) s ∨
          Q.interiorWalk.sidePt C.m s = lerp (Q.vtx 0) (Q.vtx C.m) s := by
        unfold Polygon.sidePt
        rwd [hIn, show (C.m + 1) % Q.n = 0 by rw [hmn, Nat.mod_self],
          iw_vtx_idx, iw_vtx_idx]
        unfold idxI
        by_cases h : li = true
        · grind
        · right; rw [ite_eq_right h, ite_eq_right h, show Q.n - 1 - C.m = 0 by omega,
            show Q.n - 1 - 0 = C.m by omega]
      rw [← hjs]
      rcases hlast with h | h
      · grind [openLast_mem_dom]
      · rw [h, show lerp (Q.vtx 0) (Q.vtx C.m) s = lerp (Q.vtx C.m) (Q.vtx 0) (1 - s) by
          grind]
        grind [openLast_mem_dom]
    · -- the last vertex of the run
      have hev : e = Q.interiorWalk.vtx C.m := by grind [Polygon.sidePt]
      obtain ⟨hi1⟩ := auto uturn_last hQ T hD hli
      have hvm : W.vtx (c0 C li + C.m) = Q.interiorWalk.vtx C.m := by
        have := vtx_c0 hQ T hD hli le_rfl; grind
      have hvm1 : W.vtx (c0 C li + C.m - 1) = Q.interiorWalk.vtx (C.m - 1) := by
        have := auto vtx_c0 hQ T hD hli (j := C.m - 1)
        rwa [show C.m - 1 + c0 C li = c0 C li + C.m - 1 by omega] at this
      have hpt : W.sidePt (c0 C li + C.m) 0 = e := by grind [Polygon.sidePt]
      have hpos := pos_eq_of_sector hMC hc hA (by grind [c0, Chain.model]) le_rfl one_pos hpt
        ⟨1, one_pos, fun x hx hxe _ => auto sideLeft_uturn (W := W) (a := Q.interiorWalk.vtx (C.m - 1))
          (by rw [hWn, show c0 C li + C.m + (2 * C.m + 7) - 1 =
              (c0 C li + C.m - 1) + (2 * C.m + 7) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by unfold c0; omega)]; omega)
          (by rw [hWn, Nat.mod_eq_of_lt (by unfold c0; omega)]; omega)
          (by rw [hvm]; exact iw_snd_ne T hD hli (by omega) (by omega) (by omega))
          _ (by rwa [hvm, ← hev])⟩ hnearc
      grind
