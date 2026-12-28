module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvStopTasks
public import Chazelle.Core.SweepMachine19

/-!
# The sweep (WP-D), stage 2: the side labels of an anchored stop chord (mathematics, part 1)

* `slb_part1`: a chord of `F₂⁺` inside `c ∈ S₂`, attached at a position of the open right stretch
  other than the split vertex, has the side labels of `c` (`sideLabel_fused`).
* `slb_faced`: a region faced at a position of the open right stretch has the label faced at the
  counterpart position of the walk of `C₂` (`rlabel_of_faced`).
-/

namespace Chazelle.Core.SweepEv

open Set Sweep

@[expose] public section

variable {S₂ Λ : Set (Set Point)} {G L e c Vu Vd Va Vb : Set Point} {Q : Polygon} {d : ℕ}
  {t ρ dir : ℝ}

variable {J : Merge.Junction}

theorem slb_evVal (hL : L ∈ Λ)
    (hR : L ∈ J.right.model.regions S₂) (hV : Valid J S₂ G L) : EvVal J S₂ Λ G :=
  ⟨L, Or.inl hL, hR, hV⟩

section
variable (hP : J.P.Simple) (hS₂ : J.right.model.ChordFamily Q S₂)
include hP hS₂

/-- **A chord inside a chord of `S₂`, away from the split vertex.** -/
theorem slb_part1
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂))
    (he : e ∈ J.F₂plus S₂) (hc : c ∈ S₂) (hec : e ⊆ c) (hd : d < Lst J)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hsec : t = 0 → d ≠ 0 ∧ d ≠ J.rL1)
    (hA : J.whole.model.W.SideAttach e ((gW J + d) % J.whole.model.W.n) t)
 (hVu : Vu ∈ J.right.model.regions S₂)
    (hVd : Vd ∈ J.right.model.regions S₂) (hsu : J.right.model.SideOf 1 c Vu)
    (hsd : J.right.model.SideOf (-1) c Vd) : EvSideLab J S₂ {Vu, Vd} e := by
  intro G hG ρ hρ hS
  rcases hρ with rfl | rfl
  · exact slb_evVal (Set.mem_insert _ _) hVu
      (sideLabel_fused J hP hS₂ hF he hc hec hd ht0 ht1 hsec hA (Or.inl rfl) hVu hsu G hG hS)
  · exact slb_evVal (Set.mem_insert_of_mem _ rfl) hVd
      (sideLabel_fused J hP hS₂ hF he hc hec hd ht0 ht1 hsec hA (Or.inr rfl) hVd hsd G hG hS)

/-- **A faced region** has the label faced at the counterpart position. -/
theorem slb_faced
    (hd : d < Lst J)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hd1 : t = 0 → 1 ≤ d)
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hfac : FacedSide J.whole.model ((gW J + d) % J.whole.model.W.n) t ρ dir G)
    (hρd : ρ * dir = 1 ∨ ρ * dir = -1)
    (hVa : Va ∈ J.right.model.regions S₂) (hVb : Vb ∈ J.right.model.regions S₂)
    (ha : AfterFaces J.right.model (cpA J d) t Va)
    (hb0 : 0 < t → BeforeFaces J.right.model (cpA J d) t Vb)
    (hb1 : t = 0 → BeforeFaces J.right.model (cpB J d) 0 Vb) :
    EvVal J S₂ {Va, Vb} G := by
  obtain ⟨R1, R2⟩ := auto rlabel_of_faced J hP hS₂.2.1 hS₂.1
  rcases hρd with h | h
  · rcases ht0.lt_or_eq with htp | ht
    · exact slb_evVal (Set.mem_insert_of_mem _ rfl) hVb
        (valid_of_rlabel J hP hS₂.2.1 hS₂.1 hG hVb ((R2 h Vb).1 htp (hb0 htp)))
    · subst ht
      exact slb_evVal (Set.mem_insert_of_mem _ rfl) hVb
        (valid_of_rlabel J hP hS₂.2.1 hS₂.1 hG hVb ((R2 h Vb).2 rfl (hd1 rfl) (hb1 rfl)))
  · exact slb_evVal (Set.mem_insert _ _) hVa
      (valid_of_rlabel J hP hS₂.2.1 hS₂.1 hG hVa (R1 h Va ha))
