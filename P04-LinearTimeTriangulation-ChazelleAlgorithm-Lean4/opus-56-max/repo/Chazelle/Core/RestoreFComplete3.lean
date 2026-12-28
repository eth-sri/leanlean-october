module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFComplete2
public import Chazelle.Core.ShootCutCutterOK

/-!
# WP-E, the search: completeness (part 3)

**A pair run finds a success** (`pair_complete`): the good vertex lies in a closed piece of the
cut of its arc; a kind-0 piece tests it among its first ten vertices, a kind-1 piece at an end or
the junction of its stretches, or its descent reaches it.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideInArc)
open DownHost

variable {n a x y z σ T tq : ℝ} {reg : ℕ → Set Point} {po ti tj f : ℕ}

variable {E : FEnv} {c₀ : Config}

/-- At most seven walk edges are uncounted. -/
theorem uncounted_le (hE : FGood E c₀) : {p | p < E.M.W.n ∧ ¬ E.M.counted p}.ncard ≤ 7 := by
  rcases_kind_3
  · have hn : E.M.W.n = 2 * C.m + 7 := by rw [hM]; exact chainModel_n C
    calc _ ≤ (([0, 1, 2, 3, 4, 5, 2 * C.m + 6].toFinset : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard (by
        rintro p ⟨hp, hc⟩
        rw [hM] at hc
        simp only [Chain.model, not_and, not_lt] at hc
        simp only [List.coe_toFinset, List.mem_cons, List.not_mem_nil, or_false,
          mem_ofPred_eq]
        omega) (Finset.finite_toSet _)
      _ ≤ 7 := by rw [Set.ncard_coe_finset]; exact List.toFinset_card_le _
  · rw [show {p | p < E.M.W.n ∧ ¬ E.M.counted p} = ∅ by
        ext p; simp only [mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        grind [Polygon.interiorModel], Set.ncard_empty]; omega

/-- **A closed piece from unwrapped bounds.** -/
theorem closed_of_unwrap (ha : 0 ≤ a ∧ a < n) (hx : 0 ≤ x ∧ x < n)
    (hy : 0 ≤ y ∧ y < n) (hz : 0 ≤ z ∧ z < n) (hxz : unwrapK n a x < unwrapK n a z)
    (h1 : unwrapK n a x ≤ unwrapK n a y) (h2 : unwrapK n a y ≤ unwrapK n a z) :
    ClosedArc x z y := by
  grind [sideInArc, unwrapK, ClosedArc]

theorem dir_bit (hσ : σ = 1 ∨ σ = -1) :
    ∃ σb, σb ≤ 1 ∧ dirOf σb = σ := by
  rcases hσ with rfl | rfl
  · exact ⟨1, le_rfl, by simp [dirOf]⟩
  · exact ⟨0, by norm_num, by simp [dirOf]⟩


section
variable (hE : FGood E c₀)
include hE

/-- **A pair run of the good vertex's arcs finds a success.** -/
theorem pair_complete
    (hregs : E.M.NFRegs E.P.sheared E.N reg) {X : WPos}
 (hG : GoodSet E reg X σ T po tq ti tj) (hpd : PairDone E c₀ ti tj f) :
    f = 1 := by
  obtain ⟨c₃, hI₃, hcp, h40, h41, hdone⟩ := hpd
  have hE₃ := hE.rebase hI₃
  set L := c₃.nreg 81076 with hLdef
  have hT := tile_of_cut hE hG.hch hG.hti hcp
  obtain ⟨hLq, -, hq1, -, -, -, -, hk0w, hk1w, hpos, hkind⟩ := hcp
  -- the good vertex
  have hX0 := hG.hgc.1
  have hXe := hG.hgc.2.1
  have hXX : X = ⟨X.edge, 0⟩ := by cases X; grind
  have hxk : 0 ≤ (X.edge : ℝ) + 0 ∧ (X.edge : ℝ) + 0 < E.M.W.n := by
    have : (X.edge : ℝ) + 1 ≤ E.M.W.n := by exact_mod_cast hXe
    grind
  obtain ⟨u1, u2⟩ := (closedArc_unwrap hT.ha hT.hb hxk hT.hab).1 hG.hXi
  obtain ⟨i', hi', hs1, hs2⟩ := auto tile_cover
  obtain ⟨-, -, hse, -⟩ := tile_mono hT i' hi'
  have hcl :=
    auto closed_of_unwrap hT.ha (hT.hs i' hi') hxk (hT.he i' hi')
  rw [add_zero] at hcl
  obtain ⟨σb, hσb, hdσ⟩ := dir_bit hG.hgc.2.2.1
  have hGA : GoodAt (E.re c₃) reg X.edge σb := ⟨T, by rw [hdσ, ← hXX]; exact hG.hgc⟩
  have hPD := hdone i' hi'
  rcases (show c₃.nmem (prOf L i' + 4) = 0 ∨ c₃.nmem (prOf L i' + 4) = 1 by
    grind) with hk0 | hk1
  · -- a kind-0 piece
    obtain ⟨t, ht, htx⟩ := light_cover (uncounted_le hE) (hpos i' hi').1 (hpos i' hi').2.2.1
      (key_bounds (hpos i' hi').2.1 (hpos i' hi').2.2.2) (show psK E c₃.nmem L i' ≠ peK E c₃.nmem L i' by grind) (hk0w i' hi' hk0) hXe hcl
    exact hPD.1 hk0 reg hregs hG.hch t ht (by
      show VSet E ((c₃.nmem (prOf L i') + t) % E.M.W.n)
      rw [show (c₃.nmem (prOf L i') + t) % E.M.W.n = X.edge from htx]; exact hG.hVX) σb hσb (by
      show GoodAt (E.re c₃) reg ((c₃.nmem (prOf L i') + t) % E.M.W.n) σb
      grind)
  · -- a kind-1 piece
    obtain ⟨Hs, Cα, N, γ', hK, J, hV, htest, hst1, hst2⟩ := hPD.2 hk1
    obtain ⟨-, Hs', Cα', -, hCD', -, -, hset', hwt', hPW', -⟩ := hk1w i' hi' hk1
    have hCC := ShootCut.chainDesc_unique hCD' hK.hCD
    subst hCC
    obtain ⟨hpw0, hpw3, -, hpwe, -⟩ := hPW'
    set n := E.M.W.n with hndef
    set s := c₃.nmem (L + 1 + 7 * i' + 0) with hsdef
    have hs : s < n := (hpos i' hi').2.2.1
    have hmn : Cα'.m < n := hK.hmn
    have hm1 := Cα'.one_le
    have kS : psK E c₃.nmem L i' = s := by
      unfold psK; simp only at hpw0; rw [hpw0]; exact key_vtx' _ _ _
    have kE : peK E c₃.nmem L i' = (((s + Cα'.m) % n : ℕ)) := by
      unfold peK; simp only at hpw3 hpwe; rw [hpw3, hpwe]; exact key_vtx' _ _ _
    have hcnt := counted_of_wt hs (by omega) hmn (by rwa [← kS, ← kE])
    rw [kS, kE] at hcl
    obtain ⟨d, hd, hdx⟩ := closed_offset hs hmn (by omega) hXe hcl
    -- the piece's chain
    have hdir : (∀ e, e ≤ Cα'.m → E.M.W.vtx ((s + e) % n) = Cα'.vertex e) ∨
        (∀ e, e ≤ Cα'.m → E.M.W.vtx ((s + e) % n) = Cα'.vertex (Cα'.m - e)) := hK.hdir
    have hinB : ∀ C : Chain, E.M = C.model → Cα'.set ⊆ C.set := fun C hMC => by
      have hc := hcnt
      have hdir' := hdir
      rw [hndef] at hdir'
      rw [hMC] at hc hdir'
      exact piece_set_sub hdir' hc
    have hsetD : ∀ x ∈ Cα'.set, x ∉ E.M.D := by
      intro x hx
      rw [← hset'] at hx
      obtain ⟨p, t, hp, ht0, ht1, -, rfl⟩ := hx
      exact (walkAx_of_goodModel hE.hGM).trace p hp t ht0 ht1
    have hin : ∀ (k : ℕ) t, 0 ≤ t → t < 1 → 0 < (k : ℝ) + t → k + t < Cα'.m →
        sideInArc (E.M.key E.P.sheared (arcOf E.N E.r ti).s) (E.M.key E.P.sheared (arcOf E.N E.r ti).e)
          ((((s + k) % n : ℕ)) + t) := fun k t ht0 ht1 h0 hm => by
      have h1 := off_sideInArc hs hmn ht0 h0 hm
      rw [← kS, ← kE] at h1
      exact tile_inner hT hi' (by
          have h2' : (((s + k) % n : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (auto Nat.mod_lt)
          exact ⟨by positivity, by linarith⟩) h1
    -- the target
    have hAj := arc_isArc hE hregs hG.htj
    have haj : E.M.key E.P.sheared (arcOf E.N E.r tj).s =
        E.M.key E.P.sheared ⟨c₃.nreg 81140, c₃.nreg 81141⟩ := by rw [h40, h41]
    have hAOK := hE.arcOK hG.hch hG.htj
    have htc : 0 < c₃.nreg 81141 ∨ c₃.nreg 81021 ≤ c₃.nreg 81140 :=
      far_range hE₃ (far := ⟨c₃.nreg 81140, c₃.nreg 81141⟩) (by show _ < n; rw [h40]; exact hAOK.se)
        fun C hC => by
          show |(E.M.pos E.P.sheared ⟨c₃.nreg 81140, c₃.nreg 81141⟩).2| < C.radius
          rw [h40, h41]; exact hAOK.sy C hC
    have hgood : ∀ g dX : ℕ, (g + dX) % n = X.edge →
        GoodCand E.M E.P.sheared (E.N.F E.M E.P.sheared) (reg E.r) ⟨(g + dX) % n, 0⟩ σ T ∧
        E.M.W.SideAttach (chordOf (E.M.pos E.P.sheared ⟨(g + dX) % n, 0⟩) σ T) ((g + dX) % n) 0 ∧
        E.M.W.SideAttach (chordOf (E.M.pos E.P.sheared ⟨(g + dX) % n, 0⟩) σ T) po tq ∧
        E.M.W.sidePt ((g + dX) % n) 0 ≠ E.M.W.sidePt po tq ∧
        ClosedArc (E.M.key E.P.sheared (arcOf E.N E.r ti).s)
          (E.M.key E.P.sheared (arcOf E.N E.r ti).e) ((((g + dX) % n : ℕ)) + 0) ∧
        CountOK E.M (E.N.F E.M E.P.sheared) (reg E.r) ((((g + dX) % n : ℕ)) + 0)
          (po + tq) := fun g dX h => by
      rw [h, ← hXX]
      exact ⟨hG.hgc, hG.hXA, hG.hOA, hG.hne, hG.hXi, hG.hcnt⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · refine htest reg hregs hG.hch X.edge (Or.inl ?_) hG.hVX σb hσb hGA
      rw [show c₃.nmem (prOf L i') = s from rfl, ← hdx, Nat.add_zero, Nat.mod_eq_of_lt hs]
    rcases (show d = Cα'.m ∨ d < Cα'.m by omega) with rfl | hdm
    · exact htest reg hregs hG.hch X.edge (Or.inr (Or.inl (by exact hdx.symm)))
        hG.hVX σb hσb hGA
    by_cases hone : Cα'.tpos J + Cα'.m ≤ 2 * Cα'.m
    · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hgood s d hdx
      obtain ⟨regα, Tα, hD⟩ := auto descGood_mk hE₃ hregs hG.hch (arc_isArc hE hregs hG.hti) hAj hG.hij hK
        hcnt hsetD hinB hin (d0 := 0) (g' := 6 + Cα'.tpos J) (by show s = s % E.M.W.n; rw [Nat.mod_eq_of_lt hs]) _ _ hd0 hdm hσb
        hdσ g1 g2 g3 g4 g5 hG.hXj
      exact auto hst1 hone reg _ _ _ _ d regα Tα
    · obtain ⟨hs1', hs2'⟩ := auto hst2
      set L₁ := 2 * Cα'.m - Cα'.tpos J with hL₁
      rcases (show d < L₁ ∨ d = L₁ ∨ L₁ < d by omega) with h1 | h1 | h1
      · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hgood s d hdx
        obtain ⟨regα, Tα, hD⟩ := auto descGood_mk hE₃ hregs hG.hch (arc_isArc hE hregs hG.hti) hAj
          hG.hij hK hcnt hsetD hinB hin (d0 := 0) (g' := 6 + Cα'.tpos J) (by show s = s % E.M.W.n; rw [Nat.mod_eq_of_lt hs]) _ _ hd0 h1 hσb
          hdσ g1 g2 g3 g4 g5 hG.hXj
        exact auto hs1' reg _ _ _ _ d regα Tα
      · subst h1
        exact htest reg hregs hG.hch X.edge (Or.inr (Or.inr ⟨by omega, by exact hdx.symm⟩))
          hG.hVX σb hσb hGA
      · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hgood _ _ (by rw [Nat.mod_add_mod, show s + L₁ + (d - L₁) = s + d by omega, hdx])
        obtain ⟨regα, Tα, hD⟩ := auto descGood_mk hE₃ hregs hG.hch (arc_isArc hE hregs hG.hti) hAj
          hG.hij hK hcnt hsetD hinB hin (g := (s + L₁) % n) (g' := 6) (L := Cα'.m - L₁) rfl _ _ _ _ hσb hdσ g1 g2 g3 g4 g5
          hG.hXj
        exact auto hs2' reg _ _ _ _ (d - L₁) regα Tα


/-- **Completeness of the search**: if the region has more exits than the full maps allow, the
pair runs set the flag. -/
theorem find_complete
    (hpd : ∀ i, i < kOf E → ∀ j, j < kOf E → PairDone E c₀ i j f)
    (hregs : E.M.NFRegs E.P.sheared E.N reg) (hfull : E.M.FullDegLe E.P.sheared E.D)
    (hdeg : E.D < E.M.deg (E.N.F E.M E.P.sheared) (reg E.r)) : f = 1 := by
  obtain ⟨X, σ, T, po, tq, ti, tj, hG⟩ := auto good_set
  have hk : kOf E = (E.N.region E.r).arcs.length := by unfold kOf; rw [ite_eq_right hG.hch]
  exact pair_complete hE hregs hG (hpd ti (by rw [hk]; exact hG.hti) tj (by rw [hk]; exact hG.htj))
