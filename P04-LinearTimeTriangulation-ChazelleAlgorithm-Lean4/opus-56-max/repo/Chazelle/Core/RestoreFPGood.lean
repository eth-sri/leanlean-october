module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFCover
public import Chazelle.Core.MergeAsmMath

/-!
# WP-E, the search: the obligations of the pieces

From the cutter's contract: the pieces tile the arc (`tile_of_cut`), a piece weighs at most the arc
(`piece_wt_le`), and every kind-1 piece meets `K1Hyp` (`k1hyp_of`), so every piece is `PieceGood`
for any piece bound `Kp` dominating the costs of its handlers (`pgood_of`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Programs SweepPrim
open Chazelle.Chain (sideInArc)
open DownHost

/-! ## The arcs of a region of a normal form -/

variable {M : Model} {Q : Polygon} {D r n t A L q i Kp : ℕ}

/-- **A region of a normal form has at most `D + 1` arcs** if its degree is at most `D`. -/
theorem region_arcs_le {N : NF} (hM : WalkAx M) (hNF : M.IsNF Q N)
 (hD : M.DegLe (N.F M Q) D) (hr : r < N.nRegions) :
    (N.region r).arcs.length ≤ D + 1 := by
  classical
  obtain ⟨hFam, -, -, reg, hRC, -, hArcs, hRg, -⟩ := hNF
  have hU := hRC.1 r hr
  set l := (N.region r).arcs
  set_f
  obtain ⟨hfin, hcard⟩ := hM.arcs_bound hFam.2.1 hFam.1 hU
  calc l.length = (f '' (↑l.toFinset)).ncard := by rw [(show Set.InjOn f (↑l.toFinset) by
                                                               intro j hj j' hj' he
                                                               have hj := List.mem_toFinset.1 hj
                                                               have hj' := List.mem_toFinset.1 hj'
                                                               obtain ⟨hjl, hjr⟩ := (hArcs.2.2.2 r hr j).1 hj
                                                               obtain ⟨hjl', hjr'⟩ := (hArcs.2.2.2 r hr j').1 hj'
                                                               exact auto hArcs.2.1 j j' hjl hjl' _ (congrArg Prod.fst he)).ncard_image, show l.length = (↑l.toFinset : Set ℕ).ncard by
                                                               rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup ((hRg r hr).2.2.1)]]
    _ ≤ {ab : ℝ × ℝ | M.IsArc (N.F M Q) (reg r) ab.1 ab.2}.ncard := Set.ncard_le_ncard (by
      rintro _ ⟨j, hj, rfl⟩
      have hj := List.mem_toFinset.1 hj
      obtain ⟨hjl, hjr⟩ := (hArcs.2.2.2 r hr j).1 hj
      have := (hArcs.1 j hjl).2
      grind) hfin
    _ ≤ M.deg (N.F M Q) (reg r) + 1 := hcard
    _ ≤ D + 1 := by have := hD _ hU; omega


/-! ## The tiling of an arc by its pieces -/

variable {E : FEnv} {c₀ : Config}

/-- The key of the start of piece `i` of the list at `L` in memory `m`. -/
noncomputable def psK (E : FEnv) (m : ℕ → ℕ) (L i : ℕ) : ℝ :=
  E.M.key E.P.sheared ⟨m (L + 1 + 7 * i + 0), m (L + 1 + 7 * i + 1)⟩

/-- The key of the end of piece `i`. -/
noncomputable def peK (E : FEnv) (m : ℕ → ℕ) (L i : ℕ) : ℝ :=
  E.M.key E.P.sheared ⟨m (L + 1 + 7 * i + 2), m (L + 1 + 7 * i + 3)⟩

theorem key_bounds {x : WPos} (hx : M.ProperPos Q n x)
    (he : x.edge < M.W.n) : 0 ≤ M.key Q x ∧ M.key Q x < M.W.n := by
  have : (x.edge : ℝ) + 1 ≤ M.W.n := by exact_mod_cast he
  rw [show M.key Q x = x.edge + M.param Q x from rfl]; constructor <;> linarith [hx.1, hx.2.1, (Nat.cast_nonneg x.edge : (0 : ℝ) ≤ x.edge)]

section
variable (hE : FGood E c₀)
include hE

/-- The arc `t` of the region is an arc of every region map of the normal form. -/
theorem arc_isArc {reg : ℕ → Set Point}
    (hregs : E.M.NFRegs E.P.sheared E.N reg) (ht : t < (E.N.region E.r).arcs.length) :
    E.M.IsArc (E.N.F E.M E.P.sheared) (reg E.r) (E.M.key E.P.sheared (arcOf E.N E.r t).s)
      (E.M.key E.P.sheared (arcOf E.N E.r t).e) := by
  obtain ⟨-, -, hArcs, -⟩ := hregs
  set j := (E.N.region E.r).arcs.getD t 0 with hjdef
  obtain ⟨hj, hjr⟩ := auto (hArcs.2.2.2 E.r hE.hr j).1
  have := (hArcs.1 j hj).2
  rw [hjr] at this
  exact this

/-- The ends of an arc of a region with an exit chord differ. -/
theorem arc_ne (hch : (E.N.region E.r).chords ≠ [])
    (ht : t < (E.N.region E.r).arcs.length) :
    E.M.key E.P.sheared (arcOf E.N E.r t).s ≠ E.M.key E.P.sheared (arcOf E.N E.r t).e := by
  obtain ⟨reg, hregs⟩ := nfregs_of hE
  obtain ⟨-, -, -, -, hc, -⟩ := auto arc_isArc
  rcases hc with ⟨-, -, h⟩ | ⟨hF, -⟩
  · omega
  · exfalso
    obtain ⟨-, -, -, hRg⟩ := hregs
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hch
    obtain ⟨hi', -⟩ := ((hRg E.r hE.hr).1 i).1 hi
    have : (E.N.chord i).toSet E.M E.P.sheared ∈ E.N.F E.M E.P.sheared := ⟨E.N.chord i, by
        unfold NF.chord
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
        grind, rfl⟩
    grind

/-- **The pieces of the cut of arc `t` tile it.** -/
theorem tile_of_cut (hch : (E.N.region E.r).chords ≠ [])
    (ht : t < (E.N.region E.r).arcs.length) {m : ℕ → ℕ}
    (hcp : CutPost E (E.M.normOf E.P.sheared (arcOf E.N E.r t).s)
      (E.M.normOf E.P.sheared (arcOf E.N E.r t).e) m A L) :
    Tile E.M.W.n (E.M.key E.P.sheared (arcOf E.N E.r t).s) (E.M.key E.P.sheared (arcOf E.N E.r t).e)
      (m L) (psK E m L) (peK E m L) := by
  obtain ⟨reg, hregs⟩ := nfregs_of hE
  obtain ⟨ha0, ha1, hb0, hb1, -⟩ := auto arc_isArc
  have hAi := hE.arcOK hch ht
  obtain ⟨-, -, hq1, hk0, hkq, hcons, hin, -, -, hpos, -⟩ := hcp
  have kv := (normOf_facts hAi.ep).2.2.2.1
  refine ⟨by grind, by grind, arc_ne hE hch ht, hq1, fun i hi => ?_, fun i hi => ?_,
    ?_, ?_, hcons, fun i hi => ?_⟩
  · grind [psK, key_bounds]
  · grind [key_bounds, peK]
  · exact hk0.trans ((normOf_facts hAi.sp).2.2.2.1)
  · exact hkq.trans kv
  · have := hin i hi
    dsimp only at this
    rw [kv] at this
    exact this

end

/-- **A piece weighs at most its arc.** -/
theorem piece_wt_le {n a b : ℝ} {s e : ℕ → ℝ} (hn : n = M.W.n)
    (h : Tile n a b q s e) (hi : i < q) : M.arcWt (s i) (e i) ≤ M.arcWt a b := by
  refine Set.ncard_le_ncard (fun p hp => ?_) (auto (Set.finite_Iio M.W.n).subset)
  obtain ⟨hp, hc, τ, h0, h1, hin⟩ := hp
  have_hpn
  exact ⟨hp, hc, τ, h0, h1, auto tile_inner⟩


/-! ## A kind-1 piece -/

theorem arcWt_le_size (M : Model) (a b : ℝ) : M.arcWt a b ≤ M.size :=
  auto Set.ncard_le_ncard _ (auto (Set.finite_Iio M.W.n).subset)

section
variable (hE : FGood E c₀)
include hE

theorem qof_simple : E.P.sheared.Simple :=
  (shearInvariance E.P.epsOf E.P).1 hE.hG.1

/-- **The facts of a kind-1 piece**, from the cutter's contract. -/
theorem k1hyp_of (hch : (E.N.region E.r).chords ≠ [])
    (ht : t < (E.N.region E.r).arcs.length) {c' : Config} (hI' : FInv E.W c₀ c')
    (hcp : CutPost E (E.M.normOf E.P.sheared (arcOf E.N E.r t).s)
      (E.M.normOf E.P.sheared (arcOf E.N E.r t).e) c'.nmem (c'.nreg ALLOC) L)
 (hi : i < c'.nmem L) (hk : c'.nmem (prOf L i + 4) = 1) :
    ∃ Hs Cα N γ', K1Hyp (E.re c') c' (prOf L i) Hs Cα N γ' ∧ γ' ≤ E.H E.γ ∧ Cα.m ≤ E.γ := by
  have hT := auto tile_of_cut
  obtain ⟨hLq, -, -, -, -, -, -, -, hk1w, hpos, -⟩ := hcp
  obtain ⟨hwf, Hs, Cα, N, hCD, hNW, ⟨γ', hγ', hcan⟩, -, hwt, hPW, hQ, hdir⟩ := hk1w i hi hk
  obtain ⟨-, -, hs, -⟩ := hpos i hi
  obtain ⟨h0, h3, -, he, -⟩ := hPW
  have hWh := hE.hWh
  have_hQn_2
  have hmP : Cα.m < E.P.n := by have := Cα.m_lt; grind
  set n := E.M.W.n
  set s := c'.nmem (L + 1 + 7 * i + 0)
  -- the weight of the piece
  have hwt' : E.M.arcWt s (((s + Cα.m) % n : ℕ)) = Cα.m := by
    have e1 : E.M.key E.P.sheared ⟨c'.nmem (L + 1 + 7 * i + 0), c'.nmem (L + 1 + 7 * i + 1)⟩ = s := by
      simp only at h0; rw [h0]; exact key_vtx' _ _ _
    have e2 : E.M.key E.P.sheared ⟨c'.nmem (L + 1 + 7 * i + 2), c'.nmem (L + 1 + 7 * i + 3)⟩ =
        (((s + Cα.m) % n : ℕ)) := by
      simp only at h3 he; rw [h3, he]; exact key_vtx' _ _ _
    grind
  have hmn : Cα.m < n := by
    rcases_kind_3
    · have h1 := arcWt_le_size E.M s (((s + Cα.m) % n : ℕ))
      rw [hwt'] at h1
      have h2 : E.M.size = 2 * C.m := by rw [hM]; exact MergeAsm.chainModel_size C
      have h3 : n = 2 * C.m + 7 := by show E.M.W.n = _; rw [hM]; exact chainModel_n C
      omega
    · have : n = E.P.n := by
        grind [Polygon.n, Polygon.interiorModel, Polygon.interiorWalk]
      omega
  have hm1 := Cα.one_le
  -- the piece's chain lies on the model's chain
  have hsub : ∀ C : Chain, E.M = C.model → Cα.set ⊆ C.set := fun C hM => by
    have hc := counted_of_wt hs (by omega) hmn hwt'
    have hdir' := hdir
    rw [show n = C.model.W.n by grind] at hdir'
    rw [hM] at hc hdir'
    exact piece_set_sub hdir' hc
  -- the weight bound
  obtain ⟨hB7, hcb, -⟩ := nf_bounds hNW
  have hAW := hI'.hw.1 ALLOC
  refine ⟨Hs, Cα, N, γ', ⟨?_, hCD, hwf, hNW, hcan, hQ, hdir, hs, hmn, fun C hM => ?_, ?_, ?_, ?_⟩,
    hγ', by
      have h1 := piece_wt_le rfl hT hi
      have h2 : E.M.arcWt (psK E c'.nmem L i) (peK E c'.nmem L i) = Cα.m := hwt
      have h3 := (hE.arcOK hch ht).wt
      omega⟩
  · grind
  · show E.M.pos E.P.sheared ⟨s, 0⟩ ∈ C.set
    rw [show E.M.pos E.P.sheared ⟨s, 0⟩ = E.M.W.vtx s by
        rw [pos_eq_sidePt, param_vtx, Chazelle.Chain.sidePt_zero]]
    have hs0 : (s + 0) % n = s := by rw [Nat.add_zero, Nat.mod_eq_of_lt hs]
    rcases hdir with hu | hd
    · rw [← hs0, hu 0 (Nat.zero_le _)]; exact hsub C hM (Cα.vertex_mem_set (Nat.zero_le _))
    · rw [← hs0, hd 0 (Nat.zero_le _)]; exact hsub C hM (Cα.vertex_mem_set (Nat.sub_le _ _))
  · grind [FEnv.re]
  · intro r hr
    have := region_arcs_le (walkAx_of_goodModel (Or.inl ⟨Cα, by grind [qof_simple], rfl⟩)) hcan.1 hcan.2.1 hr
    grind [FEnv.re]
  · show 4 * Nat.clog 2 (N.nChords + 1) + 1 + 1 ≤ E.W
    have hcl : Nat.clog 2 (N.nChords + 1) ≤ N.nChords :=
      Nat.clog_le_of_le_pow Nat.lt_two_pow_self
    rcases Nat.lt_or_ge N.nChords 2 with h | h
    · omega
    · have := auto hcb (N.nChords - 1)
      omega


/-- **Every piece of the cut of an arc is good** for a piece bound `Kp` dominating the handlers. -/
theorem pgood_of (hch : (E.N.region E.r).chords ≠ [])
    (ht : t < (E.N.region E.r).arcs.length) (hk0 : k0K E ≤ Kp)
    (hk1 : ∀ (Cα : Chain) (N : NF) (γ' : ℕ), Cα.P = E.P.sheared →
      IsCanonicalNF Cα.model E.P.sheared N γ' 4 → γ' ≤ E.H E.γ → Cα.m ≤ E.γ →
      k1K E Cα N ≤ Kp) :
    PGood E c₀ Kp t := by
  intro c' hI' hcp i hi
  have hcp' := hcp
  obtain ⟨hLq, -, -, -, -, -, -, -, -, hpos, -⟩ := hcp'
  refine ⟨by grind, (hpos i hi).2.2.1, hk0, fun hk => ?_⟩
  obtain ⟨Hs, Cα, N, γ', hK, hγ', hm⟩ := auto k1hyp_of
  exact ⟨Hs, Cα, N, γ', hK, hk1 Cα N γ' hK.hQ hK.hcan hγ' hm⟩
