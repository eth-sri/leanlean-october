module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFNode
public import Chazelle.Core.RestoreNodeGend
public import Chazelle.Core.RestoreNodeArr
public import Chazelle.Core.RestoreNodeChild
public import Chazelle.Core.RestoreDescGeo
public import Chazelle.Core.GranNF

/-!
# WP-E, the search: the decision at a node of the descent

`DescGood`: the facts of a stretch of a kind-1 piece that the descent's completeness reads (the
region and its arcs `A_i ∋` stretch, `A_j`, the good vertex `X` at offset `dX` with its good
chord, the target region `T` of the piece's normal form faced just after `X`).
`end_info`: what a node end test that did not succeed tells (in offsets).
`node_dec`: after a node run that did not succeed, the chosen child is above `T`.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideLeft sideInArc)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Geometry (lerp)
open WalkEmbed (off off_nonneg off_lt off_key off_key')

variable {e d h p a b dX T s σ pE pO Dα Bα k : ℕ} {t t' ai bi aj bj tE tO L₀ : ℝ} {Nα : NF}
  {reg regα : ℕ → Set Point} {cs c' : Config}

/-- A vertex of the side walk of a chain inside the open box is a point of the chain. -/
theorem walk_vtx_box (C : Chain) (β : Bool) (he : e < (C.sideWalk β).n)
    (hb : |((C.sideWalk β).vtx e).2| < C.radius) : (C.sideWalk β).vtx e ∈ C.set := by
  rw [Chain.sideWalk_n] at he
  by_cases h6 : 6 ≤ e
  · obtain ⟨i, rfl⟩ : ∃ i, e = i + 6 := ⟨e - 6, by omega⟩
    rwd [C.sideWalk_vtx_tour]
    exact C.vertex_mem_set (C.sideIdx_le β i)
  · exfalso
    replace hb : True ∧ |((C.sideWalk β).vtx e).2| < C.radius := by grind
    interval_cases e
    · rw [C.sideWalk_vtx_zero] at hb
      grind [Chain.slitTop]
    · rw [C.sideWalk_vtx_one] at hb
      grind
    · rw [C.sideWalk_vtx_two] at hb
      grind
    · rw [C.sideWalk_vtx_three] at hb
      grind
    · rw [C.sideWalk_vtx_four] at hb
      grind
    · rw [C.sideWalk_vtx_five] at hb
      grind [Chain.slitTop]

variable {E : FEnv} {c₀ : Config} {Cα : Chain} {g g' L : ℕ}

/-- **A far point inside the box is in the vertex range** (or not a vertex). -/
theorem far_range (hE : FGood E c₀) {far : WPos} (hfe : far.edge < E.M.W.n)
    (hb : ∀ C : Chain, E.M = C.model → |(E.M.pos E.P.sheared far).2| < C.radius) :
    0 < far.hgt ∨ c₀.nreg 81021 ≤ far.edge := by
  rcases Nat.eq_zero_or_pos far.hgt with h0 | h0
  · right
    refine (hE.hvc _ hfe fun C hC => ?_).1
    have hb' := hb C hC
    rw [show far = ⟨far.edge, 0⟩ by rw [← h0]] at hb'
    rw [show ∀ M' : Model, M'.pos E.P.sheared ⟨far.edge, 0⟩ = M'.W.vtx far.edge from fun M' => by
        rw [pos_eq_sidePt]; grind [Polygon.sidePt, Model.param]] at hb' ⊢
    revert hb' hfe
    rw [hC]
    intro hfe hb'
    exact auto walk_vtx_box C
  omega

/-- The host parameter and point of a node chord end's candidate. -/
theorem end_param (hS : Stretch E.M Cα g g' L) (hd : d < L)
    (hpe : PosOK Cα E.P.sheared E.P.n ⟨g' + d, h + 1⟩) :
    E.M.param E.P.sheared ⟨(g + d) % E.M.W.n, endCode Cα E.P.sheared (g' + d) (h + 1)⟩ =
      Cα.model.param E.P.sheared ⟨g' + d, h + 1⟩ ∧
    E.M.pos E.P.sheared ⟨(g + d) % E.M.W.n, endCode Cα E.P.sheared (g' + d) (h + 1)⟩ =
      Cα.model.pos E.P.sheared ⟨g' + d, h + 1⟩ := by
  set t := Cα.model.param E.P.sheared ⟨g' + d, h + 1⟩ with ht
  obtain ⟨-, ⟨ht0, -⟩, -⟩ := hpe
  rw [endM_param hS hd, endM_pos hS hd]
  unfold endCode
  split_ifs with hk
  · grind
  · have h0 : t = 0 := by
      grind [Model.key, Model.param]
    grind [Model.pos, Model.param]

/-- The code of an end is `0` iff its parameter is `0`. -/
theorem endCode_zero :
    endCode Cα E.P.sheared p (h + 1) = 0 ↔ ¬ 0 < Cα.model.param E.P.sheared ⟨p, h + 1⟩ := by
  grind [endCode, Model.key, Model.param]

theorem nat_add_frac (ht0 : 0 ≤ t) (ht1 : t < 1) (ht0' : 0 ≤ t')
    (ht1' : t' < 1) (h : a + t = b + t') : a = b ∧ t = t' := by
  have h1' : a < b + 1 := by exact_mod_cast (show (a : ℝ) < b + 1 by linarith)
  have h2' : b < a + 1 := by exact_mod_cast (show (b : ℝ) < a + 1 by linarith)
  grind

/-- **The facts of a stretch of a kind-1 piece** that the completeness of the descent reads:
the region `reg E.r` with the arc `A_i = (ai, bi)` containing the open stretch and the target arc
`A_j = (aj, bj)`, the good vertex `X` at the offset `dX` with its good chord, and the region `T`
of the piece's normal form faced just after `X`. -/
structure DescGood (E : FEnv) (c₀ : Config) (Cα : Chain) (Nα : NF) (g g' L : ℕ)
    (reg : ℕ → Set Point) (ai bi aj bj : ℝ) (dX : ℕ) (regα : ℕ → Set Point) (T : ℕ) : Prop where
  hregs : E.M.NFRegs E.P.sheared E.N reg
  hch : (E.N.region E.r).chords ≠ []
  hAi : E.M.IsArc (E.N.F E.M E.P.sheared) (reg E.r) ai bi
  hAj : E.M.IsArc (E.N.F E.M E.P.sheared) (reg E.r) aj bj
  hij : ai ≠ aj
  hAin : ∀ d, d < L → ∀ t : ℝ, 0 ≤ t → t < 1 → 0 < (d : ℝ) + t →
    sideInArc ai bi ((((g + d) % E.M.W.n : ℕ) : ℝ) + t)
  hcnt : ∀ d, d < L → InRange c₀ ((g + d) % E.M.W.n)
  hsetD : ∀ x ∈ Cα.set, x ∉ E.M.D
  hinB : ∀ C : Chain, E.M = C.model → Cα.set ⊆ C.set
  hX0 : 0 < dX
  hXL : dX < L
  hgX : ∃ σb, σb ≤ 1 ∧ GoodAt E reg ((g + dX) % E.M.W.n) σb
  hXc : ∃ (ex : Set Point) (px' : ℕ) (tx' : ℝ), ex ∈ E.M.Adm ∧
    E.M.W.SideAttach ex ((g + dX) % E.M.W.n) 0 ∧ E.M.W.SideAttach ex px' tx' ∧
    E.M.W.sidePt ((g + dX) % E.M.W.n) 0 ≠ E.M.W.sidePt px' tx' ∧
    ClosedArc ai bi ((((g + dX) % E.M.W.n : ℕ) : ℝ) + 0) ∧ ClosedArc aj bj (px' + tx') ∧
    CountOK E.M (E.N.F E.M E.P.sheared) (reg E.r) ((((g + dX) % E.M.W.n : ℕ) : ℝ) + 0)
      (px' + tx')
  hregsα : Cα.model.NFRegs E.P.sheared Nα regα
  hRT : ∃ D, Dec.RecTree Nα D
  hT : T < Nα.nRegions
  hfT : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Cα.model.Faces (g' + dX) ε (regα T)

section
variable (hE : FGood E c₀)
include hE

/-- **What a node end test that did not succeed tells**, in offsets of the stretch (`dE`: the
offset of the end in `Cα`'s walk). -/
theorem end_info (hS : Stretch E.M Cα g g' L) (hGα : Cα.model.GoodModel)
    (hD : DescGood E c₀ Cα Nα g g' L reg ai bi aj bj dX regα T)
 (hR : EndRes E c₀ Cα s p σ cs c')
    (h30 : cs.nreg 81130 = g) (h31 : cs.nreg 81131 = g') (h35 : cs.nreg 81135 = g' + L)
 (hp : cs.nreg p = pE) (h55 : cs.nreg 81155 = h + 1)
    (hpe : PosOK Cα E.P.sheared E.P.n ⟨pE, h + 1⟩)
 (htE : tE = Cα.model.param E.P.sheared ⟨pE, h + 1⟩)
    {c : Set Point} (hcA : c ∈ Cα.model.Adm)
    (hAE : Cα.model.W.SideAttach c pE tE)
 (hAO : Cα.model.W.SideAttach c pO tO)
 (hL₀ : 0 < L₀)
    (hceq : c = Chazelle.segment (Cα.model.W.sidePt pE tE)
      (rayPt (Cα.model.W.sidePt pE tE) (dirOf σ) L₀))
    (hoO : rayPt (Cα.model.W.sidePt pE tE) (dirOf σ) L₀ = Cα.model.W.sidePt pO tO)
    (hkopen : ∀ s ∈ Ioo 0 1, lerp (Cα.model.W.sidePt pE tE)
      (rayPt (Cα.model.W.sidePt pE tE) (dirOf σ) L₀) s ∈ Cα.dom)
    (hJ : aj = E.M.key E.P.sheared ⟨cs.nreg 81140, cs.nreg 81141⟩)
    (hJr : 0 < cs.nreg 81141 ∨ c₀.nreg 81021 ≤ cs.nreg 81140)
    (hf0 : cs.nreg 81007 = 0) (hf1 : c'.nreg 81007 ≠ 1) :
    (c'.nreg s = 1 ↔ (0 < off Cα.model.W.n g' (pE + tE) ∧
      off Cα.model.W.n g' (pE + tE) < L)) ∧
    off Cα.model.W.n g' (pE + tE) ≠ dX ∧
    (0 < off Cα.model.W.n g' (pE + tE) → off Cα.model.W.n g' (pE + tE) < L →
      g' ≤ pE ∧ c'.nreg (s + 5) = 1 ∧ c'.nreg (s + 1) = (g + (pE - g')) % E.M.W.n ∧
      SweepPrim.BitIs c' (s + 7) (0 < tE) ∧
      ∃ α : ℝ, 0 ≤ α ∧ (0 < α → α < L → α = off Cα.model.W.n g' (pO + tO)) ∧
        (off Cα.model.W.n g' (pO + tO) ≠ dX →
          GEnd L (off Cα.model.W.n g' (pE + tE)) α (c'.nreg (s + 6) = 1) dX ∧
          ∀ u, u < L → (sideInArc (E.M.key E.P.sheared ⟨c'.nreg (s + 1), c'.nreg (s + 2)⟩)
            (E.M.key E.P.sheared ⟨c'.nreg (s + 3), c'.nreg (s + 4)⟩)
            (((g + u) % E.M.W.n : ℕ)) ↔
            sideInArc (off Cα.model.W.n g' (pE + tE)) α u))) := by
  have hn : 0 < E.M.W.n := by have := hS.hg; omega
  have hM := walkAx_of_goodModel hE.hGM
  have hσ' := dirOf_pm σ
  have hpe' := hpe
  obtain ⟨hpn, ⟨ht0, ht1, -⟩, -⟩ := hpe'
  replace hpn : pE < Cα.model.W.n := hpn
  rw [← htE] at ht0 ht1
  obtain ⟨Rb, Rp, R3, R4, R5, R6, -⟩ := hR
  rw [h31, hp, h35, h55, key_pz, ← htE] at Rb
  have hin : c'.nreg s = 1 ↔ (0 < off Cα.model.W.n g' (pE + tE) ∧
      off Cα.model.W.n g' (pE + tE) < L) := by
    rw [Rb.2]; exact auto inE_iff
  -- the end in the stretch
  have hst : 0 < off Cα.model.W.n g' (pE + tE) → off Cα.model.W.n g' (pE + tE) < L →
      ∃ d, pE = g' + d ∧ d < L ∧ (tE = 0 → 1 ≤ d) ∧ off Cα.model.W.n g' (pE + tE) = d + tE ∧
        c'.nreg s = 1 ∧ eMof E cs p = (g + d) % E.M.W.n := by
    intro a b
    obtain ⟨i1⟩ := auto (auto inE_iff).2
    refine ⟨pE - g', by omega, by omega, by grind, ?_,
      by grind, by grind [eMof]⟩
    have e := auto endα_off hS (d := pE - g')
    rw [show g' + (pE - g') = pE by omega] at e
    omega
  -- the end is not the good vertex
  have hcode : ∀ d, pE = g' + d → tE = 0 → endCode Cα E.P.sheared (cs.nreg p) (cs.nreg 81155) = 0 :=
    by grind [endCode_zero]
  have hne : off Cα.model.W.n g' (pE + tE) ≠ dX := by
    intro hx
    have hX0 : (0 : ℝ) < dX := by exact_mod_cast hD.hX0
    have hXL : (dX : ℝ) < L := by exact_mod_cast hD.hXL
    obtain ⟨d, rfl, hd, -, ho, hs1⟩ := auto hst
    rw [ho] at hx
    obtain ⟨rfl, h0⟩ := auto nat_add_frac (a := d) (b := dX) ht0 ht1 le_rfl one_pos
    grind [DescGood.hch, DescGood.hgX, DescGood.hregs, DescGood.hcnt]
  refine ⟨hin, hne, fun a b => ?_⟩
  obtain ⟨d, rfl, hd, htd, ho, hs1, heM⟩ := hst a b
  have hdn : d < E.M.W.n := by have := hS.hLn; omega
  have hdt : 0 < d + tE := by
    grind
  obtain ⟨ct, ct', hTO, i60, i61, i63, e3, e4, ev, efl⟩ := R4 hs1 (by grind [DescGood.hcnt]) hf0
  rw [heM] at i60
  rw [hp, h55] at i61
  have hpar := auto end_param
  rw [← htE] at hpar
  have hx : (⟨ct.nreg 81060, ct.nreg 81061⟩ : WPos) =
      ⟨(g + d) % E.M.W.n, endCode Cα E.P.sheared (g' + d) (h + 1)⟩ := by grind
  obtain ⟨-, -, hcl⟩ := hTO
  obtain ⟨-, hex, hcomp⟩ := hcl reg hD.hregs
  rw [hx, i63] at hex hcomp
  have hz : E.M.pos E.P.sheared ⟨(g + d) % E.M.W.n, endCode Cα E.P.sheared (g' + d) (h + 1)⟩ =
      E.M.W.sidePt ((g + d) % E.M.W.n) tE := by
    show E.M.W.sidePt ((g + d) % E.M.W.n) (E.M.param E.P.sheared _) = _
    grind
  have hkx : E.M.key E.P.sheared ⟨(g + d) % E.M.W.n, endCode Cα E.P.sheared (g' + d) (h + 1)⟩ =
      (((g + d) % E.M.W.n : ℕ)) + tE := by
    grind [Model.key]
  rw [hz, hpar.1] at hex hcomp
  have hza : E.M.W.sidePt ((g + d) % E.M.W.n) tE = Cα.model.W.sidePt (g' + d) tE := by
    rw [hS.hA.sidePt_eq hd tE, hS.mod' hd.le]
  rw [← hza] at hceq hoO hkopen
  have haC := auto hS.memM
  have hAM :=
    (auto hS.hA.sideAttach_iff hn _ hd htd c).2
      (by rw [hS.mod' hd.le]; omega)
  have hsec := attach_ray_left hAM hσ' hL₀ hceq
  obtain ⟨T', hT', hdom', hout', hadm', hnS', hsub'⟩ := inner_exit hE.hGM hE.hNF.1
    (hD.hregs.1.1 _ hE.hr) hD.hAi (Nat.mod_lt _ hn) ht0 ht1 (auto hD.hAin d hd tE) hσ' hsec
    fun C hC => C.snd_le_top_of_mem_set (hD.hinB C hC haC)
  obtain ⟨h10, h11⟩ := auto hcomp hsec hD.hch T'
  obtain ⟨T'', hT'', hstr, hposf, hfe, hfp, hadm'', hA1, hA2, hiff⟩ := hex h10 h11
  have hdomM : ∀ t, 0 < t → t < T'' →
      rayPt (E.M.W.sidePt ((g + d) % E.M.W.n) tE) (dirOf σ) t ∈ E.M.D :=
    fun t h0 h1 => (Chazelle.Chain.regionsIn_subset (hD.hregs.1.1 _ hE.hr) (hstr t h0 h1)).1
  -- valid
  have hrange := far_range hE hfe fun C hC => by
    rw [hposf, rayPt_snd]; exact (C.set_subset_box (hD.hinB C hC haC)).2
  have hv := ev.2 ⟨h10, h11, hrange⟩
  have hbad : ¬ CountOK E.M (E.N.F E.M E.P.sheared) (reg E.r)
      ((((g + d) % E.M.W.n : ℕ)) + tE)
      ((ct'.nreg 83012) + E.M.param E.P.sheared ⟨ct'.nreg 83012, ct'.nreg 83013⟩) :=
    fun hc => hf1 (efl (hiff.2 (by rwa [hkx])))
  obtain ⟨α0, αarr⟩ := auto arrival_off hS (walkAx_of_goodModel hGα) hcA hAO haC hσ' hL₀ hceq hoO hkopen
    hD.hsetD
  obtain ⟨Rp1, Rp2, Rp7⟩ := Rp hs1
  rw [heM] at Rp1
  rw [hp, h55] at Rp2
  rw [hp, h55, key_pz, ← htE] at Rp7
  refine ⟨by omega, hv, by rw [Rp1, show g' + d - g' = d by omega], Rp7, off E.M.W.n g ((ct'.nreg 83012) +
    E.M.param E.P.sheared ⟨ct'.nreg 83012, ct'.nreg 83013⟩), α0, αarr,
    fun hOX => ?_⟩
  obtain ⟨ex, px', tx', hex', hX, hX', hXX', hkxa, hkx', hgood⟩ := hD.hXc
  have hXn : dX < E.M.W.n := by have := hD.hXL; have := hS.hLn; omega
  have hxa : ((((g + dX) % E.M.W.n : ℕ)) + 0) ≠ (((g + d) % E.M.W.n : ℕ)) + tE := by
    intro he
    obtain ⟨e1, e2⟩ := nat_add_frac le_rfl one_pos ht0 ht1 he
    have := WalkEmbed.add_mod_inj hXn hdn e1
    grind
  have hxa' : ((((g + dX) % E.M.W.n : ℕ)) + 0) ≠
      (ct'.nreg 83012) + E.M.param E.P.sheared ⟨ct'.nreg 83012, ct'.nreg 83013⟩ := by
    intro he
    have hα : off E.M.W.n g ((ct'.nreg 83012) +
        E.M.param E.P.sheared ⟨ct'.nreg 83012, ct'.nreg 83013⟩) = dX := by
      rw [← he, auto off_key hS.hg, add_zero]
    have hX0 : (0 : ℝ) < dX := by exact_mod_cast hD.hX0
    have hXL : (dX : ℝ) < L := by exact_mod_cast hD.hXL
    grind
  obtain ⟨-, -, hside, hrot⟩ := auto end_gend hS (walkAx_of_goodModel hGα) hM hE.hNF.1.1
    (family_ne hE.hNF hE.hr hD.hch) hD.hAi hD.hAj hD.hij hcA hAO hd ht0 ht1 hσ' hL₀ hceq hoO
    hkopen hD.hsetD hT'' hdomM hposf hadm'' hA1 hA2 (auto hD.hAin d hd tE) hbad hex'
    hD.hXL
  rw [e3, e4, heM, hp, h55, ← hJ, hkx] at R6
  refine ⟨fun _ => by rw [ho]; exact hside.trans (R6 hv hJr).symm, fun u hu => ?_⟩
  rw [Rp1, Rp2, hkx, e3, e4, ho]
  exact hrot u hu

/-- **The decision at a node**: after a node run at chord `k` that set no success, the chosen
child is above the target region `T` (which is below the node). -/
theorem node_dec {Hα : Host}
    (hP : PCtx E c₀ Cα Hα Nα g g' L Dα Bα) {c : Config} (hR : SRegs c g g' L Dα Bα)
    (hD : DescGood E c₀ Cα Nα g g' L reg ai bi aj bj dX regα T)
    (hJ : aj = E.M.key E.P.sheared ⟨c.nreg 81140, c.nreg 81141⟩)
    (hJr : 0 < c.nreg 81141 ∨ c₀.nreg 81021 ≤ c.nreg 81140) (hw : FWin E c)
 (hk : k < Nα.nChords) (hb : Nα.Below (2 * k) T)
    (hraw : NodeRaw E c₀ Cα Nα k c c') (hf : c'.nreg 81007 = 0) :
    Nα.Below (c'.nreg 81150) T := by
  obtain ⟨c₁, c₂, c₃, c₄, ⟨u52, u53, u54, u55, F1⟩, fl₁, R₂, f₂, m₂, hw₂, R₃, f₃, m₃, x81, xC, xAll,
    fl₄, hch, fl'⟩ := hraw
  obtain_r30
  have hS := hP.hS
  have hgL := hS.hgL
  have_hsimp_2
  have hGα : Cα.model.GoodModel := Or.inl (by grind)
  have hMα := walkAx_of_goodModel hGα
  obtain ⟨hpA, hpB⟩ := chord_posOK hsimp hP.hNα hk
  have hat := hP.hNα.2.2.1 k hk
  -- flags
  have f2 : c₂.nreg 81007 = 0 := by
    have := hw₂.1
    grind
  have g2 : agreesOn q c₂ c₁, 81100 ≤ q → q ≤ 81159 :=
    by grind
  have g3 : agreesOn q c₃ c₂, 81100 ≤ q → q ≤ 81169 :=
    by grind
  have a31 : c₁.nreg 81131 = g' := by grind
  have a32 : c₁.nreg 81132 = L := by grind
  have a35 : c₁.nreg 81135 = g' + L := by grind
  have a40 : c₁.nreg 81140 = c.nreg 81140 := by grind
  have a41 : c₁.nreg 81141 = c.nreg 81141 := by grind
  have b31 : c₂.nreg 81131 = g' := by grind
  have b32 : c₂.nreg 81132 = L := by grind
  have b35 : c₂.nreg 81135 = g' + L := by grind
  have b40 : c₂.nreg 81140 = c.nreg 81140 := by grind
  have b41 : c₂.nreg 81141 = c.nreg 81141 := by grind
  have b53 : c₂.nreg 81153 = (Nα.chord k).lp := by grind
  have b54 : c₂.nreg 81154 = (Nα.chord k).rp := by grind
  have d30 : c₃.nreg 81130 = g := by grind
  have d31 : c₃.nreg 81131 = g' := by grind
  have d32 : c₃.nreg 81132 = L := by grind
  have d53 : c₃.nreg 81153 = (Nα.chord k).lp := by grind
  have d54 : c₃.nreg 81154 = (Nα.chord k).rp := by grind
  -- the chord
  have hcA := hP.hNα.1.2.1 ⟨_, Dec.chord_mem hk, rfl⟩
  have hne := Gran.lpt_ne_rpt hP.hNα hMα hk
  obtain ⟨hseg, hy, hopen, -⟩ := hMα.attach_seg hcA hat.1 hat.2 hne
  set A := Cα.model.W.sidePt (Nα.chord k).lp
    (Cα.model.param E.P.sheared (Nα.chord k).lpos) with hAdef
  set B := Cα.model.W.sidePt (Nα.chord k).rp
    (Cα.model.param E.P.sheared (Nα.chord k).rpos) with hBdef
  have hAB1 : A.1 < B.1 := by
    have h1 : A.1 ≤ B.1 := hat.2.2.2.2.1.2.1
    grind
  have hrA : rayPt A (dirOf 1) (B.1 - A.1) = B := by
    grind [dirOf]
  have hrB : rayPt B (dirOf 0) (B.1 - A.1) = A := by
    grind [dirOf]
  have EA := end_info hE hS hGα hD R₂ (by grind) a31 a35 u53 u55 hpA
    rfl hcA hat.1 hat.2 (by linarith)
    (by show _ = Chazelle.segment A (rayPt A (dirOf 1) (B.1 - A.1)); grind) hrA
    (by show ∀ s ∈ Ioo 0 1, lerp A (rayPt A (dirOf 1) (B.1 - A.1)) s ∈ Cα.dom
        rwa [hrA]) (by grind)
    (by grind) (by
      have := hw.1
      grind) (by omega)
  have EB := end_info hE hS hGα hD R₃ (by grind) b31 b35 b54 (by grind) hpB
    rfl hcA hat.2 hat.1 (by linarith)
    (by show _ = Chazelle.segment B (rayPt B (dirOf 0) (B.1 - A.1))
        rw [hrB, Chazelle.Geometry.segment_comm]; omega) hrB
    (by show ∀ s ∈ Ioo 0 1, lerp B (rayPt B (dirOf 0) (B.1 - A.1)) s ∈ Cα.dom
        rw [hrB]; exact WalkAx.open_rev hopen) (by grind) (by grind) f2
    (by omega)
  simp only [Nat.reduceAdd] at EA EB
  have tA0 : 0 ≤ Cα.model.param E.P.sheared (Nα.chord k).lpos := hpA.2.1.1
  have tA1 : Cα.model.param E.P.sheared (Nα.chord k).lpos < 1 := hpA.2.1.2.1
  have tB0 : 0 ≤ Cα.model.param E.P.sheared (Nα.chord k).rpos := hpB.2.1.1
  have tB1 : Cα.model.param E.P.sheared (Nα.chord k).rpos < 1 := hpB.2.1.2.1
  have hpAn : (Nα.chord k).lp < Cα.model.W.n := hpA.1
  have hpBn : (Nα.chord k).rp < Cα.model.W.n := hpB.1
  set tA : ℝ := Cα.model.param E.P.sheared ⟨(Nα.chord k).lp, (Nα.chord k).h + 1⟩ with htA
  set tB : ℝ := Cα.model.param E.P.sheared ⟨(Nα.chord k).rp, (Nα.chord k).h + 1⟩ with htB
  replace tA0 : 0 ≤ tA := tA0
  replace tA1 : tA < 1 := tA1
  replace tB0 : 0 ≤ tB := tB0
  replace tB1 : tB < 1 := tB1
  set da : ℝ := off Cα.model.W.n g' ((Nα.chord k).lp + tA) with hda
  set db : ℝ := off Cα.model.W.n g' ((Nα.chord k).rp + tB) with hdb
  obtain ⟨inA, neA, stA⟩ := EA
  obtain ⟨inB, neB, stB⟩ := EB
  have offE : ∀ (p : ℕ) (t : ℝ), p < Cα.model.W.n → 0 ≤ t → t < 1 →
      0 < off Cα.model.W.n g' (p + t) → off Cα.model.W.n g' (p + t) < L →
      g' ≤ p ∧ p - g' < L ∧ off Cα.model.W.n g' (p + t) = ((p - g' : ℕ) : ℝ) + t := by
    intro p t hp t0 t1 a b
    obtain ⟨i1, i2, -⟩ := (inE_iff hS hp t0 t1).2 (by grind)
    refine ⟨i1, by omega, ?_⟩
    have e := endα_off hS (d := p - g') (by omega) t0 t1
    rwa [show g' + (p - g') = p by omega] at e
  have offU : ∀ u : ℕ, u < L → off Cα.model.W.n g' (((g' + u : ℕ) : ℝ)) = u := by
    intro u hu
    have e := endα_off hS (d := u) hu le_rfl one_pos
    grind
  -- the end data
  obtain ⟨αa, ha0, haa, hgA, rotA⟩ : ∃ αa : ℝ, 0 ≤ αa ∧ (0 < αa → αa < L → αa = db) ∧
      GEnd L da αa (c₂.nreg 81166 = 1) dX ∧
      (0 < da → da < L → ∀ u, u < L →
        (sideInArc (E.M.key E.P.sheared ⟨c₂.nreg 81161, c₂.nreg 81162⟩)
          (E.M.key E.P.sheared ⟨c₂.nreg 81163, c₂.nreg 81164⟩) (((g + u) % E.M.W.n : ℕ) : ℝ) ↔
          sideInArc da αa u)) := by
    by_cases hi : 0 < da ∧ da < L
    · obtain ⟨-, -, -, -, α, h0, h1, h2⟩ := stA hi.1 hi.2
      obtain ⟨h3, h4⟩ := h2 neB
      exact ⟨α, h0, h1, h3, fun _ _ => h4⟩
    · exact ⟨0, le_rfl, by grind, fun h => absurd h hi,
        by grind⟩
  obtain ⟨αb, hb0, hbb, hgB, rotB⟩ : ∃ αb : ℝ, 0 ≤ αb ∧ (0 < αb → αb < L → αb = da) ∧
      GEnd L db αb (c₃.nreg 81176 = 1) dX ∧
      (0 < db → db < L → ∀ u, u < L →
        (sideInArc (E.M.key E.P.sheared ⟨c₃.nreg 81171, c₃.nreg 81172⟩)
          (E.M.key E.P.sheared ⟨c₃.nreg 81173, c₃.nreg 81174⟩) (((g + u) % E.M.W.n : ℕ) : ℝ) ↔
          sideInArc db αb u)) := by
    by_cases hi : 0 < db ∧ db < L
    · obtain ⟨-, -, -, -, α, h0, h1, h2⟩ := stB hi.1 hi.2
      obtain ⟨h3, h4⟩ := h2 neA
      exact ⟨α, h0, h1, h3, fun _ _ => h4⟩
    · exact ⟨0, le_rfl, by grind, fun h => absurd h hi,
        fun a b => absurd ⟨a, b⟩ hi⟩
  have hg0 : (0 : ℝ) ≤ g' := Nat.cast_nonneg _
  have hgn : (g' : ℝ) < Cα.model.W.n := by
    rw [Stretch.nα Cα]; have := hS.hL0; exact_mod_cast (by omega : g' < 2 * Cα.m + 7)
  have hkA0 : (0 : ℝ) ≤ (Nα.chord k).lp + tA := by positivity
  have hkB0 : (0 : ℝ) ≤ (Nα.chord k).rp + tB := by positivity
  have hkAn : ((Nα.chord k).lp : ℝ) + tA < Cα.model.W.n := by
    have : ((Nα.chord k).lp : ℝ) + 1 ≤ Cα.model.W.n := by exact_mod_cast hpAn
    linarith
  have hkBn : ((Nα.chord k).rp : ℝ) + tB < Cα.model.W.n := by
    have : ((Nα.chord k).rp : ℝ) + 1 ≤ Cα.model.W.n := by exact_mod_cast hpBn
    linarith
  have q60 : c₃.nreg 81160 = c₂.nreg 81160 := g3 _ (by norm_num) (by norm_num)
  have q61 : c₃.nreg 81161 = c₂.nreg 81161 := g3 _ (by norm_num) (by norm_num)
  have q62 : c₃.nreg 81162 = c₂.nreg 81162 := g3 _ (by norm_num) (by norm_num)
  have q63 : c₃.nreg 81163 = c₂.nreg 81163 := g3 _ (by norm_num) (by norm_num)
  have q64 : c₃.nreg 81164 = c₂.nreg 81164 := g3 _ (by norm_num) (by norm_num)
  have q65 : c₃.nreg 81165 = c₂.nreg 81165 := g3 _ (by norm_num) (by norm_num)
  have q66 : c₃.nreg 81166 = c₂.nreg 81166 := g3 _ (by norm_num) (by norm_num)
  have q67 : c₃.nreg 81167 = c₂.nreg 81167 := g3 _ (by norm_num) (by norm_num)
  -- passing the tests ↔ the candidate condition
  have toW : ∀ u : ℕ, WOK L da db αa αb (c₂.nreg 81166 = 1) (c₃.nreg 81176 = 1) (u : ℝ) →
      WCand E c₀ c₃ u := by
    rintro u ⟨w0, wL, wa, wb, wga, wgb⟩
    have hu : u < L := by exact_mod_cast wL
    unfold WCand GAt
    simp only [Nat.reduceAdd]
    rw [d30, d31, d32, d53, d54, q60, q61, q62, q63, q64, q65, q66, q67, key_vtx]
    refine ⟨hu, (hD.hcnt u hu).1, ?_, ?_, fun h1 h5 => ?_, fun h1 h5 => ?_⟩
    · rintro_h1
      obtain ⟨a, b⟩ := inA.1 h1
      obtain ⟨-, -, -, bit7, -⟩ := stA a b
      apply wa
      exact (show off Cα.model.W.n g' (((Nα.chord k).lp : ℝ) + tA) = u by
          rw [← h2, show tA = 0 by
              have := bit7.2; rw [h3] at this; grind, add_zero, offU u hu]).symm
    · rintro_h1
      obtain ⟨a, b⟩ := inB.1 h1
      obtain ⟨-, -, -, bit7, -⟩ := stB a b
      apply wb
      exact (show off Cα.model.W.n g' (((Nα.chord k).rp : ℝ) + tB) = u by
          rw [← h2, show tB = 0 by
              have := bit7.2; rw [h3] at this; simp at this; linarith, add_zero, offU u hu]).symm
    · obtain ⟨a, b⟩ := inA.1 h1
      rw [rotA a b u hu]; exact wga ⟨a, b⟩
    · obtain ⟨a, b⟩ := inB.1 h1
      rw [rotB a b u hu]; exact wgb ⟨a, b⟩
  have fromW : ∀ u : ℕ, 1 ≤ u → WCand E c₀ c₃ u →
      WOK L da db αa αb (c₂.nreg 81166 = 1) (c₃.nreg 81176 = 1) (u : ℝ) := by
    intro u hu1 hW
    unfold WCand GAt at hW
    simp only [Nat.reduceAdd] at hW
    rw [d30, d31, d32, d53, d54, q60, q61, q62, q63, q64, q65, q66, q67, key_vtx] at hW
    obtain ⟨hu, -, nA, nB, gA, gB⟩ := hW
    refine ⟨by exact_mod_cast hu1, by exact_mod_cast hu, fun h => ?_, fun h => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
    · have a : 0 < da := h ▸ (by exact_mod_cast hu1)
      have b : da < L := h ▸ (by exact_mod_cast hu)
      obtain ⟨i1, -, i3⟩ := offE _ _ hpAn tA0 tA1 a b
      obtain ⟨e1, e2⟩ := nat_add_frac le_rfl one_pos tA0 tA1 (by rw [add_zero]; exact h.trans i3)
      obtain ⟨-, -, -, bit7, -⟩ := stA a b
      exact nA ⟨inA.2 ⟨a, b⟩, by omega, by
        have := bit7.1; have h7 := bit7.2; rw [← e2] at h7; simp at h7; omega⟩
    · have a : 0 < db := h ▸ (by exact_mod_cast hu1)
      have b : db < L := h ▸ (by exact_mod_cast hu)
      obtain ⟨i1, -, i3⟩ := offE _ _ hpBn tB0 tB1 a b
      obtain ⟨e1, e2⟩ := nat_add_frac le_rfl one_pos tB0 tB1 (by rw [add_zero]; exact h.trans i3)
      obtain ⟨-, -, -, bit7, -⟩ := stB a b
      exact nB ⟨inB.2 ⟨a, b⟩, by omega, by
        have := bit7.1; have h7 := bit7.2; rw [← e2] at h7; simp at h7; omega⟩
    · obtain ⟨-, v5, -⟩ := stA a b
      have := gA (inA.2 ⟨a, b⟩) v5
      rw [rotA a b u hu] at this; exact this
    · obtain ⟨-, v5, -⟩ := stB a b
      have := gB (inB.2 ⟨a, b⟩) v5
      rw [rotB a b u hu] at this; exact this
  -- the child
  obtain ⟨dd, hDec⟩ := hP.hDec
  obtain ⟨Dd, hRT⟩ := hD.hRT
  obtain ⟨-, hj, hjr⟩ := region_arc hMα hP.hNα hD.hregsα ⟨_, ⟨_, Dec.chord_mem hk, rfl⟩⟩ ((hRT.ends_lt k hk).2)
  have hXn : g' + dX < Cα.model.W.n := by rw [Stretch.nα Cα]; have := hD.hXL; omega
  have CS := child_side hGα hP.hNα hRT hD.hregsα hk hat.1 hat.2 hne hD.hT hXn hD.hfT (show (((g' + dX : ℕ) : ℝ)) ≠ (Nα.chord k).lp + tA by
      intro h; apply neA
      show off Cα.model.W.n g' (((Nα.chord k).lp : ℝ) + tA) = dX
      rw [← h]; exact offU dX hD.hXL) hj hjr
  by_cases hw1 : c₄.nreg 81181 = 1
  · obtain ⟨hU, xe, hu1⟩ := xC hw1
    have huL : c₄.nreg 81180 < L := by have := hU.1; rw [d32] at this; exact this
    have hiff : sideInArc (Cα.model.key E.P.sheared (Nα.chord k).lpos)
        (Cα.model.key E.P.sheared (Nα.chord k).rpos)
        (Cα.model.key E.P.sheared ⟨c₄.nreg 81183, 0⟩) ↔
        sideInArc (Cα.model.key E.P.sheared (Nα.chord k).lpos)
        (Cα.model.key E.P.sheared (Nα.chord k).rpos) (((g' + dX : ℕ)) : ℝ) := by
      rw [show Cα.model.key E.P.sheared ⟨c₄.nreg 81183, 0⟩ =
        (((g' + c₄.nreg 81180 : ℕ)) : ℝ) by rw [key_vtx, xe, d31]]
      show sideInArc (((Nα.chord k).lp : ℝ) + tA) ((Nα.chord k).rp + tB) _ ↔
        sideInArc (((Nα.chord k).lp : ℝ) + tA) ((Nα.chord k).rp + tB) _
      rw [sideInArc_rot hg0 hgn hkA0 hkAn hkB0 hkBn (Nat.cast_nonneg _) (by exact_mod_cast (by rw [Stretch.nα Cα]; omega)),
        sideInArc_rot hg0 hgn hkA0 hkAn hkB0 hkBn (Nat.cast_nonneg _) (by exact_mod_cast hXn),
        offU _ huL, offU dX hD.hXL]
      exact witness_side_ok ha0 haa hb0 hbb (off_nonneg hkA0 hgn) (off_nonneg hkB0 hgn) (by
            intro h
            obtain ⟨e1, e2⟩ := nat_add_frac tA0 tA1 tB0 tB1 (off_inj hg0 hgn hkA0 hkAn hkB0 hkBn h)
            apply hne
            show Polygon.sidePt _ (Nα.chord k).lp tA = Polygon.sidePt _ (Nα.chord k).rp tB
            grind) (fromW _ hu1 hU) ⟨by exact_mod_cast hD.hX0, by exact_mod_cast hD.hXL, fun h => neA h.symm, fun h => neB h.symm, hgA, hgB⟩
    obtain ⟨hlo, hhi⟩ := hch hw1
    by_cases hc : (sideInArc (Cα.model.key E.P.sheared (Nα.chord k).lpos)
        (Cα.model.key E.P.sheared (Nα.chord k).rpos) (((g' + dX : ℕ)) : ℝ) ↔
      (Cα.model.key E.P.sheared (Nα.arc ((Nα.region (Nα.chord k).dn).arcs.getD 0 0)).s =
          Cα.model.key E.P.sheared (Nα.chord k).lpos ∨
        sideInArc (Cα.model.key E.P.sheared (Nα.chord k).lpos)
          (Cα.model.key E.P.sheared (Nα.chord k).rpos)
          (Cα.model.key E.P.sheared (Nα.arc ((Nα.region (Nα.chord k).dn).arcs.getD 0 0)).s)))
    · rw [hlo (hiff.trans hc)]; exact below_lo hDec hk hb (CS.1 hc)
    · rw [hhi fun h => hc (hiff.symm.trans h)]; exact below_hi hDec hk hb (CS.2 hc)
  · exfalso
    rcases witness_exists ha0 haa hb0 hbb (off_nonneg hkA0 hgn) (off_nonneg hkB0 hgn) ⟨by exact_mod_cast hD.hX0, by exact_mod_cast hD.hXL, fun h => neA h.symm, fun h => neB h.symm, hgA, hgB⟩ with h | ⟨a, b, h⟩ | ⟨a, b, h⟩
    · exact hw1 (xAll (Or.inl (toW 1 (by rw [Nat.cast_one]; exact h))))
    · obtain ⟨-, -, i3⟩ := offE _ _ hpAn tA0 tA1 a b
      exact hw1 (xAll (Or.inr (Or.inl ⟨by rw [q60]; exact inA.2 ⟨a, b⟩,
        by rw [d53, d31, ← show ⌊da⌋₊ = (Nα.chord k).lp - g' by
               show ⌊off Cα.model.W.n g' (((Nα.chord k).lp : ℝ) + tA)⌋₊ = _
               rw [i3, Nat.floor_eq_iff (by positivity)]
               constructor <;> linarith]; exact toW _ h⟩)))
    · obtain ⟨-, -, i3⟩ := offE _ _ hpBn tB0 tB1 a b
      exact hw1 (xAll (Or.inr (Or.inr ⟨inB.2 ⟨a, b⟩,
        by rw [d54, d31, ← show ⌊db⌋₊ = (Nα.chord k).rp - g' by
               show ⌊off Cα.model.W.n g' (((Nα.chord k).rp : ℝ) + tB)⌋₊ = _
               rw [i3, Nat.floor_eq_iff (by positivity)]
               constructor <;> linarith]; exact toW _ h⟩)))
