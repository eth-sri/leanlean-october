module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoLHit4

/-!
# The sweep RAM (WP-D), answers: the local hit

**The local hit** at a walk position `x = (lE, lH)` of a chain model in the direction of code
`lD`: the spine position and the three regions around `x` (part 1), the normalised arcs of these
regions (gather), the holes at `x`, the shot along the ray against the arcs with the offer of its
hit, and the far ends of the matching exit chords of the three regions.  Every offered candidate
is a point of the chain or of the box on the ray at a positive parameter, and (below the top, for a
ray in the left sector at a height-coded position) the exit point of the chain is offered
(`Sweep.local_hit_mem`).
-/

namespace Chazelle.Core.SweepIo

open Machine Programs SweepRam SweepPrim
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft sideInArc)
open OracleQ (sj sk ek succP predP)

@[expose] public section

variable {N : NF} {rs : List ℕ} {Da Fg K K' n n' a b d a' b' d' j AB E Dc : ℕ} {C : Chain}
  {m F : ℕ → ℕ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- **The local hit.** -/
def localHit (sh : Stmt) : Stmt :=
  lh1 ;; lhGather ;; lhHoles ;; lhShotOffer sh ;; lhScan

/-- The registers the local hit writes (besides the allocator and the oracle bands):
`sw 1000 … sw 2199` (the accumulator `accA = sw 2000 … sw 2012` included) and `sw 3000 … sw 3199`. -/
def LHW (r : ℕ) : Prop := (sw 1000 ≤ r ∧ r < sw 2200) ∨ (sw 3000 ≤ r ∧ r < sw 3200)

/-- **The geometric conditions of completeness**: a positive height code naming the height of the
point, the ray in the left sector, the point not above the top. -/
def LHGeo (P : Polygon) (C : Chain) (x : WPos) (d : ℕ) : Prop :=
  ∃ h, x.hgt = h + 1 ∧ h < P.n ∧ (P.sheared.vtx h).2 = (C.model.pos P.sheared x).2 ∧
    sideLeft C.model.W x.edge (C.model.param P.sheared x)
      (rayPt (C.model.pos P.sheared x) (dirOf d) 1) ∧
    (C.model.pos P.sheared x).2 ≤ C.top.2

/-- The cost of the local hit: `T` the length of the table of powers, `Fg` the shooter's cost,
`Da` and `Dc` bounds on the numbers of arcs and exit chords of a region. -/
def localK (T Fg Da Dc : ℕ) : ℕ :=
  lh1K T + ((3 + (11 + 3 * (regK Da + 2))) +
    (11200 + (shotOfferK Fg (3 * Da) + lhScanK Dc Dc Dc)))

attribute [grind =] LHW localK

/-! ## Cost bounds -/

section
variable (h : ∀ r ∈ rs, (N.region r).arcs.length ≤ Da)
include h

theorem gatherK_le :
    gatherK N rs ≤ 11 + rs.length * (regK Da + 2) := by
  unfold gatherK
  have := auto List.sum_le_length_nsmul (rs.map fun r => regK (N.region r).arcs.length + 2)
    (regK Da + 2)
  grind

theorem regArcs_length_le :
    (regArcs N rs).length ≤ rs.length * Da := by
  unfold regArcs
  rw [List.length_flatMap]
  have := auto List.sum_le_length_nsmul (rs.map fun r => (N.region r).arcs.length) Da
  simp only [List.length_map, smul_eq_mul] at this
  omega

end

theorem shotOfferK_mono (h : K ≤ K') : shotOfferK Fg K ≤ shotOfferK Fg K' := by
  unfold shotOfferK ShotList.shotCost
  have : (K + 1) * (16 * Fg + 500000) ≤ (K' + 1) * (16 * Fg + 500000) :=
    auto Nat.mul_le_mul_right
  omega

theorem scanRK_mono (h : n ≤ n') : scanRK n ≤ scanRK n' := by
  grind

theorem lhScanK_mono (ha : a ≤ a') (hb : b ≤ b') (hd : d ≤ d') :
    lhScanK a b d ≤ lhScanK a' b' d' := by
  unfold lhScanK
  have := scanRK_mono ha
  have := scanRK_mono hb
  have := scanRK_mono hd
  omega

/-! ## The regions around the spine position -/

section
variable (hNF : C.model.IsNF P.sheared N)
include hNF

theorem nbrRegs_lt
    (hj : j < N.arcs.length) : ∀ r ∈ Sweep.nbrRegs N j, r < N.nRegions := by
  have hNF' := hNF
  obtain ⟨-, -, -, reg, -, -, hArcs, -⟩ := hNF'
  have hreg : ∀ p, p < N.arcs.length → (N.arc (sj N p)).reg < N.nRegions := fun p hp =>
    (hArcs.1 _ (NFLoc.seq_lt hNF hp)).1
  grind [Sweep.nbrRegs]

theorem regArcs_lt
    (hrs : ∀ r ∈ rs, r < N.nRegions) : ∀ a ∈ regArcs N rs, a < N.arcs.length := by
  intro a ha
  obtain ⟨-, -, -, reg, -, -, hArcs, -⟩ := hNF
  obtain ⟨r, hr, har⟩ := List.mem_flatMap.1 ha
  exact ((hArcs.2.2.2 r (hrs r hr) a).1 har).1

/-- The gathered arcs list the arcs of the regions, up to the keys. -/
theorem gathered_keys
    (hrs : ∀ r ∈ rs, r < N.nRegions)
    (harcs : ∀ k, k < (regArcs N rs).length → ShotList.arcAt m AB k =
      nArc C.model P.sheared N ((regArcs N rs).getD k 0)) :
    ∀ r ∈ rs, ∀ a ∈ (N.region r).arcs, ∃ i < (regArcs N rs).length,
      C.model.key P.sheared (ShotList.arcAt m AB i).1 =
        C.model.key P.sheared (N.arc a).s ∧
      C.model.key P.sheared (ShotList.arcAt m AB i).2 =
        C.model.key P.sheared (N.arc a).e := by
  intro r hr a ha
  have hmem : a ∈ regArcs N rs := auto List.mem_flatMap.2
  obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.1 hmem
  refine_i_2
  grind [Model.key, Model.param, Core.Model.normOf, nArc]

end

/-! ## The local hit -/

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
/-- **The local hit.** -/
theorem localHit_irs {sh : Stmt} {Bs : Finset ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ oracleBands)
    (hXl : X.CapLocal) {Mod : ℕ → Chain} {R₀ : ℝ} {L : Set ℝ}
 {x : WPos}
    (hI : IInv W c₀ c) (hK : Consts c₀) (hL : LCtx P W C N E c)
    (hX : X.holds P c₀.nmem (c₀.nreg (sw 10)) (c₀.nreg ALLOC))
    (hcap : c₀.nreg (sw 5) ≤ X.cap P c₀.nmem (c₀.nreg (sw 10)))
    (hOk : Ok P C.model)
    (hsg : C.model.Semigranular (N.F C.model P.sheared) (c₀.nreg (sw 5)))
    (hAr : ∀ r, r < N.nRegions → (N.region r).arcs.length ≤ Da)
    (hCh : ∀ r, r < N.nRegions → (N.region r).chords.length ≤ Dc)
    (hxE : c.nreg lE = x.edge) (hxH : c.nreg lH = x.hgt) (hxD : c.nreg lD = d)
    (he : x.edge < C.model.W.n)
    (hpp : C.model.ProperPos P.sheared P.n x)
    (hy : |(C.model.pos P.sheared x).2| < C.radius)
    (hloc : (x.edge = 1 ∨ x.edge = 3) ∨
      (6 ≤ x.edge ∧ C.model.pos P.sheared x ∈ C.set))
    (hacc : AccOK P accA Mod R₀ (C.model.pos P.sheared x) (dirOf d) L c)
    (htag : c.nreg lT ≤ 2) (hMod : Mod (c.nreg lT) = C) (hR : C.radius = R₀)
    (hn : c.nreg lN = 2 * C.m + 7)
    (hroom : c.nreg ALLOC + localK (c.nreg TLR) (F (c₀.nreg (sw 5))) Da Dc ≤ W) :
    IRS P W c₀ (localHit sh) c (localK (c.nreg TLR) (F (c₀.nreg (sw 5))) Da Dc) (fun c' =>
      (∃ L', AccOK P accA Mod R₀ (C.model.pos P.sheared x) (dirOf d) L' c' ∧ L ⊆ L' ∧
        (∀ τ ∈ L', τ ∈ L ∨
          (0 < τ ∧ C.OnCB (rayPt (C.model.pos P.sheared x) (dirOf d) τ))) ∧
        (LHGeo P C x d → C.FreeAt (C.model.pos P.sheared x) (dirOf d) ∧
          C.hitParam (C.model.pos P.sheared x) (dirOf d) ∈ L')) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ LHW r → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  obtain ⟨xe⟩ := x
  simp only at hxE hxH he hloc
  subst hxE hxH hxD
  have hσ' : dirOf (c.nreg lD) = 1 ∨ dirOf (c.nreg lD) = -1 := dirOf_cases _
  have_hQn
  -- the input registers
  let LIn : ℕ → Prop := fun r => r = lMD ∨ r = lCD ∨ r = lNF ∨ r = lE ∨ r = lH ∨ r = lD ∨
    r = lN ∨ r = lT
  have lin : ∀ r, LIn r → 241100 ≤ r ∧ r ≤ 241107 := by
    grind
  have linO : ∀ r, LIn r → bandOf r ∉ oracleBands := fun r hr =>
    not_oracle_sw (by grind) (by grind)
  -- 1. the spine position and the regions
  refine IRS.seq
    (auto lh1_irs) ?_
  rintro c₁ hI₁ hA₁ hA₁' ⟨hj1, hl1, hl2, hLL, hA1, hlist1, hm1, fr1, hR0, hR1, hR2⟩
  have i1 : agreesOn r c₁ c, LIn r := fun r hr =>
    auto fr1 r (linO r hr) fun h => by grind
  have hL₁ := hL.transport (fun r hr => by
      rcases_hr
      · grind
      · grind
      · grind
      · exact hI₁.hin _ (by grind) |>.trans (hI.hin _ (by grind)).symm
      · exact hI₁.hin _ (by grind) |>.trans (hI.hin _ (by grind)).symm)
    hm1 hA₁
  set j := c₁.nreg lJ with hjd
  have hrsl := nbrRegs_lt hL.hNF hj1
  have hrs3 : (Sweep.nbrRegs N j).length = 3 := by simp [Sweep.nbrRegs]
  have hGl : gatherK N (Sweep.nbrRegs N j) ≤ 11 + 3 * (regK Da + 2) := by
    have := auto gatherK_le (N := N) (rs := Sweep.nbrRegs N j) (Da := Da)
    grind
  have hKl : (regArcs N (Sweep.nbrRegs N j)).length ≤ 3 * Da := by
    have := auto regArcs_length_le (N := N) (rs := Sweep.nbrRegs N j) (Da := Da)
    grind
  -- 2. the gather
  refine IRS.seq
    (auto (auto lhGather_irs).mono
      _ fun _ h => h) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨g1, g2, g3, g4, hm2, fr2⟩
  have k2 : agreesOn r c₂ c₁, bandOf r ∉ oracleBands → ¬ LHW r → r ≠ ALLOC :=
    fun r h1 h2 h3 => auto fr2 r
  have i2 : agreesOn r c₂ c, LIn r := fun r hr => by
    rw [← i1 r hr]
    exact auto fr2 r (linO r hr) fun h => by grind
  have hL₂ := hL₁.transport (fun r hr => by
      rcases_hr
      · grind
      · grind
      · grind
      · exact hI₂.hin _ (by grind) |>.trans (hI₁.hin _ (by grind)).symm
      · exact hI₂.hin _ (by grind) |>.trans (hI₁.hin _ (by grind)).symm)
    hm2 hA₂
  have e2 : c₂.nreg lE = c.nreg lE := by grind
  have h2 : c₂.nreg lH = c.nreg lH := by grind
  -- 3. the holes
  refine IRS.seq
    (auto lhHoles_irs hI₂ hK hL₂.hctx) ?_
  rintro c₃ hI₃ hA₃ hA₃' ⟨hho, fr3, hA3, hm3⟩
  rw [e2, h2] at hho
  have k3 : agreesOn r c₃ c₂, bandOf r ∉ oracleBands → ¬ LHW r → r ≠ ALLOC :=
    fun r h1 h2 h3 => fr3 r h1 (fun h => h2 (by
      unfold HSet lO sw at h; unfold LHW sw; omega)) h3
  have i3 : agreesOn r c₃ c, LIn r := fun r hr => by
    rw [← i2 r hr]
    exact auto fr3 r (linO r hr) fun h => by have := lin r hr; unfold HSet lO sw at h; omega
  have kG : agreesOn r c₃ c₂, GCall r := fun r hr =>
    auto fr3 r (not_oracle_sw (by grind) (by grind))
      fun h => by unfold GCall sw at hr; unfold HSet lO sw at h; omega
  have hL₃ : LCtx P W C N E c₃ := auto hL₂.transport (fun r hr => by
      rcases_hr
      · grind
      · grind
      · grind
      · exact hI₃.hin _ (by grind) |>.trans (hI₂.hin _ (by grind)).symm
      · exact hI₃.hin _ (by grind) |>.trans (hI₂.hin _ (by grind)).symm)
    _ hA3.ge
  have e3 : c₃.nreg lE = c.nreg lE := by grind
  have h3 : c₃.nreg lH = c.nreg lH := by grind
  have d3 : c₃.nreg lD = c.nreg lD := by grind
  have n3 : c₃.nreg lN = c.nreg lN :=
    by grind
  have t3 : c₃.nreg lT = c.nreg lT :=
    by grind
  have gB3 : c₃.nreg gBase = c₁.nreg ALLOC := by rw [auto kG, g1]
  have hacc₃ : AccOK P accA Mod R₀ (C.model.pos P.sheared ⟨c.nreg lE, c.nreg lH⟩)
      (dirOf (c.nreg lD)) L c₃ := hacc.transport fun i hi => by
    have o : bandOf (accA + i) ∉ oracleBands :=
      not_oracle_sw (by unfold accA sw; omega) (by unfold accA sw; omega)
    rw [auto fr3 _ o (by unfold HSet lO accA sw; omega),
      auto fr2 _ o (by unfold GCall accA sw; omega)]
    exact auto fr1 _ o (by unfold LSet accA sw; omega)
  have hD : P.sheared.DistinctHeights := (goodShear_epsOf hL.hG.2).2.1
  -- 4. the shot and its offer
  refine IRS.seq (K₂ := lhScanK Dc Dc Dc)
    ((auto lhShotOffer_irs hsh hBs hXl (rs := Sweep.nbrRegs N j) (L := L) hI₃ hK hL₃ hX hcap hOk hsg
      _ _ _
      (regArcs_lt hL.hNF hrsl) (by rw [auto kG, g2]) _ _
      _ (by rw [e3, h3, d3]; omega) _
      _ hR _
      (by
        have := shotOfferK_mono (Fg := F (c₀.nreg (sw 5))) hKl
        grind)).mono
      (K' := shotOfferK (F (c₀.nreg (sw 5))) (3 * Da)) (shotOfferK_mono hKl) fun _ h => h) ?_
  rintro c₄ hI₄ hA₄ hA₄' ⟨L₁, a₁, hL₁, comp₁, fr4, hA4, hm4⟩
  rw [e3, h3, d3] at a₁ hL₁ comp₁
  have k4 : agreesOn r c₄ c₃, bandOf r ∉ oracleBands → ¬ LHW r → r ≠ ALLOC :=
    fun r h1 h2 h3 => fr4 r h1 (fun h => h2 (by unfold LHW sw; grind))
      (by unfold accA sw; grind) (fun h => h2 (by subst h; unfold lO LHW sw; omega))
      (fun h => h2 (by subst h; unfold lO LHW sw; omega)) h3
  have keep4 : agreesOn r c₄ c₃, 241100 ≤ r → r ≤ 241111 := fun r h1 h2 =>
    auto fr4 r (not_oracle_sw (by omega) (by omega)) _ (by unfold accA sw; omega)
      (by unfold lO sw; omega) (by unfold lO sw; omega)
  have i4 : agreesOn r c₄ c, LIn r := fun r hr => by
    have := lin r hr
    grind
  have hL₄ : LCtx P W C N E c₄ := hL₃.transport (fun r hr => by
      rcases_hr
      · grind
      · grind
      · grind
      · exact hI₄.hin _ (by unfold TBR IFix sw; omega) |>.trans (hI₃.hin _ (by unfold TBR IFix sw; omega)).symm
      · exact hI₄.hin _ (by unfold TLR IFix sw; omega) |>.trans (hI₃.hin _ (by unfold TLR IFix sw; omega)).symm)
    hm4 hA4
  have n4 : c₄.nreg lN = c.nreg lN :=
    by grind
  have t4 : c₄.nreg lT = c.nreg lT :=
    by grind
  -- the region registers
  have kR : agreesOn r c₄ c₁, 241109 ≤ r → r ≤ 241111 := fun r h1 h2 => by
    rw [auto keep4 r,
      auto fr3 r (not_oracle_sw (by omega) (by omega)) (by unfold HSet lO sw; omega),
      auto fr2 r (not_oracle_sw (by omega) (by omega)) (by unfold GCall sw; omega)]
  have hr0 : (N.arc (sj N (predP N.arcs.length j))).reg < N.nRegions :=
    hrsl _ (by simp [Sweep.nbrRegs])
  have hr1 : (N.arc (sj N j)).reg < N.nRegions := hrsl _ (by simp [Sweep.nbrRegs])
  have hr2 : (N.arc (sj N (succP N.arcs.length j))).reg < N.nRegions :=
    hrsl _ (by simp [Sweep.nbrRegs])
  have hsc := lhScanK_mono (hCh _ hr0) (hCh _ hr1) (hCh _ hr2)
  -- 5. the chords
  refine (auto lhScan_irs hI₄ hK ⟨hL.hG, by have := hL.hWh; grind, hL₄.hctx, hL.hNF, by omega, by grind, hR,
        by omega, auto i4, auto i4, by grind, by grind⟩ rfl hL₄.hNW hL₄.hE (by rw [kR lR0 (by unfold lR0 sw; omega) (by unfold lR0 sw; omega), hR0]) (by rw [kR lR1 (by unfold lR1 sw; omega) (by unfold lR1 sw; omega), hR1]) (by rw [kR lR2 (by unfold lR2 sw; omega) (by unfold lR2 sw; omega), hR2]) hr0 hr1 hr2 a₁).mono (K' := lhScanK Dc Dc Dc) hsc ?_
  rintro c₅ ⟨⟨L₂, a₂, s₂, g₂, d₂⟩, fr5⟩
  refine ⟨⟨L₂, a₂, (show L ⊆ L₁ by
      rcases hL₁ with rfl | ⟨τ, rfl, -⟩
      · grind
      · exact Set.subset_insert _ _).trans s₂, fun τ hτ => ?_, fun hgeo => ?_⟩, fun r h1 h2 h3 => ?_, ?_, ?_⟩
  · rcases g₂ τ hτ with h | h
    · rcases hL₁ with rfl | ⟨τ', rfl, hτ'⟩
      · grind
      · rcases h with rfl | h
        all_goals grind
    grind
  · obtain ⟨h, hxh, hhn, hyz, hsec, hzt⟩ := hgeo
    obtain ⟨hfree, hmem⟩ := auto Sweep.local_hit_mem C hL.hP hD hL.hNF
      (x := ⟨c.nreg lE, c.nreg lH⟩) hxh _ he hpp.1 hpp.2.1 hyz hsec hy
      hzt hj1 hl1 hl2 (gathered_keys hL.hNF hrsl (m := c₃.nmem) (AB := c₃.nreg gBase)
        (by grind)) hho.2.2.2
    refine ⟨hfree, ?_⟩
    rcases hmem with hlo | ⟨r, hr, k, hk, hca, hpos⟩
    · exact s₂ (auto comp₁)
    · obtain ⟨τ⟩ := d₂ hzt k (by
          simp only [Sweep.nbrRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> simp [hk]) hca
      have hne : dirOf (c.nreg lD) ≠ 0 := by rcases hσ' with h | h <;> grind <;> norm_num
      grind
  · rw [fr5.1 r h1 (fun h => h2 (by unfold SSet sw at h; unfold LHW sw; omega)) (by unfold LHW sw at h2; unfold accA sw; omega)
      (fun h => h2 (by subst h; unfold lO LHW sw; omega))
      (fun h => h2 (by subst h; unfold lO LHW sw; omega)) h3,
      auto k4 r, auto k3 r, auto k2 r, auto (show ∀ r, bandOf r ∉ oracleBands → ¬ LHW r → r ≠ ALLOC → c₁.nreg r = c.nreg r by grind) r]
  · have := fr5.2.1; omega
  · intro a ha
    rw [auto fr5.2.2 a, auto hm4 a, hm3, auto hm2 a, hm1 a ha]
