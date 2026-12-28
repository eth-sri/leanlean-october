module

public import Chazelle.Auto
public import Chazelle.Core.SweepIoS0CandQ3

/-!
# The sweep RAM (WP-D), answers: the side-0 stop and table candidates of a query, part 4

`check_irs`: after the binary search (result `t < E`), the check of the log record `t` against
the query position (`callOff`) and the slot part.  Its post-condition states the completeness of
the slot read (`HC`): for every log record with the query position and a flagged slot of the
query direction, the parameter of a candidate origin on the ray is offered.
-/

namespace Chazelle.Core.SweepIo

namespace S0C

open Set Programs SweepRam WalkEmbed Sweep
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)

@[expose] public section

variable {i zp zh AL : ℕ}

variable {P : Polygon} {W : ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop} {J : Merge.Junction}
  {H : Host} {N₁ N₂ : NF} {E : ℕ} {c₀ c : Config}

/-- **The completeness of the slot read** (the hypothesis of `compl_of`). -/
def HC (P : Polygon) (J : Merge.Junction) (c₀ : Config) (z : Point) (zp zh d : ℕ) (L' : Set ℝ) :
    Prop :=
  ∀ i, i < rd c₀ bSweep 301 → c₀.nmem (rd c₀ bSweep 300 + 7 * i) = zp →
    J.whole.model.param P.sheared (logPos c₀.nmem (rd c₀ bSweep 300) i) =
      J.whole.model.param P.sheared ⟨zp, zh⟩ →
    c₀.nmem (slotA (c₀.nreg sB) i (qS d)) = 1 →
    ∀ o τ, CandAt J o (dS (qS d)) z → 0 < τ → o = rayPt z (dirOf d) τ → τ ∈ L'

/-- The cost of the check. -/
def checkK : ℕ := 11 + (11008 + (2 + (2 + hitK)))

attribute [grind =] checkK

theorem key_of_match {m : ℕ → ℕ} (h1 : m (AL + 7 * i) = zp)
    (h2 : J.whole.model.param P.sheared (logPos m AL i) =
      J.whole.model.param P.sheared ⟨zp, zh⟩) :
    J.whole.model.key P.sheared (logPos m AL i) =
      J.whole.model.key P.sheared ⟨zp, zh⟩ := by
  grind [Model.key, logPos]

theorem gW_lt_nat (J : Merge.Junction) : gW J < J.whole.model.W.n := by
  exact_mod_cast (gW_lt J)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The check of the record found and the slot part.** -/
theorem check_irs (hA : AEnv P W X Ok J H N₁ N₂ E c₀) (hX : AuxCore P J N₂ c₀)
    (hI : IInv W c₀ c) {z : Point} {L : Set ℝ}
    (hz : z ∈ J.left.set) (hzs : z ≠ J.shared) (hz2 : z.2 ≤ J.right.top.2)
    (hzP : zp < J.whole.model.W.n)
    (hzPp : J.whole.model.ProperPos P.sheared P.n ⟨zp, zh⟩)
    (harr : Arrival J.whole.model.W z (-dirOf (c.nreg qD)) zp
      (J.whole.model.param P.sheared ⟨zp, zh⟩))
    (hxE : c.nreg lsxE = zp) (hxH : c.nreg lsxH = zh)
    (ht : c.nreg lsI < rd c₀ bSweep 301)
    (hs1 : ∀ j, j < c.nreg lsI →
      lsPr P J c₀.nmem (rd c₀ bSweep 300) (c₀.nreg (sw 40)) ⟨zp, zh⟩ j)
    (hs2 : ∀ j, c.nreg lsI ≤ j → j < rd c₀ bSweep 301 →
      ¬ lsPr P J c₀.nmem (rd c₀ bSweep 300) (c₀.nreg (sw 40)) ⟨zp, zh⟩ j)
    (hacc : AccOK P accA (J.ModB 1 1) J.whole.radius z (dirOf (c.nreg qD)) L c)
    (hroom : c.nreg ALLOC + checkK ≤ W) :
    IRS P W c₀ cCheck c checkK (fun c' => ∃ L', AccOK P accA (J.ModB 1 1) J.whole.radius z
        (dirOf (c.nreg qD)) L' c' ∧ L ⊆ L' ∧
      (∀ τ ∈ L', τ ∈ L ∨ (0 < τ ∧ J.whole.OnCB (rayPt z (dirOf (c.nreg qD)) τ))) ∧
      HC P J c₀ z zp zh (c.nreg qD) L' ∧ FrQ c c') := by
  have hKc := hA.hK.fix hI
  set t := c.nreg lsI with htdef
  set d := c.nreg qD with hddef
  set AL := rd c₀ bSweep 300 with hAL
  set G := c₀.nreg (sw 40) with hGdef
  have hXc := hX
  obtain ⟨-, b2, -, -, hsl, -⟩ := hX
  have hAW := hI.hw.1 ALLOC
  have hA0 := hI.hA
  have hm := hI.hm
  have hALc : c.nreg (sw 300) = AL := auto hI.hin
  have hmatch : ∀ i, i < rd c₀ bSweep 301 → c₀.nmem (AL + 7 * i) = zp →
      J.whole.model.param P.sheared (logPos c₀.nmem AL i) =
        J.whole.model.param P.sheared ⟨zp, zh⟩ → t = i := fun i hi h1 h2 =>
    search_eq hA hs1 hs2 hi (key_of_match h1 h2)
  -- the address block
  refine IRS.seq (K₂ := 11008 + (2 + (2 + hitK)))
    (IRS.block cAddr hI (auto cAddr_ok _ _ hKc.2.1)) ?_ |>.mono (by simp [cAddr, checkK]) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' rfl
  obtain ⟨v1E⟩ := cAddr_val c.nmem c.nreg hKc.2.1
  set c₁ := { c with nreg := regB c.nmem cAddr c.nreg } with hc₁
  have nk1 : agreesOn q c₁ c, (q < sw 4100 ∨ sw 4102 < q) := by grind
  have hlp := log_posW hA ht
  have hE1 : c₁.nreg kE = c₀.nmem (AL + 7 * t) := by
    grind
  have hH1 : c₁.nreg kH = c₀.nmem (AL + 7 * t + 1) := by
    grind
  have hxE1 : c₁.nreg lsxE = zp := by grind
  have hxH1 : c₁.nreg lsxH = zh := by grind
  have hG1 : c₁.nreg (sw 40) = G := auto hI₁.hin
  have h6z : zh = 0 → 6 ≤ zp := (query_h6 hz harr)
  -- the comparison
  refine IRS.seq (auto callOff_irs hI₁ (hA.ctxW hI₁)
    _ _
    (by rw [hE1]; exact hlp.1) _
    (by rw [hG1, hGdef, aenv_gW hA]; exact gW_lt_nat J)
    (by rw [hE1, hH1]; exact hlp.2.1) _
    (by rw [hE1, hH1]; exact hlp.2.2)) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨hb1, hb2', k2, hal2⟩
  rw [hE1, hH1, hxE1, hxH1, hG1] at hb1 hb2'
  set kt := J.whole.model.key P.sheared (logPos c₀.nmem AL t) with hkt
  set kx := J.whole.model.key P.sheared ⟨zp, zh⟩ with hkx
  rw [show J.whole.model.key P.sheared ⟨c₀.nmem (AL + 7 * t), c₀.nmem (AL + 7 * t + 1)⟩
      = kt from rfl] at hb1 hb2'
  have nk2 : agreesOn q c₂ c, (q < sw 4100 ∨ sw 4105 < q) → bandOf q ∉ oracleBands → q ≠ ALLOC :=
    fun q hq hb hqa => by
      grind
  have hfr2 : FrQ c c₂ := ⟨by grind,
    by omega,
    by grind⟩
  have hk0₂ := (hA.hK.fix hI₂).1
  have hacc₂ :=
    hacc.transport fun j hj => auto nk2 (accA + j) _
      (nob (by grind) (by grind))
  -- no offer when the record found is not at the query position
  have noOffer : ¬ (off J.whole.model.W.n G kt = off J.whole.model.W.n G kx) →
      ∀ K, IRS P W c₀ .skip c₂ K (fun c' => ∃ L', AccOK P accA (J.ModB 1 1) J.whole.radius z
        (dirOf d) L' c' ∧ L ⊆ L' ∧ (∀ τ ∈ L', τ ∈ L ∨ (0 < τ ∧ J.whole.OnCB (rayPt z (dirOf d) τ))) ∧
        HC P J c₀ z zp zh d L' ∧ FrQ c c') := by
    intro hne K
    refine IRS.skip hI₂ ⟨L, hacc₂, le_rfl, by grind, ?_, hfr2⟩
    grind [HC, key_of_match]
  by_cases hc1 : c₂.nreg K0 < c₂.nreg kO
  · exact auto (IRS.ifT (by omega) (noOffer (ne_of_lt (hb1.2.1 (by have := hb1.1; omega))) 0)).mono _
      fun _ h => h
  · refine (IRS.ifF hc1 ?_).mono (K := 2 + hitK + 2) (by omega) fun _ h => h
    rw [hk0₂] at hc1
    by_cases hc2 : c₂.nreg K0 < c₂.nreg (kO + 1)
    · exact auto (IRS.ifT (by omega) (noOffer (ne_of_gt (hb2'.2.1 (by have := hb2'.1; omega))) 0)).mono _
        fun _ h => h
    · refine (IRS.ifF (K := hitK) hc2 ?_).mono (by omega) fun _ h => h
      rw [hk0₂] at hc2
      obtain ⟨he, hpar⟩ := bits_eq (x := logPos c₀.nmem AL t) hA hlp.1 hzP hlp.2.1 hzPp (fun h => by have := hb1.2.2 h; omega) fun h => by have := hb2'.2.2 h; omega
      have hpt : logPt P J c₀.nmem AL t = z := by
        unfold logPt; rw [he, hpar]; exact harr.2.2.2.1
      have ht₂ : c₂.nreg lsI = t := auto nk2 _ _
        (nob (by grind) (by grind))
      have hd₂ : c₂.nreg qD = d := auto nk2 _ _
        (nob (by grind) (by grind))
      refine (auto hit_irs hA hXc hI₂
        _ _ hz hzs hz2
        (by rw [hd₂]; omega)).mono le_rfl ?_
      rintro c' ⟨L', hacc', hLL, hsnd, hcmp, hfr'⟩
      rw [hd₂] at hacc' hsnd
      rw [hd₂, ht₂] at hcmp
      refine ⟨L', hacc', hLL, hsnd, ?_, hfr2.trans hfr'⟩
      intro i hi h1 h2 hf o τ hc hτ ho
      rw [← auto hmatch i] at hf
      have heq := auto slot_eq hA.hP (hsl t ht (qS d) (qS_le d))
      grind
