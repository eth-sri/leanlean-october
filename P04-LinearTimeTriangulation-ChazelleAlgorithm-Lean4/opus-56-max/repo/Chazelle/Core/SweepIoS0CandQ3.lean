module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoS0CandQ2
public import Chazelle.Core.SweepIoPipe

/-!
# The sweep RAM (WP-D), answers: the side-0 stop and table candidates of a query, part 3

`hit_irs`: the slot part `cHit` at the log record found (whose point is the query point `z`):
read the slot of the query direction; if it is flagged, its origin is `rayPt z σ τ` with
`τ > 0` (`cand_ray`) and is offered (`offerF`, tag `1`).
-/

namespace Chazelle.Core.SweepIo

namespace S0C

open Set Programs SweepRam
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)

@[expose] public section

variable {x z : Point}

variable {P : Polygon} {W : ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop} {J : Merge.Junction}
  {H : Host} {N₁ N₂ : NF} {E : ℕ} {c₀ c : Config}

/-- The cost of the slot part. -/
def hitK : ℕ := 7 + (5 + (5 + (offerFK + 2)))

attribute [grind =] hitK

theorem onCB_whole_of_right (h : J.right.OnCB x) : J.whole.OnCB x := by
  rcases_h
  · exact Or.inl (J.right_set_subset h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The slot part.** -/
theorem hit_irs (hA : AEnv P W X Ok J H N₁ N₂ E c₀) (hX : AuxCore P J N₂ c₀) (hI : IInv W c₀ c)
 {L : Set ℝ} (ht : c.nreg lsI < rd c₀ bSweep 301)
    (hpt : logPt P J c₀.nmem (rd c₀ bSweep 300) (c.nreg lsI) = z)
    (hz : z ∈ J.left.set) (hzs : z ≠ J.shared) (hz2 : z.2 ≤ J.right.top.2)
    (hacc : AccOK P accA (J.ModB 1 1) J.whole.radius z (dirOf (c.nreg qD)) L c)
    (hroom : c.nreg ALLOC + hitK ≤ W) :
    IRS P W c₀ cHit c hitK (fun c' => ∃ L', AccOK P accA (J.ModB 1 1) J.whole.radius z
        (dirOf (c.nreg qD)) L' c' ∧ L ⊆ L' ∧
      (∀ τ ∈ L', τ ∈ L ∨ (0 < τ ∧ J.whole.OnCB (rayPt z (dirOf (c.nreg qD)) τ))) ∧
      (c₀.nmem (slotA (c₀.nreg sB) (c.nreg lsI) (qS (c.nreg qD))) = 1 → ∀ τ, 0 < τ →
        J.right.model.pos P.sheared
          ⟨c₀.nmem (slotA (c₀.nreg sB) (c.nreg lsI) (qS (c.nreg qD)) + 1),
            c₀.nmem (slotA (c₀.nreg sB) (c.nreg lsI) (qS (c.nreg qD)) + 2)⟩ =
          rayPt z (dirOf (c.nreg qD)) τ → τ ∈ L') ∧
      FrQ c c') := by
  have hK := hA.hK
  set t := c.nreg lsI with htdef
  set d := c.nreg qD with hddef
  set B := c₀.nreg sB with hBdef
  set s := qS d with hsdef
  set S := slotA B t s with hSdef
  set σ := dirOf d with hσdef
  obtain ⟨b1, -, -, -, hsl, -⟩ := hX
  rw [rd_sw] at b1
  have hBc : c.nreg sB = B := auto hI.hin
  have hm := hI.hm
  have hAW := hI.hw.1 ALLOC
  have hA0 := hI.hA
  have hE' : t < c₀.nreg (sw 301) := ht
  have hS6 : S + 3 ≤ B + 6 * c₀.nreg (sw 301) := by
    grind
  have hslot : SlotOK P J c₀.nmem B (rd c₀ bSweep 300) t s := by grind
  -- the slot address
  refine IRS.mono (K := cSlot.length + (5 + (5 + (offerFK + 2)))) (IRS.seq
    (IRS.block cSlot hI (auto cSlot_ok)) ?_) (by simp [cSlot, hitK]) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' rfl
  obtain ⟨v1S, k1⟩ := cSlot_val c.nmem c.nreg
  rw [hBc] at v1S
  set c₁ := { c with nreg := regB c.nmem cSlot c.nreg } with hc₁
  have hAc₁ : c₁.nreg ALLOC = c.nreg ALLOC := by grind
  refine IRS.seq (auto cDir_irs hI₁ (hK.fix hI₁)) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨v2S, k2, hm2⟩
  rw [show c₁.nreg qD = d by grind] at v2S
  have v2S' : c₂.nreg kS = S := by
    grind
  refine IRS.seq (K₁ := cRead.length) (IRS.block cRead hI₂ (auto cRead_ok _ _ (hK.fix hI₂).2.1)) ?_
  rintro c₃ hI₃ hA₃ hA₃' rfl
  obtain ⟨v3F, v3E, v3H, k3⟩ := cRead_val c₂.nmem c₂.nreg (hK.fix hI₂).2.1
  set c₃ := { c₂ with nreg := regB c₂.nmem cRead c₂.nreg } with hc₃
  rw [v2S'] at v3F v3E v3H
  have hF : c₃.nreg kF = c₀.nmem S := by
    grind
  have hPe : c₃.nreg kPe = c₀.nmem (S + 1) := by
    grind
  have hPh : c₃.nreg kPh = c₀.nmem (S + 2) := by
    grind
  -- registers through the three steps
  have nk : agreesOn q c₃ c, (q < sw 4100 ∨ sw 4111 < q) := by grind
  have hk1₃ := hK.fix hI₃ |>.2.1
  have hk0₃ := hK.fix hI₃ |>.1
  have hacc₃ : AccOK P accA (J.ModB 1 1) J.whole.radius z σ L c₃ :=
    auto hacc.transport
  have hfr₃ : FrQ c c₃ := ⟨by grind, (show c₃.nreg ALLOC = c.nreg ALLOC by grind).ge,
    by grind⟩
  have hfl : c₀.nmem S ≤ 1 := hslot.1
  unfold cOffer
  by_cases hf : c₃.nreg K0 < c₃.nreg kF
  · -- a flagged slot: offer its origin
    rw [hk0₃, hF] at hf
    have hf1 : c₀.nmem S = 1 := by omega
    obtain ⟨he, hpp, hc⟩ := hslot.2 hf1
    rw [hpt] at hc
    obtain ⟨hτ, hpos⟩ := cand_ray hc (auto z_mem_right_dom hA.hP)
      (z_not_mem_whole_dom hz)
    set τs := J.whole.hitParam (J.right.model.pos P.sheared ⟨c₀.nmem (S + 1), c₀.nmem (S + 2)⟩)
      (dS s) with hτs
    rw [show -dS s = σ by grind [dirOf, dS]] at hpos
    have hMod : J.ModB 1 1 (c₃.nreg K1) = J.right := by grind [Merge.Junction.ModB]
    have hctx₃ : ChainCtx P W c₃ (sw 21) (J.ModB 1 1 (c₃.nreg K1)) := by
      rw [hMod]; exact hA.ctxR hI₃
    have hn₃ : c₃.nreg (sw 34) = 2 * (J.ModB 1 1 (c₃.nreg K1)).m + 7 := by
      rw [hMod, auto hI₃.hin]
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h34, -⟩ := hA.hst
      omega
    have hy : |z.2| < J.whole.radius := (J.left.set_subset_box hz).2
    refine (IRS.ifT (by omega) (offerF_irs (L := L) (τ := τs) hI₃ hK hA.hG
      (by have := hA.hWh; grind)
      (by grind)
      (by grind)
      ⟨by grind, by grind,
        by grind, by grind,
        by grind, by grind,
        by grind, by grind, by grind,
        by grind, by grind, by grind,
        by grind, by grind, by grind,
        by grind, by grind⟩
      (by grind)
      (by grind) (by omega) hctx₃ (by rw [hMod]; rfl) hn₃
      (by grind) (by grind)
      (by grind) hy
      (by grind))).mono (by omega) ?_
    rintro c' ⟨⟨L', hacc', hL', hins⟩, hk', hal', hm'⟩
    rw [show c₃.nreg qD = d by grind] at hacc'
    refine ⟨L', hacc', by grind, fun τ hτ' => ?_,
      fun _ τ hτ0 hτe => ?_, ?_⟩
    · grind [onCB_whole_of_right]
    · rw [show L' = insert τs L by grind]
      have : τ = τs := rayPt_param (show σ = 1 ∨ σ = -1 by grind [dirOf]) (by rw [← hτe, ← hpos])
      grind
    · refine hfr₃.trans ⟨fun r hr hq hra => auto hk' r hr _
        (fun h => auto hq)
        (fun h => auto hq)
        fun h => auto hq, hal', hm'⟩
  · -- an empty slot
    refine auto (IRS.ifF hf (IRS.skip (K := 0) hI₃ ⟨L, hacc₃, le_rfl, fun τ h => Or.inl h,
      fun h => absurd ((show c₀.nmem S = 0 by omega) ▸ h) (by norm_num), hfr₃⟩)).mono _
      fun _ h => h
