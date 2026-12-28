module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvCand2

/-!
# The sweep (WP-D), stage 3: one candidate (RAM), the accepting tail

`evAccT_irs`: after a genuine hit before the far end, the map, the table write and the offer:
the candidate is accepted at `(mEdge d, h)` if the offset `d` is valid (`MVal`), else rejected.
-/

namespace Chazelle.Core.SweepEv

open Set Programs SweepIo WalkEmbed SweepRam Sweep
open Chazelle.Visibility (rayPt)

@[expose] public section

variable {J : Merge.Junction} {σ τ : ℝ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

theorem mEdge_eq (d : ℕ) :
    ((gW J + Lst J) % J.whole.model.W.n + ψ J d) % J.whole.model.W.n = mEdge J d := by
  unfold mEdge; grind

theorem ψ_le (J : Merge.Junction) (d : ℕ) : ψ J d ≤ d := by
  grind [ψ]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **The accepting tail.** -/
theorem evAccT_irs {S₂ : Set (Set Point)} (hI : IInv W c₀ c)
    (hK₀ : Consts c₀) (hM₀ : MapK J c₀) (hP : J.P.Simple) (hS₂ : S₂ ⊆ J.right.augChords)
    (hS₂f : S₂.Finite) {ch : Set Point} (hch : ch ∈ S₂) {a : Point}
    (ha : (σ = 1 ∧ a = Merge.lend ch) ∨ (σ = -1 ∧ a = Merge.rend ch)) (haR : a ∈ J.right.set)
    (hav : a ≠ J.shared) (ha₁ : a.2 ≤ J.left.top.2) (hg : Genuine J.left a σ τ)
    (hlt : τ < (Merge.rend ch).1 - (Merge.lend ch).1)
    (hpA : c.nreg (eA + 1) < J.left.model.W.n)
    (hpp : J.left.model.ProperPos P.sheared P.n ⟨c.nreg (eA + 1), c.nreg (eA + 2)⟩)
    (hnorm : c.nreg (eA + 2) = 0 ↔
      J.left.model.param P.sheared ⟨c.nreg (eA + 1), c.nreg (eA + 2)⟩ = 0)
    (hA : Arrival J.left.model.W (rayPt a σ τ) σ (c.nreg (eA + 1))
      (J.left.model.param P.sheared ⟨c.nreg (eA + 1), c.nreg (eA + 2)⟩))
    (hctx₀ : ChainCtx P W c₀ (sw 2) J.whole) (hgw₀ : c₀.nreg cGW = gW J)
    (hk : P.PosW J (c.nreg kE) (c.nreg kH)) (hb : c.nreg bF = 1 → P.PosW J (c.nreg bE) (c.nreg bH))
    (hbF : c.nreg bF ≤ 1) (hbN : c.nreg bN ≤ 4) (hT : c₀.nreg ALLOC ≤ c.nreg cTB)
    (hTW : c.nreg cTB + 3 * (2 * c.nreg oK + c.nreg oS) + 2 ≤ W)
    (hW : 2 * J.whole.model.W.n ≤ W) (hroom : c.nreg ALLOC + 22300 ≤ W) :
    IRS P W c₀ evAccT c 22300 (fun c' =>
      (SweepEv.MVal J ((c.nreg (eA + 1) + J.left.model.W.n - b₁ J) %
          J.left.model.W.n) (c.nreg (eA + 2)) →
        AccAt P J S₂ (c.nreg cTB) (2 * c.nreg oK + c.nreg oS) (c.nreg oUp) (c.nreg oDn) a σ c c'
          (mEdge J ((c.nreg (eA + 1) + J.left.model.W.n - b₁ J) %
            J.left.model.W.n)) (c.nreg (eA + 2))) ∧
      (¬ SweepEv.MVal J ((c.nreg (eA + 1) + J.left.model.W.n - b₁ J) %
          J.left.model.W.n) (c.nreg (eA + 2)) → RejAt c c') ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ CandR r → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC) := by
  have hn1 : J.left.model.W.n ≤ J.whole.model.W.n := by
    rw [cm_n, cm_n]; grind [Merge.Junction.left, Merge.Junction.whole]
  set n₁ := J.left.model.W.n with hn₁
  set d := (c.nreg (eA + 1) + n₁ - b₁ J) % n₁ with hd
  set hN := c.nreg (eA + 2) with hhN
  -- 1. the map
  refine IRS.seq (K₂ := 22280) (auto mapC_irs) ?_
  rintro c₁ hI₁ hA₁ hA₁' ⟨m1, m2, m3, m4, m5, m6⟩
  have k01 := (hK₀.fix hI₁).1
  by_cases hv : c₁.nreg K0 < c₁.nreg cV
  · rw [k01] at hv
    have hps : c₁.nreg cPs = ψ J d := auto m4
    refine IRS.mono (IRS.ifT (by omega) ?_) le_rfl fun _ h => h
    have hψn : ψ J d < J.whole.model.W.n := by
      have := ψ_le J d
      have : d < n₁ := auto Nat.mod_lt
      omega
    -- 2. the walk edge
    refine IRS.seq (K₂ := 22274) (auto mapE_irs) ?_
    rintro c₂ hI₂ hA₂ hA₂' ⟨e2, k2, mm2⟩
    rw [hps, mEdge_eq] at e2
    have kk₂ : keeps c₂ c [cD, cV, cPs, cME] := by grind
    have eTB : c₂.nreg cTB = c.nreg cTB := auto kk₂
    have eK : c₂.nreg oK = c.nreg oK := auto kk₂
    have eS : c₂.nreg oS = c.nreg oS := auto kk₂
    refine IRS.seq (K₂ := 22258) (auto tabW_irs) ?_
    rintro c₃ hI₃ hA₃ hA₃' ⟨mm3, k3⟩
    have kk₃' : agreesOn r c₃ c, (r < sw 2260 ∨ sw 2273 < r) := fun r hr =>
      auto (show ∀ r, r ≠ cD → r ≠ cV → r ≠ cPs → r ≠ cME → r ≠ cTA → c₃.nreg r = c.nreg r by grind) r
    have eME3 : c₃.nreg cME = mEdge J d := by
      grind
    have eH3 : c₃.nreg (eA + 2) = hN := by grind
    have hcand := candOK_of hP hS₂ hS₂f hch ha haR hav ha₁ hg hlt hpA hpp hnorm hA (auto m3.1)
    have sameB : agreesOn r c₃ c, BestR r := fun r hr => kk₃' r
      (by unfold BestR LblR bF bE bH bN bL sw at hr; unfold sw; omega)
    have eKE : c₃.nreg kE = c.nreg kE := auto kk₃'
    have eKH : c₃.nreg kH = c.nreg kH := auto kk₃'
    have eBF := sameB _ (Or.inl rfl)
    have eBE := sameB _ (Or.inr (Or.inl rfl))
    have eBH := sameB _ (Or.inr (Or.inr (Or.inl rfl)))
    have eBN := sameB _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have eLb : c₃.lblOf bN bL = c.lblOf bN bL :=
      lblOf_congr fun q hq => sameB q (auto Or.inr)
    have bsame : ∀ c' : Config, BestSame c₃ c' → BestSame c c' := fun c' h =>
      ⟨h.1.trans eBF, h.2.1.trans eBE, h.2.2.1.trans eBH, h.2.2.2.1.trans eLb,
        h.2.2.2.2.trans eBN⟩
    refine (auto offerC_irs hI₃ hK₀ (hctx₀.transport (auto hI₃.hin) hI₃.hm hI₃.hA) ((hI₃.hin _ (by grind)).trans hgw₀) (by unfold gW; rw [cm_n]; have := tpos_lt J.whole J.m₁; omega) (by
        rw [eME3, eH3]; exact hcand.2.2.2.2.2.1)).mono (by norm_num) ?_
    rintro c' ⟨o1, o2, o3, o4, o5, o6, ofr⟩
    rw [eKE, eKH, eME3, eH3] at o3
    rw [eKE, eKH, eME3, eH3, eBF, eBE, eBH, auto kk₃', auto kk₃'] at o4
    rw [eKE, eKH, eME3, eH3, eBF, eBE, eBH, eLb, auto kk₃', auto kk₃'] at o5
    rw [eKE, eKH, eME3, eH3, eBF, eBE, eBH] at o6
    refine ⟨fun _ => ⟨hcand, fun x hx => ?_, o1, o2, fun h => bsame c' (o3 h), o4,
      fun h1 h2 h3 => ?_, fun h1 h2 h3 => bsame c' (auto o6)⟩, by grind,
      fun r hr hX hra => ?_, ?_⟩
    · rw [auto ofr.2.2 x, mm3, mm2, m6, eTB, eK, eS, e2, show c₂.nreg (eA + 2) = hN from auto kk₂]; rfl
    · obtain ⟨q1, q2, q3, q4⟩ := auto o5
      exact ⟨q1, q2, q3, q4⟩
    · rw [ofr.1 r hr (fun h => auto hX) hra]
      exact kk₃' r (by
        by_contra h; push Not at h
        exact hX (auto Or.inr))
    · rw [← auto kk₃']; exact ofr.2.1
  · rw [k01] at hv
    have hnv : ¬ SweepEv.MVal J d hN := by grind
    refine IRS.mono (K := 0 + 2) (auto IRS.ifF _ (IRS.skip hI₁ rfl)) (by norm_num) ?_
    rintro c' rfl
    refine ⟨by grind, fun _ => ⟨by grind, ?_⟩, fun r _ hr hra => ?_, (show c₁.nreg ALLOC = c.nreg ALLOC by grind).ge⟩
    · grind [BestSame, Config.lblOf]
    · exact auto m5 r
