module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvOrg2

/-!
# The sweep (WP-D), stages 2–3: the end of a chord of `N₂` on the RAM, part 3 (height test)

`orgHt`: the symbolic point of the end (`callSym`) and one sign-kernel test against the top of
`C₁`: class `1` iff the end is not above the top of `C₁`, else `0`.
-/

namespace Chazelle.Core

namespace SweepEv

open Machine Programs SweepIo SweepPrim WalkEmbed SweepRam Sweep

@[expose] public section

/-- The height test. -/
def orgHt : Stmt :=
  callSym (sw 21) oE oC oSym ;;
    kbit cT1 oSym cT1 1 oHb ;; .ifLtN oHb K1 (.instr (.constN oCl 1)) (.instr (.constN oCl 0))

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

set_option maxRecDepth 20000 in
theorem orgHt_irs {J : Merge.Junction} (hI : IInv W c₀ c) (hK : Consts c) (hO : OrgK P J c)
    (hctx : ChainCtx P W c (sw 21) J.right) (h6 : 6 ≤ c.nreg oE)
    (he : c.nreg oE < 2 * J.right.m + 6)
    (hpp : J.right.model.ProperPos P.sheared P.n ⟨c.nreg oE, c.nreg oC⟩)
    (hnorm : c.nreg oC = 0 ↔ J.right.model.param P.sheared ⟨c.nreg oE, c.nreg oC⟩ = 0)
    (hroom : c.nreg ALLOC + 31300 ≤ W) :
    IRS P W c₀ orgHt c 31300 (fun c' =>
      (∃ s, c'.SymPtIn oSym s ∧ s.Lt P.n ∧
        s.eval P.sheared = J.right.model.pos P.sheared ⟨c.nreg oE, c.nreg oC⟩) ∧
      (c'.nreg oCl = 1 ↔
        (J.right.model.pos P.sheared ⟨c.nreg oE, c.nreg oC⟩).2 ≤ J.left.top.2) ∧
      c'.nreg oCl ≤ 1 ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → (r < oSym ∨ oSym + 2 < r) → r ≠ oCl → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  obtain ⟨-, k1, -⟩ := hK
  set a := J.right.model.pos P.sheared ⟨c.nreg oE, c.nreg oC⟩ with ha
  refine IRS.seq (K₂ := 294)
    (auto callSym_irs) ?_ |>.mono (by norm_num) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' ⟨⟨s, hs, hsl, hse⟩, k₁, hA₁''⟩
  have hk1₁ : c₁.nreg K1 = 1 := by
    rw [auto k₁ K1 (band_sw_not (by grind)), k1]
  obtain ⟨t, ht, htl, hte⟩ := hO.t1
  have ht₁ := symPtIn_transport ht
    (auto k₁ cT1 (band_sw_not (by grind)))
    (auto k₁ (cT1 + 1) (band_sw_not (by grind)))
    (auto k₁ (cT1 + 2) (band_sw_not (by grind)))
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hb₂⟩ := auto kbit_exec (op := 1) (dst := oHb) hctx.1 (by have := hctx.2.1; grind) c₁ hI₁.hw
    _ _ _
    _ _ htl hsl htl ht₁ hs ht₁
  have hOr : ∀ r, Bkb oHb r = true → bandOf r ∈ oracleBands := by
    intro r hr
    simp only [Bkb, WalkKey.Bk, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, oHb] at hr
    rcases hr with h | h
    all_goals grind
  refine IRS.seq (K₂ := 6) (IRS.ofFrameB hI₁ e₂ hk₂ f₂ hOr rfl) ?_ |>.mono
    (by norm_num) fun _ h => h
  rintro c₃ hI₃ hA₃ hA₃' rfl
  have hfr : agreesOn r c₂ c₁, Bkb oHb r = false := by grind
  have hk1₂ : c₂.nreg K1 = 1 := by
    grind
  have hs₂ : c₂.SymPtIn oSym s := auto symPtIn_transport
  have hbit : c₂.nreg oHb = 1 ↔ J.left.top.2 < a.2 := by
    grind [SignTest]
  have hfinal : ∀ v, v ≤ 1 → (v = 1 ↔ a.2 ≤ J.left.top.2) →
      IRS P W c₀ (.instr (.constN oCl v)) c₂ 3 (fun c' =>
        (∃ s : SymPt, c'.SymPtIn oSym s ∧ s.Lt P.n ∧ s.eval P.sheared = a) ∧
        (c'.nreg oCl = 1 ↔ a.2 ≤ J.left.top.2) ∧ c'.nreg oCl ≤ 1 ∧
        (agreesOn r c' c, bandOf r ∉ oracleBands → (r < oSym ∨ oSym + 2 < r) → r ≠ oCl → r ≠ ALLOC) ∧
        c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
    intro v hv hvi
    refine (IRS.reg hI₃ ((by grind))
      (auto Exec.constN hI₃.hw oCl v)).mono
      (by norm_num) ?_
    rintro c' rfl
    simp only [upd_same]
    refine ⟨⟨s, symPtIn_transport hs₂ (by simp only; rwd [upd_other])
      (by simp only; rwd [upd_other])
      (by simp only; rwd [upd_other]), hsl, hse⟩, hvi, hv,
      by grind, ?_, by grind⟩
    all_goals grind
  by_cases hb : c₂.nreg oHb < c₂.nreg K1
  · refine (IRS.ifT hb (hfinal 1 le_rfl ?_)).mono (by norm_num) fun _ h => h
    grind
  · refine (IRS.ifF hb (hfinal 0 (by norm_num) ?_)).mono (by norm_num) (by grind)
    exact ⟨fun h => auto absurd, fun h => absurd (auto hbit.1) (not_lt.2 h)⟩

end

end SweepEv

end Chazelle.Core

namespace Chazelle.Core

namespace SweepEv

open Machine Programs SweepIo SweepPrim WalkEmbed SweepRam Sweep

@[expose] public section

/-- A tour vertex: its index decides `v` and the top of `C₂`. -/
def orgVtx : Stmt :=
  orgIdx ;; .ifLtN oJ K1 (.instr (.constN oCl 0))
    (.ifLtN oJ cTop orgHt (.ifLtN cTop oJ orgHt (.instr (.constN oCl 0))))

/-- **The class of the end** `(oE, oC)`. -/
def orgCls : Stmt :=
  .ifLtN oE K6 (.instr (.constN oCl 2))
    (.ifLtN oE c2m6 (.ifLtN oC K1 orgVtx orgHt)
      (.ifLtN K0 oC (.instr (.constN oCl 2)) orgVtx))

/-- The facts computed by `orgCls` for the point `a` of the end. -/
def ClsOut (P : Polygon) (J : Merge.Junction) (a : Point) (c c' : Config) : Prop :=
  c'.nreg oCl ≤ 2 ∧ (c'.nreg oCl = 2 ↔ a ∉ J.right.set) ∧
    (c'.nreg oCl = 1 ↔ a ∈ J.right.set ∧ a ≠ J.shared ∧ a ≠ J.right.top ∧ a.2 ≤ J.left.top.2) ∧
    (c'.nreg oCl = 1 → ∃ s, c'.SymPtIn oSym s ∧ s.Lt P.n ∧ s.eval P.sheared = a) ∧
    (agreesOn r c' c, bandOf r ∉ oracleBands → (r < oCl ∨ oU < r) → r ≠ ALLOC) ∧
    c.nreg ALLOC ≤ c'.nreg ALLOC ∧ (sameBelow (c.nreg ALLOC) c'.nmem c.nmem)

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- A constant class. -/
theorem cls_const {J : Merge.Junction} {a : Point} (hI : IInv W c₀ c) (hW : 2 ≤ W)
    {v : ℕ} (hv : v ≤ 2) (h2 : v = 2 ↔ a ∉ J.right.set)
    (h1 : v = 1 ↔ a ∈ J.right.set ∧ a ≠ J.shared ∧ a ≠ J.right.top ∧ a.2 ≤ J.left.top.2)
    (hn1 : v ≠ 1) {K : ℕ} (hK : 1 ≤ K) :
    IRS P W c₀ (.instr (.constN oCl v)) c K (ClsOut P J a c) := by
  refine (IRS.reg hI (by grind)
    (auto Exec.constN hI.hw oCl v)).mono hK ?_
  rintro c' rfl
  refine ⟨by grind, by grind, by grind, by grind,
    fun r _ hr hra => ?_, by grind⟩
  grind

/-- An `orgHt` leaf: the end is on `C₂`, neither `v` nor the top of `C₂`. -/
theorem cls_ht {J : Merge.Junction} (hI : IInv W c₀ c) (hK : Consts c) (hO : OrgK P J c)
    (hctx : ChainCtx P W c (sw 21) J.right) (h6 : 6 ≤ c.nreg oE)
    (he : c.nreg oE < 2 * J.right.m + 6)
    (hpp : J.right.model.ProperPos P.sheared P.n ⟨c.nreg oE, c.nreg oC⟩)
    (hnorm : c.nreg oC = 0 ↔ J.right.model.param P.sheared ⟨c.nreg oE, c.nreg oC⟩ = 0)
    {a : Point} (ha : J.right.model.pos P.sheared ⟨c.nreg oE, c.nreg oC⟩ = a)
    (hmem : a ∈ J.right.set) (hv : a ≠ J.shared) (ht : a ≠ J.right.top)
    (hroom : c.nreg ALLOC + 31300 ≤ W) {K : ℕ} (hK31 : 31300 ≤ K) :
    IRS P W c₀ orgHt c K (ClsOut P J a c) := by
  refine (auto orgHt_irs).mono hK31 ?_
  rintro c' ⟨hsym, hcl, hle, hfr, hA, hm⟩
  rw [ha] at hsym hcl
  refine ⟨by omega, by grind, ?_, fun _ => hsym,
    fun r hr hr2 hra => auto hfr r, hA, hm⟩
  grind

end

end SweepEv

end Chazelle.Core

namespace Chazelle.Core

namespace SweepEv

open Machine Programs SweepIo SweepPrim WalkEmbed SweepRam Sweep

@[expose] public section

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

set_option hygiene false

local macro "have_hna" : tactic => `(tactic| (
    have hna : a ∉ J.right.set := by grind
    exact auto (IRS.ifT (by omega) (auto cls_const hI hW2 (K := 1) _
      ⟨fun _ => hna, fun _ => rfl⟩ ⟨fun h => by norm_num at h, fun h => absurd h.1 hna⟩)).mono))

set_option maxHeartbeats 2000000 in
/-- **The class of the end.** -/
theorem orgCls_irs {J : Merge.Junction} (hI : IInv W c₀ c) (hK₀ : Consts c₀) (hO₀ : OrgK P J c₀)
    (hctx : ChainCtx P W c (sw 21) J.right) (he : c.nreg oE < 2 * J.right.m + 7)
    (hpp : J.right.model.ProperPos P.sheared P.n ⟨c.nreg oE, c.nreg oC⟩)
    (hnorm : c.nreg oC = 0 ↔ J.right.model.param P.sheared ⟨c.nreg oE, c.nreg oC⟩ = 0)
    (hroom : c.nreg ALLOC + 31410 ≤ W) :
    IRS P W c₀ orgCls c 31410
      (ClsOut P J (J.right.model.pos P.sheared ⟨c.nreg oE, c.nreg oC⟩) c) := by
  have hK := hK₀.fix hI
  have hO := hO₀.fix hI
  have hP := hctx.2.2.2.2.1
  have k0 := hK.1
  have k1 := hK.2.1
  have k6 := hK.2.2.1
  have mtop := hO.top
  have m26 := hO.m26
  set e := c.nreg oE with hedef
  set a := J.right.model.pos P.sheared ⟨c.nreg oE, c.nreg oC⟩ with ha
  have hn₂ := cm_n J.right
  have hmemiff := auto pos_mem_set_iff J.right (x := ⟨c.nreg oE, c.nreg oC⟩)
    _ hpp.1 hpp.2.1
  have htop : J.right.top = J.right.vertex J.right.topIdx := rfl
  have hW2 : 2 ≤ W := by omega
  -- the vertex case
  have hvtx : c.nreg oC = 0 → 6 ≤ e → e ≤ 2 * J.right.m + 6 →
      IRS P W c₀ orgVtx c 31398 (ClsOut P J a c) := by
    intro h0 h6 h26
    have hav : a = J.right.vertex (J.right.sideIdx J.right.sideBeta (e - 6)) :=
      auto pos_vertex J.right
    refine IRS.seq (K₂ := 31386) (orgIdx_irs hI hK hO h6 h26 hctx.2.2.2.2.2) ?_ |>.mono
      (by norm_num) fun _ h => h
    rintro c₁ hI₁ hA₁ hA₁' ⟨hm₁, vJ, k₁⟩
    have hle := J.right.sideIdx_le J.right.sideBeta (e - 6)
    set idx := J.right.sideIdx J.right.sideBeta (e - 6) with hidx
    have kk : agreesOn r c₁ c, (r < oT ∨ oU < r) → oJ ≠ r := by grind
    have k1₁ : c₁.nreg K1 = 1 := by grind
    have kt₁ : c₁.nreg cTop = J.right.topIdx := by
      grind
    have kE₁ : c₁.nreg oE = e := by grind
    have kC₁ : c₁.nreg oC = c.nreg oC := by grind
    have lift : ∀ c', ClsOut P J a c₁ c' → ClsOut P J a c c' := by
      rintro c' ⟨h1, h2, h3, h4, h5, h6', h7⟩
      refine ⟨h1, h2, h3, h4, fun r hr hr2 hra => ?_, by omega, fun x hx => ?_⟩
      · rw [auto h5 r]
        exact auto kk r
      · rwd [h7, hm₁]
    have hv_iff : a = J.shared ↔ idx = 0 := by
      rw [hav, (Merge.Junction.right_vertex_zero J).symm]
      exact ⟨J.right.sideVertex_inj hP hle (Nat.zero_le _), by grind⟩
    have ht_iff : a = J.right.top ↔ idx = J.right.topIdx := by
      rw [hav, htop]
      exact ⟨J.right.sideVertex_inj hP hle J.right.topIdx_le, by grind⟩
    have h2m : idx ≠ J.right.topIdx → e < 2 * J.right.m + 6 := by
      intro hne
      by_contra hc
      apply hne
      rw [hidx, show e - 6 = 2 * J.right.m by omega, Chain.sideIdx_two_m]
    have hht : idx ≠ J.right.topIdx → a ≠ J.shared → IRS P W c₀ orgHt c₁ 31300 (ClsOut P J a c) := by
      intro hne hav0
      refine (cls_ht hI₁ (hK₀.fix hI₁) (hO₀.fix hI₁) (hctx.transport (by grind)
            (by grind) hA₁) (by omega)
          (by omega) (by grind) (by grind)
          (by grind) (by grind) hav0 (by grind) (by omega) le_rfl).mono le_rfl
          (by omega)
    by_cases hj0 : c₁.nreg oJ < c₁.nreg K1
    · rw [vJ, k1₁] at hj0
      refine IRS.ifT (K := 31384) (by omega) ?_ |>.mono (by norm_num)
        (lift)
      refine (by grind [cls_const])
    · have hj0' : ¬ idx < 1 := by omega
      refine IRS.ifF (K := 31384) hj0 ?_ |>.mono (by norm_num) fun _ h => h
      by_cases hlt : c₁.nreg oJ < c₁.nreg cTop
      · exact (IRS.ifT (by omega) (hht (by omega) (by grind))).mono (by norm_num)
          (by grind)
      · have hlt' : ¬ idx < J.right.topIdx := by omega
        refine IRS.ifF (K := 31382) hlt ?_ |>.mono (by norm_num) fun _ h => h
        by_cases hgt : c₁.nreg cTop < c₁.nreg oJ
        · exact (IRS.ifT (by omega) (hht (by omega) (by grind))).mono (by norm_num)
            (by grind)
        · refine (IRS.ifF hgt (cls_const hI₁ hW2 (by norm_num)
            ⟨fun h => by norm_num at h, absurd (by grind)⟩
            ⟨fun h => by norm_num at h, fun h => absurd (ht_iff.2 (by omega)) h.2.2.1⟩ (by norm_num)
            le_rfl)).mono (by norm_num) (lift)
  by_cases h6 : c.nreg oE < c.nreg K6
  · rw [k6] at h6
    have_hna
  · have h6' : ¬ e < 6 := by omega
    refine IRS.ifF (K := 31408) h6 ?_ |>.mono (by norm_num) fun _ h => h
    by_cases h26 : c.nreg oE < c.nreg c2m6
    · refine IRS.ifT (K := 31406) h26 ?_ |>.mono (by norm_num) fun _ h => h
      by_cases h0 : c.nreg oC < c.nreg K1
      · exact auto (IRS.ifT (by omega) (auto hvtx)).mono
      · have h0' : c.nreg oC ≠ 0 := by omega
        have hne : ∀ k, a ≠ J.right.vertex k := pos_ne_vertex J.right hP
          (by grind) (by grind) (auto lt_of_le_of_ne hpp.1) hpp.2.1
        exact auto (IRS.ifF h0 (cls_ht hI hK hO hctx (by omega) (by omega) hpp hnorm rfl (by grind)
          (by exact hne 0) (by exact hne _) (by omega) le_rfl)).mono
    · have h26' : e = 2 * J.right.m + 6 := by omega
      refine IRS.ifF (K := 31406) h26 ?_ |>.mono (by norm_num) fun _ h => h
      by_cases hc : c.nreg K0 < c.nreg oC
      · rw [k0] at hc
        have_hna
      · exact auto (IRS.ifF hc (auto hvtx)).mono
