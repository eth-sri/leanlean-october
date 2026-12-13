module

public import Chazelle.Core.ShotListGMain

/-!
# Shooting at a list of arcs with holes: the register frame

`ShotList.shotList` and `ShotList.shotList_execR`, instantiated from the model-generic wrapper
`ShotListG.shotListG` with `offCmp` (key comparison) and `absKey`/`absCmp` (abscissa comparison).
-/

namespace Chazelle.Core

namespace ShotList

open Machine Machine.Stmt Programs SignK SweepPrim ShotListG
open Chazelle.Visibility (rayPt)

@[expose] public section

/-- Chain key comparison for `ShotListG`. -/
def chainKc (R a b d e : ℕ) : Stmt :=
  .seq (block (copies [(50200, R + 34), (50201, a), (50202, b), (50203, d), (50204, e),
    (50205, R + 30)])) offCmp

/-- Chain abscissa comparison for `ShotListG`. -/
def chainXc (R a b d e : ℕ) : Stmt :=
  .seq (.seq (block (copies [(50200, R + 34), (50201, a), (50202, b)])) absKey)
    (.seq (block (copies [(10700, 50210), (10701, 50211), (10702, 50212), (10703, 50213)]))
      (.seq (.seq (block (copies [(50200, R + 34), (50201, d), (50202, e)])) absKey)
        (.seq (block (copies [(50201, 10700), (50202, 10701), (50203, 10702), (50204, 10703),
          (50205, 50210), (50206, 50211), (50207, 50212), (50208, 50213)])) absCmp)))

/-- **The wrapper**: shoot at every arc, cut by the holes, and keep the first hit. -/
def shotList (sh : Stmt) (R : ℕ) : Stmt := shotListG (chainKc R) (chainXc R) sh R

private def BkCh (r : ℕ) : Bool := Bprim r || decide (50200 ≤ r ∧ r < 50210)
private def BxCh (r : ℕ) : Bool :=
  Bprim r || decide (50200 ≤ r ∧ r < 50210) || decide (10700 ≤ r ∧ r < 10704)

private theorem opW_BkCh : OpW BkCh := fun r hr => by
  simp only [BkCh, Bool.or_eq_true, decide_eq_true_eq] at hr
  rcases hr with h | h
  · exact ⟨band_prim h, (Bprim_band r h).2⟩
  · exact ⟨band_locate (by omega), by unfold ALLOC; omega⟩

private theorem opW_BxCh : OpW BxCh := fun r hr => by
  simp only [BxCh, Bool.or_eq_true, decide_eq_true_eq] at hr
  rcases hr with (h | h) | h
  · exact opW_BkCh r (by simp [BkCh, h])
  · exact opW_BkCh r (by simp [BkCh, h])
  · refine ⟨?_, by unfold ALLOC; omega⟩
    have : bandOf r = bSign := by unfold bandOf bSign; omega
    rw [this]; decide

private def ECh (P : Polygon) (R : ℕ) (H : Host) (C : Chain) (c : Config) : Prop :=
  ModelDescWF P (c.nreg ALLOC) c.nmem (c.nreg R) ∧ c.nmem (c.nreg R) = 0 ∧
    ChainDescAt c.nmem (c.nreg R + 1) (Qof P) H C ∧ HReg P c.nmem (c.nreg R)

private theorem stable_ECh {P : Polygon} {W R : ℕ} (hR : RegsOK R) {H : Host} {C : Chain} :
    Stable oracleBands W R (ECh P R H C) := by
  intro c c' k ⟨hmwf, h0, hC, hreg⟩ _ hf
  have h0R : c'.nreg R = c.nreg R :=
    hf.1 R (by simpa using band_R hR (i := 0) (by omega))
      (by have := hR; unfold RegsOK at this; unfold ALLOC; omega) (by omega)
  obtain ⟨mw', h0', hC'⟩ := modelDesc_keep hmwf h0 hC hf.2.2.1 hf.2.2.2.2.2.1
  have hMD : ModelDescAt c.nmem (c.nreg R) (Qof P) (chainModel C) := Or.inl ⟨h0, H, C, hC, rfl⟩
  unfold ECh; rw [h0R]
  exact ⟨mw', h0', hC', hreg_keep hmwf hMD hreg hf.2.2.1⟩

private theorem chainKc_keyG {P : Polygon} {W R : ℕ} (hR : RegsOK R) {H : Host} {C : Chain}
    (hm : 2 * C.m + 7 ≤ W) :
    KeyG P W (chainModel C) R (ECh P R H C) (chainKc R) BkCh 33700 := by
  intro a b d e ha hb hd he c hw hctx hx hxe hx0 hy hye hy0 hroom
  obtain ⟨⟨hmwf, h0, hC, -⟩, hG, hHW, -, -, h30, -, h34⟩ := hctx
  have hR' := hR; unfold RegsOK at hR'
  unfold InB at ha hb hd he
  obtain ⟨c₁, e₁, v₁, f₁⟩ := copies_run [(50200, R + 34), (50201, a), (50202, b),
    (50203, d), (50204, e), (50205, R + 30)] c hw
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl | rfl | rfl | rfl | rfl) q (rfl | rfl | rfl | rfl | rfl | rfl) <;>
          simp <;> omega)
    (by simp)
  simp at v₁
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := v₁
  have hA1 := f₁.1 ALLOC (by unfold ALLOC; simp)
  have hM1 := f₁.2.2.1
  have hC1 : ChainDescAt c₁.nmem (c₁.nreg 50200) (Qof P) H C := by simp_all
  have hwf1 : ChainWF P (c₁.nreg ALLOC) c₁.nmem (c₁.nreg 50200) := by
    rw [hA1, hM1, v0, h34]; exact hmwf.2 h0
  obtain ⟨c₂, k₂, e₂, hk₂, post₂, -⟩ := offCmp_meets P W c₁ e₁.wb_right
    ⟨hG, hHW, hwf1, H, C, hC1, by
      refine ⟨by rw [v1]; exact hxe, by rw [v3]; exact hye,
        by rw [v5, h30, show (chainModel C).W.n = 2 * C.m + 7 from C.sideWalk_n _]; omega,
        by rw [v1, v2]; exact hx, by rw [v3, v4]; exact hy,
        fun h => by rw [v2] at h; omega, fun h => by rw [v4] at h; omega, hm⟩⟩
    (by grind)
  have F₁ : FrameB BkCh c c₁ := frameB_mono f₁ (fun r hr => by simp [BkCh] at hr ⊢; omega)
  have F₂ : FrameB BkCh c₁ c₂ := frameB_mono (exec_frameB e₂ wr_offCmp) (fun r hr => by simp [BkCh, hr])
  have hpo := (post₂ H C hC1).1
  rw [v1, v2, v3, v4, v5, h30, Nat.cast_zero] at hpo
  refine ⟨c₂, _, .seq e₁ e₂, by dsimp only at hk₂; simp; omega,
    ⟨hpo.1, hpo.2.trans (key_lt_iff_off hx.1 hy.1).symm⟩, F₁.trans F₂⟩

set_option maxHeartbeats 400000 in
private theorem chainXc_xG {P : Polygon} {W R : ℕ} (hR : RegsOK R) {H : Host} {C : Chain} :
    XG P W (chainModel C) R (ECh P R H C) (fun y => |y| < C.radius) (chainXc R) BxCh 33700 := by
  intro a b d e ha hb hd he c hw hctx hx hxe hy hye heqy hyy hroom
  obtain ⟨⟨hmwf, h0, hC, hreg⟩, hG, hHW, -, -, -, -, h34⟩ := hctx
  have hR' := hR; unfold RegsOK at hR'
  unfold InB at ha hb hd he
  have hregC : ∀ {cc : Config}, cc.nmem = c.nmem → cc.nreg 50200 = c.nreg R + 1 →
      ∀ H', HostAt cc.nmem (cc.nmem (cc.nreg 50200)) H' → HostRegular P.n H' := fun {cc} hm h2 H' hH' => by
    rw [hm, h2] at hH'
    rw [NFLoc.hostAt_unique hH' hC.1]
    have hqn : (Qof P).n = P.n := by simp [Qof, shear, Polygon.n]
    rw [← hqn]; exact hreg h0 H C hC
  have runRec : ∀ {cc : Config} {u v : ℕ}, WordsBounded W cc → InB R u → InB R v →
      cc.nmem = c.nmem → cc.nreg ALLOC = c.nreg ALLOC → cc.nreg (R + 34) = c.nreg R + 1 →
      ProperPos (chainModel C) (Qof P) P.n ⟨cc.nreg u, cc.nreg v⟩ →
      cc.nreg u < (chainModel C).W.n →
      |((chainModel C).pos (Qof P) ⟨cc.nreg u, cc.nreg v⟩).2| < C.radius →
      ∃ c' k, Exec P W (.seq (block (copies [(50200, R + 34), (50201, u), (50202, v)])) absKey)
        cc c' k ∧ k ≤ 16703 ∧
        AbsRec P c' 50210 ((chainModel C).pos (Qof P) ⟨cc.nreg u, cc.nreg v⟩).1 C.radius ∧
        FrameB BkCh cc c' := fun {cc u v} hw' hu hv hm' hA' h34' hp' he' hy' => by
    unfold InB at hu hv
    obtain ⟨c₁, e₁, v₁, f₁⟩ := copies_run (P := P) [(50200, R + 34), (50201, u), (50202, v)] cc hw'
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) <;> simp <;> omega) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v₁
    obtain ⟨v0, v1, v2⟩ := v₁
    have hA1 : c₁.nreg ALLOC = c.nreg ALLOC := by rw [f₁.1 ALLOC (by unfold ALLOC; simp), hA']
    have hM1 : c₁.nmem = c.nmem := by rw [f₁.2.2.1, hm']
    have hC1 : ChainDescAt c₁.nmem (c₁.nreg 50200) (Qof P) H C := by simp_all
    obtain ⟨c₂, k₂, e₂, hk₂, post₂, -⟩ := absKey_meets P W c₁ e₁.wb_right
      ⟨hG, hHW, by rw [hA1, hM1, v0, h34']; exact hmwf.2 h0, H, C, hC1,
        ⟨⟨by rw [v1]; exact he', by rw [v1, v2]; exact hp', by rw [v1, v2]; exact hy'⟩,
          hregC hM1 (by omega)⟩⟩
      (by grind)
    have F₁ : FrameB BkCh cc c₁ := frameB_mono f₁ (fun r hr => by simp [BkCh] at hr ⊢; omega)
    have F₂ : FrameB BkCh c₁ c₂ := frameB_mono (exec_frameB e₂ wr_absKey) (fun r hr => by simp [BkCh, hr])
    have hpo := post₂ H C hC1
    unfold AbsKeyOut at hpo; rw [v1, v2] at hpo
    exact ⟨c₂, _, .seq e₁ e₂, by dsimp only at hk₂; simp; omega, hpo, F₁.trans F₂⟩
  have bkR : ∀ r, R ≤ r → r < R + 300 → BkCh r = false := fun r h1 h2 => by
    simp only [BkCh, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨bprim_R' hR h1 h2, by omega⟩
  have bkB : ∀ r, 10700 ≤ r → r < 10704 → BkCh r = false := fun r h1 h2 => by
    simp only [BkCh, Bprim, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  obtain ⟨c₁, k₁, e₁, hk₁, r₁, f₁⟩ := runRec hw ha hb rfl rfl h34 hx hxe hyy
  obtain ⟨c₂, e₂, v₂, f₂⟩ := copies_run (P := P) [(10700, 50210), (10701, 50211),
    (10702, 50212), (10703, 50213)] c₁ e₁.wb_right
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl | rfl | rfl) q (rfl | rfl | rfl | rfl) <;> simp) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v₂
  obtain ⟨s0, s1, s2, s3⟩ := v₂
  have k12 : ∀ r, R ≤ r → r < R + 300 → c₂.nreg r = c.nreg r := fun r h1 h2 => by
    rw [f₂.1 r (by simp; omega), f₁.1 r (bkR r h1 h2)]
  have hA2 : c₂.nreg ALLOC = c.nreg ALLOC := by
    rw [f₂.1 ALLOC (by unfold ALLOC; simp), f₁.1 ALLOC (by unfold ALLOC BkCh Bprim; simp)]
  have hM2 : c₂.nmem = c.nmem := by rw [f₂.2.2.1, f₁.2.2.1]
  have hd2 : c₂.nreg d = c.nreg d := k12 d hd.1 hd.2
  have he2 : c₂.nreg e = c.nreg e := k12 e he.1 he.2
  obtain ⟨c₃, k₃, e₃, hk₃, r₃, f₃⟩ := runRec e₂.wb_right hd he hM2 hA2
    (by rw [k12 (R + 34) (by omega) (by omega), h34])
    (by grind) (by omega) (by grind)
  rw [hd2, he2] at r₃
  obtain ⟨c₄, e₄, v₄, f₄⟩ := copies_run (P := P) [(50201, 10700), (50202, 10701),
    (50203, 10702), (50204, 10703), (50205, 50210), (50206, 50211), (50207, 50212),
    (50208, 50213)] c₃ e₃.wb_right
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp) (by simp)
  simp at v₄
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := v₄
  have ar1 : AbsRec P c₄ 50201 ((chainModel C).pos (Qof P) ⟨c.nreg a, c.nreg b⟩).1 C.radius :=
    absRec_copy r₁ (by rw [l1, f₃.1 _ (bkB _ (by omega) (by omega)), s0])
      (by rw [l2, f₃.1 _ (bkB _ (by omega) (by omega)), s1])
      (by rw [l3, f₃.1 _ (bkB _ (by omega) (by omega)), s2])
      (by rw [l4, f₃.1 _ (bkB _ (by omega) (by omega)), s3])
  have ar2 : AbsRec P c₄ 50205 ((chainModel C).pos (Qof P) ⟨c.nreg d, c.nreg e⟩).1 C.radius :=
    absRec_copy r₃ l5 l6 l7 l8
  have hA4 : c₄.nreg ALLOC = c.nreg ALLOC := by
    rw [f₄.1 ALLOC (by unfold ALLOC; simp), f₃.1 ALLOC (by unfold ALLOC BkCh Bprim; simp), hA2]
  obtain ⟨c₅, k₅, e₅, hk₅, post₅, -⟩ := absCmp_meets P W c₄ e₄.wb_right
    ⟨hG, by unfold hostWords at hHW; omega, _, _, C.radius, ar1, ar2⟩ (by grind)
  have F1 : FrameB BxCh c c₁ := frameB_mono f₁ (fun r hr => by simp [BxCh, BkCh] at hr ⊢; tauto)
  have F2 : FrameB BxCh c₁ c₂ := frameB_mono f₂ (fun r hr => by simp [BxCh] at hr ⊢; omega)
  have F3 : FrameB BxCh c₂ c₃ := frameB_mono f₃ (fun r hr => by simp [BxCh, BkCh] at hr ⊢; tauto)
  have F4 : FrameB BxCh c₃ c₄ := frameB_mono f₄ (fun r hr => by simp [BxCh] at hr ⊢; omega)
  have F5 : FrameB BxCh c₄ c₅ := frameB_mono (exec_frameB e₅ wr_absCmp) (fun r hr => by simp [BxCh, hr])
  exact ⟨c₅, _, .seq e₁ (.seq e₂ (.seq e₃ (.seq e₄ e₅))),
    by dsimp only at hk₅; simp at hk₁ hk₃ hk₅ ⊢; omega, post₅ _ _ C.radius ar1 ar2,
    (((F1.trans F2).trans F3).trans F4).trans F5⟩

/-- **The wrapper with its register frame**: besides the oracle bands, only the block
`R … R + 299` changes. -/
theorem shotList_execR {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (hsh' : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ oracleBands)
    (hXl : X.CapLocal) {R : ℕ} (hR : RegsOK R) {P : Polygon} {W : ℕ} (c : Config)
    (hw : WordsBounded W c) (pre : ShotPre X Ok R P W c)
    (hroom : c.nreg ALLOC + shotCost (F (c.nreg (R + 7))) (c.nreg (R + 2)) ≤ W) :
    ∃ c' k, Exec P W (shotList sh R) c c' k ∧ k ≤ shotCost (F (c.nreg (R + 7))) (c.nreg (R + 2)) ∧
      ShotPost R P c c' ∧ FrameR oracleBands (fun r => R ≤ r ∧ r < R + 300) c c' k := by
  obtain ⟨hG, hHW, hX, hcap, hmwf, h0, hAB, hH3, H, C, hC, hreg, hOk, hm, harcs, hholes, o, ho,
    hol, hof, hoy, havoid⟩ := pre
  have hqn : (Qof P).n = P.n := by simp [Qof, shear, Polygon.n]
  have hreg' : HReg P c.nmem (c.nreg R) := fun _ H' C' hC' => by rw [hqn]; exact hreg H' hC'.1
  have hMD : ModelDescAt c.nmem (c.nreg R) (Qof P) (chainModel C) := Or.inl ⟨h0, H, C, hC, rfl⟩
  have hcost : shotCostG (F (c.nreg (R + 7))) 33700 (c.nreg (R + 2)) ≤
      shotCost (F (c.nreg (R + 7))) (c.nreg (R + 2)) := by
    unfold shotCostG nodeG shotCost
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨c', k, ex, hk, hpost, hfr⟩ := shotListG_execR hsh' hBs hXl hR
    (by simpa using band_R hR (i := 0) (by omega)) (Finset.Subset.refl _)
    (stable_ECh hR) (chainKc_keyG hR hm) opW_BkCh (chainXc_xG hR) opW_BxCh c hw
    ⟨hG, hHW, hX, hcap, hmwf, hMD, hreg', ⟨hmwf, h0, hC, hreg'⟩, hOk, hAB, hH3, harcs, hholes,
      o, ho, hol, hof, hoy, havoid⟩ (by omega)
  exact ⟨c', k, ex, by omega, hpost, hfr⟩

end

end ShotList

end Chazelle.Core
