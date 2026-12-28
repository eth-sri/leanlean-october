module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvKey2Lab

/-!
# The sweep (WP-D), stage 3: the next key (task K), skipping the stops at the key

`skipS next`: if the stop `sP` is at the offset of the key `(kE, kH)` (compared by `callOff`),
its labels are appended (`stopLab`), `sP` is incremented and `next` runs.  Since there are at most
two stops at one offset, `skipS (skipS skip)` skips all of them: `skip2_irs` (`SkDone`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepPrim WalkEmbed SweepRam Sweep

@[expose] public section

variable {A i K j : ℕ}

/-- **Skip the stop `sP` if it is at the key**, then run `next`. -/
def skipS (next : Stmt) : Stmt :=
  .ifLtN sP sC
    (block ldStopL ;; callOff (sw 2) kE kH kqSE kqSH cGW kqO ;;
      .ifLtN K0 kqO .skip (stopLab ;; block [.addN sP sP K1] ;; next))
    .skip

/-- The registers the skipping writes. -/
def SkR (r : ℕ) : Prop := r = sP ∨ r = kqSE ∨ r = kqSH ∨ r = kqO ∨ r = kqO + 1 ∨ KStR r

attribute [grind =] SkR

/-- **The context of the skipping**: `c` is the configuration at the start of the next-key step,
`d₀` the one at the start of the skipping. -/
structure SkCtx (P : Polygon) (J : Merge.Junction) (c d₀ : Config) : Prop where
  hsP : d₀.nreg sP = c.nreg sP
  hsC : d₀.nreg sC = c.nreg sC
  hsB : d₀.nreg sB = c.nreg sB
  haB : d₀.nreg aB = c.nreg aB
  hA : c.nreg ALLOC ≤ d₀.nreg ALLOC
  hm : ∀ x, x < c.nreg ALLOC → d₀.nmem x = c.nmem x
  hpk : P.PosW J (d₀.nreg kE) (d₀.nreg kH)
  hmin : c.nreg sP < c.nreg sC → P.offK J (d₀.nreg kE) (d₀.nreg kH) ≤
    P.offK J (stopE c (c.nreg sP)) (stopH c (c.nreg sP))
  hps : ∀ i, i < c.nreg sC → P.PosW J (stopE c i) (stopH c i)
  hsort : ∀ i i', i ≤ i' → i' < c.nreg sC →
    P.offK J (stopE c i) (stopH c i) ≤ P.offK J (stopE c i') (stopH c i')
  htwo : ∀ i, i + 2 < c.nreg sC →
    P.offK J (stopE c i) (stopH c i) < P.offK J (stopE c (i + 2)) (stopH c (i + 2))
  hsBA : c.nreg sB + 5 * c.nreg sC ≤ c.nreg ALLOC
  haBA : c.nreg aB + 5 * c.nreg sC ≤ c.nreg ALLOC

/-- **The invariant of the skipping** after `j` skipped stops. -/
def SkInv (P : Polygon) (J : Merge.Junction) (c d₀ d : Config) (j : ℕ) : Prop :=
  EFr SkR d₀ d ∧ d.nreg sP = c.nreg sP + j ∧ c.nreg sP + j ≤ c.nreg sC ∧ j ≤ 2 ∧
  (∀ i, c.nreg sP ≤ i → i < c.nreg sP + j →
    P.offK J (stopE c i) (stopH c i) = P.offK J (d₀.nreg kE) (d₀.nreg kH)) ∧
  d.nreg kqN ≤ 4 ∧
  d.lblOf kqN kqL = addLs (d₀.lblOf kqN kqL)
    ((List.range' (c.nreg sP) j).flatMap (stopLabs c.nmem (c.nreg aB))) ∧
  d.nreg kqA ≤ 1 ∧
  (d.nreg kqA = 1 ↔ ∃ i, c.nreg sP ≤ i ∧ i < c.nreg sP + j ∧ c.nmem (c.nreg aB + 5 * i) = 1)

/-- **The end of the skipping**: the next stop is not at the key. -/
def SkDone (P : Polygon) (J : Merge.Junction) (c d₀ d : Config) : Prop :=
  ∃ j, SkInv P J c d₀ d j ∧ (d.nreg sP < c.nreg sC →
    P.offK J (stopE c (d.nreg sP)) (stopH c (d.nreg sP)) ≠ P.offK J (d₀.nreg kE) (d₀.nreg kH))

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c d₀ d : Config} {J : Merge.Junction} {N₁ N₂ : NF}

theorem kqGW_lt (J : Merge.Junction) : gW J < J.whole.model.W.n := by
  unfold gW; rw [cm_n]; have := tpos_lt J.whole J.m₁; omega

theorem stopLabs_congr {m m' : ℕ → ℕ} (h : ∀ t, t < 4 → m' (A + 5 * i + t) = m (A + 5 * i + t)) :
    stopLabs m' A i = stopLabs m A i := by
  have h0 := auto h 0; simp only [Nat.add_zero] at h0
  unfold stopLabs
  rwd [h0, h]
  split_ifs
  · apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    have := auto h (2 + t)
    grind
  grind

theorem skInv_zero (hS : SkCtx P J c d₀) (hsC : c.nreg sP ≤ c.nreg sC) (hN : d₀.nreg kqN ≤ 4)
    (hA : d₀.nreg kqA = 0) : SkInv P J c d₀ d₀ 0 :=
  ⟨EFr.refl _ _, by grind [SkCtx.hsP], by omega, by norm_num, by omega, hN,
    by simp [addLs], by omega, by omega⟩

section
variable (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hS : SkCtx P J c d₀)
include E hS

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- **One skip.** -/
theorem skipS_irs {next : Stmt} {Q : Config → Prop}
 (hId : IInv W c₀ d)
    (hj1 : j ≤ 1) (hj : SkInv P J c d₀ d j) (hroom : d.nreg ALLOC + 11200 ≤ W)
    (hnext : ∀ d', IInv W c₀ d' → d'.nreg ALLOC ≤ d.nreg ALLOC + 11200 →
      SkInv P J c d₀ d' (j + 1) → IRS P W c₀ next d' K Q)
    (hstop : ∀ d', SkDone P J c d₀ d' → Q d') :
    IRS P W c₀ (skipS next) d (11200 + K) Q := by
  obtain ⟨fr, hsP, hjC, hj2, hoff, hN, hlb, hA1, hAiff⟩ := hj
  have nSk : ∀ r, (r = sC ∨ r = sB ∨ r = aB ∨ r = kE ∨ r = kH) → ¬ SkR r ∧ 240000 ≤ r ∧ r < 250000 :=
    fun r hr => by
      simp only [sC, sB, aB, kE, kH, sw] at hr
      exact ⟨by simp only [SkR, KStR, LblR]; kqr, by kqr, by kqr⟩
  have kp : agreesOn r d d₀, (r = sC ∨ r = sB ∨ r = aB ∨ r = kE ∨ r = kH) :=
    fun r hr => auto fr.kkeep
  have eSC := (kp _ (Or.inl rfl)).trans hS.hsC
  have eSB := (kp _ (by omega)).trans hS.hsB
  have eAB := (kp _ (by omega)).trans hS.haB
  have hAd : c.nreg ALLOC ≤ d.nreg ALLOC := hS.hA.trans fr.2.1
  have hmem : sameBelow (c.nreg ALLOC) d.nmem c.nmem := fun x hx =>
    (fr.2.2 x (lt_of_lt_of_le hx hS.hA)).trans (hS.hm x hx)
  set o' := P.offK J (d₀.nreg kE) (d₀.nreg kH) with ho'
  unfold skipS
  by_cases hsd : d.nreg sP < d.nreg sC
  · have hs : c.nreg sP + j < c.nreg sC := by omega
    set i := c.nreg sP + j with hi
    refine IRS.mono (K := 11102 + K + 2) (IRS.ifT hsd ?_) (by omega) fun _ h => h
    have hsBA := hS.hsBA
    have haBA := hS.haBA
    refine (IRS.seq (K₂ := 11095 + K) (auto ldStop_irs hId (E.hK.fix hId).2.1)
      ?_).mono (by omega) fun _ h => h
    rintro d₁ hI₁ hA₁ hA₁' ⟨s1, s2, s3, s4⟩
    rwd [eSB, hsP, hmem] at s1
    rwd [eSB, hsP, hmem] at s2
    change d₁.nreg kqSE = stopE c i at s1
    change d₁.nreg kqSH = stopH c i at s2
    have fr1 : EFr SkR d d₁ := ⟨by grind,
      by omega, by grind⟩
    have eKE1 : d₁.nreg kE = d₀.nreg kE := auto (s3 _ (by kqr) (by kqr) (by kqr)).trans
    have eKH1 : d₁.nreg kH = d₀.nreg kH := auto (s3 _ (by kqr) (by kqr) (by kqr)).trans
    have hgw₁ := E.gw' hI₁
    have hpi := hS.hps i hs
    refine IRS.seq (K₂ := 87 + K) (auto callOff_irs hI₁ (E.ctxW' hI₁)
      _
      _ (by rw [eKE1]; exact hS.hpk.1)
      (by rw [s1]; exact hpi.1) (by grind [kqGW_lt]) (by rw [eKE1, eKH1]; exact hS.hpk.2.1)
      (by rw [s1, s2]; exact hpi.2.1) (by rw [eKE1, eKH1]; exact hS.hpk.2.2)
      (by rw [s1, s2]; exact hpi.2.2)) ?_ |>.mono (by omega) fun _ h => h
    rintro d₂ hI₂ hA₂ hA₂' ⟨b1, -, k₂, ha₂, hm₂⟩
    rw [show ((d₁.nreg cGW : ℕ)) = (gW J) by grind, eKE1, eKH1, s1, s2] at b1
    change BitIs d₂ kqO (o' < P.offK J (stopE c i) (stopH c i)) at b1
    have same : agreesOn r d₂ d, r = sP ∨ r = kqA ∨ LblR kqN kqL r := by
      intro r hr
      have hr' : r = sP ∨ r = kqA ∨ (kqN ≤ r ∧ r < kqL + 4) := by
        grind
      have hr'' : r = 242450 ∨ (242488 ≤ r ∧ r < 242494) := by
        grind
      rw [auto k₂ r (not_oracle_sw (by omega) (by omega))]
      exact auto s3 r
    have eSP2 : d₂.nreg sP = i := by grind
    have eN2 : d₂.nreg kqN = d.nreg kqN := auto same
    have eA2 : d₂.nreg kqA = d.nreg kqA := by grind
    have lb2 : d₂.lblOf kqN kqL = d.lblOf kqN kqL := auto kqLblOf_eq
    have fr02 := fr.trans (fr1.trans ⟨by grind, ha₂, hm₂⟩)
    have k02 := (E.hK.fix hI₂).1
    by_cases h2 : d₂.nreg K0 < d₂.nreg kqO
    · rw [k02] at h2
      have hlt := b1.2.1 (by have := b1.1; omega)
      refine IRS.mono (K := 0 + 2) (auto IRS.ifT _ (IRS.skip hI₂ rfl)) (by omega) ?_
      rintro d' rfl
      refine hstop d₂ ⟨j, ⟨fr02, by omega, hjC, hj2, hoff, by omega,
        by grind, by omega, by rw [eA2]; omega⟩, fun _ => ?_⟩
      grind
    · rw [k02] at h2
      have hnlt : ¬ o' < P.offK J (stopE c i) (stopH c i) := fun h => by have := b1.2.2 h; omega
      have hle : o' ≤ P.offK J (stopE c i) (stopH c i) := by
        rcases Nat.eq_zero_or_pos j with hj0 | hjpos
        · have := auto hS.hmin
          rw [hi, hj0, Nat.add_zero]; omega
        · rw [← auto hoff (c.nreg sP)]
          grind [SkCtx.hsort]
      refine IRS.mono (K := 85 + K + 2) (IRS.ifF (by omega) ?_) (by omega)
        fun _ h => h
      have eAB2 : d₂.nreg aB = c.nreg aB := by
        rw [auto fr02.kkeep]
        grind
      have hmem2 : sameBelow (c.nreg ALLOC) d₂.nmem c.nmem := by grind
      refine IRS.seq (K₂ := 1 + K) (auto stopLab_irs hI₂ E.hK) ?_ |>.mono (by omega) fun _ h => h
      rintro d₃ hI₃ hA₃ hA₃' ⟨t1, t2, t3, t4, t5, t6⟩
      rw [eAB2, eSP2, auto stopLabs_congr (m := c.nmem)] at t4
      rwd [eAB2, eSP2, hmem2] at t5 t6
      have hK₃ := E.hK.fix hI₃
      have eSP3 : d₃.nreg sP = i := by
        rw [t1 _ (by unfold KStR LblR; kqr)]; omega
      refine IRS.seq (IRS.block [.addN sP sP K1] hI₃
        ⟨⟨auto iscr_sw', by rw [eSP3, hK₃.2.1]; omega⟩, trivial⟩) ?_
      rintro d₄ hI₄ hA₄ hA₄' hd₄
      have v1 : d₄.nreg sP = i + 1 := by
        rw [hd₄]; simp [regB, regI, eSP3, hK₃.2.1]
      have v2 : keeps d₄ d₃ [sP] := fun r hr => by
        rw [hd₄]; simp [regB, regI, upd, hr]
      have mem4 : d₄.nmem = d₃.nmem := by grind
      refine hnext d₄ hI₄ (by omega) ?_
      have eN4 : d₄.nreg kqN = d₃.nreg kqN := v2 _ (by kqr)
      have eA4 : d₄.nreg kqA = d₃.nreg kqA := v2 _ (by kqr)
      refine ⟨fr02.trans ⟨by grind,
          by omega, by grind⟩, by omega, by omega, by omega, fun i' h1 h2 => ?_, by omega,
        ?_, ?_, ?_⟩
      · rcases Nat.lt_or_ge i' i with h | h
        · exact hoff i' h1 h
        · grind
      · rw [show d₄.lblOf kqN kqL = d₃.lblOf kqN kqL from auto kqLblOf_eq, t4, lb2, hlb, ← kqAddLs_append, ← List.flatMap_singleton (f := stopLabs c.nmem
          (c.nreg aB)), ← List.flatMap_append, List.range'_1_concat]
      · by_cases hf : c.nmem (c.nreg aB + 5 * i) = 1
        · rw [eA4, t5 hf]
        · rwa [eA4, t6 hf, eA2]
      · by_cases hf : c.nmem (c.nreg aB + 5 * i) = 1
        · rw [eA4, t5 hf]
          exact ⟨fun _ => ⟨i, by omega, by omega, hf⟩, fun _ => rfl⟩
        · rw [eA4, t6 hf, eA2, hAiff]
          constructor
          · grind
          · rintro ⟨i', h1, h2, h3⟩
            refine ⟨i', h1, ?_, h3⟩
            rcases Nat.lt_or_ge i' i with h | h
            · omega
            · exact absurd (show i' = i by omega ▸ h3) hf
  · refine IRS.mono (K := 0 + 2) (IRS.ifF hsd (IRS.skip hId rfl)) (by omega) ?_
    rintro d' rfl
    exact hstop d ⟨j, ⟨fr, hsP, hjC, hj2, hoff, hN, hlb, hA1, hAiff⟩, by omega⟩

/-- **The two skips.** -/
theorem skip2_irs
    (hId₀ : IInv W c₀ d₀) (h0 : SkInv P J c d₀ d₀ 0) (hroom : d₀.nreg ALLOC + 22400 ≤ W) :
    IRS P W c₀ (skipS (skipS .skip)) d₀ 22400 (SkDone P J c d₀) := by
  refine (skipS_irs (K := 11200) E hS hId₀ (by norm_num) h0 (by omega) (fun d' hI' hA' h1 => ?_)
    fun _ h => h).mono le_rfl (by grind)
  refine (skipS_irs (K := 0) E hS hI' le_rfl h1 (by omega) (fun d'' hI'' _ h2 => IRS.skip hI'' ?_)
    fun _ h => h).mono le_rfl (by grind)
  refine ⟨2, h2, fun hlt => ?_⟩
  obtain ⟨-, hsP, -, -, hoff, -⟩ := h2
  rw [hsP, ← auto hoff (c.nreg sP)]
  grind [SkCtx.htwo]
