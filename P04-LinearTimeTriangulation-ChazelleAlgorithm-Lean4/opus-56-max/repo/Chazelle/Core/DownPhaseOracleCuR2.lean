module

public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleCuR1

/-!
# WP-M (E7-B, RAM part 16): one sub-query of the interior cutter

A sub-query serves a subarc of `L ≤ n - 1` walk edges of the interior walk from `⟨u, sh⟩` to
`⟨(u + ee) mod n, eh⟩` (registers `170033 … 170037`, `SubOK`), at the unwrapped offset `off` from
the start `e₁` of the query: `sqC cu b` builds the chain `ch Q u L` and its descriptor (`chainI`),
then cuts its one chain arc (`τ ≤ L`) or its two chain arcs meeting at the top (`L < τ`), recorded
as slots `b`, `b + 1`.

* `str_one`, `str_twoA`, `str_twoB`: the stretches of the chain arcs;
* `sqC_exec`: the slot state advances from the unwrapped key of the start of the subarc to that of
  its end.
-/

namespace Chazelle.Core.IOrc

open Machine Programs SignK WalkKey SweepPrim

@[expose] public section

/-! ## The stretches of the chain arcs -/

section str

variable {Q : Polygon} {u L : ℕ} (hu : u < Q.n) (h1 : 1 ≤ L) (h2 : L + 1 ≤ Q.n)
  (hD : Q.DistinctHeights) (hn : 3 ≤ Q.n)

include hu hD hn in
/-- **The stretch of the one chain arc.** -/
theorem str_one (hs : tau Q u L h1 h2 ≤ L) :
    Stretch Q (ch Q u L h1 h2) u (6 + tau Q u L h1 h2) L := by
  have hA := agree_pre hu h1 h2
  rwd [min_eq_left] at hA
  exact ⟨hu, by omega, by rw [ch_m]; omega, ch_P, hD, hn, by omega, hA⟩

section
variable (hs : L < tau Q u L h1 h2)
include hs

include hu hD hn in
/-- **The stretch of the first of two chain arcs.** -/
theorem str_twoA :
    Stretch Q (ch Q u L h1 h2) u (6 + tau Q u L h1 h2) (2 * L - tau Q u L h1 h2) := by
  have hA := agree_pre hu h1 h2
  have_ht_2
  rwd [min_eq_right] at hA
  exact ⟨hu, by omega, by rw [ch_m]; omega, ch_P, hD, hn, by omega, hA⟩

include hu hD hn in
/-- **The stretch of the second of two chain arcs.** -/
theorem str_twoB :
    Stretch Q (ch Q u L h1 h2) ((u + (2 * L - tau Q u L h1 h2)) % Q.n) 6
      (L - (2 * L - tau Q u L h1 h2)) := by
  have_ht_2
  refine ⟨Nat.mod_lt _ (by omega), le_rfl, by rw [ch_m]; omega, ch_P, hD, hn, by omega,
    fun d hd => ?_⟩
  rw [Trans.iw_n, Nat.mod_add_mod, ← Trans.iw_n]
  exact (agree_post hu h1 h2 hs) d hd

end

end str

/-- **The slot state with fewer free slots.** -/
theorem SlotSt.mono {P : Polygon} {Hγ Gγ e₁ : ℕ} {V0 V : ℝ} {k k' : ℕ} {c : Config}
    (h : SlotSt P Hγ Gγ e₁ V0 V k c) (hk : k ≤ k') : SlotSt P Hγ Gγ e₁ V0 V k' c :=
  ⟨h.ok, fun j h1 h2 => h.free j (by omega) h2, h.bit, h.qG⟩

/-! ## The program -/

/-- **A sub-query of the interior cutter**, recorded as slots `b` (and `b + 1`). -/
def sqC (cu : Stmt) (b : ℕ) : Stmt :=
  chainI ;; .ifLtN 170037 170077
    (arcTwoAC ;; cutR cu b ;; arcTwoBC ;; cutR cu (b + 1))
    (arcOneC ;; cutR cu b)

/-- The registers of band `17` a sub-query of the cutter writes. -/
def BSQC (r : ℕ) : Bool :=
  decide (170038 ≤ r ∧ r < 170042) || decide (170046 ≤ r ∧ r < 170092) ||
    decide (170133 ≤ r ∧ r < 170147) || decide (170200 ≤ r ∧ r < 170220)

attribute [grind =] BSQC

/-! ## Execution -/

section exec

variable {P : Polygon} {W : ℕ} {O : OracleIface} {s : Stat}

/-- **A sub-query of the interior cutter.** -/
theorem sqC_exec {cu : Stmt} {G H : ℕ → ℕ}
    (hcu : CutterOK cu oracleBands G H O.gradeCtx OkModel) (c : Config) (hw : WordsBounded W c)
    (hS : SEnv P W O s c) {u L sh₀ ee eh off : ℕ}
    (h33 : c.nreg 170033 = u) (h34 : c.nreg 170034 = sh₀) (h35 : c.nreg 170035 = ee)
    (h36 : c.nreg 170036 = eh) (h37 : c.nreg 170037 = L)
    (hsub : SubOK P.sheared u L sh₀ ee eh) (hLγ : L ≤ s.γ) (hoff : u = (s.e₁ + off) % P.sheared.n)
    {b : ℕ} (hb : b + 2 ≤ 4) {V0 : ℝ}
    (hT : SlotSt P (H s.γ) (G s.γ) s.e₁ V0
      (s.e₁ + off + P.sheared.interiorModel.param P.sheared ⟨u, sh₀⟩) b c)
    (hroom : c.nreg ALLOC + 2 * G s.γ + 1204 * Nat.log 2 (2 * L) + 2600 ≤ W) :
    ∃ c' k, Exec P W (sqC cu b) c c' k ∧ k ≤ 2 * G s.γ + 1204 * Nat.log 2 (2 * L) + 2600 ∧
      SlotSt P (H s.γ) (G s.γ) s.e₁ V0 (s.e₁ + off + ee +
        P.sheared.interiorModel.param P.sheared ⟨(u + ee) % P.sheared.n, eh⟩) (b + 2) c' ∧
      SEnv P W O s c' ∧ Frame ioBands c c' k ∧
      (agreesOn r c' c, 170000 ≤ r → r < 180000 → BSQC r = false) := by
  have_hQ_2
  have_hW
  have h1 := hsub.h1
  have h2 := hsub.h2
  have hu := hsub.hu
  have hee := sub_ee_le hsub
  have hD : P.sheared.DistinctHeights := (goodShear_epsOf hS.good.2).2.1
  have hn3 : 3 ≤ P.sheared.n := by rw [hQ]; exact Chazelle.Jordan.simple_three_le hS.good.1
  set x := P.sheared.interiorModel.param P.sheared ⟨u, sh₀⟩ with hx
  set t := P.sheared.interiorModel.param P.sheared ⟨(u + ee) % P.sheared.n, eh⟩ with ht
  have hyL : (ee : ℝ) + t ≤ L := sub_y_le hsub
  have hx0 : 0 ≤ x := hsub.hs.1
  have hx1 : x < 1 := hsub.hs.2.1
  have ht0 : 0 ≤ t := hsub.he.1
  have hxy : x < ee + t := hsub.hxy
  set_C
  -- the chain
  obtain ⟨c₁, k₁, e₁, hk₁, hk₁', C₁, d78, dA, dm, dr, drr, drm, dout⟩ := chainI_exec c hw hS h33 h37
    (by omega) h1 h2 (hLγ.trans hS.cap) (by omega)
  have F₁ : Frame ioBands c c₁ k₁ := frame_chainI hk₁' dA dm dr drr drm dout
  have g₁ : agreesOn r c₁ c, 170000 ≤ r → r < 180000 → BSQC r = false :=
    fun r r1 r2 hr => dr r (by
      simp only [Bchain, Bk, Bool.or_eq_false_iff, decide_eq_false_iff_not]; grind)
      (by grind)
  have_b34
  -- the arc blocks keep the chain state and the slot state
  have keepArc : ∀ {d d' : Config}, FrameB BarcC d d' → CEnv P W O s u L h1 h2 d →
      CEnv P W O s u L h1 h2 d' := fun F hC => hC.keep (fun r hr => F.1 r (by
        unfold CRegs at hr; simp only [BarcC, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega))
      (by grind) (by rw [F.1 _ (by decide)])
  have keepArcT : ∀ {d d' : Config} {V : ℝ} {k : ℕ}, FrameB BarcC d d' →
      SlotSt P (H s.γ) (G s.γ) s.e₁ V0 V k d → SlotSt P (H s.γ) (G s.γ) s.e₁ V0 V k d' :=
    fun F hT' => hT'.keep (fun r r1 r2 => F.1 r (by
        simp only [BarcC, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega))
      (by grind) (by rw [F.1 _ (by decide)])
  have bandArc : ∀ {d d' : Config}, FrameB BarcC d d' → agreesOn r d' d, 170000 ≤ r → r < 180000 →
      BSQC r = false := fun F r r1 r2 hr => F.1 r (by
        simp only [BSQC, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr
        simp only [BarcC, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega)
  have bandCut : ∀ {d d' : Config} {k : ℕ}, (agreesOn r d' d, 170000 ≤ r → r < 180000 →
      (r < 170200 + 5 * k ∨ 170205 + 5 * k ≤ r)) → k < 4 →
      agreesOn r d' d, 170000 ≤ r → r < 180000 → BSQC r = false :=
    fun F hk r r1 r2 hr => F r r1 r2 (by
        simp only [BSQC, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hr; omega)
  have ks : C.model.key P.sheared ⟨6 + tau P.sheared u L h1 h2, sh₀⟩ =
      ((6 + tau P.sheared u L h1 h2 : ℕ) : ℝ) + x := by rw [key_eq, param_start hu h1 h2 sh₀]
  by_cases hs : tau P.sheared u L h1 h2 ≤ L
  · -- one chain arc
    set τ := tau P.sheared u L h1 h2 with hτd
    obtain ⟨c₂, k₂, e₂, hk₂, a1, a2, a3, a4, a45, a46, Fa⟩ := arcOneC_exec (P := P) c₁ e₁.wb_right
      C₁.r77 b34 b35 b36 C₁.r33 (by omega)
    have ke : C.model.key P.sheared ⟨6 + τ + ee, eh⟩ = ((6 + τ + ee : ℕ) : ℝ) + t := by
      rw [key_eq, param_end_one hu h1 h2 (e := ee) (h₂ := eh) hs (sub_he' hsub)]
    obtain ⟨c₃, k₃, e₃, hk₃, T₃, C₃, F₃, g₃⟩ := cutR_exec hcu c₂ e₂.wb_right (keepArc Fa C₁)
      (sa := ⟨6 + τ, sh₀⟩) (ea := ⟨6 + τ + ee, eh⟩) a1 a2 a3 a4 (chainArcs_one hsub hs hLγ) a45 a46
      (str_one hu h1 h2 hD hn3 hs) hoff
      (by grind)
      (by grind)
      (by grind) (k := b) (by omega)
      (by rw [show (s.e₁ : ℝ) + off - ((6 + τ : ℕ) : ℝ) +
        C.model.key P.sheared ⟨6 + τ, sh₀⟩ = s.e₁ + off + x by grind]; exact keepArcT Fa (hT.keep (by grind) dm (by omega))) (by rw [Fa.1 _ (by decide), dA]; omega)
    rw [show (s.e₁ : ℝ) + off - ((6 + τ : ℕ) : ℝ) +
        C.model.key P.sheared ⟨6 + τ + ee, eh⟩ = s.e₁ + off + ee + t by
        grind] at T₃
    refine ⟨c₃, _, e₁ ;; .ifLtN_false (by rw [C₁.r37, C₁.r77]; omega) (e₂ ;; e₃), by omega, T₃.mono (by omega), C₃.env,
      ((F₁.trans (frameIO_of_frameB (fun r h => barcC_io h) Fa k₂)).trans F₃).mono (by simp) (by omega), fun r r1 r2 hr => ?_⟩
    rw [bandCut g₃ (by omega) r r1 r2 hr, bandArc Fa r r1 r2 hr, g₁ r r1 r2 hr]
  · -- two chain arcs meeting at the top
    push Not at hs
    set τ := tau P.sheared u L h1 h2 with hτd
    obtain ⟨harcA, harcB⟩ := chainArcs_two hsub hs hLγ
    set L₁ := 2 * L - τ with hL₁
    have hle : L₁ ≤ ee := by rcases hsub.hee with ⟨-, h'⟩ | ⟨-, h', -⟩ <;> omega
    have ke : C.model.key P.sheared ⟨2 * L + 6, 0⟩ = ((2 * L + 6 : ℕ) : ℝ) := by
      rw [key_eq, param_hgt_zero, add_zero]
    have k6 : C.model.key P.sheared ⟨6, 0⟩ = ((6 : ℕ) : ℝ) := by
      rw [key_eq, param_hgt_zero, add_zero]
    have keB : C.model.key P.sheared ⟨6 + (ee - L₁), eh⟩ = ((6 + (ee - L₁) : ℕ) : ℝ) + t := by
      rw [key_eq, param_end_two hu h1 h2 (e := ee) (h₂ := eh) hs hle (sub_he' hsub)]
    have hL₁r : ((L₁ : ℕ) : ℝ) = 2 * L - τ := by rw [hL₁, Nat.cast_sub (by omega)]; grind
    have hel : ((ee - L₁ : ℕ) : ℝ) = ee - L₁ := Nat.cast_sub hle
    -- the first arc
    obtain ⟨c₂, k₂, e₂, hk₂, a1, a2, a3, a4, a45, a46, Fa⟩ := arcTwoAC_exec (P := P) c₁ e₁.wb_right
      C₁.r77 b34 C₁.r89 C₁.r33 (by omega) (by omega)
    obtain ⟨c₃, k₃, e₃, hk₃, T₃, C₃, F₃, g₃⟩ := cutR_exec hcu c₂ e₂.wb_right (keepArc Fa C₁)
      (sa := ⟨6 + τ, sh₀⟩) (ea := ⟨2 * L + 6, 0⟩) a1 a2 a3 a4 harcA a45 a46
      (str_twoA hu h1 h2 hD hn3 hs) hoff
      (by grind)
      (by grind)
      (by rw [ks, ke]; push_cast
          have : (τ : ℝ) + 1 ≤ 2 * L := by exact_mod_cast (by omega)
          linarith) (k := b) (by omega)
      (by rw [show (s.e₁ : ℝ) + off - ((6 + τ : ℕ) : ℝ) +
        C.model.key P.sheared ⟨6 + τ, sh₀⟩ = s.e₁ + off + x by grind]; exact keepArcT Fa (hT.keep (by grind) dm (by omega))) (by rw [Fa.1 _ (by decide), dA]; omega)
    rw [show (s.e₁ : ℝ) + off - ((6 + τ : ℕ) : ℝ) +
        C.model.key P.sheared ⟨2 * L + 6, 0⟩ = s.e₁ + ((off + L₁ : ℕ) : ℝ) by
        grind] at T₃
    -- the second arc
    obtain ⟨c₄, k₄, e₄, hk₄, a1', a2', a3', a4', a45', a46', Fb⟩ := arcTwoBC_exec (P := P) c₃
      e₃.wb_right C₃.r77 (show c₃.nreg 170035 = ee by
        rw [g₃ _ (by norm_num) (by norm_num) (by omega),
          bandArc Fa _ (by norm_num) (by norm_num) (by decide)]; omega) (show c₃.nreg 170036 = eh by
        rw [g₃ _ (by norm_num) (by norm_num) (by omega),
          bandArc Fa _ (by norm_num) (by norm_num) (by decide)]; omega) C₃.r89 C₃.r33 (by rw [C₃.env.r10, hQ]) hu (by omega) (by omega) (by omega)
    have C₄ := keepArc Fb C₃
    have hA₃ := F₃.2.2.2.2.2.2
    have hoff' : (u + L₁) % P.sheared.n = (s.e₁ + (off + L₁)) % P.sheared.n := by
      rw [hoff, Nat.mod_add_mod, Nat.add_assoc]
    obtain ⟨c₅, k₅, e₅, hk₅, T₅, C₅, F₅, g₅⟩ := cutR_exec hcu c₄ e₄.wb_right C₄
      (sa := ⟨6, 0⟩) (ea := ⟨6 + (ee - L₁), eh⟩) a1' a2' a3' a4' harcB a45' a46'
      (str_twoB hu h1 h2 hD hn3 hs) hoff' (off := off + L₁)
      (by grind)
      (by rw [keB]; push_cast; rw [hel]
          have : ((L - L₁ : ℕ) : ℝ) = L - L₁ := Nat.cast_sub (by omega)
          grind)
      (by rw [k6, keB]; push_cast; rw [hel]
          have : (L₁ : ℝ) < ee + t := by
            rcases hsub.hee with ⟨h0⟩ | ⟨h0⟩
            · have : (L₁ : ℝ) < ee := by exact_mod_cast (by omega)
              linarith
            grind
          linarith) (k := b + 1) (by omega)
      (by rw [show (s.e₁ : ℝ) + ((off + L₁ : ℕ) : ℝ) - ((6 : ℕ) : ℝ) +
        C.model.key P.sheared ⟨6, 0⟩ = s.e₁ + ((off + L₁ : ℕ) : ℝ) by grind]; exact keepArcT Fb T₃) (by
        rw [Fb.1 _ (by decide)]
        have := Fa.1 ALLOC (by decide)
        omega)
    rw [show (s.e₁ : ℝ) + ((off + L₁ : ℕ) : ℝ) - ((6 : ℕ) : ℝ) +
        C.model.key P.sheared ⟨6 + (ee - L₁), eh⟩ = s.e₁ + off + ee + t by
        grind] at T₅
    refine ⟨c₅, _, e₁ ;; .ifLtN_true (by rw [C₁.r37, C₁.r77]; omega) (e₂ ;; e₃ ;; e₄ ;; e₅), by omega, T₅, C₅.env,
      ((((F₁.trans (frameIO_of_frameB (fun r h => barcC_io h) Fa k₂)).trans F₃).trans (frameIO_of_frameB (fun r h => barcC_io h) Fb k₄)).trans F₅).mono (by simp) (by omega),
      fun r r1 r2 hr => ?_⟩
    rw [bandCut g₅ (by omega) r r1 r2 hr, bandArc Fb r r1 r2 hr, bandCut g₃ (by omega) r r1 r2 hr,
      bandArc Fa r r1 r2 hr, g₁ r r1 r2 hr]
