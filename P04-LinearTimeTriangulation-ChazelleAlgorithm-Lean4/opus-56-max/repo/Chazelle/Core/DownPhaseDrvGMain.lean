module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvGInit
public import Chazelle.Core.DownPhaseDrvRRegSpec
public import Chazelle.Core.ShootCutGrade

/-!
# Down-phase driver, region procedure (D5), part 10: the contract

**`DrvG.regionSpec (hM : MergeSpec) (hSC : ShootCutSpec O) (hPc : PieceSpec O) :
DrvR.RegionSpec O`**.  The program `rgS sp (mk sh cu)` (`DownPhaseDrvGProg`) with the piece
procedure of `PieceSpec`, the merge of `MergeSpec` and the oracles of `ShootCutSpec`: the leaf
table (`plS`), the pieces in chain order (connectors and leaves, `lfLoop`, `finCon`) merged one by
one (`mgStep`), at most `120` merges (at most `60` leaves), cost `rgK (lemma41Nat μ + 1)`.
-/

namespace Chazelle.Core.DrvG

open Machine Programs BuildRam DrvR

@[expose] public section

/-- The constant of the region procedure. -/
def rgK (κP κM κs : ℕ) : ℕ := 121 * κP + 121 * mcK κM κs + 200000

attribute [grind =] rgK

theorem lfB_def (pc : ℕ) : lfB pc = 2 * pc + 30 := rfl

section exec

variable {O : OracleIface} {P : Polygon} {W : ℕ}

set_option maxHeartbeats 16000000 in
/-- **The region procedure, one run.** -/
theorem rgS_run {sp sM : Stmt} {κP κs : ℕ} {κ : ℕ → ℕ} (hsp : PcMeets O sp κP)
    (hM : L41.MergeMeets sM κ (L41.scF κs) (L41.scG κs) cutGran O.gradeCtx OkModel)
    (c : Config) (hw : WordsBounded W c)
    (hPre : P.GoodEnv ∧ hostWords P.n ≤ W ∧
      O.gradeCtx.holds P c.nmem (c.nreg 219205) (c.nreg ALLOC) ∧
      7 ≤ c.nreg 219202 ∧ c.nreg 219202 ≤ c.nmem (c.nreg 219205) ∧
      c.nreg 219203 = 2 ^ c.nreg 219202 ∧
      2 * gradeGran (c.nreg 219202) ≤ c.nreg 219204 ∧ 128 ≤ c.nreg 219204 ∧
      c.nreg 219204 ≤ 4096 * 2 ^ Cost.ceilBeta (c.nreg 219202) ∧
      c.nreg 219204 + 129 ≤ O.gradeCtx.cap P c.nmem (c.nreg 219205) ∧
      ∃ H : Host, Robust (c.nreg ALLOC) c.nmem (fun m => HostAt m (c.nreg 219200) H) ∧
        c.nreg 219200 + 3 * H.length + 1 ≤ c.nreg ALLOC ∧
        H.length ≤ 20 ∧ HostWF P.sheared.n H ∧ HostRegular P.sheared.n H ∧
        (H.poly P.sheared).Simple ∧
        c.nreg 219201 = (H.pts P.sheared.n).length ∧ 3 ≤ c.nreg 219201 ∧
        ∀ a ℓ, HostItem.run a ℓ ∈ H → ℓ ≤ 2 * c.nreg 219203)
    (hroom : c.nreg ALLOC + rgK κP (κ 130) κs * (lemma41Nat (c.nreg 219202) + 1) ≤ W) :
    ∃ c' k, Exec P W (rgS sp sM) c c' k ∧
      k ≤ rgK κP (κ 130) κs * (lemma41Nat (c.nreg 219202) + 1) ∧
      ((agreesOn q c' c, bandOf q = bDownDrv → (q < 218000 ∨ 220000 ≤ q)) ∧
      c.nreg ALLOC ≤ c'.nreg 219210 ∧ c.nreg ALLOC ≤ c'.nreg 219211 ∧
      c.nreg 219204 ≤ c'.nreg 219212 ∧ c'.nreg 219212 ≤ c.nreg 219204 + 128 ∧
      ModelDescWF P (c'.nreg ALLOC) c'.nmem (c'.nreg 219210) ∧
      ∀ (H : Host) (C : Chain), HostAt c.nmem (c.nreg 219200) H → C.P = H.poly P.sheared →
        C.s = 0 → C.m + 1 = C.P.n →
        Robust (c'.nreg ALLOC) c'.nmem
          (fun m => m (c'.nreg 219210) = 0 ∧
            ChainDescAt m (c'.nreg 219210 + 1) P.sheared H C ∧
            m (c'.nreg 219210 + 1) = c.nreg 219200) ∧
        ∃ N, NFWithin c'.nmem (c'.nreg 219211) (c'.nreg ALLOC) N ∧
          IsCanonicalNF C.model P.sheared N (c'.nreg 219212) regCap) ∧
      Frame drvBands c c' k := by
  obtain ⟨hG, hWn, hX0, hμ7, hμg0, hC, hg0, h128, hg1, hcap0, H, hHA0, hHB0, hHl, hwf, hreg,
    hsimp, hNP, hNP3, hruns⟩ := hPre
  have_hAL
  have hqn : P.sheared.n = P.n := shear_n _ _
  have hn3 := hG.1.1
  have hhw : hostWords P.n = 256 * P.n + 16 := rfl
  set μ := c.nreg 219202 with hμ
  set L := lemma41Nat μ with hLdef
  set pc := pcB κP (κ 130) κs L with hpc
  have hrgK : 121 * pc + 5000 ≤ rgK κP (κ 130) κs * (L + 1) := by
    unfold rgK; rw [hpc]; unfold pcB
    grind
  have hHA0' := hHA0.holds
  have hwfP := hqn ▸ hwf
  have hK60 : (hostLeaves P.n (2 ^ μ) 0 H).length ≤ 60 := by
    have := auto hostLeaves_length_le (n := P.n) (C := 2 ^ μ) Nat.one_le_two_pow H 0
    omega
  obtain ⟨c₁, k₁, e₁, hk₁, a00, a02, m₁, f₁, rr₁⟩ := rgInit0_exec (P := P) c hw
  have_hA₁
  have g₁ : keeps c₁ c [219000, 219002] := by grind
  -- the leaf table
  obtain ⟨c₂, k₂, e₂, hk₂, hw₂, t03, t04, tA, tT, tlow, tK, tB, rr₂, rm₂, ro₂⟩ :=
    auto plS_exec (C := 2 ^ μ) Nat.one_le_two_pow hn3 c₁ e₁.wb_right a00 _
      _ hwfP _
      _ (by
      have := Host.pts_length_le hwfP
      have : H.length * P.n ≤ 20 * P.n := Nat.mul_le_mul_right _ hHl
      omega)
  set K := (hostLeaves P.n (2 ^ μ) 0 H).length with hK
  have t9 : c₂.nreg 9999 = c.nreg ALLOC + 3 * K := by grind
  obtain ⟨c₃, e₃, g₃, rr₃, m₃, rm₃, ro₃⟩ := auto rgPad_exec (P := P) c₂
  have t9₃ : c₃.nreg 9999 = c.nreg ALLOC + 3 * K := by grind
  have hk₃ : 3 * (c₂.nreg 9999 - c₂.nreg 219003) + 4 = 9 * K + 4 := by omega
  obtain ⟨c₄, k₄, e₄, hk₄, mg₄, b100, b101, b103, b104, b107, b230, b231, b220, b221, b222, b223,
      b224, b9, hm₄, f₄, rr₄⟩ := auto rgInit1_exec (P := P) c₃ e₃.wb_right (HB := c.nreg 219200)
    (NP := c.nreg 219201) (T := c.nreg ALLOC) (Hl := H.length)
    _ _ _
    (by rw [(show ∀ a, a < c.nreg ALLOC → c₃.nmem a = c.nmem a by grind) _ (by omega)]; exact hHA0'.1)
  have g₄ := f₄.1
  have g₀₄ : agreesOn q c₄ c, (q < 219000 ∨ (219029 < q ∧ q < 219100) ∨ (219107 < q ∧ q < 219140) ∨
      (219146 < q ∧ q < 219220) ∨ (219231 < q ∧ q ≠ 219250 ∧ q ≠ 219251)) → q ≠ 9999 := fun q h1 h2 => by
    rw [g₄ q (by simp only [Bi1, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega),
      auto (show ∀ q, (q < 219000 ∨ (219029 < q ∧ q ≠ 219250 ∧ q ≠ 219251)) → q ≠ 9999 →
      c₃.nreg q = c.nreg q by grind) q]
  have hA₄ : c₄.nreg ALLOC = c.nreg ALLOC + 3 * K + 3 := by
    grind
  have hK₄ : c₄.nreg 219004 = K := by
    rwd [g₄, g₃, t04]
  let R : RData := ⟨H, c.nreg 219200, c.nreg 219201, μ, c.nreg 219204, c.nreg 219205, c₄.nmem,
    c₄.nreg ALLOC, c.nreg ALLOC⟩
  have hleaves : R.leaves P = hostLeaves P.n (2 ^ μ) 0 H := by
    grind [RData.leaves]
  have hglt := gradeRaw_handle_lt hX0
  have hF : RFacts O P W R := by
    refine ⟨hG, hWn, (hHA0.transport (by grind)).mono (by grind),
      by grind, hHl, hwf, hreg, hsimp, hNP,
      hNP3,
      by grind, hμ7,
      by grind, hg0, h128, hg1,
      by grind [Core.OracleIface.gradeCtx],
      (O.gradeCtx.local_ P _ _ _ _ (by grind) hX0 |> O.gradeCtx.mono P _ _ _
        _ (by grind)), ?_, ?_, ?_⟩
    · grind
    · grind
    · have := gradeCtx_cap_le (by omega) hX0
      grind
  have hRl : (R.leaves P).length = K := by grind
  have hKL : K * lfB pc ≤ 60 * lfB pc := Nat.mul_le_mul_right _ hK60
  obtain ⟨c₅, k₅, e₅, I₅, hk₅, fr₅⟩ := lfLoop_exec hsp hM hF c₄ (show LInv P W R c.nreg (lfB (pcB κP (κ 130) κs (lemma41Nat R.μ)))
      (pcB κP (κ 130) κs (lemma41Nat R.μ) + 2) 0 c₄ by
      refine ⟨e₄.wb_right, fun q hq hq' => auto g₀₄ q, b220, by omega, ⟨auto g₀₄, auto g₀₄,
          auto g₀₄, auto g₀₄, auto g₀₄,
          b230, b231, b223, by
            rwd [g₄, g₃, t03, hA₁], mg₄, b100, b101, b103, by grind,
          b107, by grind, le_refl _⟩,
        by omega, Nat.zero_le _, ?_, 0, R.γ₀, b221, by
          rw [List.drop_zero]
          have := auto hostLeaves_gaps (C := 2 ^ μ) Nat.one_le_two_pow _ hwf hHl
            (degCount_le_one hsimp)
          grind, by omega⟩
      show c₄.nreg ALLOC + ((R.leaves P).length - 0) * lfB pc + (pc + 2) ≤ W
      rw [hRl, hA₄, Nat.sub_zero]
      rw [lfB_def] at hKL ⊢
      omega)
  obtain ⟨c₆, k₆, γf, e₆, hk₆, hw₆, E₆, A₆, hγf, hγf', o₆, fr₆⟩ := finCon_exec hsp hM hF c₅ I₅
  -- the outputs
  obtain ⟨c₇, k₇, e₇, hk₇, z10, z11, z12, m₇, f₇⟩ : runsEq P W rgOut c₆ 3 c₇,
    c₇.nreg 219210 = c₆.nreg 219110 ∧ c₇.nreg 219211 = c₆.nreg 219111 ∧
      c₇.nreg 219212 = c₆.nreg 219113 ∧ c₇.nmem = c₆.nmem ∧
      FrameM (fun q => decide (219210 ≤ q ∧ q ≤ 219212)) c₆ c₇ := by
    obtain ⟨c₇, k₇, e₇, hk₇, z10, z11, z12, m₇⟩ : runsEq P W rgOut c₆ 3 c₇,
      c₇.nreg 219210 = c₆.nreg 219110 ∧ c₇.nreg 219211 = c₆.nreg 219111 ∧
        c₇.nreg 219212 = c₆.nreg 219113 ∧ c₇.nmem = c₆.nmem := by
      have hw := hw₆
      exec_block
      refine ⟨rfl, ?_, ?_, ?_, rfl⟩ <;> config_simp
    exact ⟨c₇, k₇, e₇, hk₇, z10, z11, z12, m₇, auto exec_frameM⟩
  -- the frames
  have Fr := (((((frame_band (fun q hq => by
      simp only [decide_eq_true_eq] at hq; simp only [bandOf, bDownDrv]; omega) f₁ m₁ k₁).trans (show Frame drvBands c₁ c₃ (k₂ + (3 * (c₂.nreg 9999 - c₂.nreg 219003) + 4)) by
      refine ⟨fun r hr hrA => ?_, by grind, fun a ha => ?_,
        by grind, by grind, ?_, ?_⟩
      · have hb : bandOf r ≠ bDownDrv := fun h => hr (h ▸ bDownDrv_mem_drvBands)
        simp only [bandOf, bDownDrv] at hb
        rwd [g₃, auto (show ∀ q, (q < 219001 ∨ 219029 < q) → q ≠ 9999 → c₂.nreg q = c₁.nreg q by grind) r]
      all_goals grind)).trans (show Frame drvBands c₃ c₄ k₄ by
      refine ⟨fun r hr hrA => g₄ r ?_, by grind, by grind,
        (by grind), f₄.2.2.2, ?_, ?_⟩
      · have hb : bandOf r ≠ bDownDrv := fun h => hr (h ▸ bDownDrv_mem_drvBands)
        simp only [bandOf, bDownDrv] at hb
        simp only [Bi1, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        omega
      all_goals grind)).trans fr₅).trans fr₆).trans (frame_band (fun q hq => by
      simp only [bandOf, bDownDrv]; grind) f₇ m₇ k₇)
  simp only [Finset.union_self] at Fr
  -- the cost
  have hk₅' : (lfB (pcB κP (κ 130) κs (lemma41Nat R.μ)) + 2) * (R.leaves P).length ≤
      (lfB pc + 2) * 60 := by rw [hRl]; exact Nat.mul_le_mul_left _ hK60
  have hA₇ : c₇.nreg ALLOC = c₆.nreg ALLOC := auto f₇.1 ALLOC
  have hNPn : (H.poly P.sheared).n = c.nreg 219201 := by rw [DownMath.host_poly_n, hNP]
  refine ⟨c₇, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇, by
      rw [hk₃]
      have e1 : pcB κP (κ 130) κs (lemma41Nat R.μ) = pc := rfl
      rw [show lfB (pcB κP (κ 130) κs (lemma41Nat R.μ)) = 2 * pc + 30 from rfl] at hk₅' hk₅
      omega,
    ⟨fun q hq hq' => ?_, ?_, ?_, ?_, ?_, ?_, fun H' C hH' hP hs hm => ?_⟩,
    by grind⟩
  · rw [auto f₇.1 q,
      o₆ q hq hq']
    exact I₅.keep q hq hq'
  · rw [z10]; have := A₆.lo1; grind
  · rw [z11]; have := A₆.lo2; grind
  · rw [z12, A₆.r13]; omega
  · rw [z12, A₆.r13]; grind
  · -- the model descriptor
    have hC1 : 1 ≤ c.nreg 219201 - 1 := by omega
    let C : Chain := ⟨H.poly P.sheared, 0, c.nreg 219201 - 1, hC1, by omega⟩
    obtain ⟨hdR, N, -⟩ := A₆.desc C rfl rfl rfl
    obtain ⟨d0, d1, d2⟩ := hdR.holds
    have hHA6 : HostAt c₆.nmem (c.nreg 219200) H := (E₆.hostAt hF).holds
    refine ⟨by rw [z10, hA₇]; exact A₆.dA, fun _ => ?_⟩
    rw [z10, hA₇, m₇]
    exact auto DrvR.chainWF_host hHA6 _ hwfP
      (by have := E₆.alloc; grind) d2 d1
      (by have := A₆.dA; omega)
  · -- the chain and its normal form
    have hHH : H' = H := NFLoc.hostAt_unique hH' hHA0'
    subst hHH
    obtain ⟨hdR, N, hN, hc⟩ := auto A₆.desc C
    rw [z10, z11, z12, hA₇, m₇, A₆.r13]
    exact ⟨Robust.imp hdR (by grind), N, hN, hc⟩

end exec

/-- **D5: the region procedure.** -/
theorem regionSpec {O : OracleIface} (hM : MergeSpec) (hSC : ShootCutSpec O) (hPc : PieceSpec O) :
    RegionSpec O := by
  obtain ⟨sp, κP, hsp⟩ := (pieceSpec_iff O).1 hPc
  obtain ⟨sh, cu, κs, hsh, hcu⟩ := hSC
  obtain ⟨mk, κ, hmk⟩ := L41.mergeMeets_of hM
  refine ⟨rgS sp (mk sh cu), rgK κP (κ 130) κs, ?_⟩
  intro P W c hw hPre hroom
  exact auto rgS_run hsp (hmk sh cu oracleBands oracleBands (L41.scF κs) (L41.scG κs) cutGran O.gradeCtx OkModel
        (gradeCtx_capLocal O) (ShootCut.gradeCtx_halves O) (by grind) (L41.scF_mono κs)
        (L41.scG_mono κs) L41.cutGran_mono (subset_refl _) (subset_refl _) hsh hcu) c
