module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvGEnv
public import Chazelle.Core.GranSize

/-!
# Down-phase driver, region procedure (D5), part 6: one piece

`pcS_exec`: the piece `⟨H.poly Q, s, m⟩` (arguments in `219240 … 219243`) is computed by the
piece procedure (`pcCall_exec`) and becomes the accumulated chain (`s = 0`, the first piece) or is
merged into the accumulated chain `⟨H.poly Q, 0, s⟩` (`DrvR.mgStep_exec`): the junction `s` is a
run-interior host point (`DownMath.sharedGeneric_run`), the degree cap `130` bounds the full map
of the union (`fullDegLe_host`, at most `20` items), and the merge costs at most
`mcK κM κ · lemma41Nat μ` (`mcost_le`, Lemma 2.3 for the chord counts).
-/

namespace Chazelle.Core.DrvG

open Machine Machine.Stmt Programs BuildRam DrvR

@[expose] public section

variable {s t sp sM : Stmt} {k γ κP κs : ℕ}

theorem exec_seq_inv {P : Polygon} {W : ℕ} {c c' : Config}
    (h : Exec P W (s ;; t) c c' k) :
    ∃ c₁ k₁ k₂, Exec P W s c c₁ k₁ ∧ Exec P W t c₁ c' k₂ ∧ k = k₁ + k₂ := by
  cases h with
  | seq e₁ e₂ => grind

/-- The number of points of a host whose runs have at most `2 C` edges. -/
theorem pts_length_le_runs (n C : ℕ) : ∀ H : Host, (∀ a ℓ, HostItem.run a ℓ ∈ H → ℓ ≤ 2 * C) →
    (H.pts n).length ≤ H.length * (2 * C + 1)
  | [], _ => by simp [Host.pts]
  | .pt x :: H, h => by
    rw [DownMath.pts_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := auto pts_length_le_runs n C H
    grind [HostItem.pts]
  | .run a ℓ :: H, h => by
    rw [DownMath.pts_cons, List.length_append, List.length_cons, Nat.succ_mul,
      DownMath.run_pts_length]
    have := auto pts_length_le_runs n C H
    grind

/-- The chord count of a `γ`-canonical normal form (cap `130`) of a chain (Lemma 2.3). -/
theorem chords_le {C : Chain} (hP : C.P.Simple) {Q : Polygon} {N : NF}
    (hc : IsCanonicalNF C.model Q N γ 130) :
    N.chords.length * (γ + 1) ≤ 18480 * (2 * C.m + 1) := by
  have h := DownMath.lemma23_chain hP hc.1.1 hc.2.1 hc.2.2.1
  rw [Gran.ncard_F hc.1] at h
  unfold NF.nChords at h
  omega

/-- The cost bound of one piece. -/
def pcB (κP κM κs L : ℕ) : ℕ := 9 + κP * (L + 1) + 1570 + mcK κM κs * L

attribute [grind =] pcB

section exec

variable {O : OracleIface} {P : Polygon} {W : ℕ} {R : RData}

set_option maxHeartbeats 4000000 in
/-- **One piece**: computed, then merged into the accumulated chain (or becoming it). -/
theorem pcS_exec {κ : ℕ → ℕ}
    (hsp : PcMeets O sp κP)
    (hM : L41.MergeMeets sM κ (L41.scF κs) (L41.scG κs) cutGran O.gradeCtx OkModel)
    (hF : RFacts O P W R) (d : Config) (hw : WordsBounded W d) (hE : REnv R d)
    {s m kind a : ℕ}
    (h40 : d.nreg 219240 = s) (h41 : d.nreg 219241 = m) (h42 : d.nreg 219242 = kind)
    (h43 : d.nreg 219243 = a)
    (hacc : (d.nreg 219222 = 0 ∧ s = 0 ∧ γ = R.γ₀) ∨ (0 < s ∧ AccOK P R d s γ))
    (hγ : R.γ₀ ≤ γ) (hγ' : γ ≤ R.γ₀ + 127)
    (hm1 : 1 ≤ m) (hsm : s + m + 1 ≤ R.NP) (hk : kind ≤ 1)
    (hleaf : kind = 1 → m ≤ 2 ^ R.μ ∧ a + m + 1 ≤ P.sheared.n ∧
      ∀ k, k ≤ m → (R.H.pts P.sheared.n).getD (s + k) (.vtx 0) = .vtx (a + k))
    (hcon : kind = 0 → m ≤ 64)
    (hjun : 0 < s → ∃ H₁ a' ℓ H₂ k, R.H = H₁ ++ HostItem.run a' ℓ :: H₂ ∧ 1 ≤ k ∧ k < ℓ ∧
      s = (H₁.pts P.sheared.n).length + k)
    (hroom : d.nreg ALLOC + pcB κP (κ 130) κs (lemma41Nat R.μ) ≤ W) :
    ∃ d' k, Exec P W (pcS sp sM) d d' k ∧ k ≤ pcB κP (κ 130) κs (lemma41Nat R.μ) ∧
      REnv R d' ∧ AccOK P R d' (s + m) (if s = 0 then R.γ₀ else γ + 1) ∧
      (agreesOn q d' d, bandOf q = bDownDrv →
        (q < 218000 ∨ (219000 ≤ q ∧ q < 219110) ∨ (219139 < q ∧ q ≠ 219222))) ∧
      Frame drvBands d d' k := by
  have_hQn
  have hn3 := hF.hG.1.1
  have hNPn : (R.H.poly P.sheared).n = R.NP := by rw [DownMath.host_poly_n, hF.hNP]
  have hW1 : 1579 ≤ W := by unfold pcB at hroom; omega
  -- the piece
  obtain ⟨d₁, k₁, e₁, hk₁, q1, q2, q3, q4, q5, fr₁⟩ := pcCall_exec hsp hF.hG hF.hWn d hw hE.r200 h40 h41 h42 h43 hE.r202 hE.r204 hE.r205 (hE.holds hF) (hE.hostAt hF)
    (by have := hF.hHB; have := hE.alloc; omega) (by have := hF.hHl; omega) hF.hwf hF.hreg
    hF.hsimp (by rw [← hF.hNP]; omega) hm1 hk
    (fun h1 => by
      obtain ⟨b1, b2, b3⟩ := hleaf h1
      exact ⟨b1, by rw [hE.grades hF]; exact hF.hμg, b2, hF.hg0, b3⟩)
    (fun h0 => ⟨hcon h0, by have := hF.h128; omega⟩)
    (by unfold pcB at hroom; omega)
  obtain ⟨d₀, k₀, k₀', e₀, e₀', hk₀⟩ := exec_seq_inv e₁
  have E₁ := hE.keep (by
      intro q hq
      obtain ⟨b1, b2, -⟩ := envRegs_band q hq
      grind)
    (fun a ha => fr₁.2.2.1 a (by have := hE.alloc; omega)) fr₁.2.2.2.2.2.1
  have hw₁ := e₁.wb_right
  have r22 : d₁.nreg 219222 = d.nreg 219222 := by grind
  have r41 : d₁.nreg 219241 = m := by grind
  rcases hacc with ⟨f0, hs0, hγ0⟩ | ⟨hs, A⟩
  · -- the first piece
    subst hs0 hγ0
    obtain ⟨d₂, k₂, e₂, hk₂, v10, v11, v12, v13, v22, m₂, g₂⟩ : runsEq P W pcFirst d₁ 5 d₂,
      d₂.nreg 219110 = d₁.nreg 218010 ∧ d₂.nreg 219111 = d₁.nreg 218011 ∧
        d₂.nreg 219112 = m ∧ d₂.nreg 219113 = R.γ₀ ∧ d₂.nreg 219222 = 1 ∧ d₂.nmem = d₁.nmem ∧
        FrameM (fun q => decide (219110 ≤ q ∧ q ≤ 219113) || decide (q = 219222)) d₁ d₂ := by
      obtain ⟨d₂, k₂, e₂, hk₂, v10, v11, v12, v13, v22, m₂⟩ : runsEq P W pcFirst d₁ 5 d₂,
        d₂.nreg 219110 = d₁.nreg 218010 ∧
          d₂.nreg 219111 = d₁.nreg 218011 ∧ d₂.nreg 219112 = m ∧ d₂.nreg 219113 = R.γ₀ ∧
          d₂.nreg 219222 = 1 ∧ d₂.nmem = d₁.nmem := by
        exec_block
        · omega
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> config_simp
        · omega
        · exact E₁.r204
      exact ⟨d₂, k₂, e₂, hk₂, v10, v11, v12, v13, v22, m₂, auto exec_frameM⟩
    have fr₂ := auto frame_band _
      g₂ m₂ k₂
    have hA₂ : d₂.nreg ALLOC = d₁.nreg ALLOC := by grind
    refine ⟨d₂, k₀ + (k₀' + (k₂ + 1)), e₀ ;; e₀' ;; .ifLtN_true (by rw [r22, f0, E₁.r230]; omega) e₂, by unfold pcB; omega, auto E₁.keep fun q hq => g₂.1 q (by
      obtain ⟨-, -, b3⟩ := envRegs_band q hq
      grind), ?_, fun q hq hq' => ?_, ?_⟩
    · simp only [↓reduceIte, Nat.zero_add]
      refine ⟨v22, v12, v13, by rw [v10, hA₂]; exact q4.1, by rw [v10]; have := hE.alloc; omega,
        by rw [v11]; have := hE.alloc; omega, fun C hP hs hm => ?_⟩
      grind
    all_goals grind
  · -- a later piece: the merge
    have r22' : d₁.nreg 219222 = 1 := by rw [r22, A.r22]
    obtain ⟨d₂, k₂, e₂, hk₂, v14, v15, v16, m₂, g₂⟩ : runsEq P W (block [.copyN 219114 218010, .copyN 219115 218011, .copyN 219116 219241]) d₁ 3 d₂,
      d₂.nreg 219114 = d₁.nreg 218010 ∧ d₂.nreg 219115 = d₁.nreg 218011 ∧
        d₂.nreg 219116 = m ∧ d₂.nmem = d₁.nmem ∧
        FrameM (fun q => decide (219114 ≤ q ∧ q ≤ 219116)) d₁ d₂ := by
      obtain ⟨d₂, k₂, e₂, hk₂, v14, v15, v16, m₂⟩ : runsEq P W (block [.copyN 219114 218010, .copyN 219115 218011, .copyN 219116 219241]) d₁ 3 d₂,
        d₂.nreg 219114 = d₁.nreg 218010 ∧ d₂.nreg 219115 = d₁.nreg 218011 ∧
          d₂.nreg 219116 = m ∧ d₂.nmem = d₁.nmem := by
        exec_block
        grind
      exact ⟨d₂, k₂, e₂, hk₂, v14, v15, v16, m₂, auto exec_frameM⟩
    have fr₂ : Frame drvBands d₁ d₂ k₂ := by grind
    have hA₂ : d₂.nreg ALLOC = d₁.nreg ALLOC := by grind
    have E₂ := auto E₁.keep fun q hq => g₂.1 q (by
      obtain ⟨-, -, b3, -⟩ := envRegs_band q hq
      grind)
    have A₂ := (auto A.keep).keep fr₂ fun q hq => auto g₂.1 q
    -- the two chains
    let C1 : Chain := ⟨R.H.poly P.sheared, 0, s, hs, by omega⟩
    let C2 : Chain := ⟨R.H.poly P.sheared, s, m, hm1, by omega⟩
    have hlen : C1.m + C2.m + 1 ≤ C1.P.n := by
      grind
    obtain ⟨hd1R, N1, hN1, hc1⟩ := A₂.desc C1 rfl rfl rfl
    obtain ⟨hd2R, N2, hN2, hc2⟩ := q5 C2 rfl rfl rfl
    -- the junction and the degree
    have hDH : P.sheared.DistinctHeights := (goodShear_epsOf hF.hG.2).2.1
    have hx := chords_le hF.hsimp hc1
    have hy := chords_le hF.hsimp hc2
    have hmc' : mgCostV κ (L41.scF κs) (L41.scG κs) cutGran 130 N1.chords.length
        N2.chords.length γ (s + m) ≤ mcK (κ 130) κs * lemma41Nat R.μ := auto mcost_le (κ 130) κs hF.hμ7 hF.hg0
        hF.hg1 (show γ ≤ R.γ₀ + 128 by omega) (show s + m ≤ 20 * (2 * 2 ^ R.μ + 1) by
          have h1 := pts_length_le_runs P.sheared.n (2 ^ R.μ) R.H hF.hruns
          have h2 : R.H.length * (2 * 2 ^ R.μ + 1) ≤ 20 * (2 * 2 ^ R.μ + 1) :=
            Nat.mul_le_mul_right _ hF.hHl
          have := hF.hNP
          omega)
        (by
          have h1 : N1.chords.length * (R.γ₀ + 1) ≤ N1.chords.length * (γ + 1) :=
            auto Nat.mul_le_mul_left
          grind)
    obtain ⟨d₃, k₃, e₃, hk₃, w10, w11, w12, w13, wA, wR, -, ⟨N⟩, wq, fr₃⟩ :=
      auto mgStep_exec (P := P) (W := W) hM (gradeCtx_capLocal O) hF.hG hF.hWn d₂ e₂.wb_right E₂.mg
        (H := R.H) (D := 130) (g := R.g) (γ := γ) (ma := s) (mp := m) (C1 := C1) (C2 := C2)
        (N1 := N1) (N2 := N2) (γ1 := γ) (γ2 := R.γ₀)
        E₂.r100 E₂.r101 E₂.r103 E₂.r104 E₂.r107 A₂.r12 A₂.r13 v16 (E₂.hostAt hF)
        (by have := hF.hHl; omega) (hQn ▸ hF.hwf) hF.hreg hF.hsimp
        (by have := hF.hHB; have := E₂.alloc; omega) (by rw [← hQn]; exact hF.hNP)
        (Robust.imp hd1R (by grind))
        (by rw [v14, hA₂, m₂]; exact Robust.imp hd2R (by grind))
        A₂.dA (by rw [v14, hA₂]; exact q4.1) rfl rfl rfl rfl hlen hN1
        _ hc1 hc2 (le_refl _) hγ (by
        obtain ⟨H₁, a', ℓ, H₂, k, eH, hk1, hkl, hsk⟩ := hjun hs
        refine DownMath.sharedGeneric_run (by omega) hDH (H₁ := H₁) (H₂ := H₂) (a := a') ?_ hk1 hkl ?_
        · show R.H.poly P.sheared = _; grind
        · show (0 + s) % (R.H.poly P.sheared).n = _
          rw [hNPn, Nat.zero_add, auto Nat.mod_eq_of_lt]; omega) (fullDegLe_mono (fullDegLe_host (C := (L41.jOf C1 C2 hlen).whole) hF.hsimp
            (host_ncard_le P.sheared hDH R.H) P.sheared) (by have := hF.hHl; omega)) _
        (E₂.holds hF) (by rw [E₂.cap hF]; have := hF.hcap; grind)
        (by have := hF.hγW; omega)
        (by
          have := fr₁.2.2.2.2.2.2
          rw [hA₂]; unfold pcB at hroom; omega)
    refine ⟨d₃, k₀ + (k₀' + ((k₂ + k₃) + 2)), e₀ ;; e₀' ;; .ifLtN_false (by rw [r22', E₁.r230]; omega) (e₂ ;; e₃), by have := hF.hHl; unfold pcB; omega,
      E₂.keep (fun q hq => wq q (envRegs_band q hq).1 (by
        obtain ⟨-, -, b3, -⟩ := envRegs_band q hq; omega)) (fun a ha => fr₃.2.2.1 a (by
          have := E₂.alloc; omega)) fr₃.2.2.2.2.2.1, ?_, fun q hq hq' => ?_, ?_⟩
    · rwd [ite_eq_right]
      refine ⟨by grind, w12, w13,
        by omega, by rw [w10]; have := E₂.alloc; omega,
        by have := E₂.alloc; omega, fun C hP hs' hm' => ?_⟩
      have hC : C = (L41.jOf C1 C2 hlen).whole := auto L41.chain_eq
      subst hC
      rw [w10]
      grind
    · grind
    · have := (fr₁.trans fr₂).trans (fr₃.mono mgBands_subset (le_refl _))
      rw [Finset.union_self, Finset.union_self] at this
      grind
