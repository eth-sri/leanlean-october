module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFCostB
public import Chazelle.Core.RestoreFComplete3
public import Chazelle.Core.RestoreDrvPos

/-!
# WP-E, the search on the RAM: `FindOK`

`findS sh cu`: the initialisation, the arc count, and the loops over the ordered pairs of arcs of
the region.  It meets `FindOK` with the cost function `findκ`.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs

/-- **The search** (Lemma 3.2). -/
def findS (sh cu : Stmt) : Stmt := fInit ;; aCntS ;; outerLoop cu (testS sh)

/-- The cost function of the search. -/
def findκ (d : ℕ) : ℕ := 10 ^ 10 * (testκ d + 21) * (d + 2) ^ 2

attribute [grind =] findκ

variable {E : FEnv} {c₀ : Config}

section
variable (hE : FGood E c₀)
include hE

/-- The doubled walk length fits the word bound. -/
theorem hnW_of : 2 * E.M.W.n ≤ E.W := by
  have hWh := hE.hWh
  unfold hostWords at hWh
  have_hQn_2
  rcases_kind_3
  · obtain ⟨hz, H, C', hC, hM'⟩ := chainDesc_of hE.hMD hM
    obtain ⟨hl, hHW, -⟩ := (hE.hwf.2 hz).2 H C' hC
    have hN := auto NFLoc.chain_n_le
    have hm := C'.m_lt
    have hn : E.M.W.n = 2 * C'.m + 7 := by rw [hM']; exact chainModel_n C'
    omega
  grind [Polygon.n, Polygon.interiorModel, Polygon.interiorWalk]

/-- The arc count is at most the degree bound plus one. -/
theorem kOf_le : kOf E ≤ E.d + 1 := by
  unfold kOf
  split_ifs
  · omega
  · exact region_arcs_le (walkAx_of_goodModel hE.hGM) hE.hNF hE.hdeg hE.hr

end

/-- **The cost of the search** fits `findκ`. -/
theorem find_cost {t f g h a d k : ℕ} (hf : 1 ≤ f) (hg : 1 ≤ g) (hk : k ≤ d + 1) :
    30 + (17 + (((((70 + 11040 + 11040 + 7 + g + 3 +
      ((10 ^ 9 * ((t * (f + 1) + 20) * (h + a + 1)) + 22) * g + 2)) + 3) * k + 4) + 2) * k + 2)) ≤
      10 ^ 10 * (t + 21) * (d + 2) ^ 2 * f * g * (h + a + 1) := by
  set S := h + a + 1 with hS
  set T := t * (f + 1) + 20 with hT
  -- the piece bound
  have hTf : T ≤ 2 * (t + 20) * f := by
    nlinarith
  have hKp : 10 ^ 9 * (T * S) + 22 ≤ 10 ^ 9 * 2 * (t + 21) * f * S := by
    nlinarith
  -- the pair bound
  set P := 10 ^ 9 * 2 * (t + 21) * f * S with hP
  have hP1 : 1 ≤ P := by
    omega
  have hpair : 70 + 11040 + 11040 + 7 + g + 3 + ((10 ^ 9 * (T * S) + 22) * g + 2) + 3 ≤
      (P + 22200) * g := by
    nlinarith
  have hloop : 30 + (17 + (((((70 + 11040 + 11040 + 7 + g + 3 +
      ((10 ^ 9 * (T * S) + 22) * g + 2)) + 3) * k + 4) + 2) * k + 2)) ≤
      (P + 22300) * g * (d + 2) ^ 2 := by
    generalize hX : 70 + 11040 + 11040 + 7 + g + 3 + ((10 ^ 9 * (T * S) + 22) * g + 2) = X at hpair ⊢
    set Q := (P + 22200) * g with hQ
    have h1 : (X + 3) * k ≤ Q * k := Nat.mul_le_mul_right _ hpair
    have h2 : ((X + 3) * k + 4 + 2) * k ≤ (Q * k + 6) * k := auto Nat.mul_le_mul_right
    have h3 : (Q * k + 6) * k ≤ (Q * (d + 1) + 6) * (d + 1) :=
      Nat.mul_le_mul (by have := Nat.mul_le_mul_left Q hk; omega) hk
    have h4 : (Q * (d + 1) + 6) * (d + 1) + 49 ≤ (P + 22300) * g * (d + 2) ^ 2 := by
      rw [show (P + 22300) * g * (d + 2) ^ 2 = Q * (d + 2) ^ 2 + 100 * g * (d + 2) ^ 2 by
          grind]
      have : Q * (d + 1) * (d + 1) ≤ Q * (d + 2) ^ 2 := by
        rw [mul_assoc, ← pow_two]; exact Nat.mul_le_mul_left _ (auto Nat.pow_le_pow_left _ 2)
      nlinarith
    omega
  calc _ ≤ (P + 22300) * g * (d + 2) ^ 2 := hloop
    _ ≤ 10 ^ 10 * (t + 21) * (d + 2) ^ 2 * f * g * (h + a + 1) := by
      have : P + 22300 ≤ 10 ^ 10 * (t + 21) * f * S := by
        grind
      calc (P + 22300) * g * (d + 2) ^ 2 ≤ 10 ^ 10 * (t + 21) * f * S * g * (d + 2) ^ 2 := by
            gcongr
        _ = _ := by grind


set_option hygiene false

local macro "have_hch_2" : tactic => `(tactic| (
    have hch : (E.N.region E.r).chords ≠ [] := by grind [kOf]
    have hk' : k = (E.N.region E.r).arcs.length := by grind [kOf]))

/-- **The search meets `FindOK`.** -/
theorem findOK_of {sh cu : Stmt} {Bs Bc Bo : Finset ℕ} {F G H : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (hBo : oracleBands ⊆ Bo) (hB8 : bRestore ∉ Bo)
    (hloc : X.CapLocal) (hhalf : X.Halves)
    (hOkM : ∀ P M, Ok P M → OkModel P M ∨ M = P.sheared.interiorModel) (hBs : Bs ⊆ Bo)
    (hBc : Bc ⊆ Bo) (hsh : ShooterOK sh Bs F X Ok) (hcu : CutterOK cu Bc G H X Ok) :
    FindOK (findS sh cu) findκ F G H X Ok Bo := by
  intro P W c hw pre hroom
  obtain ⟨hG, hWh, hX, hcap, hwf, hreg, hsimp, M, N, hMD, hGM, hOk, hNW, hNF, hdeg, hsg, hr⟩ := pre
  obtain ⟨c₀, k₀, ex₀, hk₀, nm, rr, rm, ro, fr, f07, hE⟩ := auto find_start
  set E := fEnv P W M N X Ok cu (testS sh) Bc Bo F G H testκ c with hEdef
  have hA0 : c₀.nreg ALLOC = c.nreg ALLOC := by grind
  -- the oracles cost at least one step
  obtain ⟨hF1, hG1⟩ := oracle_pos hsh hcu hw hG hWh hX hcap hwf hreg hMD hGM hOk (one_le_gamma hGM hNF.1 hsg)
    (hw.1 _) (hw.1 _) (hw.1 _)
  -- the bands
  set B := restoreBands ∪ Bo with hBdef
  have hw0 : FWin E c₀ := ⟨by omega, by omega⟩
  set k := kOf E with hkdef
  set Kp := pK E with hKpdef
  have hkd : k ≤ c.nreg 81005 + 1 := kOf_le hE
  have hc1 : 30 + (17 + ((outerK E Kp k + 2) * k + 2)) ≤ findκ (c.nreg 81005) *
      F (c.nreg 81003) * G (c.nreg 81003) * (H (c.nreg 81003) + Nat.clog 2 (c.nreg 81003) + 1) :=
    (auto find_cost)
  have hc2 : c.nreg ALLOC + findκ (c.nreg 81005) * F (c.nreg 81003) * G (c.nreg 81003) *
      (H (c.nreg 81003) + Nat.clog 2 (c.nreg 81003) + 1) ≤ W := hroom
  have hrun : FRS B P W c₀ (aCntS ;; outerLoop cu (testS sh)) c₀
      (17 + ((outerK E Kp k + 2) * k + 2)) (fun c' => FWin E c' ∧
        ∀ i, i < k → ∀ j, j < k → PairDone E c₀ i j (c'.nreg 81007)) := by
    refine FRS.seq (cnt_fs hE (Finset.union_subset_union subset_rfl hBo) ⟨ex₀.wb_right, by omega, le_rfl, by omega⟩) fun c₁ hI₁ hA₁ h₁ => ?_
    obtain ⟨h30, h32, f₁⟩ := h₁
    exact (outerLoop_fs (k := k) hE (Finset.union_subset_union subset_rfl hBo) subset_rfl hI₁ (hw0.congr' fun q a b => auto f₁ q) h32 h30 (fun t ht => by
        have_hch_2
        exact auto hE.arcOK) (fun t ht => by
        have_hch_2
        exact pgood_of hE hch (by omega) k0K_le
          fun Cα N γ' hQ hcan hγ' hm => auto k1K_le) (hnW_of hE)
      (by show c₁.nreg ALLOC + _ ≤ W; omega)).mono le_rfl
      (by grind)
  obtain ⟨c', k₁, ex₁, hk₁, hI', hrf, hw', hpd⟩ := hrun
  refine ⟨c', k₀ + k₁, ex₀ ;; ex₁, ?_, ⟨fun q h8 hq => ?_, hw'.1, ?_⟩, ?_⟩
  · -- the cost
    show k₀ + k₁ ≤ findκ (c.nreg 81005) * F (c.nreg 81003) * G (c.nreg 81003) *
      (H (c.nreg 81003) + Nat.clog 2 (c.nreg 81003) + 1)
    omega
  · -- the caller's registers
    rw [auto hI'.hin q, auto fr q]
  · -- soundness and completeness
    intro M' N' reg hMD' hNA' hNF' hregs'
    have hMM := NFLoc.modelDesc_unique hMD' hMD
    subst hMM
    have hNp := nf_patch hNW.nfAt hNA'
    have hregs : M'.NFRegs P.sheared N reg := by
      have : M'.NFRegs P.sheared (patch N N') reg := hregs'
      grind
    rw [show N'.F M' P.sheared = N.F M' P.sheared by
        have : (patch N N').F M' P.sheared = N'.F M' P.sheared := rfl
        grind]
    exact ⟨fun h1 => hw'.2 h1 reg hregs, fun hfull hdg =>
      auto find_complete⟩
  · -- the frame
    have hf0 : Frame B c c₀ k₀ := ⟨by grind, by grind, by grind,
      by grind, ro, by grind⟩
    have := hf0.trans (RF.to_frame hrf)
    grind


/-- **WP-E: the splitting step of Lemma 3.2 exists** (`FindSpec`). -/
theorem findSpec : FindSpec :=
  ⟨findS, findκ, fun _ _ _ _ _ _ _ _ _ _ hBo hB8 hloc hhalf hOkM hBs hBc hsh hcu =>
    findOK_of hBo hB8 hloc hhalf hOkM hBs hBc hsh hcu⟩
