module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.GranMain
public import Chazelle.Core.NFDecompMain

/-!
# WP-F: granularity enforcement (`GranularizeSpec`)

The procedure `granStmt sB sD`: read the number `K` of chords; if `K = 0` the chord list is
empty, else run the worklist algorithm (`mainStmt`: initialisation, removals of
light chords, output of the surviving chords); then build the normal form of the chord list
(`sB`, `BuildNFSpec`) and decompose it (`sD`, `DecompSpec`).  `granularize` proves
`GranularizeSpec` from the two specifications; `granularize'` uses the proved `decomp`.
-/

namespace Chazelle.Core.Gran

open Machine Machine.Stmt Programs

@[expose] public section

variable {k W γ : ℕ} {P : Polygon}

/-- The empty chord list. -/
def emptyS : Stmt := block [.constN 90095 0, .constN 90028 0]

/-- **Granularity enforcement.** -/
def granStmt (sB sD : Stmt) : Stmt :=
  block [.constN 90019 1, .loadN 90010 90001] ;;
    .ifLtN 90010 90019 emptyS mainStmt ;; bdStmt sB sD

theorem GF.frame {c c' : Config} (h : GF (c.nreg ALLOC) c c' k) :
    Frame granBands c c' k := h

section
variable (c : Config) (hw : WordsBounded W c)
include hw

theorem pre_exec (hW : 1 ≤ W) :
    runsEq P W (block [.constN 90019 1, .loadN 90010 90001]) c 2 c',
      c'.nreg 90019 = 1 ∧ c'.nreg 90010 = c.nmem (c.nreg 90001) ∧
      keeps c' c [90019, 90010] ∧ c'.rreg = c.rreg ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  exec_block
  all_goals grind

theorem empty_exec :
    runsEq P W emptyS c 2 c', c'.nreg 90095 = 0 ∧ c'.nreg 90028 = 0 ∧
      keeps c' c [90095, 90028] ∧ c'.rreg = c.rreg ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  exec_block
  all_goals grind

end

theorem granular_empty {M : Model} {F : Set (Set Point)} (hF : F = ∅)
    (h : M.Semigranular F γ) : M.Granular F γ := by
  grind [Model.Granular, Model.ContractionCond]

set_option maxHeartbeats 4000000 in
/-- **WP-F: granularity enforcement**, from the construction of normal forms and the
decomposition. -/
theorem granularize (hB : BuildNFSpec) (hD : DecompSpec) : GranularizeSpec := by
  obtain ⟨sB, κB, hsB⟩ := buildOK_of hB
  obtain ⟨sD, κD, hsD⟩ := decompOK_of hD
  refine ⟨granStmt sB sD, κGran κB κD, ?_⟩
  intro P W c hw ⟨hG, hWh, hD1, hwf, M, N, hMD, hGM, hNW, hNF, hdeg, hsemi⟩ hroom
  beta_reduce at hroom ⊢
  have e0 : rd c bGran 0 = c.nreg 90000 := rfl
  have e1 : rd c bGran 1 = c.nreg 90001 := rfl
  have e2 : rd c bGran 2 = c.nreg 90002 := rfl
  have e3 : rd c bGran 3 = c.nreg 90003 := rfl
  rw [e0] at hwf hMD
  rw [e1] at hNW hroom
  rw [e2] at hdeg hroom
  rw [e3] at hsemi
  rw [e0, e1, e2, e3]
  set MD := c.nreg 90000 with hMDd
  set NFH := c.nreg 90001 with hNFHd
  set D := c.nreg 90002 with hDd
  set γ := c.nreg 90003 with hγd
  have hK : c.nmem NFH = N.nChords := hNW.nfAt.1
  rw [hK] at hroom ⊢
  set K := N.nChords with hKd
  set X := K * (Nat.clog 2 K + 1) + 1 with hXd
  have hκX : κGran κB κD D ≤ κGran κB κD D * X := auto Nat.le_mul_of_pos_right
  -- the post-condition, from the result of `bdStmt`
  have post : ∀ c' L N',
      lset M P.sheared L ⊆ N.F M P.sheared → M.DegLe (lset M P.sheared L) D →
      M.Granular (lset M P.sheared L) γ → c.nreg ALLOC ≤ c'.nreg 90004 →
      NFWithin c'.nmem (c'.nreg 90004) (c'.nreg ALLOC) N' → M.IsNF P.sheared N' →
      N'.F M P.sheared = lset M P.sheared L → IsDecomp N' (decDepth D N'.nChords) →
      ∀ M₀ N₀, ModelDescAt c.nmem MD P.sheared M₀ → NFAt c.nmem NFH N₀ →
        ∃ N'', c.nreg ALLOC ≤ rd c' bGran 4 ∧
          NFWithin c'.nmem (rd c' bGran 4) (c'.nreg ALLOC) N'' ∧
          N''.F M₀ P.sheared ⊆ N₀.F M₀ P.sheared ∧ IsCanonicalNF M₀ P.sheared N'' γ D := by
    intro c' L N' hsub hdg hgr hA hW hN hF hdec M₀ N₀ hM₀ hN₀
    have := NFLoc.modelDesc_unique hMD hM₀
    subst this
    refine ⟨N', hA, hW, ?_, hN, ?_, ?_, hdec⟩
    · rw [F_congr (NFLoc.nfAt_chords_eq hNW.nfAt hN₀), hF]; omega
    all_goals grind
  obtain ⟨c₁, k₁, e₁, hk₁, p19, p10, R₁, rr₁, m₁, rm₁⟩ :=
    auto pre_exec (P := P) c
  have w₁ := e₁.wb_right
  have_A₁
  have F₁ : Frame {bGran} c c₁ k₁ := by grind
  rw [← hNFHd, hK] at p10
  have q0 : c₁.nreg 90000 = MD := by grind
  have q2 : c₁.nreg 90002 = D := by grind
  rcases Nat.lt_or_ge K 1 with hK0 | hK1
  · -- no chords
    have hFe : N.F M P.sheared = ∅ := by
      grind [NF.F, NF.nChords]
    have hl : lset M P.sheared [] = N.F M P.sheared := by
      grind [lset]
    obtain ⟨c₂, k₂, e₂, hk₂, s95, s28, R₂, rr₂⟩ := empty_exec (P := P) c₁ w₁
    have F₂ : Frame {bGran} c₁ c₂ k₂ := by grind
    obtain ⟨c₃, k₃, e₃, hk₃, ⟨N', hA', hW'⟩, F₃⟩ := auto bd_exec (L := []) hsB hsD
      e₂.wb_right hG hWh (by rwd [R₂, q0])
      (by rwd [R₂, q2]) s28 s95 _
      _ hGM (fun i hi => by grind) _
      ⟨by rw [show {c | ∃ x ∈ ([]), c = (recOf x).toSet M P.sheared} =
          N.F M P.sheared from hl]; exact hNF.1, List.nodup_nil, by grind⟩
    refine ⟨c₃, _, e₁ ;; auto .ifLtN_true ;; e₃, ?_, ?_, ?_⟩
    · grind
    · grind [granular_empty]
    · exact auto ((F₁.trans (F₂.mono (le_refl _) (by omega : k₂ ≤ k₂ + 1))).trans F₃).mono
  · -- the worklist
    have hne : (N.F M P.sheared).Nonempty :=
      ⟨cs M P.sheared N 0, auto mem_F_iff.2⟩
    have hWA := walkAx_of_goodModel hGM
    have hct := cost_total (κB := κB) (κD := κD) (D := D) (auto arcs_le) (nRegions_eq hNF hWA) (le_refl K)
    rw [← hXd] at hct
    obtain ⟨c₂, k₂, L, e₂, hk₂, s00, s02, s95, hLK, hlist, hLB, hok, hsub, hdg, hgr, G₂⟩ :=
      auto main_exec w₁ q0 (show c₁.nreg 90001 = NFH by grind) q2 _ hG hWh _
        _ hGM _ hNF hne hdeg hsemi
    have hmono : costBD κB κD D L.length ≤ costBD κB κD D K := costBD_mono hLK
    have A₂ := G₂.2.2.2.2.2.2
    have hlow : sameBelow (c.nreg ALLOC) c₂.nmem c.nmem := fun a ha => by
      rwd [G₂.2.2.1, m₁]
    obtain ⟨hMD₂, hwf₂⟩ := auto desc_agree'
    obtain ⟨c₃, k₃, e₃, hk₃, ⟨N', hA', hW', hN', hF', hdec'⟩, F₃⟩ := auto bd_exec hsB hsD
      e₂.wb_right hG hWh s00 s02 rfl s95 (hwf₂.mono (by rw [← A₁]; exact G₂.2.2.2.2.2.1))
    refine ⟨c₃, _, e₁ ;; auto .ifLtN_false ;; e₃, by omega, post c₃ L N' hsub hdg hgr (le_trans (by rw [← A₁]; exact G₂.2.2.2.2.2.1) hA') hW' hN' hF' hdec', auto ((F₁.trans ((GF.frame G₂).mono (le_refl _) (by omega : k₂ ≤ k₂ + 2))).trans F₃).mono⟩

/-- **WP-F: granularity enforcement**, from the construction of normal forms alone. -/
theorem granularize' (hB : BuildNFSpec) : GranularizeSpec := granularize hB DecR.decomp
