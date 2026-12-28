module

public import Chazelle.Auto
public import Chazelle.Core.MergeAsmMain

/-!
# WP-F merge assembly, part 7: `mergeSpec_of`

**Lemma 3.5** from the fusion, conformality restoration and granularity enforcement:
`mergeSpec_of : FuseSpec → RestoreSpec → GranularizeSpec → MergeSpec` (with Lemma 2.3,
`lemma23`, proved).  The program is `mergeMk` (`MergeAsmProg`); see `MergeAsmMain` for the plan.
-/

namespace Chazelle.Core.MergeAsm

open Programs SignK

@[expose] public section

theorem keepF {B : Finset ℕ} {c c' : Config} {k : ℕ} (hf : Frame B c c' k) (r : ℕ)
    (hr : bandOf r ∉ B) (hA : r ≠ ALLOC) : c'.nreg r = c.nreg r := hf.1 r hr hA

set_option maxHeartbeats 8000000 in
/-- **WP-F: Lemma 3.5.** -/
theorem mergeSpec_of (hF : FuseSpec) (hR : RestoreSpec) (hG : GranularizeSpec) : MergeSpec := by
  obtain ⟨fMk, κF, capF, hFu⟩ := hF
  obtain ⟨rMk, κR, cR, hRe⟩ := hR
  obtain ⟨gS, κG, hGr⟩ := hG
  obtain ⟨c23, h23⟩ := lemma23
  refine ⟨mergeMk fMk rMk gS, κM κF capF κR cR κG c23, ?_⟩
  intro sh cu Bs Bc F G H X Ok hloc hhalf hOkM hFm hGm hHm hBs hBc hsh hcu P W c hw hpre hroom
  obtain ⟨hGE, hWh, hX, hcap, hD4, hγ, hJWF, Hs, J, N₁, N₂, hJ, hPs, hSG, hOk1, hOk2,
    hOkw, hFull, hN1, hN2, ⟨γ₁, hγ₁, hc1⟩, ⟨γ₂, hγ₂, hc2⟩⟩ := hpre
  simp only [fuseLoss] at hcap hγ hroom
  -- names
  obtain ⟨γ₀, hγ₀⟩ : ∃ x, rd c bMerge 5 = x := ⟨_, rfl⟩
  obtain ⟨γt, hγt⟩ : ∃ x, rd c bMerge 6 = x := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ x, rd c bMerge 7 = x := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ x, rd c bMerge 9 = x := ⟨_, rfl⟩
  obtain ⟨bw, hbw⟩ : ∃ x, rd c bMerge 2 = x := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ x, c.nreg ALLOC = x := ⟨_, rfl⟩
  rw [hγ₀] at hcap hγ hγ₁ hγ₂ hroom
  rw [hγt] at hγ
  rw [hD] at hD4 hFull hc1 hc2 hroom
  rw [hg, hA0] at hX
  rw [hg] at hcap
  rw [hbw] at hJ hJWF hroom
  have hK1 : c.nmem (rd c bMerge 3) = N₁.nChords := hN1.nfAt.1
  have hK2 : c.nmem (rd c bMerge 4) = N₂.nChords := hN2.nfAt.1
  have hm := hJ.2.2.2.2.2.1
  rw [hK1, hK2, hm] at hroom
  have hwfw : ChainWF P A0 c.nmem bw := by rw [← hA0]; exact hJWF.2.2.1
  have hbA := hwfw.1
  have hmn := chain_m_le hwfw hJ.2.2
  have hγtW : γt ≤ W := hγt ▸ hw.1 _
  have hnW : 128 * P.n + 3 ≤ W := by grind
  -- Lemma 2.3 and the oracle costs
  set β := βf c23 D with hβ
  set m := J.whole.m with hmdef
  set S := N₁.nChords + N₂.nChords + 1 with hSdef
  have hS : S ≤ β * (m + 1) := by
    have := S_le (nChords_le_canonical h23 hPs hc1) (nChords_le_canonical h23 hPs hc2)
    simp only [Merge.Junction.left_m, Merge.Junction.right_m] at this
    rw [hβ, hmdef, Merge.Junction.whole_m]; unfold βf; omega
  have hregW : HostRegular P.sheared.n Hs := by
    rw [show P.sheared.n = P.n from shear_n _ _]; exact hJWF.2.2.2 Hs hJ.2.2.1
  obtain ⟨hF1, hG1⟩ := auto oracle_pos_merge hloc hsh hcu hw hGE hWh (hA0 ▸ hX)
    hcap _ _ (hg ▸ hw.1 _) (hA0 ▸ hwfw) hJ.2.2
  set Fq := F (γ₀ + 1)
  set Gq := G (γ₀ + 1)
  set Hq := H (γ₀ + 1)
  set L := Nat.clog 2 (m + 1)
  set Y := Fq * Gq * (Hq + L + 1) with hY
  have hY1 : 1 ≤ Y := by
    have : 1 * 1 * 1 ≤ Fq * Gq * (Hq + L + 1) := by gcongr; omega
    omega
  set kr := supTo (fun d => κR d D) (capF D)
  set cr := supTo (fun d => cR d D) (capF D)
  set PF := κF D * (β + 2) * S * Y
  set PR := 8 * (β + 7) * kr * S * Y
  set PG := κG D * (8 * cr * (8 * cr * β + 1) + 1) * S * Y
  set SY := S * Y with hSYdef
  have hT : κM κF capF κR cR κG c23 D * S * Fq * Gq * (Hq + L + 1) =
      PF + PR + PG + 123 * SY := by
    simp only [κM, PF, PR, PG, hY, kr, cr, hβ, hSYdef]; ring
  rw [hT] at hroom
  have hSY : S ≤ SY := Nat.le_mul_of_pos_right _ hY1
  -- 1. the arguments of the fusion
  obtain ⟨c1, k1, e1, hk1, f0, f1, f2, f3, f4, f5, f6, f8, fr1⟩ := setF_exec (P := P) c hw
  have F1 : Frame MB c c1 k1 := auto frame_band fr1 _ _ k1
  have m1 : c1.nmem = c.nmem := fr1.2.2.1
  have a1 : c1.nreg ALLOC = A0 := by rw [← hA0]; exact auto fr1.1 ALLOC
  -- 2. the fusion
  have hcostF : κF (rd c1 bFuse 6) * (c1.nmem (rd c1 bFuse 3) + c1.nmem (rd c1 bFuse 4) + 1) *
      (F (rd c1 bFuse 5) + Nat.clog 2 (c1.nmem (rd c1 bFuse 3) + c1.nmem (rd c1 bFuse 4) + 1) + 1)
      ≤ PF := by
    rw [m1, f3, f4, f5, f6, hK1, hK2, hγ₀, hD]
    exact fuse_le hS (hFm (by omega)) hF1 hG1
  obtain ⟨c2, k2, e2, hk2, postF, frF⟩ := (hFu sh Bs F X Ok hloc hBs hsh) P W c1 e1.wb_right (show P.GoodEnv ∧ hostWords P.n ≤ W ∧
      X.holds P c1.nmem (rd c1 bFuse 8) (c1.nreg ALLOC) ∧
      rd c1 bFuse 5 ≤ X.cap P c1.nmem (rd c1 bFuse 8) ∧
      JunctionWF P (c1.nreg ALLOC) c1.nmem (rd c1 bFuse 0) (rd c1 bFuse 1) (rd c1 bFuse 2) ∧
      ∃ H J N₁ N₂, JunctionAt c1.nmem (rd c1 bFuse 0) (rd c1 bFuse 1) (rd c1 bFuse 2) P.sheared H J ∧
        J.P.Simple ∧ SharedGeneric J ∧
        Ok P J.left.model ∧ Ok P J.right.model ∧ Ok P J.whole.model ∧
        NFWithin c1.nmem (rd c1 bFuse 3) (c1.nreg ALLOC) N₁ ∧
        NFWithin c1.nmem (rd c1 bFuse 4) (c1.nreg ALLOC) N₂ ∧
        J.left.model.IsNF P.sheared N₁ ∧ J.right.model.IsNF P.sheared N₂ ∧
        J.left.model.DegLe (N₁.F J.left.model P.sheared) (rd c1 bFuse 6) ∧
        J.right.model.DegLe (N₂.F J.right.model P.sheared) (rd c1 bFuse 6) ∧
        J.left.model.Semigranular (N₁.F J.left.model P.sheared) (rd c1 bFuse 5) ∧
        J.right.model.Semigranular (N₂.F J.right.model P.sheared) (rd c1 bFuse 5) by
      rw [m1, a1, f0, f1, f2, f3, f4, f5, f6, f8, hγ₀, hD, hg, hbw]
      refine ⟨hGE, hWh, hX, by omega, ?_, Hs, J, N₁, N₂, hJ, hPs, hSG, hOk1, hOk2, hOkw,
        hA0 ▸ hN1, hA0 ▸ hN2, hc1.1, hc2.1, hc1.2.1, hc2.2.1,
        hc1.2.2.1.semigranular_of_le _ hγ₁, hc2.2.2.1.semigranular_of_le _ hγ₂⟩
      rw [← hA0]; omega) (by rw [a1]; beta_reduce; omega)
  have hk2' : k2 ≤ PF := hk2.trans hcostF
  have F2 : Frame MB c1 c2 k2 := auto frF.mono
  obtain ⟨Nf, hNfA, hNfW, hNf, -, hNfK, hNfD, hNfS⟩ := postF Hs J N₁ N₂
    (by rw [m1, f0, f1, f2, hbw]; omega) (by rw [m1, f3]; exact hN1.nfAt)
    (by rw [m1, f4]; exact hN2.nfAt)
  rw [f6, hD] at hNfD
  rw [f5, hγ₀] at hNfS
  simp only [fuseLoss] at hNfS
  have hKf : Nf.nChords + 1 ≤ 8 * S := by omega
  set Hf := rd c2 bFuse 7 with hHf
  -- 3. the model descriptor
  have a2 : A0 ≤ c2.nreg ALLOC := by rw [← a1]; exact frF.2.2.2.2.2.1
  have a2' : c2.nreg ALLOC ≤ A0 + k2 := by rw [← a1]; exact frF.2.2.2.2.2.2
  have r2 : agreesOn r c2 c, bandOf r = bMerge := fun r hr => by
    rw [keepF frF r (by rw [hr]; decide) (by intro h; rw [h] at hr; exact auto absurd),
      fr1.1 r (by simp [inBand, hr]; decide)]
  have mem2 : sameBelow A0 c2.nmem c.nmem := fun a ha => by
    rw [auto frF.2.2.1 a, m1]
  obtain ⟨A, hA⟩ : ∃ x, c2.nreg ALLOC = x := ⟨_, rfl⟩
  obtain ⟨c3, k3, e3, hk3, v10, a3, v20, v21, h3A, h3c, m3, r3, rr3, rm3, o3⟩ :=
    auto descS_exec (P := P) c2 e2.wb_right hA (bw := bw) ((r2 _ (by decide)).trans hbw)
  have F3 : Frame MB c2 c3 k3 := hk3 ▸ auto descS_frame
  have mem3 : sameBelow A0 c3.nmem c.nmem := fun a ha => by
    rw [auto m3 a, mem2 a ha]
  -- the fused normal form at `c3`
  have hNf3 : NFWithin c3.nmem Hf (c3.nreg ALLOC) Nf := hNfW.frame F3
  have hH3 : rd c3 bFuse 7 = Hf := auto r3 _ (auto Or.inl)
  obtain ⟨hHb, -, hRb, -, -, -⟩ := Gran.nf_areas hNf3
  have hRn : Nf.nRegions = Nf.nChords + 1 :=
    Gran.nRegions_eq hNf (walkAx_of_goodModel (Or.inl ⟨J.whole, hPs, rfl⟩))
  have hR0 := auto hRb 0
  obtain ⟨c4, k4, e4, hk4, v34, v31, v30, v32, m4, r4, fr4⟩ := auto mdInit_exec (P := P) c3
    e3.wb_right
  have hR : c3.nmem (Hf + 2) = Nf.nRegions := hNf3.nfAt.2.2.1
  obtain ⟨c5, k5, e5, hk5, hall, hcap5, m5, r5⟩ := auto mdLoop_exec (P := P)
    (base := c3.nmem (Hf + 5) + 2) (R := Nf.nRegions) (Cap := capF D)
    (L := fun r => (Nf.region r).chords.length) _ _ (lens_of_degLe hNf hNfD) Nf.nRegions c4
    e4.wb_right (by rw [auto r4]; omega) (by rw [auto r4]; omega)
    _ fun r hr => by
      rw [m4, show c3.nmem (Hf + 5) + 2 + 5 * r = c3.nmem (Hf + 5) + 5 * r + 2 by ring]
      exact (hNf3.nfAt.2.2.2.2.2.2.2.1 r hr).2.1
  have fr5 := exec_frameB e5 wr_mdLoop
  obtain ⟨d₀, hd₀⟩ : ∃ x, c5.nreg 100032 = x := ⟨_, rfl⟩
  rw [hd₀] at hall hcap5
  have r35 : agreesOn r c5 c3, r < 100030 := fun r hr => by
    rw [auto r5 r, r4 r hr]
  have mem5 : c5.nmem = c3.nmem := by rw [m5, m4]
  obtain ⟨c6, k6, e6, hk6, v45, fr6, r6⟩ := auto gamS_exec (P := P) c5 e5.wb_right
    (by rw [auto r35]; omega)
    (by show c5.nreg 100005 = γ₀; rw [auto r35, auto r3,
      auto r2]; exact hγ₀)
    (by show c5.nmem (c5.nreg 100002 + 2) = m
        rw [auto r35, auto r3, auto r2, mem5,
          show c.nreg 100002 = bw from hbw, auto mem3]; omega)
    _ _
    (by show c5.nreg 100002 + 2 ≤ W
        rw [auto r35, auto r3, auto r2,
          show c.nreg 100002 = bw from hbw]; omega)
  set γR := min γ₀ (2 * m) + 1 with hγR
  have r56 : agreesOn r c6 c3, r < 100030 := fun r hr => by
    rw [auto r6 r]; exact r35 r hr
  -- 6. restoration
  obtain ⟨c7, k7, e7, hk7, s0, s1, s2, s3, s4, s6, fr7⟩ := setR_exec (P := P) c6 e6.wb_right
  have r3c : agreesOn r c3 c, bandOf r = bMerge → r < 100010 := fun r hr hr' => by
    rw [r3 r (Or.inl hr') (by intro h; rw [h] at hr; exact auto absurd), r2 r hr]
  rw [auto r56, v10] at s0
  rw [show rd c6 bFuse 7 = c6.nreg 70007 from rfl, auto r56,
    show c3.nreg 70007 = rd c3 bFuse 7 from rfl, hH3] at s1
  rw [auto r6, hd₀] at s2
  rw [show rd c6 bMerge 7 = c6.nreg 100007 from rfl, auto r56,
    auto r3c, show c.nreg 100007 = rd c bMerge 7 from rfl, hD] at s3
  rw [v45] at s4
  rw [show rd c6 bMerge 9 = c6.nreg 100009 from rfl, auto r56,
    auto r3c, show c.nreg 100009 = rd c bMerge 9 from rfl, hg] at s6
  have F4 : Frame MB c3 c4 k4 := auto frame_band fr4 _ _ k4
  have F5 : Frame MB c4 c5 k5 := auto frame_band fr5 _ _ k5
  have F6 : Frame MB c5 c6 k6 := auto frame_band fr6 _ _ k6
  have F7 : Frame MB c6 c7 k7 := auto frame_band fr7 _ _ k7
  have mem7 : c7.nmem = c3.nmem := by rw [fr7.2.2.1, fr6.2.2.1, mem5]
  have a7 : c7.nreg ALLOC = A + 6 := by
    rw [auto fr7.1 ALLOC, auto fr6.1 ALLOC, auto fr5.1 ALLOC,
      auto fr4.1 ALLOC, a3]
  have mem7c : sameBelow A0 c7.nmem c.nmem := fun a ha => by rw [mem7]; exact mem3 a ha
  have hcopy7 : ∀ j, j < 5 → c7.nmem (A + 1 + j) = c.nmem (bw + j) := fun j hj => by
    rw [mem7, h3c j hj, auto mem2]
  obtain ⟨hMD7, hMWF7⟩ := auto modelDesc_copy hwfw hJ.2.2 _ mem7c (by rw [mem7]; omega)
    hcopy7 (E' := c7.nreg ALLOC)
  have hNf7 : NFWithin c7.nmem Hf (c7.nreg ALLOC) Nf := hNf3.frame (ftr F4 (ftr F5 (ftr F6 F7)))
  have hKf7 : c7.nmem Hf = Nf.nChords := hNf7.nfAt.1
  have hγRle : γR ≤ γ₀ + 1 := by omega
  have hcostR : κR (rd c7 bRestore 2) (rd c7 bRestore 3) * (c7.nmem (rd c7 bRestore 1) + 1) *
      F (rd c7 bRestore 4) * G (rd c7 bRestore 4) *
      (H (rd c7 bRestore 4) + Nat.clog 2 (rd c7 bRestore 4) +
        Nat.clog 2 (c7.nmem (rd c7 bRestore 1) + 1) + 1) ≤ PR := by
    rw [s1, s2, s3, s4, hKf7]
    refine (restore_le hS hKf (by omega) (hFm hγRle) (hGm hγRle) (hHm hγRle)).trans ?_
    have : κR d₀ D ≤ kr := le_supTo (f := fun d => κR d D) hcap5
    show 8 * (β + 7) * κR d₀ D * S * Y ≤ 8 * (β + 7) * kr * S * Y
    gcongr
  obtain ⟨c8, k8, e8, hk8, postR, frR⟩ := (hRe sh cu Bs Bc F G H X Ok hloc hhalf hOkM hBs hBc hsh hcu) P W c7 e7.wb_right (show P.GoodEnv ∧ hostWords P.n ≤ W ∧
      X.holds P c7.nmem (rd c7 bRestore 6) (c7.nreg ALLOC) ∧
      rd c7 bRestore 4 ≤ X.cap P c7.nmem (rd c7 bRestore 6) ∧ 4 ≤ rd c7 bRestore 3 ∧
      ModelDescWF P (c7.nreg ALLOC) c7.nmem (rd c7 bRestore 0) ∧
      (c7.nmem (rd c7 bRestore 0) = 0 → ∀ H C,
        ChainDescAt c7.nmem (rd c7 bRestore 0 + 1) P.sheared H C → HostRegular P.sheared.n H) ∧
      (c7.nmem (rd c7 bRestore 0) = 0 → ∀ H C,
        ChainDescAt c7.nmem (rd c7 bRestore 0 + 1) P.sheared H C → C.P.Simple) ∧
      ∃ M N, ModelDescAt c7.nmem (rd c7 bRestore 0) P.sheared M ∧ M.GoodModel ∧ Ok P M ∧
        M.FullDegLe P.sheared (rd c7 bRestore 3) ∧
        NFWithin c7.nmem (rd c7 bRestore 1) (c7.nreg ALLOC) N ∧ M.IsNF P.sheared N ∧
        M.DegLe (N.F M P.sheared) (rd c7 bRestore 2) ∧
        M.Semigranular (N.F M P.sheared) (rd c7 bRestore 4) by
      rw [s0, s1, s2, s3, s4, s6, cap_frame hloc (by rw [hA0]; omega) (ftr F1 (ftr F2 (ftr F3 (ftr F4 (ftr F5 (ftr F6 F7))))))]
      refine ⟨hGE, hWh, holds_frame (by rw [hA0]; omega) (ftr F1 (ftr F2 (ftr F3 (ftr F4 (ftr F5 (ftr F6 F7)))))), by omega, hD4, hMWF7, fun _ H' C' h' => ?_, fun _ H' C' h' => ?_,
        J.whole.model, Nf,
        hMD7,
        Or.inl ⟨J.whole, hPs, rfl⟩, hOkw, hFull, hNf7, hNf, degLe_of_lens hNf hall,
        semigranular_min_chain' hNfS⟩
      obtain ⟨-, -, hEb, -⟩ := hwfw.2 Hs J.whole hJ.2.2
      have hCd7 := auto chainDescAt_copy hJ.2.2
      · rw [NFLoc.hostAt_unique h'.1 hCd7.1]; omega
      · obtain ⟨-, -, hEb, -⟩ := hwfw.2 Hs J.whole hJ.2.2
        have hCd7 := auto chainDescAt_copy hJ.2.2
        rw [h'.2.1, NFLoc.hostAt_unique h'.1 hCd7.1, ← hCd7.2.1]; exact hPs) (by rw [a7]; beta_reduce; omega)
  have hk8' : k8 ≤ PR := hk8.trans hcostR
  have F8 : Frame MB c7 c8 k8 := auto frR.mono
  obtain ⟨Nr, -, hNrW, hNr, -, hNrD, hNrS, hNrK⟩ := postR J.whole.model Nf
    (by rw [s0]; omega) (by rw [s1]; exact hNf7.nfAt)
  rw [s3] at hNrD
  rw [s4] at hNrS
  rw [s2, s3] at hNrK
  -- 7. the arguments of granularity enforcement
  obtain ⟨c9, k9, e9, hk9, g0, g1, g2, g3, fr9⟩ := setG_exec (P := P) c8 e8.wb_right
  have r78 : agreesOn r c8 c7, bandOf r = bMerge := fun r hr =>
    keepF frR r (by rw [hr]; decide) (by intro h; rw [h] at hr; exact auto absurd)
  have r7 : agreesOn r c7 c3, bandOf r = bMerge → r < 100030 := fun r hr hr' => by
    rw [fr7.1 r (by simp [inBand, hr]; decide), r56 r hr']
  rw [auto r78, auto r7, v10] at g0
  rw [show rd c8 bMerge 7 = c8.nreg 100007 from rfl, auto r78,
    auto r7, auto r3c,
    show c.nreg 100007 = rd c bMerge 7 from rfl, hD] at g2
  rw [show rd c8 bMerge 6 = c8.nreg 100006 from rfl, auto r78,
    auto r7, auto r3c,
    show c.nreg 100006 = rd c bMerge 6 from rfl, hγt] at g3
  have F9 : Frame MB c8 c9 k9 := auto frame_band fr9 _ _ k9
  have a8 : c8.nreg ALLOC ≤ c7.nreg ALLOC + k8 := frR.2.2.2.2.2.2
  have he79 : sameBelow (c7.nreg ALLOC) c9.nmem c7.nmem := fun a ha => by
    rw [fr9.2.2.1]; exact frR.2.2.1 a ha
  have hdesc7 : ∀ (H' : Host) (C' : Chain), ChainDescAt c.nmem bw P.sheared H' C' →
      ChainDescAt c7.nmem (A + 1) P.sheared H' C' := fun H' C' hC' => by
    obtain ⟨-, -, hb', -⟩ := hwfw.2 H' C' hC'
    exact auto chainDescAt_copy
  obtain ⟨hMD9, hMWF9, -, -⟩ := modelDesc_agree hMWF7 (by rw [mem7]; omega)
    (hdesc7 Hs J.whole hJ.2.2) he79
  have hNr9 : NFWithin c9.nmem (rd c8 bRestore 5) (c9.nreg ALLOC) Nr := hNrW.frame F9
  have hcostG : κG (rd c9 bGran 2) *
      (c9.nmem (rd c9 bGran 1) * (Nat.clog 2 (c9.nmem (rd c9 bGran 1)) + 1) + 1) ≤ PG := by
    rw [g1, g2, show c9.nmem (rd c8 bRestore 5) = Nr.nChords from hNr9.nfAt.1]
    refine gran_le (c := cr) hS ?_ hF1 hG1 (by omega)
    calc Nr.nChords ≤ cR d₀ D * (Nf.nChords + 1) := hNrK
      _ ≤ cr * (8 * S) := Nat.mul_le_mul (le_supTo (f := fun d => cR d D) hcap5) hKf
      _ = 8 * cr * S := by ring
  obtain ⟨c10, k10, e10, hk10, postG, frG⟩ := hGr P W c9 e9.wb_right (show P.GoodEnv ∧ hostWords P.n ≤ W ∧ 1 ≤ rd c9 bGran 2 ∧
      ModelDescWF P (c9.nreg ALLOC) c9.nmem (rd c9 bGran 0) ∧
      ∃ M N, ModelDescAt c9.nmem (rd c9 bGran 0) P.sheared M ∧ M.GoodModel ∧
        NFWithin c9.nmem (rd c9 bGran 1) (c9.nreg ALLOC) N ∧ M.IsNF P.sheared N ∧
        M.DegLe (N.F M P.sheared) (rd c9 bGran 2) ∧
        M.Semigranular (N.F M P.sheared) (rd c9 bGran 3) by
      rw [g0, g1, g2, g3]
      exact ⟨hGE, hWh, by omega, hMWF9.mono (by rw [auto fr9.1 ALLOC]; exact frR.2.2.2.2.2.1), J.whole.model,
        Nr, hMD9, Or.inl ⟨J.whole, hPs, rfl⟩, hNr9, hNr, hNrD,
        hNrS.mono _ (by omega)⟩) (by rw [auto fr9.1 ALLOC]; beta_reduce; omega)
  have hk10' : k10 ≤ PG := hk10.trans hcostG
  obtain ⟨c11, k11, e11, hk11, o8, fr11⟩ := outS_exec (P := P) c10 e10.wb_right
  refine ⟨c11, _, e1 ;; e2 ;; e3 ;; e4 ;; e5 ;; e6 ;; e7 ;; e8 ;; e9 ;;
        e10 ;; e11, ?_, ?_, ftr F1 (ftr F2 (ftr F3 (ftr F4 (ftr F5 (ftr F6 (ftr F7 (ftr F8 (ftr F9 (ftr (auto frG.mono) (NFLoc.frame_of_frameB fr11 (fun r hr => by
          simp only [beq_iff_eq] at hr; subst hr; exact ⟨by decide, by decide⟩) k11))))))))))⟩
  · -- the cost
    show _ ≤ κM κF capF κR cR κG c23 (rd c bMerge 7) *
      (c.nmem (rd c bMerge 3) + c.nmem (rd c bMerge 4) + 1) * F (rd c bMerge 5 + fuseLoss) *
        G (rd c bMerge 5 + fuseLoss) *
        (H (rd c bMerge 5 + fuseLoss) + Nat.clog 2 (c.nmem (rd c bMerge 2 + 2) + 1) + 1)
    rw [hD, hK1, hK2, hγ₀, hbw, hm]
    show _ ≤ κM κF capF κR cR κG c23 D * S * Fq * Gq * (Hq + L + 1)
    rw [hT]
    omega
  · -- the postcondition
    intro Hs' J' N₁' N₂' hJ' hN1' hN2'
    rw [hbw] at hJ'
    obtain ⟨Nf', -, hNfW', -, -, -, -, -⟩ := postF Hs' J' N₁' N₂'
      (by rw [m1, f0, f1, f2, hbw]; omega) (by rw [m1, f3]; omega)
      (by rw [m1, f4]; omega)
    have hNf7' : NFWithin c7.nmem Hf (c7.nreg ALLOC) Nf' :=
      hNfW'.frame (ftr F3 (ftr F4 (ftr F5 (ftr F6 F7))))
    obtain ⟨hMD7', -⟩ := auto modelDesc_copy hwfw hJ'.2.2 _ mem7c
      (by rw [mem7]; omega) hcopy7 (E' := c7.nreg ALLOC)
    obtain ⟨Nr', -, hNrW', -⟩ := postR J'.whole.model Nf' (by rw [s0]; omega)
      (by rw [s1]; exact hNf7'.nfAt)
    obtain ⟨hMD9', -, -, -⟩ := modelDesc_agree hMWF7 (by rw [mem7]; omega)
      (hdesc7 Hs' J'.whole hJ'.2.2) he79
    obtain ⟨N'', hN''A, hN''W, -, hN''⟩ := postG J'.whole.model Nr' (by rw [g0]; omega)
      (by rw [g1, fr9.2.2.1]; exact hNrW'.nfAt)
    rw [g2, g3] at hN''
    have c9A : c.nreg ALLOC ≤ c9.nreg ALLOC := by
      have := (ftr F1 (ftr F2 (ftr F3 (ftr F4 (ftr F5 (ftr F6 (ftr F7 (ftr F8 F9)))))))).2.2.2.2.2.1
      omega
    refine ⟨N'', ?_, ?_, by rw [hγt, hD]; omega⟩
    · omega
    · rw [o8, fr11.2.2.1, fr11.1 ALLOC (by decide)]; omega
