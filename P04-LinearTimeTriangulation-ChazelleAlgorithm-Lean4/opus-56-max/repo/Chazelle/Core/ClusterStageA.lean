module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterSetupRam
public import Chazelle.Core.ClusterFirst

/-!
# WP-I, part 44: stage A — the first darts, the primal search and the level-ancestor table

After the setup: `ZERO := 0` (slot `1`, `N` cells), `LAB := μ` (slot `2`), `FIRST` (slot `0`),
the primal breadth-first search from vertex `0` (levels in slot `3`, parent darts in slot `4`,
queue in slot `5`), the parent array `PV` (slot `6`) and the table `UPT` of its powers.

* `fillWith`: fill `[b, b + n)` with a value, all three read from registers;
* `primalEnv_enc`: the stored input map with its `first` array encodes `M`.
-/

namespace Chazelle.Core.Cluster

open Machine Machine.Stmt Programs Chazelle.Separator Chazelle.Separator.CombMap

@[expose] public section

variable {c : Config} {rb rn rv b n x bO bR bV bF bDB bVB : ℕ} {m f f' m' : ℕ → ℕ} {g : GV}

/-- Fill `[nreg rb, nreg rb + nreg rn)` with `nreg rv`. -/
def fillWith (rb rn rv : ℕ) : Stmt :=
  block [.copyN 130150 rb, .copyN 130151 rn, .copyN 130152 rv] ;; fillStmt

/-- The registers of `fillWith`. -/
def FillRG (r : ℕ) : Prop := 130150 ≤ r ∧ r ≤ 130154

attribute [grind =] FillRG

section proofs

variable {P : Polygon} {W : ℕ}

theorem fillWith_exec (hw : WordsBounded W c) (hone : c.nreg 130001 = 1)
 (hb : c.nreg rb = b) (hn : c.nreg rn = n) (hx : c.nreg rv = x)
    (_hrb : ¬ FillRG rb) (hrn : ¬ FillRG rn) (hrv : ¬ FillRG rv)
    (hwb : b + n ≤ W) (hwn : n + 1 ≤ W) :
    runs P W (fillWith rb rn rv) c (5 * n + 6) c', WordsBounded W c' ∧
      PFr FillRG (fun a => b ≤ a ∧ a < b + n) c c' ∧ ∀ i, i < n → c'.nmem (b + i) = x := by
  unfold fillWith
  unfold FillRG at _hrb hrn hrv
  obtain ⟨c3, k3, e3, hk3, hw3, r150, r151, r152, hone3, hf3⟩ : runsEq P W (block [.copyN 130150 rb, .copyN 130151 rn, .copyN 130152 rv]) c 3 c3,
    WordsBounded W c3 ∧ c3.nreg 130150 = b ∧ c3.nreg 130151 = n ∧ c3.nreg 130152 = x ∧
      c3.nreg 130001 = 1 ∧ PFr FillRG (fun a => b ≤ a ∧ a < b + n) c c3 := by
    exec_block
    grind [PFr]
  obtain ⟨c', k, e, hk, hf', hv⟩ := auto fillStmt_exec (P := P)
  rw [r150, r151] at hf'
  rw [r150, r151, r152] at hv
  exact ⟨c', k3 + k, e3 ;; e, by omega, e.wb_right, hf3.trans (auto hf'.mono), hv⟩

end proofs

/-! ## The input map as a rotation system -/

section enc

variable {μ N : ℕ} {F : Type} {M : CombMap (Fin μ) F (Fin N)}

/-- **The stored input map encodes `M`.** -/
theorem primalEnv_enc
    (h : MapArrays m bO bR bV μ N M) (hF : ∀ u, u < μ → m (bF + u) < N ∧ m (bV + m (bF + u)) = u) :
    EnvEnc (primalEnv m bO bR bV bF bDB bVB μ N) M (fun v => v) (fun d => d) := by
  refine ⟨fun v => v.2, fun v w h => Fin.ext h, fun u hu => ⟨⟨u, hu⟩, rfl⟩, fun d => d.2,
    fun d e h => Fin.ext h, fun e he => ⟨⟨e, he⟩, rfl⟩, fun d => ?_, fun d => ?_, fun d => ?_,
    fun v => ?_⟩
  · show view m bO N d = _
    rw [view_lt d.2, h.opp d.2]
  · show view m bR N d = _
    rw [view_lt d.2, h.rot d.2]
  · show view m bV N d = _
    rw [view_lt d.2, h.vert d.2]
  · obtain ⟨h1, h2⟩ := hF v v.2
    refine ⟨⟨m (bF + v), h1⟩, by show view m bF μ v = _; rw [view_lt v.2], ?_⟩
    apply Fin.ext
    rw [← h.vert h1]; omega

end enc

/-! ## The phases -/

/-- The first darts. -/
def firstP : Stmt := block [.copyN 130221 130023, .copyN 130222 130030, .copyN 130223 130014] ;;
  firstStmt

/-- The primal search from `0` with label `0`. -/
def bfsP : Stmt := block [.copyN 130100 130021, .copyN 130101 130022, .copyN 130102 130023,
  .copyN 130103 130030, .copyN 130104 130031, .copyN 130105 130031, .copyN 130106 130032,
  .copyN 130107 130033, .copyN 130108 130034, .copyN 130109 130035, .copyN 130110 130011,
  .constN 130111 0, .constN 130112 0] ;; bfsStmt

/-- The parent array `PV` (slot `6`). -/
def parP : Stmt := block [.copyN 130500 130023, .copyN 130501 130034, .copyN 130502 130036,
  .copyN 130503 130011] ;; parStmt

/-- The level-ancestor table `UPT`. -/
def upP : Stmt := block [.copyN 130510 130036, .copyN 130511 130084, .copyN 130512 130011,
  .copyN 130513 130017] ;; upStmt

/-- **Stage A.** -/
def stageA : Stmt := fillWith 130031 130014 130009 ;; fillWith 130032 130011 130011 ;;
  firstP ;; bfsP ;; parP ;; upP

/-- The registers written by stage A. -/
def StARG (r : ℕ) : Prop := (130100 ≤ r ∧ r ≤ 130130) ∨ (130150 ≤ r ∧ r ≤ 130154) ∨
  (130221 ≤ r ∧ r ≤ 130226) ∨ (130500 ≤ r ∧ r ≤ 130519)

attribute [grind =] StARG

/-- The primal parent as a function on `ℕ`. -/
def upTf {μ N : ℕ} {F : Type} {M : CombMap (Fin μ) F (Fin N)} (T : SpanTree M) : ℕ → ℕ :=
  fun y => if h : y < μ then (T.parent ⟨y, h⟩ : ℕ) else 0

section phases

variable {P : Polygon} {W : ℕ}

theorem firstP_exec (hw : WordsBounded W c) (hG : GR g c)
    (hvlt : ∀ d, d < g.N → c.nmem (g.bV + d) < g.μ)
    (hsurj : ∀ u, u < g.μ → ∃ d, d < g.N ∧ c.nmem (g.bV + d) = u)
    (hV : g.bV + g.N ≤ g.A0) (hW : g.END ≤ W) :
    runs P W firstP c (7 * g.N + 6) c', WordsBounded W c' ∧
      PFr StARG (fun a => g.base 0 ≤ a ∧ a < g.base 0 + g.μ) c c' ∧
      ∀ u, u < g.μ → c'.nmem (g.base 0 + u) < g.N ∧ c.nmem (g.bV + c'.nmem (g.base 0 + u)) = u := by
  have hU := g.U_ge
  have hEND := g.END_eq
  have hb0 : g.base 0 = g.A0 := by grind [GV.base]
  have hb00 := auto hG.rbase 0
  unfold firstP
  obtain ⟨c1, k1, e1, hk1, hw1, r1, r2, r3, hone1, hf1⟩ : runsEq P W (block [.copyN 130221 130023, .copyN 130222 130030, .copyN 130223 130014]) c 3 c1,
    WordsBounded W c1 ∧ c1.nreg 130221 = g.bV ∧ c1.nreg 130222 = g.base 0 ∧
      c1.nreg 130223 = g.N ∧ c1.nreg 130001 = 1 ∧
      PFr StARG (fun a => g.base 0 ≤ a ∧ a < g.base 0 + g.μ) c c1 := by
    exec_block
    refine ⟨rfl, ‹_›, ?_, ?_, ?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, by grind⟩⟩
    · exact hG.rV
    · grind
    · exact hG.rN
    · exact hG.one
    · simp only [Machine.upd_apply]; unfold StARG at hr; split_ifs <;> omega
  obtain ⟨c', k, e, hk, hf', hI⟩ := auto firstStmt_exec (P := P) hw1 hone1 r1 r2 r3
    (nv := g.μ) (fun d hd => by rwd [hf1.2.2.2.2]; grind)
    fun u hu => by
      obtain ⟨d, hd, hdu⟩ := hsurj u hu
      exact ⟨d, hd, by rw [auto hf1.2.2.2.2]; omega⟩
  refine ⟨c', k1 + k, e1 ;; e, by omega, e.wb_right,
    hf1.trans (auto hf'.mono),
    fun u hu => ⟨by grind, ?_⟩⟩
  have := (hI u hu).2
  rw [auto hf1.2.2.2.2] at this
  omega

/-- The layout of the primal search. -/
def primalLay (g : GV) : Lay := ⟨g.bO, g.bR, g.bV, g.base 0, g.base 1, g.base 1, g.base 2,
  g.base 3, g.base 4, g.base 5, g.μ, g.N⟩

theorem primalLay_good (hμ : g.μ ≤ g.N) (hO : g.bO + g.N ≤ g.A0)
    (hR : g.bR + g.N ≤ g.A0) (hV : g.bV + g.N ≤ g.A0) (hW : g.END ≤ W) :
    (primalLay g).Good W := by
  have_hU
  have_b0
  have b4 := g.base_eq 4; have b5 := g.base_eq 5
  refine_b
  all_goals simp only [primalLay, Disj] at *
  · rcases_h_2
  all_goals first | omega

open Classical in
theorem bfsP_exec {F : Type} [Fintype F] [DecidableEq F]
    {M : CombMap (Fin g.μ) F (Fin g.N)} (hw : WordsBounded W c) (hG : GR g c)
    (hmap : MapArrays c.nmem g.bO g.bR g.bV g.μ g.N M) (hM : M.Connected) (hμ : 0 < g.μ)
    (hμN : g.μ ≤ g.N) (hO : g.bO + g.N ≤ g.A0) (hR : g.bR + g.N ≤ g.A0)
    (hV : g.bV + g.N ≤ g.A0)
    (hfirst : ∀ u, u < g.μ → c.nmem (g.base 0 + u) < g.N ∧
      c.nmem (g.bV + c.nmem (g.base 0 + u)) = u)
    (hzero : ∀ d, d < g.N → c.nmem (g.base 1 + d) = 0)
    (hlab : ∀ v, v < g.μ → c.nmem (g.base 2 + v) = g.μ) (hW : g.END ≤ W) :
    runs P W bfsP c (70 * g.μ + 50 * g.N + 30) c', WordsBounded W c' ∧
      PFr StARG (fun a => g.base 2 ≤ a ∧ a < g.base 6) c c' ∧
      ∃ T : SpanTree M, (T.root : ℕ) = 0 ∧ (∀ v : Fin g.μ, c'.nmem (g.base 3 + v) = T.level v) ∧
        (∀ v, T.level v < g.μ) ∧
        (∀ v, v ≠ T.root → c'.nmem (g.base 4 + v) < g.N ∧
          (T.par v) = c.nmem (g.bO + c'.nmem (g.base 4 + v)) ∧
          (T.parent v) = c.nmem (g.bV + c'.nmem (g.base 4 + v))) ∧
        (∀ d, T.level (M.head d) ≤ T.level (M.vert d) + 1) := by
  have_hU
  have_b0
  have b4 := g.base_eq 4; have b5 := g.base_eq 5; have b6 := g.base_eq 6
  set Y := primalLay g with hY
  have hYg : Y.Good W := primalLay_good hμN hO hR hV hW
  unfold bfsP
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, hR1, hf1⟩ : runsEq P W (block [.copyN 130100 130021,
      .copyN 130101 130022, .copyN 130102 130023, .copyN 130103 130030, .copyN 130104 130031,
      .copyN 130105 130031, .copyN 130106 130032, .copyN 130107 130033, .copyN 130108 130034,
      .copyN 130109 130035, .copyN 130110 130011, .constN 130111 0, .constN 130112 0]) c 13 c1,
    WordsBounded W c1 ∧ c1.nmem = c.nmem ∧ Regs Y 0 0 c1 ∧
      PFr StARG (fun a => g.base 2 ≤ a ∧ a < g.base 6) c c1 := by
    exec_block
    all_goals try omega
    refine ⟨rfl, ‹_›, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨fun r hr => ?fr, rfl, rfl, rfl, fun a _ => rfl⟩⟩
    case fr =>
      simp only
      unfold StARG at hr
      repeat (rw [Machine.upd_other _ _ _ (by omega)])
    all_goals try (config_simp <;>
                   first
                   | exact hG.one
                   | exact hG.rO
                   | exact hG.rR
                   | exact hG.rV
                   | exact hG.rμ
                   | exact hG.rN
                   | exact hG.rbase 0 (by omega)
                   | exact hG.rbase 1 (by omega)
                   | exact hG.rbase 2 (by omega)
                   | exact hG.rbase 3 (by omega)
                   | exact hG.rbase 4 (by omega)
                   | exact hG.rbase 5 (by omega))
  have hm1' : MapArrays c1.nmem g.bO g.bR g.bV g.μ g.N M := by rw [hm1]; exact hmap
  have henv : Y.env c1.nmem = primalEnv c1.nmem g.bO g.bR g.bV (g.base 0) (g.base 1) (g.base 1)
      g.μ g.N := rfl
  have hF1 : ∀ u, u < g.μ → c1.nmem (g.base 0 + u) < g.N ∧
      c1.nmem (g.bV + c1.nmem (g.base 0 + u)) = u := by rw [hm1]; exact hfirst
  have hok : (Y.env c1.nmem).OK := by rw [henv]; exact primalEnv_ok hm1' hF1
  have hpre : (Y.env c1.nmem).Pre 0 0 (labV Y c1.nmem) := by
    refine ⟨hok, hμ, ?_, hμ, fun w hw' _ => ?_⟩
    · show view c1.nmem (g.base 1) g.μ 0 ≠ 1
      rw [view_lt hμ, hm1, hzero 0 (by omega)]; omega
    · show view c1.nmem (g.base 2) g.μ w = g.μ
      rw [view_lt (show w < g.μ from hw'), hm1]; exact hlab w hw'
  obtain ⟨c', k, e, hk, ⟨hw', hfr', hI⟩, hht⟩ := bfs_exec (P := P) hYg hR1 hpre hw1
  rw [hht] at hI
  have hGenc := primalEnv_enc (bDB := g.base 1) (bVB := g.base 1) hm1' hF1
  rw [← henv] at hGenc
  have hdb : ∀ d, d < g.N → (Y.env c1.nmem).db d ≠ 1 := by
    intro d hd
    show view c1.nmem (g.base 1) g.N d ≠ 1
    rw [view_lt hd, hm1, hzero d hd]; omega
  have hvb : ∀ v, v < g.μ → (Y.env c1.nmem).vb v ≠ 1 := by
    intro v hv
    show view c1.nmem (g.base 1) g.μ v ≠ 1
    rw [view_lt hv, hm1, hzero v (by omega)]; omega
  obtain ⟨T, hroot, hlev, hpar, hhead, hlt⟩ := primal_tree hM hμ rfl hGenc hdb hvb hI
  -- the cost
  have hsum := hI.sum_deg_le hok (le_refl _)
  have htn := hI.tn
  refine ⟨c', k1 + k, e1 ;; e, ?_, hw', hf1.trans ⟨fun r hr => hfr'.1 r fun h => hr (by
      unfold Scr at h; unfold StARG; omega), hfr'.2.1, hfr'.2.2.1, hfr'.2.2.2.1,
      fun a ha => hfr'.2.2.2.2 a fun h => ha (by
        unfold Lay.Written at h; simp only [hY, primalLay] at h; omega)⟩, T, hroot,
      fun v => ?_, hlt, fun v hv => ?_, hhead⟩
  · have : (Y.env c1.nmem).N = g.N := rfl
    have : (Y.env c1.nmem).nv = g.μ := rfl
    omega
  · rw [hlev v]
    show _ = view c'.nmem (g.base 3) g.μ v
    rw [view_lt v.2]
  · obtain ⟨h1, h2, h3⟩ := hpar v hv
    have hpv : parV Y c'.nmem v = c'.nmem (g.base 4 + v) := by
      show view c'.nmem (g.base 4) g.μ v = _; rw [view_lt v.2]
    rw [hpv] at h1 h2 h3
    refine ⟨h1, ?_, ?_⟩
    · rw [h2]; show view c1.nmem g.bO g.N _ = _; rw [view_lt h1, hm1]
    · rw [h3]; show view c1.nmem g.bV g.N _ = _; rw [view_lt h1, hm1]

section
variable (hw : WordsBounded W c) (hG : GR g c) (hμ : 0 < g.μ)
include hw hG hμ

theorem parP_exec
    (hV : g.bV + g.N ≤ g.A0) (hpar : ∀ x, 1 ≤ x → x < g.μ → c.nmem (g.base 4 + x) < g.N)
    (hW : g.END ≤ W) :
    runs P W parP c (9 * g.μ + 8) c', WordsBounded W c' ∧
      PFr StARG (fun a => g.base 6 ≤ a ∧ a < g.base 6 + g.μ) c c' ∧ c'.nmem (g.base 6) = 0 ∧
      ∀ x, 1 ≤ x → x < g.μ → c'.nmem (g.base 6 + x) = c.nmem (g.bV + c.nmem (g.base 4 + x)) := by
  have_hU
  have b4 := g.base_eq 4; have b6 := g.base_eq 6
  unfold parP
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, r0, r1, r2, r3, hone1, hzero1, hf1⟩ : runsEq P W (block [.copyN 130500 130023, .copyN 130501 130034, .copyN 130502 130036,
        .copyN 130503 130011]) c 4 c1,
    WordsBounded W c1 ∧ c1.nmem = c.nmem ∧
      c1.nreg 130500 = g.bV ∧ c1.nreg 130501 = g.base 4 ∧ c1.nreg 130502 = g.base 6 ∧
      c1.nreg 130503 = g.μ ∧ c1.nreg 130001 = 1 ∧ c1.nreg 130009 = 0 ∧
      PFr StARG (fun a => g.base 6 ≤ a ∧ a < g.base 6 + g.μ) c c1 := by
    exec_block
    refine ⟨rfl, ‹_›, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, by grind⟩⟩
    all_goals try (config_simp;
                   first
                   | exact hG.one
                   | exact hG.zero
                   | exact hG.rV
                   | exact hG.rμ
                   | exact hG.rbase 4 (by omega)
                   | exact hG.rbase 6 (by omega))
    simp only
    unfold StARG at hr
    repeat (rw [auto Machine.upd_other])
  obtain ⟨c', k, e, hk, hw', hf', h0⟩ := auto parStmt_exec (P := P)
  refine ⟨c', k1 + k, e1 ;; e, by omega, hw',
    hf1.trans (auto hf'.mono),
    by grind⟩

theorem upP_exec
    (hL : 0 < g.L) (hpv : ∀ x, x < g.μ → c.nmem (g.base 6 + x) < g.μ) (hW : g.END ≤ W) :
    runs P W upP c (12 * g.μ * g.L + 7 * g.L + 16) c', WordsBounded W c' ∧
      PFr StARG (fun a => g.A0 + 54 * g.U ≤ a ∧ a < g.A0 + 54 * g.U + g.L * g.μ) c c' ∧
      ∀ j, j < g.L → ∀ x, x < g.μ → c'.nmem (g.A0 + 54 * g.U + j * g.μ + x) =
        (fun y => c.nmem (g.base 6 + y))^[2 ^ j] x := by
  have_hU
  have b6 := g.base_eq 6
  have hLU := g.L_le_U
  have hLμ : g.L * g.μ ≤ g.L * g.U := auto Nat.mul_le_mul_left
  unfold upP
  obtain ⟨c1, k1, e1, hk1, hw1, hm1, r0, r1, r2, r3, hone1, hf1⟩ : runsEq P W (block [.copyN 130510 130036, .copyN 130511 130084, .copyN 130512 130011,
        .copyN 130513 130017]) c 4 c1,
    WordsBounded W c1 ∧ c1.nmem = c.nmem ∧
      c1.nreg 130510 = g.base 6 ∧ c1.nreg 130511 = g.A0 + 54 * g.U ∧ c1.nreg 130512 = g.μ ∧
      c1.nreg 130513 = g.L ∧ c1.nreg 130001 = 1 ∧
      PFr StARG (fun a => g.A0 + 54 * g.U ≤ a ∧ a < g.A0 + 54 * g.U + g.L * g.μ) c c1 := by
    exec_block_rfl
    all_goals try (config_simp;
                   first
                   | exact hG.one
                   | exact hG.rL
                   | exact hG.rμ
                   | exact hG.rbase 6 (by omega)
                   | (rw [auto hG.rbase 54]; rfl))
    simp only
    unfold StARG at hr
    repeat (rw [auto Machine.upd_other])
  obtain ⟨c', k, e, hk, hw', hf', htab⟩ := auto upStmt_exec (P := P)
  refine ⟨c', k1 + k, e1 ;; e, by omega, hw',
    hf1.trans (auto hf'.mono),
    fun j hj x hx => by rw [htab j hj x hx, hm1]⟩

end

/-- Iterates of functions agreeing on an invariant range agree there. -/
theorem iterate_congr_lt (h : sameBelow n f f')
    (hf : ∀ x, x < n → f' x < n) (k : ℕ) : ∀ x, x < n → f^[k] x = f'^[k] x ∧ f'^[k] x < n := by
  induction k with
  | zero => intro x hx; exact ⟨rfl, hx⟩
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h x hx]
    grind

theorem upTf_lt {μ N : ℕ} {F : Type} {M : CombMap (Fin μ) F (Fin N)} (T : SpanTree M)
    (hx : x < μ) : upTf T x < μ := by
  grind [upTf]

/-- **The facts of stage A.** -/
structure AF (g : GV) {F : Type} (M : CombMap (Fin g.μ) F (Fin g.N)) (T : SpanTree M)
    (m : ℕ → ℕ) : Prop where
  map : MapArrays m g.bO g.bR g.bV g.μ g.N M
  zero : ∀ d, d < g.N → m (g.base 1 + d) = 0
  first_lt : ∀ u, u < g.μ → m (g.base 0 + u) < g.N
  first_v : ∀ u, u < g.μ → m (g.bV + m (g.base 0 + u)) = u
  root : (T.root : ℕ) = 0
  lev : ∀ v : Fin g.μ, m (g.base 3 + v) = T.level v
  lev_lt : ∀ v : Fin g.μ, T.level v < g.μ
  par_lt : ∀ v : Fin g.μ, v ≠ T.root → m (g.base 4 + v) < g.N
  par_eq : ∀ v : Fin g.μ, v ≠ T.root → (T.par v : ℕ) = m (g.bO + m (g.base 4 + v))
  pv : ∀ v : Fin g.μ, m (g.base 6 + v) = T.parent v
  upt : ∀ j, j < g.L → ∀ x, x < g.μ →
    m (g.A0 + 54 * g.U + j * g.μ + x) = (upTf T)^[2 ^ j] x
  head_le : ∀ d : Fin g.N, T.level (M.head d) ≤ T.level (M.vert d) + 1

/-- The addresses read by the facts of stage A. -/
def KeepA (g : GV) (a : ℕ) : Prop :=
  a < g.A0 + 2 * g.U ∨ (g.base 3 ≤ a ∧ a < g.base 5) ∨ (g.base 6 ≤ a ∧ a < g.base 7) ∨
    (g.A0 + 54 * g.U ≤ a ∧ a < g.A0 + 54 * g.U + g.L * g.U)

theorem AF.congr {F : Type} {M : CombMap (Fin g.μ) F (Fin g.N)} {T : SpanTree M}
 (h : AF g M T m) (hA : g.bO + g.N ≤ g.A0 ∧ g.bR + g.N ≤ g.A0 ∧
      g.bV + g.N ≤ g.A0) (he : ∀ a, KeepA g a → m' a = m a) : AF g M T m' := by
  have hU := g.U_ge
  have b0 := g.base_eq 0; have b1 := g.base_eq 1; have b3 := g.base_eq 3; have b4 := g.base_eq 4
  have b5 := g.base_eq 5; have b6 := g.base_eq 6; have b7 := g.base_eq 7
  have hLμ : ∀ j, j < g.L → j * g.μ + g.μ ≤ g.L * g.U := by
    intro j hj
    have : (j + 1) * g.μ ≤ g.L * g.U := auto Nat.mul_le_mul
    grind
  refine ⟨fun d => ?_, fun d hd => ?_, fun u hu => ?_, fun u hu => ?_, h.root, fun v => ?_,
    h.lev_lt, fun v hv => ?_, fun v hv => ?_, fun v => ?_, fun j hj x hx => ?_, h.head_le⟩
  · rw [he _ (by unfold KeepA; omega), he (g.bR + d) (by unfold KeepA; omega),
      he (g.bV + d) (by unfold KeepA; omega)]
    exact h.map d
  · grind [KeepA, zero]
  · grind [KeepA, first_lt]
  · grind [KeepA, first_lt, first_v]
  · grind [KeepA, lev]
  · rw [he _ (by unfold KeepA; omega)]; exact h.par_lt v hv
  · have := h.par_lt v hv
    grind [KeepA, par_eq]
  all_goals grind [KeepA, pv, upt]

/-- The memory written by stage A. -/
def WrA (g : GV) (a : ℕ) : Prop :=
  (g.A0 ≤ a ∧ a < g.A0 + 7 * g.U) ∨ (g.A0 + 54 * g.U ≤ a ∧ a < g.A0 + 54 * g.U + g.L * g.U)

set_option maxHeartbeats 4000000 in
theorem stageA_exec {F : Type} [Fintype F] [DecidableEq F]
    {M : CombMap (Fin g.μ) F (Fin g.N)} (hw : WordsBounded W c) (hG : GR g c)
    (hmap : MapArrays c.nmem g.bO g.bR g.bV g.μ g.N M) (hM : M.Connected) (hμ : 0 < g.μ)
    (hμN : g.μ ≤ g.N) (hO : g.bO + g.N ≤ g.A0) (hR : g.bR + g.N ≤ g.A0)
    (hV : g.bV + g.N ≤ g.A0) (hL : 0 < g.L) (hW : g.END ≤ W) :
    runs P W stageA c (62 * g.N + 84 * g.μ + 12 * g.μ * g.L + 7 * g.L + 72) c',
      WordsBounded W c' ∧ GR g c' ∧ PFr StARG (WrA g) c c' ∧ ∃ T, AF g M T c'.nmem := by
  have_hU
  have hLμ : g.L * g.μ ≤ g.L * g.U := auto Nat.mul_le_mul_left
  have_b0
  have b4 := g.base_eq 4; have b5 := g.base_eq 5; have b6 := g.base_eq 6; have b7 := g.base_eq 7
  have hGR : ∀ {c1 : Config} {Am : ℕ → Prop}, PFr StARG Am c c1 → GR g c1 := fun hf =>
    hG.frame fun r hr => auto hf.1 r
  have hmono : ∀ {c0 c1 : Config} {Am : ℕ → Prop}, PFr StARG Am c0 c1 → (∀ a, Am a → WrA g a) →
      PFr StARG (WrA g) c0 c1 := fun hf hA => auto hf.mono
  -- `ZERO := 0`
  obtain ⟨c1, k1, x1, hk1, hw1, hf1, hz1⟩ := fillWith_exec (P := P) hw hG.one
    (auto hG.rbase 1) hG.rN hG.zero (by grind) (by grind)
    (by grind) (by omega) (by omega)
  have hf1' : PFr StARG (WrA g) c c1 := hmono (auto hf1.mono _ fun a h => h) fun a h => by unfold WrA; omega
  have hG1 := hGR hf1'
  -- `LAB := μ`
  obtain ⟨c2, k2, x2, hk2, hw2, hf2, hl2⟩ := fillWith_exec (P := P) hw1 hG1.one
    (auto hG1.rbase 2) hG1.rμ hG1.rμ (by grind) (by grind)
    (by grind) (by omega) (by omega)
  have hf2' : PFr StARG (WrA g) c1 c2 := hmono (auto hf2.mono _ fun a h => h) fun a h => by unfold WrA; omega
  have m2 : sameBelow g.A0 c2.nmem c.nmem := fun a ha =>
    (hf1'.trans hf2').2.2.2.2 a (by unfold WrA; omega)
  have hmap2 : MapArrays c2.nmem g.bO g.bR g.bV g.μ g.N M := fun d => by
    rwd [m2, auto m2 (g.bR + d), auto m2 (g.bV + d)]; exact hmap d
  -- the first darts
  obtain ⟨c3, k3, x3, hk3, hw3, hf3, hF3⟩ := firstP_exec (P := P) hw2 (hGR (hf1'.trans hf2'))
    (fun d hd => by rw [hmap2.vert hd]; omega)
    (fun u hu => by
      obtain ⟨d, hd⟩ := M.vert_surj ⟨u, hu⟩
      exact ⟨d, d.2, by rw [hmap2.vert d.2, hd]⟩) hV hW
  have hf3' : PFr StARG (WrA g) c2 c3 := hmono hf3 fun a h => by unfold WrA; omega
  have m3 : sameBelow g.A0 c3.nmem c.nmem := fun a ha =>
    ((hf1'.trans hf2').trans hf3').2.2.2.2 a (by unfold WrA; omega)
  have hF3' : ∀ u, u < g.μ → c3.nmem (g.base 0 + u) < g.N ∧
      c3.nmem (g.bV + c3.nmem (g.base 0 + u)) = u := by
    grind
  have hz3 : ∀ d, d < g.N → c3.nmem (g.base 1 + d) = 0 := fun d hd => by
    rw [hf3.2.2.2.2 _ (by omega), auto hf2.2.2.2.2]; grind
  have hl3 : ∀ v, v < g.μ → c3.nmem (g.base 2 + v) = g.μ := fun v hv => by
    rw [hf3.2.2.2.2 _ (by omega)]; grind
  -- the primal search
  obtain ⟨c4, k4, x4, hk4, hw4, hf4, T, hroot, hlev, hlt, hpar, hhead⟩ :=
    auto bfsP_exec (P := P) hw3 (hGR ((hf1'.trans hf2').trans hf3')) fun d => by
      rwd [m3, auto m3 (g.bR + d), auto m3 (g.bV + d)]; exact hmap d
  have hf4' : PFr StARG (WrA g) c3 c4 := hmono hf4 fun a h => by unfold WrA; omega
  have hrootv : ∀ x (_ : 1 ≤ x) h2, (⟨x, h2⟩ : Fin g.μ) ≠ T.root := by
    grind
  obtain ⟨c5, k5, x5, hk5, hw5, hf5, hp0, hp5⟩ := auto parP_exec (P := P) hw4 (hGR (((hf1'.trans hf2').trans hf3').trans hf4'))
  have hf5' : PFr StARG (WrA g) c4 c5 := hmono hf5 fun a h => by unfold WrA; omega
  have hpv5 : ∀ v : Fin g.μ, c5.nmem (g.base 6 + v) = T.parent v := by
    intro v
    by_cases hv : v = T.root
    · subst hv
      rw [SpanTree.parent_root, hroot]
      omega
    · rw [auto hp5 v _ v.2, (hpar v hv).2.2, (fun a ha =>
          (((hf1'.trans hf2').trans hf3').trans hf4').2.2.2.2 a (by unfold WrA; omega)) _ (by grind), auto m3]
  -- the table
  obtain ⟨c6, k6, x6, hk6, hw6, hf6, ht6⟩ := upP_exec (P := P) hw5 (hGR ((((hf1'.trans hf2').trans hf3').trans hf4').trans hf5')) hμ hL
    (fun x hx => by grind) hW
  have hf6' : PFr StARG (WrA g) c5 c6 := hmono hf6 fun a h => by unfold WrA; omega
  have hfall := ((((hf1'.trans hf2').trans hf3').trans hf4').trans hf5').trans hf6'
  refine ⟨c6, k1 + (k2 + (k3 + (k4 + (k5 + k6)))),
    x1 ;; x2 ;; x3 ;; x4 ;; x5 ;; x6, by omega, hw6, hGR hfall, hfall, T, ?_⟩
  have m6 : sameBelow g.A0 c6.nmem c.nmem := fun a ha =>
    hfall.2.2.2.2 a (by unfold WrA; omega)
  refine ⟨fun d => ?_, fun d hd => ?_, fun u hu => ?_, fun u hu => ?_, hroot, fun v => ?_, hlt,
    fun v hv => ?_, fun v hv => ?_, fun v => ?_, fun j hj x hx => ?_, hhead⟩
  · rw [auto m6, auto m6 (g.bR + d), auto m6 (g.bV + d)]; exact hmap d
  · rw [auto hf6.2.2.2.2, hf5.2.2.2.2 _ (by omega), auto hf4.2.2.2.2]
    grind
  · rw [auto hf6.2.2.2.2, auto hf5.2.2.2.2, auto hf4.2.2.2.2]
    grind
  · rw [auto hf6.2.2.2.2 (g.base 0 + u), auto hf5.2.2.2.2 (g.base 0 + u),
      auto hf4.2.2.2.2 (g.base 0 + u), auto m6, ← auto m3]
    grind
  · rw [auto hf6.2.2.2.2, auto hf5.2.2.2.2]; grind
  · rw [auto hf6.2.2.2.2, hf5.2.2.2.2 _ (by grind)]; grind
  · rw [auto hf6.2.2.2.2 (g.base 4 + v), hf5.2.2.2.2 (g.base 4 + v) (by grind),
      auto m6, (hpar v hv).2.1, auto m3]
  · rw [auto hf6.2.2.2.2]; grind
  · rw [ht6 j hj x hx]
    exact (iterate_congr_lt (n := g.μ) (by
        intro y hy
        rw [hpv5 ⟨y, hy⟩]; grind [upTf]) (fun y hy => upTf_lt T hy) (2 ^ j) x hx).1
