module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFChord

/-!
# WP-E, the search on the RAM (`FindOK`), part 17: the reference arc and the children

* `refLoad`: the start `(81108, 81109)` of the first arc of the region `dn` (`81156`) of the
  piece's normal form (handle `81134`);
* `kidLoad`: the children `lo` (`81118`) and `hi` (`81119`) of the node `k` (`81121`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs NFLoc

variable {B : Finset ℕ} {N : NF}

/-- The decomposition nodes lie below the bound of a protected normal form. -/
theorem dec_bound {m : ℕ → ℕ} {B E : ℕ} (h : NFWithin m B E N) {k : ℕ}
    (hk : k < N.dec.length) : m (B + 8) + 3 * k + 2 < E := by
  have := robust_addr2 (o := 3 * k + 2)
    fun m' hm' => by
      have := ((h m' hm').2.2.2.2.2.2.2.2.2.1 k hk).2.2
      omega
  omega

/-- The reads of the reference arc: the arc-list offset of region `dn`. -/
def refL1 : List Instr :=
  [.addN 81116 81134 81015, .loadN 81116 81116, .addN 81116 81116 81156,
    .addN 81116 81116 81156, .addN 81116 81116 81156, .addN 81116 81116 81156,
    .addN 81116 81116 81156, .addN 81116 81116 81012, .loadN 81116 81116]

/-- The first arc of region `dn`. -/
def refL2 : List Instr :=
  [.addN 81117 81134 81016, .loadN 81117 81117, .addN 81116 81117 81116, .loadN 81116 81116]

/-- The start of that arc. -/
def refL3 : List Instr :=
  [.addN 81117 81134 81014, .addN 81117 81117 81012, .loadN 81117 81117,
    .addN 81117 81117 81116, .addN 81117 81117 81116, .addN 81117 81117 81116,
    .addN 81117 81117 81116, .addN 81117 81117 81116, .addN 81117 81117 81012,
    .loadN 81108 81117, .addN 81117 81117 81012, .loadN 81109 81117]

/-- **The reference arc.** -/
def refLoad : Stmt := Stmt.block refL1 ;; Stmt.block refL2 ;; Stmt.block refL3

/-- The reads of the children. -/
def kidL : List Instr :=
  [.addN 81115 81134 81016, .addN 81115 81115 81012, .loadN 81115 81115,
    .addN 81115 81115 81121, .addN 81115 81115 81121, .addN 81115 81115 81121,
    .addN 81115 81115 81012, .loadN 81118 81115, .addN 81115 81115 81012, .loadN 81119 81115]

/-- **The children of the node.** -/
def kidLoad : Stmt := Stmt.block kidL

variable {E : FEnv} {c₀ c : Config}

section
variable (hE : FGood E c₀) (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
  (hN : NFWithin c₀.nmem (c.nreg 81134) (c₀.nreg ALLOC) N)
include hE hB hI hN

theorem refLoad_fs
    (hdn : c.nreg 81156 < N.nRegions) (har : 0 < (N.region (c.nreg 81156)).arcs.length)
    (hj : (N.region (c.nreg 81156)).arcs.getD 0 0 < N.arcs.length) :
    FRS B E.P E.W c₀ refLoad c 25 (fun c' =>
      c'.nreg 81108 = (N.arc ((N.region (c.nreg 81156)).arcs.getD 0 0)).s.edge ∧
      c'.nreg 81109 = (N.arc ((N.region (c.nreg 81156)).arcs.getD 0 0)).s.hgt ∧
      keeps c' c [81108, 81109, 81116, 81117]) := by
  have_hN
  obtain ⟨hB7, -, hab, hrb, hlb, -⟩ := nf_bounds hN'
  have_hA0
  obtain ⟨-, -, -, hl, -⟩ := hN'.nfAt.2.2.2.2.2.2.2.1 _ hdn
  obtain ⟨-, s1, s2, -⟩ := hN'.nfAt.2.2.2.2.2.2.1 _ hj
  have b1 := hrb _ hdn
  have_b3
  -- stage 1
  refine FRS.seq (K₂ := 16) (FRS.block hB _ hI (by
      simp only [refL1, okB, okI, regI, upd]
      simp only [FScr, FOut, k5, k1]
      norm_num
      omega)) fun c₁ hI₁ hA₁ h₁ => ?_
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem refL1 c.nreg q := fun q => by rw [h₁]
  have m₁ : c₁.nmem = c.nmem := by grind
  have v16 : c₁.nreg 81116 = c.nmem (c.nmem (c.nreg 81134 + 5) + 5 * c.nreg 81156 + 1) := by
    rw [e₁]; simp [refL1, regB, regI, upd, k5, k1]; grind
  have f₁ : keeps c₁ c [81116] := fun q hq => by
    rw [e₁]; refine regB_other _ _ _ fun i hi => ?_
    simp only [refL1, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dstI] <;> omega
  obtain ⟨-, k7₁, -⟩ := fx c₁ hI₁
  have w34 := auto f₁ 81134
  -- stage 2
  refine FRS.seq (K₂ := 12) (FRS.block hB _ hI₁ (by
      simp only [refL2, okB, okI, regI, upd]
      simp only [FScr, FOut, k7₁, w34, v16, m₁]
      grind)) fun c₂ hI₂ hA₂ h₂ => ?_
  have e₂ : ∀ q, c₂.nreg q = regB c₁.nmem refL2 c₁.nreg q := fun q => by rw [h₂]
  have m₂ : c₂.nmem = c.nmem := by grind
  have v16' : c₂.nreg 81116 = (N.region (c.nreg 81156)).arcs.getD 0 0 := by
    rw [e₂]; simp [refL2, regB, regI, upd, k7₁, w34, v16, m₁]; grind
  have f₂ : keeps c₂ c [81116, 81117] := fun q h1 h2 => by
    rw [e₂, regB_other _ _ _ fun i hi => ?_, f₁ q h1]
    simp only [refL2, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp only [dstI] <;> omega
  obtain ⟨-, -, k3₂, k1₂⟩ := fx c₂ hI₂
  have x34 := auto f₂ 81134
  have e4 : c.nreg 81134 + 3 + 1 = c.nreg 81134 + 4 := by ring
  generalize hjdef : (N.region (c.nreg 81156)).arcs.getD 0 0 = j at v16' b3 s1 s2 ⊢
  -- stage 3
  refine (FRS.block hB _ hI₂ (by
      simp only [refL3, okB, okI, regI, upd]
      simp only [FScr, FOut, k3₂, k1₂, x34, v16', m₂]
      norm_num
      rw [e4]
      omega)).mono (by simp [refL3]) fun c₃ h₃ => ?_
  have e₃ : ∀ q, c₃.nreg q = regB c₂.nmem refL3 c₂.nreg q := fun q => by rw [h₃]
  refine ⟨?_, ?_, fun q h1 h2 h3 h4 => ?_⟩
  · rw [e₃]; simp [refL3, regB, regI, upd, k3₂, k1₂, x34, v16', m₂, e4]; grind
  · rw [e₃]; simp [refL3, regB, regI, upd, k3₂, k1₂, x34, v16', m₂, e4]
    grind
  · rw [e₃, regB_other _ _ _ fun i hi => ?_, f₂ q h3 h4]
    simp only [refL3, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases_hi_4

theorem kidLoad_fs
    (hk : c.nreg 81121 < N.dec.length) :
    FRS B E.P E.W c₀ kidLoad c 10 (fun c' =>
      c'.nreg 81118 = (N.dnode (c.nreg 81121)).lo ∧ c'.nreg 81119 = (N.dnode (c.nreg 81121)).hi ∧
      keeps c' c [81115, 81118, 81119]) := by
  have_hN
  have hdb := dec_bound hN' hk
  have hB8 : c.nreg 81134 + 11 < c₀.nreg ALLOC := by
    have := robust_addr fun m' hm' => (hN' m' hm').2.2.2.2.1
    omega
  have_hA0
  obtain ⟨-, r1⟩ := hN'.nfAt.2.2.2.2.2.2.2.2.2.1 _ hk
  have k7 : c.nreg 81016 = 7 := by rw [auto hI.hin, hE.k7]
  have_k1
  set k := c.nreg 81121
  have e8 : c.nreg 81134 + 7 + 1 = c.nreg 81134 + 8 := by ring
  refine (FRS.block hB _ hI (by
      simp only [kidL, okB, okI, regI, upd]
      simp only [FScr, FOut, k7, k1]
      grind)).mono (by simp [kidL]) fun c' h' => ?_
  have e' : ∀ q, c'.nreg q = regB c.nmem kidL c.nreg q := fun q => by rw [h']
  refine ⟨?_, ?_, fun q h1 h2 h3 => ?_⟩
  · rw [e']; simp [kidL, regB, regI, upd, k7, k1, e8]; grind
  · rw [e']; simp [kidL, regB, regI, upd, k7, k1, e8]; grind
  · rw [e']
    refine_regB_other
    simp only [kidL, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dstI] <;>
      omega
