module

public import Chazelle.Core.RestoreFChord

/-!
# WP-E, the search on the RAM (`FindOK`), part 17: the reference arc and the children

* `refLoad`: the start `(81108, 81109)` of the first arc of the region `dn` (`81156`) of the
  piece's normal form (handle `81134`);
* `kidLoad`: the children `lo` (`81118`) and `hi` (`81119`) of the node `k` (`81121`).
-/

namespace Chazelle.Core

namespace Restore

@[expose] public section

open Machine Machine.Stmt Programs NFLoc

/-- The decomposition nodes lie below the bound of a protected normal form. -/
theorem dec_bound {m : ℕ → ℕ} {B E : ℕ} {N : NF} (h : NFWithin m B E N) {k : ℕ}
    (hk : k < N.dec.length) : m (B + 8) + 3 * k + 2 < E := by
  have := robust_addr2 (b := B + 8) (o := 3 * k + 2) (v := (N.dnode k).hi)
    (fun m' hm' => by
      have := ((h m' hm').2.2.2.2.2.2.2.2.2.1 k hk).2.2
      simpa [Nat.add_assoc] using this)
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
def refLoad : Stmt := .seq (Stmt.block refL1) (.seq (Stmt.block refL2) (Stmt.block refL3))

/-- The reads of the children. -/
def kidL : List Instr :=
  [.addN 81115 81134 81016, .addN 81115 81115 81012, .loadN 81115 81115,
    .addN 81115 81115 81121, .addN 81115 81115 81121, .addN 81115 81115 81121,
    .addN 81115 81115 81012, .loadN 81118 81115, .addN 81115 81115 81012, .loadN 81119 81115]

/-- **The children of the node.** -/
def kidLoad : Stmt := Stmt.block kidL

variable {E : FEnv} {c₀ c : Config}

theorem refLoad_fs (hE : FGood E c₀) {B : Finset ℕ} (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
    {N : NF} (hN : NFWithin c₀.nmem (c.nreg 81134) (c₀.nreg ALLOC) N)
    (hdn : c.nreg 81156 < N.nRegions) (har : 0 < (N.region (c.nreg 81156)).arcs.length)
    (hj : (N.region (c.nreg 81156)).arcs.getD 0 0 < N.arcs.length) :
    FRS B E.P E.W c₀ refLoad c 25 (fun c' =>
      c'.nreg 81108 = (N.arc ((N.region (c.nreg 81156)).arcs.getD 0 0)).s.edge ∧
      c'.nreg 81109 = (N.arc ((N.region (c.nreg 81156)).arcs.getD 0 0)).s.hgt ∧
      ∀ q, q ≠ 81108 → q ≠ 81109 → q ≠ 81116 → q ≠ 81117 → c'.nreg q = c.nreg q) := by
  have hN' : NFWithin _ _ _ _ := hN.transport fun a => hI.hm a
  obtain ⟨hB7, -, hab, hrb, hlb, -⟩ := nf_bounds hN'
  have := hI.hA; have := hI.hw.1 ALLOC
  obtain ⟨-, -, -, hl, -⟩ := hN'.nfAt.2.2.2.2.2.2.2.1 _ hdn
  have rj := hl 0 har; obtain ⟨-, s1, s2, -, -⟩ := hN'.nfAt.2.2.2.2.2.2.1 _ hj
  have := hrb _ hdn; have := hlb _ hdn 0 har; have := hab _ hj
  have k5 : c.nreg 81015 = 5 := by rw [hI.hin _, hE.k5]
  have k7 : c.nreg 81016 = 7 := by rw [hI.hin _, hE.k7]
  have k3 : c.nreg 81014 = 3 := by rw [hI.hin _, hE.k3]
  have k1 : c.nreg 81012 = 1 := by rw [hI.hin _, hE.k1]
  refine FRS.seq (K₂ := 16) (FRS.block hB _ hI (by simp [refL1, okB, okI, regI, upd, FScr, FOut, k5, k1]; grind))
    fun c₁ hI₁ _ h₁ => FRS.seq (K₂ := 12)
      (FRS.block hB _ hI₁ (by simp [h₁, refL1, refL2, okB, okI, regB, regI, upd, FScr, FOut, k5, k7, k1]; grind))
      fun c₂ hI₂ _ h₂ => (FRS.block hB _ hI₂
        (by simp [h₂, h₁, refL1, refL2, refL3, okB, okI, regB, regI, upd, FScr, FOut, k5, k7, k3, k1]; grind)).mono
        (by decide) fun c₃ h₃ => by
          simp [h₃, h₂, h₁, refL1, refL2, refL3, regB, regI, upd, k5, k7, k3, k1]; grind

theorem kidLoad_fs (hE : FGood E c₀) {B : Finset ℕ} (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
    {N : NF} (hN : NFWithin c₀.nmem (c.nreg 81134) (c₀.nreg ALLOC) N)
    (hk : c.nreg 81121 < N.dec.length) :
    FRS B E.P E.W c₀ kidLoad c 10 (fun c' =>
      c'.nreg 81118 = (N.dnode (c.nreg 81121)).lo ∧ c'.nreg 81119 = (N.dnode (c.nreg 81121)).hi ∧
      ∀ q, q ≠ 81115 → q ≠ 81118 → q ≠ 81119 → c'.nreg q = c.nreg q) := by
  have hN' : NFWithin _ _ _ _ := hN.transport fun a => hI.hm a
  have := dec_bound hN' hk
  have := robust_addr (v := N.dec.length) fun m' hm' => (hN' m' hm').2.2.2.2.1
  have := hI.hA; have := hI.hw.1 ALLOC
  obtain ⟨-, r1, r2⟩ := hN'.nfAt.2.2.2.2.2.2.2.2.2.1 _ hk
  have k7 : c.nreg 81016 = 7 := by rw [hI.hin _, hE.k7]
  have k1 : c.nreg 81012 = 1 := by rw [hI.hin _, hE.k1]
  refine (FRS.block hB kidL hI ?_).mono (by decide) fun c' h' => ?_
  · simp [kidL, okB, okI, regI, upd, FScr, FOut, k7, k1]; grind
  · simp [h', kidL, regB, regI, upd, k7, k1]; grind

end

end Restore

end Chazelle.Core
