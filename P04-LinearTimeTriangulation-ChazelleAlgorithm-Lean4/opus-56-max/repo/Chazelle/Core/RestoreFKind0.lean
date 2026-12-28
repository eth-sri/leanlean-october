module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFVert
public import Chazelle.Core.RestoreKind0

/-!
# WP-E, the search on the RAM (`FindOK`), part 7: a light piece

A kind-`0` piece of the cutter starting on walk edge `e₀` (register `81070`): test the walk
vertices `(e₀ + t) mod n` for `t < 10` (`81071` the vertex, `81072` the counter), those in the
range of candidate vertices `[81021, 81019]` (the tour of a chain model, every vertex of the
interior model), in both directions.  By `kind0_cover` this covers every walk vertex of the
piece.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs

variable {B : Finset ℕ} {n a e₀ : ℕ}

/-- Test the vertex in `81071` if it is in the candidate range. -/
def vTest (sT : Stmt) : Stmt :=
  .ifLtN 81071 81021 .skip (.ifLtN 81019 81071 .skip (tVert 81071 sT))

/-- The step of the vertex: `t + 1`, `v + 1 mod n`. -/
def k0StepL : List Instr := [.addN 81072 81072 81012, .addN 81071 81071 81012]

/-- **The light piece.** -/
def kind0 (sT : Stmt) : Stmt :=
  Stmt.block [.copyN 81071 81070, .constN 81072 0] ;;
    .whileLtN 81072 81024 (vTest sT ;; Stmt.block k0StepL ;;
      .ifLtN 81071 81017 .skip (Stmt.block [.constN 81071 0]))

/-- The cost bound of `kind0`. -/
def k0K (E : FEnv) : ℕ := 10 * tvK E + 114

variable {E : FEnv} {c₀ c : Config}

/-- The candidate condition of a walk vertex: in a chain model, a point of the chain. -/
def VSet (E : FEnv) (v : ℕ) : Prop :=
  ∀ C : Chain, E.M = C.model → E.M.pos E.P.sheared ⟨v, 0⟩ ∈ C.set

theorem FWin.congr {c' : Config} (h : FWin E c) (h7 : c'.nreg 81007 = c.nreg 81007)
    (h8 : c'.nreg 81008 = c.nreg 81008) (h9 : c'.nreg 81009 = c.nreg 81009)
    (h10 : c'.nreg 81010 = c.nreg 81010) : FWin E c' := by
  unfold FWin; rwa [h7, h8, h9, h10]

/-- **Testing a vertex in the candidate range.** -/
theorem vTest_fs (hE : FGood E c₀) (hB : dBands ⊆ B)
    (hBT : restoreBands ∪ E.Bo ⊆ B) (hI : FInv E.W c₀ c) (hw : FWin E c)
    (hv : c.nreg 81071 < E.M.W.n) (hroom : c.nreg ALLOC + tvK E ≤ E.W) :
    FRS B E.P E.W c₀ (vTest E.sT) c (tvK E + 4) (fun c' => FWin E c' ∧
      (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ VertW q) ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      (∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] →
        VSet E (c.nreg 81071) → ∀ σb, σb ≤ 1 → GoodAt E reg (c.nreg 81071) σb →
          c'.nreg 81007 = 1)) := by
  have r21 : c.nreg 81021 = c₀.nreg 81021 := auto hI.hin
  have r19 : c.nreg 81019 = c₀.nreg 81019 := auto hI.hin
  by_cases h1 : c.nreg 81071 < c.nreg 81021
  · refine (FRS.ifT h1 (FRS.skip (K := 0) hI ⟨hw, by omega, id,
      fun reg _ _ hs _ _ _ => ?_⟩)).mono (by omega) fun _ h => h
    have := (auto hE.hvc).1
    omega
  refine (FRS.ifF h1 ?_).mono (K := tvK E + 4) (by omega) fun _ h => h
  by_cases h2 : c.nreg 81019 < c.nreg 81071
  · refine (FRS.ifT h2 (FRS.skip (K := 0) hI ⟨hw, by omega, id,
      fun reg _ _ hs _ _ _ => ?_⟩)).mono (by omega) fun _ h => h
    have := (auto hE.hvc).2
    omega
  refine (FRS.ifF h2 ?_).mono (K := tvK E + 2) (by omega) fun _ h => h
  refine auto (tVert_fs hE hB hBT hI hw hv (hE.hvr _ hv (by omega) (by omega)) hroom).mono le_rfl

theorem mod_step (hn : 0 < n) :
    (if a % n + 1 < n then a % n + 1 else 0) = (a + 1) % n := by
  have hlt := Nat.mod_lt a hn
  have e := WalkEmbed.mod_succ_mod n a 0
  simp only [Nat.add_zero] at e
  split_ifs with h
  · rw [← e, Nat.mod_eq_of_lt h]
  · rw [← e, show a % n + 1 = n by omega, Nat.mod_self]

/-- **A light piece** as a run step of the search. -/
theorem kind0_fs (hE : FGood E c₀) (hB : dBands ⊆ B)
    (hBT : restoreBands ∪ E.Bo ⊆ B) (hI : FInv E.W c₀ c) (hw : FWin E c)
    (he : c.nreg 81070 = e₀) (he₀ : e₀ < E.M.W.n) (hroom : c.nreg ALLOC + k0K E ≤ E.W) :
    FRS B E.P E.W c₀ (kind0 E.sT) c (k0K E) (fun c' => FWin E c' ∧
      (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ VertW q → q ≠ 81071 → q ≠ 81072) ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      (∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] →
        ∀ t, t < 10 → VSet E ((e₀ + t) % E.M.W.n) → ∀ σb, σb ≤ 1 →
          GoodAt E reg ((e₀ + t) % E.M.W.n) σb → c'.nreg 81007 = 1)) := by
  set n := E.M.W.n with hn
  have hn0 : 0 < n := by omega
  have hW10 : 10 ≤ E.W := by
    grind [k0K]
  have hnW : n ≤ E.W := by
    have := hI.hw.1 81017
    rwa [auto hI.hin, hE.wn] at this
  have fx : ∀ c', FInv E.W c₀ c' → c'.nreg 81017 = n ∧ c'.nreg 81024 = 10 ∧
      c'.nreg 81012 = 1 := fun c' hI' =>
    ⟨by rw [auto hI'.hin, hE.wn],
      by rw [auto hI'.hin, hE.k10],
      by rw [auto hI'.hin, hE.k1]⟩
  refine (FRS.seq (K₂ := (tvK E + 11) * 10 + 2) (FRS.block hB _ hI (by
      simp only [okB, okI]
      grind))
    fun c₁ hI₁ hA₁ h₁ => ?_).mono
    (by grind [k0K]) fun _ h => h
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem [.copyN 81071 81070, .constN 81072 0] c.nreg q :=
    fun q => by rw [h₁]
  have v72 : c₁.nreg 81072 = 0 := by rw [e₁]; simp [regB, regI, upd]
  have f₁ : keeps c₁ c [81071, 81072] := fun q h1 h2 => by
    rw_e₁
  let I : Config → Prop := fun c' => c'.nreg 81072 ≤ 10 ∧
    c'.nreg 81071 = (e₀ + c'.nreg 81072) % n ∧ FWin E c' ∧
    (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ VertW q → q ≠ 81071 → q ≠ 81072) ∧
    (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
    (∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] →
      ∀ t, t < c'.nreg 81072 → VSet E ((e₀ + t) % n) → ∀ σb, σb ≤ 1 →
        GoodAt E reg ((e₀ + t) % n) σb → c'.nreg 81007 = 1)
  have hbody : ∀ c', FInv E.W c₀ c' → I c' → c'.nreg 81072 < c'.nreg 81024 →
      c'.nreg ALLOC + (tvK E + 9) ≤ E.W →
      FRS B E.P E.W c₀ (vTest E.sT ;; Stmt.block k0StepL ;;
        .ifLtN 81071 81017 .skip (Stmt.block [.constN 81071 0])) c' (tvK E + 9)
        (fun c'' => I c'' ∧ 10 - c''.nreg 81072 < 10 - c'.nreg 81072) := by
    intro c' hI' ⟨i1, i2, i3, i4, i5, i6⟩ ht hr
    obtain ⟨g17, g24, g12⟩ := fx c' hI'
    rw [g24] at ht
    have hv' : c'.nreg 81071 < n := by rw [i2]; exact Nat.mod_lt _ hn0
    refine FRS.seq (K₂ := 5) (vTest_fs hE hB hBT hI' i3 hv' (by omega))
      fun c₂ hI₂ hA₂ ⟨j1, j2, j3, j4⟩ => ?_
    obtain ⟨-, -, h12⟩ := fx c₂ hI₂
    refine FRS.seq (K₂ := 3) (FRS.block hB _ hI₂ (by
        simp only [k0StepL, okB, okI, regI]
        grind)) fun c₃ hI₃ hA₃ h₃ => ?_
    have e₃ : ∀ q, c₃.nreg q = regB c₂.nmem k0StepL c₂.nreg q := fun q => by rw [h₃]
    have u71 : c₃.nreg 81071 = c'.nreg 81071 + 1 := by
      rw [e₃]; simp [k0StepL, regB, regI, upd, show c₂.nreg 81071 = c'.nreg 81071 from j2 _ (by norm_num) (by norm_num)
                   (by grind), h12]
    have u72 : c₃.nreg 81072 = c'.nreg 81072 + 1 := by
      rw [e₃]; simp [k0StepL, regB, regI, upd, show c₂.nreg 81072 = c'.nreg 81072 from j2 _ (by norm_num) (by norm_num)
                   (by grind), h12]
    have f₃ : keeps c₃ c₂ [81071, 81072] := fun q h1 h2 => by
      rw [e₃]; simp [k0StepL, regB, regI, upd, h1, h2]
    obtain ⟨h17, -⟩ := fx c₃ hI₃
    -- the post-state facts, given the new vertex
    have fin : ∀ c₄ : Config, c₄.nreg 81072 = c'.nreg 81072 + 1 →
        c₄.nreg 81071 = (e₀ + (c'.nreg 81072 + 1)) % n →
        (keeps c₄ c₃ [81071]) →
        I c₄ ∧ 10 - c₄.nreg 81072 < 10 - c'.nreg 81072 := by
      intro c₄ w72 w71 f₄
      have g : keeps c₄ c₂ [81071, 81072] := fun q h1 h2 => by
        grind
      refine ⟨⟨by omega, by rw [w71, w72], ?_, fun q h1 h2 h3 h4 h5 => ?_, fun h => ?_,
        fun reg hr hch t htl hs σb hσb hg => ?_⟩, by omega⟩
      all_goals grind [FWin.congr]
    by_cases hc : c₃.nreg 81071 < c₃.nreg 81017
    · refine (FRS.ifT hc (FRS.skip (K := 0) hI₃ (fin c₃ u72 ?_ (by omega)))).mono
        (by omega) fun _ h => h
      rwd [u71, i2, ← Nat.add_assoc, ← mod_step hn0, ite_eq_left]
    · refine (FRS.ifF hc (FRS.block hB _ hI₃ (by
          simp only [okB, okI]
          grind))).mono (by simp) fun c₄ h₄ => ?_
      have e₄ : ∀ q, c₄.nreg q = regB c₃.nmem [.constN 81071 0] c₃.nreg q := fun q => by
        rw [h₄]
      refine fin c₄ (by rw [e₄]; simp [regB, regI, upd, u72]) ?_
        fun q hq => by rw [e₄]; simp [regB, regI, upd, hq]
      rw [e₄]; simp only [regB, regI, upd, ite_true]
      rwd [← Nat.add_assoc, ← mod_step hn0, ite_eq_right]
  have k24 : c.nreg 81024 = 10 := by grind
  refine (FRS.while I (fun c' => 10 - c'.nreg 81072) (tvK E + 9) (fun c' hc' ht => ?_) hbody
    hI₁ (by
      refine ⟨by omega, by rw [show c₁.nreg 81071 = e₀ by rw [e₁]; simp [regB, regI, upd, he], v72, Nat.add_zero, Nat.mod_eq_of_lt he₀], ?_,
        by grind⟩
      grind [FWin.congr]) (by
      rw [show c₁.nreg ALLOC = c.nreg ALLOC by grind, v72]; unfold k0K at hroom; omega)).mono (by grind) fun c' ⟨hc', ht⟩ => ⟨hc'.2.2.1, hc'.2.2.2.1,
      hc'.2.2.2.2.1, fun reg hr hch t ht' => hc'.2.2.2.2.2 reg hr hch t (by
        rw [(show ∀ c', I c' → c'.nreg 81024 = 10 by grind) c' hc'] at ht; omega)⟩
  grind
