module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTValid

/-!
# WP-E, the candidate test on the RAM, part 11: the validity bit

`validS kc ls tn tp` computes the validity bit `83010` of the candidate test (`ValidB`): the
region must have an exit chord (`83050`), the direction must point into the left sector (`ls`);
then the arc scan decides; at a walk vertex (height code `0`, which is the canonical code of a
vertex) an arc beginning (ending) at the vertex also qualifies if the turn from the next edge
(to the previous edge) is positive and no exit chord leaves the vertex in the direction (the exit
scan).

* `valid_rs`: `83010 = 1` iff `ValidB`.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs SweepPrim

variable {r f Kt Kk Kl : ℕ} {t tn tp ls : Stmt} {kc : ℕ → ℕ → ℕ → ℕ → Stmt}

variable {P : Polygon} {W : ℕ} {M : Model} {N : NF} {c₀ c : Config}

/-- Set the flag `r` if `50210 = 1`. -/
def setIf1 (r : ℕ) : Stmt := .ifLtN 50210 83023 .skip (.ifLtN 83023 50210 .skip (setF r))

theorem setIf1_rs (hr : Scr r) (hI : TInv W c₀ c) :
    RS P W c₀ (setIf1 r) c 5 (fun c' => FlagUpd c c' r (c.nreg 50210 = 1)) := by
  have h1 := hI.h23
  unfold setIf1
  by_cases a : c.nreg 50210 < 1
  · exact auto RS.ifT _ (auto leaf_skip)
  · by_cases b : 1 < c.nreg 50210
    · exact auto RS.ifF _ (auto RS.ifT _ (auto leaf_skip))
    · exact auto RS.ifF _ (auto RS.ifF _ (auto leaf_set))

/-- If the flag `f` is set, run the turning test `t` and record a positive turn in `83052`. -/
def condTurn (f : ℕ) (t : Stmt) : Stmt := .ifLtN f 83023 .skip (t ;; setIf1 83052)

theorem condTurn_rs {turn : Prop}
    (ht : ∀ c, TInv W c₀ c → c.nreg ALLOC + Kt ≤ W →
      ∃ c' k, Exec P W t c c' k ∧ k ≤ Kt ∧ (c'.nreg 50210 = 1 ↔ turn) ∧ TStep W c₀ c c' k)
    (hI : TInv W c₀ c) (hf : c.nreg f ≤ 1) (hroom : c.nreg ALLOC + Kt ≤ W) :
    RS P W c₀ (condTurn f t) c (Kt + 7) (fun c' => FlagUpd c c' 83052 (c.nreg f = 1 ∧ turn)) := by
  have h1 := hI.h23
  unfold condTurn
  by_cases a : c.nreg f < 1
  · exact auto RS.ifT _ (auto leaf_skip)
  · refine RS.ifF (by omega) (RS.seq (RS.op (ht c hI hroom)) fun c₁ hI₁ _ ⟨v₁, h8₁⟩ =>
      (setIf1_rs (by unfold Scr; omega) hI₁).mono le_rfl fun c₂ ⟨u1, u2, a₂⟩ => ?_)
    have e52 : c₁.nreg 83052 = c.nreg 83052 := auto h8₁
    refine ⟨?_, fun h => u2 (by rwa [e52]), (Agr.of_band h8₁ []).trans a₂⟩
    rw [u1, e52, v₁]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨by omega, h⟩
    · rintro (h | ⟨-, h⟩)
      · exact Or.inl h
      · exact Or.inr h

/-- **The vertex case**: an arc begins (ends) at the vertex with a positive turn, and no exit
chord leaves the vertex in the direction. -/
def vertexCase (kc : ℕ → ℕ → ℕ → ℕ → Stmt) (tn tp : Stmt) : Stmt :=
  .instr (.constN 83052 0) ;; condTurn 83043 tn ;; condTurn 83044 tp ;;
    .ifLtN 83052 83023 .skip (exitScan kc ;; .ifLtN 83046 83023 (setF 83010) .skip)

/-- The cost bound of the vertex case. -/
def vertexK (Kk Kt D : ℕ) : ℕ := 1 + ((Kt + 7) + ((Kt + 7) + (exitScanK Kk D + 5)))

attribute [grind =] vertexK

/-- The scratch registers of the validity check. -/
def validScr : List ℕ := [83010, 83030, 83031, 83032, 83033, 83034, 83035, 83036, 83037, 83038,
  83039, 83040, 83041, 83042, 83043, 83044, 83046, 83047, 83048, 83050, 83051, 83052]

section
variable (hK : KeyOK kc Kk)
include hK

theorem vertexCase_rs
    (hT : TurnOK tn tp Kt) (hE : TGood P W M N c₀) (hI : TInv W c₀ c)
    (hv : c₀.nreg 83006 = 0)
    (h10 : c.nreg 83010 = 0) (h43 : c.nreg 83043 ≤ 1) (h44 : c.nreg 83044 ≤ 1)
    (hroom : c.nreg ALLOC + vertexK Kk Kt (N.region (c₀.nreg 83002)).chords.length ≤ W) :
    RS P W c₀ (vertexCase kc tn tp) c (vertexK Kk Kt (N.region (c₀.nreg 83002)).chords.length)
      (fun c' => c'.nreg 83010 ≤ 1 ∧
        (c'.nreg 83010 = 1 ↔ ((c.nreg 83043 = 1 ∧ TurnNB M c₀.xOf (c₀.nreg 83008)) ∨
          (c.nreg 83044 = 1 ∧ TurnPB M c₀.xOf (c₀.nreg 83008))) ∧
          Clear M P N (c₀.nreg 83002) c₀.xOf (c₀.nreg 83008)) ∧ Agr c c' validScr) := by
  refine RS.seq (auto RS.const)
    fun c₁ hI₁ hA₁ h₁ => ?_
  have q43 : c₁.nreg 83043 = c.nreg 83043 := by rwd [h₁, upd_ne]
  refine RS.seq (condTurn_rs (fun c h1 h2 => hT.1 P W M N c₀ c hE h1 h2) hI₁ (by omega)
    (by grind)) fun c₂ hI₂ hA₂ ⟨u1, u2, a₂⟩ => ?_
  have q44' : c₂.nreg 83044 = c.nreg 83044 := by
    rwd [a₂, show c₁.nreg 83044 = c.nreg 83044 by rwd [h₁, upd_ne]]
  refine RS.seq (condTurn_rs (fun c h1 h2 => hT.2 P W M N c₀ c hE h1 hv h2) hI₂ (by omega)
    (by grind)) fun c₃ hI₃ hA₃ ⟨v1, v2, a₃⟩ => ?_
  have e52 : c₁.nreg 83052 = 0 := by rw [h₁, upd_eq]
  have ok : c₃.nreg 83052 = 1 ↔ ((c.nreg 83043 = 1 ∧ TurnNB M c₀.xOf (c₀.nreg 83008)) ∨
      (c.nreg 83044 = 1 ∧ TurnPB M c₀.xOf (c₀.nreg 83008))) := by
    grind
  have ok1 : c₃.nreg 83052 ≤ 1 := by omega
  have a13 : Agr c c₃ [83052] := (((Agr.of_upd h₁).trans a₂).trans a₃).mono (by simp)
  have e10 : c₃.nreg 83010 = 0 := by rwd [a13, h10]
  have h1 := hI₃.h23
  by_cases hok : c₃.nreg 83052 < 1
  · refine (RS.ifT (by omega) (RS.skip (K := 0) hI₃ (Q := fun c' => c'.nreg 83010 ≤ 1 ∧
      (c'.nreg 83010 = 1 ↔ ((c.nreg 83043 = 1 ∧ TurnNB M c₀.xOf (c₀.nreg 83008)) ∨
        (c.nreg 83044 = 1 ∧ TurnPB M c₀.xOf (c₀.nreg 83008))) ∧
        Clear M P N (c₀.nreg 83002) c₀.xOf (c₀.nreg 83008)) ∧ Agr c c' validScr)
      ⟨by omega, ?_, a13.mono (by simp [validScr])⟩)).mono (by omega) (by grind)
    grind
  · refine RS.ifF (by omega) ?_
    refine RS.seq (exitScan_rs hK hE hI₃ (by grind))
      fun c₄ hI₄ hA₄ ⟨b1, b2, a₄⟩ => ?_
    have e10' : c₄.nreg 83010 = 0 := by rwd [a₄, e10]
    have h1' := hI₄.h23
    have hok' : c₃.nreg 83052 = 1 := by omega
    have agr : Agr c c₄ validScr := (a13.trans a₄).mono (by simp [validScr])
    by_cases hb : c₄.nreg 83046 < c₄.nreg 83023
    · refine (RS.ifT hb (auto RS.const)).mono (by norm_num) fun c' h' => ⟨by rw [h', upd_eq], ?_, ?_⟩
      · rw [h', upd_eq]
        grind
      · exact agr.trans (Agr.of_upd h') |>.mono (by simp [validScr])
    · refine (RS.ifF hb (RS.skip (K := 0) hI₄ (Q := fun c' => c'.nreg 83010 ≤ 1 ∧
        (c'.nreg 83010 = 1 ↔ ((c.nreg 83043 = 1 ∧ TurnNB M c₀.xOf (c₀.nreg 83008)) ∨
          (c.nreg 83044 = 1 ∧ TurnPB M c₀.xOf (c₀.nreg 83008))) ∧
          Clear M P N (c₀.nreg 83002) c₀.xOf (c₀.nreg 83008)) ∧ Agr c c' validScr)
        ⟨by omega, ?_, agr⟩)).mono (by omega) (by grind)
      rw [e10']
      constructor
      · intro h; omega
      · rintro ⟨-, hc⟩
        exact absurd (b2.1 (by omega)) (not_not.2 hc)


/-- **The validity check.** -/
def validS (kc : ℕ → ℕ → ℕ → ℕ → Stmt) (ls tn tp : Stmt) : Stmt :=
  .instr (.constN 83010 0) ;; tRegLen 2 ;; .instr (.copyN 83050 50210) ;;
    .ifLtN 83050 83023 .skip (ls ;; .ifLtN 50210 83023 .skip (arcScan kc ;;
      .ifLtN 83042 83023 (.ifLtN 83006 83023 (vertexCase kc tn tp) .skip) (setF 83010)))

/-- The cost bound of the validity check for a region with `A` arcs and `D` exit chords. -/
def validK (Kk Kl Kt A D : ℕ) : ℕ :=
  1 + (13 + (1 + ((Kl + (arcScanK Kk A + (vertexK Kk Kt D + 4) + 2)) + 2)))

attribute [grind =] validK

/-- **Contract of the validity check**: `83010 = 1` iff `ValidB`. -/
theorem valid_rs
    (hL : LeftOK ls Kl) (hT : TurnOK tn tp Kt)
    (hE : TGood P W M N c₀) (hI : TInv W c₀ c)
    (hroom : c.nreg ALLOC + validK Kk Kl Kt (N.region (c₀.nreg 83002)).arcs.length
      (N.region (c₀.nreg 83002)).chords.length ≤ W) :
    RS P W c₀ (validS kc ls tn tp) c (validK Kk Kl Kt (N.region (c₀.nreg 83002)).arcs.length
      (N.region (c₀.nreg 83002)).chords.length) (fun c' => c'.nreg 83010 ≤ 1 ∧
        (c'.nreg 83010 = 1 ↔ ValidB M P N (c₀.nreg 83002) c₀.xOf (c₀.nreg 83008)) ∧
        Agr c c' validScr) := by
  refine_seq_3
  refine RS.seq (RS.op (tRegLen_exec (Or.inr rfl) hE hI₁ (by grind)))
    fun c₂ hI₂ hA₂ ⟨v₂, h8₂⟩ => ?_
  refine RS.seq (auto RS.copy)
    fun c₃ hI₃ hA₃ h₃ => ?_
  have a₃ : Agr c c₃ [83010, 83050] :=
    (((Agr.of_upd h₁).trans (Agr.of_band h8₂ [])).trans (Agr.of_upd h₃)).mono (by simp)
  have e50 : c₃.nreg 83050 = (N.region (c₀.nreg 83002)).chords.length := by
    rw [h₃, upd_eq, v₂]; rfl
  have e10 : c₃.nreg 83010 = 0 := by
    rwd [h₃, upd_ne, h8₂, h₁, upd_eq]
  have h1 := hI₃.h23
  -- no exit chord: invalid
  by_cases hD0 : c₃.nreg 83050 < c₃.nreg 83023
  · refine (RS.ifT hD0 (RS.skip (K := 0) hI₃ (Q := fun c' => c'.nreg 83010 ≤ 1 ∧
      (c'.nreg 83010 = 1 ↔ ValidB M P N (c₀.nreg 83002) c₀.xOf (c₀.nreg 83008)) ∧
      Agr c c' validScr) ⟨by omega, ?_, a₃.mono (by simp [validScr])⟩)).mono (by omega)
      (by grind)
    rw [e10]
    refine ⟨by omega, fun ⟨hne, _⟩ => ?_⟩
    grind [rrFld]
  refine RS.ifF hD0 ?_
  refine RS.seq (RS.op (auto hL P W M N c₀ c₃))
    fun c₄ hI₄ hA₄ ⟨bL, h8₄⟩ => ?_
  have h1' := hI₄.h23
  have a₄ : Agr c c₄ [83010, 83050] := (a₃.trans (Agr.of_band h8₄ [])).mono (by simp)
  have e10' : c₄.nreg 83010 = 0 := by grind
  by_cases hL0 : c₄.nreg 50210 < c₄.nreg 83023
  · refine (RS.ifT hL0 (RS.skip (K := 0) hI₄ (Q := fun c' => c'.nreg 83010 ≤ 1 ∧
      (c'.nreg 83010 = 1 ↔ ValidB M P N (c₀.nreg 83002) c₀.xOf (c₀.nreg 83008)) ∧
      Agr c c' validScr) ⟨by omega, ?_, a₄.mono (by simp [validScr])⟩)).mono (by omega)
      (by grind)
    rw [e10']
    refine ⟨by omega, fun ⟨_, hl, _⟩ => ?_⟩
    have := bL.2.2 hl
    omega
  have hLt := bL.2.1 (by have := bL.1; omega)
  refine RS.ifF hL0 ?_
  refine RS.seq (arcScan_rs hK hE (by
      obtain ⟨i, hi⟩ : ∃ i, i ∈ (N.region (c₀.nreg 83002)).chords := by
        rcases hl : (N.region (c₀.nreg 83002)).chords with _ | ⟨a, l⟩
        · grind
        · exact ⟨a, by simp⟩
      obtain ⟨-, -, -, reg, -, -, -, hregs, -⟩ := hE.hNF
      exact ⟨_, chord_toSet_mem' (((hregs _ hE.hr).1 i).1 hi).1⟩) hI₄ (by grind))
    fun c₅ hI₅ hA₅ ⟨f1, f2, f3, i1, i2, i3, a₅⟩ => ?_
  have agr5 : Agr c c₅ validScr := (a₄.trans a₅).mono (by simp [validScr])
  have e10'' : c₅.nreg 83010 = 0 := by
    rwd [a₅, e10']
  have h1'' := hI₅.h23
  have i6 := hI₅.hin 83006 (by norm_num) (by norm_num)
  -- the canonical code of the candidate
  have hz : M.param P.sheared c₀.xOf = 0 ↔ c₀.nreg 83006 = 0 := by
    constructor
    · intro h0
      rcases hE.hxc with h | h
      all_goals grind [Config.xOf]
    · intro h0
      exact WalkKey.param_of_code_zero h0
  by_cases hin : c₅.nreg 83042 < c₅.nreg 83023
  · refine RS.ifT hin ?_
    by_cases hv : c₅.nreg 83006 < c₅.nreg 83023
    · refine (RS.ifT hv (vertexCase_rs hK hT hE hI₅ (by omega) e10'' f2 f3
        (by grind))).mono (by omega) fun c' ⟨v1, v2, a'⟩ =>
        ⟨v1, ?_, agr5.trans a' |>.mono (by grind)⟩
      rw [v2, i2, i3]
      unfold ValidB
      simp only [show ¬ FIn M P N (c₀.nreg 83002) c₀.xOf by grind, false_or, hz.2 (by omega), true_and]
      exact ⟨fun h => ⟨by
          grind, hLt, h⟩, fun ⟨_, _, h⟩ => h⟩
    · refine (RS.ifF hv (RS.skip (K := 0) hI₅ (Q := fun c' => c'.nreg 83010 ≤ 1 ∧
        (c'.nreg 83010 = 1 ↔ ValidB M P N (c₀.nreg 83002) c₀.xOf (c₀.nreg 83008)) ∧
        Agr c c' validScr) ⟨by omega, ?_, agr5⟩)).mono (by omega) (by grind)
      grind [ValidB]
  · refine (RS.ifF hin (auto RS.const)).mono
      (by omega) fun c' h' => ⟨by rw [h', upd_eq], ?_, ?_⟩
    · rw [h', upd_eq]
      grind [ValidB]
    · exact (agr5.trans (Agr.of_upd h')).mono (by simp [validScr])
