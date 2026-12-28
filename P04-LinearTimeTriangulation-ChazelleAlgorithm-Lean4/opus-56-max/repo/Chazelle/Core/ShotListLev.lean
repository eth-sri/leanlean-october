module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShotListRun
public import Chazelle.Core.SpecMerge

/-!
# Shooting at a list of arcs with holes, part 7: the cutting recursion

`levF sh R f ℓ` cuts the arc of level `ℓ` by the hole `ℓ` (if present) and runs level `ℓ + 1` on
each piece; level `3` (`f = 0`) is the leaf.  The pieces reached are `levLeaves` (the program's
recursion, read in the registers), and `lev_exec` proves by induction on `f` that the running
minimum extends to their union (`pcSet`).
-/

namespace Chazelle.Core.ShotList

open Machine Machine.Stmt Programs SweepPrim
open Chazelle.Chain (sideInArc)

@[expose] public section

/-! ## The program -/

variable {R x y n k i : ℕ} {M : Model} {Q : Polygon} {hp : Prop} {a b : WPos} {p : WPos × WPos}

/-- Move the second piece of level `ℓ` into the arc registers of level `ℓ + 1`. -/
def copy2List (R ℓ : ℕ) : List (ℕ × ℕ) := [(rL R ℓ + 10, rL R ℓ + 4), (rL R ℓ + 11, rL R ℓ + 5),
  (rL R ℓ + 12, rL R ℓ + 6), (rL R ℓ + 13, rL R ℓ + 7)]

/-- **The cutting recursion**: `f` levels from level `ℓ`. -/
def levF (sh : Stmt) (R : ℕ) : ℕ → ℕ → Stmt
  | 0, _ => leaf sh R
  | f + 1, ℓ => cutB R ℓ ;; .ifLtN (R + 30) (rL R ℓ + 8)
      (levF sh R f (ℓ + 1) ;; .ifLtN (R + 31) (rL R ℓ + 8)
        (block (copies (copy2List R ℓ)) ;; levF sh R f (ℓ + 1)) .skip) .skip

/-! ## The pieces -/

/-- The points of a list of pieces. -/
def pcSet (M : Model) (Q : Polygon) (L : List (WPos × WPos)) : Set Point :=
  ⋃ p ∈ L, M.arcSet (M.key Q p.1) (M.key Q p.2)

theorem pcSet_nil (M : Model) (Q : Polygon) : pcSet M Q [] = ∅ := by simp [pcSet]

theorem pcSet_single (M : Model) (Q : Polygon) (p : WPos × WPos) :
    pcSet M Q [p] = M.arcSet (M.key Q p.1) (M.key Q p.2) := by simp [pcSet]

theorem pcSet_append (M : Model) (Q : Polygon) (L L' : List (WPos × WPos)) :
    pcSet M Q (L ++ L') = pcSet M Q L ∪ pcSet M Q L' := by
  ext x; simp [pcSet, or_and_right, exists_or]

/-- **The pieces reached by the recursion** from level `ℓ` (`f` levels), with the holes read in
the registers of `c`. -/
noncomputable def levLeaves (M : Model) (Q : Polygon) (c : Config) (R : ℕ) :
    ℕ → ℕ → WPos × WPos → List (WPos × WPos)
  | 0, _, q => [q]
  | f + 1, ℓ, q => (levPieces M Q (c.nreg (R + 30 + ℓ) < c.nreg (R + 9)) q.1 q.2
      (c.nreg (R + 10 + 2 * ℓ)) (c.nreg (R + 11 + 2 * ℓ))).flatMap (levLeaves M Q c R f (ℓ + 1))

/-- `levLeaves` reads only the hole registers and the level constants. -/
theorem levLeaves_congr (M : Model) (Q : Polygon) {c c' : Config} {R : ℕ}
    (h : ∀ i, (9 ≤ i ∧ i ≤ 15) ∨ (30 ≤ i ∧ i ≤ 33) → c'.nreg (R + i) = c.nreg (R + i)) :
    ∀ f ℓ, f + ℓ ≤ 3 → ∀ q, levLeaves M Q c' R f ℓ q = levLeaves M Q c R f ℓ q
  | 0, _, _, _ => rfl
  | f + 1, ℓ, hf, q => by
    simp only [levLeaves]
    simp only [show c'.nreg (R + 30 + ℓ) = c.nreg (R + 30 + ℓ) by
        rw [show R + 30 + ℓ = R + (30 + ℓ) by omega]; exact h _ (by omega), show c'.nreg (R + 9) = c.nreg (R + 9) by grind, show c'.nreg (R + 10 + 2 * ℓ) = c.nreg (R + 10 + 2 * ℓ) by rw [show R + 10 + 2 * ℓ = R + (10 + 2 * ℓ) by omega]; exact h _ (by omega), show c'.nreg (R + 11 + 2 * ℓ) = c.nreg (R + 11 + 2 * ℓ) by rw [show R + 11 + 2 * ℓ = R + (11 + 2 * ℓ) by omega]; exact h _ (by omega)]
    congr 1
    funext p
    exact auto levLeaves_congr M Q h f (ℓ + 1) _ p

/-! ## Pieces with good ends -/

/-- **A piece with good ends**: normalised, in range, and each a vertex or an inner point. -/
def PieceOK (M : Model) (Q : Polygon) (n : ℕ) (p : WPos × WPos) : Prop :=
  NormPos M Q n p.1 ∧ NormPos M Q n p.2 ∧ p.1.edge < M.W.n ∧ p.2.edge < M.W.n ∧
    (p.1.hgt = 0 ∨ M.InnerPt (M.pos Q p.1)) ∧ (p.2.hgt = 0 ∨ M.InnerPt (M.pos Q p.2))

/-- The ends of a piece of `levPieces` are ends of the arc or hole vertices. -/
theorem levPieces_ends [Decidable hp]
 (h : p ∈ levPieces M Q hp a b x y) :
    (p.1 = a ∨ p.1 = b ∨ p.1 = ⟨x, 0⟩ ∨ p.1 = ⟨y, 0⟩) ∧
      (p.2 = a ∨ p.2 = b ∨ p.2 = ⟨x, 0⟩ ∨ p.2 = ⟨y, 0⟩) := by
  unfold levPieces at h
  split_ifs at h
  · obtain ⟨u, v⟩ := p
    rcases cut1_cases (M.key Q) a b ⟨x, 0⟩ ⟨y, 0⟩ h with
      ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩ |
      ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, -, rfl, rfl⟩ | ⟨-, -, -, rfl, rfl⟩ <;> simp
  grind

/-- **Good ends are preserved by cutting.** -/
theorem pieceOK_levPieces [Decidable hp]
 (hab : PieceOK M Q n (a, b)) (hx : x < M.W.n) (hy : y < M.W.n)
 (h : p ∈ levPieces M Q hp a b x y) : PieceOK M Q n p := by
  obtain ⟨na⟩ := hab
  have good : ∀ u : WPos, (u = a ∨ u = b ∨ u = ⟨x, 0⟩ ∨ u = ⟨y, 0⟩) →
      NormPos M Q n u ∧ u.edge < M.W.n ∧ (u.hgt = 0 ∨ M.InnerPt (M.pos Q u)) := by
    rintro u (rfl | rfl | rfl | rfl)
    · grind
    · grind
    · exact ⟨normPos_vtx M Q n x, hx, Or.inl rfl⟩
    · exact ⟨normPos_vtx M Q n y, hy, Or.inl rfl⟩
  grind [PieceOK, levPieces_ends]

/-! ## The recursion on the RAM -/

/-- The registers of the caller's block written from level `ℓ` on. -/
def WrLev (R ℓ : ℕ) (r : ℕ) : Prop := (R + 20 ≤ r ∧ r < R + 28) ∨ (rL R ℓ + 4 ≤ r ∧ r < R + 300)

/-- The cost of `f` levels. -/
def levCost (Fg f : ℕ) : ℕ := (2 ^ (f + 1) - 1) * (Fg + 30000)

attribute [grind =] WrLev levCost

theorem levCost_succ (Fg f : ℕ) : levCost Fg (f + 1) = 2 * levCost Fg f + (Fg + 30000) := by
  unfold levCost
  have : 1 ≤ 2 ^ (f + 1) := Nat.one_le_two_pow
  rw [pow_succ]
  zify [this, show 1 ≤ 2 ^ (f + 1) * 2 by omega]
  ring

theorem levCost_zero (Fg : ℕ) : levCost Fg 0 = Fg + 30000 := by grind

theorem rL_succ (R ℓ : ℕ) : rL R (ℓ + 1) = rL R ℓ + 10 := by grind

/-- A register of the caller's block outside the written ones survives a named frame. -/
theorem frameR_keep (hR : RegsOK R) {Wr : ℕ → Prop} {c c' : Config}
    (h : FrameR oracleBands Wr c c' k) (hi : i < 300) (hw : ¬ Wr (R + i)) :
    c'.nreg (R + i) = c.nreg (R + i) :=
  auto h.1 _ (band_R hR hi)

/-- **The cutting recursion**: from level `ℓ` (`f + ℓ = 3`), the running minimum extends to the
pieces `levLeaves` of the arc of level `ℓ`. -/
theorem lev_exec {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (hsh : ShooterOKE sh Bs F X Ok) (hBs : Bs ⊆ oracleBands)
    (hXl : X.CapLocal) {P : Polygon} {W : ℕ} {R : ℕ} (hR : RegsOK R) {H : Host} {C : Chain}
    {o : Origin} (hol : o.Lt P.n C.model)
    (hof : (∃ q, o = .walk ⟨q, 0⟩) ∨ (C.model.InnerPt (o.eval C.model P.sheared) ∧
      ∀ x, o = .walk x → C.model.ProperPos P.sheared P.n x))
    (hoy : |(o.eval C.model P.sheared).2| < C.radius) :
    ∀ (f ℓ : ℕ) (c : Config) (S : Set Point), f + ℓ = 3 → WordsBounded W c →
      ShotCtx P W X Ok R c H C → c.OriginIn (R + 3) o →
      PieceOK C.model P.sheared P.n (c.pieceR (rL R ℓ)) →
      (∀ j, ℓ ≤ j → j < 3 → c.nreg (R + 30 + j) < c.nreg (R + 9) →
        c.nreg (R + 10 + 2 * j) < C.model.W.n ∧
          c.nreg (R + 11 + 2 * j) < C.model.W.n) →
      (∀ p ∈ levLeaves C.model P.sheared c R f ℓ (c.pieceR (rL R ℓ)),
        C.model.arcWt (C.model.key P.sheared p.1) (C.model.key P.sheared p.2) ≤
          c.nreg (R + 7) ∧
        o.eval C.model P.sheared ∉ C.model.arcSet (C.model.key P.sheared p.1)
          (C.model.key P.sheared p.2)) →
      BestOK P C R c S (o.eval C.model P.sheared) (dirOf (c.nreg (R + 6))) →
      c.nreg ALLOC + levCost (F (c.nreg (R + 7))) f ≤ W →
      ∃ c' k, Exec P W (levF sh R f ℓ) c c' k ∧ k ≤ levCost (F (c.nreg (R + 7))) f ∧
        BestOK P C R c' (S ∪ pcSet C.model P.sheared
          (levLeaves C.model P.sheared c R f ℓ (c.pieceR (rL R ℓ))))
          (o.eval C.model P.sheared) (dirOf (c.nreg (R + 6))) ∧
        FrameR oracleBands (WrLev R ℓ) c c' k
  | 0, ℓ, c, S, hf, hw, hctx, ho, hpc, _, hleaf, hbest, hroom => by
    have hℓ : ℓ = 3 := by omega
    subst hℓ
    rw [show rL R 3 = R + 70 by grind] at hpc hleaf ⊢
    obtain_n1
    rw [levCost_zero] at hroom ⊢
    obtain ⟨c', k, ex, hk, hb, fr⟩ := leaf_exec hsh hBs hXl hR c hw hctx n1.1 n2.1 e1 e2 i1 i2
      hwt ho hol hof hon hoy hbest (by grind)
    refine ⟨c', k, ex, by omega, ?_, auto fr.mono⟩
    all_goals grind [pcSet_single, levLeaves]
  | f + 1, ℓ, c, S, hf, hw, hctx, ho, hpc, hholes, hleaf, hbest, hroom => by
    have hℓ : ℓ ≤ 2 := by omega
    have hR' := hR; unfold RegsOK at hR'
    set M := C.model with hM
    set Q := P.sheared
    set Fg := F (c.nreg (R + 7))
    set q := c.pieceR (rL R ℓ) with hq
    have hLd : rL R ℓ = R + 40 + 10 * ℓ := rfl
    have hctx0 := hctx
    obtain ⟨hG, hHW, hX, hcap, hmwf, h0, hC, h34, hreg, hOk, hm, h30, h31⟩ := hctx0
    obtain ⟨na, nb, ea, eb, ia, ib⟩ := hpc
    have hlc := levCost_succ Fg f
    -- the cut
    obtain ⟨c₁, k₁, e₁, hk₁, pc₁, f₁⟩ := auto cutB_exec hR hℓ c hw _ hG hHW hctx.chainWF
      (by rwa [h34])
    set_ps_2
    have k1 : agreesOn r c₁ c, R ≤ r → r < rL R ℓ + 4 := fun r h1 h2 => f₁.1 r (by
      simp only [Bcut, Bouts, cmpOuts, cmpList, Boff, Bform, bprim_R' hR h1 (by omega), List.map_cons, List.map_nil,
        List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, Bool.or_false,
        Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
      omega)
    have hA1 : c₁.nreg ALLOC = c.nreg ALLOC := f₁.1 _ (by
      unfold ALLOC
      simp only [Bcut, Bouts, cmpOuts, cmpList, Boff, Bform, Bprim, List.map_cons, List.map_nil,
        List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, beq_eq_false_iff_ne]
      omega)
    have F01 : FrameR oracleBands (WrLev R ℓ) c c₁ k₁ := FrameR.of_frameB f₁ (fun r hr => by
      simp only [Bcut, Bouts, cmpOuts, cmpList, Boff, Bform, List.map_cons, List.map_nil,
        List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true,
        decide_eq_true_eq, beq_iff_eq] at hr
      rcases hr with ((hr | (hr | hr) | hr) | hr) | hr
      · left; right; omega
      · grind
      · exact Or.inr (band_prim hr)
      · exact Or.inr (auto band_locate)
      all_goals grind) (by
        unfold ALLOC
        simp only [Bcut, Bouts, cmpOuts, cmpList, Boff, Bform, Bprim, List.map_cons,
          List.map_nil, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
          Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
        omega) _
    have ctx₁ := ShotCtx.frame hXl hctx F01
      fun i hi => auto k1
    have ho₁ := originIn_copy ho (auto k1)
      (auto k1) (auto k1)
    have r6 : c₁.nreg (R + 6) = c.nreg (R + 6) := auto k1
    have best₁ : BestOK P C R c₁ S (o.eval M Q) (dirOf (c₁.nreg (R + 6))) := by
      rw [r6]
      exact hbest.congr (auto k1)
        (auto k1) (auto k1)
        (auto k1) (auto k1)
        (auto k1) (auto k1)
    have hlv : ∀ c', (∀ i, (9 ≤ i ∧ i ≤ 15) ∨ (30 ≤ i ∧ i ≤ 33) →
        c'.nreg (R + i) = c.nreg (R + i)) → ∀ p, levLeaves M Q c' R f (ℓ + 1) p =
          levLeaves M Q c R f (ℓ + 1) p := fun c' h' =>
      levLeaves_congr M Q h' f (ℓ + 1) (by omega)
    have_hleaves
    -- the pieces are good
    have hgood : ∀ p ∈ ps, PieceOK M Q P.n p := by
      intro p hp
      by_cases hpres : c.nreg (R + 30 + ℓ) < c.nreg (R + 9)
      · obtain ⟨hx, hy⟩ := auto hholes ℓ
        exact pieceOK_levPieces ⟨na, nb, ea, eb, ia, ib⟩ hx hy hp
      · simp only [hps, levPieces, ite_no _ _ hpres, List.mem_singleton] at hp
        grind [PieceOK]
    obtain ⟨hcnt, hlen, hp0, hp1⟩ := pc₁
    have w₁ := e₁.wb_right
    have z₁ : c₁.nreg (R + 30) = 0 := by grind
    have o₁ : c₁.nreg (R + 31) = 1 := by grind
    -- the recursive call on a piece in the registers of level `ℓ + 1`
    have call : ∀ cc S' p, p ∈ ps → WordsBounded W cc →
        ShotCtx P W X Ok R cc H C → cc.OriginIn (R + 3) o →
        (∀ i, (9 ≤ i ∧ i ≤ 15) ∨ (30 ≤ i ∧ i ≤ 33) ∨ i = 6 ∨ i = 7 →
          cc.nreg (R + i) = c.nreg (R + i)) →
        cc.pieceR (rL R (ℓ + 1)) = p →
        BestOK P C R cc S' (o.eval M Q) (dirOf (c.nreg (R + 6))) →
        cc.nreg ALLOC + levCost Fg f ≤ W →
        ∃ c' k, Exec P W (levF sh R f (ℓ + 1)) cc c' k ∧ k ≤ levCost Fg f ∧
          BestOK P C R c' (S' ∪ pcSet M Q (levLeaves M Q c R f (ℓ + 1) p)) (o.eval M Q)
            (dirOf (c.nreg (R + 6))) ∧ FrameR oracleBands (WrLev R (ℓ + 1)) cc c' k := by
      intro cc S' p hp hwc hcc hoc hreg' hpc' hbc hrc
      have hl := hlv cc fun i hi => auto hreg' i
      obtain ⟨c', k, ex, hk, hb, fr⟩ := lev_exec hsh hBs hXl hR hol hof hoy f (ℓ + 1) cc S'
        (by omega) hwc hcc hoc (by grind)
        (fun j hj1 hj2 hj3 => by
          have e30 := auto hreg' (30 + j)
          have e9 := auto hreg' 9
          have ex1 := auto hreg' (10 + 2 * j)
          have ex2 := auto hreg' (11 + 2 * j)
          grind)
        (fun p' hp' => by
          rw [hpc', hl] at hp'
          have := hleaf p' (by exact List.mem_flatMap.2 ⟨p, hp, hp'⟩)
          grind)
        (by grind) (by grind)
      rwd [hreg'] at hk
      grind
    have hcnt' : c₁.nreg (rL R ℓ + 8) = ps.length := hcnt
    have hlen' : ps.length ≤ 2 := hlen
    have hp0' : ∀ p, ps[0]? = some p → c₁.pieceR (rL R (ℓ + 1)) = p := fun p hp => by
      exact hp0 p hp
    have hp1' : ∀ p, ps[1]? = some p → c₁.pieceR (rL R ℓ + 4) = p := hp1
    have regs1 : ∀ i, (9 ≤ i ∧ i ≤ 15) ∨ (30 ≤ i ∧ i ≤ 33) ∨ i = 6 ∨ i = 7 →
        c₁.nreg (R + i) = c.nreg (R + i) := fun i hi =>
      auto k1
    have wr1 : ∀ r, WrLev R (ℓ + 1) r → WrLev R ℓ r := fun r hr => by
      rcases hr with hr | hr
      · exact Or.inl hr
      · right; grind
    rw [hleaves]
    have best₁' : BestOK P C R c₁ S (o.eval M Q) (dirOf (c.nreg (R + 6))) := by grind
    have hroom1 : c₁.nreg ALLOC + levCost Fg f ≤ W := by omega
    cases hcase : ps with
    | nil =>
      rw [hcase] at hcnt'
      have g : ¬ c₁.nreg (R + 30) < c₁.nreg (rL R ℓ + 8) := by rw [z₁, hcnt']; simp
      refine_c₁
    | cons p₀ t =>
      have g0 : c₁.nreg (R + 30) < c₁.nreg (rL R ℓ + 8) := by
        rw [z₁, hcnt', hcase]; simp
      obtain ⟨c₂, k₂, e₂, hk₂, b₂, fr₂⟩ := call c₁ S p₀ (by rw [hcase]; exact List.mem_cons_self) w₁ ctx₁ ho₁ regs1
        (hp0' p₀ (by rw [hcase]; rfl)) best₁' hroom1
      have kp2 : ∀ i, i < 300 → ¬ WrLev R (ℓ + 1) (R + i) → c₂.nreg (R + i) = c₁.nreg (R + i) :=
        fun i hi hw' => frameR_keep hR fr₂ hi hw'
      have_o₂
      have cn₂ : c₂.nreg (rL R ℓ + 8) = c₁.nreg (rL R ℓ + 8) := by
        have := kp2 (40 + 10 * ℓ + 8) (by omega) (by unfold WrLev rL; omega)
        grind
      have w₂ := e₂.wb_right
      cases ht : t with
      | nil =>
        rw [hcase, ht] at hcnt'
        refine ⟨c₂, _, e₁ ;; .ifLtN_true g0 (e₂ ;; .ifLtN_false (by rw [o₂, cn₂, hcnt']; simp) (.skip w₂)),
          by omega, ?_, (F01.trans (fr₂.mono le_rfl wr1 le_rfl)).mono le_rfl (by grind)
            (by omega)⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        omega
      | cons p₁ t' =>
        have ht' : t' = [] := by
          have := hlen'; rw [hcase, ht] at this; simp only [List.length_cons] at this
          exact auto List.length_eq_zero_iff.1
        subst ht'
        rw [hcase, ht] at hcnt'
        obtain_c₃
        have_k3
        have F13 : FrameR oracleBands (WrLev R ℓ) c₁ c₃ (k₂ + 4) :=
          (fr₂.mono le_rfl wr1 le_rfl).trans (FrameR.of_frameB f₃ (fun r hr => by
            simp [copy2List] at hr; left; right; omega)
            (by simp [copy2List, ALLOC]; omega) _)
        have kk : ∀ i, i < 10 → c₃.nreg (R + i) = c₁.nreg (R + i) := fun i hi => by
          rwd [k3]; exact auto kp2 i _ (by unfold WrLev rL; omega)
        have hA3 : c₃.nreg ALLOC ≤ c.nreg ALLOC + (k₂ + 4) := by
          have := F13.2.2.2.2.2.2; omega
        obtain ⟨c₄, k₄, e₄, hk₄, b₄, fr₄⟩ := call c₃ _ p₁ (by rw [hcase, ht]; simp) e₃.wb_right (ShotCtx.frame hXl ctx₁ F13 fun i hi => by
            rwd [k3, kp2 i (by omega) (by unfold WrLev rL; omega)]) (by
            refine originIn_copy ho₁ (kk 3 (by omega)) ?_ ?_
            all_goals grind) (fun i hi => by
            rwd [k3, kp2 i (by omega) (by unfold WrLev rL; omega),
              regs1 i hi]) (by
            rw_hp1
            have_s4
            grind)
          (b₂.congr
            (k3 _ (by omega)) (k3 _ (by omega)) (k3 _ (by omega))
            (k3 _ (by omega)) (k3 _ (by omega)) (k3 _ (by omega))
            (k3 _ (by omega))) (by omega)
        refine ⟨c₄, _, e₁ ;; .ifLtN_true g0 (e₂ ;; .ifLtN_true (by rw [o₂, cn₂, hcnt']; simp) (e₃ ;; e₄)),
          by simp only [copy2List, List.length_cons, List.length_nil]; omega, ?_,
          ((F01.trans F13).trans (fr₄.mono le_rfl wr1 le_rfl)).mono le_rfl (by grind)
            (by simp only [copy2List, List.length_cons, List.length_nil]; omega)⟩
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pcSet_append]
        grind
