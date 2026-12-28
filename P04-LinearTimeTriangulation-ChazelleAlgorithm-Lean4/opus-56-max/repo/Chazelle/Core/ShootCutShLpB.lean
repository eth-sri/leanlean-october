module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutShLpA

/-!
# WP-G, part 58: one piece of the loop

`lpBody_exec`: from the invariant of the loop (`LpI`) with a record left, the record is loaded
and its piece shot at (`pieceK0` or `pieceK1`); the best first hit then covers one more piece,
the invariant holds again, and the potential `(end - pointer) (K + 2)` pays for the steps.
-/

namespace Chazelle.Core.ShootCut

open Machine Programs NFLoc

@[expose] public section

/-! ## Registers -/

variable {O : OracleIface} {m₀ : ℕ → ℕ} {h γ A₀ K : ℕ} {s e : WPos} {ps : List Pc}

/-- The registers the loop keeps across a piece. -/
def LoopR (r : ℕ) : Prop :=
  r = 140008 ∨ r = 140334 ∨ r = 140100 ∨ r = 140110 ∨ (140234 ≤ r ∧ r < 140241) ∨ r = ALLOC

attribute [grind =] LoopR

section
variable (r : ℕ)

theorem Blpl_env (h : envR r) : Blpl r = false := by
  grind

theorem Blpl_org (h1 : 140234 ≤ r) (h2 : r < 140241) : Blpl r = false := by
  grind

theorem Bk0_loop (h : LoopR r) : Bk0 r = false := by
  grind

theorem Wk1_loop (h : LoopR r) : Wk1 r = false := by
  grind

theorem Bk0_ob (h : Bk0 r = true) :
    (bandOf r = 1 ∨ bandOf r = 5 ∨ bandOf r = 12 ∨ bandOf r = 14) ∧ r ≠ ALLOC := by
  grind

theorem Blpl_ob (h : Blpl r = true) :
    (bandOf r = 1 ∨ bandOf r = 5 ∨ bandOf r = 12 ∨ bandOf r = 14) ∧ r ≠ ALLOC := by
  grind

end

variable {P : Polygon} {W : ℕ} {H : Host} {C : Chain} {z : Point} {σ : ℝ}

/-! ## One piece -/

/-- **One piece of the loop.** -/
theorem lpBody_exec
    {cs : Config} (X : LpCtx O P W C z m₀ h γ A₀ s e ps)
    (hK : O.κ * (rpowCeil (cutGran γ * (γ + 1) ^ 2) (1 / 3) + 1) + 600500 ≤ K)
    (c : Config) (hI : LpI P W H C z σ m₀ A₀ ps cs K c) (hlt : c.nreg 140110 < c.nreg 140100) :
    ∃ c' k, Exec P W (lpBody O.query) c c' k ∧ LpI P W H C z σ m₀ A₀ ps cs K c' ∧
      (A₀ + 1 + 9 * ps.length - c'.nreg 140110) * (K + 2) + k + 2 ≤
        (A₀ + 1 + 9 * ps.length - c.nreg 140110) * (K + 2) ∧
      c'.nreg ALLOC ≤ c.nreg ALLOC + k := by
  obtain ⟨hw, E, Og, h08, h34, h100, hrec, hm0, hEA, fr, hbud, j, hj, h110, hB⟩ := hI
  have hjq : j < ps.length := by omega
  set pc := ps[j]'hjq with hpc
  have hpcm : pc ∈ ps := List.getElem_mem hjq
  have hok := X.ok pc hpcm
  obtain ⟨r0⟩ := hrec j hjq
  set p := A₀ + 1 + 9 * j with hp
  set L := A₀ + 1 + 9 * ps.length with hL
  have hLp : L - p = (L - (p + 9)) + 9 := by omega
  have hbud' : c.nreg ALLOC + ((L - (p + 9)) * (K + 2) + 9 * (K + 2)) ≤ W := by
    rw [h110, hLp, Nat.add_mul] at hbud; omega
  obtain ⟨c₁, k₁, e₁, hk₁, q10, v50, v51, v52, v53, v54, v55, v56, v57, v58, f₁⟩ :=
    auto lpLoad_exec (P := P) c hw E.k1
  have E₁ := E.frame f₁ Blpl_env
  have Og₁ := Og.keep fun r a b => f₁.1 r (Blpl_org r a b)
  have g1 := E₁.k1
  have kl : agreesOn r c₁ c, LoopR r → r ≠ 140110 := by grind
  have_hA₁
  have hB₁ : CandAt P C c₁ 140210 (psSet C P.sheared (ps.take j)) z σ :=
    auto hB.keep
  have F₁ : Frame oracleBands c c₁ k₁ := frame_of_frameB f₁ ((by grind [Blpl_ob])) k₁
  -- the ends of the piece
  have hends := X.arc.ends pc hpcm
  have hW₀ := E.hW
  -- the rest of the invariant after the piece
  have finish : ∀ (c₂ : Config) (k₂ : ℕ), Exec P W (.ifLtN 140254 K1 pieceK0 (pieceK1 O.query))
      c₁ c₂ k₂ → k₂ + 20 ≤ K → WordsBounded W c₂ → ShEnv P W H C z σ c₂ →
      Frame oracleBands c₁ c₂ k₂ → (agreesOn r c₂ c₁, LoopR r → r ≠ ALLOC) →
      CandAt P C c₂ 140210 (psSet C P.sheared (ps.take j) ∪ pcSetOf C P.sheared pc) z σ →
      ∃ c' k, Exec P W (lpBody O.query) c c' k ∧ LpI P W H C z σ m₀ A₀ ps cs K c' ∧
        (A₀ + 1 + 9 * ps.length - c'.nreg 140110) * (K + 2) + k + 2 ≤
          (A₀ + 1 + 9 * ps.length - c.nreg 140110) * (K + 2) ∧
        c'.nreg ALLOC ≤ c.nreg ALLOC + k := by
    intro c₂ k₂ e₂ hk₂ w₂ E₂ F₂ kr hB₂
    have F := F₁.trans F₂
    obtain ⟨-, -, fm, -, -, fa⟩ := F
    have n10 : c₂.nreg 140110 = p + 9 := by grind
    refine ⟨c₂, _, by exact .seq e₁ e₂, ⟨w₂, E₂, auto Og₁.keep, ?_, ?_, ?_, ?_, ?_, ?_, FrameNK.step fr (F₁.trans F₂ |>.mono
      (by simp) le_rfl), ?_, j + 1, by omega, by omega, ?_⟩, ?_, by omega⟩
    · rw [(show ∀ r, LoopR r → r ≠ ALLOC → r ≠ 140110 → c₂.nreg r = c.nreg r by grind) _ (by grind) (by decide) (by decide)]; omega
    · grind
    · grind
    · intro i hi
      have := hrec i hi
      grind
    · grind
    · omega
    · rw [n10]
      grind
    · rw [show ps.take (j + 1) = ps.take j ++ [pc] by
          rw [List.take_add_one, List.getElem?_eq_getElem hjq]; rfl, psSet_append]; omega
    · rw [n10, h110]
      show (L - (p + 9)) * (K + 2) + (k₁ + k₂) + 2 ≤ (L - p) * (K + 2)
      rw [hLp, Nat.add_mul]
      omega
  -- the kind of the piece
  rcases hok.2.2.2.2.1 with hk0 | hk1
  · -- kind 0
    obtain ⟨c₂, k₂, e₂, hk₂, hB₂, f₂⟩ := auto pieceK0_exec c₁ e₁.wb_right E₁ _ _
      _ _
      _ hok.1 hok.2.1 hok.2.2.1
      hok.2.2.2.1 (hok.2.2.2.2.2.1 hk0) (by
        rcases hends.1 with h' | h'
        · rw [h']; exact X.hsin
        omega) (by
        rcases hends.2 with h' | h'
        · rw [h']; exact X.hein
        omega) (fun hzp => X.hz (by
        rw [arcSet_pieces X.arc (key_range X.hsP X.hs1) (key_range X.heP X.he1) fun q hq => pcOK_keys (X.ok q hq)]; exact Set.mem_biUnion hpcm hzp)) hB₁ X.hnW
    exact auto finish c₂ _ (auto .ifLtN_true) _ e₂.wb_right (E₁.frame f₂ Bk0_env)
      (frame_of_frameB f₂ (fun r hr => ⟨oracleBands_mem r (by grind [Bk0_ob]),
        (Bk0_ob r hr).2⟩) _) fun r hr _ => f₂.1 r (Bk0_loop r hr)
  · -- kind 1
    obtain ⟨g, b, hg1, hgΛ, hb, hE, hpw, hx0, hbn, hgran, hs0, he0, h6, hee, hem, hdir, hWk⟩ :=
      hok.2.2.2.2.2.2 hk1
    obtain ⟨hen, hAt, hCα, hgg, hMpw⟩ := kind1_query hok hk1 X.hR (show ∀ a, a < A₀ → c₁.nmem a = m₀ a by grind)
    have hw1 : 1 ≤ pc.pw := by grind
    have hnW := X.hnW
    obtain ⟨c₂, k₂, e₂, hk₂, hB₂, F₂, keep₂, E₂⟩ := auto pieceK1_exec X.hV c₁ e₁.wb_right E₁
      _ hB₁ (x0 := pc.x0)
      _ _ _ _ _
      _ hw1 _ h6 _ hdir hAt hCα
      Og₁.qk (fun h0 => Og₁.q0 h0 _ fun x hx => auto block_inC) Og₁.q1 X.hQs (query_cost_le hgg (show c₁.nmem (c₁.nmem (c₁.nmem (pc.entry + 2)) + 2)
        ≤ γ by rw [hMpw]; exact auto kind1_pw_le_γ X.arc X.hsP X.heP X.hs1 X.he1 X.hwt))
    have hset : pcSetOf C P.sheared pc =
        C.model.arcSet pc.s.edge ((pc.s.edge + pc.pw : ℕ) : ℝ) := by
      unfold pcSetOf
      rw [show pc.s = ⟨pc.s.edge, 0⟩ by rw [← hs0], show pc.e = ⟨pc.e.edge, 0⟩ by rw [← he0],
        key_hgt0, key_hgt0, hee, hpw]
    exact auto finish c₂ _ (auto .ifLtN_false) _ e₂.wb_right E₂ (auto F₂.mono (subset_refl _))
      fun r hr ha => keep₂ r (by unfold LoopR ALLOC at hr; unfold ALLOC at ha; omega)
        (by unfold LoopR ALLOC at hr; omega) (Wk1_loop r hr)

/-! ## The loop -/

theorem Blpi_env (r : ℕ) (h : envR r) : Blpi r = false := by
  grind

/-- **The loop over the pieces**: the best first hit on all of them. -/
theorem shLoop_exec
    (X : LpCtx O P W C z m₀ h γ A₀ s e ps)
    (hK : O.κ * (rpowCeil (cutGran γ * (γ + 1) ^ 2) (1 / 3) + 1) + 600500 ≤ K)
    (c : Config) (hw : WordsBounded W c) (E : ShEnv P W H C z σ c) (Og : OrgOK P C z σ c)
    (h08 : dirOf (c.nreg 140008) = σ) (h100 : c.nreg 140100 = A₀ + 1 + 9 * ps.length)
    (h101 : c.nreg 140101 = A₀) (hrec : Rec9 c.nmem A₀ ps)
    (hm0 : sameBelow A₀ c.nmem m₀) (hEA : A₀ + 1 + 9 * ps.length ≤ c.nreg ALLOC)
    (hbud : c.nreg ALLOC + 9 * ps.length * (K + 2) ≤ W) :
    ∃ c' k, Exec P W (shLoop O.query) c c' k ∧ k ≤ 9 * ps.length * (K + 2) + 20 ∧
      CandAt P C c' 140210 (psSet C P.sheared ps) z σ ∧ Frame oracleBands c c' k ∧
      ShEnv P W H C z σ c' := by
  have hD := E.hD
  have hwf := E.hwf
  have hnW := X.hnW
  obtain ⟨c₁, k₁, e₁, hk₁, v34, v10, v210, f₁⟩ := auto lpInit_exec (P := P) c hw E.k1 rfl
    hD.2.2.2.1 h101 (by have := hwf.1; omega)
  have E₁ := E.frame f₁ Blpi_env
  have k₁' := f₁.1
  have_hA₁
  have F₁ : Frame oracleBands c c₁ k₁ := frame_of_frameB f₁ ((by grind)) k₁
  have I₁ : LpI P W H C z σ m₀ A₀ ps c K c₁ := by
    refine ⟨e₁.wb_right, E₁, Og.keep fun r a b => k₁' r (by simp only [Blpi,
      Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]; omega),
      by grind, v34, by grind,
      by grind, by grind,
      by omega, FrameNK.step (FrameNK.refl c) F₁, ?_, 0, Nat.zero_le _,
      by omega, ?_⟩
    · rw [hA₁, v10, show A₀ + 1 + 9 * ps.length - (A₀ + 1) = 9 * ps.length by omega]
      omega
    · rw [List.take_zero, psSet_nil]
      grind [CandAt, NoHit]
  obtain ⟨c₂, k₂, e₂, I₂, hx₂, hk₂, hψ⟩ := whileLtN_potential_lb' (LpI P W H C z σ m₀ A₀ ps c K)
    (fun c' => (A₀ + 1 + 9 * ps.length - c'.nreg 140110) * (K + 2)) (fun c' => c'.nreg ALLOC)
    (fun _ hI => hI.1) (lpBody_exec X hK) I₁
  obtain ⟨-, E₂, -, -, -, h100₂, -, -, -, fr₂, -, j, hj, h110, hB⟩ := I₂
  have hjq : j = ps.length := by omega
  rw [hjq, List.take_length] at hB
  have ex : Exec P W (shLoop O.query) c c₂ (k₁ + k₂) := by exact .seq e₁ e₂
  refine ⟨c₂, _, ex, ?_, hB, fr₂.frame ?_, E₂⟩
  · rw [v10, show A₀ + 1 + 9 * ps.length - (A₀ + 1) = 9 * ps.length by omega] at hk₂
    omega
  omega
