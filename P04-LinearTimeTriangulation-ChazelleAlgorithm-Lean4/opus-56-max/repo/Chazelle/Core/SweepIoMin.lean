module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoGather

/-!
# The sweep RAM (WP-D), answers: the candidate accumulator

Every answer is the earliest of a few candidate points on the query ray (`Sweep` candidate
principle, `SweepIoAns.whole_firstHit_of_mem`).  The accumulator at a register block `A`
(`A … A + 12`) keeps the earliest candidate offered so far: a flag (`A`), its walk position
(`A + 1`, `A + 2`) in the chain model with tag `A + 3` (`Mod tag`), and its abscissa record
(`A + 4 … A + 7`).  `offer` computes the abscissa record of a new candidate (`absKey`, into
`A + 8 … A + 11`) and keeps the earlier one along the ray (`absCmp`, bit in `A + 12`).

`AccOK … L c`: the flag is `1` iff some candidate was offered (`L` the set of their ray
parameters), and then the kept candidate has the least parameter.
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt Programs SweepRam SweepPrim
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft sideInArc)

@[expose] public section

variable {A e h t r d dsc dR n nR o : ℕ} {Mod : ℕ → Chain} {R₀ σ τ : ℝ} {z : Point} {L : Set ℝ}
  {x : WPos}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- **The accumulator state**: `L` is the set of the ray parameters of the offered candidates. -/
def AccOK (P : Polygon) (A : ℕ) (Mod : ℕ → Chain) (R₀ : ℝ) (z : Point) (σ : ℝ) (L : Set ℝ)
    (c : Config) : Prop :=
  c.nreg A ≤ 1 ∧ (c.nreg A = 0 → L = ∅) ∧
    (c.nreg A = 1 → ∃ τ ∈ L, (∀ τ' ∈ L, τ ≤ τ') ∧ c.nreg (A + 3) ≤ 2 ∧
      (Mod (c.nreg (A + 3))).model.ProperPos P.sheared P.n ⟨c.nreg (A + 1), c.nreg (A + 2)⟩ ∧
      c.nreg (A + 1) < (Mod (c.nreg (A + 3))).model.W.n ∧
      (Mod (c.nreg (A + 3))).model.pos P.sheared ⟨c.nreg (A + 1), c.nreg (A + 2)⟩ =
        rayPt z σ τ ∧
      AbsRec P c (A + 4) (rayPt z σ τ).1 R₀)

/-- Take the candidate: copy its position, tag and record, set the flag. -/
def takeL (A e h t : ℕ) : List Instr :=
  [.copyN (A + 1) e, .copyN (A + 2) h, .copyN (A + 3) t, .copyN (A + 4) (A + 8),
    .copyN (A + 5) (A + 9), .copyN (A + 6) (A + 10), .copyN (A + 7) (A + 11), .constN A 1]

/-- **Offer the candidate** at the position `(e, h)` of the chain model of the descriptor `dsc`
(tag register `t`), for the direction code in `dR`. -/
def offer (A dsc e h t dR : ℕ) : Stmt :=
  callAbs dsc e h (A + 8) ;;
    .ifLtN A K1 (block (takeL A e h t))
      (.ifLtN dR K1
        (callAbsCmp (A + 4) (A + 8) (A + 12) ;; .ifLtN K0 (A + 12) (block (takeL A e h t)) .skip)
        (.ifLtN K1 dR
          (callAbsCmp (A + 4) (A + 8) (A + 12) ;; .ifLtN K0 (A + 12) (block (takeL A e h t)) .skip)
          (callAbsCmp (A + 8) (A + 4) (A + 12) ;; .ifLtN K0 (A + 12) (block (takeL A e h t)) .skip)))

/-- The cost of an offer. -/
def offerK : ℕ := 17000

attribute [grind =] offerK

/-- The empty accumulator. -/
theorem accOK_init (A : ℕ) (Mod : ℕ → Chain) (R₀ : ℝ) (z : Point) (σ : ℝ) {c : Config}
    (h : c.nreg A = 0) : AccOK P A Mod R₀ z σ ∅ c :=
  ⟨by omega, fun _ => rfl, by omega⟩

/-- The register effect of `takeL`. -/
theorem takeL_val (m f : ℕ → ℕ) (_he : e < A ∨ A + 12 < e) (hh : h < A ∨ A + 12 < h)
    (ht : t < A ∨ A + 12 < t) :
    regB m (takeL A e h t) f A = 1 ∧ regB m (takeL A e h t) f (A + 1) = f e ∧
    regB m (takeL A e h t) f (A + 2) = f h ∧ regB m (takeL A e h t) f (A + 3) = f t ∧
    regB m (takeL A e h t) f (A + 4) = f (A + 8) ∧ regB m (takeL A e h t) f (A + 5) = f (A + 9) ∧
    regB m (takeL A e h t) f (A + 6) = f (A + 10) ∧ regB m (takeL A e h t) f (A + 7) = f (A + 11) ∧
    (∀ q, (q < A ∨ A + 7 < q) → regB m (takeL A e h t) f q = f q) := by
  simp only [takeL, regB, regI, upd]
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by grind⟩ <;> grind

/-- **Taking a candidate** that precedes every offered one. -/
theorem take_irs
    (hI : IInv W c₀ c) (hW1 : 1 ≤ W) (hA : 240700 ≤ A ∧ A + 12 < 250000)
    (hout : (e < A ∨ A + 12 < e) ∧ (h < A ∨ A + 12 < h) ∧ (t < A ∨ A + 12 < t))
    (hmin : ∀ τ' ∈ L, τ ≤ τ') (htag : c.nreg t ≤ 2)
    (he : c.nreg e < (Mod (c.nreg t)).model.W.n)
    (hpp : (Mod (c.nreg t)).model.ProperPos P.sheared P.n ⟨c.nreg e, c.nreg h⟩)
    (hpos : (Mod (c.nreg t)).model.pos P.sheared ⟨c.nreg e, c.nreg h⟩ = rayPt z σ τ)
    (hrec : AbsRec P c (A + 8) (rayPt z σ τ).1 R₀) :
    IRS P W c₀ (block (takeL A e h t)) c 8 (fun c' =>
      AccOK P A Mod R₀ z σ (insert τ L) c' ∧ (agreesOn r c' c, (r < A ∨ A + 7 < r)) ∧
      c'.nmem = c.nmem) := by
  refine (IRS.block _ hI (by
      simp only [takeL, okB, okI]
      grind)).mono (by simp [takeL]) ?_
  rintro c' rfl
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, vo⟩ := takeL_val c.nmem c.nreg hout.1 hout.2.1 hout.2.2
  unfold AccOK
  simp only
  refine ⟨⟨by omega, by omega, fun _ => ⟨τ, Set.mem_insert _ _,
    fun τ' hτ' => ?_, by omega, by grind,
    by grind, by grind, ?_⟩⟩, vo, trivial⟩
  · rcases hτ' with rfl | hτ'
    · exact le_rfl
    · exact hmin τ' hτ'
  · refine absRec_transport hrec ?_ ?_ ?_ ?_
    all_goals omega

/-- An abscissa record determines its abscissa. -/
theorem absRec_val {x x' R : ℝ} (h : AbsRec P c r x R) (h' : AbsRec P c r x' R) :
    x = x' := by
  obtain ⟨-, h⟩ := h
  obtain ⟨-, h'⟩ := h'
  rcases h with ⟨k, hx⟩ | ⟨k, hx⟩ | ⟨k, -, s, hs, -, he⟩ <;>
    rcases h' with ⟨k', hx'⟩ | ⟨k', hx'⟩ | ⟨k', -, s', hs', -, he'⟩ <;>
    first | omega | (rw [hx, hx']) | skip
  rw [← he, ← he', SignK.symPtIn_unique hs hs']

theorem dirOf_eq_one (h : d = 1) : dirOf d = 1 := by grind [dirOf]
theorem dirOf_eq_neg (h : d ≠ 1) : dirOf d = -1 := by grind [dirOf]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **An offer**: the accumulator keeps the earliest candidate. -/
theorem offer_irs
    (hI : IInv W c₀ c) (hK : Consts c₀) (hG : P.GoodEnv) (hW3 : P.n + 3 ≤ W)
    (hA : 240700 ≤ A ∧ A + 12 < 250000)
    (hregs : 240000 ≤ dsc ∧ dsc < 250000 ∧ 240000 ≤ e ∧ e < 250000 ∧ 240000 ≤ h ∧
      h < 250000 ∧ 240000 ≤ t ∧ t < 250000 ∧ 240000 ≤ dR ∧ dR < 250000)
    (hout : (dsc < A ∨ A + 12 < dsc) ∧ (e < A ∨ A + 12 < e) ∧ (h < A ∨ A + 12 < h) ∧
      (t < A ∨ A + 12 < t) ∧ (dR < A ∨ A + 12 < dR))
    (hacc : AccOK P A Mod R₀ z (dirOf (c.nreg dR)) L c)
    (htag : c.nreg t ≤ 2) (hctx : ChainCtx P W c dsc (Mod (c.nreg t)))
    (hR : (Mod (c.nreg t)).radius = R₀)
    (he : c.nreg e < (Mod (c.nreg t)).model.W.n)
    (hpp : (Mod (c.nreg t)).model.ProperPos P.sheared P.n ⟨c.nreg e, c.nreg h⟩)
    (hpos : (Mod (c.nreg t)).model.pos P.sheared ⟨c.nreg e, c.nreg h⟩ =
      rayPt z (dirOf (c.nreg dR)) τ)
    (hy : |z.2| < R₀) (hroom : c.nreg ALLOC + offerK ≤ W) :
    IRS P W c₀ (offer A dsc e h t dR) c offerK (fun c' =>
      AccOK P A Mod R₀ z (dirOf (c.nreg dR)) (insert τ L) c' ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → (r < A ∨ A + 12 < r) → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  have_hW1
  set σ := dirOf (c.nreg dR) with hσ
  refine IRS.mono (K := 16707 + (17000 - 16707)) (IRS.seq (auto callAbs_irs) ?_) (by grind) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' ⟨hrec₁, k1, hal₁, hm₁⟩
  rw [hpos, hR] at hrec₁
  have k1' : agreesOn r c₁ c, bandOf r ∉ oracleBands → (r < A + 8 ∨ A + 11 < r) → r ≠ ALLOC := by omega
  have nob : ∀ r, 240000 ≤ r → r < 250000 → bandOf r ∉ oracleBands := fun r h1 h2 =>
    not_oracle_sw h1 h2
  have keep : agreesOn r c₁ c, 240000 ≤ r → r < 250000 → (r < A + 8 ∨ A + 11 < r) := by grind
  have e1 := auto keep e hregs.2.2.1 hregs.2.2.2.1
  have h1 := auto keep h hregs.2.2.2.2.1 hregs.2.2.2.2.2.1
  have t1 := auto keep t hregs.2.2.2.2.2.2.1 hregs.2.2.2.2.2.2.2.1
  have d1 := auto keep dR hregs.2.2.2.2.2.2.2.2.1 hregs.2.2.2.2.2.2.2.2.2
  have a1 : ∀ j, j ≤ 7 → c₁.nreg (A + j) = c.nreg (A + j) := fun j hj =>
    auto keep
  have a0 : c₁.nreg A = c.nreg A := by grind
  have k1₁ := (hK.fix hI₁).2.1
  have fin_take : ∀ c' : Config, (agreesOn r c' c₁, (r < A ∨ A + 7 < r)) →
      (agreesOn r c' c, bandOf r ∉ oracleBands → (r < A ∨ A + 12 < r) → r ≠ ALLOC) := fun c' hk r hr1 hr2 hr3 => by
    grind
  by_cases hf : c₁.nreg A < c₁.nreg K1
  · -- the accumulator is empty: take
    have hL := auto hacc.2.1
    refine (IRS.ifT hf (take_irs (L := L) (Mod := Mod) hI₁ hW1 hA (by omega)
      (by grind) (by rwa [t1]) (by grind)
      (by grind) (by grind) hrec₁)).mono (by omega) ?_
    rintro c' ⟨hacc', hk, hm⟩
    have hAc : c'.nreg ALLOC = c₁.nreg ALLOC := by grind
    refine ⟨hacc', fin_take c' hk, by omega, by grind⟩
  · -- compare with the kept candidate
    have hf1 : c.nreg A = 1 := by
      have := hacc.1; omega
    obtain ⟨τa, hτa, hmin, htagA, hppA, heA, hposA, hrecA⟩ := hacc.2.2 hf1
    have hrecA₁ : AbsRec P c₁ (A + 4) (rayPt z σ τa).1 R₀ :=
      auto absRec_transport
    -- the comparison step for either order
    have cmp : ∀ (a b : ℕ), (a = A + 4 ∧ b = A + 8 ∨ a = A + 8 ∧ b = A + 4) →
        (∀ x₁ x₂ : ℝ, AbsRec P c₁ a x₁ R₀ → AbsRec P c₁ b x₂ R₀ → (x₁ < x₂ ↔ τ < τa)) →
        IRS P W c₀ (callAbsCmp a b (A + 12) ;;
          .ifLtN K0 (A + 12) (block (takeL A e h t)) .skip) c₁ (269 + 10)
          (fun c' => AccOK P A Mod R₀ z σ (insert τ L) c' ∧
            (agreesOn r c' c, bandOf r ∉ oracleBands → (r < A ∨ A + 12 < r) → r ≠ ALLOC) ∧
            c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
      intro a b hab hiff
      have hxa : AbsRec P c₁ a (if a = A + 4 then (rayPt z σ τa).1 else (rayPt z σ τ).1) R₀ := by
        rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩
        all_goals grind
      have hxb : AbsRec P c₁ b (if b = A + 4 then (rayPt z σ τa).1 else (rayPt z σ τ).1) R₀ := by
        rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩
        all_goals grind
      refine IRS.seq (auto callAbsCmp_irs) ?_
      rintro c₂ hI₂ hA₂ hA₂' ⟨hbit, k2, hal₂, hm₂⟩
      have hb' := (auto hiff)
      have keep2 : agreesOn r c₂ c₁, 240000 ≤ r → r < 250000 → r ≠ A + 12 :=
        by grind
      have k0₂ := (hK.fix hI₂).1
      by_cases hc : c₂.nreg K0 < c₂.nreg (A + 12)
      · -- take
        rw [k0₂] at hc
        have hlt := hb'.1 (hbit.2.1 (by have := hbit.1; omega))
        refine (IRS.ifT (by omega) (take_irs (L := L) (τ := τ) (Mod := Mod) hI₂ hW1 hA
          ⟨hout.2.1, hout.2.2.1, hout.2.2.2.1⟩ ((by grind))
          (by rw [auto keep2 t, t1]; omega)
          (by rw [auto keep2 t, auto keep2 e,
            t1, e1]; omega)
          (by rw [auto keep2 t, auto keep2 e,
            auto keep2 h, t1, e1, h1]; omega)
          (by rwd [keep2, keep2,
            keep2, t1, e1, h1, hpos])
          (auto absRec_transport hrec₁ ((by grind)))))
          |>.mono (by omega) ?_
        rintro c' ⟨hacc', hk, hm⟩
        refine ⟨hacc', fun r hr1 hr2 hr3 => ?_, ?_, fun a ha => ?_⟩
        · grind
        all_goals grind
      · -- keep
        rw [k0₂] at hc
        have hge : ¬ τ < τa := fun h' => by
          have := (hbit.2.2 (hb'.2 h')); omega
        refine (IRS.ifF (by omega) (IRS.skip (K := 8) hI₂ ?_)).mono (by omega)
          fun _ h => h
        refine ⟨⟨?_, fun h0 => ?_, fun _ => ⟨τa, Set.mem_insert_of_mem _ hτa, fun τ' hτ' => ?_, ?_⟩⟩,
          fun r hr1 hr2 hr3 => ?_, hal₁.trans hal₂, fun a ha => by rwd [hm₂]; exact hm₁ a ha⟩
        · rw [auto keep2 A, a0]; exact hacc.1
        · rw [auto keep2 A, a0, hf1] at h0; omega
        · rcases hτ' with rfl | hτ'
          · exact not_lt.1 hge
          · exact hmin τ' hτ'
        · rw [show c₂.nreg (A + 1) = c.nreg (A + 1) by
              rwd [keep2]; exact auto a1 1, show c₂.nreg (A + 2) = c.nreg (A + 2) by
              rwd [keep2]; exact auto a1 2, show c₂.nreg (A + 3) = c.nreg (A + 3) by
              rwd [keep2]; exact auto a1 3]
          refine ⟨htagA, hppA, heA, hposA, absRec_transport hrecA ?_ ?_ ?_ ?_⟩
          · rwd [keep2]; exact auto a1 4
          · rwd [keep2, show A + 4 + 1 = A + 5 by omega]
            exact auto a1 5
          · rwd [keep2, show A + 4 + 2 = A + 6 by omega]
            exact auto a1 6
          · rwd [keep2, show A + 4 + 3 = A + 7 by omega]
            exact auto a1 7
        · rwd [k2]; exact auto k1' r
    -- the direction
    have hfneg : σ = -1 → ∀ x₁ x₂ : ℝ, AbsRec P c₁ (A + 4) x₁ R₀ → AbsRec P c₁ (A + 8) x₂ R₀ →
        (x₁ < x₂ ↔ τ < τa) := by
      intro hs x₁ x₂ h₁ h₂
      rw [absRec_val h₁ hrecA₁, absRec_val h₂ hrec₁, Chazelle.Visibility.rayPt_fst, Chazelle.Visibility.rayPt_fst, hs]; constructor <;> intro h <;> linarith
    have hfpos : σ = 1 → ∀ x₁ x₂ : ℝ, AbsRec P c₁ (A + 8) x₁ R₀ → AbsRec P c₁ (A + 4) x₂ R₀ →
        (x₁ < x₂ ↔ τ < τa) := by
      intro hs x₁ x₂ h₁ h₂
      rw [absRec_val h₁ hrec₁, absRec_val h₂ hrecA₁, Chazelle.Visibility.rayPt_fst, Chazelle.Visibility.rayPt_fst, hs]; constructor <;> intro h <;> linarith
    refine (IRS.ifF hf ?_).mono (K := 269 + 10 + 4 + 2) (by omega) fun _ h => h
    by_cases hd0 : c₁.nreg dR < c₁.nreg K1
    · exact auto (IRS.ifT hd0 (cmp _ _ (Or.inl ⟨rfl, rfl⟩) (hfneg (by apply dirOf_eq_neg; omega)))).mono _ fun _ h => h
    · refine (IRS.ifF hd0 ?_).mono (K := 269 + 10 + 4) (by omega) fun _ h => h
      by_cases hd1 : c₁.nreg K1 < c₁.nreg dR
      · exact IRS.ifT hd1 (cmp _ _ (Or.inl ⟨rfl, rfl⟩) (hfneg (by apply dirOf_eq_neg; omega)))
      · exact IRS.ifF hd1 (cmp _ _ (Or.inr ⟨rfl, rfl⟩) (hfpos (by apply dirOf_eq_one; omega)))

/-! ## Filtered offers -/

/-- A point of the chain or of the boundary of its box. -/
def _root_.Chazelle.Chain.OnCB (C : Chain) (x : Point) : Prop :=
  x ∈ C.set ∨ |x.1| = C.radius ∨ |x.2| = C.radius

section
variable (C : Chain) (Q : Polygon)

/-- **A walk position off the open slit** is a point of the chain or of the box boundary. -/
theorem walk_pos_good
    (he : x.edge < C.model.W.n) (hp : C.model.ProperPos Q n x) (h5 : x.edge ≠ 5)
    (hs : x.edge = 2 * C.m + 6 → C.model.param Q x = 0) :
    C.OnCB (C.model.pos Q x) := by
  have_hn_2
  have_hpos
  set t := C.model.param Q x
  have hR := C.radius_pos
  obtain ⟨b0, b1, b2, b3, b4, -⟩ := C.sidePt_box C.sideBeta t
  rcases (by omega : x.edge = 0 ∨ x.edge = 1 ∨ x.edge = 2 ∨ x.edge = 3 ∨ x.edge = 4 ∨
    6 ≤ x.edge) with h | h | h | h | h | h
  · grind [Chain.OnCB]
  · grind [Chain.OnCB]
  · grind [Chain.OnCB]
  · grind [Chain.OnCB]
  · grind [Chain.OnCB]
  · left
    rw [hpos, show x.edge = (x.edge - 6) + 6 by omega]
    exact auto C.sideWalk_tour_pt_mem C.sideBeta _ _ hp.1 hp.2.1

/-- **A filtered offer**: the position `(e, h)` is normalised in place (bits at `o`); positions on
the slit edge `5` and on the slit edge `2m + 6` with a positive parameter are dropped (they are
above the top of the chain); the others are offered.  `nR` holds the walk length `2m + 7`. -/
def offerF (A dsc e h t dR nR o : ℕ) : Stmt :=
  normS dsc e h o ;;
    .ifLtN e K5 (offer A dsc e h t dR)
      (.ifLtN K5 e
        (.instr (.addN o e K1) ;;
          .ifLtN o nR (offer A dsc e h t dR)
            (.ifLtN nR o (offer A dsc e h t dR)
              (.ifLtN K0 h .skip (offer A dsc e h t dR))))
        .skip)

/-- The cost of a filtered offer. -/
def offerFK : ℕ := 11015 + offerK + 20

attribute [grind =] offerFK

/-- Points of the slit edges with a positive parameter are above the top. -/
theorem slit_above
    (hp : C.model.ProperPos Q n x)
    (h : x.edge = 5 ∨ (x.edge = 2 * C.m + 6 ∧ 0 < C.model.param Q x)) :
    C.top.2 < (C.model.pos Q x).2 := by
  have_hpos
  set t := C.model.param Q x
  have hT := C.top_snd_lt_radius
  obtain ⟨-, -, -, -, -, b5, b6⟩ := C.sidePt_box C.sideBeta t
  rcases h with h | ⟨h, ht⟩
  · rw [hpos, h, b5]; simp only
    have : 0 < (1 - t) * (C.radius - C.top.2) := mul_pos (by linarith [hp.2.1]) (by linarith)
    nlinarith
  · rw [hpos, h, b6]; simp only
    have : 0 < t * (C.radius - C.top.2) := mul_pos ht (by linarith)
    linarith

end

set_option hygiene false

local macro "obtain_τa" : tactic => `(tactic| (
    obtain ⟨τa, hτa, hmin, htagA, hppA, heA, hposA, hrecA⟩ := auto f3))

local macro "rintro_c_7" : tactic => `(tactic| (
    rintro c' ⟨hL', hk', ha', hm'⟩
    exact ⟨hL', auto finish c'⟩))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **A filtered offer.** -/
theorem offerF_irs
    (hI : IInv W c₀ c) (hK : Consts c₀) (hG : P.GoodEnv) (hW3 : P.n + 3 ≤ W)
    (hA : 240700 ≤ A ∧ A + 12 < 250000)
    (hregs : 240000 ≤ dsc ∧ dsc < 250000 ∧ 240700 ≤ e ∧ e < 250000 ∧ 240700 ≤ h ∧
      h < 250000 ∧ 240000 ≤ t ∧ t < 250000 ∧ 240000 ≤ dR ∧ dR < 250000 ∧ 240000 ≤ nR ∧
      nR < 250000 ∧ 240700 ≤ o ∧ o + 1 < 250000)
    (hdist : e ≠ h ∧ o ≠ e ∧ o ≠ h ∧ o + 1 ≠ e ∧ o + 1 ≠ h ∧ o ≠ t ∧ o ≠ dR ∧ o ≠ nR ∧
      h ≠ t ∧ h ≠ dR ∧ h ≠ nR ∧ o ≠ dsc ∧ h ≠ dsc ∧ o + 1 ≠ t ∧ o + 1 ≠ dR ∧ o + 1 ≠ nR ∧
      o + 1 ≠ dsc)
    (hout : (dsc < A ∨ A + 12 < dsc) ∧ (e < A ∨ A + 12 < e) ∧ (h < A ∨ A + 12 < h) ∧
      (t < A ∨ A + 12 < t) ∧ (dR < A ∨ A + 12 < dR) ∧ (o + 1 < A ∨ A + 12 < o))
    (hacc : AccOK P A Mod R₀ z (dirOf (c.nreg dR)) L c)
    (htag : c.nreg t ≤ 2) (hctx : ChainCtx P W c dsc (Mod (c.nreg t)))
    (hR : (Mod (c.nreg t)).radius = R₀) (hn : c.nreg nR = 2 * (Mod (c.nreg t)).m + 7)
    (he : c.nreg e < (Mod (c.nreg t)).model.W.n)
    (hpp : (Mod (c.nreg t)).model.ProperPos P.sheared P.n ⟨c.nreg e, c.nreg h⟩)
    (hpos : (Mod (c.nreg t)).model.pos P.sheared ⟨c.nreg e, c.nreg h⟩ =
      rayPt z (dirOf (c.nreg dR)) τ)
    (hy : |z.2| < R₀) (hroom : c.nreg ALLOC + offerFK ≤ W) :
    IRS P W c₀ (offerF A dsc e h t dR nR o) c offerFK (fun c' =>
      (∃ L', AccOK P A Mod R₀ z (dirOf (c.nreg dR)) L' c' ∧
        (L' = L ∨ (L' = insert τ L ∧ (Mod (c.nreg t)).OnCB (rayPt z (dirOf (c.nreg dR)) τ))) ∧
        (z.2 ≤ (Mod (c.nreg t)).top.2 → L' = insert τ L)) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → (r < A ∨ A + 12 < r) → r ≠ h → r ≠ o → r ≠ o + 1 →
        r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  set σ := dirOf (c.nreg dR) with hσ
  set C := Mod (c.nreg t) with hCdef
  have nob : ∀ r, 240000 ≤ r → r < 250000 → bandOf r ∉ oracleBands := fun r h1 h2 =>
    not_oracle_sw h1 h2
  -- normalise
  refine IRS.seq (K₂ := offerK + 20) (auto normS_exact (normS_irs
    hI (hK.fix hI) hctx (by omega)
    (by grind) he hpp
    (by grind) (by grind))) ?_ |>.mono (by grind) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' ⟨⟨n1e, n1h, k1, -⟩, hal1, hm1⟩
  have keep1 : agreesOn r c₁ c, 240000 ≤ r → r < 250000 → r ≠ h → r ≠ o → r ≠ o + 1 := by grind
  have t1 := keep1 t hregs.2.2.2.2.2.2.1 hregs.2.2.2.2.2.2.2.1 (Ne.symm hdist.2.2.2.2.2.2.2.2.1)
    (Ne.symm hdist.2.2.2.2.2.1) (Ne.symm hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have d1 := keep1 dR hregs.2.2.2.2.2.2.2.2.1 hregs.2.2.2.2.2.2.2.2.2.1
    (Ne.symm hdist.2.2.2.2.2.2.2.2.2.1) (Ne.symm hdist.2.2.2.2.2.2.1)
    (Ne.symm hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have a1 : ∀ j, j ≤ 12 → c₁.nreg (A + j) = c.nreg (A + j) := fun j hj =>
    auto keep1
  -- the normalised position
  set u : WPos := ⟨c.nreg e, c.nreg h⟩ with hu
  obtain ⟨hNP, hue, hup, -, hcase⟩ := Restore.normOf_facts hpp
  have hu1 : (⟨c₁.nreg e, c₁.nreg h⟩ : WPos) = C.model.normOf P.sheared u := by
    rw [n1e, n1h]; unfold nhgt
    rcases hn' : C.model.normOf P.sheared u with ⟨e', h'⟩
    grind
  have hpp1 : C.model.ProperPos P.sheared P.n ⟨c₁.nreg e, c₁.nreg h⟩ := by rw [hu1]; exact hNP.1
  have hpos1 : C.model.pos P.sheared ⟨c₁.nreg e, c₁.nreg h⟩ = rayPt z σ τ := by
    grind
  have he1 : c₁.nreg e < C.model.W.n := by omega
  have hacc1 : AccOK P A Mod R₀ z σ L c₁ := by
    obtain ⟨f1, f2, f3⟩ := hacc
    have a0 : c₁.nreg A = c.nreg A := by simpa using auto a1 0
    refine_h1
    obtain_τa
    rwd [a1, a1, a1]
    exact ⟨τa, hτa, hmin, htagA, hppA, heA, hposA, auto absRec_transport⟩
  have hctx1 := auto hctx.transport (keep1 dsc hregs.1 hregs.2.1 (Ne.symm hdist.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (Ne.symm hdist.2.2.2.2.2.2.2.2.2.2.2.1) (Ne.symm hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)) _ hal1.ge
  have hm : C.m = (Mod (c.nreg t)).m := rfl
  -- offering at a configuration with the same facts
  have doOffer : ∀ c₂ : Config, IInv W c₀ c₂ → c₂.nreg e = c₁.nreg e → c₂.nreg h = c₁.nreg h →
      c₂.nreg t = c.nreg t → c₂.nreg dR = c.nreg dR → c₂.nmem = c₁.nmem →
      c₂.nreg ALLOC = c₁.nreg ALLOC → (∀ j, j ≤ 12 → c₂.nreg (A + j) = c₁.nreg (A + j)) →
      ChainCtx P W c₂ dsc C → c₂.nreg ALLOC + offerK ≤ W →
      C.OnCB (rayPt z σ τ) →
      IRS P W c₀ (offer A dsc e h t dR) c₂ offerK (fun c' =>
        (∃ L', AccOK P A Mod R₀ z σ L' c' ∧
          (L' = L ∨ (L' = insert τ L ∧ C.OnCB (rayPt z σ τ))) ∧
          (z.2 ≤ C.top.2 → L' = insert τ L)) ∧
        (agreesOn r c' c₂, bandOf r ∉ oracleBands → (r < A ∨ A + 12 < r) → r ≠ ALLOC) ∧
        c₂.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c₂.nreg ALLOC) c'.nmem c₂.nmem) := by
    intro c₂ hI₂ e2 h2 t2 d2 m2 al2 a2 hctx2 hroom2 hgood
    refine (auto offer_irs (L := L) (τ := τ) hI₂ hK hG hW3 hA
      _
      ⟨hout.1, hout.2.1, hout.2.2.1, hout.2.2.2.1, hout.2.2.2.2.1⟩ (by
        obtain ⟨f1, f2, f3⟩ := hacc1
        have a0 : c₂.nreg A = c₁.nreg A := by simpa using auto a2 0
        rw [d2]
        refine_h1
        obtain_τa
        rwd [a2, a2, a2]
        exact ⟨τa, hτa, hmin, htagA, hppA, heA, hposA, auto absRec_transport⟩)).mono
      le_rfl ?_
    grind
  have k5 := (hK.fix hI₁).2.2.2.2.1
  have k1₁ := (hK.fix hI₁).2.1
  have hnW := hctx.2.2.2.2.2
  have hn' : C.model.W.n = 2 * C.m + 7 := C.sideWalk_n _
  have hz2 : (rayPt z σ τ).2 = z.2 := rfl
  -- dropping a point above the top
  have drop : ∀ c₂ : Config, IInv W c₀ c₂ → c.nreg ALLOC ≤ c₂.nreg ALLOC →
      (sameBelow (c.nreg ALLOC) c₂.nmem c.nmem) →
      (agreesOn r c₂ c, bandOf r ∉ oracleBands → (r < A ∨ A + 12 < r) → r ≠ h → r ≠ o → r ≠ o + 1 →
        r ≠ ALLOC) →
      (∀ j, j ≤ 12 → c₂.nreg (A + j) = c₁.nreg (A + j)) →
      C.top.2 < z.2 → ∀ K, IRS P W c₀ .skip c₂ K (fun c' =>
        (∃ L', AccOK P A Mod R₀ z σ L' c' ∧
          (L' = L ∨ (L' = insert τ L ∧ C.OnCB (rayPt z σ τ))) ∧ (z.2 ≤ C.top.2 → L' = insert τ L)) ∧
        (agreesOn r c' c, bandOf r ∉ oracleBands → (r < A ∨ A + 12 < r) → r ≠ h → r ≠ o → r ≠ o + 1 →
          r ≠ ALLOC) ∧
        c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
    intro c₂ hI₂ hal hmm hk a2 habove K
    refine IRS.skip hI₂ ⟨⟨L, ?_, Or.inl rfl, by grind⟩, hk, hal, hmm⟩
    obtain ⟨f1, f2, f3⟩ := hacc1
    have a0 : c₂.nreg A = c₁.nreg A := by simpa using auto a2 0
    refine_h1
    obtain_τa
    rwd [a2, a2, a2]
    exact ⟨τa, hτa, hmin, htagA, hppA, heA, hposA, auto absRec_transport hrecA (auto a2 4)⟩
  -- the frame of `c₁`
  have fr1 : agreesOn r c₁ c, bandOf r ∉ oracleBands → (r < A ∨ A + 12 < r) → r ≠ h → r ≠ o → r ≠ o + 1 →
      r ≠ ALLOC := by grind
  have hm1' : sameBelow (c.nreg ALLOC) c₁.nmem c.nmem := by grind
  -- finishing an offer
  by_cases hlt5 : c₁.nreg e < c₁.nreg K5
  · -- a box edge below `5`
    rw [k5] at hlt5
    refine (IRS.ifT (by omega) ((doOffer c₁ hI₁ rfl rfl t1 d1 rfl rfl (by omega)
      hctx1 (by grind) ?_).mono le_rfl ?_)).mono
      (by omega) fun _ h => h
    · rw [← hpos1]
      exact auto walk_pos_good C P.sheared
    · rintro c' ⟨hL', hk', ha', hm'⟩
      exact ⟨hL', (fun c₂ c' h2 a2 m2 h' a' m' => ⟨by grind, a2.trans a', fun a ha => (auto m' a).trans (m2 a ha)⟩) c₁ c' fr1 hal1.ge hm1' hk' ha' hm'⟩
  · refine IRS.ifF hlt5 ?_ |>.mono (K := offerK + 18) (by omega) fun _ h => h
    by_cases hgt5 : c₁.nreg K5 < c₁.nreg e
    · rw [k5] at hgt5
      refine IRS.ifT (by omega) ?_ |>.mono (K := offerK + 16) (by omega) fun _ h => h
      refine IRS.seq (IRS.reg hI₁ (auto iscr_sw hregs.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (auto Exec.addN hI₁.hw o e K1)) ?_ |>.mono (K := 1 + (offerK + 8)) (by omega) fun _ h => h
      rintro c₂ hI₂ hA₂ hA₂' rfl
      have u : ∀ r, r ≠ o → (upd c₁.nreg o (c₁.nreg e + c₁.nreg K1)) r = c₁.nreg r := fun r hr =>
        auto upd_other
      have e2 := u e (Ne.symm hdist.2.1)
      have h2 := u h (Ne.symm hdist.2.2.1)
      have n2 := (u nR (Ne.symm hdist.2.2.2.2.2.2.2.1)).trans (keep1 nR hregs.2.2.2.2.2.2.2.2.2.2.1 hregs.2.2.2.2.2.2.2.2.2.2.2.1
          (Ne.symm hdist.2.2.2.2.2.2.2.2.2.2.1) (Ne.symm hdist.2.2.2.2.2.2.2.1)
          (Ne.symm hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      have al2 := auto u ALLOC
      have fr2 : ∀ r, bandOf r ∉ oracleBands → (r < A ∨ A + 12 < r) → r ≠ h → r ≠ o →
          r ≠ o + 1 → r ≠ ALLOC → (upd c₁.nreg o (c₁.nreg e + c₁.nreg K1)) r = c.nreg r :=
        by grind
      have off2 : C.OnCB (rayPt z σ τ) → IRS P W c₀ (offer A dsc e h t dR)
          { c₁ with nreg := upd c₁.nreg o (c₁.nreg e + c₁.nreg K1) } offerK _ := fun hg =>
        doOffer _ hI₂ e2 h2 ((u t (Ne.symm hdist.2.2.2.2.2.1)).trans t1) ((u dR (Ne.symm hdist.2.2.2.2.2.2.1)).trans d1) rfl al2 (fun j hj => auto u) (auto hctx1.transport (u dsc (Ne.symm hdist.2.2.2.2.2.2.2.2.2.2.2.1)) _ al2.ge) (by
          show upd c₁.nreg o (c₁.nreg e + c₁.nreg K1) ALLOC + offerK ≤ W
          rw [al2, hal1]; unfold offerFK at hroom; omega) hg
      have alg : c.nreg ALLOC ≤ ({ c₁ with nreg := upd c₁.nreg o (c₁.nreg e + c₁.nreg K1) } :
          Config).nreg ALLOC := by
        omega
      have finish : ∀ c' : Config, (∀ r, bandOf r ∉ oracleBands → (r < A ∨ A + 12 < r) → r ≠ ALLOC →
          c'.nreg r = upd c₁.nreg o (c₁.nreg e + c₁.nreg K1) r) →
          upd c₁.nreg o (c₁.nreg e + c₁.nreg K1) ALLOC ≤ c'.nreg ALLOC →
          (sameBelow (upd c₁.nreg o (c₁.nreg e + c₁.nreg K1) ALLOC) c'.nmem c₁.nmem) →
          (agreesOn r c' c, bandOf r ∉ oracleBands → (r < A ∨ A + 12 < r) → r ≠ h → r ≠ o → r ≠ o + 1 →
            r ≠ ALLOC) ∧
          c.nreg ALLOC ≤ c'.nreg ALLOC ∧ (sameBelow (c.nreg ALLOC) c'.nmem c.nmem) :=
        fun c' h' a' m' => (fun c₂ c' h2 a2 m2 h' a' m' => ⟨by grind, a2.trans a', fun a ha => (auto m' a).trans (m2 a ha)⟩) { c₁ with nreg := upd c₁.nreg o (c₁.nreg e + c₁.nreg K1) } c' fr2
          alg hm1' h' a' m'
      by_cases hb1 : upd c₁.nreg o (c₁.nreg e + c₁.nreg K1) o < upd c₁.nreg o (c₁.nreg e + c₁.nreg K1) nR
      · rw [upd_same, n2, hn, k1₁] at hb1
        refine IRS.ifT (by simp only; rw [upd_same, n2, hn, k1₁]; omega)
          ((off2 ?_).mono le_rfl ?_) |>.mono (by omega) fun _ h => h
        · rw [← hpos1]
          exact auto walk_pos_good C P.sheared he1 hpp1 _
            fun h' => by grind
        · rintro_c_7
      · refine IRS.ifF (by omega) ?_ |>.mono
          (K := offerK + 6) (by omega) fun _ h => h
        rw [upd_same, n2, hn, k1₁] at hb1
        by_cases hb2 : upd c₁.nreg o (c₁.nreg e + c₁.nreg K1) nR < upd c₁.nreg o (c₁.nreg e + c₁.nreg K1) o
        · rw [upd_same, n2, hn, k1₁] at hb2
          refine IRS.ifT (by omega)
            ((off2 ?_).mono le_rfl ?_) |>.mono (by omega) fun _ h => h
          · rw [← hpos1]
            exact auto walk_pos_good C P.sheared he1 hpp1 _
              fun h' => by omega
          · rintro_c_7
        · refine IRS.ifF (by exact hb2) ?_ |>.mono
            (K := offerK + 4) (by omega) fun _ h => h
          have hlast : c₁.nreg e = 2 * C.m + 6 := by omega
          have k0₂ : upd c₁.nreg o (c₁.nreg e + c₁.nreg K1) K0 = 0 := by
            rw [u K0 (by unfold K0 sw; omega)]; exact (hK.fix hI₁).1
          by_cases hb3 : upd c₁.nreg o (c₁.nreg e + c₁.nreg K1) K0 < upd c₁.nreg o (c₁.nreg e + c₁.nreg K1) h
          · -- drop: above the top
            rw [k0₂, h2] at hb3
            have habove := slit_above C P.sheared hpp1 (Or.inr ⟨hlast, auto (show c₁.nreg h = 0 ∨ 0 < C.model.param P.sheared ⟨c₁.nreg e, c₁.nreg h⟩ by
                  grind).resolve_left⟩)
            rw [hpos1, hz2] at habove
            refine IRS.ifT (by simp only; rwa [k0₂, h2])
              (drop _ hI₂ alg hm1' fr2 (fun j hj => auto u) habove offerK)
          · refine IRS.ifF (by exact hb3)
              ((off2 ?_).mono (by omega) ?_)
            · rw [k0₂, h2] at hb3
              rw [← hpos1]
              exact walk_pos_good C P.sheared he1 hpp1 (by show c₁.nreg e ≠ 5; omega) fun _ => by
                rw [show c₁.nreg h = 0 by omega]; rfl
            · rintro_c_7
    · -- the slit edge `5`: drop
      rw [k5] at hgt5
      have h5 : c₁.nreg e = 5 := by omega
      have habove := slit_above C P.sheared hpp1 (Or.inl h5)
      rw [hpos1, hz2] at habove
      exact auto IRS.ifF _ (drop c₁ hI₁ hal1.ge hm1' fr1 (fun _ _ => rfl) habove _)

/-! ## Transport -/

/-- **The accumulator survives** a step keeping its block. -/
theorem AccOK.transport
    {c c' : Config} (h : AccOK P A Mod R₀ z σ L c) (hr : ∀ j, j ≤ 12 → c'.nreg (A + j) = c.nreg (A + j)) :
    AccOK P A Mod R₀ z σ L c' := by
  obtain ⟨f1, f2, f3⟩ := h
  have a0 : c'.nreg A = c.nreg A := by simpa using auto hr 0
  refine_h1
  obtain_τa
  rwd [hr, hr, hr]
  exact ⟨τa, hτa, hmin, htagA, hppA, heA, hposA, auto absRec_transport⟩
