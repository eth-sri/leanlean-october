module

public import Chazelle.Auto
public import Chazelle.Core.RestoreTValid
public import Chazelle.Core.RestoreTDisp
public import Chazelle.Core.ShotListCut

/-!
# WP-E, the candidate test on the RAM: normalising a walk position

The shot wrapper needs **normalised** arc ends (`ShotList.NormPos`: height code `0` exactly when
the parameter is `0`).  `tNorm s` normalises the position in the registers `s`, `s + 1` of band
`bRestore`: a position `(e, h)` with `h > 0` and parameter `0` becomes `(e, 0)` (same point, same
key).  The parameter is tested with the key comparison `gKey` of `(e, 0)` and `(e, h)`; at the
box edges of a chain model (`e < 6`) no test is needed, since a point inside the height band of
the box has a positive parameter there (`SweepPrim.box_param_pos`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs SweepPrim ShotList

variable {Q : Polygon} {e h n s : ℕ}

variable {P : Polygon} {W : ℕ} {M : Model} {N : NF} {c₀ c : Config}

/-! ## Mathematics -/

theorem param_vtx (M : Model) (Q : Polygon) (e : ℕ) : M.param Q ⟨e, 0⟩ = 0 := rfl

theorem key_vtx' (M : Model) (Q : Polygon) (e : ℕ) : M.key Q ⟨e, 0⟩ = e := by
  simp [Model.key, param_vtx]

/-- The key of `(e, 0)` is below that of `(e, h)` iff the parameter of `(e, h)` is positive. -/
theorem key_vtx_lt_iff {M : Model} :
    M.key Q ⟨e, 0⟩ < M.key Q ⟨e, h⟩ ↔ 0 < M.param Q ⟨e, h⟩ := by
  grind [Model.key, Model.param]

/-- **The normal form of a position**: `(e, 0)` if its parameter is `0`, else itself. -/
noncomputable def _root_.Chazelle.Core.Model.normOf (M : Model) (Q : Polygon) (u : WPos) : WPos :=
  if M.param Q u = 0 then ⟨u.edge, 0⟩ else u

theorem normOf_facts {M : Model} {u : WPos} (hu : M.ProperPos Q n u) :
    NormPos M Q n (M.normOf Q u) ∧ (M.normOf Q u).edge = u.edge ∧
      M.pos Q (M.normOf Q u) = M.pos Q u ∧ M.key Q (M.normOf Q u) = M.key Q u ∧
      ((M.normOf Q u).hgt = 0 ∨ 0 < M.param Q (M.normOf Q u)) := by
  grind [Core.Model.ProperPos, NormPos, Model.key, Model.pos, Model.param, Core.Model.normOf]

/-! ## The machine -/

/-- The parameter test by the key comparison: `(e, h)` becomes `(e, 0)` if `key (e, 0)` is not
below `key (e, h)`. -/
def tNormK (s : ℕ) : Stmt :=
  (gKey s 83022 s (s + 1) ;; cp2 (s + 2) (s + 3)) ;;
    .ifLtN (s + 2) 83023 (.instr (.constN (s + 1) 0)) .skip

/-- **Normalising the position in `s`, `s + 1`** (scratch `s + 2 … s + 4`). -/
def tNorm (s : ℕ) : Stmt :=
  .ifLtN 83022 (s + 1)
    (.instr (.constN (s + 4) 6) ;;
      .ifLtN 83021 83023 (.ifLtN s (s + 4) .skip (tNormK s)) (tNormK s))
    .skip

/-- The cost bound of `tNorm`. -/
def normK : ℕ := 11010 + 20

attribute [grind =] normK

section
variable (hs : Scr s ∧ Scr (s + 1) ∧ Scr (s + 2) ∧ Scr (s + 3) ∧ Scr (s + 4))
  (hE : TGood P W M N c₀) (hI : TInv W c₀ c)
  (hp : M.ProperPos P.sheared P.n ⟨c.nreg s, c.nreg (s + 1)⟩) (he : c.nreg s < M.W.n)
include hs hE hI hp he

/-- The key-comparison branch. -/
theorem tNormK_rs
    (h0 : 0 < c.nreg (s + 1))
    (hbox : ∀ C : Chain, M = C.model → 6 ≤ c.nreg s) (hroom : c.nreg ALLOC + normK ≤ W) :
    RS P W c₀ (tNormK s) c (11010 + 6) (fun c' => c'.nreg s = c.nreg s ∧
      ⟨c'.nreg s, c'.nreg (s + 1)⟩ = M.normOf P.sheared ⟨c.nreg s, c.nreg (s + 1)⟩ ∧
      Agr c c' [s + 1, s + 2, s + 3]) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hs
  unfold Scr at h1 h2 h3 h4
  have i22 := hI.h22
  have hk := auto kcmp_rs gKey_ok (a := s) (b := 83022)
    (u := s + 2) (v := s + 3) _ _ _
    _ _ _ _ hE hI
    ⟨by omega, by grind [Core.Model.ProperPos, Model.param],
      by grind⟩
    ⟨he, hp, by grind⟩
  rw [i22] at hk
  refine RS.mono (K := (11010 + 2) + (0 + 2 + 1)) ?_ (by norm_num) fun _ h => h
  refine RS.seq hk fun c₁ hI₁ _ ⟨b1, _, a1⟩ => ?_
  have k1s : c₁.nreg s = c.nreg s := auto a1 _ _ _ (by simp)
  have k1h : c₁.nreg (s + 1) = c.nreg (s + 1) := auto a1 _ _ _ (by simp)
  have k23 := hI₁.h23
  rw [key_vtx_lt_iff] at b1
  rcases bit01 b1 with ⟨bz, hnp⟩ | ⟨bo⟩
  · -- parameter `0`
    have hp0 := le_antisymm (not_lt.1 hnp) hp.1
    refine RS.ifT (by omega) ((RS.const hI₁ (by grind)
      (Nat.zero_le _)).mono (by norm_num) fun c₂ hc₂ => ?_)
    have e2s : c₂.nreg s = c.nreg s := by rwd [hc₂, upd_ne, k1s]
    refine ⟨e2s, ?_, (a1.trans (Agr.of_upd hc₂)).mono (by simp)⟩
    rw [e2s, hc₂, upd_eq]; grind [Core.Model.normOf]
  · -- positive parameter
    refine RS.ifF (by omega) ((RS.skip hI₁
      ⟨k1s, ?_, a1.mono (by simp)⟩))
    grind [Core.Model.normOf]

/-- **Normalising a position.** -/
theorem tNorm_rs
    (hy : ∀ C : Chain, M = C.model →
      |(M.pos P.sheared ⟨c.nreg s, c.nreg (s + 1)⟩).2| < C.radius)
    (hroom : c.nreg ALLOC + normK ≤ W) :
    RS P W c₀ (tNorm s) c normK (fun c' => c'.nreg s = c.nreg s ∧
      ⟨c'.nreg s, c'.nreg (s + 1)⟩ = M.normOf P.sheared ⟨c.nreg s, c.nreg (s + 1)⟩ ∧
      Agr c c' [s + 1, s + 2, s + 3, s + 4]) := by
  have i22 := hI.h22
  unfold tNorm
  by_cases hh : c.nreg 83022 < c.nreg (s + 1)
  swap
  · -- a vertex: already normal
    refine RS.ifF hh (RS.skip hI ⟨rfl, ?_, Agr.refl _ _⟩)
    grind [Core.Model.normOf]
  refine RS.ifT hh ?_
  refine RS.mono (K := 1 + (11010 + 6 + 2 + 2)) ?_ (by norm_num) fun _ h => h
  refine RS.seq (auto RS.const) fun c₁ hI₁ hA₁ hc₁ => ?_
  have k1 : agreesOn r c₁ c, r ≠ s + 4 := fun r hr => by rw [hc₁, upd_ne hr]
  have p1 : M.ProperPos P.sheared P.n ⟨c₁.nreg s, c₁.nreg (s + 1)⟩ := by
    grind
  have fin : ∀ c₂, (c₂.nreg s = c₁.nreg s ∧ ⟨c₂.nreg s, c₂.nreg (s + 1)⟩ =
      M.normOf P.sheared ⟨c₁.nreg s, c₁.nreg (s + 1)⟩ ∧ Agr c₁ c₂ [s + 1, s + 2, s + 3]) →
      (c₂.nreg s = c.nreg s ∧ ⟨c₂.nreg s, c₂.nreg (s + 1)⟩ =
        M.normOf P.sheared ⟨c.nreg s, c.nreg (s + 1)⟩ ∧ Agr c c₂ [s + 1, s + 2, s + 3, s + 4]) :=
    by grind [Agr]
  have hroom1 : c₁.nreg ALLOC + normK ≤ W := by
    grind
  have i21 := hI₁.h21
  have i23 := hI₁.h23
  rcases hE.kind with ⟨hz, C, hMC⟩ | ⟨h1', hMi, -⟩
  · -- a chain model
    refine RS.ifT (by omega) ?_
    by_cases hb : c₁.nreg s < c₁.nreg (s + 4)
    · -- a box edge: the parameter is positive
      refine RS.ifT hb (RS.skip hI₁ (fin c₁ ⟨rfl, ?_, Agr.refl _ _⟩))
      rwd [k1, auto k1 (s + 1)]
      unfold Core.Model.normOf; rw [ite_eq_right (ne_of_gt (by
                         subst hMC
                         exact box_param_pos C (by rw [auto k1 s, hc₁, upd_eq] at hb; omega) hp.1 (hy C rfl)))]
    · refine RS.ifF hb ((tNormK_rs (by grind) hE hI₁ p1 (by grind) (by grind) (fun C' _ => ?_) hroom1).mono
        (by norm_num) fin)
      have v4 : c₁.nreg (s + 4) = 6 := by rw [hc₁, upd_eq]
      omega
  · -- the interior model
    refine auto RS.ifF _ (auto (auto tNormK_rs _ hE hI₁ p1 _ _
      fun C' hC' => absurd (hC'.symm.trans hMi) (chainModel_ne_interior C' _)).mono)
