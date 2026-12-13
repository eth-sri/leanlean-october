module

public import Chazelle.Core.ShotListCut
public import Chazelle.Core.ShotListFrame

/-!
# Shooting at a list of arcs with holes, part 4: the cutting block

`cutB R ℓ`: the eight key comparisons (`kltSeq`), the correction of `a < b` by `offCmp` for two
interior positions of one edge (`offB`), the six tests of `cutK` (compiled formulas, `formB`)
and the selection (`selB`).  `cutB_exec`: the pieces of the arc of level `ℓ` outside its hole
(`cut1`), or the arc itself when the hole is absent, in the registers of the next level.
-/

namespace Chazelle.Core

namespace ShotList

open Machine Machine.Stmt Programs SignK SweepPrim
open Chazelle.Chain (sideInArc)

@[expose] public section

/-! ## The math of the bits -/

/-- A vertex position is normalised. -/
theorem normPos_vtx (M : Model) (Q : Polygon) (n x : ℕ) : NormPos M Q n ⟨x, 0⟩ := by
  refine ⟨⟨?_, ?_, by simp⟩, Or.inl rfl⟩ <;> simp [Model.param]

theorem key_vtx (M : Model) (Q : Polygon) (x : ℕ) : M.key Q ⟨x, 0⟩ = x := by
  simp [Model.key, Model.param]

/-- **Lexicographic comparison of normalised positions** (not both inside one edge). -/
theorem lexLt_iff_key {M : Model} {Q : Polygon} {n : ℕ} {u v : WPos} (hu : NormPos M Q n u)
    (hv : NormPos M Q n v) (hne : ¬ (u.edge = v.edge ∧ 0 < u.hgt ∧ 0 < v.hgt)) :
    LexLt u.edge (ibv u.hgt) v.edge (ibv v.hgt) ↔ M.key Q u < M.key Q v := by
  rw [key_lt_iff hu hv hne]; rfl

/-- The test `sideInArc` as a formula of three comparison bits. -/
def siaF (uw uk kw : ℕ) : BF :=
  .or (.and (.and (.var uw) (.var uk)) (.var kw)) (.and (.not (.var uw)) (.or (.var uk) (.var kw)))

theorem siaF_size (uw uk kw : ℕ) : (siaF uw uk kw).size = 12 := rfl

/-- The test `x = a` from the two comparison bits. -/
def eqF (xa ax : ℕ) : BF := .and (.not (.var xa)) (.not (.var ax))

theorem eqF_size (xa ax : ℕ) : (eqF xa ax).size = 5 := rfl

theorem siaF_eval {c : Config} {uw uk kw : ℕ} {u w k : ℝ} (h1 : BitIs c uw (u < w))
    (h2 : BitIs c uk (u < k)) (h3 : BitIs c kw (k < w)) :
    (siaF uw uk kw).eval (fun r => decide (c.nreg r = 1)) = true ↔ sideInArc u w k := by
  obtain ⟨-, i1⟩ := h1
  obtain ⟨-, i2⟩ := h2
  obtain ⟨-, i3⟩ := h3
  unfold siaF sideInArc
  simp only [BF.eval, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, i1, i2, i3]
  split_ifs with h <;> tauto

theorem eqF_eval {c : Config} {xa ax : ℕ} {x a : ℝ} (h1 : BitIs c xa (x < a))
    (h2 : BitIs c ax (a < x)) :
    (eqF xa ax).eval (fun r => decide (c.nreg r = 1)) = true ↔ x = a := by
  obtain ⟨-, i1⟩ := h1
  obtain ⟨-, i2⟩ := h2
  unfold eqF
  simp [BF.eval, i1, i2]
  grind

/-! ## The blocks -/

/-- The arc registers of level `ℓ`: `rL R ℓ … rL R ℓ + 3`. -/
def rL (R ℓ : ℕ) : ℕ := R + 40 + 10 * ℓ

/-- The eight comparisons of level `ℓ`: `a < b`, `a < x`, `x < a`, `a < y`, `y < b`, `x < b`,
`x < y`, `y < x` into `R + 100 … R + 107`. -/
def cmpList (R ℓ : ℕ) : List Cmp :=
  let L := rL R ℓ
  let hx := R + 10 + 2 * ℓ
  let hy := R + 11 + 2 * ℓ
  let z := R + 30
  [(L, L + 1, L + 2, L + 3, R + 100), (L, L + 1, hx, z, R + 101), (hx, z, L, L + 1, R + 102),
    (L, L + 1, hy, z, R + 103), (hy, z, L + 2, L + 3, R + 104), (hx, z, L + 2, L + 3, R + 105),
    (hx, z, hy, z, R + 106), (hy, z, hx, z, R + 107)]

/-- The six tests of `cutK` into `R + 120`, `R + 140`, …, `R + 220`. -/
def formB (R : ℕ) : Stmt :=
  .seq ((siaF (R + 106) (R + 102) (R + 103)).compile (R + 120))
    (.seq ((siaF (R + 100) (R + 103) (R + 104)).compile (R + 140))
      (.seq ((siaF (R + 104) (R + 107) (R + 105)).compile (R + 160))
        (.seq ((siaF (R + 100) (R + 101) (R + 105)).compile (R + 180))
          (.seq ((siaF (R + 105) (R + 106) (R + 104)).compile (R + 200))
            ((eqF (R + 102) (R + 101)).compile (R + 220))))))

/-- **The caller's register block** `R … R + 299` lies in one band, which is neither band `0`
(the allocator) nor a band of the kernels or the oracles (`oracleBands`). -/
def RegsOK (R : ℕ) : Prop :=
  R % 10000 + 300 ≤ 10000 ∧ R / 10000 ≠ 0 ∧ R / 10000 ≠ 1 ∧ R / 10000 ≠ 3 ∧ R / 10000 ≠ 4 ∧
    R / 10000 ≠ 5 ∧ R / 10000 ≠ 6 ∧ R / 10000 ≠ 12 ∧ R / 10000 ≠ 13 ∧ R / 10000 ≠ 14 ∧
    R / 10000 ≠ 15

theorem bprim_R {R : ℕ} (hR : RegsOK R) {i : ℕ} (hi : i < 300) : Bprim (R + i) = false := by
  unfold RegsOK at hR
  simp [Bprim]
  omega

/-! ## Execution: the six tests -/

theorem bitIs_toNat {c : Config} {d : ℕ} {b : Bool} {p : Prop} (hv : c.nreg d = b.toNat)
    (hb : b = true ↔ p) : BitIs c d p := by
  refine ⟨by rw [hv]; cases b <;> simp, ?_⟩
  rw [hv, ← hb]; cases b <;> simp

/-- A compiled `sideInArc` test. -/
theorem siaF_exec {P : Polygon} {W : ℕ} (c : Config) (hw : WordsBounded W c) (hW : 2 ≤ W)
    {uw uk kw d : ℕ} (h1 : uw < d) (h2 : uk < d) (h3 : kw < d) {u w k : ℝ}
    (b1 : BitIs c uw (u < w)) (b2 : BitIs c uk (u < k)) (b3 : BitIs c kw (k < w)) :
    ∃ c' k', Exec P W ((siaF uw uk kw).compile d) c c' k' ∧ k' ≤ 48 ∧
      BitIs c' d (sideInArc u w k) ∧ FrameB ((siaF uw uk kw).wset d) c c' := by
  obtain ⟨c', k', ex, hk, hv, hf⟩ := BF.compile_exec hW (siaF uw uk kw) d c hw
    ⟨⟨⟨⟨h1, b1.1⟩, ⟨h2, b2.1⟩⟩, ⟨h3, b3.1⟩⟩, ⟨⟨h1, b1.1⟩, ⟨⟨h2, b2.1⟩, ⟨h3, b3.1⟩⟩⟩⟩
  exact ⟨c', k', ex, by rw [siaF_size] at hk; omega, bitIs_toNat hv (siaF_eval b1 b2 b3), hf⟩

/-- The compiled test `x = a`. -/
theorem eqF_exec {P : Polygon} {W : ℕ} (c : Config) (hw : WordsBounded W c) (hW : 2 ≤ W)
    {xa ax d : ℕ} (h1 : xa < d) (h2 : ax < d) {x a : ℝ} (b1 : BitIs c xa (x < a))
    (b2 : BitIs c ax (a < x)) :
    ∃ c' k', Exec P W ((eqF xa ax).compile d) c c' k' ∧ k' ≤ 20 ∧ BitIs c' d (x = a) ∧
      FrameB ((eqF xa ax).wset d) c c' := by
  obtain ⟨c', k', ex, hk, hv, hf⟩ := BF.compile_exec hW (eqF xa ax) d c hw
    ⟨⟨h1, b1.1⟩, ⟨h2, b2.1⟩⟩
  exact ⟨c', k', ex, by rw [eqF_size] at hk; omega, bitIs_toNat hv (eqF_eval b1 b2), hf⟩

/-- The registers written by `formB`. -/
def Bform (R : ℕ) (r : ℕ) : Bool := decide (R + 120 ≤ r ∧ r < R + 240)

theorem bitIs_keep {c c' : Config} {B : ℕ → Bool} {r : ℕ} {p : Prop} (h : BitIs c r p)
    (hf : FrameB B c c') (hr : B r = false) : BitIs c' r p := h.of_eq (hf.1 r hr)

theorem wset_lt {f : BF} {d r : ℕ} (h : r < d) : f.wset d r = false := by
  simp [BF.wset]; omega

/-- **The six tests of `cutK`** from the eight comparison bits. -/
theorem formB_exec {P : Polygon} {W : ℕ} (R : ℕ) (c : Config) (hw : WordsBounded W c)
    (hW : 2 ≤ W) {ka kb kx ky : ℝ}
    (bab : BitIs c (R + 100) (ka < kb)) (bax : BitIs c (R + 101) (ka < kx))
    (bxa : BitIs c (R + 102) (kx < ka)) (bay : BitIs c (R + 103) (ka < ky))
    (byb : BitIs c (R + 104) (ky < kb)) (bxb : BitIs c (R + 105) (kx < kb))
    (bxy : BitIs c (R + 106) (kx < ky)) (byx : BitIs c (R + 107) (ky < kx)) :
    ∃ c' k, Exec P W (formB R) c c' k ∧ k ≤ 300 ∧
      BitIs c' (R + 120) (sideInArc kx ky ka) ∧ BitIs c' (R + 140) (sideInArc ka kb ky) ∧
      BitIs c' (R + 160) (sideInArc ky kb kx) ∧ BitIs c' (R + 180) (sideInArc ka kb kx) ∧
      BitIs c' (R + 200) (sideInArc kx kb ky) ∧ BitIs c' (R + 220) (kx = ka) ∧
      FrameB (Bform R) c c' := by
  have fr : ∀ {B : ℕ → Bool} {cc cc' : Config}, FrameB B cc cc' →
      (∀ r, B r = true → R + 120 ≤ r ∧ r < R + 240) → FrameB (Bform R) cc cc' := fun h h1 =>
    frameB_mono h (fun r hr => by
      have := h1 r hr; simp [Bform]; omega)
  have kp : ∀ {B : ℕ → Bool} {cc cc' : Config} {r : ℕ} {p : Prop}, BitIs cc r p →
      FrameB B cc cc' → B r = false → BitIs cc' r p := fun h hf hr => bitIs_keep h hf hr
  obtain ⟨c₁, k₁, e₁, hk₁, v₁, f₁⟩ := siaF_exec c hw hW (d := R + 120)
    (by omega) (by omega) (by omega) bxy bxa bay
  have k1 := fun {r : ℕ} {p : Prop} (h : BitIs c r p) (hr : r < R + 120) =>
    kp h f₁ (wset_lt hr)
  obtain ⟨c₂, k₂, e₂, hk₂, v₂, f₂⟩ := siaF_exec c₁ e₁.wb_right hW (d := R + 140)
    (by omega) (by omega) (by omega) (k1 bab (by omega)) (k1 bay (by omega)) (k1 byb (by omega))
  have k2 := fun {r : ℕ} {p : Prop} (h : BitIs c₁ r p) (hr : r < R + 140) =>
    kp h f₂ (wset_lt hr)
  obtain ⟨c₃, k₃, e₃, hk₃, v₃, f₃⟩ := siaF_exec c₂ e₂.wb_right hW (d := R + 160)
    (by omega) (by omega) (by omega) (k2 (k1 byb (by omega)) (by omega))
    (k2 (k1 byx (by omega)) (by omega)) (k2 (k1 bxb (by omega)) (by omega))
  have k3 := fun {r : ℕ} {p : Prop} (h : BitIs c₂ r p) (hr : r < R + 160) =>
    kp h f₃ (wset_lt hr)
  obtain ⟨c₄, k₄, e₄, hk₄, v₄, f₄⟩ := siaF_exec c₃ e₃.wb_right hW (d := R + 180)
    (by omega) (by omega) (by omega) (k3 (k2 (k1 bab (by omega)) (by omega)) (by omega))
    (k3 (k2 (k1 bax (by omega)) (by omega)) (by omega))
    (k3 (k2 (k1 bxb (by omega)) (by omega)) (by omega))
  have k4 := fun {r : ℕ} {p : Prop} (h : BitIs c₃ r p) (hr : r < R + 180) =>
    kp h f₄ (wset_lt hr)
  obtain ⟨c₅, k₅, e₅, hk₅, v₅, f₅⟩ := siaF_exec c₄ e₄.wb_right hW (d := R + 200)
    (by omega) (by omega) (by omega)
    (k4 (k3 (k2 (k1 bxb (by omega)) (by omega)) (by omega)) (by omega))
    (k4 (k3 (k2 (k1 bxy (by omega)) (by omega)) (by omega)) (by omega))
    (k4 (k3 (k2 (k1 byb (by omega)) (by omega)) (by omega)) (by omega))
  have k5 := fun {r : ℕ} {p : Prop} (h : BitIs c₄ r p) (hr : r < R + 200) =>
    kp h f₅ (wset_lt hr)
  obtain ⟨c₆, k₆, e₆, hk₆, v₆, f₆⟩ := eqF_exec c₅ e₅.wb_right hW (d := R + 220)
    (by omega) (by omega)
    (k5 (k4 (k3 (k2 (k1 bxa (by omega)) (by omega)) (by omega)) (by omega)) (by omega))
    (k5 (k4 (k3 (k2 (k1 bax (by omega)) (by omega)) (by omega)) (by omega)) (by omega))
  have k6 := fun {r : ℕ} {p : Prop} (h : BitIs c₅ r p) (hr : r < R + 220) =>
    kp h f₆ (wset_lt hr)
  have fz : ∀ {f : BF} {d : ℕ} {cc cc' : Config}, FrameB (f.wset d) cc cc' → R + 120 ≤ d →
      d + f.size < R + 240 → FrameB (Bform R) cc cc' := fun h h1 h2 => fr h (fun r hr => by
    simp [SweepPrim.BF.wset] at hr; omega)
  refine ⟨c₆, _, .seq e₁ (.seq e₂ (.seq e₃ (.seq e₄ (.seq e₅ e₆)))), by omega,
    k6 (k5 (k4 (k3 (k2 v₁ (by omega)) (by omega)) (by omega)) (by omega)) (by omega),
    k6 (k5 (k4 (k3 v₂ (by omega)) (by omega)) (by omega)) (by omega),
    k6 (k5 (k4 v₃ (by omega)) (by omega)) (by omega), k6 (k5 v₄ (by omega)) (by omega),
    k6 v₅ (by omega), v₆, ?_⟩
  exact (fz f₁ (by omega) (by rw [siaF_size]; omega)).trans
    ((fz f₂ (by omega) (by rw [siaF_size]; omega)).trans
    ((fz f₃ (by omega) (by rw [siaF_size]; omega)).trans
    ((fz f₄ (by omega) (by rw [siaF_size]; omega)).trans
    ((fz f₅ (by omega) (by rw [siaF_size]; omega)).trans
    (fz f₆ (by omega) (by rw [eqF_size]; omega))))))


/-! ## The cutting block -/

/-- The pieces of the arc of level `ℓ`: `cut1` if the hole is present, else the arc. -/
noncomputable def levPieces (M : Model) (Q : Polygon) (hp : Prop) [Decidable hp] (a b : WPos)
    (x y : ℕ) : List (WPos × WPos) :=
  if hp then cut1 (M.key Q) a b ⟨x, 0⟩ ⟨y, 0⟩ else [(a, b)]

theorem cmpList_ok {R ℓ : ℕ} (hℓ : ℓ ≤ 2) : CmpOK (R + 30) (cmpList R ℓ) := by
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · simp only [cmpOuts, cmpList, rL, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    omega
  · simp [cmpOuts, cmpList]
  · simp [cmpList, rL] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [cmpOuts, cmpList, rL, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false]
      omega

end

end ShotList

end Chazelle.Core
