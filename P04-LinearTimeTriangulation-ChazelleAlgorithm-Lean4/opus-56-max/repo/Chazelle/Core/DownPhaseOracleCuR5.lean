module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseOracleCuR4

/-!
# WP-M (E7-B, RAM part 19): the assembly of the answer, executed

`asmC_exec`: from the recorded slots (valid below the allocator `O`, flags bits), the assembly
writes at `O` the number of pieces and from `O + 1` the translated pieces of the slots, oldest
first (`ps = (slotsOf c 4).flatMap (slotPcs m n)`), sets the answer register `150010 := O` and
the allocator past the list, within `42 |ps| + 60` steps, in the frame of the interior oracles.
-/

namespace Chazelle.Core.IOrc

open Machine Programs

@[expose] public section

variable {r k₂ k₃ k₄ k₅ L1 L2 L3 L4 n Hγ e₁ : ℕ}

/-- The registers the assembly writes in band `17`. -/
def Basm' (r : ℕ) : Bool := Basm r || decide (r = 170221)

attribute [grind =] Basm'

theorem basm_io (h : Basm' r = true) : bandOf r ∈ ioBands ∧ r ≠ ALLOC :=
  auto io_of_band'

section exec

variable {P : Polygon} {W : ℕ}

set_option maxRecDepth 20000 in
theorem asm_cost (h2 : k₂ + 42 * 0 ≤ 42 * L1 + 12)
    (h3 : k₃ + 42 * L1 ≤ 42 * L2 + 12) (h4 : k₄ + 42 * L2 ≤ 42 * L3 + 12)
    (h5 : k₅ + 42 * L3 ≤ 42 * L4 + 12) : 3 + (k₂ + (k₃ + (k₄ + (k₅ + 3)))) ≤ 42 * L4 + 60 := by
  omega

theorem asm_low (h2 : 7 * L1 ≤ 7 * 0 + k₂)
    (h3 : 7 * L2 ≤ 7 * L1 + k₃) (h4 : 7 * L3 ≤ 7 * L2 + k₄) (h5 : 7 * L4 ≤ 7 * L3 + k₅) :
    1 + 7 * L4 ≤ 3 + (k₂ + (k₃ + (k₄ + (k₅ + 3)))) := by
  omega

/-- **The assembly of the answer.** -/
theorem asmC_exec (c : Config) (hw : WordsBounded W c) {V0 V : ℝ}
    (h10 : c.nreg 170010 = n) (h11 : c.nreg 170011 = 1) (hn : n = P.sheared.n) (hnW : 2 * n ≤ W)
    (hok : SlotsOK P c.nmem (c.nreg ALLOC) Hγ e₁ V0 (slotsOf c 4) V)
    (hbit : ∀ j, j < 4 → c.nreg (170200 + 5 * j) ≤ 1)
    (hroom : c.nreg ALLOC + 42 * ((slotsOf c 4).flatMap (slotPcs c.nmem n)).length + 60 ≤ W) :
    ∃ c' k, Exec P W asmC c c' k ∧
      k ≤ 42 * ((slotsOf c 4).flatMap (slotPcs c.nmem n)).length + 60 ∧
      c'.nreg 150010 = c.nreg ALLOC ∧
      c'.nmem (c.nreg ALLOC) = ((slotsOf c 4).flatMap (slotPcs c.nmem n)).length ∧
      (∀ j hj f, f < 7 →
        c'.nmem (c.nreg ALLOC + 1 + 7 * j + f) =
          pcW (((slotsOf c 4).flatMap (slotPcs c.nmem n))[j]'hj) f) ∧
      c'.nreg ALLOC = c.nreg ALLOC + 1 + 7 * ((slotsOf c 4).flatMap (slotPcs c.nmem n)).length ∧
      Frame ioBands c c' k := by
  set O := c.nreg ALLOC with hO
  set Lf : ℕ → ℕ := fun j => ((slotsOf c j).flatMap (slotPcs c.nmem n)).length with hLf
  have hL0 : Lf 0 = 0 := by grind [slotsOf]
  have hLle : ∀ j, j ≤ 4 → Lf j ≤ Lf 4 := fun j hj => flat_le hj
  -- the start
  have hA9 : c.nreg 9999 = O := rfl
  obtain ⟨c₁, k₁, x₁, hk₁, a21, a22⟩ : runsEq P W asmInit c 3 c₁,
    c₁.nreg 170221 = O ∧ c₁.nreg 170222 = O + 1 ∧ c₁.nreg 170223 = 0 ∧
      keeps c₁ c [170221, 170222, 170223] ∧
      c₁.nmem = c.nmem := by
    exec_block
    all_goals grind
  have step : ∀ k, k < 4 → ∀ d : Config, WordsBounded W d → AsmSt c.nmem n O (slotsOf c k) d →
      BuildRam.FrameM Basm' c d →
      ∃ d' k', Exec P W (asmK k) d d' k' ∧ k' + 42 * Lf k ≤ 42 * Lf (k + 1) + 12 ∧
        7 * Lf (k + 1) ≤ 7 * Lf k + k' ∧ AsmSt c.nmem n O (slotsOf c (k + 1)) d' ∧
        BuildRam.FrameM Basm' c d' := fun k hk d wd hA hF => by
    obtain ⟨d', k', e', h1, h2, hA', F'⟩ := auto asmK_exec k hk d wd hA (by
        intro r r1 r2
        grind)
      _ _ (hbit k hk)
      fun hf => SlotsOK.mem hok _ (auto mem_slotsOf_of)
    exact ⟨d', k', e', h1, h2, hA', by grind⟩
  obtain ⟨c₂, k₂, e₂, p2, q2, A₂, F₂⟩ := auto step 0 _ c₁ x₁.wb_right ⟨a21, by grind, by grind, by grind,
        by grind⟩ (auto BuildRam.exec_frameM)
  obtain ⟨c₃, k₃, e₃, p3, q3, A₃, F₃⟩ := auto step 1 _ c₂ e₂.wb_right
  obtain ⟨c₄, k₄, e₄, p4, q4, A₄, F₄⟩ := auto step 2 _ c₃ e₃.wb_right
  obtain ⟨c₅, k₅, e₅, p5, q5, A₅, F₅⟩ := auto step 3 _ c₄ e₄.wb_right
  rw [hL0] at p2 q2
  have w₅ := e₅.wb_right
  -- the end
  obtain ⟨c₆, k₆, e₆, hk₆, b10, bA, bm, br, brr, brm, bo⟩ : runsEq P W finC c₅ 3 c₆,
    c₆.nreg 150010 = O ∧ c₆.nreg ALLOC = O + 1 + 7 * Lf 4 ∧
      c₆.nmem = upd c₅.nmem O (Lf 4) ∧ keeps c₆ c₅ [150010, ALLOC] ∧
      sameRest c₆ c₅ := by
    have g21 := A₅.r21
    have g22 := A₅.r22
    have g23 := A₅.r23
    exec_block
    grind
  have hk := asm_cost p2 p3 p4 p5
  have hl := auto asm_low
  refine ⟨c₆, _, x₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆, by grind, b10, by rw [bm, upd_same], fun j hj f hf => ?_,
    bA, ⟨fun r hr ha => ?_, fun r hr => ?_, fun a ha => ?_, fun a _ => ?_, by grind⟩⟩
  · rwd [bm, upd_other]
    exact A₅.out j hj f hf
  · grind [basm_io]
  · grind [basm_io]
  · rwd [bm, upd_other]
    exact auto A₅.lo a
  · rw [brm, F₅.2.2.1]
