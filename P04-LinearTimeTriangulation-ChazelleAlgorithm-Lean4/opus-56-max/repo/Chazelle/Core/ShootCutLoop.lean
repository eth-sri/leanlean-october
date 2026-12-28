module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutPath

/-!
# WP-G, part 22: the main loop

* `Uof`: the unwrapped position of a walk vertex in the lap from `U₀`; `resid_gap`: the gap
  between two positions less than a lap apart, read from their residues;
* `uStep_exec`: the piece `uPc` through the uncounted block, from `2m + 6` to `6`;
* `setFlag_exec`; `CoreRegs.of_frame'`;
* `LoopI`: the invariant of the main loop; `loopBody_exec`: one iteration; `mainLoop_exec`:
  the whole loop, from the first walk vertex `U₀` to the final one `F` (`F - U₀ < 2m + 7`).
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK

@[expose] public section

/-! ## Unwrapped positions -/

variable {n U D U₀ F W A₀ K m Hh MD h γ mode : ℕ} {P : Polygon}

/-- The unwrapped position of the residue `c` in the lap from `U₀`. -/
def Uof (U₀ n c : ℕ) : ℕ := U₀ + (c + n - U₀ % n) % n

attribute [grind =] Uof

section
variable (hn : 0 < n)
include hn

theorem add_mod_split (hD : D < n) :
    (U + D) % n = if U % n + D < n then U % n + D else U % n + D - n := by
  have hU := Nat.mod_lt U hn
  rw [Nat.add_mod, Nat.mod_eq_of_lt hD]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]

theorem Uof_eq (h0 : U₀ ≤ U) (h1 : U < U₀ + n) :
    Uof U₀ n (U % n) = U := by
  unfold Uof
  have e := add_mod_split (U := U₀) hn (show U - U₀ < n by omega)
  rw [show U₀ + (U - U₀) = U by omega] at e
  rw [e]
  split_ifs with h
  · rw [show U₀ % n + (U - U₀) + n - U₀ % n = (U - U₀) + n by omega, Nat.add_mod_right,
      auto Nat.mod_eq_of_lt]; omega
  · rw [show U₀ % n + (U - U₀) - n + n - U₀ % n = U - U₀ by omega, auto Nat.mod_eq_of_lt]
    omega

/-- **The gap between two positions** less than a lap apart. -/
theorem resid_gap (hU : U < F) (hF : F < U + n) :
    U % n ≠ F % n ∧
      F = U + (if U % n < F % n then F % n - U % n else n - U % n + F % n) := by
  have e := add_mod_split (U := U) hn (show F - U < n by omega)
  have ha := Nat.mod_lt U hn
  grind

end

/-! ## The piece through the uncounted block -/

/-- The piece from the top `2m + 6` through the uncounted block to the walk vertex `6`. -/
def uPc (m : ℕ) : Pc := ⟨⟨2 * m + 6, 0⟩, ⟨6, 0⟩, 0, 0, 0, 0, 0⟩

theorem uPc_ok (P : Polygon) (C : Chain) (m₀ : ℕ → ℕ) (h γ : ℕ) : PcOK P C m₀ h γ (uPc C.m) := by
  refine ⟨proper_vtx' P C _, proper_vtx' P C _, by simp [uPc], by simp [uPc],
    Or.inl rfl, fun _ => ?_, fun h1 => by grind [uPc]⟩
  have := wt_U_to_six C P.sheared (proper_vtx' P C _)
    (Or.inr rfl)
  simp only [uPc, key_hgt0] at this ⊢
  omega

/-- **The step through the uncounted block.** -/
theorem uStep_exec {emit : Stmt} {Pv : Pc → Prop}
    {I : List Pc → Config → Prop} (hE : EmitOK P W emit A₀ Pv I K) {ps : List Pc}
    (d : Config) (hw : WordsBounded W d) (h32 : d.nreg 150032 = 2 * m + 6)
    (h96 : d.nreg 150096 = 6) (hI : I ps d) (hpv : Pv (uPc m)) :
    runs P W (uStep emit) d (K + 7) d', I (ps ++ [uPc m]) d' ∧
      d'.nreg 150040 = 6 ∧ (agreesOn r d' d, Keep r → r ≠ 150040) ∧
      (sameBelow A₀ d'.nmem d.nmem) := by
  obtain ⟨d₁, k₁, e₁, hk₁, v50, v51, v52, v53, v54, r₁⟩ : runsEq P W (block [.copyN 150050 150032, .constN 150051 0, .copyN 150052 150096, .constN 150053 0,
        .constN 150054 0]) d 5 d₁,
    d₁.nreg 150050 = 2 * m + 6 ∧ d₁.nreg 150051 = 0 ∧ d₁.nreg 150052 = 6 ∧
      d₁.nreg 150053 = 0 ∧ d₁.nreg 150054 = 0 ∧
      (agreesOn r d₁ d, (r < 150050 ∨ 150055 ≤ r)) ∧ d₁.nmem = d.nmem := by
    exec_block
    all_goals grind
  obtain ⟨d₂, k₂, e₂, hk₂, hI₂, kp⟩ := hE.run _ (uPc m) d₁ e₁.wb_right (hE.stable _ _ _ hI (auto exec_frameB)) ⟨v50, v51, v52, v53, v54, fun h => by grind [uPc]⟩ hpv
  refine ⟨_, k₁ + (k₂ + 1), e₁ ;; e₂ ;; Exec.copyN e₂.wb_right 150040 150096, by omega,
    hE.stable _ _ _ hI₂ ((by grind)), by grind⟩
  all_goals grind

/-- **The loop flag**: `150042 := [c ≠ f]`. -/
theorem setFlag_exec (d : Config) (hw : WordsBounded W d) (hW : 1 ≤ W) :
    runs P W setFlag d 5 d', d'.nreg 150042 = (if d.nreg 150040 = d.nreg 150041 then 0 else 1) ∧
      keeps d' d [150042] ∧ d'.nmem = d.nmem := by
  unfold setFlag
  by_cases h1 : d.nreg 150040 < d.nreg 150041
  · refine spec_ifLtN_true h1 (spec_instr (auto Exec.constN) fun _ =>
      ⟨by omega, ?_, fun x hx => by simp [hx], rfl⟩)
    config_simp; rwd [ite_eq_right]
  · by_cases h2 : d.nreg 150041 < d.nreg 150040
    · refine spec_ifLtN_false h1 (spec_ifLtN_true h2 (spec_instr (auto Exec.constN)
        fun _ => ⟨by omega, ?_, fun x hx => by simp [hx], rfl⟩))
      config_simp; rwd [ite_eq_right]
    · refine spec_ifLtN_false h1 (spec_ifLtN_false h2 (spec_instr (auto Exec.constN) fun _ => ⟨by omega, ?_, fun x hx => by simp [hx], rfl⟩))
      config_simp; rwd [ite_eq_left]

theorem CoreRegs.of_frame' {C : Chain} {H : Host}
    {s e : WPos} {m₀ : ℕ → ℕ} {c c' : Config} (R : CoreRegs P C H Hh MD h γ mode s e m₀ c)
    (hk : agreesOn r c' c, 150000 ≤ r → r < 150044 → r ≠ 150040 → r ≠ 150042)
    (h90 : c'.nreg 150090 = 0) (h91 : c'.nreg 150091 = 1) (h92 : c'.nreg 150092 = 2)
    (h93 : c'.nreg 150093 = 3) (h96 : c'.nreg 150096 = 6) :
    CoreRegs P C H Hh MD h γ mode s e m₀ c' := by
  have k : agreesOn r c' c, 150000 ≤ r → r < 150040 ∨ (150042 < r ∧ r < 150044) ∨ r = 150041 := by grind
  exact_k
