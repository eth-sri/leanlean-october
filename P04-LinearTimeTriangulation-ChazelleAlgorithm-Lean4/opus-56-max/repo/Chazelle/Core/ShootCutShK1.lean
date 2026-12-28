module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutShQO

/-!
# WP-G, part 51: the walk position of the hit of a query (`k1OutR`) and the environment across
a query

* `ShEnv.of_agree`: the shooting environment survives a step that keeps its registers and the
  memory below the allocator and does not lower it (a Lemma 3.6 query);
* `k1OutR`: `k1Out` on the RAM, into `140225`, `140226`.
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {c c' c₁ c₂ : Config} {a b K p₀ x0 w dir e' h : ℕ}

variable {P : Polygon} {W : ℕ} {H : Host} {C : Chain} {z : Point} {σ : ℝ}

/-! ## The environment across a query -/

/-- **The environment survives** a step keeping its registers (but the allocator), the memory
below the allocator, and not lowering the allocator. -/
theorem ShEnv.of_agree (E : ShEnv P W H C z σ c)
    (hr : agreesOn r c' c, envR r → r ≠ ALLOC)
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) (hA : c.nreg ALLOC ≤ c'.nreg ALLOC) :
    ShEnv P W H C z σ c' := by
  have e403 : c'.nreg 140403 = c.nreg 140403 := by grind
  obtain ⟨hB5, hwf⟩ := E.hwf
  obtain ⟨hlen, hHwf, hHA, hs⟩ := hwf H C E.hD
  have hB' : c'.nmem (c.nreg 140403) = c.nmem (c.nreg 140403) := by grind
  -- a host read in the new memory is the host
  have hback : ∀ H' C', ChainDescAt c'.nmem (c.nreg 140403) P.sheared H' C' →
      ChainDescAt c.nmem (c.nreg 140403) P.sheared H' C' := fun H' C' h' => by
    have hlen' : H'.length = H.length := by
      have a1 := h'.1.1
      have a2 := E.hD.1.1
      grind
    exact auto chainDesc_agree'
  refine ⟨E.hG, E.hW, by rw [e403]; exact auto chainDesc_agree' E.hD, ⟨by omega, fun H' C' h' => ?_⟩,
    fun H' h' => ?_, by rw [auto hr K1]; exact E.k1, ?_, ?_, ?_,
    E.hσ⟩
  · rw [e403] at h'
    obtain ⟨a, b, c₀, d⟩ := hwf H' C' (hback H' C' h')
    exact ⟨a, b, by rw [e403, hB']; omega, d⟩
  · rw [e403, hB'] at h'
    exact E.hreg H' (hostAt_agree' h' (by rwa [show H'.length = H.length by
                                              have a1 := h'.1
                                              have a2 := E.hD.1.1
                                              grind]) fun a ha => (hm a ha).symm)
  · exact auto E.ox.copy (auto hr _ (by unfold envR; simp))
  · exact auto E.oy.copy (auto hr _ (by unfold envR; simp))
  · rw [auto hr 140241]; exact E.sig

/-! ## The walk position of the hit on the RAM -/

/-- `if a = b then T else E`. -/
def ifEq (a b : ℕ) (T E : Stmt) : Stmt := .ifLtN a b E (.ifLtN b a E T)

/-- Write the walk position `(e, h)` given by two instructions. -/
def wpos (i₁ i₂ : Instr) : Stmt := block [i₁, i₂]

/-- **`k1Out` on the RAM**: inputs `p₀ = 140250`, `x₀ = 140256`, `dir = 140257`, `w = 140258`,
`e' = 120006`, `h = 140236`; output `140225`, `140226`. -/
def k1OutR : Stmt :=
  .instr (.addN 140351 140256 140258) ;;
    .ifLtN 120006 140256
      (.ifLtN 140257 K1
        (ifEq 140236 140256 (wpos (.addN 140225 140250 140258) (.constN 140226 0))
          (wpos (.copyN 140225 140250) (.constN 140226 0)))
        (ifEq 140236 140256 (wpos (.copyN 140225 140250) (.constN 140226 0))
          (wpos (.addN 140225 140250 140258) (.constN 140226 0))))
      (.ifLtN 120006 140351
        (.instr (.subN 140352 120006 140256) ;;
          .ifLtN 140257 K1
            (block [.subN 140353 140258 K1, .subN 140353 140353 140352,
                .addN 140353 140250 140353] ;;
              ifEq 140236 120006 (wpos (.addN 140225 140353 K1) (.constN 140226 0))
                (wpos (.copyN 140225 140353) (.addN 140226 140236 K1)))
            (block [.addN 140353 140250 140352, .addN 140354 120006 K1] ;;
              ifEq 140236 140354 (wpos (.addN 140225 140353 K1) (.constN 140226 0))
                (wpos (.copyN 140225 140353) (.addN 140226 140236 K1))))
        (.ifLtN 140257 K1
          (ifEq 140236 140256 (wpos (.addN 140225 140250 140258) (.constN 140226 0))
            (wpos (.copyN 140225 140250) (.constN 140226 0)))
          (ifEq 140236 140256 (wpos (.copyN 140225 140250) (.constN 140226 0))
            (wpos (.addN 140225 140250 140258) (.constN 140226 0)))))

/-- The registers written by `k1OutR`. -/
def Bko (r : ℕ) : Bool := r == 140225 || r == 140226 || decide (140351 ≤ r ∧ r < 140355)

attribute [grind =] Bko

theorem wr_k1OutR : wr Bko k1OutR = true := by decide

theorem ifEq_exec {T E : Stmt} (c : Config) {R : Config → Prop}
    (hT : c.nreg a = c.nreg b → runs P W T c K c', R c')
    (hE : c.nreg a ≠ c.nreg b → runs P W E c K c', R c') :
    runs P W (ifEq a b T E) c (K + 4) c', R c' := by
  unfold ifEq
  by_cases_h1
  · obtain ⟨c', k, ex, hk, q⟩ := auto hE
    exact ⟨c', _, .ifLtN_true h1 ex, by omega, q⟩
  by_cases_h2
  · obtain ⟨c', k, ex, hk, q⟩ := auto hE
    exact ⟨c', _, .ifLtN_false h1 (.ifLtN_true h2 ex), by omega, q⟩
  · obtain ⟨c', k, ex, hk, q⟩ := auto hT
    exact ⟨c', _, .ifLtN_false h1 (.ifLtN_false h2 ex), by omega, q⟩

theorem wpos_exec {i₁ i₂ : Instr} (e₁ : Exec P W (.instr i₁) c c₁ 1)
    (e₂ : Exec P W (.instr i₂) c₁ c₂ 1) : Exec P W (wpos i₁ i₂) c c₂ 2 :=
  Exec.block_cons e₁ (Exec.block_cons e₂ (Exec.block_nil e₂.wb_right))

theorem k1OutR_exec (c : Config) (hw : WordsBounded W c) (h1 : c.nreg K1 = 1)
 (h50 : c.nreg 140250 = p₀) (h56 : c.nreg 140256 = x0)
    (h57 : c.nreg 140257 = dir) (h58 : c.nreg 140258 = w) (h06 : c.nreg 120006 = e')
    (h36 : c.nreg 140236 = h) (hdir : dir = 1 ∨ dir = 0) (hW1 : p₀ + w + 1 ≤ W)
    (hW2 : x0 + w ≤ W) (hW3 : e' + 1 ≤ W) (hW4 : h + 1 ≤ W) :
    runs P W k1OutR c 30 c', c'.nreg 140225 = (k1Out p₀ x0 w dir e' h).edge ∧
      c'.nreg 140226 = (k1Out p₀ x0 w dir e' h).hgt ∧ FrameB Bko c c' := by
  suffices key : ∃ c' k, Exec P W k1OutR c c' k ∧ k ≤ 30 ∧
      c'.nreg 140225 = (k1Out p₀ x0 w dir e' h).edge ∧
      c'.nreg 140226 = (k1Out p₀ x0 w dir e' h).hgt by
    obtain ⟨c', k, ex, hk, a, b⟩ := key
    exact ⟨c', k, ex, hk, a, b, exec_frameB ex wr_k1OutR⟩
  have e₀ := auto Exec.addN (P := P) hw 140351 140256 140258
  set c₁ := { c with nreg := upd c.nreg 140351 (c.nreg 140256 + c.nreg 140258) } with hc₁
  have w₁ := e₀.wb_right
  have g₁ : keeps c₁ c [140351] := by grind
  have q51 : c₁.nreg 140351 = x0 + w := by grind
  have q50 := (auto g₁ 140250).trans h50
  have q56 := (auto g₁ 140256).trans h56
  have q57 := (auto g₁ 140257).trans h57
  have q58 := (auto g₁ 140258).trans h58
  have q06 := (auto g₁ 120006).trans h06
  have q36 := (auto g₁ 140236).trans h36
  have qK := (auto g₁ K1).trans h1
  -- the leaves: a vertex position `(p₀, 0)` or `(p₀ + w, 0)`
  have vP : ∀ c₂ : Config, WordsBounded W c₂ → c₂.nreg 140250 = p₀ →
      runs P W (wpos (.copyN 140225 140250) (.constN 140226 0)) c₂ 2 c',
        c'.nreg 140225 = p₀ ∧ c'.nreg 140226 = 0 := fun c₂ hw₂ g50 => by
    have ea := Exec.copyN (P := P) hw₂ 140225 140250
    exact ⟨_, _, wpos_exec ea (Exec.constN ea.wb_right 140226 0 (Nat.zero_le _)), le_rfl, by grind, by simp⟩
  have vW : ∀ c₂ : Config, WordsBounded W c₂ → c₂.nreg 140250 = p₀ → c₂.nreg 140258 = w →
      runs P W (wpos (.addN 140225 140250 140258) (.constN 140226 0)) c₂ 2 c',
        c'.nreg 140225 = p₀ + w ∧ c'.nreg 140226 = 0 := fun c₂ hw₂ g50 g58 => by
    have ea := auto Exec.addN (P := P) hw₂ 140225 140250 140258
    exact ⟨_, _, wpos_exec ea (Exec.constN ea.wb_right 140226 0 (Nat.zero_le _)), le_rfl, by grind, by simp⟩
  -- the outside cases
  have outside : ¬ (x0 ≤ e' ∧ e' < x0 + w) → runs P W (.ifLtN 140257 K1
      (ifEq 140236 140256 (wpos (.addN 140225 140250 140258) (.constN 140226 0))
        (wpos (.copyN 140225 140250) (.constN 140226 0)))
      (ifEq 140236 140256 (wpos (.copyN 140225 140250) (.constN 140226 0))
        (wpos (.addN 140225 140250 140258) (.constN 140226 0)))) c₁ 8 c',
    c'.nreg 140225 = (k1Out p₀ x0 w dir e' h).edge ∧
      c'.nreg 140226 = (k1Out p₀ x0 w dir e' h).hgt := fun hout => by
    unfold k1Out
    rw [ite_eq_right hout]
    rcases hdir with rfl | rfl
    · rw [ite_eq_left rfl]
      obtain ⟨c', k, ex, hk, v1, v2⟩ := auto ifEq_exec (P := P) (W := W) (a := 140236) (b := 140256)
        (T := wpos (.copyN 140225 140250) (.constN 140226 0))
        (E := wpos (.addN 140225 140250 140258) (.constN 140226 0)) c₁ (K := 2)
        (R := fun c' => c'.nreg 140225 = (if h = x0 then (⟨p₀, 0⟩ : WPos) else ⟨p₀ + w, 0⟩).edge ∧
          c'.nreg 140226 = (if h = x0 then (⟨p₀, 0⟩ : WPos) else ⟨p₀ + w, 0⟩).hgt)
      exact ⟨c', _, auto .ifLtN_false, by omega, v1, v2⟩
    · rw_ite_eq_right_2
      obtain ⟨c', k, ex, hk, v1, v2⟩ := auto ifEq_exec (P := P) (W := W) (a := 140236) (b := 140256)
        (T := wpos (.addN 140225 140250 140258) (.constN 140226 0))
        (E := wpos (.copyN 140225 140250) (.constN 140226 0)) c₁ (K := 2)
        (R := fun c' => c'.nreg 140225 = (if h = x0 then (⟨p₀ + w, 0⟩ : WPos) else ⟨p₀, 0⟩).edge ∧
          c'.nreg 140226 = (if h = x0 then (⟨p₀ + w, 0⟩ : WPos) else ⟨p₀, 0⟩).hgt)
      exact ⟨c', _, auto .ifLtN_true, by omega, v1, v2⟩
  unfold k1OutR
  by_cases t1 : c₁.nreg 120006 < c₁.nreg 140256
  · obtain ⟨c', k, ex, hk, v1, v2⟩ := auto outside
    exact ⟨c', _, e₀ ;; .ifLtN_true t1 ex, by omega, v1, v2⟩
  by_cases t2 : c₁.nreg 120006 < c₁.nreg 140351
  swap
  · obtain ⟨c', k, ex, hk, v1, v2⟩ := auto outside
    exact ⟨c', _, e₀ ;; .ifLtN_false t1 (.ifLtN_false t2 ex), by omega, v1, v2⟩
  -- inside the block
  have e₁ := Exec.subN (P := P) w₁ 140352 120006 140256
  set c₂ := { c₁ with nreg := upd c₁.nreg 140352 (c₁.nreg 120006 - c₁.nreg 140256) }
    with hc₂
  have w₂ := e₁.wb_right
  have g₂ : keeps c₂ c₁ [140352] := by grind
  have q52 : c₂.nreg 140352 = e' - x0 := by grind
  have r50 := (auto g₂ 140250).trans q50
  have r57 := (auto g₂ 140257).trans q57
  have r58 := (auto g₂ 140258).trans q58
  have r06 := (auto g₂ 120006).trans q06
  have r36 := (auto g₂ 140236).trans q36
  have rK := (auto g₂ K1).trans qK
  unfold k1Out
  rwd [ite_eq_left]
  rcases hdir with rfl | rfl
  · -- upward
    rw [ite_eq_left rfl]
    obtain ⟨c₃, k₃, e₃, hk₃, s53, s54, g₃⟩ : runsEq P W (block [.addN 140353 140250 140352,
        .addN 140354 120006 K1]) c₂ 2 c₃,
      c₃.nreg 140353 = p₀ + (e' - x0) ∧
        c₃.nreg 140354 = e' + 1 ∧ keeps c₃ c₂ [140353, 140354] := by
      have ea := auto Exec.addN (P := P) w₂ 140353 140250 140352
      have eb := auto Exec.addN (P := P) ea.wb_right 140354 120006 K1
      refine ⟨_, _, Exec.block_cons ea (Exec.block_cons eb (Exec.block_nil eb.wb_right)), rfl,
        by grind⟩
    have s36 : c₃.nreg 140236 = h := by grind
    have sK : c₃.nreg K1 = 1 := by grind
    obtain ⟨c', k, ex, hk, v1, v2⟩ := ifEq_exec (b := 140354) c₃
      (R := fun c' => c'.nreg 140225 = (if h = e' + 1 then (⟨p₀ + (e' - x0) + 1, 0⟩ : WPos)
          else ⟨p₀ + (e' - x0), h + 1⟩).edge ∧
        c'.nreg 140226 = (if h = e' + 1 then (⟨p₀ + (e' - x0) + 1, 0⟩ : WPos)
          else ⟨p₀ + (e' - x0), h + 1⟩).hgt)
      (fun he => by
        rw [s36, s54] at he
        have ea' := auto Exec.addN (P := P) e₃.wb_right 140225 140353 K1
        exact ⟨_, _, wpos_exec ea' (Exec.constN ea'.wb_right 140226 0 (Nat.zero_le _)), le_rfl, by grind⟩)
      fun he => by
        rw [s36, s54] at he
        have ea' := Exec.copyN (P := P) e₃.wb_right 140225 140353
        exact ⟨_, _, wpos_exec ea' (auto Exec.addN ea'.wb_right 140226 140236 K1), le_rfl, by grind⟩
    exact ⟨c', _, e₀ ;; .ifLtN_false t1 (.ifLtN_true t2 (e₁ ;; auto .ifLtN_false
      _ (e₃ ;; ex))), by omega, v1, v2⟩
  · -- downward
    rw_ite_eq_right_2
    obtain ⟨c₃, k₃, e₃, hk₃⟩ : runsEq P W (block [.subN 140353 140258 K1,
        .subN 140353 140353 140352, .addN 140353 140250 140353]) c₂ 3 c₃,
      c₃.nreg 140353 = p₀ + (w - 1 - (e' - x0)) ∧
        keeps c₃ c₂ [140353] := by
      have ea := Exec.subN (P := P) w₂ 140353 140258 K1
      have eb := Exec.subN (P := P) ea.wb_right 140353 140353 140352
      have ec := auto Exec.addN (P := P) eb.wb_right 140353 140250 140353
      refine ⟨_, _, Exec.block_cons ea (Exec.block_cons eb (Exec.block_cons ec
        (Exec.block_nil ec.wb_right))), rfl, ?_, by grind⟩
      grind
    have s36 : c₃.nreg 140236 = h := by grind
    have s06 : c₃.nreg 120006 = e' := by grind
    have sK : c₃.nreg K1 = 1 := by grind
    obtain ⟨c', k, ex, hk, v1, v2⟩ := ifEq_exec (b := 120006) c₃
      (R := fun c' => c'.nreg 140225 = (if h = e' then (⟨p₀ + (w - 1 - (e' - x0)) + 1, 0⟩ : WPos)
          else ⟨p₀ + (w - 1 - (e' - x0)), h + 1⟩).edge ∧
        c'.nreg 140226 = (if h = e' then (⟨p₀ + (w - 1 - (e' - x0)) + 1, 0⟩ : WPos)
          else ⟨p₀ + (w - 1 - (e' - x0)), h + 1⟩).hgt)
      (fun he => by
        rw [s36, s06] at he
        have ea' := auto Exec.addN (P := P) e₃.wb_right 140225 140353 K1
        exact ⟨_, _, wpos_exec ea' (Exec.constN ea'.wb_right 140226 0 (Nat.zero_le _)), le_rfl, by grind⟩)
      fun he => by
        rw [s36, s06] at he
        have ea' := Exec.copyN (P := P) e₃.wb_right 140225 140353
        exact ⟨_, _, wpos_exec ea' (auto Exec.addN ea'.wb_right 140226 140236 K1), le_rfl, by grind⟩
    exact ⟨c', _, e₀ ;; .ifLtN_false t1 (.ifLtN_true t2 (e₁ ;; auto .ifLtN_true
      _ (e₃ ;; ex))), by omega, v1, v2⟩
