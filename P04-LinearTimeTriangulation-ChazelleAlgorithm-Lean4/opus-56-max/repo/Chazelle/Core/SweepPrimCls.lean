module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepPrimLeft

/-!
# Sweep RAM primitives (WP-D2), part 9: classifying a walk position

`classify boxK vtxK intK` is the common skeleton of the primitives that take a walk position
`x = (e, h)` of `chainModel C` (`leftSec`, `arrivalPos`, `absKey`): it computes the direction
code of the edge `e` (`dirAt`) and decides whether `x` lies on the box block (`e < 6`, then inside
its edge), at a tour vertex (`param x = 0`), or inside an edge of the tour or of the up-slit edge,
and continues with `boxK`, `vtxK` or `intK` (`classify_exec`, in continuation-passing style).
-/

namespace Chazelle.Core.SweepPrim

open Machine Machine.Stmt Programs SignK WalkKey
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {W Kb Kv Ki : ℕ}

/-- **The classification skeleton.** -/
def classify (boxK vtxK intK : Stmt) : Stmt :=
  .instr (.copyN 50002 50201) ;; dirAt ;;
    .ifLtN 50201 50081 boxK
      (.ifLtN 50202 50032 vtxK
        (.ifLtN 10502 50032 vtxK
          (.instr (.subN 50120 50201 50081) ;; tvLoad 50133 ;;
            block [.constN 50160 0, .subN 50161 50202 50032] ;;
              kbit 50133 50160 50133 1 50170 ;; kbit 50160 50133 50160 1 50171 ;;
                .ifLtN 50170 50032 (.ifLtN 50171 50032 vtxK intK) intK)))

set_option hygiene false

local macro "obtain_c_11" : tactic => `(tactic| (
    obtain ⟨c', k, ex, hk, b⟩ := auto hvtx c₂ hE₂ g₂ _
      (auto (param_eq_zero_iff _ _ _).2)))

/-- **Execution of the classification**: the continuation of the case of `x` runs from a
configuration with the chain environment and the inputs `50200 … 50209`. -/
theorem classify_exec {P : Polygon} {H : Host} {C : Chain} {boxK vtxK intK : Stmt}
 {R : Config → Prop} (c₀ c : Config) (hE : CEnv P W H C c)
    (hinp : agreesOn r c c₀, 50200 ≤ r → r < 50210)
    (hen : c₀.nreg 50201 < C.model.W.n)
    (hp0 : 0 ≤ C.model.param P.sheared ⟨c₀.nreg 50201, c₀.nreg 50202⟩)
    (hhn : c₀.nreg 50202 ≤ P.n)
    (hy : |(C.model.pos P.sheared ⟨c₀.nreg 50201, c₀.nreg 50202⟩).2| < C.radius)
    (hbox : ∀ c₂ : Config, CEnv P W H C c₂ →
      (agreesOn r c₂ c₀, 50200 ≤ r → r < 50210) →
      c₂.nreg 10502 = dirCode C.model (c₀.nreg 50201) → c₀.nreg 50201 < 6 →
      0 < C.model.param P.sheared ⟨c₀.nreg 50201, c₀.nreg 50202⟩ →
      runs P W boxK c₂ Kb c', R c')
    (hvtx : ∀ c₂ : Config, CEnv P W H C c₂ →
      (agreesOn r c₂ c₀, 50200 ≤ r → r < 50210) → 6 ≤ c₀.nreg 50201 →
      C.model.param P.sheared ⟨c₀.nreg 50201, c₀.nreg 50202⟩ = 0 →
      runs P W vtxK c₂ Kv c', R c')
    (hint : ∀ c₂ : Config, CEnv P W H C c₂ →
      (agreesOn r c₂ c₀, 50200 ≤ r → r < 50210) →
      c₂.nreg 10502 = dirCode C.model (c₀.nreg 50201) → 6 ≤ c₀.nreg 50201 →
      0 < C.model.param P.sheared ⟨c₀.nreg 50201, c₀.nreg 50202⟩ →
      runs P W intK c₂ Ki c', R c') :
    runs P W (classify boxK vtxK intK) c (110 * H.length + 1200 + Kb + Kv + Ki) c', R c' := by
  have_i01
  set e := c₀.nreg 50201 with he_def
  set hc := c₀.nreg 50202 with hc_def
  set_M_2
  have_e₁
  have q01 := auto g₂ 50201
  have q02 := auto g₂ 50202
  by_cases hsm : e < 6
  · -- the box block
    obtain ⟨c', k, ex, hk, b⟩ := hbox c₂ hE₂ g₂ d₂ hsm (auto box_param_pos C)
    exact_c_6
  have_t1
  · obtain_c_11
    exact_c_5
  have_t2
  · have_hdir
    obtain_c_11
    exact_c_4
  have_t3
  set_c₃
  obtain_q60
  have lh : (SymPt.vtx (hc - 1)).Lt P.n := by show hc - 1 < P.n; omega
  have_ia₅
  obtain_c₆
  -- registers kept since `c₂`
  have g₇ : agreesOn r c₇ c₂, (50200 ≤ r ∧ r < 50210) ∨ r = 10502 := by
    intro r hr
    have hB : ∀ B : ℕ → Bool, (∀ j, 50200 ≤ j → j < 50210 → B j = false) → B 10502 = false →
        B r = false := by grind
    rwd [f₇.1 r (hB _ (by grind) (by decide)),
      f₆.1 r (hB _ (by grind) (by decide)),
      r₅, f₄.1 r (auto hB _ fun j h1 h2 => by interval_cases j <;> decide), hc₃]
    simp only
    rwd [upd_other]
  have_b70
  rw_vtx
  · rw_r32
    · rw_r32_2
      obtain ⟨c', k, ex, hk, b⟩ := auto hvtx c₇ hE₇ _ _
        (auto (param_eq_zero_iff _ _ _).2)
      exact_c
    · have_p71
      obtain ⟨c', k, ex, hk, b⟩ := auto hint c₇ hE₇ _ _ _
        (lt_of_le_of_ne hp0 fun h => by
          rcases_param_eq_zero_iff
          all_goals grind [dirCode])
      exact_c_2
  · have_p70
    obtain ⟨c', k, ex, hk, b⟩ := auto hint c₇ hE₇ _ _ _ (lt_of_le_of_ne hp0 fun h => by
        rcases_param_eq_zero_iff
        all_goals grind [dirCode])
    exact_c_3
