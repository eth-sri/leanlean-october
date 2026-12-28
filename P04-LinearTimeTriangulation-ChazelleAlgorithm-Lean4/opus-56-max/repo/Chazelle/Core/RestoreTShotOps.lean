module

public import Chazelle.Core.ShotListG
public import Chazelle.Core.RestoreTDisp

/-!
# WP-E, the candidate test on the RAM: the shot wrapper's environment and key comparison

The candidate test shoots with the model-generic wrapper `ShotListG.shotListG` from the register
block `R = 84000` of band `bRestore`.  Its environment is the run invariant `TInv W c₀`, which
survives the wrapper's frames (`stable_tinv`), and its key comparison is the dispatching `gKey`
(`gKey_keyG`, from `gKey_ok`, with the register frame `BgK`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine.Stmt Programs SweepPrim SignK ShotList ShotListG

variable {q W : ℕ} {c₀ : Config}

/-- The register block of the candidate test's shots. -/
def RS0 : ℕ := 84000

attribute [grind =] RS0

theorem regsOK_RS0 : RegsOK RS0 := by unfold RegsOK RS0; omega

theorem band8_not_oracle (h1 : 80000 ≤ q) (h2 : q < 90000) : bandOf q ∉ oracleBands := by
  rw [band8 h1 h2]; decide

/-- **The run invariant survives the wrapper's frames.** -/
theorem stable_tinv {Bo : Finset ℕ} (hB8 : bRestore ∉ Bo) :
    Stable Bo W RS0 (TInv W c₀) := by
  intro c c' k hI hw' hf
  obtain ⟨r₁, -, m₁, -, -, a₁, -⟩ := hf
  have keep : agreesOn q c' c, 80000 ≤ q → q < 84000 := by grind
  refine ⟨hw', fun q h1 h2 => by rwd [keep]; exact hI.hin q h1 h2,
    le_trans hI.hA a₁, fun a ha => by rw [m₁ a (by have := hI.hA; omega)]; exact hI.hm a ha,
    by rwd [keep]; exact hI.h20,
    by rwd [keep]; exact hI.h21,
    by rwd [keep]; exact hI.h22,
    by rwd [keep]; exact hI.h23⟩

/-- The registers written by `gKey`. -/
def BgK (r : ℕ) : Bool := Bprim r || decide (50200 ≤ r ∧ r < 50210)

attribute [grind =] BgK

theorem opW_BgK : OpW BgK := fun r hr => by
  grind

theorem wr_gKey (a b d e : ℕ) : wr BgK (gKey a b d e) = true := by
  simp only [gKey, keyCmp, kcL, copies, wr, block, wrOK, show wr BgK offCmp = true from wr_mono wr_offCmp (by grind), show wr BgK (iKey a b d e) = true from wr_mono (wr_iKey a b d e) (by grind), List.map_cons, List.map_nil,
    Bool.and_true]
  decide

/-- **The key comparison of the test is a key comparison of the wrapper.** -/
theorem gKey_keyG {P : Polygon} {M : Model} {N : NF}
    (hE : TGood P W M N c₀) : KeyG P W M RS0 (TInv W c₀) gKey BgK 11010 := by
  intro a b d e ha hb hd he c hw hctx hx hxe hx0 hy hye hy0 hroom
  have inR : ∀ r, InB RS0 r → InR r := by grind
  obtain ⟨c', k, ex, hk, b1, -⟩ := gKey_ok a b d e (inR a ha) (inR b hb) (inR d hd) (inR e he)
    P W M N c₀ c hE hctx.1 ⟨hxe, hx, by grind⟩
    ⟨hye, hy, by grind⟩ hroom
  exact ⟨c', k, ex, hk, b1, exec_frameB ex (wr_gKey a b d e)⟩
