module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoCand1ShrSpec
public import Chazelle.Core.SweepIoCand1L

/-!
# The sweep RAM (WP-D), answers: the shared-vertex step of a side-1 query

`shrB sh`: the arrival position of the shared vertex in the walk of the model of `C₁`
(`callArr (sw 20) (sw 46) K0 qD shO`, outputs `shO … shO + 2 = sw 4840 … 4842`), then the local
hit in the model of `C₁` at `(shO + 1, qH)` with tag `0` (`Cand1.lhs`).  The arrival exists
(`freeAt_left_of`, `freeAt_iff_arr`), so the flag is `1`; `Cand1.lhGeo_arr` gives `LHGeo`, so the
first hit of `C₁` is a candidate after the local hit.

**`shrStep : ShrStepSpec`**.
-/

namespace Chazelle.Core.SweepIo

open Machine SweepRam
open Chazelle.Visibility (rayPt)

@[expose] public section

/-- The outputs of the arrival of the shared vertex (`shO`, `shO + 1`, `shO + 2`). -/
def shO : ℕ := sw 4840

attribute [grind =] shO

/-- **The shared-vertex step.** -/
def shrB (sh : Stmt) : Stmt :=
  callArr (sw 20) (sw 46) K0 qD shO ;; Cand1.lhs (sw 30) (sw 3) (sw 33) (shO + 1) 0 sh

set_option maxHeartbeats 4000000 in
/-- **The shared-vertex step of a side-1 query.** -/
theorem shrStep : ShrStepSpec := by
  refine ⟨shrB, 35007, ?_⟩
  intro sh Bs F X Ok hsh hBs hXl P W c₀ c J H N₁ N₂ E L hA hI hq1 hqn hqh hfree hbL hacc hroom
  set σ := dirOf (c.nreg qD) with hσdef
  obtain_h45
  have h46 : c.nreg (sw 46) = cstL J 1 := by
    rw [auto hI.hin]; grind
  have k0 := (hA.hK.fix hI).1
  obtain ⟨hlt, hpp0, hpos0⟩ := Cand1.shared_posL hA.hP P.sheared P.n
  have hsL := J.shared_mem_left
  have hsT := J.left.snd_le_top_of_mem_set hsL
  have hyR : |J.shared.2| < J.left.radius := by
    exact (Cand1.abs_lt_whole J.shared_mem_right).2
  have hctx := AEnv.ctxL hA hI
  have hlK : 8 ≤ Cand1.lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) := by
    grind
  -- the arrival position of the shared vertex
  refine (IRS.seq (auto callArr_irs) ?_).mono le_rfl fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' ⟨hArr, fr1, hal1, hm1⟩
  rw [h46, k0] at hArr
  unfold ArrAt at hArr
  rw [hpos0] at hArr
  obtain ⟨-, hon, hoff⟩ := hArr
  have fr1' : agreesOn r c₁ c, 240000 ≤ r → r < 250000 → (r < shO ∨ shO + 2 < r) :=
    fun r h1 h2 h3 => auto fr1 r (not_oracle_sw h1 h2)
  have qD1 : c₁.nreg qD = c.nreg qD := by grind
  have qH1 : c₁.nreg qH = c.nreg qH := by grind
  obtain ⟨p, t, harr⟩ := (freeAt_iff_arr J.left hctx.2.2.2.2.1 (by grind [dirOf]) (Or.inl hsL)).1 (freeAt_left_of J hsT hfree)
  obtain ⟨hpn, -, harr'⟩ := auto hon
  obtain ⟨hgeo, hposx, hparx⟩ := auto Cand1.lhGeo_arr harr' _ hqh hsT rfl
  rw [Nat.sub_add_cancel hq1] at hgeo hposx hparx
  obtain ⟨-, ht0, ht1, -⟩ := harr'
  refine (Cand1.lhsL_irs hsh hBs hXl hA (by grind)
    hI₁ hpn (by grind [Core.Model.ProperPos]) (by grind) hyR (by
      have hc := auto posClass_of (Q := P.sheared) (x := ⟨c₁.nreg (shO + 1), c.nreg qH⟩)
      grind [PosClass]) (by
      rw [qD1]
      exact hacc.transport fun i hi => auto fr1') (by norm_num) (by simp [Merge.Junction.ModB, hbL]) (radius_left J)
    (by omega)).mono le_rfl ?_
  rintro c' ⟨⟨L', a', s', g', geo'⟩, fr, hal, hm⟩
  rw [qD1] at a' g' geo'
  refine ⟨⟨L', a', s', g', by grind⟩,
    fun r hr0 hr1 hr2 hr3 hr4 => ?_, hal1.trans hal, fun a ha => ?_⟩
  · rw [fr r hr0 (by unfold LHW sw at *; omega) hr4]
    exact auto fr1 r
  · rwd [hm, hm1 a ha]
