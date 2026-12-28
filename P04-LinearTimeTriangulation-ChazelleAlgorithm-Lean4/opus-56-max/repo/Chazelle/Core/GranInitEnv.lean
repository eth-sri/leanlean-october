module

public import Chazelle.Auto
public import Chazelle.Core.GranNFBounds

/-!
# WP-F, init part 12: the environment of a run

From the descriptor of the model and a valid normal form: the environment `envOf` (kind and
chain length read from the descriptor), its hypotheses `Env.Good` (`envOf_good`), the number of
counted edges computed by the header (`szOf_eq`), and the correctness of the static arrays
(`statOK_of`).
-/

namespace Chazelle.Core.Gran

@[expose] public section

variable {P : Polygon} {mem : ℕ → ℕ} {MD γ D E W : ℕ} {M : Model} {N : NF} {reg : ℕ → Set Point}

/-- The environment of a run. -/
noncomputable def envOf (M : Model) (P : Polygon) (N : NF) (reg : ℕ → Set Point) (γ D kind m : ℕ) :
    Env := ⟨M, P.sheared, N, reg, γ, D, decide (kind = 0), m⟩

/-- The model kind and chain length read from a descriptor describe the counted edges. -/
theorem desc_count
    (h : ModelDescAt mem MD P.sheared M) :
    CountDesc M (decide (mem MD = 0)) (mem (MD + 3)) ∧
      (decide (mem MD = 0) = true → M.W.n = 2 * mem (MD + 3) + 7) ∧
      szOf P (mem MD) (mem (MD + 3)) = cntIn (decide (mem MD = 0)) (mem (MD + 3)) 0 M.W.n := by
  rcases h with ⟨h0, H, C, hC, rfl⟩ | ⟨h1, -, rfl⟩
  · have hn : C.model.W.n = 2 * C.m + 7 := C.sideWalk_n C.sideBeta
    rw [hC.2.2.2.1, h0]
    simp only [decide_true]
    refine ⟨⟨by omega, fun p hp => ?_⟩, fun _ => hn, ?_⟩
    all_goals grind [szOf, Chain.model, cntIn]
  · rw [h1]
    simp only [show 1 ≠ 0 by decide, decide_false]
    refine ⟨⟨by grind, fun p hp => ?_⟩, by grind, ?_⟩
    all_goals grind [shear, Polygon.sheared, Polygon.n, szOf, Polygon.interiorModel, cntIn, Polygon.interiorWalk]

section
variable (hMD : ModelDescAt mem MD P.sheared M)
include hMD

/-- **The environment satisfies its hypotheses.** -/
theorem envOf_good
    (hGM : M.GoodModel)
    (hNF : M.IsNF P.sheared N) (hRC : RegionCorr M P.sheared N reg)
    (hCS : ChordSidesOK M P.sheared N reg) (hRO : RegionsOK M P.sheared N reg)
    (hne : (N.F M P.sheared).Nonempty) :
    (envOf M P N reg γ D (mem MD) (mem (MD + 3))).Good := by
  obtain ⟨hcd, hn, -⟩ := desc_count hMD
  exact ⟨walkAx_of_goodModel hGM, hGM, hNF, hRC, hCS, hRO, hne, hcd, hn⟩

theorem envOf_sz :
    (envOf M P N reg γ D (mem MD) (mem (MD + 3))).sz = szOf P (mem MD) (mem (MD + 3)) :=
  (desc_count hMD).2.2.symm

end

section
variable (hwf : ModelDescWF P E mem MD) (h : ModelDescAt mem MD P.sheared M)
include hwf h

/-- The chain length of a well-formed chain descriptor is below `64 n`. -/
theorem chain_m_le
    (h0 : mem MD = 0) :
    mem (MD + 3) ≤ 64 * P.n := by
  rcases h with ⟨-, H, C, hC, rfl⟩ | ⟨h1, -⟩
  · obtain ⟨hl, hwfH, -⟩ := (hwf.2 h0).2 H C hC
    have := auto NFLoc.chain_n_le
    have hm : mem (MD + 3) = C.m := hC.2.2.2.1
    have := C.m_lt
    omega
  omega

/-- The number of counted edges is below the word bound. -/
theorem szOf_le
    (hW : hostWords P.n ≤ W) : szOf P (mem MD) (mem (MD + 3)) ≤ W := by
  unfold szOf hostWords at *
  split_ifs with h0
  · have := auto chain_m_le; omega
  omega
