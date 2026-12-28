module

public import Chazelle.Auto
public import Chazelle.Core.OracleQueryCost

/-!
# Lemma 3.6 (WP-H), part 28: the query meets its specification

`query_meets`: the query `qry` meets the query clause of `OracleIface.Valid` for the structure
predicate `OAt`, any bands containing `bSign`, `bLocate`, `bOQuery`, and any cost constant
`κ ≥ κq`.
-/

namespace Chazelle.Core.OracleR

open Programs WalkKey NFLoc

@[expose] public section

variable {r κ : ℕ}

/-- A query origin in registers is determined by the registers. -/
theorem qOriginIn_unique {c : Config} {o o' : QOrigin} (h : QOriginIn c r o)
    (h' : QOriginIn c r o') : o = o' := by
  rcases o with (i | ⟨e, hh⟩) | hh <;> rcases o' with (i' | ⟨e', hh'⟩) | hh' <;>
    simp only [QOriginIn, Config.SymPtIn] at h h' <;>
    first
      | (exfalso; omega)
      | grind

/-- The registers written by the query lie in the bands `bSign`, `bLocate`, `bOQuery`. -/
theorem BQ_band (h : BQ r = true) : bandOf r = bSign ∨ bandOf r = bLocate ∨
    bandOf r = bOQuery := by
  unfold bandOf bSign bLocate bOQuery
  simp only [BQ, BLd, BRest, Bk, BCS, BP, BX2, BCP, BDg, BX, BMain, BD, BN, BA, BW, BE, BT, BPo,
    BCa, BL, Bdir, Bloc, Bcmp, BC, Bool.or_eq_true, decide_eq_true_eq] at h
  omega

/-- **The query meets its specification.** -/
theorem query_meets {bands : Finset ℕ} (hb : bSign ∈ bands ∧ bLocate ∈ bands ∧ bOQuery ∈ bands)
 (hκ : κq ≤ κ) :
    Meets qry bands
      (fun P W c => P.GoodEnv ∧ hostWords P.n ≤ W ∧ OAt P c.nmem (rd c bOQuery 0) ∧
        ∃ o, o.Lt P.n ∧ QOriginIn c (bandReg bOQuery 1) o)
      (fun P c c' => ∀ H C o,
        ChainDescAt c.nmem (c.nmem (rd c bOQuery 0)) P.sheared H C →
        QOriginIn c (bandReg bOQuery 1) o →
          let z := o.eval P.sheared C (dirOf (rd c bOQuery 4))
          (rd c' bOQuery 5 = 1 → ∃ t, FirstHit C.set z (dirOf (rd c bOQuery 4)) t ∧
            rd c' bOQuery 6 < P.n ∧
            Visibility.rayPt z (dirOf (rd c bOQuery 4)) t ∈ P.sheared.edge (rd c' bOQuery 6)) ∧
          (rd c' bOQuery 5 ≠ 1 → NoHit C.set z (dirOf (rd c bOQuery 4))))
      (fun _ c => ⌈κ * ((c.nmem (rd c bOQuery 0 + 2)) ^ ((1 : ℝ) / 3) *
        ((c.nmem (c.nmem (rd c bOQuery 0) + 2) : ℝ) + 1) ^ ((2 : ℝ) / 3) + 1)⌉₊) := by
  intro P W c hw ⟨hG, hHW, ⟨E, hE, hOE, hrob⟩, o, hol, ho⟩ _
  set O := rd c bOQuery 0 with hOdef
  obtain ⟨V, H, C, N, B, k, hA⟩ := hrob.holds
  have hn : 1 ≤ P.n := by
    have := C.add_one_le; rw [hA.CQ, show P.sheared.n = P.n from shear_n _ _] at this; omega
  obtain ⟨c', k', ex, hk, hf, hans⟩ := auto qry_exec hG _ hA (by rw [← hE]; exact hw.2 _) hHW c hw rfl rfl ho hol
    (NC := NCof (min (c.nmem (O + 2)) (2 * V.m + 7)))
    (fun u _ => (hA.withQ o _).nodeCost_le hA.simple)
    fun u _ => (hA.withQ o _).clusSize_le _
  refine ⟨c', k', ex, ?_, ?_, frame_of_frameB hf (fun r hr => ⟨?_, ?_⟩) k'⟩
  · -- the cost
    beta_reduce
    have hc := hA.qcost_le
    have hk' : k' ≤ ((100 + (715 * V.L + 700 + dstarCost c.nmem V +
        4 * candCost V (NCof (min (c.nmem (O + 2)) (2 * V.m + 7))) (8 * k ^ 2) + 500) : ℕ) : ℝ) := by
      exact_mod_cast hk
    rw [show c.nmem (c.nmem (rd c bOQuery 0) + 2) = V.m by rw [hA.lD, hA.dm]]
    have hG0 : 0 ≤ (c.nmem (O + 2)) ^ ((1 : ℝ) / 3) * ((V.m : ℝ) + 1) ^ ((2 : ℝ) / 3) + 1 :=
      by positivity
    have hκR : (κq : ℝ) ≤ κ := by exact_mod_cast hκ
    have : k' ≤ κ * ((c.nmem (O + 2)) ^ ((1 : ℝ) / 3) *
        ((V.m : ℝ) + 1) ^ ((2 : ℝ) / 3) + 1) := by nlinarith
    exact_mod_cast this.trans (Nat.le_ceil _)
  · -- the answer
    intro H' C' o' hC' ho'
    have hCC := NFLoc.chain_eq_of_desc hC' (by rw [hA.lD]; exact hA.desc)
    have hoo := qOriginIn_unique ho' ho
    subst hCC hoo
    exact hans
  · grind [BQ_band]
  · rintro rfl; simp [BQ, BLd, BRest, Bk, BCS, BP, BX2, BCP, BDg, BX, BMain, BD, BN, BA, BW, BE,
      BT, BPo, BCa, BL, Bdir, Bloc, Bcmp, BC, ALLOC] at hr
