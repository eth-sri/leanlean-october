module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleShE

/-!
# WP-M (E7-B, RAM part 13): the set-up of the interior shooter

`frontI = saveS ; initI ; bitI ; originI`: the inputs of band `bShoot` saved in band `17`, the
constants, the host record `Host.whole n` at the entry allocator, the orientation bit, the
symbolic origin.  `frontI_exec`: the static environment `SEnv` holds for the query's `Stat`
(`statOf`), and the running best hit is empty.
-/

namespace Chazelle.Core.IOrc

open Machine Programs
open Chazelle.Visibility (rayPt)

@[expose] public section

/-- **The set-up of the interior shooter.** -/
def frontI : Stmt := saveS 140000 ;; (initI ;; bitI) ;; originI

/-- The static data of a query of the interior shooter. -/
noncomputable def statOf (P : Polygon) (c : Config) (o : Origin) : Stat :=
  ⟨c.nreg ALLOC, c.nmem, c.nreg 140013, c.nreg 140009, c.nreg 140001, c.nreg 140002,
    c.nreg 140003, c.nreg 140004, c.nreg 140008, oSym P.sheared o⟩

section exec

variable {P : Polygon} {W : ℕ} {O : OracleIface}

/-- **The set-up of the interior shooter.** -/
theorem frontI_exec (c : Config) (hw : WordsBounded W c) (hG : P.GoodEnv)
    (hHW : hostWords P.n ≤ W) (hX : O.gradeCtx.holds P c.nmem (c.nreg 140013) (c.nreg ALLOC))
    (hcap : c.nreg 140009 ≤ O.gradeCtx.cap P c.nmem (c.nreg 140013))
    (hwf : c.nreg 140000 + 6 ≤ c.nreg ALLOC)
    (hbit : c.nmem (c.nreg 140000 + 1) = 1 ↔ P.sheared.LeftInside) {o : Origin}
    (ho : c.OriginIn 140005 o) (hol : o.Lt P.n P.sheared.interiorModel)
    (hroom : c.nreg ALLOC + 8 ≤ W) :
    ∃ c' k, Exec P W frontI c c' k ∧ k ≤ 52 ∧ SEnv P W O (statOf P c o) c' ∧
      c'.nreg 170070 = 0 ∧ c'.nreg ALLOC = c.nreg ALLOC + 8 ∧ Frame ioBands c c' k := by
  have hn3 := Chazelle.Jordan.simple_three_le hG.1
  obtain ⟨c₁, e₁, a10, a13, ar, arr, am, arm⟩ := auto saveS_exec (P := P) 140000 _ c
  have aA : c₁.nreg ALLOC = c.nreg ALLOC := by grind
  have F₁ : Frame ioBands c c₁ 11 := by grind
  have hlow := ShootCut.grade_low hX
  have a0 : c₁.nreg 170000 = c.nreg 140000 := by grind
  have a13' : c₁.nreg 170013 = c.nreg 140013 := a13
  -- the constants and the host record
  obtain ⟨c₂, k₂, e₂, hk₂, hk₂', b10, b11, b12, b18, b19, b16, b17, b14, b14', b15, bA, b70, bm0,
      bm1, bm2, bm3, bmlo, br, brr, brm, bo⟩ := auto initI_exec (P := P) c₁ e₁.wb_right
  have F₂ : Frame ioBands c₁ c₂ k₂ := by
    refine ⟨fun r hr ha => br r ?_, by grind, by omega,
      by grind, bo, by grind⟩
    intro hb
    apply_hr
  -- the origin
  obtain ⟨c₃, k₃, e₃, hk₃, s₃, r₃, m₃, rr₃, rm₃, o₃⟩ := auto originI_exec c₂ e₂.wb_right hn3 b11 b10 b12
    b18 b19 _ b14' (auto ShotList.originIn_copy)
  have F₃ := frameIO_of_frameB
    (B := fun r => decide (r = 170020 ∨ r = 170021 ∨ r = 170022 ∨ r = 170092 ∨ r = 170095 ∨
      r = 170096))
    (fun r hr => io_of_band (Or.inl (by simp at hr; omega)))
    ⟨fun r hr => auto r₃ r, by grind, m₃, rm₃, o₃⟩ k₃
  have g : agreesOn r c₃ c₁, ¬ BorgR r → ¬ BinitR r := by grind
  have gs : ∀ i, i < 10 → c₃.nreg (170000 + i) = c.nreg (140000 + i) := fun i hi => by
    rw [g _ (by unfold BorgR; omega) (by unfold BinitR; omega)]; grind
  have q := r₃
  have ex : Exec P W frontI c c₃ (11 + (k₂ + k₃)) := e₁ ;; e₂ ;; e₃
  have cA : c₃.nreg ALLOC = c.nreg ALLOC + 8 := by
    rw [q _ (by unfold BorgR ALLOC; omega), bA, aA]
  refine ⟨c₃, _, ex, by omega, ⟨hG, hHW, auto gs 1, auto gs 2,
    auto gs 3, auto gs 4, auto gs 8, auto gs 9,
    by rwa [auto g],
    by rw [auto q]; omega, by rw [auto q]; omega,
    by rw [auto q]; omega, by rw [auto q]; omega,
    by rw [auto q]; omega,
    by rw [auto q, b14, a0, am]; omega,
    by rw [auto q]; omega,
    by rw [auto q, b15, aA]; rfl,
    by rw [auto q, b16, a13', am]; rfl,
    by rw [auto q, b17, a13', am]; rfl, s₃,
    by grind [statOf],
    by grind [statOf],
    by grind [statOf],
    by grind [statOf],
    by grind [statOf],
    by grind [statOf], hX, hcap⟩,
    by rw [auto q]; omega, cA,
    auto ((F₁.trans F₂).trans F₃).mono (by simp)⟩
