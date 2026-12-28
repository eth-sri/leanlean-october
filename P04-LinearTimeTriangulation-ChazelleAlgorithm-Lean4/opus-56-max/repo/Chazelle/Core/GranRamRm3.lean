module

public import Chazelle.Auto
public import Chazelle.Core.GranRamRm2

/-!
# WP-F, RAM part 8: the removal on the RAM

`rmStmt = gather; relabel; write back; tail; ring` executes `St.remove c μ` (`rm_exec`): from a
machine state `MS` of `st` with the chord `c` on top of the worklist, its classes, degrees,
positions, death bits and merged weight in registers, it reaches a machine state of
`st.remove c μ`.
-/

namespace Chazelle.Core.Gran

open Machine Programs

@[expose] public section

variable {W A₀ cc μ : ℕ}

/-- **The removal.** -/
def rmStmt : Stmt := gatherStmt ;; relStmt ;; wbStmt ;; tailStmt ;; ringStmt

/-- The registers the removal writes. -/
def Brm2 (r : ℕ) : Bool := Brm r || decide (r = 90050) || decide (r = 90051)

attribute [grind =] Brm2

theorem wrS_rm : wrS Brm2 rmStmt = true := by decide

theorem optUnl_eq (S : St) (b : Bool) (j : ℕ) : S.optUnl b j =
    { S with nxt := if b then (St.unl (S.nxt, S.prv) j).1 else S.nxt,
             prv := if b then (St.unl (S.nxt, S.prv) j).2 else S.prv } := by
  cases b <;> rfl

theorem rm_exec {P : Polygon} {E : Env} {d : Dm} {m₀ : ℕ → ℕ} {c : Config}
    {st : St} (hE : E.Good) (hM : MS W E d A₀ m₀ c st) (hI : Inv E st) (hD : DimOK E d W)
    (hA : A₀ ≤ d.b0) (hc : cc ∈ st.L E) (_htop : 0 < st.top)
    (hlow : st.deg (st.s0 cc) < 3 ∨ st.deg (st.s1 cc) < 3) (hI' : Inv E (st.remove cc μ))
    (h62 : c.nreg 90062 = cc) (h64 : c.nreg 90064 = st.s0 cc) (h65 : c.nreg 90065 = st.s1 cc)
    (h66 : c.nreg 90066 = st.deg (st.s0 cc)) (h67 : c.nreg 90067 = st.deg (st.s1 cc))
    (h68 : c.nreg 90068 = st.nd0 cc) (h69 : c.nreg 90069 = st.nd1 cc)
    (h72 : c.nreg 90072 = bit (decide (st.cnt (st.nd0 cc) = 1)))
    (h73 : c.nreg 90073 = bit (decide (st.cnt (st.nd1 cc) = 1)))
    (h78 : c.nreg 90078 = μ) :
    runs P W rmStmt c (60 * E.D + 65) c', MS W E d A₀ m₀ c' (st.remove cc μ) ∧
      FrameS Brm2 c c' := by
  suffices hh : ∃ c' k, Exec P W rmStmt c c' k ∧ k ≤ 60 * E.D + 65 ∧
      (WordsBounded W c' → FrameS Brm2 c c' → MS W E d A₀ m₀ c' (st.remove cc μ)) by
    obtain ⟨c', k, e, h1, h2⟩ := hh
    have F := exec_frameS e wrS_rm
    exact ⟨c', k, e, h1, h2 e.wb_right F, F⟩
  obtain ⟨y1⟩ := d.lay
  have yN : d.oNd0 = 3 * d.K := rfl
  obtain ⟨P', hs⟩ := hI.split hE hc
  obtain ⟨hX, hY, -, htouch⟩ := hI.sides cc hc
  obtain ⟨hXr⟩ := hI.cl_mem hE hc
  have clY := hI.cls _ ⟨cc, hc, Or.inr rfl⟩
  have hlen := newEx_le hE hI hc hs hlow
  have hfY : ((st.exl (st.s1 cc)).filter (· != cc)).length + 1 = st.deg (st.s1 cc) := by
    rw [← clY.2.2.1.erase_eq_filter, List.length_erase_of_mem (auto (exl_Y hE hI hc cc).2), exl_length]
    grind [St.exl]
  have hcap : st.top - 1 + (st.newEx cc).length ≤ d.cap := by
    have := hI'.topLe
    simp only [St.remove] at this
    have e : d.cap = E.K + E.D * E.K := by unfold Dm.cap; rw [hD.K, hD.D]
    omega
  -- gather
  obtain ⟨c₁, k₁, e₁, hk₁, g100, g103, g104, gtmp, gmem, gF⟩ := gather_exec (P := P) hM.wb hM.cst hM.enc hD
    hX hY (hI.cls _ ⟨cc, hc, Or.inl rfl⟩).2.2.2.2 clY.2.2.2.2 (by grind [St.newEx]) h62 h64 h65 h66 h67
  have g₁ := gF.1
  have hC₁ : Cst c₁ E d := auto hM.cst.frame
  obtain ⟨c₂, k₂, e₂, hk₂, E₂, r₂, m₂, F₂⟩ := auto relStmt_exec (P := P) e₁.wb_right hC₁ (auto hM.enc.mem_congr) hD hY
    clY.2.2.2.2 clY.2.2.1 fun i hi => ((clY.2.2.2.1 i).1 hi).1.1
  have hC₂ : Cst c₂ E d := auto hC₁.frame
  -- write back
  obtain ⟨c₃, k₃, e₃, hk₃, E₃, w108, r₃, m₃, F₃⟩ := auto wbStmt_exec (P := P) e₂.wb_right hC₂ E₂ hD hX hlen hcap
    (by grind [St.newEx])
    _
    (by rwd [r₂, g₁, hM.top])
    (by grind [St.newEx])
  have hC₃ : Cst c₃ E d := auto hC₂.frame
  have R₃ : agreesOn r c₃ c, r < 90100 := by grind
  -- tail
  obtain ⟨c₄, k₄, e₄, hk₄, E₄, t50, t51, r₄, m₄⟩ := auto tailStmt_exec (P := P)
    (μ := μ) e₃.wb_right hC₃ E₃ hD hX hc.1 hcap _
    _
    (by grind [St.newEx])
  have hC₄ : Cst c₄ E d := auto hC₃.frame
  have hn0 := (hI.stat.nd0 cc hc.1).1
  have hn1 := (hI.stat.nd1 cc hc.1).1
  obtain ⟨⟨a0, -⟩, ⟨b0', -⟩⟩ := hI.ring _ hn0 (auto (hI.lv_iff hn0).2)
  obtain ⟨⟨a1, -⟩, ⟨b1', -⟩⟩ := hI.ring _ hn1 (auto (hI.lv_iff hn1).2)
  rw [← hD.A] at hn0 hn1 a0 b0' a1 b1'
  obtain ⟨c₅, k₅, e₅, hk₅, E₅, r₅, m₅⟩ := auto ringStmt_exec (P := P) e₄.wb_right hC₄ E₄ hD _
    _
    (by grind [St.tl, St.rel, St.wb])
    (by grind [St.tl, St.rel, St.wb]) hn0 hn1 (hI.nd_ne hE hc)
    ⟨a0, b0'⟩ ⟨a1, b1'⟩
  refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, by omega, fun hw₅ F => ?_⟩
  refine ⟨hw₅, hC₄.frame fun r hr _ => auto r₅ r, ?_, ?_, ?_, ?_⟩
  · -- the encoding of the removed state
    refine E₅.st_congr (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_) (fun i _ => ?_)
      (fun i _ => ?_) (fun x _ => ?_) (fun x _ => ?_) (fun x t _ _ => ?_) (fun j _ => ?_)
      (fun j _ => ?_) (fun j _ => ?_) (fun j _ => ?_) (fun j _ => ?_) (fun t _ => ?_) <;>
      simp only [St.remove, St.rg, St.tl, St.wb, St.rel, optUnl_eq, St.newEx, St.ring2]
    · by_cases h1 : st.cnt (st.nd0 cc) = 1 <;> by_cases h2 : st.cnt (st.nd1 cc) = 1 <;>
        simp [h1, h2]
    · by_cases h1 : st.cnt (st.nd0 cc) = 1 <;> by_cases h2 : st.cnt (st.nd1 cc) = 1 <;>
        simp [h1, h2]
  · grind [St.remove]
  · rwd [r₅, t51, R₃, hM.nlive]; rfl
  · intro a ha
    rwd [m₅, m₄, m₃, m₂,
      gmem, hM.low a ha]
