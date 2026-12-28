module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoS0CandInitStop

/-!
# The sweep RAM (WP-D), answers: the slot table of the side-0 candidates (the table loop)

`tbHit_irs`: a table entry with flag `1` (its end position, the class test, and for a regular
entry the search of its position and the write of its slot); `tbOne_irs`: a table entry;
`tbB_irs`: the two entries of a chord; `tbLoop_irs`: all chords.
-/

namespace Chazelle.Core.SweepIo

namespace S0C

open Machine Programs SweepRam Sweep SweepEv

@[expose] public section

variable {lsS : Stmt} {κL k s sr : ℕ}

/-- The cost of a table entry with flag `1`. -/
def kTb (κL TL : ℕ) : ℕ := 11141 + κL * (TL + 1)

attribute [grind =] kTb

section tab

variable {P : Polygon} {W : ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop} {J : Merge.Junction}
  {H : Host} {N₁ N₂ : NF} {Eb : ℕ} {c₀ c : Config} {rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
  {ls : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}

section
variable (hls : LSBody lsS κL) (e : IE P W X Ok J H N₁ N₂ Eb c₀ rs ls) (hI : IInv W c₀ c)
  (hB : c.nreg ipB = c₀.nreg ALLOC) (hAl : c₀.nreg ALLOC + 6 * c₀.nreg (sw 301) ≤ c.nreg ALLOC)
  (hM5 : c.nreg ipM5 = 2 * J.right.m + 5) (hM6 : c.nreg ipM6 = 6 + midT J.right)
include hls e hI hB hAl hM5 hM6

set_option maxHeartbeats 8000000 in
/-- **A table entry with flag `1`.** -/
theorem tbHit_irs
    (hk : c.nreg ipJ = k) (hkK : k < N₂.nChords) (hs : c.nreg ipS = s) (hs1 : s ≤ 1)
    (ha : c.nreg ipA = c₀.nreg (sw 302) + 3 * (2 * k + s))
    (hf : c.nmem (c₀.nreg (sw 302) + 3 * (2 * k + s)) = 1)
    (hS : SInv P J N₂ (c₀.nreg (sw 200)) (c₀.nreg (sw 300)) (c₀.nreg (sw 301))
      (c₀.nreg (sw 302)) (c₀.nreg ALLOC) c.nmem (c₀.nreg (sw 201)) (2 * k + s))
    (hroom : c.nreg ALLOC + kTb κL (c₀.nreg TLR) ≤ W) :
    IRS P W c₀ (tbHit lsS) c (kTb κL (c₀.nreg TLR)) (fun c' =>
      (agreesOn r c' c, PReg r) ∧ c.nreg ALLOC ≤ c'.nreg ALLOC ∧
      SInv P J N₂ (c₀.nreg (sw 200)) (c₀.nreg (sw 300)) (c₀.nreg (sw 301))
        (c₀.nreg (sw 302)) (c₀.nreg ALLOC) c'.nmem (c₀.nreg (sw 201)) (2 * k + s + 1)) := by
  set_AS
  set AT := c₀.nreg (sw 302) with hATd
  set B := c₀.nreg ALLOC with hBd
  set j := 2 * k + s with hjd
  have hst := e.hA.hstops
  have hlog := e.hA.hlog
  have htw := e.hA.htabw
  simp only [rd_sw] at hst hlog htw
  have hAc := hI.hA
  have hWc := hI.hw.1 ALLOC
  have_mc
  have hj : j < 2 * N₂.nChords := by omega
  have od := e.odc (m := c.nmem) hI.hm
  simp only [rd_sw] at od
  obtain ⟨-, hpw⟩ := od.tw j hj
  unfold tbHit
  -- the chord and the end
  refine IRS.seq (K₁ := 2) (K₂ := kTb κL (c₀.nreg TLR) - 2) (IRS.block (P := P) [.copyN oK ipJ, .copyN oS ipS] hI (by
      simp [okB, okI, oK, oS, sw, IScr])) ?_ |>.mono
    (by unfold kTb; omega) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' rfl
  set c₁ : Config := { c with nreg := regB c.nmem [.copyN oK ipJ, .copyN oS ipS] c.nreg }
    with hc₁
  have v1 : keeps c₁ c [oK, oS] := fun r h1 h2 => by
    simp only [hc₁, regB, regI]; rw [auto upd_other, auto upd_other]
  have vK : c₁.nreg oK = k := by
    simp only [hc₁, regB, regI]; rw [upd_other _ _ _ (by unfold oK oS sw; omega), upd_same, hk]
  have vS : c₁.nreg oS = s := by
    simp only [hc₁, regB, regI]; rw [upd_same, upd_other _ _ _ (by unfold oK ipS sw; omega), hs]
  refine IRS.seq (K₁ := 11100) (K₂ := kTb κL (c₀.nreg TLR) - 2 - 11100)
    (orgHead_irs hI₁ e.hA.hK (e.hA.ctxR hI₁) e.hA.hNF₂ (e.nw hI₁) le_rfl
      (by rw [vK]; exact hkK) (by rw [vS]; exact hs1) (by unfold kTb at hroom; omega)) ?_ |>.mono
    (by unfold kTb; omega) fun _ h => h
  rintro c₂ hI₂ hA₂ hA₂' ⟨-, -, -, -, vE, vC, -, -, fr₂, hAl₂, hm₂⟩
  rw [vK, vS] at vE vC
  have k21 : agreesOn r c₂ c, bandOf r ∉ oracleBands → (r < sw 2200 ∨ sw 2217 < r) → r ≠ ALLOC := fun r h1 h2 h3 =>
    (fr₂ r h1 (by unfold sw at *; omega) h3).trans
      (v1 r (by unfold oK sw at *; omega) (by unfold oS sw at *; omega))
  refine IRS.seq (K₁ := 19) (K₂ := kTb κL (c₀.nreg TLR) - 2 - 11100 - 19) (cls_irs hI₂ (e.hA.hK.fix hI₂)) ?_
    |>.mono (by unfold kTb; omega) fun _ h => h
  rintro c₃ hI₃ hA₃ hA₃' ⟨vV, vV1, fr₃, hm₃⟩
  have e6 : c₂.nreg ipM6 = 6 + midT J.right :=
    (k21 _ (not_oracle_sw (by unfold ipM6 sw; omega) (by unfold ipM6 sw; omega))
      (by unfold ipM6 sw; omega) (by unfold ipM6 ALLOC sw; omega)).trans hM6
  have e41 : c₂.nreg (sw 41) = cstR J 1 := (auto e.fix hI₂ (k := 41)).trans e.st0.2.1
  rw [(k21 _ (not_oracle_sw (by unfold ipM5 sw; omega) (by unfold ipM5 sw; omega))
        (by unfold ipM5 sw; omega) (by unfold ipM5 ALLOC sw; omega)).trans hM5, e6, e41, vE, vC, ← valid_test e.hA.hP e.hA.hNF₂ hkK hs1] at vV
  have k3 : agreesOn r c₃ c, bandOf r ∉ oracleBands → (r < sw 2200 ∨ sw 2217 < r) → r ≠ ALLOC → r ≠ ipV := fun r h1 h2 h3 h4 => (fr₃ r h4).trans (auto k21 r)
  have mem3 : sameBelow (c.nreg ALLOC) c₃.nmem c.nmem := fun a ha => by
    rw [hm₃]; exact (fun a ha => hm₂ a ha) a ha
  have hK₃ : Consts c₃ := e.hA.hK.fix hI₃
  by_cases hv : c₃.nreg ipV < c₃.nreg K1
  · -- not regular
    have hv0 : ¬ ValidO J P.sheared N₂ j := by
      intro h; rw [vV.2 h, hK₃.2.1] at hv; omega
    refine (IRS.ifT (K := 0) hv (IRS.skip hI₃ (Q := fun c' =>
      (agreesOn r c' c, PReg r) ∧ c.nreg ALLOC ≤ c'.nreg ALLOC ∧
      SInv P J N₂ AS AL E AT B c'.nmem S (j + 1)) ⟨fun r hr => by
        apply k3 r
        · rcases hr with rfl | rfl | rfl | rfl | rfl <;>
            exact not_oracle_sw (by simp [ipB, ipM6, ipM5, ipJ, ipKc, sw])
              (by simp [ipB, ipM6, ipM5, ipJ, ipKc, sw])
        · rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [ipB, ipM6, ipM5, ipJ, ipKc, sw]
        · rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [ipB, ipM6, ipM5, ipJ, ipKc, ALLOC, sw]
        · rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [ipB, ipM6, ipM5, ipJ, ipKc, ipV, sw], by omega, ?_⟩)).mono
      (by unfold kTb; omega) fun _ h => h
    exact (auto hS.congr fun a ha => auto mem3 a).tabSkip
      fun h => hv0 h.1
  -- regular
  refine IRS.ifF (K := kTb κL (c₀.nreg TLR) - 2 - 11100 - 19 - 2) hv ?_ |>.mono
    (by unfold kTb; omega) fun _ h => h
  have a3 : c₃.nreg ipA = AT + 3 * j := (k3 _ (not_oracle_sw (by unfold ipA sw; omega)
    (by unfold ipA sw; omega)) (by unfold ipA sw; omega) (by unfold ipA ALLOC sw; omega)
    (by unfold ipA ipV sw; omega)).trans ha
  refine IRS.seq (K₁ := 6) (K₂ := kTb κL (c₀.nreg TLR) - 2 - 11100 - 19 - 2 - 6)
    (auto tbTg_irs) ?_ |>.mono (by unfold kTb; omega) fun _ h => h
  rintro c₄ hI₄ hA₄ hA₄' ⟨g1, g2, g3, g4, gfr, gm⟩
  have q1 : c₄.nreg lsxE = c.nmem (AT + 3 * j + 1) := by rw [g3, auto mem3]
  have q2 : c₄.nreg lsxH = c.nmem (AT + 3 * j + 2) := by rw [g4, auto mem3]
  refine IRS.seq (K₁ := κL * (c₀.nreg TLR + 1)) (K₂ := 12)
    (e.search hls hI₄ (by rw [q1, q2]; exact hpw hf) (by unfold kTb at hroom; omega)) ?_ |>.mono
    (by unfold kTb; omega) fun _ h => h
  rintro c₅ hI₅ hA₅ hA₅' ⟨s1, s2, sfr, sA, sm⟩
  rw [show (⟨c₄.nreg lsxE, c₄.nreg lsxH⟩ : WPos) =
      ⟨c₄.nmem (AT + 3 * (2 * k + s) + 1), c₄.nmem (AT + 3 * (2 * k + s) + 2)⟩ by
      rw [q1, q2, auto mc c₄, auto mc c₄ hI₄ (AT + 3 * (2 * k + s) + 2)]] at s1 s2
  have od₄ := e.odc (m := c₄.nmem) hI₄.hm
  simp only [rd_sw] at od₄
  obtain ⟨ht, e1, e2, hvl⟩ := tab_step od₄ e.hA.hNF₂ rfl hkK hs1 (vV.1 (by rw [hK₃.2.1] at hv; omega)) (by rw [auto mc c₄]; exact hf) s1 s2
  -- registers after the search
  have k5 : agreesOn r c₅ c, sw 4100 ≤ r → r ≤ sw 4129 → r ≠ ipV → r ≠ ipE → r ≠ ipH → r ≠ ipA := by
    intro r h1 h2 n1 n2 n3 n4
    rw [sfr r (not_oracle_sw (by grind) (by grind))
      (by unfold LSet sw at *; omega) (by unfold ALLOC sw at *; omega),
      gfr r n2 n3 n4 (by unfold lsxE sw at *; omega) (by unfold lsxH sw at *; omega)]
    exact k3 r (not_oracle_sw (by grind) (by grind))
      (by unfold sw at *; omega) (by unfold ALLOC sw at *; omega) n1
  have k5S : c₅.nreg ipS = s := (k5 ipS (by unfold ipS sw; omega) (by unfold ipS sw; omega)
    (by unfold ipS ipV sw; omega) (by unfold ipS ipE sw; omega) (by unfold ipS ipH sw; omega)
    (by unfold ipS ipA sw; omega)).trans hs
  have k5B : c₅.nreg ipB = B := (k5 ipB (by unfold ipB sw; omega) (by unfold ipB sw; omega)
    (by unfold ipB ipV sw; omega) (by unfold ipB ipE sw; omega) (by unfold ipB ipH sw; omega)
    (by unfold ipB ipA sw; omega)).trans hB
  refine (slotSt_irs hI₅ (e.hA.hK.fix hI₅) k5B rfl k5S le_rfl (by omega)).mono le_rfl ?_
  rintro c' ⟨w1, w2⟩
  have wA := w2 ALLOC (by unfold ALLOC ipT sw; omega)
  refine ⟨fun r hr => ?_, by omega, ?_⟩
  · rw [w2 r (by
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [ipT, ipB, ipM6, ipM5, ipJ, ipKc, sw])]
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact k5 _ (by simp [ipB, ipM6, ipM5, ipJ, ipKc, sw])
        (by simp [ipB, ipM6, ipM5, ipJ, ipKc, sw])
        (by simp [ipB, ipM6, ipM5, ipJ, ipKc, ipV, sw])
        (by simp [ipB, ipM6, ipM5, ipJ, ipKc, ipE, sw])
        (by simp [ipB, ipM6, ipM5, ipJ, ipKc, ipH, sw])
        (by simp [ipB, ipM6, ipM5, ipJ, ipKc, ipA, sw])
  · rw [w1]
    have m5 : sameBelow (B + 6 * E) c₅.nmem c.nmem := fun a ha => by
      rw [auto sm a, gm, auto mem3 a]
    have h := auto (auto hS.congr).tabStep (m₂ := c₄.nmem) (fun a ha => (mc c₄ hI₄ a ha).trans
      (mc c₅ hI₅ a ha).symm) _ _ _ ht e1 e2 (show SlotVal P J ⟨c₅.nreg ipE, c₅.nreg ipH⟩ ((2 * k + s) % 2)
        (logPt P J c₄.nmem AL (c₅.nreg lsI)) by
        rw [show c₅.nreg ipE = c₃.nreg oE by
            rw [sfr _ (not_oracle_sw (by unfold ipE sw; omega) (by unfold ipE sw; omega))
              (by unfold LSet ipE sw; omega) (by unfold ALLOC ipE sw; omega), g1], show c₅.nreg ipH = c₃.nreg oC by
            rw [sfr _ (not_oracle_sw (by unfold ipH sw; omega) (by unfold ipH sw; omega))
              (by unfold LSet ipH sw; omega) (by unfold ALLOC ipH sw; omega), g2], show c₃.nreg oE = (endPos N₂ k s).edge by
            rw [fr₃ _ (by unfold oE ipV sw; omega)]; exact vE, show c₃.nreg oC = nhgt J.right.model P.sheared (endPos N₂ k s) by
            rw [fr₃ _ (by unfold oC ipV sw; omega)]; exact vC, show (2 * k + s) % 2 = s by omega]
        exact hvl)
    rw [show (2 * k + s) % 2 = s by omega] at h
    exact h

/-- **A table entry.** -/
theorem tbOne_irs
    (hsr : sr = K0 ∨ sr = K1) (hsv : c.nreg sr = s) (hs1 : s ≤ 1)
    (hk : c.nreg ipJ = k) (hkK : k < N₂.nChords)
    (hS : SInv P J N₂ (c₀.nreg (sw 200)) (c₀.nreg (sw 300)) (c₀.nreg (sw 301))
      (c₀.nreg (sw 302)) (c₀.nreg ALLOC) c.nmem (c₀.nreg (sw 201)) (2 * k + s))
    (hroom : c.nreg ALLOC + (kTb κL (c₀.nreg TLR) + 9) ≤ W) :
    IRS P W c₀ (tbOne lsS sr) c (kTb κL (c₀.nreg TLR) + 9) (fun c' =>
      (agreesOn r c' c, PReg r) ∧ c.nreg ALLOC ≤ c'.nreg ALLOC ∧
      SInv P J N₂ (c₀.nreg (sw 200)) (c₀.nreg (sw 300)) (c₀.nreg (sw 301))
        (c₀.nreg (sw 302)) (c₀.nreg ALLOC) c'.nmem (c₀.nreg (sw 201)) (2 * k + s + 1)) := by
  have htw := e.hA.htabw
  simp only [rd_sw] at htw
  have hAc := hI.hA
  refine IRS.seq (K₂ := kTb κL (c₀.nreg TLR) + 2)
    (auto tbLd_irs hI _ (auto e.fix)) ?_ |>.mono
    (by omega) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' ⟨l1, l2, l3, lfr, lm⟩
  have hp1 : agreesOn r c₁ c, PReg r := by grind
  have hS₁ : SInv P J N₂ (c₀.nreg (sw 200)) (c₀.nreg (sw 300)) (c₀.nreg (sw 301))
      (c₀.nreg (sw 302)) (c₀.nreg ALLOC) c₁.nmem (c₀.nreg (sw 201)) (2 * k + s) := by
    grind
  have hK₁ := e.hA.hK.fix hI₁
  by_cases hf : c₁.nreg ipF < c₁.nreg K1
  · refine (IRS.ifT (K := 0) hf (IRS.skip hI₁ (Q := fun c' =>
      (agreesOn r c' c, PReg r) ∧ c.nreg ALLOC ≤ c'.nreg ALLOC ∧
      SInv P J N₂ (c₀.nreg (sw 200)) (c₀.nreg (sw 300)) (c₀.nreg (sw 301))
        (c₀.nreg (sw 302)) (c₀.nreg ALLOC) c'.nmem (c₀.nreg (sw 201)) (2 * k + s + 1))
      ⟨hp1, hA₁, hS₁.tabSkip fun h => by rw [l3, ← lm, hK₁.2.1] at hf; omega⟩)).mono
      (by omega) (by grind)
  · have od := e.odc hI.hm
    simp only [rd_sw] at od
    have hfl := (auto od.tw (2 * k + s)).1
    refine IRS.ifF hf ?_
    refine (auto tbHit_irs hls e hI₁ ((by grind)) _
      _ _
      _ hkK l1 hs1 l2 (by rw [lm]; rw [l3, hK₁.2.1] at hf; omega)).mono le_rfl ?_
    grind

/-- **The two entries of a chord.** -/
theorem tbB_irs
    (hkK : c.nreg ipJ < N₂.nChords)
    (hS : SInv P J N₂ (c₀.nreg (sw 200)) (c₀.nreg (sw 300)) (c₀.nreg (sw 301))
      (c₀.nreg (sw 302)) (c₀.nreg ALLOC) c.nmem (c₀.nreg (sw 201)) (2 * c.nreg ipJ))
    (hroom : c.nreg ALLOC + (2 * (kTb κL (c₀.nreg TLR) + 9) + 1) ≤ W) :
    IRS P W c₀ (tbB lsS) c (2 * (kTb κL (c₀.nreg TLR) + 9) + 1) (fun c' =>
      c'.nreg ipJ = c.nreg ipJ + 1 ∧ (agreesOn r c' c, PReg r → r ≠ ipJ) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧
      SInv P J N₂ (c₀.nreg (sw 200)) (c₀.nreg (sw 300)) (c₀.nreg (sw 301))
        (c₀.nreg (sw 302)) (c₀.nreg ALLOC) c'.nmem (c₀.nreg (sw 201)) (2 * (c.nreg ipJ + 1))) := by
  refine IRS.seq (K₂ := kTb κL (c₀.nreg TLR) + 9 + 1)
    (auto tbOne_irs hls e hI hB hAl hM5 hM6 (Or.inl rfl) (e.hA.hK.fix hI).1 _ rfl) ?_ |>.mono (by omega) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' ⟨g1, g2, g3⟩
  refine IRS.seq
    (auto tbOne_irs hls e hI₁ ((by grind)) _
      _ _
      (Or.inr rfl) (e.hA.hK.fix hI₁).2.1 le_rfl (auto g1)) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨h1, h2, h3⟩
  have hK₂ := e.hA.hK.fix hI₂
  have j2 : c₂.nreg ipJ = c.nreg ipJ := by grind
  refine (IRS.instr1 (i := .addN ipJ ipJ K1) hI₂ ⟨by grind, by
      rw [j2, hK₂.2.1]; have := e.hA.htabw; omega⟩).mono le_rfl ?_
  rintro c' rfl
  refine ⟨?_, fun r hr hrJ => ?_, ?_, ?_⟩
  · simp only [regI, upd_same]; rw [j2, hK₂.2.1]
  · simp only [regI]
    grind
  · simp only [regI]
    grind
  omega

/-- **The table loop.** -/
theorem tbLoop_irs
    (hJ : c.nreg ipJ = 0) (hKc : c.nreg ipKc = N₂.nChords)
    (hS : SInv P J N₂ (c₀.nreg (sw 200)) (c₀.nreg (sw 300)) (c₀.nreg (sw 301))
      (c₀.nreg (sw 302)) (c₀.nreg ALLOC) c.nmem (c₀.nreg (sw 201)) 0)
    (hroom : c.nreg ALLOC + (2 * (kTb κL (c₀.nreg TLR) + 9) + 3) * N₂.nChords ≤ W) :
    IRS P W c₀ (tbLoop lsS) c ((2 * (kTb κL (c₀.nreg TLR) + 9) + 3) * N₂.nChords + 2)
      (fun c' => c.nreg ALLOC ≤ c'.nreg ALLOC ∧ c'.nreg ipB = c.nreg ipB ∧
        SInv P J N₂ (c₀.nreg (sw 200)) (c₀.nreg (sw 300)) (c₀.nreg (sw 301))
          (c₀.nreg (sw 302)) (c₀.nreg ALLOC) c'.nmem (c₀.nreg (sw 201)) (2 * N₂.nChords)) := by
  let I : Config → Prop := fun d => (agreesOn r d c, PReg r → r ≠ ipJ) ∧
    c.nreg ALLOC ≤ d.nreg ALLOC ∧ d.nreg ipJ ≤ N₂.nChords ∧
    SInv P J N₂ (c₀.nreg (sw 200)) (c₀.nreg (sw 300)) (c₀.nreg (sw 301))
      (c₀.nreg (sw 302)) (c₀.nreg ALLOC) d.nmem (c₀.nreg (sw 201)) (2 * d.nreg ipJ)
  have pKc : PReg ipKc := by grind
  have nKc : ipKc ≠ ipJ := by grind
  have h := IRS.while (a := ipJ) (b := ipKc) I
    (fun d => N₂.nChords - d.nreg ipJ) (2 * (kTb κL (c₀.nreg TLR) + 9) + 1)
    (by grind)
    (fun d hId hd hlt hr => by
      obtain ⟨d1, d2, d3, d4⟩ := hd
      rw [d1 _ pKc nKc, hKc] at hlt
      refine (auto tbB_irs).mono le_rfl ?_
      grind)
    hI (by grind) (by grind)
  rw [hJ] at h
  refine h.mono le_rfl ?_
  grind
