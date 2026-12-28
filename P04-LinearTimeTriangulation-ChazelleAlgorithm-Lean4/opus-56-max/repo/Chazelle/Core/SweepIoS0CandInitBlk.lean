module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoS0CandInitProg

/-!
# The sweep RAM (WP-D), answers: the slot table of the side-0 candidates (straight-line pieces)

`hdrA_irs`, `midS_irs`, `hdr_irs`, `stLd_irs`, `slotSt_irs`, `tbLd_irs`, `cls_irs`.
-/

namespace Chazelle.Core.SweepIo

namespace S0C

open Machine Machine.Stmt Programs SweepRam SweepEv

@[expose] public section

variable {m T b AS x B t s sr AT k a v K : ℕ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

section
variable (hI : IInv W c₀ c)
include hI

set_option maxRecDepth 20000 in
/-- **The head block.** -/
theorem hdrA_irs (hK : Consts c) (hd : c.nreg (sw 21) + 5 ≤ W)
    (hroom : c.nreg ALLOC + 6 * c.nreg (sw 301) ≤ W) :
    IRS P W c₀ (block hdrA) c 18 (fun c' =>
      c'.nreg ipB = c.nreg ALLOC ∧ c'.nreg pT = c.nreg ALLOC + 6 * c.nreg (sw 301) ∧
      c'.nreg ipX = 0 ∧ c'.nreg ipJ = 0 ∧ c'.nreg ipKc = c.nmem (c.nreg (sw 4)) ∧
      c'.nreg ipM5 = c.nreg (sw 34) - 2 ∧
      c'.nreg ipTm = c.nmem (c.nreg (sw 21) + 2) ∧ c'.nreg ipTt = c.nmem (c.nreg (sw 21) + 3) ∧
      c'.nreg ipTb = c.nmem (c.nreg (sw 21) + 4) ∧
      (agreesOn r c' c, (r < sw 2482 ∨ (sw 2482 < r ∧ r < sw 4100) ∨ sw 4129 < r)) ∧
      c'.nmem = c.nmem) := by
  obtain ⟨-, -, -, k4, -, k2, k3⟩ := hK
  simp only [K2, K3, K4, sw, ALLOC, Nat.reduceAdd] at k2 k3 k4 hd hroom
  refine (IRS.block hdrA hI ?_).mono (by simp [hdrA]) ?_
  · simp [hdrA, okB, okI, regI, upd, ipB, pT, ipX, ipJ, ipKc, ipM5, ipTa, ipTm, ipTt, ipTb, K2,
      K3, K4, sw, ALLOC, IScr, k2, k3, k4]
    omega
  · rintro c' rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by
        intro r hr
        refine_regB_other
        simp only [hdrA, List.mem_cons, List.not_mem_nil, or_false] at hi
        unfold ipB pT ipX ipJ ipKc ipM5 ipTa ipTm ipTt ipTb sw ALLOC at *
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl <;> simp only [dstI] <;> omega, rfl⟩
    all_goals (simp [hdrA, regB, regI, upd, ipB, pT, ipX, ipJ, ipKc, ipM5, ipTa, ipTm, ipTt,
      ipTb, K2, K3, K4, sw, ALLOC, k2, k3, k4]; try omega)

/-! ## `midT` -/

theorem midF_irs (hm : c.nreg ipTm = m) (hT : c.nreg ipTt = T)
    (h2 : T + T ≤ W) :
    IRS P W c₀ ipMidF c 3 (fun c' => c'.nreg ipTM = (if T < m then 2 * T else 0) ∧
      keeps c' c [ipTM] ∧ c'.nmem = c.nmem) := by
  unfold ipMidF
  by_cases h : T < m
  · refine (IRS.ifT (by omega) (IRS.instr1 (i := .addN ipTM ipTt ipTt) hI
      ⟨by grind, by omega⟩)).mono
      (by norm_num) ?_
    rintro_c_2
    · simp only [regI, upd_same, hT, ite_eq_left h]; ring
    · simp only [regI]; grind
  · refine (IRS.ifF (by omega) (IRS.instr1 (i := .constN ipTM 0) hI
      ⟨by grind, Nat.zero_le _⟩)).mono
      (by norm_num) ?_
    rintro_c_2
    · simp only [regI, upd_same, ite_eq_right h]
    · simp only [regI]; grind

theorem midS_irs (hK : Consts c) (hm : c.nreg ipTm = m)
    (hT : c.nreg ipTt = T) (hb : c.nreg ipTb = b) (hTm : T ≤ m) (h2m : 2 * m ≤ W) :
    IRS P W c₀ ipMidS c 8 (fun c' =>
      c'.nreg ipTM = (if b = 1 then 2 * m - 2 * T else if T < m then 2 * T else 0) ∧
      keeps c' c [ipTM, ipT2] ∧ c'.nmem = c.nmem) := by
  have k1 := hK.2.1
  unfold ipMidS
  have hF : b ≠ 1 → IRS P W c₀ ipMidF c 4 (fun c' =>
      c'.nreg ipTM = (if b = 1 then 2 * m - 2 * T else if T < m then 2 * T else 0) ∧
      keeps c' c [ipTM, ipT2] ∧ c'.nmem = c.nmem) := fun hb1 =>
    auto (midF_irs hI hm hT (by omega)).mono
  by_cases h0 : b < 1
  · exact auto (IRS.ifT (by omega) (auto hF)).mono
  · refine (IRS.ifF (by omega) ?_).mono le_rfl fun _ h => h
    by_cases h1 : 1 < b
    · exact auto IRS.ifT
    · refine (IRS.ifF (by omega) ((IRS.block ipMidB hI ?_).mono (by simp [ipMidB]) fun _ h => h)).mono le_rfl ?_
      · simp [ipMidB, okB, okI, ipT2, ipTM, ipTm, ipTt, sw, IScr]
        grind
      · rintro c' rfl
        refine ⟨?_, fun r h1 h2 => ?_, rfl⟩
        · simp only [ipTm, ipTt, sw, Nat.reduceAdd] at hm hT
          simp [ipMidB, regB, regI, upd, ipT2, ipTM, ipTm, ipTt, sw, hm, hT, show b = 1 by omega]
          omega
        · simp only [ipMidB, regB, regI]
          grind

/-! ## Reading a stop record -/

set_option maxRecDepth 20000 in
theorem stLd_irs (hK : Consts c) (hAS : c.nreg (sw 200) = AS)
    (hx : c.nreg ipX = x) (hW : AS + 5 * x + 4 ≤ W) :
    IRS P W c₀ (block stLd) c 14 (fun c' =>
      c'.nreg lsxE = c.nmem (AS + 5 * x) ∧ c'.nreg lsxH = c.nmem (AS + 5 * x + 1) ∧
      c'.nreg ipK = c.nmem (AS + 5 * x + 2) ∧ c'.nreg ipKk = c.nmem (AS + 5 * x + 3) ∧
      c'.nreg ipS = 1 - c.nmem (AS + 5 * x + 4) ∧
      keeps c' c [lsxE, lsxH, ipA, ipK, ipKk, ipBb, ipS] ∧ c'.nmem = c.nmem) := by
  have k1 := hK.2.1
  simp only [K1, ipX, sw, Nat.reduceAdd] at k1 hx hAS
  refine (IRS.block stLd hI ?_).mono (by simp [stLd]) ?_
  · simp [stLd, okB, okI, regI, upd, lsxE, lsxH, ipA, ipK, ipKk, ipBb, ipS, ipX, K1, sw, IScr,
      k1, hx, hAS]
    omega
  · rintro c' rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, by
        intro r h1 h2 h3 h4 h5 h6 h7
        refine_regB_other
        simp only [stLd, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> simp only [dstI] <;> omega, rfl⟩
    all_goals (simp [stLd, regB, regI, upd, lsxE, lsxH, ipA, ipK, ipKk, ipBb, ipS, ipX, K1, sw,
      k1, hx, hAS]; grind)

/-! ## Writing a slot -/

set_option maxRecDepth 20000 in
theorem slotAd_irs (hB : c.nreg ipB = B) (ht : c.nreg lsI = t)
    (hs : c.nreg ipS = s) (hW : B + 6 * t + 3 * s ≤ W) :
    IRS P W c₀ (block slotAd) c 7 (fun c' => c'.nreg ipT = slotA B t s ∧
      keeps c' c [ipT] ∧ c'.nmem = c.nmem) := by
  simp only [ipB, lsI, ipS, sw, Nat.reduceAdd] at hB ht hs
  refine (IRS.block slotAd hI ?_).mono (by simp [slotAd]) ?_
  · simp [slotAd, okB, okI, regI, upd, ipT, lsI, ipB, ipS, sw, IScr, hB, ht, hs]
    omega
  · rintro_c_2
    · simp [slotAd, regB, regI, upd, ipT, lsI, ipB, ipS, sw, hB, ht, hs, slotA]
      omega
    · refine_regB_other
      simp only [slotAd, List.mem_cons, List.not_mem_nil, or_false] at hi
      grind [dstI]

/-- **Writing a slot.** -/
theorem slotSt_irs (hK : Consts c) (hB : c.nreg ipB = B)
    (ht : c.nreg lsI = t) (hs : c.nreg ipS = s) (hB0 : c₀.nreg ALLOC ≤ B)
    (hW : B + 6 * t + 3 * s + 2 ≤ W) :
    IRS P W c₀ slotSt c 12 (fun c' =>
      c'.nmem = slotW c.nmem B t s (c.nreg ipE) (c.nreg ipH) ∧
      keeps c' c [ipT]) := by
  have k1 := hK.2.1
  have nTE : ipE ≠ ipT := by grind
  have nTH : ipH ≠ ipT := by grind
  refine IRS.seq (K₂ := 5) (auto slotAd_irs) ?_ |>.mono le_rfl
    fun _ h => h
  rintro c₁ hI₁ - - ⟨a1, a2, a3⟩
  have e1 : c₁.nreg K1 = 1 := by grind
  refine IRS.seq (K₂ := 4) (auto IRS.store) ?_
  rintro c₂ hI₂ - - rfl
  refine IRS.seq (K₂ := 3) (IRS.instr1 hI₂
    ⟨by grind, by grind⟩) ?_
  rintro c₃ hI₃ - - rfl
  refine IRS.seq (K₂ := 2) (IRS.store hI₃ (by
    simp only [regI, upd_same]; grind)) ?_
  rintro c₄ hI₄ - - rfl
  refine IRS.seq (K₂ := 1) (IRS.instr1 hI₄
    ⟨by grind, by simp only [regI, upd_same]; grind⟩) ?_
  rintro c₅ hI₅ - - rfl
  refine (IRS.store hI₅ (by simp only [regI, upd_same]; grind)).mono le_rfl ?_
  rintro c' rfl
  refine ⟨?_, fun r hr => ?_⟩
  · simp only [regI, upd_same, upd_other _ _ _ (show K1 ≠ ipT by grind),
      upd_other _ _ _ nTE, upd_other _ _ _ nTH]
    rw [a1, e1, a2 _ nTE, a2 _ nTH, a3]
    rfl
  · simp only [regI]
    grind

/-! ## The head -/

/-- **The head.** -/
theorem hdr_irs (hK : Consts c) (hd : c.nreg (sw 21) + 5 ≤ W)
    (hroom : c.nreg ALLOC + 6 * c.nreg (sw 301) ≤ W)
    (hTm : c.nmem (c.nreg (sw 21) + 3) ≤ c.nmem (c.nreg (sw 21) + 2))
    (h2m : 2 * c.nmem (c.nreg (sw 21) + 2) + 6 ≤ W) :
    IRS P W c₀ hdr c 27 (fun c' =>
      c'.nreg ipB = c.nreg ALLOC ∧ c'.nreg pT = c.nreg ALLOC + 6 * c.nreg (sw 301) ∧
      c'.nreg ipX = 0 ∧ c'.nreg ipJ = 0 ∧ c'.nreg ipKc = c.nmem (c.nreg (sw 4)) ∧
      c'.nreg ipM5 = c.nreg (sw 34) - 2 ∧
      c'.nreg ipM6 = (if c.nmem (c.nreg (sw 21) + 4) = 1 then
          2 * c.nmem (c.nreg (sw 21) + 2) - 2 * c.nmem (c.nreg (sw 21) + 3)
        else if c.nmem (c.nreg (sw 21) + 3) < c.nmem (c.nreg (sw 21) + 2) then
          2 * c.nmem (c.nreg (sw 21) + 3) else 0) + 6 ∧
      (agreesOn r c' c, (r < sw 2482 ∨ (sw 2482 < r ∧ r < sw 4100) ∨ sw 4129 < r)) ∧
      c'.nmem = c.nmem) := by
  refine IRS.seq (K₂ := 9) (auto hdrA_irs) ?_
  rintro c₁ hI₁ - - ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  refine IRS.seq (K₂ := 1) (auto midS_irs hI₁ (by
      grind [Consts])) ?_
  rintro c₂ hI₂ - - ⟨b1, b2, b3⟩
  have k6 : c₂.nreg K6 = 6 := by
    rwd [b2,
      a10]
    exact hK.2.2.1
  have hv : c₂.nreg ipTM ≤ 2 * c.nmem (c.nreg (sw 21) + 2) := by
    grind
  refine (IRS.instr1 (i := .addN ipM6 ipTM K6) hI₂ ⟨by grind, by omega⟩).mono le_rfl ?_
  rintro c' rfl
  have o : ∀ r, r ≠ ipM6 → r ≠ ipTM → r ≠ ipT2 → (regI c₂.nmem (.addN ipM6 ipTM K6) c₂.nreg) r =
      c₁.nreg r := fun r h1 h2 h3 => by
    simp only [regI]; grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, by grind⟩
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · simp only [regI, upd_same]
    omega
  · exact (auto o r).trans (a10 r hr)


/-! ## Reading a table entry -/

set_option maxRecDepth 20000 in
theorem tbLd_irs (hsr : sr < sw 4100 ∨ sw 4129 < sr)
    (hAT : c.nreg (sw 302) = AT) (hk : c.nreg ipJ = k) (hs : c.nreg sr = s)
    (hW : AT + 3 * (2 * k + s) ≤ W) :
    IRS P W c₀ (block (tbLd sr)) c 7 (fun c' =>
      c'.nreg ipS = s ∧ c'.nreg ipA = AT + 3 * (2 * k + s) ∧
      c'.nreg ipF = c.nmem (AT + 3 * (2 * k + s)) ∧
      keeps c' c [ipS, ipA, ipT, ipF] ∧ c'.nmem = c.nmem) := by
  simp only [ipJ, sw, Nat.reduceAdd] at hAT hk
  refine (IRS.block (tbLd sr) hI ?_).mono (by simp [tbLd]) ?_
  · simp [tbLd, okB, okI, regI, upd, ipS, ipA, ipT, ipF, ipJ, sw, IScr, hAT, hk, hs]
    omega
  · rintro c' rfl
    refine ⟨?_, ?_, ?_, by
        intro r h1 h2 h3 h4
        refine_regB_other
        simp only [tbLd, List.mem_cons, List.not_mem_nil, or_false] at hi
        grind [dstI], rfl⟩
    all_goals (try simp [tbLd, regB, regI, upd, ipS, ipA, ipT, ipF, ipJ, sw, hAT, hk, hs])
    all_goals grind

set_option maxRecDepth 20000 in
theorem tbTg_irs (hK : Consts c) (ha : c.nreg ipA = a)
    (hW : a + 2 ≤ W) :
    IRS P W c₀ (block tbTg) c 6 (fun c' =>
      c'.nreg ipE = c.nreg oE ∧ c'.nreg ipH = c.nreg oC ∧ c'.nreg lsxE = c.nmem (a + 1) ∧
      c'.nreg lsxH = c.nmem (a + 2) ∧
      keeps c' c [ipE, ipH, ipA, lsxE, lsxH] ∧
      c'.nmem = c.nmem) := by
  have k1 := hK.2.1
  simp only [K1, ipA, sw, Nat.reduceAdd] at k1 ha
  refine (IRS.block tbTg hI ?_).mono (by simp [tbTg]) ?_
  · simp [tbTg, okB, okI, regI, upd, ipE, ipH, ipA, lsxE, lsxH, oE, oC, K1, sw, IScr, k1, ha]
    omega
  · rintro c' rfl
    refine ⟨?_, ?_, ?_, ?_, by
        intro r h1 h2 h3 h4 h5
        refine_regB_other
        grind [tbTg, dstI], rfl⟩
    all_goals (try simp [tbTg, regB, regI, upd, ipE, ipH, ipA, lsxE, lsxH, oE, oC, K1, sw, k1, ha])

/-! ## The class test -/

theorem setV_irs (hK : Consts c) (hv : v ≤ 1) :
    IRS P W c₀ (setV v) c 1 (fun c' => c'.nreg ipV = v ∧ keeps c' c [ipV] ∧
      c'.nmem = c.nmem) := by
  refine (IRS.instr1 (i := .constN ipV v) hI ⟨by grind, by have := hI.hw.1 K1; rw [hK.2.1] at this; omega⟩).mono le_rfl ?_
  · rintro c' rfl
    exact ⟨by simp [regI], fun r hr => by simp only [regI]; grind, rfl⟩

end

theorem eqT_irs {t e : Stmt} {Q : Config → Prop}
    (ht : c.nreg a = c.nreg b → IRS P W c₀ t c K Q)
    (he : c.nreg a ≠ c.nreg b → IRS P W c₀ e c K Q) :
    IRS P W c₀ (ipEqT a b t e) c (K + 4) Q := by
  unfold ipEqT
  by_cases_h1
  · exact auto (IRS.ifT h1 (auto he)).mono
  · refine (IRS.ifF (K := K + 2) h1 ?_).mono (by omega) fun _ h => h
    by_cases_h2
    · exact auto IRS.ifT
    · exact auto IRS.ifF

/-- **The class test.** -/
theorem cls_irs (hI : IInv W c₀ c) (hK : Consts c) :
    IRS P W c₀ cls c 19 (fun c' =>
      (c'.nreg ipV = 1 ↔ (6 ≤ c.nreg oE ∧ c.nreg oE ≤ c.nreg ipM5 ∧
        (c.nreg oC ≠ 0 ∨ (c.nreg oE ≠ 6 ∧ c.nreg oE ≠ c.nreg (sw 41) ∧
          c.nreg oE ≠ c.nreg ipM6)))) ∧ c'.nreg ipV ≤ 1 ∧
      keeps c' c [ipV] ∧ c'.nmem = c.nmem) := by
  have hK' := hK
  obtain ⟨k0, -, k6, -⟩ := hK
  have sv : ∀ v, v ≤ 1 → (v = 1 ↔ (6 ≤ c.nreg oE ∧ c.nreg oE ≤ c.nreg ipM5 ∧
        (c.nreg oC ≠ 0 ∨ (c.nreg oE ≠ 6 ∧ c.nreg oE ≠ c.nreg (sw 41) ∧
          c.nreg oE ≠ c.nreg ipM6)))) → ∀ K, 1 ≤ K → IRS P W c₀ (setV v) c K (fun c' =>
      (c'.nreg ipV = 1 ↔ (6 ≤ c.nreg oE ∧ c.nreg oE ≤ c.nreg ipM5 ∧
        (c.nreg oC ≠ 0 ∨ (c.nreg oE ≠ 6 ∧ c.nreg oE ≠ c.nreg (sw 41) ∧
          c.nreg oE ≠ c.nreg ipM6)))) ∧ c'.nreg ipV ≤ 1 ∧
      keeps c' c [ipV] ∧ c'.nmem = c.nmem) :=
    fun v hv hiff K hK => auto (setV_irs hI hK' hv).mono
  unfold cls
  by_cases a1 : c.nreg oE < c.nreg K6
  · exact auto (IRS.ifT a1 (auto sv 0 _ _ 1)).mono
  refine (IRS.ifF (K := 17) a1 ?_).mono (by norm_num) fun _ h => h
  rw [k6] at a1
  by_cases a2 : c.nreg ipM5 < c.nreg oE
  · exact auto (IRS.ifT a2 (auto sv 0 _ _ 1)).mono
  refine IRS.ifF a2 ?_
  by_cases a3 : c.nreg K0 < c.nreg oC
  · exact auto (IRS.ifT a3 (auto sv 1 le_rfl _ 1)).mono
  refine IRS.ifF a3 ?_
  rw [k0] at a3
  refine eqT_irs (fun h => by grind) fun h => ?_
  rw [k6] at h
  refine eqT_irs (fun h' => by grind) fun h' => ?_
  refine eqT_irs (fun h'' => by grind) fun h'' => by grind
