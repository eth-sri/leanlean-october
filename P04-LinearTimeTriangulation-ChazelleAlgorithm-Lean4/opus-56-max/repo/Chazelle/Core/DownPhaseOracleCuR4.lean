module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseOracleCuR3

/-!
# WP-M (E7-B, RAM part 18): the assembly of the answer of the interior cutter

`asmC`: the output list at the allocator `O`: for the slots `0 … 3` in order, if recorded, its
pieces copied and translated (`asmK k`, `cpLoop`) to `O + 1 …`; then the number of pieces at `O`,
the answer register `150010 := O`, and the allocator past the list (`finC`).

* `AsmSt`: the invariant of the assembly (the pieces of the slots copied so far);
* `asmC_exec`: the output list holds the translated pieces of the recorded slots, oldest first,
  the memory below `O` is unchanged, and the frame is that of the interior oracles.
-/

namespace Chazelle.Core.IOrc

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## The programs -/

variable {m₀ m : ℕ → ℕ} {n O k K Hγ e₁ : ℕ} {c c' c₀ : Config}

/-- The start of the assembly: the output list at the allocator. -/
def asmInit : Stmt := block [.copyN 170221 9999, .addN 170222 170221 170011, .constN 170223 0]

/-- The fields of slot `k` and the start of its copy. -/
def asmSet (k : ℕ) : Stmt :=
  block [.copyN 170230 (170201 + 5 * k), .copyN 170231 (170202 + 5 * k),
    .copyN 170232 (170203 + 5 * k), .copyN 170233 (170204 + 5 * k), .addN 170234 170230 170011,
    .constN 170235 0]

/-- Copy the pieces of slot `k` if it is recorded. -/
def asmK (k : ℕ) : Stmt := .ifLtN (170200 + 5 * k) 170011 .skip (asmSet k ;; cpLoop)

/-- The end: the number of pieces, the answer register, the allocator. -/
def finC : Stmt := block [.storeN 170221 170223, .copyN 150010 170221, .copyN 9999 170222]

/-- **The assembly of the answer.** -/
def asmC : Stmt :=
  asmInit ;; asmK 0 ;; asmK 1 ;; asmK 2 ;; asmK 3 ;; finC

/-- The registers the copies of the assembly write. -/
def Basm (r : ℕ) : Bool := decide (r = 170222 ∨ r = 170223 ∨ (170230 ≤ r ∧ r < 170238))

attribute [grind =] Basm

theorem wrM_asmSet (k : ℕ) : BuildRam.wrM Basm (asmSet k) = true := rfl

/-! ## The invariant -/

/-- **The assembly so far**: the pieces of the slots `sls` copied and translated from `O + 1`
on, counted in `170223`, the output pointer in `170222`, the memory up to `O` unchanged. -/
structure AsmSt (m₀ : ℕ → ℕ) (n O : ℕ) (sls : List Slot) (c : Config) : Prop where
  r21 : c.nreg 170221 = O
  r22 : c.nreg 170222 = O + 1 + 7 * (sls.flatMap (slotPcs m₀ n)).length
  r23 : c.nreg 170223 = (sls.flatMap (slotPcs m₀ n)).length
  lo : ∀ a, a < O + 1 → c.nmem a = m₀ a
  out : ∀ j (hj : j < (sls.flatMap (slotPcs m₀ n)).length) f, f < 7 →
    c.nmem (O + 1 + 7 * j + f) = pcW ((sls.flatMap (slotPcs m₀ n))[j]'hj) f

theorem slotPcs_length (m : ℕ → ℕ) (n : ℕ) (sl : Slot) : (slotPcs m n sl).length = sl.q := by
  simp [slotPcs]

/-- **One more slot copied.** -/
theorem AsmSt.step {sls : List Slot} {sl : Slot}
    (h : AsmSt m₀ n O sls c) (r21 : c'.nreg 170221 = O)
    (r22 : c'.nreg 170222 = c.nreg 170222 + 7 * sl.q)
    (r23 : c'.nreg 170223 = c.nreg 170223 + sl.q)
    (hlo : sameBelow (c.nreg 170222) c'.nmem c.nmem)
    (hout : ∀ j, j < sl.q → ∀ f, f < 7 →
      c'.nmem (c.nreg 170222 + 7 * j + f) = pcW (trPcR n sl.u₀ sl.g₀ (rdPc m₀ sl.L j)) f) :
    AsmSt m₀ n O (sls ++ [sl]) c' := by
  have hl : ((sls ++ [sl]).flatMap (slotPcs m₀ n)).length =
      (sls.flatMap (slotPcs m₀ n)).length + sl.q := by
    grind [slotPcs]
  have h22 := h.r22
  refine ⟨r21, by omega, by grind [r23], fun a ha => ?_,
    fun j hj f hf => ?_⟩
  all_goals grind [out, lo, slotPcs]

/-- The slots recorded among the first `k` are among the first `K ≥ k`. -/
theorem slotsOf_prefix {c : Config} {k : ℕ} : ∀ {K : ℕ}, k ≤ K →
    ∃ l, slotsOf c K = slotsOf c k ++ l
  | 0, hk => ⟨[], by grind⟩
  | K + 1, hk => by
    rcases hk.lt_or_eq with hk | hk
    · obtain ⟨l⟩ := auto slotsOf_prefix (c := c) (k := k) (K := K)
      grind [slotsOf]
    · exact ⟨[], by grind⟩

theorem flat_le (hk : k ≤ K) :
    ((slotsOf c k).flatMap (slotPcs m n)).length ≤ ((slotsOf c K).flatMap (slotPcs m n)).length := by
  obtain ⟨l⟩ := slotsOf_prefix (c := c) hk
  grind

theorem mem_slotsOf_of {c : Config} {k : ℕ} (hf : c.nreg (170200 + 5 * k) = 1) :
    ∀ {K : ℕ}, k < K → slotAt c k ∈ slotsOf c K
  | 0, hk => by omega
  | K + 1, hk => by
    simp only [slotsOf, List.mem_append]
    rcases (show k < K ∨ k = K by omega) with h | rfl
    · exact Or.inl (mem_slotsOf_of hf h)
    grind

theorem SlotsOK.mem {P : Polygon} {m : ℕ → ℕ} {E Hγ e₁ : ℕ} :
    ∀ {V : ℝ} {sls : List Slot} {V' : ℝ}, SlotsOK P m E Hγ e₁ V sls V' →
      ∀ sl ∈ sls, ∃ Va Vb, SlotOK P m E Hγ e₁ Va Vb sl
  | _, [], _, _, _, h => by grind
  | V, s :: sls, _, ⟨V₁, h1, h2⟩, sl, hsl => by
    rcases List.mem_cons.1 hsl with rfl | hsl
    · grind
    · exact SlotsOK.mem h2 sl hsl

/-! ## Execution -/

section exec

variable {P : Polygon} {W : ℕ}

/-- **The copy of slot `k`.** -/
theorem asmK_exec (k : ℕ) (hk : k < 4) (c : Config) (hw : WordsBounded W c)
 (hA : AsmSt c₀.nmem n O (slotsOf c₀ k) c)
    (hsl : agreesOn r c c₀, 170200 ≤ r → r < 170220)
    (h10 : c.nreg 170010 = n) (h11 : c.nreg 170011 = 1)
    (hbit : c₀.nreg (170200 + 5 * k) ≤ 1)
    (hok : c₀.nreg (170200 + 5 * k) = 1 → ∃ Va Vb, SlotOK P c₀.nmem O Hγ e₁ Va Vb (slotAt c₀ k))
    (hn : n = P.sheared.n) (hnW : 2 * n ≤ W)
    (hroom : O + 1 + 7 * ((slotsOf c₀ (k + 1)).flatMap (slotPcs c₀.nmem n)).length ≤ W) :
    ∃ c' k', Exec P W (asmK k) c c' k' ∧
      k' + 42 * ((slotsOf c₀ k).flatMap (slotPcs c₀.nmem n)).length ≤
        42 * ((slotsOf c₀ (k + 1)).flatMap (slotPcs c₀.nmem n)).length + 12 ∧
      7 * ((slotsOf c₀ (k + 1)).flatMap (slotPcs c₀.nmem n)).length ≤
        7 * ((slotsOf c₀ k).flatMap (slotPcs c₀.nmem n)).length + k' ∧
      AsmSt c₀.nmem n O (slotsOf c₀ (k + 1)) c' ∧ BuildRam.FrameM Basm c c' := by
  have hsucc : slotsOf c₀ (k + 1) = slotsOf c₀ k ++
      (if c₀.nreg (170200 + 5 * k) = 1 then [slotAt c₀ k] else []) := rfl
  by_cases hf : c₀.nreg (170200 + 5 * k) = 1
  · -- the slot is recorded: copy it
    obtain ⟨Va, Vb, hs⟩ := hok hf
    obtain ⟨hu, hLE, hq, hq1, hed⟩ := slotOK_edges hs
    set sl := slotAt c₀ k with hsld
    have e : slotsOf c₀ (k + 1) = slotsOf c₀ k ++ [sl] := by grind
    have hlen : ((slotsOf c₀ (k + 1)).flatMap (slotPcs c₀.nmem n)).length =
        ((slotsOf c₀ k).flatMap (slotPcs c₀.nmem n)).length + sl.q := by
      grind [slotPcs]
    have f1 : c.nreg (170201 + 5 * k) = sl.L := auto hsl
    have f2 : c.nreg (170202 + 5 * k) = sl.q := auto hsl
    have f3 : c.nreg (170203 + 5 * k) = sl.g₀ := auto hsl
    have f4 : c.nreg (170204 + 5 * k) = sl.u₀ := auto hsl
    have h22 := hA.r22
    have h23 := hA.r23
    -- the fields
    obtain ⟨c₁, k₁, e₁, hk₁, a30, a31, a32, a33, a34, a35, ar, am⟩ : runsEq P W (asmSet k) c 6 c₁,
      c₁.nreg 170230 = sl.L ∧ c₁.nreg 170231 = sl.q ∧
        c₁.nreg 170232 = sl.g₀ ∧ c₁.nreg 170233 = sl.u₀ ∧ c₁.nreg 170234 = sl.L + 1 ∧
        c₁.nreg 170235 = 0 ∧ (agreesOn r c₁ c, (r < 170230 ∨ 170236 ≤ r)) ∧
        c₁.nmem = c.nmem := by
      exec_block
      · grind
      · omega
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, rfl⟩
      · grind
      · grind
      · grind
      · grind
      · grind
      · config_simp
      · simp only [upd]; grind
    obtain ⟨c₂, k₂, e₂, hk₂, hk₂', d22, d23, dlo, dout, F₂⟩ := auto cpLoop_exec (P := P) c₁ e₁.wb_right
      _ _ a31 a32 a33 a34 a35 hLE
      _ _
      _ _ hnW
      fun i hi => by
        obtain ⟨b1, b2⟩ := hed i hi
        rwd [am, hA.lo, hA.lo, hn]
        exact ⟨b1, b2⟩
    have q22 : c₁.nreg 170222 = c.nreg 170222 := by grind
    have q23 : c₁.nreg 170223 = c.nreg 170223 := by grind
    have hA' : AsmSt c₀.nmem n O (slotsOf c₀ k ++ [sl]) c₂ := auto hA.step (by grind [AsmSt.r21])
      _ _
      _
      fun j hj f hf => by
        rw [← q22, dout j hj f hf, auto rdPc_congr (m := c₀.nmem)
          fun a ha => by rw [am]; exact hA.lo a ha]
    refine ⟨c₂, _, auto .ifLtN_false _ (e₁ ;; e₂), by omega, by omega,
      by grind, (frameM_mono (BuildRam.exec_frameM e₁ (wrM_asmSet k)) ((by grind))).trans (frameM_mono F₂ ((by grind)))⟩
  · -- the slot is free
    refine ⟨c, _, auto .ifLtN_true _ (.skip hw), by grind, by grind,
      by grind, BuildRam.FrameM.refl _ _⟩
