module

public import Chazelle.Auto
public import Chazelle.Core.OraclePrepLoad
public import Mathlib.Data.List.GetD

/-!
# Lemma 3.6 (WP-H), preprocessing part 3: counting loops and fresh arrays

* `forS ri rn r1 body`: `ri := 0; while ri < rn do (body; ri := ri + 1)` with the constant `1`
  in `r1`; `forS_exec`: an invariant indexed by the counter, a body of cost `≤ κ` that keeps the
  counter, the bound and the constant: total cost `≤ n (κ + 3) + 3`.
* `scatS ri rn r1 ra rv body`: a counting loop whose body computes an address (`ra`) and a
  value (`rv`) without writing memory, followed by the store; the memory becomes `scat m g f n`
  (`scatS_exec`).
* `emitS …`: a counting loop whose body decides whether to emit a pair; emitted pairs are
  appended to two arrays (`emitS_exec`).
* `PF B lo c c'`: the frame of a stage (registers outside `B`, memory below `lo`), and its
  conversion into a `Frame` (`PF.frame`).
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK

@[expose] public section

variable {P : Polygon} {W ri rn r1 n κ a i lo ra rv rf rv1 rv2 rR1 rR2 rc rt R1 R2 c₀ lo' k : ℕ}
  {body : Stmt} {c c' : Config} {m g f m' : ℕ → ℕ} {B K B' : ℕ → Bool} {l l' : List (ℕ × ℕ)}
  {S S' : Finset ℕ}

/-- **A counting loop.** -/
def forS (ri rn r1 : ℕ) (body : Stmt) : Stmt :=
  .instr (.constN ri 0) ;; .whileLtN ri rn (body ;; .instr (.addN ri ri r1))

/-- **The counting loop.**  `I i c`: the invariant after `i` rounds. -/
theorem forS_exec (_hir : ri ≠ rn)
    (_hi1 : ri ≠ r1) (I : ℕ → Config → Prop)
    (hI : ∀ i c, I i c → WordsBounded W c ∧ c.nreg rn = n ∧ c.nreg r1 = 1)
    (hstab : ∀ i c v, I i c → WordsBounded W { c with nreg := upd c.nreg ri v } →
      I i { c with nreg := upd c.nreg ri v })
    (hbody : ∀ i c, i < n → I i c → c.nreg ri = i →
      runs P W body c κ c', c'.nreg ri = i ∧ I (i + 1) c')
 (hw : WordsBounded W c) (hn : n ≤ W)
    (h0 : ∀ c', WordsBounded W c' → c'.nreg ri = 0 → (keeps c' c [ri]) →
      c'.nmem = c.nmem → c'.rreg = c.rreg → c'.rmem = c.rmem → c'.output = c.output → I 0 c') :
    ∃ c' k, Exec P W (forS ri rn r1 body) c c' k ∧ k ≤ n * (κ + 3) + 3 ∧ I n c' ∧
      c'.nreg ri = n ∧ n ≤ k := by
  -- the start
  have x₀ := Exec.constN (P := P) hw ri 0 (Nat.zero_le _)
  set c₀ := { c with nreg := upd c.nreg ri 0 } with hc₀
  have I₀ := auto h0 c₀ x₀.wb_right _ _
    rfl rfl rfl rfl
  -- the loop, with the counter in the invariant
  obtain ⟨c', k, ex, ⟨i, hI', hi, hin⟩, hstop, hk⟩ := auto SortR.whileLtN_potential_lb
    (W := W) (b := rn)
    (fun d => ∃ i, I i d ∧ d.nreg ri = i ∧ i ≤ n) (fun d => (n - d.nreg ri) * (κ + 3))
    (fun d => d.nreg ri)
    _
    (fun d ⟨i, hId, hri, hin⟩ ht => by
      obtain ⟨hwd, hrn, hr1⟩ := hI i d hId
      rw [hri, hrn] at ht
      obtain ⟨d₁, k₁, e₁, hk₁, hr₁, hI₁⟩ := auto hbody i d
      obtain ⟨hw₁, hrn₁, hr1₁⟩ := hI (i + 1) d₁ hI₁
      have e₂ := auto Exec.addN (P := P) hw₁ ri ri r1
      refine ⟨_, _, e₁ ;; e₂, ⟨i + 1, ?_, ?_, by omega⟩, ?_, ?_⟩
      · exact hstab _ _ _ hI₁ e₂.wb_right
      · simp only [upd_same]; omega
      · simp only [upd_same]; rw [hr₁, hr1₁, hri]
        have : (n - (i + 1)) * (κ + 3) + (κ + 3) = (n - i) * (κ + 3) := by
          rw [← Nat.succ_mul]; grind
        omega
      · simp only [upd_same]; omega)
    ⟨0, I₀, by rw [hc₀]; simp, Nat.zero_le _⟩
  obtain ⟨-, hrn, -⟩ := hI i c' hI'
  rw [hi, hrn] at hstop
  have hin' : i = n := by omega
  subst hin'
  refine ⟨c', _, x₀ ;; ex, ?_, hI', hi, ?_⟩
  all_goals grind

/-! ## Scattering values into memory -/

/-- The memory after the stores `g i ↦ f i` for `i < n`, in order. -/
def scat (m : ℕ → ℕ) (g f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => m
  | i + 1 => upd (scat m g f i) (g i) (f i)

theorem scat_other (h : ∀ i, i < n → g i ≠ a) :
    scat m g f n a = m a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [scat]
    grind

theorem scat_at (hi : i < n)
    (hg : ∀ j, j < n → i < j → g j ≠ g i) : scat m g f n (g i) = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [scat]
    grind

theorem scat_below (hg : ∀ i, i < n → lo ≤ g i)
    (ha : a < lo) : scat m g f n a = m a :=
  auto scat_other

/-- **A scatter loop**: `body` computes an address in `ra` and a value in `rv`; they are stored. -/
def scatS (ri rn r1 ra rv : ℕ) (body : Stmt) : Stmt :=
  forS ri rn r1 (body ;; .instr (.storeN ra rv))

/-- **The scatter loop.**  The body writes only registers of `B` (not the counter, the bound, the
constant `1`) and no memory, and computes the address `g i ≥ lo` and the value `f i`; `J` is an
invariant insensitive to the registers of `B`, the counter and the memory from `lo` on. -/
theorem scatS_exec
    (hBi : B ri = false) (hBn : B rn = false) (hB1 : B r1 = false) (hir : ri ≠ rn) (hi1 : ri ≠ r1)
    (J : Config → Prop) (lo : ℕ)
    (hJ : ∀ c c', J c → (agreesOn r c' c, B r = false → r ≠ ri) →
      (sameBelow lo c'.nmem c.nmem) → J c')
 (g f : ℕ → ℕ) (hg : ∀ i, i < n → lo ≤ g i)
    (hbody : ∀ i c, i < n → J c → WordsBounded W c → c.nreg ri = i →
      runs P W body c κ c', FrameB B c c' ∧ c'.nreg ra = g i ∧ c'.nreg rv = f i)
 (hw : WordsBounded W c) (hJc : J c) (hn : c.nreg rn = n) (h1 : c.nreg r1 = 1)
    (hnW : n ≤ W) :
    runs P W (scatS ri rn r1 ra rv body) c (n * (κ + 4) + 3) c',
      (agreesOn r c' c, B r = false → r ≠ ri) ∧
      (∀ r, B r = false → c'.rreg r = c.rreg r) ∧ c'.nmem = scat c.nmem g f n ∧
      c'.rmem = c.rmem ∧ c'.output = c.output ∧ J c' ∧ c'.nreg ri = n := by
  let I : ℕ → Config → Prop := fun i d => WordsBounded W d ∧
    (agreesOn r d c, B r = false → r ≠ ri) ∧
    (∀ r, B r = false → d.rreg r = c.rreg r) ∧ d.nmem = scat c.nmem g f i ∧
    d.rmem = c.rmem ∧ d.output = c.output ∧ J d
  obtain ⟨c', k, ex, hk, ⟨_, h2⟩, hi, -⟩ := auto forS_exec hir hi1 (κ := κ + 1) I
    _
    _
    (fun i d hin ⟨hwd, hr, hrr, hm, hrm, ho, hJd⟩ hri => by
      obtain ⟨d₁, k₁, e₁, hk₁⟩ := auto hbody i d
      have e₂ := Exec.storeN (P := P) e₁.wb_right ra rv
      refine ⟨_, _, e₁ ;; e₂, by omega, by grind, e₂.wb_right, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · grind
      · grind
      · grind [scat]
      · grind
      · grind
      · refine hJ d _ hJd (by grind) fun a ha => ?_
        grind)
    hw hnW (by grind [scat])
  refine (by grind [scatS])

/-! ## Emitting pairs into two arrays -/

/-- The pairs emitted by the first `i` rounds. -/
def emitted (φ : ℕ → Option (ℕ × ℕ)) (i : ℕ) : List (ℕ × ℕ) := (List.range i).filterMap φ

section
variable (φ : ℕ → Option (ℕ × ℕ))

theorem emitted_succ (i : ℕ) :
    emitted φ (i + 1) = emitted φ i ++ (φ i).toList := by
  unfold emitted
  rw [List.range_succ, List.filterMap_append]
  grind

theorem emitted_length_le (i : ℕ) : (emitted φ i).length ≤ i := by
  grind [emitted]

end

theorem mem_emitted {φ : ℕ → Option (ℕ × ℕ)} {x : ℕ × ℕ} :
    x ∈ emitted φ i ↔ ∃ j, j < i ∧ φ j = some x := by
  grind [emitted]

/-- Pairs stored in two arrays from the given bases. -/
def PairsAt (m : ℕ → ℕ) (R1 R2 : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  ∀ t, t < l.length → m (R1 + t) = (l.getD t (0, 0)).1 ∧ m (R2 + t) = (l.getD t (0, 0)).2

/-- **An emission loop**: when the flag `rf` is set, the pair `(rv1, rv2)` is stored at the
counter `rc` of the arrays with bases in `rR1`, `rR2`, and the counter advances. -/
def emitS (ri rn r1 rf rv1 rv2 rR1 rR2 rc rt : ℕ) (body : Stmt) : Stmt :=
  forS ri rn r1 (body ;; .ifLtN rf r1 .skip
    (block [.addN rt rR1 rc, .storeN rt rv1, .addN rt rR2 rc, .storeN rt rv2, .addN rc rc r1]))

/-- **The emission loop.**  The body writes only registers of `B` (not the loop registers) and no
memory, and sets the flag and the pair of `φ i`; `J` is insensitive to the registers of `B`, the
counter, the output counter, the scratch and the memory from `lo` on.  The pairs are appended
after `c₀` entries to the arrays at `R1`, `R2` (with room for `n` more entries in the first). -/
theorem emitS_exec
    (hreg : [ri, rn, r1, rc, rR1, rR2, rt].Nodup ∧ rt ≠ rv1 ∧ rt ≠ rv2 ∧
      rf ≠ rt ∧ rf ≠ rc)
    (hBi : B ri = false) (hBn : B rn = false) (hB1 : B r1 = false) (hBc : B rc = false)
    (hBR1 : B rR1 = false) (hBR2 : B rR2 = false)
 (J : Config → Prop)
    (hJ : ∀ c c', J c → (agreesOn r c' c, B r = false → r ≠ ri → r ≠ rc → r ≠ rt) →
      (∀ a, (a < R1 + c₀ ∨ (R1 + c₀ + n ≤ a ∧ a < R2 + c₀) ∨ R2 + c₀ + n ≤ a) →
        c'.nmem a = c.nmem a) → J c')
    (φ : ℕ → Option (ℕ × ℕ))
    (hbody : ∀ i c, i < n → J c → WordsBounded W c → c.nreg ri = i →
      runs P W body c κ c', FrameB B c c' ∧ (φ i = none → c'.nreg rf = 0) ∧
        ∀ x, φ i = some x → c'.nreg rf = 1 ∧ c'.nreg rv1 = x.1 ∧ c'.nreg rv2 = x.2)
 (hw : WordsBounded W c) (hJc : J c) (hn : c.nreg rn = n) (h1 : c.nreg r1 = 1)
    (hR1 : c.nreg rR1 = R1) (hR2 : c.nreg rR2 = R2) (hc₀ : c.nreg rc = c₀)
    (hR12 : R1 + c₀ + n ≤ R2) (hRW : R2 + c₀ + n ≤ W) :
    runs P W (emitS ri rn r1 rf rv1 rv2 rR1 rR2 rc rt body) c (n * (κ + 10) + 3) c',
      (agreesOn r c' c, B r = false → r ≠ ri → r ≠ rc → r ≠ rt) ∧
      (∀ r, B r = false → c'.rreg r = c.rreg r) ∧
      c'.nreg rc = c₀ + (emitted φ n).length ∧
      PairsAt c'.nmem (R1 + c₀) (R2 + c₀) (emitted φ n) ∧
      (∀ a, (a < R1 + c₀ ∨ (R1 + c₀ + (emitted φ n).length ≤ a ∧ a < R2 + c₀) ∨
        R2 + c₀ + (emitted φ n).length ≤ a) → c'.nmem a = c.nmem a) ∧
      c'.rmem = c.rmem ∧ c'.output = c.output ∧ J c' := by
  obtain ⟨hnd, ht1, ht2, -⟩ := hreg
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or] at hnd
  obtain ⟨⟨hin, hi1, hic, hiR1, hiR2, hit⟩, ⟨hn1⟩, ⟨h1c, h1R1, h1R2, h1t⟩,
    ⟨hcR1, hcR2, hct⟩, ⟨hR1R2⟩, hR2t, -⟩ := hnd
  let I : ℕ → Config → Prop := fun i d => WordsBounded W d ∧
    (agreesOn r d c, B r = false → r ≠ ri → r ≠ rc → r ≠ rt) ∧
    (∀ r, B r = false → d.rreg r = c.rreg r) ∧ d.nreg rc = c₀ + (emitted φ i).length ∧
    PairsAt d.nmem (R1 + c₀) (R2 + c₀) (emitted φ i) ∧
    (∀ a, (a < R1 + c₀ ∨ (R1 + c₀ + (emitted φ i).length ≤ a ∧ a < R2 + c₀) ∨
      R2 + c₀ + (emitted φ i).length ≤ a) → d.nmem a = c.nmem a) ∧
    d.rmem = c.rmem ∧ d.output = c.output ∧ J d
  obtain ⟨c', k, ex, hk, ⟨_, h2⟩, -, -⟩ := forS_exec (P := P) (W := W)
    (body := body ;; .ifLtN rf r1 .skip
      (block [.addN rt rR1 rc, .storeN rt rv1, .addN rt rR2 rc, .storeN rt rv2, .addN rc rc r1]))
    hin hi1 (n := n) (κ := κ + 7) I
    (by grind)
    (by grind)
    (fun i d hin' ⟨hwd, hr, hrr, hc, hp, hm, hrm, ho, hJd⟩ hri => by
      obtain ⟨d₁, k₁, e₁, hk₁, f₁, hn₁, hs₁⟩ := auto hbody i d
      have w₁ := e₁.wb_right
      have hlen := emitted_length_le φ i
      have hc₁ : d₁.nreg rc = c₀ + (emitted φ i).length := by grind
      have hR1₁ : d₁.nreg rR1 = R1 := by
        grind
      have hR2₁ : d₁.nreg rR2 = R2 := by
        grind
      have h1₁ : d₁.nreg r1 = 1 := by
        grind
      have hri₁ : d₁.nreg ri = i := by grind
      cases hφ : φ i with
      | none =>
        have hf0 := hn₁ hφ
        refine ⟨d₁, k₁ + 1, e₁ ;; auto .ifLtN_true _
          (.skip w₁), by omega, hri₁, w₁, by grind,
          by grind, ?_, ?_, ?_, f₁.2.2.2.1.trans hrm,
          f₁.2.2.2.2.trans ho, auto hJ d d₁⟩
        all_goals grind [emitted_succ]
      | some x =>
        obtain ⟨hf1, hv1, hv2⟩ := hs₁ x hφ
        set L := emitted φ i with hL
        obtain ⟨d₂, k₂, e₂, hk₂, n₂, m₂, rr₂⟩ : runsEq P W (block [.addN rt rR1 rc,
            .storeN rt rv1, .addN rt rR2 rc, .storeN rt rv2, .addN rc rc r1]) d₁ 5 d₂,
          d₂.nreg = upd (upd d₁.nreg rt (R2 + (c₀ + L.length))) rc (c₀ + L.length + 1) ∧
            d₂.nmem = upd (upd d₁.nmem (R1 + (c₀ + L.length)) x.1) (R2 + (c₀ + L.length)) x.2 ∧
            sameRest d₂ d₁ := by
          have u1 := upd_other d₁.nreg rt (d₁.nreg rR1 + d₁.nreg rc) hR2t
          have u2 := upd_other d₁.nreg rt (d₁.nreg rR1 + d₁.nreg rc) hct
          have u3 := upd_other d₁.nreg rt (d₁.nreg rR1 + d₁.nreg rc) (Ne.symm ht1)
          have u4 := upd_other d₁.nreg rt (d₁.nreg rR2 + d₁.nreg rc) (Ne.symm ht2)
          have u5 := upd_other d₁.nreg rt (d₁.nreg rR2 + d₁.nreg rc) hct
          have u6 := upd_other d₁.nreg rt (d₁.nreg rR2 + d₁.nreg rc) h1t
          exec_block
          · omega
          · grind
          · grind
          · refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
            · rw [u1, u2, u5, u6, hR2₁, hc₁, h1₁]
            · rw [u3, u1, u2, u4, hR1₁, hR2₁, hc₁, hv1, hv2]
        have hne12 : ∀ t, t < n → R1 + c₀ + t ≠ R2 + (c₀ + L.length) := by omega
        refine ⟨d₂, k₁ + (k₂ + 2), e₁ ;; auto .ifLtN_false, by omega, ?_, e₂.wb_right, ?_, ?_, ?_, ?_, ?_, by grind,
          by grind, ?_⟩
        · rw [n₂, auto upd_other, auto upd_other]; omega
        · intro r hB a b c'
          rw [n₂, auto upd_other, auto upd_other]; grind
        · grind
        · rw [n₂, upd_same, emitted_succ, hφ, ← hL]; grind
        · intro t ht
          rw [emitted_succ, hφ] at ht ⊢
          simp only [Option.toList_some, List.length_append, List.length_cons, List.length_nil]
            at ht
          rw [m₂, f₁.2.2.1]
          rcases Nat.lt_or_ge t L.length with htl | htl
          · rw [auto List.getD_append]
            obtain ⟨p1, p2⟩ := hp t htl
            refine ⟨?_, ?_⟩
            · rwd [upd_other, upd_other, p1]
            · rwd [upd_other, upd_other, p2]
          grind
        · intro a ha
          rw [emitted_succ, hφ] at ha
          simp only [Option.toList_some, List.length_append, List.length_cons,
            List.length_nil] at ha
          rwd [m₂, f₁.2.2.1, upd_other, upd_other]
          grind
        · refine hJ d d₂ hJd (fun r hB _ hrc hrt => ?_) fun a ha => ?_
          · rw [n₂, auto upd_other, auto upd_other]; grind
          · rwd [m₂, f₁.2.2.1, upd_other, upd_other])
    hw (by omega) (by grind [emitted, PairsAt])
  exact by grind [emitS]

section
variable (h : PairsAt m R1 R2 l)
include h

/-- Pairs at two bases, then more pairs after them. -/
theorem PairsAt.append
    (h' : PairsAt m (R1 + l.length) (R2 + l.length) l') : PairsAt m R1 R2 (l ++ l') := by
  grind [PairsAt]

/-- Pairs survive memory changes away from their cells. -/
theorem PairsAt.congr
    (hm : ∀ t, t < l.length → m' (R1 + t) = m (R1 + t) ∧ m' (R2 + t) = m (R2 + t)) :
    PairsAt m' R1 R2 l := fun t ht => by
  rw [(hm t ht).1, (hm t ht).2]; exact h t ht

end

/-! ## Invariants of the loops: kept registers and old memory -/

/-- The registers of `K` keep their values of `c₀` and the memory below `lo` is that of `c₀`. -/
def JK (c₀ : Config) (K : ℕ → Bool) (lo : ℕ) (d : Config) : Prop :=
  (agreesOn r d c₀, K r = true) ∧ (sameBelow lo d.nmem c₀.nmem)

theorem JK.refl (c₀ : Config) (K : ℕ → Bool) (lo : ℕ) : JK c₀ K lo c₀ :=
  ⟨by omega, by omega⟩

/-- `JK` survives writes to registers outside `K` and to memory from `lo` on. -/
theorem JK.stable {c₀ : Config} {rs : List ℕ}
    (hK : ∀ r, K r = true → B r = false ∧ r ∉ rs) (h : JK c₀ K lo c)
    (hr : agreesOn r c' c, B r = false → r ∉ rs)
    (hm : sameBelow lo c'.nmem c.nmem) : JK c₀ K lo c' :=
  ⟨fun r hr' => by rw [auto hr r]; exact h.1 r hr',
    fun a ha => by rw [hm a ha]; exact h.2 a ha⟩

/-! ## The frame of a stage -/

/-- **The frame of a stage**: registers outside `B` and memory below `lo` unchanged, real memory
below `lo` unchanged, nothing emitted. -/
def PF (B : ℕ → Bool) (lo : ℕ) (c c' : Config) : Prop :=
  (agreesOn r c' c, B r = false) ∧ (∀ r, B r = false → c'.rreg r = c.rreg r) ∧
    sameBelow lo c'.nmem c.nmem ∧ sameBelow lo c'.rmem c.rmem ∧
    c'.output = c.output

theorem PF.trans {B : ℕ → Bool} {lo : ℕ} {c₁ c₂ c₃ : Config} (h₁ : PF B lo c₁ c₂)
    (h₂ : PF B lo c₂ c₃) : PF B lo c₁ c₃ :=
  ⟨fun r hr => (h₂.1 r hr).trans (h₁.1 r hr), fun r hr => (h₂.2.1 r hr).trans (h₁.2.1 r hr),
    fun a ha => (h₂.2.2.1 a ha).trans (h₁.2.2.1 a ha),
    fun a ha => (h₂.2.2.2.1 a ha).trans (h₁.2.2.2.1 a ha), h₂.2.2.2.2.trans h₁.2.2.2.2⟩

theorem PF.mono (h : PF B lo c c')
    (hB : ∀ r, B r = true → B' r = true) (hlo : lo' ≤ lo) : PF B' lo' c c' := by
  grind [PF]

/-- **A frame without the allocator bounds.** -/
def FrameN (S : Finset ℕ) (c c' : Config) : Prop :=
  (agreesOn r c' c, bandOf r ∉ S → r ≠ ALLOC) ∧ (∀ r, bandOf r ∉ S → c'.rreg r = c.rreg r) ∧
    sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
    sameBelow (c.nreg ALLOC) c'.rmem c.rmem ∧ c'.output = c.output

theorem FrameN.trans {S : Finset ℕ} {c c₁ c₂ : Config} (h₁ : FrameN S c c₁) (h₂ : FrameN S c₁ c₂)
    (hA : c.nreg ALLOC ≤ c₁.nreg ALLOC) : FrameN S c c₂ :=
  ⟨fun r hr ha => (h₂.1 r hr ha).trans (h₁.1 r hr ha), fun r hr => (h₂.2.1 r hr).trans (h₁.2.1 r hr),
    fun a ha => (auto h₂.2.2.1 a).trans (h₁.2.2.1 a ha),
    fun a ha => (auto h₂.2.2.2.1 a).trans (h₁.2.2.2.1 a ha), h₂.2.2.2.2.trans h₁.2.2.2.2⟩

theorem FrameN.mono (h : FrameN S c c') (hS : S ⊆ S') :
    FrameN S' c c' :=
  ⟨fun r hr ha => auto h.1 r, fun r hr => auto h.2.1 r,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem Frame.toN (h : Frame S c c' k) : FrameN S c c' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- A stage frame is a frame without the allocator bounds. -/
theorem PF.frameN (h : PF B (c.nreg ALLOC) c c')
    (hB : ∀ r, B r = true → bandOf r ∈ S ∨ r = ALLOC) (hrA : c'.rreg ALLOC = c.rreg ALLOC) :
    FrameN S c c' := by
  refine ⟨fun r hr hra => h.1 r ?_, fun r hr => ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · grind
  · by_cases hra : r = ALLOC
    · grind
    refine h.2.1 r ?_
    grind
