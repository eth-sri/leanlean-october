module

public import Chazelle.Auto
public import Chazelle.Core.MergeAsmDesc
public import Chazelle.Core.MergeAsmCost
public import Chazelle.Core.RestoreDrvPos

/-!
# WP-F merge assembly, part 6: Lemma 3.5 — `mergeSpec_of`

`mergeSpec_of : FuseSpec → RestoreSpec → GranularizeSpec → MergeSpec`.

The merge (`mergeMk`) fuses the two canonical normal forms (weights `≤ γ₀` by monotonicity, degree
`≤ D`), builds a model descriptor of the whole chain at the allocator, computes the degree `d₀`
of the fused map (the largest exit list, `≤ capF D`), restores conformality with the weight bound
`γ_R = min (γ₀ + 1) (2 m + 7)` (every weight is at most the size of the model, so the fused map is
`γ_R`-semigranular; this keeps restoration's `⌈log₂ γ⌉` below `⌈log₂ (m + 1)⌉ + 3`, finding F-G1),
then enforces granularity `γ ≥ γ₀ + 1` with degree cap `D`.

Costs (`MergeAsmCost`): Lemma 2.3 gives `K₁ + K₂ + 1 ≤ β (m + 1)`; the oracle cost functions are
monotone (finding F-G2) and positive (`Restore.oracle_pos`, on a configuration holding the model
descriptor); restoration's output has `≤ cR d₀ D (K + 1)` chords (finding F-G3).
-/

namespace Chazelle.Core.MergeAsm

open Machine Programs SignK

@[expose] public section

/-! ## Frames and contexts -/

variable {b k₁ k₂ g k A n d W γ bw : ℕ} {c c' c₁ c₂ : Config} {X : MemCtx} {P : Polygon}
  {B Bs Bc : Finset ℕ} {f F G H : ℕ → ℕ}

/-- The bands of the merge. -/
def MB : Finset ℕ := mergeBands ∪ oracleBands

attribute [grind =] MB

theorem frame_band (h : FrameB (inBand b) c c') (hb : b ∈ MB)
    (hb0 : b ≠ 0) (k : ℕ) : Frame MB c c' k :=
  auto NFLoc.frame_of_frameB h _ k

theorem ftr (h₁ : Frame MB c c₁ k₁)
    (h₂ : Frame MB c₁ c₂ k₂) : Frame MB c c₂ (k₁ + k₂) :=
  (h₁.trans h₂).mono (by simp) le_rfl

theorem holds_frame
    (hX : X.holds P c.nmem g (c.nreg ALLOC)) (hf : Frame B c c' k) :
    X.holds P c'.nmem g (c'.nreg ALLOC) :=
  X.mono _ _ _ _ _ hf.2.2.2.2.2.1 (auto X.local_ _ _ _ _ _ _ hX)

theorem cap_frame (hloc : X.CapLocal)
 (hX : X.holds P c.nmem g (c.nreg ALLOC)) (hf : Frame B c c' k) :
    X.cap P c'.nmem g = X.cap P c.nmem g :=
  auto hloc P c.nmem c'.nmem g _ _ hX

/-- The frame of the descriptor copy. -/
theorem descS_frame (hA : c.nreg ALLOC = A) (hA' : c'.nreg ALLOC = A + 6)
    (hm : ∀ a, (a < A ∨ A + 6 ≤ a) → c'.nmem a = c.nmem a)
    (hr : agreesOn r c' c, (r < 100010 ∨ 100022 ≤ r) → r ≠ ALLOC)
    (hrr : c'.rreg = c.rreg) (hrm : c'.rmem = c.rmem) (ho : c'.output = c.output) :
    Frame MB c c' 27 := by
  refine ⟨fun r hb hra => hr r ?_ hra, by grind, by grind,
    by grind, ho, by grind⟩
  by_contra h
  apply hb
  grind

/-! ## The constant -/

/-- The largest value of `f` on `0 … n`. -/
def supTo (f : ℕ → ℕ) (n : ℕ) : ℕ := (Finset.range (n + 1)).sup f

theorem le_supTo (h : d ≤ n) : f d ≤ supTo f n :=
  auto Finset.le_sup (f := f)

/-- The constant of Lemma 2.3 in the form `K₁ + K₂ + 1 ≤ β (m + 1)`. -/
def βf (c23 : ℕ → ℕ) (D : ℕ) : ℕ := 16 * c23 D + 1

/-- **The constant of the merge.** -/
def κM (κF capF : ℕ → ℕ) (κR cR : ℕ → ℕ → ℕ) (κG c23 : ℕ → ℕ) (D : ℕ) : ℕ :=
  κF D * (βf c23 D + 2) + 8 * (βf c23 D + 7) * supTo (fun d => κR d D) (capF D) +
    κG D * (8 * supTo (fun d => cR d D) (capF D) *
      (8 * supTo (fun d => cR d D) (capF D) * βf c23 D + 1) + 1) + 123

/-! ## Oracle positivity -/

/-- The configuration `c` with a model descriptor of the chain at `bw` written at the allocator
(used only to apply `Restore.oracle_pos`). -/
def withDesc (c : Config) (bw : ℕ) : Config :=
  { c with
    nreg := upd c.nreg ALLOC (c.nreg ALLOC + 6)
    nmem := fun a => if a = c.nreg ALLOC then 0
      else if c.nreg ALLOC < a ∧ a < c.nreg ALLOC + 6 then c.nmem (bw + (a - c.nreg ALLOC - 1))
      else c.nmem a }

theorem oracle_pos_merge {sh cu : Stmt}
    {Ok : Polygon → Model → Prop} (hloc : X.CapLocal) (hsh : ShooterOK sh Bs F X Ok)
    (hcu : CutterOK cu Bc G H X Ok) (hw : WordsBounded W c)
    (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W)
    (hX : X.holds P c.nmem g (c.nreg ALLOC)) (hcap : γ ≤ X.cap P c.nmem g) (hγ : 1 ≤ γ)
    (hγW : γ ≤ W + 6) (hgW : g ≤ W) {Hs : Host} {C : Chain}
    (hwf : ChainWF P (c.nreg ALLOC) c.nmem bw) (hC : ChainDescAt c.nmem bw P.sheared Hs C)
    (hP : C.P.Simple) (hOk : Ok P C.model) (hreg : HostRegular P.sheared.n Hs) :
    1 ≤ F γ ∧ 1 ≤ G γ := by
  obtain ⟨A, hAd⟩ : ∃ A, c.nreg ALLOC = A := by grind
  rw [hAd] at hwf hX
  set ĉ := withDesc c bw
  have hA : ĉ.nreg ALLOC = A + 6 := by simp [ĉ, withDesc, hAd]
  have hAW := hAd ▸ hw.1 ALLOC
  have hmem : ∀ a, ĉ.nmem a = if a = A then 0 else if A < a ∧ a < A + 6 then
      c.nmem (bw + (a - A - 1)) else c.nmem a := fun a => by grind [withDesc]
  have he : sameBelow A ĉ.nmem c.nmem := by grind
  have hbA := hwf.1
  obtain ⟨hMD, hMWF⟩ := auto modelDesc_copy hwf hC le_rfl he _ _ le_rfl
  exact auto Restore.oracle_pos hsh hcu (by
      refine ⟨fun r => ?_, fun a => ?_⟩
      · simp only [ĉ, withDesc]
        by_cases hr : r = ALLOC
        · grind
        · simp only [upd_other _ _ _ hr]; have := hw.1 r; omega
      · rw [hmem]
        split_ifs
        · omega
        · have := hw.2 (bw + (a - A - 1)); omega
        · have := hw.2 a; omega) hG _ (by exact auto X.mono _ _ _ _ _ _ (auto X.local_ _ _ _ _ _ _ hX)) (by rw [auto hloc P c.nmem ĉ.nmem g]; omega) _ (fun _ H' C' h' => by
      rw [NFLoc.hostAt_unique h'.1 (show ChainDescAt ĉ.nmem (A + 1) P.sheared Hs C by
          obtain ⟨-, -, hEb, -⟩ := hwf.2 Hs C hC
          exact auto chainDescAt_copy).1]; omega) hMD
    (auto Or.inl) hOk hγ _ hγW
