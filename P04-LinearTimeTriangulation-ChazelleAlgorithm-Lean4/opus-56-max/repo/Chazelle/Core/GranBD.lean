module

public import Chazelle.Auto
public import Chazelle.Core.GranOut

/-!
# WP-F, part 17: normal form and decomposition of the result

`bdStmt sB sD` builds the normal form of the chord list at `r28` (length `r95`) with a
normal-form construction `sB` (`BuildNFSpec`) and decomposes it with `sD` (`DecompSpec`); the
handle is left in `r90004` (`bd_exec`).
-/

namespace Chazelle.Core.Gran

open Machine Machine.Stmt Programs

@[expose] public section

variable {M : Model} {Q P : Polygon} {N N' : NF} {L : List (ℕ × ℕ × ℕ)} {c c' : Config}
  {k W κB κD MD D LB : ℕ}

/-- The contract of a normal-form construction (the body of `BuildNFSpec`). -/
def BuildOK (s : Stmt) (κ : ℕ) : Prop :=
  BuildNFOn s κ

/-- The contract of a decomposition (the body of `DecompSpec`). -/
def DecompOK (s : Stmt) (κ : ℕ) : Prop :=
  DecompOn s κ

theorem buildOK_of (h : BuildNFSpec) : ∃ s κ, BuildOK s κ := h

theorem decompOK_of (h : DecompSpec) : ∃ s κ, DecompOK s κ := h

/-- The chords of a list of triples. -/
def lset (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) : Set (Set Point) :=
  {c | ∃ x ∈ L, c = (recOf x).toSet M Q}

/-- Validity does not depend on the decomposition. -/
theorem isNF_congr (h : M.IsNF Q N)
    (h1 : N'.chords = N.chords) (h2 : N'.arcs = N.arcs) (h3 : N'.regions = N.regions)
    (h4 : N'.seq = N.seq) : M.IsNF Q N' := by
  obtain ⟨c⟩ := N
  obtain ⟨c'⟩ := N'
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  exact h

theorem F_congr (h : N'.chords = N.chords) :
    N'.F M Q = N.F M Q := by
  grind [NF.F]

theorem F_of_map
    (h : N.chords.map (fun r => (r.h, r.lp, r.rp)) = L) : N.F M Q = lset M Q L := by
  subst h
  ext c
  simp only [NF.F, lset, List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨r, hr, rfl⟩

/-- A frame from a register-only change. -/
theorem frame_of {B : Finset ℕ}
    (hr : agreesOn r c' c, bandOf r ∉ B) (hrr : c'.rreg = c.rreg)
    (hm : c'.nmem = c.nmem) (hrm : c'.rmem = c.rmem) (ho : c'.output = c.output)
    (hA : bandOf ALLOC ∉ B) : Frame B c c' k := by
  grind

/-- Build then decompose. -/
def bdStmt (sB sD : Stmt) : Stmt :=
  block [.copyN 40000 90000, .copyN 40001 90028, .copyN 40002 90095] ;;
    sB ;; block [.copyN 60000 90000, .copyN 60001 40003, .copyN 60002 90002] ;;
      sD ;; block [.copyN 90004 60003]

/-- The cost of `bdStmt` for `x` chords. -/
def costBD (κB κD D x : ℕ) : ℕ :=
  7 + κB * (x * (Nat.clog 2 x + 1) + 1) + κD * (D + 1) * (x * (Nat.clog 2 x + 1) + 1)

attribute [grind =] costBD

theorem copy3_exec (c : Config) (hw : WordsBounded W c)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hb₂ : b₂ ≠ a₁) (hb₃ : b₃ ≠ a₁) (hb₃' : b₃ ≠ a₂) :
    runsEq P W (block [.copyN a₁ b₁, .copyN a₂ b₂, .copyN a₃ b₃]) c 3 c',
      c'.nreg a₁ = c.nreg b₁ ∧ c'.nreg a₂ = c.nreg b₂ ∧ c'.nreg a₃ = c.nreg b₃ ∧
      keeps c' c [a₁, a₂, a₃] ∧ c'.rreg = c.rreg ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  exec_block
  refine ⟨rfl, ?_, ?_, ?_, by grind, rfl, rfl, rfl, rfl⟩ <;>
    grind

theorem copy1_exec (c : Config) (hw : WordsBounded W c) (a b : ℕ) :
    runsEq P W (block [.copyN a b]) c 1 c', c'.nreg a = c.nreg b ∧
      keeps c' c [a] ∧ c'.rreg = c.rreg ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  exec_block
  grind

set_option maxHeartbeats 1000000 in
/-- **Normal form and decomposition of the result.** -/
theorem bd_exec {sB sD : Stmt} (hsB : BuildOK sB κB) (hsD : DecompOK sD κD)
 (hw : WordsBounded W c) (hG : P.GoodEnv)
    (hWh : hostWords P.n ≤ W)
    (h0 : c.nreg 90000 = MD) (h2 : c.nreg 90002 = D) (h28 : c.nreg 90028 = LB)
    (h95 : c.nreg 90095 = L.length)
    (hwf : ModelDescWF P (c.nreg ALLOC) c.nmem MD) (hMD : ModelDescAt c.nmem MD P.sheared M)
    (hGM : M.GoodModel) (hL : ChordListAt c.nmem LB L) (hLB : LB + 3 * L.length ≤ c.nreg ALLOC)
    (hok : M.ChordTriplesOK P.sheared L) (hdeg : M.DegLe (lset M P.sheared L) D)
    (hroom : c.nreg ALLOC + costBD κB κD D L.length ≤ W) :
    ∃ c' k, Exec P W (bdStmt sB sD) c c' k ∧ k ≤ costBD κB κD D L.length ∧
      (∃ N', c.nreg ALLOC ≤ c'.nreg 90004 ∧
        NFWithin c'.nmem (c'.nreg 90004) (c'.nreg ALLOC) N' ∧
        M.IsNF P.sheared N' ∧ N'.F M P.sheared = lset M P.sheared L ∧
        IsDecomp N' (decDepth D N'.nChords)) ∧
      Frame granBands c c' k := by
  -- the arguments of the construction
  obtain ⟨c₁, k₁, e₁, hk₁, a0, a1, a2, R₁⟩ := auto copy3_exec (P := P) c hw
    40000 90000 40001 90028 40002 90095
  have A₁ : c₁.nreg ALLOC = c.nreg ALLOC :=
    by grind
  have F₁ : Frame {bBuild} c c₁ k₁ := by grind
  have r0 : rd c₁ bBuild 0 = MD := a0.trans h0
  have r1 : rd c₁ bBuild 1 = LB := a1.trans h28
  have r2 : rd c₁ bBuild 2 = L.length := a2.trans h95
  obtain ⟨c₂, k₂, e₂, hk₂, post₂, F₂⟩ := auto hsB P W c₁ e₁.wb_right
  beta_reduce at hk₂
  rw [r2] at hk₂
  obtain ⟨N₁, g₁, hNW₁, hNF₁, hmap₁, -⟩ := auto post₂ M L
  have hF₁ : N₁.F M P.sheared = lset M P.sheared L := F_of_map hmap₁
  obtain ⟨c₃, k₃, e₃, hk₃, b0, b1, b2, R₃⟩ := auto copy3_exec (P := P) c₂ e₂.wb_right
    60000 90000 60001 40003 60002 90002
  have A₃ : c₃.nreg ALLOC = c₂.nreg ALLOC := by grind
  have F₃ : Frame {bDecomp} c₂ c₃ k₃ := by grind
  have s0 : rd c₃ bDecomp 0 = MD := auto b0.trans
  have s1 : rd c₃ bDecomp 1 = rd c₂ bBuild 3 := b1
  have s2 : rd c₃ bDecomp 2 = D := auto b2.trans
  have hA12 := A₁ ▸ F₂.2.2.2.2.2.1
  obtain ⟨hMD₃, hwf₃⟩ := desc_agree' hwf hMD (show ∀ a, a < c.nreg ALLOC → c₃.nmem a = c.nmem a by grind)
  have hNW₃ : NFWithin c₃.nmem (rd c₃ bDecomp 1) (c₃.nreg ALLOC) N₁ := by
    grind
  have hcnt : c₃.nmem (rd c₃ bDecomp 1) = L.length := by
    rw [← show N₁.chords.length = L.length by grind]; exact hNW₃.nfAt.1
  obtain ⟨c₄, k₄, e₄, hk₄, post₄, F₄⟩ := auto hsD P W c₃ e₃.wb_right
    ⟨hG, hWh, by rw [s0]; exact auto hwf₃.mono, M, N₁, by grind, hGM, hNW₃,
      hNF₁, by grind⟩
  beta_reduce at hk₄
  rw [s2, hcnt] at hk₄
  obtain ⟨N₂, g₂, hNW₂, hc₂⟩ := auto post₄ M N₁ _
    hNW₃.nfAt
  obtain ⟨c₅, k₅, e₅, hk₅, d0, R₅, rr₅, m₅, rm₅, o₅⟩ := copy1_exec (P := P) c₄ e₄.wb_right 90004 60003
  have F₅ : Frame {bGran} c₄ c₅ k₅ := auto frame_of
  refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, ?_, ⟨N₂, ?_, ?_, ?_, ?_, ?_⟩,
    auto ((((F₁.trans F₂).trans F₃).trans F₄).trans F₅).mono⟩
  · grind
  · rw [d0]
    show c.nreg ALLOC ≤ rd c₄ bDecomp 3
    omega
  · rwa [d0, m₅, show c₅.nreg ALLOC = c₄.nreg ALLOC by grind]
  all_goals grind [isNF_congr, F_congr, NF.nChords]
