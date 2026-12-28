module

public import Chazelle.Auto
public import Chazelle.Core.GranRamRm3

/-!
# WP-F, RAM part 9: the worklist loop

`bodyStmt` executes one step `St.step` of the worklist (`body_exec`); `loopStmt` runs it while
the worklist is not empty (`loop_exec`), ending in a machine state of a state with the invariant
and an empty worklist.
-/

namespace Chazelle.Core.Gran

open Machine Programs SignK

@[expose] public section

/-! ## The step in cases -/

section Cases

variable {E : Env} {st : St}

theorem step_dead (h : st.live st.cur ≠ 1) : st.step E = st.pop := by
  grind [St.step]

section
variable (h : st.live st.cur = 1)
include h

theorem step_keep
    (hd : 3 ≤ st.deg (st.s0 st.cur) ∧ 3 ≤ st.deg (st.s1 st.cur)) : st.step E = st.pop := by
  grind [St.step]

theorem step_rm
    (hd : ¬ (3 ≤ st.deg (st.s0 st.cur) ∧ 3 ≤ st.deg (st.s1 st.cur)))
    (hm : ¬ E.γ < st.mu E st.cur) : st.step E = st.remove st.cur (st.mu E st.cur) := by
  grind [St.step]

end

end Cases

/-- A machine state survives a statement changing only temporaries (`≥ 90060`) and no memory. -/
theorem MS.frameT {W : ℕ} {E : Env} {d : Dm} {A₀ : ℕ} {m₀ : ℕ → ℕ} {c c' : Config} {st : St}
    (h : MS W E d A₀ m₀ c st) (hw : WordsBounded W c')
    (hr : agreesOn r c' c, r < 90060) (hm : c'.nmem = c.nmem) :
    MS W E d A₀ m₀ c' st :=
  ⟨hw, auto h.cst.frame, by rw [hm]; exact h.enc,
    by rwd [hr]; exact h.top, by rwd [hr]; exact h.nlive,
    fun a ha => by rw [hm]; exact h.low a ha⟩

/-! ## The body -/

/-- Compute the merged weight; pop if it exceeds `γ`, else remove. -/
def tryStmt : Stmt := muStmt ;; .ifLtN 90014 90078 popStmt rmStmt

/-- **One step of the worklist.** -/
def bodyStmt : Stmt :=
  frontStmt ;; .ifLtN 90063 90019 popStmt
    (xyStmt ;; ndStmt ;; .ifLtN 90066 90020 tryStmt (.ifLtN 90067 90020 tryStmt popStmt))

/-- The registers `muStmt` writes. -/
def Bmu (r : ℕ) : Bool := decide (r = 90061) || decide (90074 ≤ r ∧ r < 90100)

attribute [grind =] Bmu

theorem wr_mu_fine : wr Bmu muStmt = true := by decide

/-- The registers `ndStmt` writes. -/
def Bnd (r : ℕ) : Bool := decide (r = 90061) || decide (90068 ≤ r ∧ r < 90074)

attribute [grind =] Bnd

theorem wr_nd_fine : wr Bnd ndStmt = true := by decide

/-- The registers of the body. -/
def Bbody (r : ℕ) : Bool := decide (90060 ≤ r ∧ r < 90110) || decide (r = 90050) ||
  decide (r = 90051)

attribute [grind =] Bbody

theorem wrS_body : wrS Bbody bodyStmt = true := by decide

theorem try_exec {P : Polygon} {W : ℕ} {E : Env} {d : Dm} {A₀ : ℕ} {m₀ : ℕ → ℕ} {c : Config}
    {st : St} (hE : E.Good) (hM : MS W E d A₀ m₀ c st) (hI : Inv E st) (hD : DimOK E d W)
    (hA : A₀ ≤ d.b0) (hc : st.cur ∈ st.L E) (htop : 0 < st.top)
    (hlow : ¬ (3 ≤ st.deg (st.s0 st.cur) ∧ 3 ≤ st.deg (st.s1 st.cur)))
    (h62 : c.nreg 90062 = st.cur) (h64 : c.nreg 90064 = st.s0 st.cur)
    (h65 : c.nreg 90065 = st.s1 st.cur)
    (h66 : c.nreg 90066 = st.deg (st.s0 st.cur)) (h67 : c.nreg 90067 = st.deg (st.s1 st.cur))
    (h68 : c.nreg 90068 = st.nd0 st.cur) (h69 : c.nreg 90069 = st.nd1 st.cur)
    (h72 : c.nreg 90072 = bit (decide (st.cnt (st.nd0 st.cur) = 1)))
    (h73 : c.nreg 90073 = bit (decide (st.cnt (st.nd1 st.cur) = 1))) :
    runs P W tryStmt c (60 * E.D + 330) c', MS W E d A₀ m₀ c' (st.step E) := by
  obtain ⟨c₁, k₁, e₁, hk₁, m78, -⟩ := mu_exec (P := P) hE hM.wb hM.cst hM.enc hI hD hc h64 h65
    h68 h69 h72 h73 hM.nlive
  have F₁ := exec_frameB e₁ wr_mu_fine
  have g : agreesOn r c₁ c, r < 90100 → r ≠ 90061 → (r < 90074) := by grind
  have hM₁ := auto hM.frameT e₁.wb_right _ F₁.2.2.1
  by_cases hm : E.γ < st.mu E st.cur
  · obtain ⟨c₂, k₂, e₂, hk₂, hM₂, -⟩ := hM₁.pop (P := P)
    refine ⟨c₂, _, e₁ ;; .ifLtN_true (by rw [hM₁.cst.γ, m78]; omega) e₂, by omega, ?_⟩
    grind [St.step]
  · have hI' := hI.step hE htop
    rw [step_rm hc.2 hlow hm] at hI' ⊢
    obtain ⟨c₂, k₂, e₂, hk₂, hM₂, -⟩ := auto rm_exec (P := P)
    exact ⟨c₂, _, e₁ ;; .ifLtN_false (by rw [hM₁.cst.γ, m78]; omega) e₂, by omega, hM₂⟩

/-- **One step of the worklist on the RAM.** -/
theorem body_exec {P : Polygon} {W : ℕ} {E : Env} {d : Dm} {A₀ : ℕ} {m₀ : ℕ → ℕ} {c : Config}
    {st : St} (hE : E.Good) (hM : MS W E d A₀ m₀ c st) (hI : Inv E st) (hD : DimOK E d W)
    (hA : A₀ ≤ d.b0) (htop : 0 < st.top) :
    runs P W bodyStmt c (60 * E.D + 400) c', MS W E d A₀ m₀ c' (st.step E) ∧
      FrameS Bbody c c' := by
  suffices hh : ∃ c' k, Exec P W bodyStmt c c' k ∧ k ≤ 60 * E.D + 400 ∧
      MS W E d A₀ m₀ c' (st.step E) by
    obtain ⟨c', k, e, h1, h2⟩ := hh
    exact ⟨c', k, e, h1, h2, exec_frameS e wrS_body⟩
  obtain ⟨c₁, k₁, e₁, hk₁, f62, f63, hcK, fr, fm⟩ := auto front_exec (P := P)
  have hM₁ := auto hM.frameT e₁.wb_right
  have hl01 := hI.live01 _ hcK
  by_cases hl : st.live st.cur = 1
  swap
  · obtain ⟨c₂, k₂, e₂, hk₂, hM₂, -⟩ := hM₁.pop (P := P)
    refine ⟨c₂, _, e₁ ;; .ifLtN_true (by rw [f63, hM₁.cst.one]; omega) e₂, by omega, ?_⟩
    grind [step_dead]
  have hc : st.cur ∈ st.L E := ⟨hcK, hl⟩
  obtain ⟨c₂, k₂, e₂, hk₂, x64, x65, x66, x67, xr, xm⟩ := auto xy_exec (P := P) hM₁.wb hM₁.cst
    hM₁.enc
  have hM₂ := auto hM₁.frameT e₂.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃, n68, n69, n72, n73, F₃⟩ := auto nd_exec (P := P) hM₂.wb hM₂.cst hM₂.enc
  have hM₃ := auto hM₂.frameT e₃.wb_right _ F₃.2.2.1
  have F₃' := exec_frameB e₃ wr_nd_fine
  have t66 : c₃.nreg 90066 = st.deg (st.s0 st.cur) := by grind
  have t67 : c₃.nreg 90067 = st.deg (st.s1 st.cur) := by grind
  have tryE := fun (hlow : ¬ (3 ≤ st.deg (st.s0 st.cur) ∧ 3 ≤ st.deg (st.s1 st.cur))) =>
    auto try_exec (P := P)
  have hnl : ¬ c₁.nreg 90063 < c₁.nreg 90019 := by rw [f63, hM₁.cst.one, hl]; omega
  by_cases h3X : 3 ≤ st.deg (st.s0 st.cur)
  · by_cases h3Y : 3 ≤ st.deg (st.s1 st.cur)
    · obtain ⟨c₄, k₄, e₄, hk₄, hM₄, -⟩ := hM₃.pop (P := P)
      refine ⟨c₄, _, e₁ ;; .ifLtN_false hnl (e₂ ;; e₃ ;; .ifLtN_false
        (by rw [t66, hM₃.cst.three]; omega) (.ifLtN_false (by rw [t67, hM₃.cst.three]; omega)
          e₄)), by omega, ?_⟩
      grind [step_keep]
    · obtain ⟨c₄, k₄, e₄, hk₄, hM₄⟩ := auto tryE
      exact ⟨c₄, _, e₁ ;; .ifLtN_false hnl (e₂ ;; e₃ ;; .ifLtN_false
        (by rw [t66, hM₃.cst.three]; omega) (.ifLtN_true (by rw [t67, hM₃.cst.three]; omega)
          e₄)), by omega, hM₄⟩
  · obtain ⟨c₄, k₄, e₄, hk₄, hM₄⟩ := auto tryE
    exact ⟨c₄, _, e₁ ;; .ifLtN_false hnl (e₂ ;; e₃ ;; .ifLtN_true
      (by rw [t66, hM₃.cst.three]; omega) e₄), by omega, hM₄⟩

/-! ## The loop -/

/-- **The worklist loop** (`r52 = 0`). -/
def loopStmt : Stmt := .whileLtN 90052 90050 bodyStmt

theorem loop_exec {P : Polygon} {W : ℕ} {E : Env} {d : Dm} {A₀ : ℕ} {m₀ : ℕ → ℕ} {c : Config}
    {st : St} (hE : E.Good) (hM : MS W E d A₀ m₀ c st) (hI : Inv E st) (hD : DimOK E d W)
    (hA : A₀ ≤ d.b0) (h52 : c.nreg 90052 = 0) :
    ∃ c' k st', Exec P W loopStmt c c' k ∧ k ≤ (60 * E.D + 402) * st.meas E + 2 ∧
      MS W E d A₀ m₀ c' st' ∧ Inv E st' ∧ st'.top = 0 ∧
      (agreesOn r c' c, Bbody r = false) := by
  obtain ⟨c', k, e, ⟨st', hM', hI', h52', hr'⟩, hx, hk⟩ := Exec.whileLtN_bounded (b := 90050)
    (fun c₁ => ∃ st₁, MS W E d A₀ m₀ c₁ st₁ ∧ Inv E st₁ ∧ c₁.nreg 90052 = 0 ∧
      (agreesOn r c₁ c, Bbody r = false))
    (fun c₁ => c₁.nreg 90050 + (E.D + 1) * c₁.nreg 90051) (60 * E.D + 400)
    (fun _ ⟨_, h, _⟩ => h.wb)
    (fun c₁ ⟨st₁, hM₁, hI₁, h52₁, hr₁⟩ ht => by
      have htop : 0 < st₁.top := by rw [h52₁, hM₁.top] at ht; omega
      obtain ⟨c₂, k₂, e₂, hk₂, hM₂, F₂⟩ := auto body_exec (P := P)
      have hms := auto measure_step
      refine ⟨c₂, k₂, e₂, ⟨_, hM₂, hI₁.step hE htop, by rwd [F₂.1, h52₁],
        fun r hr => by rw [F₂.1 r hr, hr₁ r hr]⟩, hk₂, ?_⟩
      unfold St.meas at hms
      rw [hM₂.top, hM₂.nlive, hM₁.top, hM₁.nlive]
      omega) ⟨st, hM, hI, h52, fun _ _ => rfl⟩
  refine ⟨c', k, st', e, ?_, hM', hI', ?_, hr'⟩
  · rw [hM.top, hM.nlive] at hk
    unfold St.meas
    omega
  · rw [h52', hM'.top] at hx; omega
