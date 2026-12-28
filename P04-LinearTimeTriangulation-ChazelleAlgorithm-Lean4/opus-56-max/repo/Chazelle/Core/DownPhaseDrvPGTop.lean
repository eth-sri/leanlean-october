module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvPTop

/-!
# Down-phase pieces (D4), part 2: the top of a long leaf from the grade table

`gTop` computes, for a leaf `v_a … v_{a+m}` of `Q` (`a` in `218004`, `m` in `218002`, the
handle of the up-phase data in `218008`), the offset `T ≤ m` of a highest vertex
(`218013 := T`), without scanning the leaf: it reads the row and halving tables of the grade
table (`gSetup`), takes the running maximum of `v_a`, `v_mid`, `v_{a+m}` (`mid = a + ⌊m/2⌋`,
two `cmpUpd`) and runs the grade-table cover `IOrc.topLoop` on `[a, mid]` and on
`[mid, a + m]` (each of length `≤ 2^(μ-1)`, within the cap of the table).  `gTop_exec`.
-/

namespace Chazelle.Core.DrvP

open Machine Machine.Stmt Programs SignK WalkKey

@[expose] public section

/-! ## The program -/

variable {s : TSt} {r₀ d μ m : ℕ}

/-- The constants and the row and halving tables of the grade table. -/
def gSetup : Stmt := block [.constN 170011 1, .constN 170012 0, .constN 170067 2,
  .addN 170056 218008 170067, .loadN 170016 170056, .addN 170056 170056 170011,
  .loadN 170017 170056]

/-- `170046 := a`, `170070 := a + m`, `170072 := a + ⌊m/2⌋`. -/
def gEnds : Stmt := block [.copyN 170046 218004, .addN 170070 218004 218002,
  .addN 170056 170017 218002, .loadN 170071 170056, .addN 170072 218004 170071]

/-- **The top of a long leaf** by the grade table. -/
def gTop : Stmt :=
  gSetup ;; gEnds ;; block [.copyN 170059 170072] ;; IOrc.cmpUpd ;;
  block [.copyN 170059 170070] ;; IOrc.cmpUpd ;;
  block [.copyN 170050 218004, .copyN 170051 170072] ;; IOrc.topLoop ;;
  block [.copyN 170050 170072, .copyN 170051 170070] ;; IOrc.topLoop ;;
  block [.subN 218013 170046 218004]

/-- The registers `gTop` writes. -/
def Bg (r : ℕ) : Bool := decide (170000 ≤ r ∧ r < 170100) || Bk r || r == 218013

attribute [grind =] Bg

theorem wr_gTop : wr Bg gTop = true := by
  decide

/-! ## Execution -/

section exec

variable {P : Polygon} {W : ℕ} {O : OracleIface}

theorem tenv_upd {c : Config} (h : TEnv P W O s c) (v : ℕ)
    (hr : r₀ < 170000 ∨ 170030 ≤ r₀) (hA : r₀ ≠ ALLOC) :
    TEnv P W O s { c with nreg := upd c.nreg r₀ v } :=
  auto h.keep

section
variable (hμ : 1 ≤ μ)
include hμ

theorem log_le_of_half (hd : d ≤ 2 ^ (μ - 1)) :
    Nat.log 2 (2 * d) ≤ μ := by
  calc Nat.log 2 (2 * d) ≤ Nat.log 2 (2 ^ μ) := Nat.log_mono_right (by
      have : 2 ^ μ = 2 * 2 ^ (μ - 1) := by
        rw [← pow_succ']; grind
      omega)
    _ = μ := auto Nat.log_pow _ μ

theorem half_le (hm : m ≤ 2 ^ μ) : m / 2 ≤ 2 ^ (μ - 1) ∧
    m - m / 2 ≤ 2 ^ (μ - 1) := by
  have : 2 ^ μ = 2 * 2 ^ (μ - 1) := by
    rw [← pow_succ']; grind
  omega

end

set_option maxHeartbeats 1000000 in
/-- **The top of a long leaf** `v_a … v_{a+m}` (`1 ≤ μ`, `m ≤ 2^μ`, at least `μ` grades in the
table): `218013 := T ≤ m` with `v_{a+T}` at least as high as every vertex of the leaf. -/
theorem gTop_exec (c : Config) (hw : WordsBounded W c) (hG : P.GoodEnv)
    (hW : hostWords P.n ≤ W) (hmem : ∀ a, a < s.A₀ → c.nmem a = s.m₀ a)
    (hal : s.A₀ ≤ c.nreg ALLOC) (hgr : Robust s.A₀ s.m₀ fun m => GradeRaw O P m s.h s.A₀)
    (hh : c.nreg 218008 = s.h) (hμ1 : 1 ≤ μ) (hμ : c.nreg 218002 ≤ 2 ^ μ)
    (hμΛ : μ ≤ s.m₀ s.h) (ham : c.nreg 218004 + c.nreg 218002 + 1 ≤ P.n) :
    runs P W gTop c (1204 * μ + 600) c', FrameB Bg c c' ∧
      c'.nreg 218013 ≤ c.nreg 218002 ∧
      ∀ j, j ≤ c.nreg 218002 →
        IOrc.Y P (c.nreg 218004 + j) ≤ IOrc.Y P (c.nreg 218004 + c'.nreg 218013) := by
  have hlow := ShootCut.grade_low hgr
  have hA := hw.1 ALLOC
  set a := c.nreg 218004 with ha
  set m := c.nreg 218002 with hm
  have hhalf := auto (hgr.holds).2.2.1 m
  obtain ⟨c₁, k₁, e₁, hk₁, S₁, r₁, m₁⟩ : runsEq P W gSetup c 7 c₁,
    TEnv P W O s c₁ ∧ (agreesOn r c₁ c, (r < 170000 ∨ 170100 ≤ r)) ∧
      c₁.nmem = c.nmem := by
    exec_block
    all_goals first | omega | skip
    · grind
    · grind
    refine ⟨rfl, ⟨hG, hW, by config_simp, by config_simp, ?_, ?_, by omega, ?_, hgr⟩,
      by grind, rfl⟩
    all_goals grind
  have w₁ := e₁.wb_right
  have a₁ : c₁.nreg 218004 = a := by grind
  have m₁' : c₁.nreg 218002 = m := by grind
  have hm2 : c₁.nmem (s.m₀ (s.h + 3) + m) = m / 2 := by
    grind
  -- 2. the ends and the middle
  obtain ⟨c₂, k₂, e₂, hk₂, S₂, v46, v70, v72, r₂, m₂⟩ : runsEq P W gEnds c₁ 5 c₂,
    TEnv P W O s c₂ ∧ c₂.nreg 170046 = a ∧ c₂.nreg 170070 = a + m ∧
      c₂.nreg 170072 = a + m / 2 ∧ (agreesOn r c₂ c, (r < 170000 ∨ 170100 ≤ r)) ∧
      c₂.nmem = c.nmem := by
    exec_block
    · grind
    · config_simp; rw [S₁.r17, m₁']; grind
    · config_simp; rw [S₁.r17, a₁, m₁', hm2]; grind
    refine ⟨rfl, S₁.keep (fun r h1 h2 => ?_) (fun _ _ => rfl) (by simp [upd, ALLOC]), ?_, ?_, ?_,
      fun r hr => ?_, m₁⟩
    · simp_nreg_mk
    · exact a₁
    · config_simp; rw [a₁, m₁']
    · config_simp; rw [S₁.r17, a₁, m₁', hm2]
    · simp only [Config.nreg_mk, upd]; split_ifs <;> first | (exact r₁ r hr) | omega
  have w₂ := e₂.wb_right
  -- 3. the first comparison (the middle)
  obtain ⟨c₃, k₃, e₃, hk₃, h59, r₃⟩ : runsEq P W (block [.copyN 170059 170072]) c₂ 1 c₃,
    c₃.nreg 170059 = a + m / 2 ∧ c₃ = { c₂ with nreg := upd c₂.nreg 170059 (a + m / 2) } := by
    exec_block
    refine ⟨rfl, by exact v72, ?_⟩
    rw [v72]
  have S₃ : TEnv P W O s c₃ := by rw [r₃]; exact auto tenv_upd
  have c346 : c₃.nreg 170046 = a := by rw [r₃]; exact v46
  obtain ⟨c₄, k₄, e₄, hk₄, u46, f₄, m₄⟩ := auto cmpUpd_exec c₃ e₃.wb_right
  rw [c346, h59] at u46
  have k₄' : agreesOn r c₄ c, (r < 170000 ∨ 170100 ≤ r) → (r < 10000 ∨ 10500 ≤ r) :=
    fun r h1 h2 => by
      rwd [f₄, r₃]
      simp only [upd, ite_eq_right (show r ≠ 170059 by omega)]; exact r₂ r h1
  have c470 : c₄.nreg 170070 = a + m := by
    rwd [f₄, r₃]; exact v70
  have c472 : c₄.nreg 170072 = a + m / 2 := by
    rwd [f₄, r₃]; exact v72
  set v₄ := c₄.nreg 170046 with hv₄
  have hv₄G : a ≤ v₄ ∧ v₄ ≤ a + m := by rw [u46]; split_ifs <;> omega
  have hv₄Y := IOrc.Y_max_le (P := P) (a := a) (b := a + m / 2)
  rw [← u46] at hv₄Y
  -- 4. the second comparison (the end)
  have e₅ := IOrc.exec_copyN_upd (P := P) e₄.wb_right 170059 170070
  set c₅ := { c₄ with nreg := upd c₄.nreg 170059 (c₄.nreg 170070) } with hc₅
  have S₅ : TEnv P W O s c₅ := auto tenv_upd (S₃.keep (fun r h1 h2 => auto f₄ r)
      (fun _ _ => by rw [m₄]) (by rwd [f₄]))
  have c546 : c₅.nreg 170046 = v₄ := by rw [hc₅]; rfl
  have c559 : c₅.nreg 170059 = a + m := by rw [hc₅]; exact c470
  obtain ⟨c₆, k₆, e₆, hk₆, u46', f₆, m₆⟩ := auto cmpUpd_exec c₅ e₅.wb_right
  rw [c546, c559] at u46'
  have w₆ := e₆.wb_right
  have k₆' : agreesOn r c₆ c, (r < 170000 ∨ 170100 ≤ r) → (r < 10000 ∨ 10500 ≤ r) :=
    fun r h1 h2 => by
      rwd [f₆, hc₅]
      simp only [upd, ite_eq_right (show r ≠ 170059 by omega)]; exact k₄' r h1 h2
  have c670 : c₆.nreg 170070 = a + m := by
    rwd [f₆, hc₅]; exact c470
  have c672 : c₆.nreg 170072 = a + m / 2 := by
    rwd [f₆, hc₅]; exact c472
  set v₆ := c₆.nreg 170046 with hv₆
  have hv₆G : a ≤ v₆ ∧ v₆ ≤ a + m := by rw [u46']; split_ifs <;> omega
  have hv₆Y := IOrc.Y_max_le (P := P) (a := v₄) (b := a + m)
  rw [← u46'] at hv₆Y
  obtain ⟨c₇, k₇, e₇, hk₇, x₇, y₇, r₇⟩ : runsEq P W (block [.copyN 170050 218004, .copyN 170051 170072]) c₆ 2 c₇,
    c₇.nreg 170050 = a ∧ c₇.nreg 170051 = a + m / 2 ∧
      c₇ = { c₆ with nreg := upd (upd c₆.nreg 170050 a) 170051 (a + m / 2) } := by
    exec_block
    refine ⟨rfl, by config_simp; rwd [k₆'], by exact c672,
      ?_⟩
    rwd [k₆', c672]
  have w₇ := e₇.wb_right
  have S₇ : TEnv P W O s c₇ := by
    rw [r₇]; exact auto tenv_upd (auto tenv_upd (S₅.keep (fun r h1 h2 => auto f₆ r)
                 (fun _ _ => by rw [m₆]) (by rwd [f₆])))
  have c746 : c₇.nreg 170046 = v₆ := by rw [r₇]; rfl
  have hcap : ∀ d, d ≤ 2 ^ (μ - 1) → d ≤ 2 ^ (s.m₀ s.h - 1) := fun d hd =>
    hd.trans (auto Nat.pow_le_pow_right)
  have hhl := half_le hμ1 hμ
  obtain ⟨c₈, k₈, e₈, hk₈, S₈, g₈, n₈, cov₈, f₈, y₈, m₈⟩ := auto topLoop_exec
    (G := fun v => a ≤ v ∧ v ≤ a + m) c₇ w₇ S₇ x₇ y₇ _ _
    (auto hcap) (by rwa [c746]) _
    (by rw [c746]; exact hv₄Y.1.trans hv₆Y.1) (by rw [c746]; exact hv₄Y.2.trans hv₆Y.1)
    fun v h1 h2 => ⟨h1, by omega⟩
  have w₈ := e₈.wb_right
  have hk₈' : k₈ ≤ 602 * μ + 6 := by
    have := Nat.mul_le_mul_left 602 (auto log_le_of_half hμ1 (d := a + m / 2 - a))
    omega
  have k₈' : agreesOn r c₈ c, (r < 170000 ∨ 170100 ≤ r) → (r < 10000 ∨ 10500 ≤ r) :=
    fun r h1 h2 => by
      rwd [f₈, r₇]
      simp only [upd, ite_eq_right (show r ≠ 170051 by omega), ite_eq_right (show r ≠ 170050 by omega)]
      exact k₆' r h1 h2
  have c870 : c₈.nreg 170070 = a + m := by
    rwd [f₈, r₇]; exact c670
  have c872 : c₈.nreg 170072 = a + m / 2 := by
    rwd [f₈, r₇]; exact c672
  set v₈ := c₈.nreg 170046 with hv₈
  -- 6. the cover of `[mid, a + m]`
  obtain ⟨c₉, k₉, e₉, hk₉, x₉, y₉, r₉⟩ : runsEq P W (block [.copyN 170050 170072, .copyN 170051 170070]) c₈ 2 c₉,
    c₉.nreg 170050 = a + m / 2 ∧ c₉.nreg 170051 = a + m ∧
      c₉ = { c₈ with nreg := upd (upd c₈.nreg 170050 (a + m / 2)) 170051 (a + m) } := by
    exec_block
    refine ⟨rfl, by exact c872, by exact c870, ?_⟩
    rw [c872, c870]
  have w₉ := e₉.wb_right
  have S₉ : TEnv P W O s c₉ := by
    rw [r₉]; exact auto tenv_upd (auto tenv_upd)
  have c946 : c₉.nreg 170046 = v₈ := by rw [r₉]; rfl
  obtain ⟨c₁₀, k₁₀, e₁₀, hk₁₀, S₁₀, g₁₀, n₁₀, cov₁₀, f₁₀, y₁₀, m₁₀⟩ := topLoop_exec
    (G := fun v => a ≤ v ∧ v ≤ a + m) c₉ w₉ S₉ x₉ y₉ (by omega) (by omega)
    (hcap _ (by omega)) (by rwa [c946]) (by rwa [c946])
    (by rw [c946]; exact auto cov₈)
    (by rw [c946]; exact hv₆Y.2.trans (by rwa [← c746]))
    fun v h1 h2 => ⟨by omega, h2⟩
  have w₁₀ := e₁₀.wb_right
  have hk₁₀' : k₁₀ ≤ 602 * μ + 6 := by
    have := Nat.mul_le_mul_left 602 (log_le_of_half hμ1 (d := a + m - (a + m / 2)) (by omega))
    omega
  have k₁₀' : agreesOn r c₁₀ c, (r < 170000 ∨ 170100 ≤ r) → (r < 10000 ∨ 10500 ≤ r) := fun r h1 h2 => by
    rwd [f₁₀, r₉]
    simp only [upd, ite_eq_right (show r ≠ 170051 by omega), ite_eq_right (show r ≠ 170050 by omega)]
    exact k₈' r h1 h2
  set v₁₀ := c₁₀.nreg 170046 with hv₁₀
  obtain ⟨c₁₁, k₁₁, e₁₁, hk₁₁, v13⟩ : runsEq P W (block [.subN 218013 170046 218004]) c₁₀ 1 c₁₁,
    c₁₁.nreg 218013 = c₁₀.nreg 170046 - c₁₀.nreg 218004 := by
    exec_block
    exact ⟨rfl, by config_simp⟩
  have ex : Exec P W gTop c c₁₁ (k₁ + (k₂ + (k₃ + (k₄ + (1 + (k₆ + (k₇ + (k₈ + (k₉ + (k₁₀ +
      k₁₁)))))))))) :=
    e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈ ;; e₉ ;;
      e₁₀ ;; e₁₁
  rw [show c₁₀.nreg 218004 = a from auto k₁₀'] at v13
  refine ⟨_, _, ex, by omega, exec_frameB ex wr_gTop, ?_, fun j hj => ?_⟩
  · omega
  · rw [v13, show a + (v₁₀ - a) = v₁₀ by omega]
    by_cases hj2 : a + j ≤ a + m / 2
    · exact (auto cov₈ _ _ hj2).trans (by rwa [← c946])
    · exact auto cov₁₀
