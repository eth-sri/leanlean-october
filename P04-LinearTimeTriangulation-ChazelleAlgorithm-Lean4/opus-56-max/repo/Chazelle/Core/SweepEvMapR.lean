module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvShot2
public import Chazelle.Core.SweepEvMap4

/-!
# The sweep (WP-D), stage 3: the map of an arrival position of `M₁` to `M` (RAM)

`mapC`: from the arrival edge `pA` (register `eA + 1`) of the walk of `C₁` and its normalised
height code (`eA + 2`), the `b₁`-offset `d = (pA + n₁ - b₁) mod n₁` (`cD`), the validity flag
`cV` (`d < E₁`, not inside the gap, not at the gap start with a positive parameter) and, when
valid, `ψ d` (`cPs`).  `mapE`: the walk edge `mEdge d = (gW + Lst + ψ d) mod n` (`cME`).

Constants (fixed registers `sw 652 … 660`, set by the initialisation): `MapK`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo WalkEmbed SweepRam Sweep
open Chazelle.Visibility (rayPt)

@[expose] public section

/-! ## Registers -/

variable {J : Merge.Junction} {r v i d : ℕ}

def cB1 : ℕ := sw 652
def cN1 : ℕ := sw 653
def cE1 : ℕ := sw 654
def cLL : ℕ := sw 655
def cLD : ℕ := sw 656
def cGL : ℕ := sw 657
def cNW : ℕ := sw 658
def cLE : ℕ := sw 660

def cD : ℕ := sw 2260
def cV : ℕ := sw 2261
def cPs : ℕ := sw 2262
def cME : ℕ := sw 2263

attribute [grind =] cB1 cN1 cE1 cLL cLD cGL cNW cLE cD cV cPs cME

/-- The constants of the map. -/
structure MapK (J : Merge.Junction) (c : Config) : Prop where
  b1 : c.nreg cB1 = b₁ J
  n1 : c.nreg cN1 = J.left.model.W.n
  e1 : c.nreg cE1 = E₁ J
  ll : c.nreg cLL = lL1 J
  ld : c.nreg cLD = J.lδ
  gl : c.nreg cGL = (gW J + Lst J) % J.whole.model.W.n
  nw : c.nreg cNW = J.whole.model.W.n
  le : c.nreg cLE = lL1 J + J.lδ

theorem MapK.fix {W : ℕ} {c₀ c : Config} (h : MapK J c₀)
    (hI : IInv W c₀ c) : MapK J c := by
  have k : ∀ i, 652 ≤ i → i ≤ 660 → c.nreg (sw i) = c₀.nreg (sw i) := fun i h1 h2 =>
    auto hI.hin
  obtain ⟨a⟩ := h
  exact ⟨by grind, by grind,
    by grind, by grind,
    by grind, by grind,
    by grind, by grind⟩

/-! ## The program -/

/-- The gap tests (valid branches set `cV := 1`, the branch beyond the gap `cPs := d - lδ`). -/
def mapGap : Stmt :=
  .ifLtN cLL cD (.ifLtN cD cLE .skip (block [.subN cPs cD cLD, .constN cV 1]))
    (.ifLtN cD cLL (.instr (.constN cV 1)) (.ifLtN K0 (eA + 2) .skip (.instr (.constN cV 1))))

/-- **The offset and validity of an arrival edge.** -/
def mapC : Stmt :=
  block [.addN cD (eA + 1) cN1, .subN cD cD cB1] ;; condSub cD cD cN1 ;;
    block [.constN cV 0, .copyN cPs cD] ;;
      .ifLtN cD cE1 (.ifLtN K0 cLD mapGap (.instr (.constN cV 1))) .skip

/-- **The walk edge of `M`.** -/
def mapE : Stmt := block [.addN cME cGL cPs] ;; condSub cME cME cNW

/-- The validity of a `b₁`-offset with a height code (the arithmetic conditions of `MValid`). -/
def MVal (J : Merge.Junction) (d h : ℕ) : Prop :=
  d < E₁ J ∧ ¬ (0 < J.lδ ∧ lL1 J < d ∧ d < lL1 J + J.lδ) ∧ ¬ (0 < J.lδ ∧ d = lL1 J ∧ h ≠ 0)

/-! ## The run -/

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- The post of the map: the offset, the validity flag and `ψ`; only `cD, cV, cPs` change. -/
def MapPost (J : Merge.Junction) (c c' : Config) (d h : ℕ) : Prop :=
  c'.nreg cD = d ∧ c'.nreg cV ≤ 1 ∧ (c'.nreg cV = 1 ↔ MVal J d h) ∧
    (c'.nreg cV = 1 → c'.nreg cPs = ψ J d) ∧
    keeps c' c [cD, cV, cPs] ∧ c'.nmem = c.nmem

/-- Setting a scratch register to a constant. -/
theorem irs_const (hI : IInv W c₀ c) (hr : IScr r) (hv : v ≤ W) :
    IRS P W c₀ (.instr (.constN r v)) c 1 (fun c' => c'.nreg r = v ∧
      keeps c' c [r] ∧ c'.nmem = c.nmem) :=
  (IRS.reg hI hr (Exec.constN hI.hw r v hv)).mono le_rfl fun c' h => by
    subst h; grind

theorem iscr_sw' (h1 : 700 ≤ i) (h2 : i < 10000) : IScr (sw i) :=
  by grind

section
variable (hI : IInv W c₀ c)
include hI

set_option maxRecDepth 100000 in
/-- **The gap tests.** -/
theorem mapGap_irs (hK : Consts c) (hM : MapK J c)
 (hd : c.nreg cD = d) (hv0 : c.nreg cV = 0) (hps : c.nreg cPs = d)
    (hδ : 0 < J.lδ) (hdE : d < E₁ J) (hW : 1 ≤ W) :
    IRS P W c₀ mapGap c 7 (fun c' => MapPost J c c' d (c.nreg (eA + 2))) := by
  have k0 := hK.1
  have hsc : IScr cV := by grind
  unfold mapGap
  by_cases h1 : c.nreg cLL < c.nreg cD
  · rw [hM.ll, hd] at h1
    refine IRS.mono (K := 5 + 2) (IRS.ifT (by grind [MapK.ll]) ?_) (by norm_num) fun _ h => h
    by_cases h2 : c.nreg cD < c.nreg cLE
    · rw [hM.le, hd] at h2
      refine IRS.mono (K := 0 + 2) (IRS.ifT (by grind [MapK.le]) (IRS.skip hI rfl))
        (by norm_num) ?_
      grind [MapPost, MVal]
    · rw [hM.le, hd] at h2
      refine IRS.mono (IRS.ifF (by grind [MapK.le]) (IRS.block _ hI
        ⟨(show IScr cPs by grind), ⟨hsc, hW⟩, trivial⟩)) (by norm_num) ?_
      rintro c' rfl
      unfold MapPost
      simp only [regB, regI]
      grind [MapK.ld, ψ, MVal]
  · rw [hM.ll, hd] at h1
    refine IRS.mono (K := 5 + 2) (IRS.ifF (by grind [MapK.ll]) ?_) (by norm_num) fun _ h => h
    by_cases h3 : c.nreg cD < c.nreg cLL
    · rw [hM.ll, hd] at h3
      refine IRS.mono (IRS.ifT (by grind [MapK.ll]) (auto irs_const))
        (by norm_num) ?_
      grind [MapPost, MVal, ψ]
    · rw [hM.ll, hd] at h3
      refine IRS.mono (K := 3 + 2) (IRS.ifF (by grind [MapK.ll]) ?_) (by norm_num) fun _ h => h
      by_cases h4 : c.nreg K0 < c.nreg (eA + 2)
      · rw [k0] at h4
        refine IRS.mono (K := 0 + 2) (auto IRS.ifT _ (IRS.skip hI rfl)) (by norm_num) ?_
        grind [MapPost, MVal]
      · rw [k0] at h4
        refine IRS.mono (auto IRS.ifF _ (auto irs_const))
          (by norm_num) ?_
        grind [MapPost, MVal, ψ]

set_option maxRecDepth 100000 in
/-- **The offset and validity of an arrival edge.** -/
theorem mapC_irs (hK₀ : Consts c₀) (hM₀ : MapK J c₀)
    (hpA : c.nreg (eA + 1) < J.left.model.W.n)
    (hW : 2 * J.left.model.W.n ≤ W) :
    IRS P W c₀ mapC c 20 (fun c' => MapPost J c c'
      ((c.nreg (eA + 1) + J.left.model.W.n - b₁ J) % J.left.model.W.n)
      (c.nreg (eA + 2))) := by
  have hM := hM₀.fix hI
  set n₁ := J.left.model.W.n with hn₁
  have hb : b₁ J < n₁ := by
    have := tpos_lt J.left J.m₁
    have hn : n₁ = 2 * J.left.m + 7 := cm_n J.left
    grind [b₁]
  set pA := c.nreg (eA + 1) with hpAd
  set d := (pA + n₁ - b₁ J) % n₁ with hdd
  have hsD : IScr cD := by grind
  have hok1 : okB W c.nmem [.addN cD (eA + 1) cN1, .subN cD cD cB1] c.nreg :=
    ⟨⟨hsD, by rw [hM.n1]; omega⟩, hsD, trivial⟩
  refine IRS.seq (K₂ := 18) (auto IRS.block) ?_ |>.mono (by norm_num) fun _ h => h
  rintro c₁ hI₁ - - rfl
  simp only [regB, regI]
  set f₁ := upd (upd c.nreg cD (c.nreg (eA + 1) + c.nreg cN1)) cD
    (upd c.nreg cD (c.nreg (eA + 1) + c.nreg cN1) cD -
      upd c.nreg cD (c.nreg (eA + 1) + c.nreg cN1) cB1) with hf₁
  have o1 : ∀ r, r ≠ cD → f₁ r = c.nreg r := by grind
  -- 2. `cD := d`
  obtain ⟨c₂, k₂, hk₂, ex₂, v₂, o₂⟩ := condSub_exec (P := P) (c := { c with nreg := f₁ })
    hI₁.hw cD cD cN1
  refine IRS.seq (K₂ := 15) (auto irs_of_out) ?_ |>.mono
    (by norm_num) fun _ h => h
  rintro c₂ hI₂ - - rfl
  obtain ⟨or₂, -, om₂, -⟩ := o₂
  have hn1 : f₁ cN1 = n₁ := by grind [MapK.n1]
  simp only at v₂
  rw [show f₁ cD = pA + n₁ - b₁ J by
      rwd [hf₁, upd_same, upd_same, upd_other, hM.n1, hM.b1], hn1] at v₂
  have vd : c₂.nreg cD = d := by
    rw [v₂, hdd]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]
    · rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]
  have o2 : keeps c₂ c [cD] := by grind
  have hm2 : c₂.nmem = c.nmem := om₂
  -- 3. `cV := 0`, `cPs := d`
  have hok3 : okB W c₂.nmem [.constN cV 0, .copyN cPs cD] c₂.nreg := ⟨⟨by grind, by omega⟩, (show IScr cPs by grind), trivial⟩
  refine IRS.seq (K₂ := 13) (auto IRS.block) ?_ |>.mono (by norm_num) fun _ h => h
  rintro c₃ hI₃ - - rfl
  simp only [regB, regI]
  have nV : cV ≠ cD := by grind
  have nP : cPs ≠ cD := by grind
  have nVP : cV ≠ cPs := by grind
  set f₃ := upd (upd c₂.nreg cV 0) cPs (upd c₂.nreg cV 0 cD) with hf₃
  have d3 : f₃ cD = d := by grind
  have v3 : f₃ cV = 0 := by grind
  have p3 : f₃ cPs = d := by grind
  have o3 : ∀ r, r ≠ cD → r ≠ cV → r ≠ cPs → f₃ r = c.nreg r := by grind
  have e2 : f₃ (eA + 2) = c.nreg (eA + 2) :=
    auto o3
  have lift : ∀ c', MapPost J { c₂ with nreg := f₃ } c' d (f₃ (eA + 2)) →
      MapPost J c c' d (c.nreg (eA + 2)) := by
    grind [MapPost]
  -- 4. the tests
  have hI₃' := hI₃
  have hM3 : MapK J { c₂ with nreg := f₃ } := hM₀.fix hI₃
  by_cases hE : f₃ cD < f₃ cE1
  · have hdE : d < E₁ J := by have := hM3.e1; grind
    refine IRS.mono (K := 11 + 2) (IRS.ifT hE ?_) (by norm_num) fun _ h => h
    have k03 : f₃ K0 = 0 := (hK₀.fix hI₃).1
    by_cases hδ : f₃ K0 < f₃ cLD
    · refine IRS.mono (K := 7 + 2) (IRS.ifT hδ ?_) (by norm_num) fun _ h => h
      exact (mapGap_irs hI₃ (hK₀.fix hI₃) hM3 d3 v3 p3 (by
          have := hM3.ld; grind) hdE (by omega)).mono le_rfl lift
    · have hδ' : J.lδ = 0 := by
        have := hM3.ld; grind
      refine IRS.mono (IRS.ifF hδ (auto irs_const)) (by norm_num) ?_
      grind [ψ, MapPost, MVal]
  · refine IRS.mono (K := 0 + 2) (IRS.ifF hE (IRS.skip hI₃ rfl)) (by norm_num) ?_
    rintro c' rfl
    refine lift _ ⟨d3, by simp only; omega,
      ⟨fun h => by simp only at h; omega, fun h => absurd h.1 (by have := hM3.e1; grind)⟩,
      fun h => by simp only at h; omega, fun _ _ _ _ => rfl, rfl⟩
