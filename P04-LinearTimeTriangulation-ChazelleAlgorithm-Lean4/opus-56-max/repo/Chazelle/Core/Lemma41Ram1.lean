module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Lemma41Cover
public import Chazelle.Programs.Tactics

/-!
# WP-J, part 6: the greedy grade on the RAM

`ascS`: from `g = 0`, `q = x`, raise `g` while `g + 1 < λ`, `q` is even (read `q / 2` from the
halving table) and `x + 2^(g+1) ≤ b` (read `2^(g+1)` from the power table). It ends with
`g = nextG λ b x` and `q = x / 2^g` (`ascS_exec`).

Registers (band `bL41 = 16`): `160010` x, `160011` b, `160012` g, `160013` q, `160016`–`160019`
scratch, `160020` halving table base, `160021` power table base, `160024` the constant `1`,
`160025` the loop flag, `160026` λ.
-/

namespace Chazelle.Core.L41

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## Arithmetic of the ascending search -/

variable {x g lam b D PW ri rn j₀ : ℕ} {c0 c : Config}

theorem dvd_succ_iff (h : 2 ^ g ∣ x) : 2 ^ (g + 1) ∣ x ↔ (x / 2 ^ g) % 2 = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ (by positivity), pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)]
  omega

theorem div_succ (x g : ℕ) : x / 2 ^ (g + 1) = x / 2 ^ g / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

/-- If `g` satisfies the grade condition but `g + 1` does not (or is out of range), `g` is the
greedy grade. -/
theorem nextG_eq_of (hg : g ≤ lam - 1) (hok : GradeOK b x g)
    (hno : g + 1 ≤ lam - 1 → ¬ GradeOK b x (g + 1)) : nextG lam b x = g := by
  apply le_antisymm
  · by_contra hc
    push Not at hc
    exact hno (by have := nextG_le lam b x; omega)
      (gradeOK_mono (auto nextG_spec) hc)
  · exact le_nextG hg hok

/-! ## The program -/

/-- One step of the ascending search. -/
def ascBody : Stmt := .instr (.addN 160016 160012 160024) ;;
  .ifLtN 160016 160026
    (block [.addN 160017 160020 160013, .loadN 160017 160017, .addN 160018 160017 160017] ;;
      .ifLtN 160018 160013 (.instr (.constN 160025 1))
        (block [.addN 160019 160021 160016, .loadN 160019 160019,
            .addN 160019 160010 160019] ;;
          .ifLtN 160011 160019 (.instr (.constN 160025 1))
            (block [.copyN 160013 160017, .copyN 160012 160016])))
    (.instr (.constN 160025 1))

/-- **The greedy grade.** -/
def ascS : Stmt := block [.constN 160025 0, .constN 160012 0, .copyN 160013 160010] ;;
  .whileLtN 160025 160024 ascBody

/-- The registers written by `ascS`. -/
def AscRG (r : ℕ) : Prop := r = 160012 ∨ r = 160013 ∨ (160016 ≤ r ∧ r ≤ 160019) ∨ r = 160025

attribute [grind =] AscRG

section proofs

variable {P : Polygon} {W : ℕ}

/-- The state of the ascending search. -/
def AscInv (lam b x : ℕ) (c0 c : Config) : Prop :=
  (agreesOn r c c0, ¬ AscRG r) ∧ c.nmem = c0.nmem ∧ c.rreg = c0.rreg ∧
    c.rmem = c0.rmem ∧ c.output = c0.output ∧ c.nreg 160012 ≤ lam - 1 ∧
    GradeOK b x (c.nreg 160012) ∧ c.nreg 160013 = x / 2 ^ c.nreg 160012 ∧
    (c.nreg 160025 = 0 ∨ (c.nreg 160025 = 1 ∧ c.nreg 160012 = nextG lam b x))

section
variable (hw : WordsBounded W c)
include hw

set_option maxHeartbeats 4000000 in
/-- One step of the ascending search. -/
theorem ascBody_exec
    (h10 : c0.nreg 160010 = x) (h11 : c0.nreg 160011 = b) (h26 : c0.nreg 160026 = lam)
    (h24 : c0.nreg 160024 = 1) (h20 : c0.nreg 160020 = D) (h21 : c0.nreg 160021 = PW)
    (hD : ∀ y, y ≤ b → c0.nmem (D + y) = y / 2)
    (hPW : ∀ i, i ≤ lam → c0.nmem (PW + i) = 2 ^ i)
    (hWD : D + b ≤ W) (hWP : PW + lam ≤ W) (hWx : b + 2 ^ lam ≤ W)
    (hI : AscInv lam b x c0 c) (hf : c.nreg 160025 = 0) :
    ∃ c' k, Exec P W ascBody c c' k ∧ AscInv lam b x c0 c' ∧
      20 * ((lam - c'.nreg 160012) + (1 - c'.nreg 160025)) + k + 2 ≤
        20 * ((lam - c.nreg 160012) + (1 - c.nreg 160025)) := by
  obtain ⟨hr, hm, hrr, hrm, ho, hgl, hok, hq, -⟩ := hI
  have r10 : c.nreg 160010 = x := by grind
  have r11 : c.nreg 160011 = b := by grind
  have r26 : c.nreg 160026 = lam := by grind
  have r21 : c.nreg 160021 = PW := by grind
  set g := c.nreg 160012 with hg
  have hxb := hok.2
  have hqx : x / 2 ^ g ≤ x := Nat.div_le_self _ _
  have hpg := Nat.one_le_two_pow (n := g)
  have hpl : 2 ^ g ≤ 2 ^ lam := auto Nat.pow_le_pow_right
  -- the counter step
  have e1 := Exec.addN (P := P) hw 160016 160012 160024 (by rw [show c.nreg 160024 = 1 by grind]; omega)
  set c1 := { c with nreg := upd c.nreg 160016 (c.nreg 160012 + c.nreg 160024) } with hc1
  have k1 : keeps c1 c [160016] := by grind
  have h16 : c1.nreg 160016 = g + 1 := by
    grind
  -- a stopping step: the flag is set, the grade is the greedy one
  have stop : ∀ c2 : Config, WordsBounded W c2 → (agreesOn r c2 c, ¬ AscRG r) →
      c2.nmem = c.nmem → c2.rreg = c.rreg → c2.rmem = c.rmem → c2.output = c.output →
      c2.nreg 160012 = g → c2.nreg 160013 = x / 2 ^ g → nextG lam b x = g →
      Exec P W (.instr (.constN 160025 1)) c2 { c2 with nreg := upd c2.nreg 160025 1 } 1 ∧
        AscInv lam b x c0 { c2 with nreg := upd c2.nreg 160025 1 } := by
    intro c2 hw2 hr2 hm2 hrr2 hrm2 ho2 hg2 hq2 hn
    refine ⟨auto Exec.constN hw2 160025 1, ?_⟩
    grind [AscInv]
  unfold ascBody
  by_cases hA : c1.nreg 160016 < c1.nreg 160026
  · rwd [h16, k1, r26] at hA
    -- read `q / 2`
    obtain ⟨c2, k2, e2, hk2, hw2, h17, h18, k2r, hm2, hrr2, hrm2, ho2⟩ : runsEq P W (block [.addN 160017 160020 160013, .loadN 160017 160017, .addN 160018 160017 160017]) c1 3 c2,
      WordsBounded W c2 ∧ c2.nreg 160017 = x / 2 ^ g / 2 ∧
        c2.nreg 160018 = x / 2 ^ g / 2 + x / 2 ^ g / 2 ∧
        keeps c2 c1 [160017, 160018] ∧ c2.nmem = c.nmem ∧
        sameRest c2 c := by
      have q1 : c1.nreg 160020 = D := by grind
      have q2 : c1.nreg 160013 = x / 2 ^ g := by grind
      have md : c1.nmem (D + x / 2 ^ g) = x / 2 ^ g / 2 := by
        rw [hm]; grind
      have e1w := e1.wb_right
      exec_block
      all_goals grind
    have fr2 : agreesOn r c2 c, ¬ AscRG r := by grind
    have q2 : c2.nreg 160013 = x / 2 ^ g := by
      grind
    by_cases hodd : c2.nreg 160018 < c2.nreg 160013
    · rw [h18, q2] at hodd
      obtain ⟨e3, hI3⟩ := auto stop c2 hw2 fr2 hm2 hrr2 hrm2 ho2 _ q2
        (nextG_eq_of hgl hok fun _ hg1 => by
          grind [dvd_succ_iff])
      refine ⟨_, _, e1 ;; auto .ifLtN_true _
        (e2 ;; auto .ifLtN_true), hI3, ?_⟩
      grind
    · have hdv := auto (dvd_succ_iff hok.1).mpr
      obtain ⟨c4, k4, e4, hk4, hw4, h19, k4r, hm4, hrr4, hrm4, ho4⟩ : runsEq P W (block [.addN 160019 160021 160016, .loadN 160019 160019, .addN 160019 160010 160019]) c2 3 c4,
        WordsBounded W c4 ∧ c4.nreg 160019 = x + 2 ^ (g + 1) ∧
          keeps c4 c2 [160019] ∧ c4.nmem = c.nmem ∧
          sameRest c4 c := by
        have q21 : c2.nreg 160021 = PW := by grind
        have q16 : c2.nreg 160016 = g + 1 := by grind
        have q10 : c2.nreg 160010 = x := by grind
        have mp : c2.nmem (PW + (g + 1)) = 2 ^ (g + 1) := by grind
        exec_block
        all_goals grind
      have r11' : c4.nreg 160011 = b := by grind
      by_cases hB : c4.nreg 160011 < c4.nreg 160019
      · rw [r11', h19] at hB
        obtain ⟨e5, hI5⟩ := auto stop c4 hw4 _ hm4 hrr4 hrm4 ho4
          _ _
          (auto nextG_eq_of)
        refine ⟨_, _, e1 ;; auto .ifLtN_true
          _ (e2 ;; auto .ifLtN_false
          _ (e4 ;; auto .ifLtN_true)),
          hI5, ?_⟩
        grind
      · rw [r11', h19] at hB
        obtain ⟨c6, k6, e6, hk6⟩ : runsEq P W (block [.copyN 160013 160017, .copyN 160012 160016]) c4 2 c6,
          WordsBounded W c6 ∧ c6.nreg 160012 = g + 1 ∧ c6.nreg 160013 = x / 2 ^ g / 2 ∧
            keeps c6 c4 [160012, 160013] ∧ c6.nmem = c.nmem ∧
            sameRest c6 c := by
          exec_block
          grind
        refine ⟨c6, _, e1 ;; auto .ifLtN_true
          _ (e2 ;; auto .ifLtN_false
          _ (e4 ;; auto .ifLtN_false)),
          ⟨fun r hr' => ?_, by grind, by grind, by grind, by grind,
            ?_, ?_, ?_, Or.inl ?_⟩, ?_⟩
        all_goals grind [div_succ]
  · rwd [h16, k1, r26] at hA
    obtain ⟨e3, hI3⟩ := auto stop c1 e1.wb_right _ rfl rfl rfl rfl
      _ _
      (auto nextG_eq_of)
    refine ⟨_, _, e1 ;; auto .ifLtN_false, hI3, ?_⟩
    grind

/-- **The greedy grade on the RAM.** -/
theorem ascS_exec
    (h10 : c.nreg 160010 = x) (h11 : c.nreg 160011 = b) (h26 : c.nreg 160026 = lam)
    (h24 : c.nreg 160024 = 1) (h20 : c.nreg 160020 = D) (h21 : c.nreg 160021 = PW)
    (hl : 1 ≤ lam) (hx : x < b)
    (hD : ∀ y, y ≤ b → c.nmem (D + y) = y / 2)
    (hPW : ∀ i, i ≤ lam → c.nmem (PW + i) = 2 ^ i)
    (hWD : D + b ≤ W) (hWP : PW + lam ≤ W) (hWx : b + 2 ^ lam ≤ W) :
    runs P W ascS c (20 * lam + 30) c', WordsBounded W c' ∧
      c'.nreg 160012 = nextG lam b x ∧ c'.nreg 160013 = x / 2 ^ nextG lam b x ∧
      (agreesOn r c' c, ¬ AscRG r) ∧ c'.nmem = c.nmem ∧ sameRest c' c := by
  unfold ascS
  obtain ⟨c1, k1, e1, hk1, hw1, hI1, hf1⟩ : runsEq P W (block [.constN 160025 0, .constN 160012 0, .copyN 160013 160010]) c 3 c1,
    WordsBounded W c1 ∧ AscInv lam b x c c1 ∧ c1.nreg 160025 = 0 := by
    exec_block
    all_goals try omega
    refine ⟨rfl, ‹_›, ⟨fun r hr' => ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, Or.inl ?_⟩, ?_⟩
    · grind
    · config_simp; omega
    · config_simp; grind
    all_goals grind
  obtain ⟨c', k, e, ⟨hw', hI'⟩, htest, hk⟩ := auto Exec.whileLtN_potential (W := W)
    (a := 160025) (b := 160024)
    (fun c' => WordsBounded W c' ∧ AscInv lam b x c c')
    (fun c' => 20 * ((lam - c'.nreg 160012) + (1 - c'.nreg 160025))) _
    (fun c2 ⟨hw2, hI2⟩ htest => by
      have r24 : c2.nreg 160024 = 1 := by rw [auto hI2.1]; omega
      obtain ⟨c3, k3, e3, hI3, hp⟩ := auto ascBody_exec (P := P)
      exact ⟨c3, k3, e3, ⟨e3.wb_right, hI3⟩, hp⟩) ⟨hw1, hI1⟩
  obtain ⟨hr', hm', hrr', hrm', ho', hgl', hok', hq', hfl'⟩ := hI'
  rw [show c'.nreg 160024 = 1 by grind] at htest
  rcases hfl' with h0 | ⟨h1, hn⟩
  · omega
  refine ⟨c', k1 + k, e1 ;; e, ?_, hw', hn, by grind, hr', hm', hrr', hrm', ho'⟩
  omega

end

/-- **A counted loop** (as `Cluster.forN`): `while i < n do body`, the body advancing the counter
register `ri` by one and keeping the bound register `rn`; cost `≤ (B + 2) (n - j₀) + 2`. -/
theorem forN {body : Stmt} (I : ℕ → Config → Prop) (n B : ℕ)
    (hI : ∀ j c, I j c → WordsBounded W c ∧ c.nreg ri = j ∧ c.nreg rn = n)
    (hbody : ∀ j c, j < n → I j c → runs P W body c B c', I (j + 1) c')
 (hc : I j₀ c) (hj₀ : j₀ ≤ n) :
    runs P W (.whileLtN ri rn body) c ((B + 2) * (n - j₀) + 2) c', I n c' := by
  obtain ⟨c', k, e, ⟨j'⟩, htest⟩ := auto Exec.whileLtN_potential (W := W) (b := rn) (fun c => ∃ j, I j c ∧ j ≤ n)
    (fun c => (B + 2) * (n - c.nreg ri)) _
    (fun c ⟨j, h, hjn⟩ htest => by
      obtain_hri_2
      obtain_hri
      omega) ⟨j₀, hc, hj₀⟩
  grind
