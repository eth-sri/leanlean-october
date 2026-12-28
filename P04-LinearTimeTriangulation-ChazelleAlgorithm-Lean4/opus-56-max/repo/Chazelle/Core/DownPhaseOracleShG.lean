module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleShF

/-!
# WP-M (E7-B, RAM part 14): the query of the interior shooter

`queryI sh = normI ; branchI sh ; outI`: the normalized query (`normI`), one sub-query
(`L ≤ n - 1`, `plan_one`) or two (`L ≥ n`, `plan_two`) of the chain shooter `sh` (`sqS`), and the
answer (`outI`).  `queryI_exec`: the answer is the first hit of the ray on the subarc, as
`ShooterOK` asks for the interior model.
-/

namespace Chazelle.Core.IOrc

open Machine Programs SignK
open Chazelle.Visibility (rayPt)

@[expose] public section

variable {L γ k₂ k₃ lg Fg cl r : ℕ}

/-- One or two sub-queries. -/
def branchI (sh : Stmt) : Stmt :=
  .ifLtN 170032 170010 (setOne ;; sqS sh)
    (setTwoA ;; sqS sh ;; setTwoB ;; sqS sh)

/-- **The query of the interior shooter.** -/
def queryI (sh : Stmt) : Stmt := normI ;; branchI sh ;; outI

/-- The logarithm of a stretch within a weight bound. -/
theorem log_le_clog_succ (h1 : 1 ≤ L) (h2 : L ≤ γ) :
    Nat.log 2 (2 * L) ≤ Nat.clog 2 γ + 1 := by
  rw [show Nat.log 2 (2 * L) = Nat.log 2 L + 1 by
      rw [mul_comm]; exact auto Nat.log_mul_base]
  have := Nat.log_mono_right (b := 2) h2
  have := Nat.log_le_clog 2 γ
  omega

set_option maxRecDepth 20000 in
theorem cost_one (h2 : k₂ = 5) (h3 : k₃ ≤ 2 * Fg + 1204 * lg + 4500)
    (hl : lg ≤ cl + 1) : k₂ + k₃ + 1 ≤ 4 * Fg + 3000 * (cl + 1) + 18000 := by omega

section exec

variable {P : Polygon} {W : ℕ} {O : OracleIface} {s : Stat}

/-- The frame of the parameter blocks. -/
theorem bset_io (h : Bset r = true) : bandOf r ∈ ioBands ∧ r ≠ ALLOC :=
  by grind

set_option hygiene false

local macro "rw_g₃" : tactic => `(tactic| (
    rw [g₃ _ (by norm_num) (by norm_num) (by decide), bandSet Fs _ (by omega)]; omega))

/-- **The query of the interior shooter.** -/
theorem queryI_exec {sh : Stmt} {F : ℕ → ℕ}
    (hsh : ShooterOK sh oracleBands F O.gradeCtx OkModel) (c : Config) (hw : WordsBounded W c)
    (hS : SEnv P W O s c) (h70 : c.nreg 170070 = 0) (q : QFacts P.sheared s.e₁ s.h₁ s.e₂ s.h₂)
    (hwt : P.sheared.interiorModel.arcWt (P.sheared.interiorModel.key P.sheared ⟨s.e₁, s.h₁⟩)
      (P.sheared.interiorModel.key P.sheared ⟨s.e₂, s.h₂⟩) ≤ s.γ)
    (ho1 : |(s.o.eval P.sheared).1| ≤ P.sheared.coordBound)
    (ho2 : |(s.o.eval P.sheared).2| ≤ P.sheared.coordBound) (hol : s.o.Lt P.n)
    (hoA : s.o.eval P.sheared ∉ P.sheared.interiorModel.arcSet
      (P.sheared.interiorModel.key P.sheared ⟨s.e₁, s.h₁⟩)
      (P.sheared.interiorModel.key P.sheared ⟨s.e₂, s.h₂⟩))
    (hroom : c.nreg ALLOC + (4 * F s.γ + 3000 * (Nat.clog 2 s.γ + 1) + 19000) ≤ W) :
    ∃ c' k, Exec P W (queryI sh) c c' k ∧
      k ≤ 4 * F s.γ + 3000 * (Nat.clog 2 s.γ + 1) + 19000 ∧
      (c'.nreg 140010 = 1 → ∃ t, FirstHit (P.sheared.interiorModel.arcSet
          (P.sheared.interiorModel.key P.sheared ⟨s.e₁, s.h₁⟩)
          (P.sheared.interiorModel.key P.sheared ⟨s.e₂, s.h₂⟩)) (s.o.eval P.sheared) (dirOf s.dir) t ∧
        P.sheared.interiorModel.ProperPos P.sheared P.n ⟨c'.nreg 140011, c'.nreg 140012⟩ ∧
        c'.nreg 140011 < P.sheared.interiorModel.W.n ∧
        P.sheared.interiorModel.pos P.sheared ⟨c'.nreg 140011, c'.nreg 140012⟩ =
          rayPt (s.o.eval P.sheared) (dirOf s.dir) t) ∧
      (c'.nreg 140010 ≠ 1 → NoHit (P.sheared.interiorModel.arcSet
          (P.sheared.interiorModel.key P.sheared ⟨s.e₁, s.h₁⟩)
          (P.sheared.interiorModel.key P.sheared ⟨s.e₂, s.h₂⟩)) (s.o.eval P.sheared) (dirOf s.dir)) ∧
      Frame ioBands c c' k := by
  have_hQ_2
  have hn := hS.n3
  have_he1
  have_S₁
  have hB₁ : BestI P c₁ ∅ (s.o.eval P.sheared) (dirOf s.dir) :=
    bestI_empty (by grind)
  set A := P.sheared.interiorModel.arcSet (P.sheared.interiorModel.key P.sheared ⟨s.e₁, s.h₁⟩)
    (P.sheared.interiorModel.key P.sheared ⟨s.e₂, s.h₂⟩) with hAd
  set z := s.o.eval P.sheared with hzd
  set σ := dirOf s.dir with hσd
  have_bandSet
  have keepSet : ∀ {d d' : Config}, FrameB Bset d d' → SEnv P W O s d → SEnv P W O s d' :=
    fun F hS' => hS'.keep (by grind) (by grind)
      (by grind)
  have hbr : ∃ c₂ k₂, Exec P W (branchI sh) c₁ c₂ k₂ ∧
      k₂ ≤ 4 * F s.γ + 3000 * (Nat.clog 2 s.γ + 1) + 18000 ∧ BestI P c₂ (∅ ∪ A) z σ ∧
      SEnv P W O s c₂ ∧ Frame ioBands c₁ c₂ k₂ := by
    obtain ⟨hpS, hxy, hmod, heen, hee, hL1, hwtL⟩ := qplan q
    unfold branchI
    by_cases hL : spanL (eeOf P.sheared s.e₁ s.h₁ s.e₂ (nh P.sheared s.e₂ s.h₂))
        (nh P.sheared s.e₂ s.h₂) + 1 ≤ P.sheared.n
    · -- one sub-query
      obtain ⟨hsub, hset, hwL⟩ := plan_one q hL
      obtain_c₂_5
      obtain ⟨c₃, k₃, e₃, hk₃, hB₃, S₃, F₃, g₃⟩ := sqS_exec hsh c₂ e₂.wb_right (keepSet Fs S₁)
        (by rw [b33, S₁.r1]) (by rw [b34, S₁.r2]) (by omega) (by omega) (by omega)
        hsub (hwL ▸ hwt) ho1 ho2 hol (by grind) ((fun F hb => hb.keep (by grind)) Fs hB₁)
        (by grind)
      refine ⟨c₃, _, .ifLtN_true (by rw [a32, S₁.r10, ← hQ]; omega) (e₂ ;; e₃), cost_one hk₂ hk₃ hlog,
        by grind, S₃,
        ((frameIO_of_frameB (fun r h => bset_io h) Fs k₂).trans F₃).mono (by simp) (by omega)⟩
    · -- two sub-queries
      obtain ⟨hsubA, hsubB, hset, hwn⟩ := plan_two q (by omega)
      obtain ⟨c₂, k₂, e₂, hk₂, b33, b34, b35, b36, b37, Fs⟩ := setTwoA_exec c₁ e₁.wb_right (by omega)
      have hA₂ : c₂.nreg ALLOC = c.nreg ALLOC := by
        rwd [bandSet, F₁.1]
      have hlogA := log_le_clog_succ (L := 2) (γ := s.γ) (by norm_num) (by omega)
      have hsA : P.sheared.interiorModel.arcSet (P.sheared.interiorModel.key P.sheared ⟨s.e₁, s.h₁⟩)
          (P.sheared.interiorModel.key P.sheared ⟨s.e₂, s.h₂⟩) ⊇ oset P.sheared.interiorWalk s.e₁
          (P.sheared.interiorModel.param P.sheared ⟨s.e₁, s.h₁⟩)
          (2 + P.sheared.interiorModel.param P.sheared ⟨(s.e₁ + 2) % P.sheared.n, 0⟩) := by
        grind
      obtain ⟨c₃, k₃, e₃, hk₃, hB₃, S₃, F₃, g₃⟩ := sqS_exec hsh c₂ e₂.wb_right (keepSet Fs S₁)
        (by rw [b33, S₁.r1]) (by rw [b34, S₁.r2]) b35 b36 b37
        hsubA (by omega) ho1 ho2 hol (fun h => hoA (hsA h)) ((fun F hb => hb.keep (by grind)) Fs hB₁)
        (by grind)
      -- the second sub-query
      have c31 : c₃.nreg 170031 = eeOf P.sheared s.e₁ s.h₁ s.e₂ (nh P.sheared s.e₂ s.h₂) := by
        rw_g₃
      have c30 : c₃.nreg 170030 = nh P.sheared s.e₂ s.h₂ := by
        rw_g₃
      have c32 : c₃.nreg 170032 = spanL (eeOf P.sheared s.e₁ s.h₁ s.e₂ (nh P.sheared s.e₂ s.h₂))
          (nh P.sheared s.e₂ s.h₂) := by
        rw_g₃
      obtain ⟨c₄, k₄, e₄, hk₄, d33, d34, d35, d36, d37, Ft⟩ := setTwoB_exec c₃
        e₃.wb_right S₃ he1
      have hA₄ : c₄.nreg ALLOC ≤ c.nreg ALLOC + k₃ := by
        grind
      have hLB : spanL (eeOf P.sheared s.e₁ s.h₁ s.e₂ (nh P.sheared s.e₂ s.h₂))
          (nh P.sheared s.e₂ s.h₂) - 2 ≤ s.γ := by
        omega
      have hlogB := log_le_clog_succ hsubB.h1 hLB
      have hsB : P.sheared.interiorModel.arcSet (P.sheared.interiorModel.key P.sheared ⟨s.e₁, s.h₁⟩)
          (P.sheared.interiorModel.key P.sheared ⟨s.e₂, s.h₂⟩) ⊇ oset P.sheared.interiorWalk
          ((s.e₁ + 2) % P.sheared.n) (P.sheared.interiorModel.param P.sheared ⟨(s.e₁ + 2) % P.sheared.n, 0⟩)
          ((eeOf P.sheared s.e₁ s.h₁ s.e₂ (nh P.sheared s.e₂ s.h₂) - 2 : ℕ) +
            P.sheared.interiorModel.param P.sheared ⟨((s.e₁ + 2) % P.sheared.n +
              (eeOf P.sheared s.e₁ s.h₁ s.e₂ (nh P.sheared s.e₂ s.h₂) - 2)) % P.sheared.n,
              nh P.sheared s.e₂ s.h₂⟩) := by
        rw [hset]; exact Set.subset_union_right
      obtain ⟨c₅, k₅, e₅, hk₅, hB₅, S₅, F₅, g₅⟩ := sqS_exec hsh c₄ e₄.wb_right (keepSet Ft S₃)
        (by grind) d34 (by omega) (by omega) (by omega)
        hsubB hLB ho1 ho2 hol (fun h => hoA (hsB h)) ((fun F hb => hb.keep (by grind)) Ft hB₃)
        (by grind)
      refine ⟨c₅, _, .ifLtN_false (by rw [a32, S₁.r10, ← hQ]; omega) (e₂ ;; e₃ ;; e₄ ;; e₅),
        by omega, ?_, S₅,
        ((((frameIO_of_frameB (fun r h => bset_io h) Fs k₂).trans F₃).trans
          (frameIO_of_frameB (fun r h => bset_io h) Ft k₄)).trans F₅).mono (by simp) (by omega)⟩
      grind
  obtain ⟨c₂, k₂, e₂, hk₂, hB₂, S₂, F₂⟩ := hbr
  -- the answer
  obtain ⟨c₃, k₃, e₃, hk₃, hhit, hno, F₃⟩ := outI_exec c₂ e₂.wb_right S₂ hB₂
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, fun h => ?_, fun h => ?_,
    (((frameIO_of_frameB (by grind) F₁ k₁).trans F₂).trans (frameIO_of_frameB (fun r hr => io_of_band (by
      simp only [Bout, Bool.or_eq_true, decide_eq_true_eq] at hr; omega)) F₃ k₃)).mono
      (by simp) (by omega)⟩
  · obtain ⟨t, h1, h2⟩ := hhit h
    rw [Set.empty_union] at h1
    grind
  grind [NoHit]
