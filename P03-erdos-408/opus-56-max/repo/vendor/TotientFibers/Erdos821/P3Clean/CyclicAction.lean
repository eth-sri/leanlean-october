module

public import Erdos821.P3Clean.ActionLifting
public import Erdos821.P3Clean.Phases

/-! A finite permutation generates a cyclic residue-translation action. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

variable {V : Type*}

abbrev TranslationCycle (e : Equiv.Perm V) := Additive (Subgroup.zpowers e)

instance translationCycleAddCommGroup (e : Equiv.Perm V) : AddCommGroup (TranslationCycle e) := by
  letI : CommGroup (Subgroup.zpowers e) := IsCyclic.commGroup
  infer_instance

variable (e : Equiv.Perm V)

def cycleAct (r : TranslationCycle e) : V ≃ V := r.toMul.val

def cycleStep : TranslationCycle e :=
  Additive.ofMul ⟨e, Subgroup.mem_zpowers e⟩

theorem cycleAct_step_zsmul (n : ℤ) :
    cycleAct e (n • cycleStep e) = e ^ n := by
  change (Additive.toMul (n • cycleStep e)).val = e ^ n
  simp [cycleStep, toMul_zsmul]

theorem cycleAct_preserves_weight (weight : V → ℝ)
    (h : ∀ v, weight (e v) = weight v) (r) (v) :
    weight (cycleAct e r v) = weight v := by
  obtain ⟨n, hn⟩ := r.toMul.property
  change weight (r.toMul.val v) = weight v
  rw [← hn]
  have hp (n : ℕ) (v : V) : weight ((e ^ n) v) = weight v := by
    induction n with
    | zero => rfl
    | succ n hn =>
      rw [pow_succ']
      exact (h _).trans hn
  have hi (v : V) : weight (e.symm v) = weight v := by
    grind
  have hpi (n : ℕ) (v : V) : weight ((e.symm ^ n) v) = weight v := by
    induction n with
    | zero => rfl
    | succ n hn =>
      rw [pow_succ']
      exact (hi _).trans hn
  cases n with
  | ofNat n => change weight ((e ^ n) v) = weight v; grind
  | negSucc n => simpa only [zpow_negSucc, ← inv_pow, Equiv.Perm.inv_def] using hpi _ v
