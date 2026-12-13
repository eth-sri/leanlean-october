module

public import ADR11.Computation.Engine

@[expose] public section

namespace ADR11.Computation

open Finset

def sameSet (a b : List ℕ) : Bool := a.all (· ∈ b) && b.all (· ∈ a)

private theorem decF_eq_iff_sameSet {n : ℕ} {a b : List ℕ} (ha : Valid n a) (hb : Valid n b) :
    decF n a = decF n b ↔ sameSet a b = true := by
  rw [decF_eq_iff ha hb]; simp [sameSet, List.all_eq_true]

def normKey (k : List (ℕ × ℕ)) : List (ℕ × ℕ) := k.filter (·.2 != 0)

private theorem monoVal_normKey {n : ℕ} (len : Finset (Fin n) → ℝ) : ∀ k : List (ℕ × ℕ),
    monoVal len (normKey k) = monoVal len k
  | [] => rfl
  | ae :: k => by by_cases h : ae.2 = 0 <;> simp [normKey, h] <;> exact monoVal_normKey len k

def coefSum (P : List (ℚ × List (ℕ × ℕ))) (k : List (ℕ × ℕ)) : ℚ :=
  ((P.filter fun p => decide (p.2 = k)).map (·.1)).sum

def polyEqB (P Q : List (ℚ × List (ℕ × ℕ))) : Bool :=
  (P.map (·.2) ++ Q.map (·.2)).all fun k => decide (coefSum P k = coefSum Q k)

noncomputable def evalPoly {n : ℕ} (len : Finset (Fin n) → ℝ) (P : List (ℚ × List (ℕ × ℕ))) : ℝ :=
  (P.map fun p => (p.1 : ℝ) * monoVal len p.2).sum

@[simp] theorem evalPoly_nil {n : ℕ} (len : Finset (Fin n) → ℝ) : evalPoly len [] = 0 := rfl
@[simp] theorem evalPoly_cons {n : ℕ} (len : Finset (Fin n) → ℝ) (p : ℚ × List (ℕ × ℕ))
    (P : List (ℚ × List (ℕ × ℕ))) :
    evalPoly len (p :: P) = (p.1 : ℝ) * monoVal len p.2 + evalPoly len P := rfl

private theorem evalPoly_eq_sum_coefSum {n : ℕ} (len : Finset (Fin n) → ℝ)
    (S : Finset (List (ℕ × ℕ))) : ∀ (P : List (ℚ × List (ℕ × ℕ))), (∀ p ∈ P, p.2 ∈ S) →
    evalPoly len P = ∑ k ∈ S, (coefSum P k : ℝ) * monoVal len k
  | [], _ => by simp [evalPoly, coefSum]
  | p :: P, hS => by
    have hcs k : coefSum (p :: P) k = (if p.2 = k then p.1 else 0) + coefSum P k := by
      by_cases h : p.2 = k <;> simp [coefSum, h]
    rw [evalPoly_cons, evalPoly_eq_sum_coefSum len S P fun q hq => hS q (.tail _ hq)]
    simp [hcs, add_mul, sum_add_distrib, apply_ite (fun x : ℚ => (x : ℝ)), hS p (.head _)]

private theorem evalPoly_eq_of_polyEqB {n : ℕ} (len : Finset (Fin n) → ℝ)
    {P Q : List (ℚ × List (ℕ × ℕ))} (h : polyEqB P Q = true) :
    evalPoly len P = evalPoly len Q := by
  simp only [polyEqB, List.all_eq_true, decide_eq_true_eq] at h
  let S := (P.map (·.2) ++ Q.map (·.2)).toFinset
  rw [evalPoly_eq_sum_coefSum len S P (fun p hp => by simp [S]; exact .inl ⟨p.1, hp⟩),
    evalPoly_eq_sum_coefSum len S Q (fun p hp => by simp [S]; exact .inr ⟨p.1, hp⟩)]
  exact sum_congr rfl fun k hk => by rw [h k (List.mem_toFinset.1 hk)]

def collect (M : List CTerm) (u : List ℕ) : List (ℚ × List (ℕ × ℕ)) :=
  (M.filter fun τ => sameSet τ.forest u).map fun τ => (τ.coef, normKey τ.key)

private theorem sum_eq_evalPoly_collect {n : ℕ} (len : Finset (Fin n) → ℝ) (u : List ℕ)
    (hu : Valid n u) : ∀ (M : List CTerm), (∀ τ ∈ M, Valid n τ.forest) →
    (M.map fun τ => if decF n τ.forest = decF n u then τ.val len else 0).sum =
      evalPoly len (collect M u)
  | [], _ => rfl
  | τ :: M, hM => by
    have hiff := decF_eq_iff_sameSet (hM τ (.head _)) hu
    rw [List.map_cons, List.sum_cons, sum_eq_evalPoly_collect len u hu M fun _ h => hM _ (.tail _ h)]
    by_cases h : sameSet τ.forest u = true <;> simp [collect, h, hiff, CTerm.val, monoVal_normKey, evalPoly]

def certTargetsB (n : ℕ) (R : Option (List CTerm))
    (targets : List (List ℕ × List (ℚ × List (ℕ × ℕ)))) : Bool :=
  match R with
  | some M => M.all (fun τ => decide (Valid n τ.forest)) &&
      targets.all (fun t => decide (Valid n t.1) && polyEqB (collect M t.1) t.2)
  | none => false

theorem unrootedDist_eq_of_certTargetsB {n : ℕ} (σ : SpeciesTree (Fin n))
    {H : Finset (Finset (Fin n))} (hσ : σ.clusters = H) (T : BTree) (hwf : T.wfB n H = true)
    (htop : T.code = 2 ^ n - 1) {targets : List (List ℕ × List (ℚ × List (ℕ × ℕ)))}
    (hc : certTargetsB n (T.unrootedL n) targets = true)
    {t : List ℕ} {P : List (ℚ × List (ℕ × ℕ))} (ht : (t, P) ∈ targets)
    {U : Finset (Finset (Fin n))} (hU : decF n t = U) :
    σ.unrootedDist id U = evalPoly σ.length P := by
  unfold certTargetsB at hc; cases hR : T.unrootedL n with
  | none => simp [hR] at hc
  | some M =>
    rw [hR] at hc; simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    rw [SpeciesTree.unrootedDist_eq_unrootedDistOf, hσ,
      T.unrootedL_spec (hσ ▸ σ.isHierarchy) σ.length hwf htop M hR U, ← hU,
      sum_eq_evalPoly_collect σ.length t (hc.2 _ ht).1 M hc.1,
      evalPoly_eq_of_polyEqB σ.length (hc.2 _ ht).2]

end ADR11.Computation
