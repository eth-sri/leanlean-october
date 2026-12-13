module

public import QPBT.Combining.DirectLowDegree.Game
public import MIPStarRE.LDT.Preliminaries.Polynomials

@[expose] public section

open scoped BigOperators

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.LDT.Preliminaries

noncomputable section

def combinedPointVar (m k : ℕ) (j : Fin m) : Fin (m + k) := finSumFinEquiv (Sum.inl j)
def combinedCoefficientVar (m k : ℕ) (r : Fin k) : Fin (m + k) := finSumFinEquiv (Sum.inr r)

theorem combinedPointVar_injective (m k : ℕ) : Function.Injective (combinedPointVar m k) :=
  fun _ _ h => by simpa using finSumFinEquiv.injective h

theorem combinedCoefficientVar_injective (m k : ℕ) :
    Function.Injective (combinedCoefficientVar m k) :=
  fun _ _ h => by simpa using finSumFinEquiv.injective h

theorem combinedCoefficientVar_ne_combinedPointVar (m k : ℕ) (r : Fin k) (j : Fin m) :
    combinedCoefficientVar m k r ≠ combinedPointVar m k j := fun h => by
  have := finSumFinEquiv.injective h; simp at this

def combinedPointPart {K : Type*} {m k : ℕ} (z : Fin (m + k) → K) : Fin m → K :=
  fun j => z (combinedPointVar m k j)

def combinedCoefficientPart {K : Type*} {m k : ℕ} (z : Fin (m + k) → K) : Fin k → K :=
  fun r => z (combinedCoefficientVar m k r)

def combinedPoint {K : Type*} {m k : ℕ} (u : Fin m → K) (α : Fin k → K) : Fin (m + k) → K :=
  fun i => Sum.elim u α (finSumFinEquiv.symm i)

@[simp] theorem combinedPointPart_combinedPoint {K : Type*} {m k : ℕ}
    (u : Fin m → K) (α : Fin k → K) : combinedPointPart (combinedPoint u α) = u :=
  funext fun j => by simp [combinedPointPart, combinedPoint, combinedPointVar]

@[simp] theorem combinedCoefficientPart_combinedPoint {K : Type*} {m k : ℕ}
    (u : Fin m → K) (α : Fin k → K) : combinedCoefficientPart (combinedPoint u α) = α :=
  funext fun r => by simp [combinedCoefficientPart, combinedPoint, combinedCoefficientVar]

def combinePolyTuple {K : Type*} [CommSemiring K] {m k : ℕ}
    (g : Fin k → MvPolynomial (Fin m) K) : MvPolynomial (Fin (m + k)) K :=
  ∑ r : Fin k, MvPolynomial.X (combinedCoefficientVar m k r) *
    MvPolynomial.rename (combinedPointVar m k) (g r)

theorem combinePolyTuple_eval_combinedPoint {K : Type*} [CommSemiring K] {m k : ℕ}
    (g : Fin k → MvPolynomial (Fin m) K) (u : Fin m → K) (α : Fin k → K) :
    MvPolynomial.eval (combinedPoint u α) (combinePolyTuple g) =
      ∑ r : Fin k, α r * MvPolynomial.eval u (g r) := by
  simp only [combinePolyTuple, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename]
  exact Finset.sum_congr rfl fun r _ => by
    have h1 : combinedPoint u α (combinedCoefficientVar m k r) = α r := by
      simp [combinedPoint, combinedCoefficientVar]
    have h2 : combinedPoint u α ∘ combinedPointVar m k = u := combinedPointPart_combinedPoint u α
    rw [h1, h2]

theorem combinePolyTuple_injective {K : Type*} [CommSemiring K] {m k : ℕ} :
    Function.Injective (combinePolyTuple (K := K) (m := m) (k := k)) := by
  classical
  intro g g' h
  funext r
  let sub : Fin (m + k) → MvPolynomial (Fin m) K :=
    fun i => Sum.elim MvPolynomial.X (fun s => if s = r then 1 else 0) (finSumFinEquiv.symm i)
  have hsub : ∀ f : Fin k → MvPolynomial (Fin m) K, MvPolynomial.aeval sub (combinePolyTuple f) = f r := by
    intro f
    rw [combinePolyTuple, map_sum]
    have hcomp : sub ∘ combinedPointVar m k = (MvPolynomial.X : Fin m → MvPolynomial (Fin m) K) :=
      funext fun j => by simp [Function.comp, sub, combinedPointVar]
    have hterm : ∀ s : Fin k, MvPolynomial.aeval sub
        (MvPolynomial.X (combinedCoefficientVar m k s) * MvPolynomial.rename (combinedPointVar m k) (f s)) =
        if s = r then f s else 0 := fun s => by
      rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, hcomp, MvPolynomial.aeval_X_left_apply]
      simp only [sub, combinedCoefficientVar, Equiv.symm_apply_apply, Sum.elim_inr]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun s _ => hterm s]; simp
  rw [← hsub g, h, hsub g']

theorem mem_polyFunc_of_degreeOf_le {m d : ℕ} {K : Type*} [CommSemiring K]
    {p : MvPolynomial (Fin m) K} (h : ∀ i, p.degreeOf i ≤ d) : p ∈ polyFunc m K d := by
  rw [MvPolynomial.mem_restrictDegree]
  exact fun s hs i => MvPolynomial.degreeOf_le_iff.mp (h i) s hs

theorem combinePolyTuple_mem_polyFunc {K : Type*} [CommSemiring K] {m k d : ℕ}
    (hd : 1 ≤ d) (g : Fin k → MvPolynomial (Fin m) K) (hg : ∀ r, g r ∈ polyFunc m K d) :
    combinePolyTuple g ∈ polyFunc (m + k) K d := by
  classical
  refine Submodule.sum_mem _ fun r _ => mem_polyFunc_of_degreeOf_le fun i =>
    (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
  rcases hi : finSumFinEquiv.symm i with j | s
  · have hi' : i = combinedPointVar m k j := by rw [combinedPointVar, ← hi, Equiv.apply_symm_apply]
    subst hi'
    rw [MvPolynomial.degreeOf_X_of_ne (combinedCoefficientVar_ne_combinedPointVar m k r j).symm,
      zero_add, MvPolynomial.degreeOf_rename_of_injective (combinedPointVar_injective m k)]
    exact degreeOf_le_of_mem_polyFunc (hg r) j
  · have hi' : i = combinedCoefficientVar m k s := by
      rw [combinedCoefficientVar, ← hi, Equiv.apply_symm_apply]
    subst hi'
    have hzero : (MvPolynomial.rename (combinedPointVar m k) (g r)).degreeOf
        (combinedCoefficientVar m k s) = 0 := by
      rw [← Nat.le_zero, MvPolynomial.degreeOf_le_iff]
      intro e he
      rw [MvPolynomial.support_rename_of_injective (combinedPointVar_injective m k)] at he
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
      exact le_of_eq (Finsupp.mapDomain_of_notMem_range t _ fun ⟨j, hj⟩ =>
        combinedCoefficientVar_ne_combinedPointVar m k s j hj.symm)
    rw [hzero, add_zero]
    refine le_trans (MvPolynomial.degreeOf_le_iff.mpr fun e he => ?_) hd
    have h1 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
    subst h1; by_cases hsr : combinedCoefficientVar m k r = combinedCoefficientVar m k s <;> simp [hsr]

@[reducible] def DirectLdParams.combined (D : DirectLdParams) : DirectLdParams where
  q := D.q; m := D.m + D.k; d := D.d; k := 1
  hm := le_trans D.hm (Nat.le_add_right D.m D.k); hd := D.hd; hk := le_refl 1; hq := D.hq

@[simp] theorem DirectLdParams.combined_q (D : DirectLdParams) : D.combined.q = D.q := rfl
@[simp] theorem DirectLdParams.combined_m (D : DirectLdParams) : D.combined.m = D.m + D.k := rfl
@[simp] theorem DirectLdParams.combined_d (D : DirectLdParams) : D.combined.d = D.d := rfl
@[simp] theorem DirectLdParams.combined_k (D : DirectLdParams) : D.combined.k = 1 := rfl

theorem card_directScalarQ (D : DirectLdParams) : Fintype.card (DirectScalarQ D) = D.q := by
  rw [Fintype.card_congr (binaryRepresentation D.model), Fintype.card_fin]

instance instUniqueFinKCombined (D : DirectLdParams) : Unique (Fin D.combined.k) :=
  show Unique (Fin 1) from inferInstance

def directCombinedPolynomial (D : DirectLdParams) (g : DirectPolyTuple D) :
    PolyIndex D.combined.m (DirectScalarQ D) D.d :=
  ⟨combinePolyTuple (fun r => (g r).1), combinePolyTuple_mem_polyFunc D.hd _ fun r => (g r).2⟩

theorem directCombinedPolynomial_eval (D : DirectLdParams) (g : DirectPolyTuple D)
    (u : Fin D.m → DirectScalarQ D) (α : Fin D.k → DirectScalarQ D) :
    MvPolynomial.eval (combinedPoint u α) (directCombinedPolynomial D g).1 =
      ∑ r : Fin D.k, α r * evalDirectPolyTupleAt u g r :=
  combinePolyTuple_eval_combinedPoint _ u α

def IsDirectCombined (D : DirectLdParams)
    (p : PolyIndex D.combined.m (DirectScalarQ D) D.d) : Prop :=
  ∃ g : DirectPolyTuple D, directCombinedPolynomial D g = p

def directTupleOfCombined (D : DirectLdParams)
    (p : PolyIndex D.combined.m (DirectScalarQ D) D.d) : DirectPolyTuple D := by
  classical
  exact if h : IsDirectCombined D p then h.choose else fun _ => 0

@[simp] theorem directTupleOfCombined_directCombinedPolynomial (D : DirectLdParams)
    (g : DirectPolyTuple D) : directTupleOfCombined D (directCombinedPolynomial D g) = g := by
  classical
  have hex : IsDirectCombined D (directCombinedPolynomial D g) := ⟨g, rfl⟩
  rw [directTupleOfCombined, dif_pos hex]
  have hval := combinePolyTuple_injective (congrArg Subtype.val hex.choose_spec)
  exact funext fun r => Subtype.ext (congrFun hval r)

def directTupleOfCombinedTuple (D : DirectLdParams)
    (p : DirectPolyTuple D.combined) : DirectPolyTuple D :=
  directTupleOfCombined D (p default)

end

end MIPStarRE.QPBT
