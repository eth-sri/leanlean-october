module

public import QPBT.Test.LowDegreeGameMeasurements
public import QPBT.Test.PauliBasisTest

@[expose] public section

open scoped BigOperators

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.LDT.Preliminaries

noncomputable section

abbrev Poly (P : AdmissibleParams) :=
  ↥(MIPStarRE.LDT.Preliminaries.polyFunc P.m (PauliScalar P) P.d)

abbrev PolyPair (P : AdmissibleParams) := Poly P × Poly P

def finCombineEquiv (m : ℕ) : Fin (2 * m + 2) ≃ ((Fin m ⊕ Fin m) ⊕ Fin 2) :=
  (finCongr (by omega)).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin 2))))

def embX (m : ℕ) : Fin m → Fin (2 * m + 2) := fun i => (finCombineEquiv m).symm (.inl (.inl i))
def embZ (m : ℕ) : Fin m → Fin (2 * m + 2) := fun i => (finCombineEquiv m).symm (.inl (.inr i))
def alphaVar (m : ℕ) : Fin (2 * m + 2) := (finCombineEquiv m).symm (.inr 0)
def betaVar (m : ℕ) : Fin (2 * m + 2) := (finCombineEquiv m).symm (.inr 1)
def projX {K : Type*} {m : ℕ} (u : Fin (2 * m + 2) → K) : Fin m → K := fun i => u (embX m i)
def projZ {K : Type*} {m : ℕ} (u : Fin (2 * m + 2) → K) : Fin m → K := fun i => u (embZ m i)

def combinePoly {K : Type*} [CommSemiring K] {m : ℕ}
    (f g : MvPolynomial (Fin m) K) : MvPolynomial (Fin (2 * m + 2)) K :=
  MvPolynomial.X (alphaVar m) * MvPolynomial.rename (embX m) f +
    MvPolynomial.X (betaVar m) * MvPolynomial.rename (embZ m) g

theorem combinePoly_eval {K : Type*} [CommSemiring K] {m : ℕ}
    (f g : MvPolynomial (Fin m) K) (u : Fin (2 * m + 2) → K) :
    MvPolynomial.eval u (combinePoly f g) =
      u (alphaVar m) * MvPolynomial.eval (projX u) f + u (betaVar m) * MvPolynomial.eval (projZ u) g := by
  change _ = u (alphaVar m) * MvPolynomial.eval (u ∘ embX m) f + u (betaVar m) * MvPolynomial.eval (u ∘ embZ m) g
  simp [combinePoly, MvPolynomial.eval_rename]

private theorem x_mul_rename_mem_polyFunc {K : Type*} [CommSemiring K] {m n d : ℕ}
    (hd : 1 ≤ d) {e : Fin m → Fin n} (he : Function.Injective e) {a : Fin n}
    (ha : ∀ i, e i ≠ a) {p : MvPolynomial (Fin m) K} (hp : p ∈ polyFunc m K d) :
    MvPolynomial.X a * MvPolynomial.rename e p ∈ polyFunc n K d := by
  classical
  have hout {j : Fin n} (hj : j ∉ Set.range e) : (MvPolynomial.rename e p).degreeOf j = 0 :=
    Nat.le_zero.mp (MvPolynomial.degreeOf_le_iff.mpr fun s hs => by
      rw [MvPolynomial.support_rename_of_injective he] at hs
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs; simp [Finsupp.mapDomain_notin_range _ _ hj])
  refine (MvPolynomial.mem_restrictDegree _ _ _).mpr fun s hs j => MvPolynomial.degreeOf_le_iff.mp ?_ s hs
  by_cases hj : j = a
  · subst j; rw [mul_comm]
    exact (MvPolynomial.degreeOf_mul_X_self a _).trans (by rw [hout fun ⟨i, hi⟩ => ha i hi]; omega)
  · rw [mul_comm, MvPolynomial.degreeOf_mul_X_of_ne _ hj]
    by_cases hr : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hr; rw [MvPolynomial.degreeOf_rename_of_injective he]; exact degreeOf_le_of_mem_polyFunc hp i
    · rw [hout hr]; exact Nat.zero_le d

theorem combinePoly_mem_polyFunc {K : Type*} [CommSemiring K] {m d : ℕ}
    (hd : 1 ≤ d) {f g : MvPolynomial (Fin m) K} (hf : f ∈ polyFunc m K d) (hg : g ∈ polyFunc m K d) :
    combinePoly f g ∈ polyFunc (2 * m + 2) K d :=
  have hs := (finCombineEquiv m).symm.injective
  Submodule.add_mem _
    (x_mul_rename_mem_polyFunc hd (fun _ _ h => by simpa using hs h) (fun _ h => by simpa using hs h) hf)
    (x_mul_rename_mem_polyFunc hd (fun _ _ h => by simpa using hs h) (fun _ h => by simpa using hs h) hg)

def evalAt {P : AdmissibleParams} (W : PauliKind) (u : Fin P.m → PauliScalar P) (pair : PolyPair P) : PauliScalar P :=
  match W with | .X => MvPolynomial.eval u pair.1.1 | .Z => MvPolynomial.eval u pair.2.1

def combineLinePolynomial {K : Type*} [CommSemiring K] {c : ℕ}
    (aX bX aZ bZ uα vα uβ vβ : K) (f g : Fin (c + 1) → K) : Polynomial K :=
  (Polynomial.C uα + Polynomial.C vα * Polynomial.X) *
      (linePolynomialOfCoefficients f).comp (Polynomial.C aX + Polynomial.C bX * Polynomial.X) +
    (Polynomial.C uβ + Polynomial.C vβ * Polynomial.X) *
      (linePolynomialOfCoefficients g).comp (Polynomial.C aZ + Polynomial.C bZ * Polynomial.X)

theorem combineLinePolynomial_natDegree_le {K : Type*} [CommSemiring K] {c : ℕ}
    (aX bX aZ bZ uα vα uβ vβ : K) (f g : Fin (c + 1) → K) :
    (combineLinePolynomial aX bX aZ bZ uα vα uβ vβ f g).natDegree ≤ c + 1 := by
  have haff (u v : K) : (Polynomial.C u + Polynomial.C v * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C]; simpa using Polynomial.natDegree_X_le (R := K))))
  have hsum (a b u v : K) (h : Fin (c + 1) → K) :
      ((Polynomial.C u + Polynomial.C v * Polynomial.X) *
        (linePolynomialOfCoefficients h).comp (Polynomial.C a + Polynomial.C b * Polynomial.X)).natDegree ≤ c + 1 :=
    Polynomial.natDegree_mul_le.trans (by
      have := haff u v
      have := Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul (linePolynomialOfCoefficients_natDegree_le h) (haff a b)).trans_eq (mul_one c))
      omega)
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (hsum aX bX uα vα f) (hsum aZ bZ uβ vβ g))

def combineLinePoly {K : Type*} [CommSemiring K] {c : ℕ}
    (aX bX aZ bZ uα vα uβ vβ : K) (f g : Fin (c + 1) → K) : Fin (c + 1 + 1) → K :=
  fun i => (combineLinePolynomial aX bX aZ bZ uα vα uβ vβ f g).coeff i.val

def IsCombineLineCompatible {K : Type*} [Field K] {m : ℕ}
    (u v : Fin (2 * m + 2) → K) (uX vX uZ vZ : Fin m → K) (aX bX aZ bZ uα vα uβ vβ : K) : Prop :=
  u (alphaVar m) = uα ∧ v (alphaVar m) = vα ∧ u (betaVar m) = uβ ∧ v (betaVar m) = vβ ∧
    ∀ t : K, projX (u + t • v) = uX + (aX + bX * t) • vX ∧ projZ (u + t • v) = uZ + (aZ + bZ * t) • vZ

theorem combineLinePoly_spec {K : Type*} [Field K] {m c : ℕ}
    (u v : Fin (2 * m + 2) → K) (uX vX uZ vZ : Fin m → K)
    (aX bX aZ bZ uα vα uβ vβ : K) (f g : Fin (c + 1) → K)
    (hcompat : IsCombineLineCompatible u v uX vX uZ vZ aX bX aZ bZ uα vα uβ vβ) :
    ∀ t : K,
      projX (u + t • v) = uX + (aX + bX * t) • vX ∧
      projZ (u + t • v) = uZ + (aZ + bZ * t) • vZ ∧
      evalCoefficient (combineLinePoly aX bX aZ bZ uα vα uβ vβ f g) t =
        (uα + t * vα) * evalCoefficient f (aX + bX * t) + (uβ + t * vβ) * evalCoefficient g (aZ + bZ * t) := fun t => by
  refine ⟨(hcompat.2.2.2.2 t).1, (hcompat.2.2.2.2 t).2, ?_⟩
  have hdeg := combineLinePolynomial_natDegree_le aX bX aZ bZ uα vα uβ vβ f g
  have hev : evalCoefficient (combineLinePoly aX bX aZ bZ uα vα uβ vβ f g) t =
      (combineLinePolynomial aX bX aZ bZ uα vα uβ vβ f g).eval t := by
    rw [Polynomial.eval_eq_sum_range' (n := c + 1 + 1) (by omega) t]
    exact Fin.sum_univ_eq_sum_range (fun k => (combineLinePolynomial aX bX aZ bZ uα vα uβ vβ f g).coeff k * t ^ k) (c + 1 + 1)
  rw [hev, combineLinePolynomial]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp,
    linePolynomialOfCoefficients_eval]; ring

def restrictedLineSeedEvent (L : LdParams) (i : Fin L.m) (sample : LdSpace L × LdSpace L) : Prop :=
  chiIndex L sample.1.seed = i

instance restrictedLineSeedEvent_decidablePred (L : LdParams) (i : Fin L.m) :
    DecidablePred (restrictedLineSeedEvent L i) := fun _ => by unfold restrictedLineSeedEvent; infer_instance

private theorem clDistribution_seedEvent_positive (L : LdParams) (i : Fin L.m)
    (CL : LdSpace L → LdSpace L) (hseed : ∀ z : LdSpace L, (CL z).seed = z.seed) :
    0 < ∑ sample ∈ (clDistribution CL (ldPointCL L)).support.filter (restrictedLineSeedEvent L i),
      (clDistribution CL (ldPointCL L)).weight sample := by
  let z0 : LdSpace L := fun _ => seedOfIndexResidue L i ⟨0, L.seedFiberCard_pos⟩
  refine Finset.sum_pos' (fun a _ => (clDistribution CL (ldPointCL L)).nonnegative a)
    ⟨(CL z0, ldPointCL L z0), Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z0, by simp, rfl⟩, by
      change chiIndex L (CL z0).seed = i; rw [hseed]; exact chiIndex_seedOfIndexResidue L i _⟩,
      Finset.sum_pos' (fun a _ => (uniformDistribution (LdSpace L)).nonnegative a)
        ⟨z0, Finset.mem_filter.mpr ⟨by simp, rfl⟩, by
          simp only [uniformDistribution, Distribution.uniformOnFinset_weight, Finset.mem_univ, if_true]; positivity⟩⟩

theorem restrictedALineSeedEvent_positive (L : LdParams) (i : Fin L.m) :
    0 < ∑ sample ∈ (clDistribution (ldALineCL L) (ldPointCL L)).support.filter (restrictedLineSeedEvent L i),
      (clDistribution (ldALineCL L) (ldPointCL L)).weight sample :=
  clDistribution_seedEvent_positive L i (ldALineCL L) fun _ => rfl

theorem restrictedDLineSeedEvent_positive (L : LdParams) (i : Fin L.m) :
    0 < ∑ sample ∈ (clDistribution (ldDLineCL L) (ldPointCL L)).support.filter (restrictedLineSeedEvent L i),
      (clDistribution (ldDLineCL L) (ldPointCL L)).weight sample :=
  clDistribution_seedEvent_positive L i (ldDLineCL L) fun _ => rfl

def restrictedALinePreDist (L : LdParams) (i : Fin L.m) : Distribution (LdSpace L × LdSpace L) :=
  Distribution.restrict (clDistribution (ldALineCL L) (ldPointCL L)) (restrictedLineSeedEvent L i) (restrictedALineSeedEvent_positive L i)

def restrictedDLinePreDist (L : LdParams) (i : Fin L.m) : Distribution (LdSpace L × LdSpace L) :=
  Distribution.restrict (clDistribution (ldDLineCL L) (ldPointCL L)) (restrictedLineSeedEvent L i) (restrictedDLineSeedEvent_positive L i)

def restrictedALineDist (L : LdParams) (i : Fin L.m) : Distribution (LineDesc L × (Fin L.m → ScalarQ L)) :=
  (restrictedALinePreDist L i).map fun sample => (aLineDescOf L sample.1, sample.2.point)

def restrictedDLineDist (L : LdParams) (i : Fin L.m) : Distribution (LineDesc L × (Fin L.m → ScalarQ L)) :=
  (restrictedDLinePreDist L i).map fun sample => (dLineDescOf L sample.1, sample.2.point)

theorem restrictedALineDist_isProbability (L : LdParams) (i : Fin L.m) : (restrictedALineDist L i).IsProbability :=
  (Distribution.restrict_isProbability _ _ _).map _

theorem restrictedDLineDist_isProbability (L : LdParams) (i : Fin L.m) : (restrictedDLineDist L i).IsProbability :=
  (Distribution.restrict_isProbability _ _ _).map _

end

end MIPStarRE.QPBT
