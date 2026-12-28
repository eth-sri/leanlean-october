module

public import Erdos821.S2.PhysicalPathTask
public import Erdos821.S2.PhysicalCompatibility

/-! Finite physical path expansion for the literal root moment. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Phys

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem offset_step {A : Model F P J m} {n }
    (Q : ResiduePath A n) (i : Fin n) :
    Q.offset i.succ = Q.offset i.castSucc + Q.step i := by
  classical
  exact show (∑ e : Fin n, if e.val < i.succ.val then Q.step e else 0) = (∑ e : Fin n, if e.val < i.castSucc.val then Q.step e else 0) + Q.step i by
      calc
        _ = ∑ e : Fin n,
            ((if e.val < i.castSucc.val then Q.step e else 0) +
              if e = i then Q.step e else 0) := by
              grind
        _ = (∑ e : Fin n, if e.val < i.castSucc.val then Q.step e else 0) +
            ∑ e : Fin n, if e = i then Q.step e else 0 := Finset.sum_add_distrib
        _ = _ := by simp

section
variable (A : Model F P J m)

def oneStepDisplacements  :=
  Finset.univ.image fun c : Fin A.patternCount × A.Labels × P.Aux J =>
    A.k * (A.pattern c.1).D c.2.1 c.2.2

def stepRadius  :=
  (oneStepDisplacements A).sup Int.natAbs

theorem physicalKernel_false_zero_of_not_oneStepDisplacement (s t)
    (h : t.1 - s.1 ∉ oneStepDisplacements A) :
    A.physicalKernel false s t = 0 := by
  classical
  have hraw (π τ : P.Permutations (J + F.ell)) :
      A.physicalRaw false (s.1, P.act π s.2) (t.1, P.act τ t.2) = 0 := by
    unfold Model.physicalRaw
    by_cases hphys : P.physical (J + F.ell) s.1 (P.act π s.2) ∧
        P.physical (J + F.ell) t.1 (P.act τ t.2)
    · rw [ite_eq_left hphys]
      apply Finset.sum_eq_zero
      intro v hv
      apply Finset.sum_eq_zero
      intro u hu
      by_cases hcond : (A.pattern v).compatible (P.act π s.2) (P.act τ t.2) ∧
          (A.pattern v).ban (P.act π s.2) (P.act τ t.2) u ∧
          t.1 = s.1 + A.k * (A.pattern v).D (P.act π s.2) u
      · have hmem : t.1 - s.1 ∈ oneStepDisplacements A := by
          apply Finset.mem_image.mpr
          refine ⟨(v, (P.act π s.2, u)), Finset.mem_univ _, ?_⟩
          grind
        grind
      grind
    grind
  simp [Model.physicalKernel, hraw]

theorem stepRadius_mem {d }
    (hd : d ∈ oneStepDisplacements A) : Int.natAbs d ≤ stepRadius A := Finset.le_sup (s := oneStepDisplacements A) (f := Int.natAbs) (b := d) hd

section
variable (s t : A.State)

theorem physicalKernel_false_zero_of_stepRadius_lt
    (h : stepRadius A < Int.natAbs (t.1 - s.1)) :
    A.physicalKernel false s t = 0 := by
  apply physicalKernel_false_zero_of_not_oneStepDisplacement A s t
  intro hmem
  have hbound := stepRadius_mem A hmem
  omega

theorem physicalKernel_false_time_bound
    (h : A.physicalKernel false s t ≠ 0) :
    Int.natAbs (t.1 - s.1) ≤ stepRadius A := by
  grind [physicalKernel_false_zero_of_stepRadius_lt]

end

def pairedKernel  :=
  kernelComp (A.physicalKernel false) A.adjointKernel

def pairRadius  := 2 * stepRadius A

def pairNeighbors (s : A.State) : Finset A.State :=
  (Finset.Icc (s.1 - pairRadius A) (s.1 + pairRadius A)).product Finset.univ

theorem pairedKernel_zero_of_pairRadius_lt
    (s t) (h : pairRadius A < Int.natAbs (t.1 - s.1)) :
    pairedKernel A s t = 0 := by
  classical
  unfold pairedKernel kernelComp
  rw [show (fun z : A.State => A.physicalKernel false s z * A.adjointKernel z t) = 0 by
      funext z
      change A.physicalKernel false s z * A.adjointKernel z t = 0
      by_cases hs : A.physicalKernel false s z = 0
      · grind
      · by_cases ht : A.physicalKernel false t z = 0
        · simp [Model.adjointKernel, ht]
        · have hsNat := physicalKernel_false_time_bound A s z hs
          have htNat := physicalKernel_false_time_bound A t z ht
          have htAbs : |z.1 - t.1| ≤ (stepRadius A : ℤ) := by
            linarith
          have htriangle : |t.1 - s.1| ≤ (pairRadius A : ℤ) := by
            calc
              |t.1 - s.1| = |(t.1 - z.1) + (z.1 - s.1)| := by simp
              _ ≤ |t.1 - z.1| + |z.1 - s.1| := abs_add_le _ _
              _ ≤ (stepRadius A : ℤ) + (stepRadius A : ℤ) := add_le_add (by grind) (by linarith)
              _ = (pairRadius A : ℤ) := by simp [pairRadius, Nat.cast_mul]; ring
          grind]
  exact tsum_zero

end

structure PathEdge (A : Model F P J m) where
  sourcePerm : P.Permutations (J + F.ell)
  targetPerm : P.Permutations (J + F.ell)
  pattern : Fin A.patternCount
  free : P.Aux J

noncomputable instance pathEdgeFintype (A : Model F P J m) : Fintype (PathEdge A) := by
  classical
  exact Fintype.ofEquiv
    (P.Permutations (J + F.ell) × P.Permutations (J + F.ell) ×
      Fin A.patternCount × P.Aux J)
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
      invFun := fun e => (e.sourcePerm, e.targetPerm, e.pattern, e.free)
      left_inv := by intro x; simp
      right_inv := by grind }

section
variable (A : Model F P J m)

def pathEdgeEquivProduct :
    PathEdge A ≃ P.Permutations (J + F.ell) × P.Permutations (J + F.ell) ×
      Fin A.patternCount × P.Aux J where
  toFun e := (e.sourcePerm, e.targetPerm, e.pattern, e.free)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv e := by simp
  right_inv x := by simp

def pathEdgeSource (s : A.State) (e : PathEdge A) : A.Labels :=
  P.act e.sourcePerm s.2

def pathEdgeTarget (t : A.State) (e : PathEdge A) : A.Labels :=
  P.act e.targetPerm t.2

section
variable (forward : Bool) (s : A.State)

def pathEdgeDelta (e)  :=
  edgeDelta A (A.pattern e.pattern) forward (pathEdgeSource A s e) e.free

section
variable (t : A.State) (e : PathEdge A)

def pathEdgeValid  :=
  P.physical (J + F.ell) s.1 (pathEdgeSource A s e) ∧
  P.physical (J + F.ell) t.1 (pathEdgeTarget A t e) ∧
  (A.pattern e.pattern).compatible (pathEdgeSource A s e) (pathEdgeTarget A t e) ∧
  (A.pattern e.pattern).ban (pathEdgeSource A s e) (pathEdgeTarget A t e) e.free ∧
  t.1 = s.1 + pathEdgeDelta A forward s e

def pathEdgeTerm  :=
  if pathEdgeValid A forward s t e then
    (edgeSymmetryFactor P (J + F.ell) * (A.pattern e.pattern).auxMass e.free *
      (A.pattern e.pattern).physicalTargetMass * A.damping s.1 * A.damping t.1 : ℝ) *
      if forward then
        (A.pattern e.pattern).coefficient
          (P.restrictBig (pathEdgeSource A s e)) (P.restrictBig (pathEdgeTarget A t e))
          (fun g => e.free g.val) *
            imaginaryPower ((A.pattern e.pattern).D (pathEdgeSource A s e) e.free) A.zeta
       else
        star ((A.pattern e.pattern).coefficient
          (P.restrictBig (pathEdgeTarget A t e)) (P.restrictBig (pathEdgeSource A s e))
          (fun g => e.free g.val) *
            imaginaryPower ((A.pattern e.pattern).D (pathEdgeSource A s e) e.free) A.zeta)
  else 0

end

end

def pathEdgeSwapEquiv : PathEdge A ≃ PathEdge A where
  toFun e := ⟨e.targetPerm, e.sourcePerm, e.pattern, e.free⟩
  invFun e := ⟨e.targetPerm, e.sourcePerm, e.pattern, e.free⟩
  left_inv e := by simp
  right_inv e := by simp

end

theorem edgeSymmetryFactor_complex (M) :
    ((Fintype.card (P.Permutations M) : ℂ) ^ 2)⁻¹ =
      edgeSymmetryFactor P M := by
  classical
  simp [edgeSymmetryFactor, Complex.ofReal_inv, Complex.ofReal_pow]

section
variable (A : Model F P J m)

section
variable (s t : A.State)

theorem physicalKernel_false_eq_pathEdge_sum :
    A.physicalKernel false s t = ∑ e : PathEdge A, pathEdgeTerm A true s t e := by
  classical
  have hraw (π τ : P.Permutations (J + F.ell)) :
      edgeSymmetryFactor P (J + F.ell) *
        A.physicalRaw false (s.1, P.act π s.2) (t.1, P.act τ t.2) =
      ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
        pathEdgeTerm A true s t ⟨π, τ, v, u⟩ := by
    unfold Model.physicalRaw
    by_cases hphys : P.physical (J + F.ell) s.1 (P.act π s.2) ∧
        P.physical (J + F.ell) t.1 (P.act τ t.2)
    · rw [ite_eq_left hphys]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro u hu
      by_cases hcond : (A.pattern v).compatible (P.act π s.2) (P.act τ t.2) ∧
          (A.pattern v).ban (P.act π s.2) (P.act τ t.2) u ∧
          t.1 = s.1 + A.k * (A.pattern v).D (P.act π s.2) u
      · rw [hcond.2.2]
        simp [pathEdgeTerm, pathEdgeValid, pathEdgeSource, pathEdgeTarget,
          pathEdgeDelta, edgeDelta, hphys.1, show P.physical (J + F.ell) (s.1 + A.k * ((A.pattern v).D (P.act π s.2) u : ℤ)) (P.act τ t.2) by grind, hcond, Complex.ofReal_mul]
        ring
      · simp [pathEdgeTerm, pathEdgeValid, pathEdgeSource, pathEdgeTarget,
          pathEdgeDelta, edgeDelta, hphys, hcond]
    · have hvalid (v : Fin A.patternCount) (u : P.Aux J) :
          ¬ pathEdgeValid A true s t ⟨π, τ, v, u⟩ := by
        intro hv
        exact hphys ⟨hv.1, hv.2.1⟩
      simp [hphys, pathEdgeTerm, hvalid]
  calc
    A.physicalKernel false s t =
        ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell),
          edgeSymmetryFactor P (J + F.ell) *
            A.physicalRaw false (s.1, P.act π s.2) (t.1, P.act τ t.2) := by
          unfold Model.physicalKernel
          rw [edgeSymmetryFactor_complex]
          simp only [Finset.mul_sum]
    _ = ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell),
          ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
            pathEdgeTerm A true s t ⟨π, τ, v, u⟩ := by
          grind
    _ = _ := by
          symm
          classical
          rw [show ∑ e : PathEdge A, (Erdos821.S2Phys.pathEdgeTerm A Bool.true s t) e =
              ∑ x : P.Permutations (J + F.ell) × P.Permutations (J + F.ell) ×
                Fin A.patternCount × P.Aux J, (Erdos821.S2Phys.pathEdgeTerm A Bool.true s t) _ by
                exact (Equiv.sum_comp (pathEdgeEquivProduct A).symm (Erdos821.S2Phys.pathEdgeTerm A Bool.true s t)).symm]
          simp only [Fintype.sum_prod_type]
          rfl

theorem adjointKernel_eq_pathEdge_sum :
    A.adjointKernel s t = ∑ e : PathEdge A, pathEdgeTerm A false s t e := by
  classical
  rw [Model.adjointKernel, physicalKernel_false_eq_pathEdge_sum A t s, star_sum]
  calc
    _ =
        _ := by
      exact (Equiv.sum_comp (pathEdgeSwapEquiv A)
        (fun e => star (pathEdgeTerm A true t s e))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e he
      classical
      let ν := A.pattern e.pattern
      let a := pathEdgeSource A s e
      let b := pathEdgeTarget A t e
      have hvalid := show pathEdgeValid A true t s ((pathEdgeSwapEquiv A) e) ↔ pathEdgeValid A false s t e by
          classical
          let ν := A.pattern e.pattern
          let a := pathEdgeSource A s e
          let b := pathEdgeTarget A t e
          constructor
          · intro h
            change P.physical (J + F.ell) t.1 b ∧ P.physical (J + F.ell) s.1 a ∧
              ν.compatible b a ∧ ν.ban b a e.free ∧
              s.1 = t.1 + A.k * ν.D b e.free at h
            have hcomp : ν.compatible a b := by
              intro g i hi
              exact (h.2.2.1 g i hi).symm
            have hban : ν.ban a b e.free := by
              intro g i hi j
              exact ⟨(h.2.2.2.1 g i hi j).2, (h.2.2.2.1 g i hi j).1⟩
            have hD := compatible_D_eq ν a b e.free hcomp
            refine ⟨h.2.1, h.1, hcomp, hban, ?_⟩
            rw [← hD] at h
            change t.1 = s.1 + -(A.k * ν.D a e.free)
            omega
          · intro h
            change P.physical (J + F.ell) s.1 a ∧ P.physical (J + F.ell) t.1 b ∧
              ν.compatible a b ∧ ν.ban a b e.free ∧
              t.1 = s.1 + -(A.k * ν.D a e.free) at h
            have hcomp : ν.compatible b a := by
              intro g i hi
              exact (h.2.2.1 g i hi).symm
            have hban : ν.ban b a e.free := by
              intro g i hi j
              exact ⟨(h.2.2.2.1 g i hi j).2, (h.2.2.2.1 g i hi j).1⟩
            have hD := compatible_D_eq ν b a e.free hcomp
            refine ⟨h.2.1, h.1, hcomp, hban, ?_⟩
            change s.1 = t.1 + A.k * ν.D b e.free
            grind
      by_cases hv : pathEdgeValid A false s t e
      · have hD' :
            (A.pattern e.pattern).D (P.act e.sourcePerm s.2) e.free =
              (A.pattern e.pattern).D (P.act e.targetPerm t.2) e.free := by
          simpa [ν, a, b, pathEdgeSource, pathEdgeTarget] using compatible_D_eq ν a b e.free (by exact hv.2.2.1)
        simp only [pathEdgeTerm, ite_eq_left (hvalid.mpr hv), ite_eq_left hv]
        simp [pathEdgeSource, pathEdgeTarget, pathEdgeSwapEquiv,
          star_mul, Complex.conj_ofReal]
        grind
      · simp [pathEdgeTerm, hv, show ¬ pathEdgeValid A true t s ((pathEdgeSwapEquiv A) e) by grind]

end

theorem pathEdgeDelta_forward_bound (s)
    (e) : Int.natAbs (pathEdgeDelta A true s e) ≤ stepRadius A := by
  simpa [pathEdgeDelta, pathEdgeSource, edgeDelta] using stepRadius_mem A
        (Finset.mem_image.mpr ⟨(e.pattern, (pathEdgeSource A s e, e.free)), Finset.mem_univ _, rfl⟩)

theorem pathEdgeDelta_bound (forward)
    (s) (e) :
    Int.natAbs (pathEdgeDelta A forward s e) ≤ stepRadius A := by
  cases forward
  · simpa [pathEdgeDelta, edgeDelta] using pathEdgeDelta_forward_bound A s e
  · exact pathEdgeDelta_forward_bound A s e

theorem pathEdgeTerm_forward_zero_of_pos_ne (s z)
    (e)
    (h : z.1 ≠ s.1 + pathEdgeDelta A true s e) :
    pathEdgeTerm A true s z e = 0 := by
  simp [pathEdgeTerm, show ¬ pathEdgeValid A true s z e by
      intro hv
      exact h hv.2.2.2.2]

theorem pathEdgeTerm_zero_of_pos_ne (forward)
    (s z) (e)
    (h : z.1 ≠ s.1 + pathEdgeDelta A forward s e) :
    pathEdgeTerm A forward s z e = 0 := by
  simp [pathEdgeTerm, show ¬ pathEdgeValid A forward s z e by
      intro hv
      exact h hv.2.2.2.2]

theorem pairNeighbors_sum_at_position (s)
    (p) (hp : p ∈ Finset.Icc (s.1 - (pairRadius A : ℤ))
      (s.1 + pairRadius A)) (f : A.State → ℂ) :
    (∑ z ∈ pairNeighbors A s, if z.1 = p then f z else 0) =
      ∑ a : A.Labels, f (p, a) := by
  classical
  change (∑ z ∈ Finset.Icc (s.1 - pairRadius A)
      (s.1 + pairRadius A) ×ˢ Finset.univ,
        if z.1 = p then f z else 0) = _
  rw [Finset.sum_product, Finset.sum_comm]
  simp [hp]

section
variable (s t : A.State)

def twoEdgeTerm
    (e₀ e₁) (a)  :=
  let mid : A.State := (s.1 + pathEdgeDelta A true s e₀, a)
  pathEdgeTerm A true s mid e₀ * pathEdgeTerm A false mid t e₁

theorem pairedKernel_eq_twoEdgeSum :
    pairedKernel A s t =
      ∑ e₀ : PathEdge A, ∑ a : A.Labels, ∑ e₁ : PathEdge A,
        twoEdgeTerm A s t e₀ e₁ a := by
  classical
  calc
    _ =
        _ :=
      show pairedKernel A s t = ∑ z ∈ pairNeighbors A s, A.physicalKernel false s z * A.adjointKernel z t by
          classical
          unfold pairedKernel kernelComp
          apply tsum_eq_sum
          intro z hz
          have hnot : ¬ |z.1 - s.1| ≤ pairRadius A := by
            intro hc
            apply hz
            have hc' := abs_le.mp hc
            apply Finset.mem_product.mpr
            grind
          have hcast : ¬ Int.natAbs (z.1 - s.1) ≤ pairRadius A := by
            grind
          simp [physicalKernel_false_zero_of_stepRadius_lt A s z (by
              unfold pairRadius at (by omega)
              omega)]
    _ = _ := by
          apply Finset.sum_congr rfl
          intro z hz
          rw [physicalKernel_false_eq_pathEdge_sum, adjointKernel_eq_pathEdge_sum]
    _ = _ := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
    _ = _ := by
          apply Finset.sum_congr rfl
          intro e₀ he₀
          let p : ℤ := s.1 + pathEdgeDelta A true s e₀
          calc
            _ = _ := show ∑ z ∈ pairNeighbors A s, ∑ e₁ : PathEdge A, pathEdgeTerm A true s z e₀ * pathEdgeTerm A false z t e₁ = ∑ z ∈ pairNeighbors A s, if z.1 = p then ∑ e₁ : PathEdge A, pathEdgeTerm A true s z e₀ * pathEdgeTerm A false z t e₁ else 0 by
                      apply Finset.sum_congr rfl
                      intro z hz
                      by_cases hzp : z.1 = p
                      · grind
                      · simp [hzp, by
                            apply pathEdgeTerm_forward_zero_of_pos_ne
                            omega]
            _ = _ := by
                  rw [pairNeighbors_sum_at_position A s p (by have hbound : Int.natAbs (s.1 + pathEdgeDelta A true s e₀ - s.1) ≤ pairRadius A := by
                                                                have hstep := pathEdgeDelta_forward_bound A s e₀
                                                                have hle : stepRadius A ≤ pairRadius A := by unfold pairRadius; omega
                                                                omega
                                                              grind)]
                  apply Finset.sum_congr rfl
                  intro a ha
                  simp [twoEdgeTerm, p]

end

end

def PathData (A : Model F P J m) : ℕ → Type
  | 0 => A.Labels
  | n + 1 => A.Labels × (PathEdge A × PathData A n)

noncomputable instance pathDataFintype (A : Model F P J m) (n : ℕ) : Fintype (PathData A n) := by
  classical
  haveI (g : P.Group) : Fintype (P.Prime g) :=
    Fintype.ofFinset (P.primes g) (by simp)
  induction n with
  | zero => change Fintype A.Labels; infer_instance
  | succ n ih => change Fintype (A.Labels × (PathEdge A × PathData A n)); infer_instance

def pathDataToResiduePath (A : Model F P J m) :
    (n : ℕ) → PathData A n → ResiduePath A n
  | 0, a => ⟨fun _ => a, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0⟩
  | n + 1, d =>
      let Q := pathDataToResiduePath A n d.2.2
      ⟨Fin.cases d.1 Q.labels,
       Fin.cases d.2.1.sourcePerm Q.sourcePerm,
       Fin.cases d.2.1.targetPerm Q.targetPerm,
       Fin.cases d.2.1.pattern Q.pattern,
       Fin.cases d.2.1.free Q.free⟩

section
variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A (n + 1))

def residuePathTail : ResiduePath A n :=
  ⟨fun i => Q.labels i.succ, fun i => Q.sourcePerm i.succ,
    fun i => Q.targetPerm i.succ, fun i => Q.pattern i.succ, fun i => Q.free i.succ⟩

theorem residuePath_step_succ_eq_neg_tail (i) :
    Q.step i.succ = -(residuePathTail Q).step i := by
  simp [ResiduePath.step, ResiduePath.source, residuePathTail,
    edgeForward, edgeDelta]
  omega

end

def residuePathToPathData (A : Model F P J m) :
    (n : ℕ) → ResiduePath A n → PathData A n
  | 0, Q => Q.labels 0
  | n + 1, Q =>
      (Q.labels 0,
        (⟨Q.sourcePerm 0, Q.targetPerm 0, Q.pattern 0, Q.free 0⟩,
          residuePathToPathData A n (residuePathTail Q)))

theorem residuePath_ext {A : Model F P J m} {n }
    {Q R : ResiduePath A n}
    (hlabels : Q.labels = R.labels)
    (hsource : Q.sourcePerm = R.sourcePerm)
    (htarget : Q.targetPerm = R.targetPerm)
    (hpattern : Q.pattern = R.pattern) (hfree : Q.free = R.free) : Q = R := by
  cases Q
  cases R
  simp_all

section
variable (A : Model F P J m)

def pathDataEquivResiduePath (n : ℕ) :
    PathData A n ≃ ResiduePath A n where
  toFun := pathDataToResiduePath A n
  invFun := residuePathToPathData A n
  left_inv := by
    induction n with
    | zero => intro d; rfl
    | succ n ih =>
        intro d
        rcases d with ⟨a, ⟨e, tail⟩⟩
        rw [residuePathToPathData]
        rw [(show residuePathTail (pathDataToResiduePath A (n + 1) (a, (e, tail))) = pathDataToResiduePath A n (a, (e, tail)).2.2 by
            rcases (a, (e, tail)) with ⟨a, ⟨e, tail⟩⟩
            cases e
            apply residuePath_ext <;> funext i <;> simp [pathDataToResiduePath, residuePathTail])]
        exact congrArg (fun x => (a, (e, x))) (ih tail)
  right_inv := by
    induction n with
    | zero =>
        intro Q
        cases Q with
        | mk labels sourcePerm targetPerm pattern free =>
          apply residuePath_ext
          · funext i
            fin_cases i
            rfl
          · funext i
            exact Fin.elim0 i
          · funext i
            exact Fin.elim0 i
          · funext i
            exact Fin.elim0 i
          · funext i
            exact Fin.elim0 i
    | succ n ih =>
        intro Q
        cases Q with
        | mk labels sourcePerm targetPerm pattern free =>
          have hlabels :
              Fin.cases (labels 0) (fun i => labels i.succ) = labels := by
            funext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp
          have hsource :
              Fin.cases (sourcePerm 0) (fun i => sourcePerm i.succ) = sourcePerm := by
            funext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp
          have htarget :
              Fin.cases (targetPerm 0) (fun i => targetPerm i.succ) = targetPerm := by
            funext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp
          have hpattern :
              Fin.cases (pattern 0) (fun i => pattern i.succ) = pattern := by
            funext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp
          have hfree :
              Fin.cases (free 0) (fun i => free i.succ) = free := by
            funext i
            refine Fin.cases ?_ (fun j => ?_) i <;> simp
          let tail : ResiduePath A n := residuePathTail
            ⟨labels, sourcePerm, targetPerm, pattern, free⟩
          have htail := ih tail
          dsimp [residuePathToPathData, pathDataToResiduePath]
          rw [htail]
          apply residuePath_ext
          · simpa [tail, residuePathTail] using hlabels
          · simpa [tail, residuePathTail] using hsource
          · simpa [tail, residuePathTail] using htarget
          · simpa [tail, residuePathTail] using hpattern
          · simpa [tail, residuePathTail] using hfree

def pathDataHead :
    (n : ℕ) → PathData A n → A.Labels
  | 0, a => a
  | _ + 1, d => d.1

section
variable (n : ℕ)

def pathDataPairEquiv :
    PathData A (n + 2) ≃
      A.Labels × PathEdge A × A.Labels × PathEdge A × PathData A n where
  toFun d := d
  invFun d := d
  left_inv _ := rfl
  right_inv _ := rfl

theorem pathData_sum_pairEquiv
    (f : PathData A (n + 2) → ℂ) :
    ∑ d : PathData A (n + 2), f d =
      ∑ a₀ : A.Labels, ∑ e₀ : PathEdge A, ∑ a₁ : A.Labels,
        ∑ e₁ : PathEdge A, ∑ tail : PathData A n,
          f (a₀, (e₀, (a₁, (e₁, tail)))) := by
  classical
  rw [show ∑ d : PathData A (n + 2), f d =
      ∑ x : A.Labels × PathEdge A × A.Labels × PathEdge A × PathData A n,
        f _ by
        exact (Equiv.sum_comp (pathDataPairEquiv A n).symm f).symm]
  simp only [Fintype.sum_prod_type]
  rfl

end

end

def pathDataKernelTerm (A : Model F P J m) :
    (forward : Bool) → (n : ℕ) → PathData A n → A.State → A.State → ℂ
  | _, 0, a, s, t => if s = t ∧ a = s.2 then 1 else 0
  | forward, n + 1, d, s, t =>
      if d.1 = s.2 then
        let e := d.2.1
        let tail := d.2.2
        let mid : A.State :=
          (s.1 + pathEdgeDelta A forward s e, pathDataHead A n tail)
        pathEdgeTerm A forward s mid e * pathDataKernelTerm A (!forward) n tail mid t
      else 0

def pathDataEndState (A : Model F P J m) :
    (forward : Bool) → (n : ℕ) → PathData A n → A.State → A.State
  | _, 0, _, s => s
  | forward, n + 1, d, s =>
      let e := d.2.1
      let tail := d.2.2
      let mid : A.State :=
        (s.1 + pathEdgeDelta A forward s e, pathDataHead A n tail)
      pathDataEndState A (!forward) n tail mid

def pathDataKernelProduct (A : Model F P J m) :
    (forward : Bool) → (n : ℕ) → PathData A n → A.State → ℂ
  | _, 0, _, _ => 1
  | forward, n + 1, d, s =>
      if d.1 = s.2 then
        let e := d.2.1
        let tail := d.2.2
        let mid : A.State :=
          (s.1 + pathEdgeDelta A forward s e, pathDataHead A n tail)
        pathEdgeTerm A forward s mid e * pathDataKernelProduct A (!forward) n tail mid
      else 0

variable (A : Model F P J m)

section
variable (forward : Bool) (n : ℕ) (d : PathData A n) (s : A.State)

theorem pathDataKernelTerm_eq_endpoint_indicator (t) :
    pathDataKernelTerm A forward n d s t =
      if pathDataHead A n d = s.2 ∧ pathDataEndState A forward n d s = t then
        pathDataKernelProduct A forward n d s
      else 0 := by
  induction n generalizing forward s t with
  | zero =>
      by_cases hst : s = t
      · by_cases hhead : d = s.2
        · simp [pathDataKernelTerm, pathDataHead, pathDataEndState,
            pathDataKernelProduct, hst, hhead]
          rfl
        · simp [pathDataKernelTerm, pathDataHead, pathDataEndState,
            pathDataKernelProduct, hst, and_comm]
          rfl
      · simp [pathDataKernelTerm, pathDataHead, pathDataEndState,
          hst, and_comm]
  | succ n ih =>
      rcases d with ⟨a, ⟨e, tail⟩⟩
      by_cases h : a = s.2
      · simp [pathDataKernelTerm, pathDataHead, pathDataEndState,
          pathDataKernelProduct, h, ih]
      · simp [pathDataKernelTerm, pathDataHead, pathDataEndState,
          h]

theorem pathDataKernelTerm_sum_over_terminal_label (z) :
    ∑ b : A.Labels, pathDataKernelTerm A forward n d s (z, b) =
      if pathDataHead A n d = s.2 ∧ (pathDataEndState A forward n d s).1 = z then
        pathDataKernelProduct A forward n d s
      else 0 := by
  classical
  simp_rw [pathDataKernelTerm_eq_endpoint_indicator]
  let e := pathDataEndState A forward n d s
  let K := pathDataKernelProduct A forward n d s
  by_cases hh : pathDataHead A n d = s.2
  · by_cases hp : e.1 = z
    · simpa [hh, hp, e, K] using by
          rw [show (∑ b : A.Labels, if e = (z, b) then K else 0) =
              ∑ b : A.Labels, (fun b => if e = (z, b) then K else 0) b by rfl, show (fun b => if e = (z, b) then K else 0) = fun b => if e.2 = b then K else 0 by grind]
          exact Fintype.sum_ite_eq e.2 (fun _ => K)
    · have hsum : (∑ b : A.Labels, if e = (z, b) then K else 0) = 0 := by
        apply Finset.sum_eq_zero
        grind
      grind
  · simp [hh]

end

section
variable (s : A.State) (β : Type*)

theorem pairNeighbors_sum_comm [Fintype β] (f : A.State → β → ℂ) :
    ∑ u ∈ pairNeighbors A s, ∑ b : β, f u b =
      ∑ b : β, ∑ u ∈ pairNeighbors A s, f u b := by
  classical
  rw [Finset.sum_comm]

theorem pairNeighbors_sum_comm4 (γ δ ε) [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (f : A.State → β → γ → δ → ε → ℂ) :
    ∑ u ∈ pairNeighbors A s, ∑ b : β, ∑ c : γ, ∑ d : δ, ∑ e : ε,
      f u b c d e =
      ∑ b : β, ∑ c : γ, ∑ d : δ, ∑ e : ε,
        ∑ u ∈ pairNeighbors A s, f u b c d e := by
  classical
  calc
    _ = _ :=
          pairNeighbors_sum_comm A s β _
    _ = _ := by
          apply Finset.sum_congr rfl
          intro b hb
          exact pairNeighbors_sum_comm A s γ _
    _ = _ := by
          apply Finset.sum_congr rfl
          intro b hb
          apply Finset.sum_congr rfl
          intro c hc
          exact pairNeighbors_sum_comm A s δ _
    _ = _ := by
          apply Finset.sum_congr rfl
          intro b hb
          apply Finset.sum_congr rfl
          intro c hc
          apply Finset.sum_congr rfl
          intro d hd
          exact pairNeighbors_sum_comm A s ε _

end

theorem pathDataKernelTerm_zero_of_head_ne
    (forward) (n) (d) (s t)
    (h : pathDataHead A n d ≠ s.2) : pathDataKernelTerm A forward n d s t = 0 := by
  cases n with
  | zero =>
      change d ≠ s.2 at h
      simp [pathDataKernelTerm, h]
  | succ n =>
      change d.1 ≠ s.2 at h
      simp [pathDataKernelTerm, h]

theorem secondEdge_pathData_sum_over_state
    (s) (e₀) (a) (e₁)
    (n) (d) (t) :
    ∑ u ∈ pairNeighbors A s,
      pathEdgeTerm A false
          (s.1 + pathEdgeDelta A true s e₀, a) u e₁ *
        pathDataKernelTerm A true n d u t =
      pathEdgeTerm A false
          (s.1 + pathEdgeDelta A true s e₀, a)
          (s.1 + pathEdgeDelta A true s e₀ +
            pathEdgeDelta A false (s.1 + pathEdgeDelta A true s e₀, a) e₁,
            pathDataHead A n d) e₁ *
        pathDataKernelTerm A true n d
          (s.1 + pathEdgeDelta A true s e₀ +
            pathEdgeDelta A false (s.1 + pathEdgeDelta A true s e₀, a) e₁,
            pathDataHead A n d) t := by
  classical
  let mid : A.State := (s.1 + pathEdgeDelta A true s e₀, a)
  let q := mid.1 + pathEdgeDelta A false mid e₁
  let u₀ : A.State := (q, pathDataHead A n d)
  let f : A.State → ℂ := fun u =>
    pathEdgeTerm A false mid u e₁ * pathDataKernelTerm A true n d u t
  have hcollapse : ∀ u : A.State, f u = if u = u₀ then f u else 0 := by
    intro u
    by_cases heq : u = u₀
    · grind
    · have hnot : ¬ (u.1 = q ∧ u.2 = pathDataHead A n d) := by
        grind
      grind [pathEdgeTerm_zero_of_pos_ne, pathDataKernelTerm_zero_of_head_ne]
  calc
    _ = ∑ u ∈ pairNeighbors A s, if u = u₀ then f u else 0 := by
          grind
    _ = _ := show (∑ z ∈ pairNeighbors A s, if z = (q, Erdos821.S2Phys.pathDataHead A n d) then f z else 0) = f (q, Erdos821.S2Phys.pathDataHead A n d) by
        classical
        calc
          _ =
              ∑ z ∈ pairNeighbors A s,
                if z.1 = q then if z.2 = Erdos821.S2Phys.pathDataHead A n d then f z else 0 else 0 := by
                grind
          _ = _ :=
                pairNeighbors_sum_at_position A s q (show q ∈ Finset.Icc (s.1 - (pairRadius A : ℤ)) (s.1 + (pairRadius A : ℤ)) by simpa [q, mid] using (by
                    let mid : A.State := (s.1 + pathEdgeDelta A true s e₀, a)
                    let δ₀ := pathEdgeDelta A true s e₀
                    let δ₁ := pathEdgeDelta A false mid e₁
                    have h₀cast : Int.natAbs δ₀ ≤ stepRadius A := by
                      exact_mod_cast pathEdgeDelta_bound A true s e₀
                    have h₁cast : Int.natAbs δ₁ ≤ stepRadius A := by
                      exact_mod_cast pathEdgeDelta_bound A false mid e₁
                    have hpos : s.1 + δ₀ + δ₁ - s.1 = δ₀ + δ₁ := by ring
                    have hbound : |(s.1 + δ₀ + δ₁) - s.1| ≤ (pairRadius A : ℤ) := by
                      rw [hpos]
                      calc
                        |δ₀ + δ₁| ≤ |δ₀| + |δ₁| := abs_add_le _ _
                        _ ≤ _ := add_le_add (show |δ₀| ≤ stepRadius A by linarith) (show |δ₁| ≤ stepRadius A by linarith)
                        _ = (pairRadius A : ℤ) := by simp [pairRadius, Nat.cast_mul]; ring
                    grind))
                  _
          _ = _ := by simp
    _ = _ := by ring

theorem pairedKernelPower_eq_pathData (r) :
    ∀ s t,
      kernelPower (pairedKernel A) r s t =
        ∑ d : PathData A (2 * r), pathDataKernelTerm A true (2 * r) d s t := by
  induction r with
  | zero =>
      intro s t
      let : Decidable (s = t) := Classical.propDecidable _
      change (if s = t then 1 else 0) =
        ∑ d : A.Labels, pathDataKernelTerm A true 0 d s t
      by_cases h : s = t
      · subst t
        simp only [pathDataKernelTerm, PathData, true_and]
        rw [Fintype.sum_ite_eq']
        simp
      · simp [pathDataKernelTerm, h]
  | succ r ih =>
      intro s t
      calc
        _ =
            _ :=
          show kernelComp (pairedKernel A) (Erdos821.Blueprint.Graph.kernelPower (Erdos821.S2Phys.pairedKernel A) r) s t = ∑ z ∈ pairNeighbors A s, pairedKernel A s z * (Erdos821.Blueprint.Graph.kernelPower (Erdos821.S2Phys.pairedKernel A) r) z t by
              unfold kernelComp
              apply tsum_eq_sum
              intro z hz
              simp [show pairedKernel A s z = 0 by
                  have hnot : ¬ |z.1 - s.1| ≤ pairRadius A := by
                    intro hc
                    apply hz
                    have hc' := abs_le.mp hc
                    apply Finset.mem_product.mpr
                    grind
                  grind [pairedKernel_zero_of_pairRadius_lt]]
        _ = ∑ u ∈ pairNeighbors A s,
              pairedKernel A s u *
                ∑ tail : PathData A (2 * r),
                  pathDataKernelTerm A true (2 * r) tail u t := by
              grind
        _ = _ :=
              by
                  classical
                  calc
                    _ = _ := by
                          apply Finset.sum_congr rfl
                          intro u hu
                          rw [pairedKernel_eq_twoEdgeSum]
                    _ = _ := by
                          simp_rw [Finset.sum_mul, Finset.mul_sum, twoEdgeTerm, mul_assoc]
                          rw [pairNeighbors_sum_comm4]
                    _ = ∑ e₀ : PathEdge A, ∑ a₁ : A.Labels, ∑ e₁ : PathEdge A,
                          ∑ tail : PathData A (2 * r),
                            twoEdgeTerm A s
                                (s.1 + pathEdgeDelta A true s e₀ +
                                  pathEdgeDelta A false (s.1 + pathEdgeDelta A true s e₀, a₁) e₁,
                                  pathDataHead A (2 * r) tail) e₀ e₁ a₁ *
                              pathDataKernelTerm A true (2 * r) tail
                                (s.1 + pathEdgeDelta A true s e₀ +
                                  pathEdgeDelta A false (s.1 + pathEdgeDelta A true s e₀, a₁) e₁,
                                  pathDataHead A (2 * r) tail) t := by
                          apply Finset.sum_congr rfl
                          intro e₀ he₀
                          apply Finset.sum_congr rfl
                          intro a₁ ha₁
                          apply Finset.sum_congr rfl
                          intro e₁ he₁
                          apply Finset.sum_congr rfl
                          intro tail htail
                          rw [← Finset.mul_sum, secondEdge_pathData_sum_over_state]
                          simp [twoEdgeTerm, mul_assoc]
                    _ = ∑ d : PathData A (2 * r + 2), pathDataKernelTerm A true (2 * r + 2) d s t := by
                          symm
                          classical
                          rw [pathData_sum_pairEquiv, Fintype.sum_eq_single s.2 (by
                            intro a₀ ha₀
                            simp [pathDataKernelTerm, ha₀])]
                          simp [pathDataKernelTerm, pathDataHead, twoEdgeTerm, mul_assoc]
        _ = _ := by
              grind
