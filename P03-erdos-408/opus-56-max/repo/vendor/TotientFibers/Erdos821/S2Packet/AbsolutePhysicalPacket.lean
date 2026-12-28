module

public import Erdos821.S2.TransferenceAssemblyTask
public import Erdos821.P3.PhysicalSchur

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Packet

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable (A : Model F P J m) (z z' : A.State)

def absolutePhysicalRawReal  :=
  if P.physical (J + F.ell) z.1 z.2 ∧ P.physical (J + F.ell) z'.1 z'.2 then
    ∑ v, ∑ u : P.Aux J,
      if (A.pattern v).compatible z.2 z'.2 ∧
          (A.pattern v).ban z.2 z'.2 u ∧
          z'.1 = z.1 + A.k * (A.pattern v).D z.2 u then
        (A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
          A.damping z.1 * A.damping z'.1 *
          ‖(A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
            (fun g => u g.val) *
            imaginaryPower ((A.pattern v).D z.2 u) A.zeta‖
      else 0
  else 0

lemma physicalRaw_true_eq_ofReal_absolutePhysicalRawReal :
    A.physicalRaw true z z' = absolutePhysicalRawReal A z z' := by
  classical
  by_cases hphys : P.physical (J + F.ell) z.1 z.2 ∧
      P.physical (J + F.ell) z'.1 z'.2
  · simp only [absolutePhysicalRawReal, Model.physicalRaw, ite_eq_left hphys, ite_true]
    simp only [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro v hv
    apply Finset.sum_congr rfl
    intro u hu
    by_cases hcond : (A.pattern v).compatible z.2 z'.2 ∧
        (A.pattern v).ban z.2 z'.2 u ∧
        z'.1 = z.1 + A.k * (A.pattern v).D z.2 u
    · simp [hcond, Complex.ofReal_mul]
    · simp [hcond]
  · simp [absolutePhysicalRawReal, Model.physicalRaw, hphys]

def absolutePhysicalKernelReal  :=
  ((Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ 2)⁻¹ *
    ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell),
      absolutePhysicalRawReal A (z.1, P.act π z.2) (z'.1, P.act τ z'.2)

lemma physicalKernel_true_eq_ofReal_absolutePhysicalKernelReal :
    A.physicalKernel true z z' = absolutePhysicalKernelReal A z z' := by
  classical
  simp [absolutePhysicalKernelReal, Model.physicalKernel,
    physicalRaw_true_eq_ofReal_absolutePhysicalRawReal,
    Complex.ofReal_sum, Complex.ofReal_mul]

end

lemma physicalKernel_true_norm_eq_re {x }
    (A : Model F P J m) (z z') (hP : P.Admissible F x) :
    ‖A.physicalKernel true z z'‖ = (A.physicalKernel true z z').re := by
  rw [physicalKernel_true_eq_ofReal_absolutePhysicalKernelReal]
  simp [show 0 ≤ absolutePhysicalKernelReal A z z' by
      classical
      unfold absolutePhysicalKernelReal
      apply mul_nonneg
      · positivity
      · apply Finset.sum_nonneg
        intro π hπ
        apply Finset.sum_nonneg
        intro τ hτ
        classical
        unfold absolutePhysicalRawReal
        split_ifs with hphys
        · apply Finset.sum_nonneg
          intro v hv
          apply Finset.sum_nonneg
          intro u hu
          split_ifs with hcond
          · have haux : 0 < (A.pattern v).auxMass u :=
              Erdos821.P3Core.auxMass_pos_of_admissible (A.pattern v) u hP
            have htarget : 0 < (A.pattern v).physicalTargetMass :=
              Erdos821.P3Core.physicalTargetMass_pos_of_admissible (A.pattern v) (Erdos821.P3Core.V_pos_of_admissible hP)
            have hd₁ : 0 < A.damping (z.1, P.act π z.2).1 := Erdos821.P3Core.damping_pos A (z.1, P.act π z.2).1
            have hd₂ : 0 < A.damping (z'.1, P.act τ z'.2).1 := Erdos821.P3Core.damping_pos A (z'.1, P.act τ z'.2).1
            positivity
          positivity
        positivity]

variable (A : Model F P J m) (n : ℤ)

lemma possiblePhysicalTargets_subset_neighbors :
    Erdos821.P3Core.possiblePhysicalTargets A n ⊆ A.neighbors n := by
  classical
  intro z hz
  rcases Finset.mem_product.mp hz with ⟨hzpos, _⟩
  rcases Finset.mem_image.mp hzpos with ⟨w, hw, htime⟩
  rcases w with ⟨v, a, u⟩
  have hD := show (A.pattern v).D a u ≤ P.allPrimes.sup id ^ (J * P.count) by
      classical
      let S := P.allPrimes.sup id
      have hval (g : P.Group) (i : Fin J) :
          (if i ∈ (A.pattern v).changed g then (u g i).val else (a g ((A.pattern v).slot i)).val) ≤ S := by
        split_ifs with hi
        · exact Finset.le_sup (s := P.allPrimes) (f := id) (b := (u g i).val)
            (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, (u g i).property⟩)
        · exact Finset.le_sup (s := P.allPrimes) (f := id) (b := (a g _).val)
            (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, (a g _).property⟩)
      calc
        _ = _ := by
          simpa [Pattern.D] using
            (Finset.prod_product' Finset.univ Finset.univ
              (fun g i => if i ∈ (A.pattern v).changed g then (u g i).val else (a g _).val)).symm
        _ ≤ _ :=
          Finset.prod_le_pow_card _ _ S (by
            grind)
        _ = _ := by simp [S, mul_comm]
  have hcast : Int.natAbs (A.k * (A.pattern v).D a u) ≤
      A.stepBound := by
    exact_mod_cast show Int.natAbs (A.k * ((A.pattern v).D a u : ℤ)) ≤ A.k.natAbs * P.allPrimes.sup id ^ (J * P.count) by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        gcongr
  have hdisp := abs_le.mp (show |A.k * ((A.pattern v).D a u : ℤ)| ≤ A.stepBound by grind)
  have hmem : n + A.k * (A.pattern v).D a u ∈
      Finset.Icc (n - A.stepBound) (n + A.stepBound) := by
    grind
  simp [Model.neighbors, show z.1 ∈ Finset.Icc (n - A.stepBound) (n + A.stepBound) by grind]

lemma possiblePhysicalTargets_reverse_subset_neighbors :
    Erdos821.P3Core.possiblePhysicalTargets (Erdos821.P3Core.reversePhysicalModel A) n ⊆
      A.neighbors n := by
  intro z hz
  simpa [Model.neighbors, Model.stepBound, Erdos821.P3Core.reversePhysicalModel] using possiblePhysicalTargets_subset_neighbors
        _ n hz
