module

public import Erdos821.S2.RootMemoryBound
public import Erdos821.P3.PhysicalSchur

@[expose] public noncomputable section

namespace Erdos821.S2Packet
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable (A : Model F P J m) (z z' : A.State)

def absolutePhysicalRawReal : ℝ :=
  if P.physical (J + F.ell) z.1 z.2 ∧ P.physical (J + F.ell) z'.1 z'.2 then
    ∑ v, ∑ u : P.Aux J,
      if (A.pattern v).compatible z.2 z'.2 ∧
          (A.pattern v).ban z.2 z'.2 u ∧
          z'.1 = z.1 + A.k * (A.pattern v |>.D z.2 u : ℤ) then
        (A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
          A.damping z.1 * A.damping z'.1 *
          ‖(A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
            (fun g => u g.val) *
            imaginaryPower (A.pattern v |>.D z.2 u) A.zeta‖
      else 0
  else 0

lemma physicalRaw_true_eq_ofReal_absolutePhysicalRawReal :
    A.physicalRaw true z z' = (absolutePhysicalRawReal A z z' : ℂ) := by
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
        z'.1 = z.1 + A.k * (A.pattern v |>.D z.2 u : ℤ)
    · simp [hcond, Complex.ofReal_mul]
    · simp [hcond]
  · simp [absolutePhysicalRawReal, Model.physicalRaw, hphys]

end

lemma absolutePhysicalRawReal_nonneg {x : ℝ}
    (A : Model F P J m) (z z' : A.State) (hP : P.Admissible F x) :
    0 ≤ absolutePhysicalRawReal A z z' := by
  classical
  unfold absolutePhysicalRawReal
  split_ifs with hphys
  · apply Finset.sum_nonneg
    intro v hv
    apply Finset.sum_nonneg
    intro u hu
    split_ifs with hcond
    · have haux :=
        Erdos821.P3Core.auxMass_pos_of_admissible (A.pattern v) u hP
      have htarget :=
        Erdos821.P3Core.physicalTargetMass_pos_of_admissible (A.pattern v) fun g => Erdos821.P3Core.V_pos_of_admissible hP g
      have hd₁ := Erdos821.P3Core.damping_pos A z.1
      have hd₂ := Erdos821.P3Core.damping_pos A z'.1
      positivity
    positivity
  positivity

section
variable (A : Model F P J m) (z z' : A.State)

def absolutePhysicalKernelReal : ℝ :=
  ((Fintype.card <| P.Permutations <| J + F.ell : ℝ) ^ 2)⁻¹ *
    ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell),
      absolutePhysicalRawReal A (z.1, P.act π z.2) (z'.1, P.act τ z'.2)

lemma physicalKernel_true_eq_ofReal_absolutePhysicalKernelReal :
    A.physicalKernel true z z' = (absolutePhysicalKernelReal A z z' : ℂ) := by
  classical
  simp [absolutePhysicalKernelReal, Model.physicalKernel,
    physicalRaw_true_eq_ofReal_absolutePhysicalRawReal,
    Complex.ofReal_sum, Complex.ofReal_mul]

end

variable {x : ℝ} (A : Model F P J m) (z z' : A.State) (hP : P.Admissible F x)
include hP

lemma absolutePhysicalKernelReal_nonneg :
    0 ≤ absolutePhysicalKernelReal A z z' := by
  classical
  unfold absolutePhysicalKernelReal
  apply mul_nonneg
  · positivity
  · apply Finset.sum_nonneg
    intro π hπ
    apply Finset.sum_nonneg
    intro τ hτ
    exact absolutePhysicalRawReal_nonneg A _ _ hP

lemma physicalKernel_true_norm_eq_re :
    ‖A.physicalKernel true z z'‖ = (A.physicalKernel true z z').re := by
  rw [physicalKernel_true_eq_ofReal_absolutePhysicalKernelReal]
  simp [absolutePhysicalKernelReal_nonneg A z z' hP]

end

lemma pattern_D_le_sup_pow {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (a : P.Labels <| J + ell) (u : P.Aux J) :
    ν.D a u ≤ P.allPrimes.sup id ^ (J * P.count) := by
  classical
  let S := P.allPrimes.sup id
  have hval (g : P.Group) (i : Fin J) :
      (if i ∈ ν.changed g then (u g i).val else (a g (ν.slot i)).val) ≤ S := by
    split_ifs with hi
    · exact Finset.le_sup (s := P.allPrimes) (f := id) (b := (u g i).val)
        <| Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, (u g i).property⟩
    · change (a g <| ν.slot i).val ≤ P.allPrimes.sup id
      exact Finset.le_sup (s := P.allPrimes) (f := id) (b := (a g (ν.slot i)).val)
        <| Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, (a g (ν.slot i)).property⟩
  calc
    _ ≤ S ^ ((Finset.univ : Finset P.Group).product (Finset.univ : Finset (Fin J))).card :=
      le_of_eq_of_le ((Finset.prod_product' (Finset.univ : Finset P.Group) (Finset.univ : Finset (Fin J))
          (fun g i => if i ∈ ν.changed g then (u g i).val else (a g (ν.slot i)).val)).symm) <| Finset.prod_le_pow_card _ _ S <| by
        grind
    _ = _ := by simp [S, mul_comm]

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable (A : Model F P J m) (n : ℤ)

lemma possiblePhysicalTargets_subset_neighbors :
    Erdos821.P3Core.possiblePhysicalTargets A n ⊆ A.neighbors n := by
  classical
  intro z hz
  change z ∈ Erdos821.P3Core.possiblePhysicalPositions A n ×ˢ Finset.univ at hz
  rcases Finset.mem_product.mp hz with ⟨hzpos, _⟩
  rcases Finset.mem_image.mp hzpos with ⟨w, hw, htime⟩
  rcases w with ⟨v, a, u⟩
  change n + A.k * (A.pattern v |>.D a u : ℤ) = z.1 at htime
  have hn : Int.natAbs (A.k * (A.pattern v |>.D a u : ℤ)) ≤
      A.k.natAbs * P.allPrimes.sup id ^ (J * P.count) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ <| pattern_D_le_sup_pow (A.pattern v) a u
  have hcast : (Int.natAbs <| A.k * (A.pattern v |>.D a u : ℤ) : ℤ) ≤
      (A.stepBound : ℤ) := by
    exact_mod_cast hn
  have hdisp := abs_le.mp <| by
    simpa only [Int.natCast_natAbs] using hcast
  have hmem : n + A.k * (A.pattern v |>.D a u : ℤ) ∈
      Finset.Icc (n - A.stepBound) (n + A.stepBound) := by
    simp only [Finset.mem_Icc]
    omega
  simp [Model.neighbors, show z.1 ∈ Finset.Icc (n - A.stepBound) (n + A.stepBound) by
    simpa [htime] using hmem]

lemma possiblePhysicalTargets_reverse_subset_neighbors :
    Erdos821.P3Core.possiblePhysicalTargets (Erdos821.P3Core.reversePhysicalModel A) n ⊆
      A.neighbors n := by
  intro z hz
  simpa [Model.neighbors, Model.stepBound, Erdos821.P3Core.reversePhysicalModel] using (possiblePhysicalTargets_subset_neighbors
    (Erdos821.P3Core.reversePhysicalModel A) n hz)

end

variable {x : ℝ} (A : Model F P J m) (z : A.State) (hP : P.Admissible F x)
include hP

lemma physicalKernel_true_row_neighbor_norm_eq_tsum_re :
    (∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z z'‖) =
      ∑' z', (A.physicalKernel true z z').re := by
  classical
  let S := Erdos821.P3Core.possiblePhysicalTargets A z.1
  have hsum : (∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z z'‖) =
      ∑ z' ∈ S, ‖A.physicalKernel true z z'‖ := Finset.sum_subset (possiblePhysicalTargets_subset_neighbors A z.1) (by
      intro z' hz' hzS
      simp [Erdos821.P3Core.physicalKernel_zero_outside_targets A z.1 z.2 z' hzS]) |>.symm
  have htsum : (∑' z', (A.physicalKernel true z z').re) =
      ∑ z' ∈ S, (A.physicalKernel true z z').re := by
    apply tsum_eq_sum
    intro z' hz'
    simp [Erdos821.P3Core.physicalKernel_zero_outside_targets A z.1 z.2 z' hz']
  exact Eq.trans hsum <| Eq.trans (by
      apply Finset.sum_congr rfl
      intro z' hz'
      exact physicalKernel_true_norm_eq_re A z z' hP) htsum.symm

lemma physicalKernel_true_column_neighbor_norm_eq_tsum_re :
    (∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z' z‖) =
      ∑' z', (A.physicalKernel true z' z).re := by
  classical
  let R := Erdos821.P3Core.reversePhysicalModel A
  let S := Erdos821.P3Core.possiblePhysicalTargets R z.1
  have hsubset := possiblePhysicalTargets_reverse_subset_neighbors A z.1
  have hzero (z' : A.State) (hz' : z' ∉ S) : A.physicalKernel true z' z = 0 := by
    rw [Erdos821.P3Core.physicalKernel_reverse_eq A z.1 z'.1 z.2 z'.2]
    exact Erdos821.P3Core.physicalKernel_zero_outside_targets R z.1 z.2 z' hz'
  have hsum : (∑ z' ∈ A.neighbors z.1, ‖A.physicalKernel true z' z‖) =
      ∑ z' ∈ S, ‖A.physicalKernel true z' z‖ := Finset.sum_subset hsubset (by
      intro z' hz' hzS
      simp [hzero z' hzS]) |>.symm
  have htsum : (∑' z', (A.physicalKernel true z' z).re) =
      ∑ z' ∈ S, (A.physicalKernel true z' z).re := by
    apply tsum_eq_sum
    intro z' hz'
    simp [hzero z' hz']
  exact Eq.trans hsum <| Eq.trans (by
      apply Finset.sum_congr rfl
      intro z' hz'
      exact physicalKernel_true_norm_eq_re A z' z hP) htsum.symm

end

theorem AbsolutePhysicalPacketTask_proof :
    Erdos821.S2Core.AbsolutePhysicalPacketTask := by
  change Erdos821.Blueprint.Graph.AbsolutePhysicalBounds
  intro F m C₁
  obtain ⟨Cabs, hSchur⟩ := Erdos821.P3Core.physical_schur_proof F m C₁
  refine ⟨Cabs, ?_⟩
  intro J
  obtain ⟨x₀, hx₀⟩ := hSchur J
  filter_upwards [Filter.eventually_ge_atTop x₀] with x hge
  intro P A hP hmass
  obtain ⟨hrow, hcol⟩ := hx₀ x hge P hP A hmass
  constructor
  · intro z
    rw [physicalKernel_true_row_neighbor_norm_eq_tsum_re A z hP]
    exact hrow z
  · intro z
    rw [physicalKernel_true_column_neighbor_norm_eq_tsum_re A z hP]
    exact hcol z

end Erdos821.S2Packet
