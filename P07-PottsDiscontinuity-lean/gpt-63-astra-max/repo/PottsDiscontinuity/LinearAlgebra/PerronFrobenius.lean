module

public import Mathlib

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.PerronFrobenius

open Matrix Filter Topology

/-! Perron theory for the symmetric blocks. The order bound `ρI − A ≥ 0`
in the sense of quadratic forms gives both the Rayleigh bound and its
equality case. Even powers suffice throughout. -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- The orthonormal eigenvector basis of a real symmetric matrix, as plain functions `ι → ℝ`. -/
def eigvec (hA : A.IsHermitian) (i : ι) : ι → ℝ := ⇑hA.eigenvectorBasis i

theorem eigvec_dot (hA : A.IsHermitian) (i j : ι) :
    eigvec hA i ⬝ᵥ eigvec hA j = if i = j then 1 else 0 := by
  have := hA.eigenvectorBasis.orthonormal
  rw [orthonormal_iff_ite] at this
  have h := this i j
  simpa [EuclideanSpace.inner_eq_star_dotProduct, eigvec, dotProduct_comm] using h

theorem mulVec_eigvec (hA : A.IsHermitian) (i : ι) :
    A *ᵥ eigvec hA i = hA.eigenvalues i • eigvec hA i :=
  hA.mulVec_eigenvectorBasis i

theorem trace_pow_eq_sum (hA : A.IsHermitian) (M : ℕ) :
    (A ^ M).trace = ∑ i, hA.eigenvalues i ^ M := by
  conv_lhs =>
    rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_comm,
      ← mul_assoc]
  simp [diagonal_pow, trace_diagonal]

/-- The largest real eigenvalue (`sSup` of the real spectrum); for a nonnegative irreducible
symmetric matrix this is the Perron-Frobenius eigenvalue. -/
def pfRoot (A : Matrix ι ι ℝ) : ℝ := sSup (spectrum ℝ A)

theorem isGreatest_pfRoot [Nonempty ι] (hA : A.IsHermitian) :
    IsGreatest (spectrum ℝ A) (pfRoot A) := by
  have hne : (spectrum ℝ A).Nonempty := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact Set.range_nonempty _
  exact ⟨hne.csSup_mem A.finite_real_spectrum, fun μ => le_csSup A.finite_real_spectrum.bddAbove⟩

theorem exists_eigenvalues_eq_pfRoot [Nonempty ι] (hA : A.IsHermitian) :
    ∃ i, hA.eigenvalues i = pfRoot A := by
  have := (isGreatest_pfRoot hA).1
  rw [hA.spectrum_real_eq_range_eigenvalues] at this
  exact this

section
variable [Nonempty ι]

lemma top_posSemidef (hA : A.IsHermitian) : (pfRoot A • 1 - A).PosSemidef := by
  rw [posSemidef_iff_isHermitian_and_spectrum_nonneg]
  refine ⟨(isHermitian_one.smul (show IsSelfAdjoint (pfRoot A) by simp [IsSelfAdjoint])).sub hA, ?_⟩
  intro r hr
  have h : pfRoot A - r ∈ spectrum ℝ A := by
    rw [spectrum.mem_iff] at *
    rw [map_sub, Algebra.algebraMap_eq_smul_one]
    intro hu
    apply hr
    convert hu.neg using 1
    abel
  change 0 ≤ r
  linarith [(isGreatest_pfRoot hA).2 h]

theorem dotProduct_mulVec_le_pfRoot (hA : A.IsHermitian) (x : ι → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ pfRoot A * (x ⬝ᵥ x) := by
  simpa [sub_mulVec, smul_mulVec, dotProduct_sub, sub_nonneg] using
    (top_posSemidef hA).dotProduct_mulVec_nonneg x

theorem mulVec_eq_pfRoot_smul_of_dotProduct_mulVec_eq (hA : A.IsHermitian)
    (x : ι → ℝ) (hx : x ⬝ᵥ (A *ᵥ x) = pfRoot A * (x ⬝ᵥ x)) : A *ᵥ x = pfRoot A • x := by
  have h := (top_posSemidef hA).dotProduct_mulVec_zero_iff (x := x)
  simpa [sub_mulVec, smul_mulVec, dotProduct_sub, sub_eq_zero, hx,eq_comm] using h

end

section
variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

theorem dotProduct_self_nonneg' (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem abs_dotProduct_self (v : ι → ℝ) : (fun i => |v i|) ⬝ᵥ (fun i => |v i|) = v ⬝ᵥ v :=
  Finset.sum_congr rfl fun i _ => abs_mul_abs_self (v i)

/-- For a nonnegative matrix, `|vᵀ A v| ≤ |v|ᵀ A |v|`. -/
theorem abs_dotProduct_mulVec_le (hnn : ∀ i j, 0 ≤ A i j) (v : ι → ℝ) :
    |v ⬝ᵥ (A *ᵥ v)| ≤ (fun i => |v i|) ⬝ᵥ (A *ᵥ fun i => |v i|) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simp [abs_mul, abs_of_nonneg (hnn i j)]

variable [DecidableEq ι] [Nonempty ι]

/-- If `A v = μ v` with `|μ| ≥ ρ` (`ρ` the largest eigenvalue) then `|v|` is an eigenvector of `A`
for `ρ`. -/
theorem abs_mulVec_eq (hA : A.IsHermitian) (hnn : ∀ i j, 0 ≤ A i j) {μ : ℝ} {v : ι → ℝ}
    (hv : A *ᵥ v = μ • v) (hμ : pfRoot A ≤ |μ|) :
    A *ᵥ (fun i => |v i|) = pfRoot A • (fun i => |v i|) := by
  apply mulVec_eq_pfRoot_smul_of_dotProduct_mulVec_eq hA
  have hvv := dotProduct_self_nonneg' v
  have h1 : |v ⬝ᵥ (A *ᵥ v)| = |μ| * (v ⬝ᵥ v) := by
    simp_all
  have h2 := abs_dotProduct_mulVec_le hnn v
  have h3 := dotProduct_mulVec_le_pfRoot hA (fun i => |v i|)
  rw [abs_dotProduct_self] at h3 ⊢
  nlinarith

/-- All eigenvalues of a symmetric nonnegative matrix are bounded in absolute value by the
largest one. -/
theorem abs_eigenvalues_le_pfRoot (hA : A.IsHermitian) (hnn : ∀ i j, 0 ≤ A i j) (i : ι) :
    |hA.eigenvalues i| ≤ pfRoot A := by
  have hb := mulVec_eigvec hA i
  have hbb : eigvec hA i ⬝ᵥ eigvec hA i = 1 := by simpa using eigvec_dot hA i i
  have h1 : |eigvec hA i ⬝ᵥ (A *ᵥ eigvec hA i)| = |hA.eigenvalues i| := by
    simp_all
  have h2 := abs_dotProduct_mulVec_le hnn (eigvec hA i)
  have h3 := dotProduct_mulVec_le_pfRoot hA (fun j => |eigvec hA i j|)
  rw [abs_dotProduct_self, hbb] at h3
  linarith

/-- A nonnegative symmetric matrix with a positive entry has positive largest eigenvalue. -/
theorem pfRoot_pos (hA : A.IsHermitian) (hnn : ∀ i j, 0 ≤ A i j) (hne : ∃ i j, 0 < A i j) :
    0 < pfRoot A := by
  obtain ⟨i, j, hij⟩ := hne
  have h := dotProduct_mulVec_le_pfRoot hA (fun _ : ι => 1)
  have hs : 0 < (fun _ : ι => 1) ⬝ᵥ (A *ᵥ fun _ : ι => 1) := by
    simp only [dotProduct, mulVec, one_mul, mul_one]
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hnn i j)
      ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun j _ => hnn i j) ⟨j, Finset.mem_univ j, hij⟩⟩
  have hcard : (0 : ℝ) < (fun _ : ι => 1) ⬝ᵥ (fun _ : ι => 1) := by
    simp [dotProduct, Fintype.card_pos]
  by_contra hρ
  push Not at hρ
  nlinarith

omit [Nonempty ι] in
theorem pow_mulVec_eq_of_mulVec_eq {c : ℝ} {w : ι → ℝ} (h : A *ᵥ w = c • w) (M : ℕ) :
    (A ^ M) *ᵥ w = c ^ M • w := by
  induction M with
  | zero => simp
  | succ M ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, ← pow_succ]

section Irreducible

variable (hnn : ∀ i j, 0 ≤ A i j) (hirr : ∀ i j, ∃ k > 0, 0 < (A ^ k) i j)

include hnn hirr in
theorem exists_pos_entry_of_irreducible : ∃ i j, 0 < A i j := by
  by_contra h
  push Not at h
  obtain ⟨k, hk, hpos⟩ := hirr (Classical.arbitrary ι) (Classical.arbitrary ι)
  have hA0 : A = 0 := by
    ext i j
    exact le_antisymm (h i j) (hnn i j)
  rw [hA0, zero_pow hk.ne'] at hpos
  simp at hpos

omit [Nonempty ι] in
include hnn hirr in
/-- A nonnegative eigenvector (for a positive eigenvalue) of an irreducible matrix is strictly
positive. -/
theorem pos_of_nonneg_eigenvector {ρ : ℝ} (hρ : 0 < ρ) {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hwne : w ≠ 0) (hw : A *ᵥ w = ρ • w) : ∀ i, 0 < w i := by
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hwne (funext hcon)
  have hjpos : 0 < w j := lt_of_le_of_ne (hw0 j) (Ne.symm hj)
  intro i
  obtain ⟨k, hk, hkpos⟩ := hirr i j
  have h1 := congrFun (pow_mulVec_eq_of_mulVec_eq hw k) i
  have h2 : (A ^ k) i j * w j ≤ ((A ^ k) *ᵥ w) i := Finset.single_le_sum (fun l _ => mul_nonneg (pow_apply_nonneg hnn k i l) (hw0 l)) (Finset.mem_univ j)
  have h3 : 0 < ρ ^ k * w i := by
    have : 0 < (A ^ k) i j * w j := mul_pos hkpos hjpos
    have h4 := lt_of_lt_of_le this h2
    rw [h1] at h4
    assumption
  by_contra hcon
  push Not at hcon
  nlinarith [pow_pos hρ k]

variable (hA : A.IsHermitian)

include hA hnn hirr in
theorem pfRoot_pos_of_irreducible : 0 < pfRoot A :=
  pfRoot_pos hA hnn (exists_pos_entry_of_irreducible hnn hirr)

include hA hnn hirr in
/-- An irreducible symmetric nonnegative matrix has a strictly positive eigenvector for `pfRoot A`. -/
theorem exists_pos_eigenvector :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = pfRoot A • v := by
  have hρ := pfRoot_pos_of_irreducible hnn hirr hA
  obtain ⟨i, hi⟩ := exists_eigenvalues_eq_pfRoot hA
  have hb : A *ᵥ eigvec hA i = pfRoot A • eigvec hA i := by rw [mulVec_eigvec, hi]
  have habs := abs_mulVec_eq hA hnn hb (by rw [abs_of_pos hρ])
  have hbb : eigvec hA i ⬝ᵥ eigvec hA i = 1 := by simpa using eigvec_dot hA i i
  refine ⟨fun j => |eigvec hA i j|, ?_, habs⟩
  refine pos_of_nonneg_eigenvector hnn hirr hρ (fun j => abs_nonneg _) ?_ habs
  intro h0
  have h1 : eigvec hA i ⬝ᵥ eigvec hA i = 0 := by
    have : ∀ j, eigvec hA i j = 0 := fun j => abs_eq_zero.1 (congrFun h0 j)
    simp [dotProduct, this]
  linarith

include hA hnn hirr in
/-- The `pfRoot A`-eigenspace of an irreducible symmetric nonnegative matrix is a line. -/
theorem eigenspace_pfRoot_eq {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hu' : A *ᵥ u = pfRoot A • u)
    {w : ι → ℝ} (hw : A *ᵥ w = pfRoot A • w) : ∃ c : ℝ, w = c • u := by
  have hρ := pfRoot_pos_of_irreducible hnn hirr hA
  let i0 : ι := Classical.arbitrary ι
  let t : ℝ := w i0 / u i0
  have hz : A *ᵥ (w - t • u) = pfRoot A • (w - t • u) := by
    rw [mulVec_sub, mulVec_smul, hw, hu', smul_sub, smul_comm]
  have hzi : (w - t • u) i0 = 0 := by
    simp [t, (hu i0).ne']
  refine ⟨t, ?_⟩
  by_contra hne
  have hz0 : w - t • u ≠ 0 := fun h => hne (sub_eq_zero.1 h)
  have habs := abs_mulVec_eq hA hnn hz (by rw [abs_of_pos hρ])
  have hne' : (fun j => |(w - t • u) j|) ≠ 0 := by
    intro h
    apply hz0
    funext j
    exact abs_eq_zero.1 (congrFun h j)
  have := pos_of_nonneg_eigenvector hnn hirr hρ (fun j => abs_nonneg _) hne' habs i0
  simp [hzi] at this
end Irreducible
end
variable [Nonempty ι]
omit [Nonempty ι] in
/-- Entries of an irreducible matrix are nonnegative and some power of it connects any two indices
(Mathlib's `Matrix.isIrreducible_iff_exists_pow_pos`). -/
theorem nonneg_and_exists_pow_pos_of_isIrreducible (hirr : A.IsIrreducible) :
    (∀ i j, 0 ≤ A i j) ∧ ∀ i j, ∃ k > 0, 0 < (A ^ k) i j :=
  ⟨hirr.nonneg, (Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).1 hirr⟩

/-- The even trace is between the leading term and the dimension times it.
No spectral gap or asymptotic expansion is necessary. -/
theorem tendsto_log_trace_pow (hA : A.IsHermitian) (hi : A.IsIrreducible)
    {M : ℕ → ℕ} (ht : Tendsto M atTop atTop) (he : ∀ m, Even (M m)) :
    Tendsto (fun m => (1 / M m) * Real.log (A ^ M m).trace) atTop
      (𝓝 (Real.log (pfRoot A))) := by
  obtain ⟨hnn,hpow⟩ := nonneg_and_exists_pow_pos_of_isIrreducible hi
  have hρ := pfRoot_pos_of_irreducible hnn hpow hA
  obtain ⟨i,hi⟩ := exists_eigenvalues_eq_pfRoot hA
  have hlow (m) : pfRoot A ^ M m ≤ (A ^ M m).trace := by
    rw [trace_pow_eq_sum,← hi]
    exact Finset.single_le_sum
      (fun j _ => (he m).pow_nonneg _) (Finset.mem_univ _)
  have hu : Tendsto (fun m => Real.log (pfRoot A) + Real.log (Fintype.card ι) / M m)
      atTop (𝓝 (Real.log (pfRoot A))) := by
    simpa using (tendsto_const_nhds (x := Real.log (pfRoot A))).add
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp ht))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with m hm
    have hm' : 0 < M m := by exact_mod_cast hm
    have h := Real.log_le_log (pow_pos hρ _) (hlow m)
    rw [Real.log_pow] at h
    field_simp
    linarith
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with m hm
    have hm' : 0 < M m := by exact_mod_cast hm
    have h : (A ^ M m).trace ≤ Fintype.card ι * pfRoot A ^ M m := by
      rw [trace_pow_eq_sum,← Finset.card_univ,← nsmul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro j _
      rw [← (he m).pow_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_eigenvalues_le_pfRoot hA hnn _) _
    have h' := Real.log_le_log ((pow_pos hρ _).trans_le (hlow m)) h
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at h'
    field_simp
    linarith

end PottsDiscontinuity.PerronFrobenius
