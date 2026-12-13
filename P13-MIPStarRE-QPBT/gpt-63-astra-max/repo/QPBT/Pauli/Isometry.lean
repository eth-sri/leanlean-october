module

public import QPBT.Pauli.Amplify

/-! # Local extraction and the EPR projection -/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker

namespace MIPStarRE.QPBT.Palomar

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.LDT.Preliminaries MIPStarRE.Quantum
open DistanceCalculus

noncomputable section

variable {I J α β γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype α] [Fintype β] [Fintype γ]

variable {P : PauliParams}

local infixr:73 " ▶ " => Matrix.toEuclideanLin

def blocks {R : Type} (U : R → Op I) : Matrix (I × R) I ℂ := fun p j => U p.2 p.1 j

private theorem block_gram {R : Type} [Fintype R] (U : R → Op I) :
    (blocks U)ᴴ * blocks U = ∑ h, (U h)ᴴ * U h := by
  ext
  simp [blocks, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rw [Finset.sum_comm]

section
variable (F : Frame P I)

/-- Copy the Z outcome, controlling an X translation of the old register. -/
def extract := blocks fun h => (F .X).obs h * (F .Z).E h

private theorem obs_gram (M : PVM P.Register I) (a) (A : Op I) :
    (M.obs a * A)ᴴ * (M.obs a * A) = Aᴴ * A := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (M.obs a)ᴴ,
    M.obs_adj, M.obs_sq, one_mul]

@[simp] theorem extract_gram : (extract F)ᴴ * extract F = 1 := by
  simp only [extract, block_gram, obs_gram, PVM.adj, PVM.idem, PVM.sum_E]

/-- Error at a single output block. For Z the intertwining is exact. -/
def residual (W : PauliKind) (a h : P.Register) : Op I :=
  match W with
  | .X => (F .X).obs a * (F .Z).E (h+a) - (F .Z).E h * (F .X).obs a
  | .Z => 0

def defect (W : PauliKind) (a : P.Register) :=
  heteroKron (1 : Op I) (τ W a) * extract F - extract F * (F W).obs a

private theorem defect_eq (W a) :
    defect F W a = blocks (fun h => (F .X).obs h * residual F W a h) := by
  have hprod (h i j) : (extract F * (F W).obs a) (i,h) j =
      ((F .X).obs h * (F .Z).E h * (F W).obs a) i j := rfl
  ext ⟨i,h⟩ j
  rw [defect, Matrix.sub_apply, hprod, Matrix.mul_apply, Fintype.sum_prod_type]
  cases W
  · have hiff (k : P.Register) : h = k+a ↔ k = h+a := by
      rw [← add_left_inj a, add_assoc, cancel_add, add_zero, eq_comm]
    simp [heteroKron, Matrix.kronecker, Matrix.one_apply, τ_X,
      hiff, ite_mul, extract, blocks, residual, PVM.obs_mul, mul_sub, ← Matrix.mul_assoc]
  · simp [heteroKron, Matrix.kronecker, Matrix.one_apply, τ_Z,
      ite_mul, extract, blocks, residual, Matrix.mul_assoc, PVM.obs, PVM.mul_signed,
      χ, mul_smul_comm]

theorem defect_gram (W a) :
    (defect F W a)ᴴ * defect F W a = ∑ h, (residual F W a h)ᴴ * residual F W a h := by
  simp only [defect_eq, block_gram, obs_gram]

end

theorem act_char {α : Type} [Fintype α] (c : α → ℂ) (M : α → Op I) (v : EuclideanSpace ℂ I) :
    (∑ h, c h • (M h ▶ v)) = (∑ h, c h • M h) ▶ v := by simp

/-- Fourier transform of the intertwining error is the twisted commutator. -/
theorem residual_le {F : Frame P I} {v : EuclideanSpace ℂ I} {δ : ℝ}
    (d : Bounded F F v δ) (W a) : ∑ h, ‖residual F W a h ▶ v‖ ^ 2 ≤ δ := by
  cases W
  · rw [← parseval (fun h => residual F .X a h ▶ v)]
    apply Finset.expect_le Finset.univ_nonempty
    intro b _
    have hZ : (∑ h, χ b h • (F .Z).E (h+a)) = χ a b • (F .Z).obs b := by
      unfold PVM.obs PVM.signed
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun h => ?_
      simp [χ_sum, χ_comm a b, smul_smul, ← mul_assoc, mul_comm (χ b h)]
    have h := d a b
    unfold cost at h
    rw [← phase_dist a b, smul_smul, χ_sq, one_smul] at h
    rw [act_char]
    simp only [residual, smul_sub, Finset.sum_sub_distrib, ← mul_smul_comm _ ((F .X).obs a),
      ← smul_mul_assoc _ _ ((F .X).obs a),
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hZ, mul_smul_comm]
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      act_mul]
    exact h
  · have hd := (sq_nonneg _).trans (d 0 0)
    simpa [residual] using hd

/-- Comparison on the original space via the Gram matrix of the difference. -/
private theorem gram_distance {R : Type} [Fintype R] (T : Matrix J I ℂ)
    (M : Op J) (N : Op I) (D : R → Op I) (v : EuclideanSpace ℂ I)
    (h : (M * T - T * N)ᴴ * (M * T - T * N) = ∑ i, (D i)ᴴ * D i) :
    ‖M ▶ T ▶ v - T ▶ N ▶ v‖ ^ 2 = ∑ i, ‖D i ▶ v‖ ^ 2 := by
  rw [← act_mul, ← act_mul, ← LinearMap.sub_apply,
    ← map_sub, gram, h]
  simp [map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum, gram]

section
variable (A : Frame P I) (B : Frame P J)

private theorem resL (W a h) :
    residual (onL A J) W a h = heteroKron (residual A W a h) (1 : Op J) := by
  cases W
  · simp only [residual, onL, PVM.obs_left, heteroKron_sub_left]
    change heteroKron _ (1 : Op J) * heteroKron _ (1 : Op J) -
      heteroKron _ (1 : Op J) * heteroKron _ (1 : Op J) = _
    rw [heteroKron_mul, heteroKron_mul, one_mul]
  · exact (Matrix.zero_kronecker _).symm

private theorem resR (W a h) :
    residual (onR I B) W a h = heteroKron (1 : Op I) (residual B W a h) := by
  cases W
  · simp only [residual, onR, PVM.obs_right, heteroKron_sub_right]
    change heteroKron (1 : Op I) _ * heteroKron (1 : Op I) _ -
      heteroKron (1 : Op I) _ * heteroKron (1 : Op I) _ = _
    rw [heteroKron_mul, heteroKron_mul, one_mul]
  · exact (Matrix.kronecker_zero _).symm

abbrev Output (P : PauliParams) (I J : Type) := (I × P.Register) × (J × P.Register)

def both : Matrix (Output P I J) (I × J) ℂ := (extract A).kronecker (extract B)

def auxL (I J : Type) [DecidableEq I] [DecidableEq J] (M : Op P.Register) : Op (Output P I J) :=
  heteroKron (heteroKron 1 M) 1

def auxR (I J : Type) [DecidableEq I] [DecidableEq J] (M : Op P.Register) : Op (Output P I J) :=
  heteroKron 1 (heteroKron 1 M)

/-- Both local maps intertwine the Fourier observables in the state norm. -/
theorem intertwine {v : EuclideanSpace ℂ (I × J)} {δ : ℝ}
    (d : Bounded (onL A J) (onR I B) v δ) (W a) :
    ‖auxL I J (τ W a) ▶ both A B ▶ v - both A B ▶ (onL A J W).obs a ▶ v‖ ^ 2 ≤ 12 * δ ∧
    ‖auxR I J (τ W a) ▶ both A B ▶ v - both A B ▶ (onR I B W).obs a ▶ v‖ ^ 2 ≤ 12 * δ := by
  have h : Apart (onL A J) (onR I B) := fun W V => (A W).comm (B V)
  refine ⟨(gram_distance _ _ _ _ _ ?_).trans_le (residual_le d.local_bound W a),
    (gram_distance _ _ _ _ _ ?_).trans_le (residual_le (d.flip h).local_bound W a)⟩
  all_goals
    simp only [resL, resR, auxL, auxR, onL, onR, PVM.obs_left, PVM.obs_right, both,
      heteroKron, Matrix.kronecker, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← kroneckerMap_sub_left, ← kroneckerMap_sub_right, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, extract_gram]
    erw [defect_gram]
    first | exact DistanceCalculus.heteroKron_finset_sum_left _ _ _
          | exact DistanceCalculus.heteroKron_finset_sum_right _ _ _

end

def idealState (P : PauliParams) (r : EuclideanSpace ℂ (I × J)) : EuclideanSpace ℂ (Output P I J) :=
  WithLp.toLp 2 fun p => r (p.1.1,p.2.1) * normalizedEPRState P.Register (p.1.2,p.2.2)

section
variable (v : EuclideanSpace ℂ (Output P I J))

/-- Applying a common Pauli to the two output registers. -/
def stabilize (W : PauliKind) (a : P.Register) :=
  auxL I J (τ W a) ▶ auxR I J (τ W a) ▶ v

private theorem stab_Z (a : P.Register) (i j h k) :
    stabilize v .Z a ((i,h),j,k) = (χ a h * χ a k) * v ((i,h),j,k) := by
  rw [stabilize, ← act_mul, auxL, auxR, heteroKron_mul, one_mul, mul_one]
  change ∑ q, _ * v q = _
  simp [Fintype.sum_prod_type, heteroKron, Matrix.kronecker, Matrix.one_apply,
    τ_Z, χ, ite_mul, mul_ite]

private theorem stab_X (a : P.Register) (i j h k) :
    stabilize v .X a ((i,h),j,k) = v ((i,h+a),j,k+a) := by
  have iff (x y : P.Register) : x = y+a ↔ y = x+a := by
    rw [← add_left_inj a, add_assoc, cancel_add, add_zero, eq_comm]
  rw [stabilize, ← act_mul, auxL, auxR, heteroKron_mul, one_mul, mul_one]
  change ∑ q, _ * v q = _
  simp [Fintype.sum_prod_type, heteroKron, Matrix.kronecker, Matrix.one_apply,
    τ_X, iff h, iff k, ite_mul, mul_ite]

private theorem at_expect {R U : Type} [Fintype R] (f : R → EuclideanSpace ℂ U) (x : U) :
    (𝔼 r, f r) x = 𝔼 r, f r x :=
  map_expect (PiLp.projₗ 2 (𝕜 := ℚ≥0) (fun _ : U => ℂ) x) f _

/-- Z averaging kills off-diagonal entries, X averaging makes the diagonal
constant. This is the EPR projection, in the original order of the registers. -/
theorem stabilize_mean :
    ∃ r : EuclideanSpace ℂ (I × J),
      (𝔼 a, 𝔼 b, stabilize (stabilize v .Z b) .X a) = idealState P r := by
  let n := (Real.sqrt (Fintype.card P.Register : ℝ) : ℂ)
  have hn : n ≠ 0 := by unfold n; positivity
  refine ⟨WithLp.toLp 2 (fun p => (𝔼 a, v ((p.1,a),p.2,a)) * n), ?_⟩
  ext ⟨⟨i,h⟩,j,k⟩
  simp_rw [at_expect, stab_X, stab_Z, ← Finset.expect_mul, χ_orthogonal]
  change _ = (𝔼 a, v ((i,a),j,a)) * n * (if h = k then n⁻¹ else 0)
  by_cases he : h = k
  · subst k
    simp only [ite_true, one_mul, mul_assoc, mul_inv_cancel₀ hn, mul_one]
    exact Fintype.expect_equiv (Equiv.addLeft h) _ _ fun _ => rfl
  · simp [he]

end

private theorem near_mean {R : Type} [Fintype R] [Nonempty R]
    {x : EuclideanSpace ℂ I} {f : R → EuclideanSpace ℂ I} {c : ℝ}
    (h : ∀ r, ‖x - f r‖ ≤ c) : ‖x - 𝔼 r, f r‖ ≤ c := by
  rw [← Fintype.expect_const (ι := R) x, ← Finset.expect_sub_distrib]
  refine (Finset.le_expect_of_subadditive norm_zero norm_add_le ?_).trans
    (Finset.expect_le Finset.univ_nonempty fun i _ => h i)
  intro n a
  rw [← NNRat.cast_smul_eq_nnqsmul ℝ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rfl

private theorem ideal_norm (P : PauliParams) (r : EuclideanSpace ℂ (I × J)) :
    ‖idealState P r‖ = ‖r‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h (a : ℂ) : ∑ x : P.Register, ∑ y : P.Register,
      ‖a * normalizedEPRState P.Register (x,y)‖ ^ 2 = ‖a‖ ^ 2 := by
    simp only [norm_mul, mul_pow, ← Finset.mul_sum, ← Fintype.sum_prod_type',
      ← EuclideanSpace.norm_sq_eq, epr_norm, one_pow, mul_one]
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, idealState, WithLp.ofLp_toLp]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]; simp_rw [h]

private theorem normalize_aux (v : EuclideanSpace ℂ (Output P I J)) (hv : ‖v‖ = 1)
    (r w : EuclideanSpace ℂ (I × J)) (hw : ‖w‖ = 1) :
    ∃ u : EuclideanSpace ℂ (I × J), ‖u‖ = 1 ∧
      ‖v - idealState P u‖ ≤ 2 * ‖v - idealState P r‖ := by
  obtain ⟨u,hu,h⟩ : ∃ u, ‖u‖ = 1 ∧ ‖r‖ • u = r := by
    by_cases h : r = 0
    · exact ⟨w, hw, by simp [h]⟩
    · exact ⟨_, NormedSpace.norm_normalize h, NormedSpace.norm_smul_normalize r⟩
  refine ⟨u, hu, (norm_sub_le_norm_sub_add_norm_sub _ (idealState P r) _).trans ?_⟩
  have h' : idealState P r = ‖r‖ • idealState P u := by
    conv_lhs => rw [← h]
    ext; simp [idealState, EuclideanSpace.equiv, mul_assoc]
  have b := abs_norm_sub_norm_le (idealState P r) v
  rw [norm_sub_rev _ v, ideal_norm, hv] at b
  rw [two_mul]
  apply add_le_add le_rfl
  conv_lhs => rw [h']
  nth_rw 2 [← one_smul ℝ (idealState P u)]
  rw [← sub_smul,
    norm_smul, ideal_norm, hu, mul_one, Real.norm_eq_abs]
  exact b

theorem aux_unit (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (W) (a : P.Register) :
    let U := auxL I J (τ W a)
    let V := auxR I J (τ W a)
    Uᴴ * U = 1 ∧ Vᴴ * V = 1 := by
  simp only [auxL, auxR, heteroKron, Matrix.kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, τ_adj, ← Matrix.mul_kronecker_mul, one_mul,
    τ_sq, Matrix.one_kronecker_one, and_self]

section
variable (A : Frame P I) (B : Frame P J) {v : EuclideanSpace ℂ (I × J)} {δ : ℝ}

@[simp] theorem norm_both (v) : ‖both A B ▶ v‖ = ‖v‖ := iso_norm (kron_iso (extract_gram A) (extract_gram B)) _

private theorem stabilization (d : Bounded (onL A J) (onR I B) v δ) (W a) :
    ‖both A B ▶ v - stabilize (both A B ▶ v) W a‖ ≤ Real.sqrt (100 * δ) := by
  let L := auxL I J (τ W a)
  let R := auxR I J (τ W a)
  let u := both A B ▶ v
  have hL : L * L = 1 := by
    simp only [L, auxL, heteroKron_mul, one_mul, τ_sq, heteroKron_one_one]
  have hd : ‖u - L ▶ R ▶ u‖ = ‖L ▶ u - R ▶ u‖ := by
    rw [← iso_norm (aux_unit I J W a).1
      (u - L ▶ R ▶ u), map_sub]
    change ‖L ▶ u - L ▶ L ▶ R ▶ u‖ = _
    rw [← act_mul L L, hL, one_act]
  change ‖u - L ▶ R ▶ u‖ ≤ _
  rw [hd]
  apply Real.le_sqrt_of_sq_le
  refine (three _ (both A B ▶ (onL A J W).obs a ▶ v)
    (both A B ▶ (onR I B W).obs a ▶ v) _).trans ?_
  rw [← map_sub, norm_both, norm_sub_rev _ (R ▶ u)]
  obtain ⟨hl,hr⟩ := intertwine A B d W a
  unfold L R u
  linarith [d.agree W a]

theorem state_near (d : Bounded (onL A J) (onR I B) v δ) (hv : ‖v‖ = 1) :
    ∃ u : EuclideanSpace ℂ (I × J), ‖u‖ = 1 ∧
      ‖both A B ▶ v - idealState P u‖ ≤ 4 * Real.sqrt (100 * δ) := by
  let w := both A B ▶ v
  obtain ⟨r, hr⟩ := stabilize_mean w
  obtain ⟨u, hu, h⟩ := normalize_aux w (by simp [w, hv]) r v hv
  refine ⟨u, hu, h.trans ?_⟩
  rw [← hr, show (4:ℝ) = 2 * 2 by norm_num, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine near_mean fun a => near_mean fun b => ?_
  refine (norm_sub_le_norm_sub_add_norm_sub w (stabilize w .X a) _).trans ?_
  rw [two_mul]
  apply add_le_add (stabilization A B d .X a)
  unfold stabilize
  rw [← map_sub, iso_norm (aux_unit I J .X a).1,
    ← map_sub, iso_norm (aux_unit I J .X a).2]
  exact stabilization A B d .Z b

end

end

end MIPStarRE.QPBT.Palomar
