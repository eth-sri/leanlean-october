module

public import QPBT.Pauli.Basis

/-! # Amplification of twisted commutation by multilinear probes -/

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

variable {L H : Type} [Fintype L] [DecidableEq L] [Fintype H] [DecidableEq H]

theorem act_mul (A : Matrix L J ℂ) (B : Matrix J I ℂ) (v : EuclideanSpace ℂ I) :
    (A * B) ▶ v = A ▶ B ▶ v := by simp

theorem gram (A : Matrix J I ℂ) (v : EuclideanSpace ℂ I) :
    ‖A ▶ v‖ ^ 2 = (inner ℂ v ((Aᴴ * A) ▶ v)).re := by
  rw [@norm_sq_eq_re_inner ℂ, Matrix.toEuclideanLin_conjTranspose_mul_self,
    LinearMap.comp_apply, LinearMap.adjoint_inner_right]; rfl

theorem iso_norm {A : Matrix J I ℂ} (h : Aᴴ * A = 1) (v : EuclideanSpace ℂ I) :
    ‖A ▶ v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [gram, h, ← Complex.ofReal_pow]

theorem contract {A : Op I} (h : Aᴴ * A ≤ 1) (v : EuclideanSpace ℂ I) :
    ‖A ▶ v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [gram]
  simpa [applyOperatorToState, ← Complex.ofReal_pow] using quadratic_form_mono h v

def iso (A : Matrix J I ℂ) (h : Aᴴ * A = 1) : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ J :=
  ⟨Matrix.toEuclideanLin A, iso_norm h⟩

@[simp] theorem iso_conj (A : Matrix J I ℂ) (h : Aᴴ * A = 1) (M : Op I) :
    conjIsometry (iso A h) M = A * M * Aᴴ := by simp [conjIsometry, iso]

theorem iso_tensor (A : Matrix J I ℂ) (B : Matrix H L ℂ) (ha hb) (v) :
    localIsometryTensor (iso A ha) (iso B hb) v = (A ⊗ₖ B) ▶ v := by
  ext ⟨i,j⟩
  simp [localIsometryTensor, iso, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kronecker, Pi.single_apply]

theorem kron_iso {A : Matrix J I ℂ} {B : Matrix H L ℂ} (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
  simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ha,hb, Matrix.one_kronecker_one]

theorem χ_sum (a b c : P.Register) : χ a (b + c) = χ a b * χ a c := by
  simp_rw [χ_comm a, χ_add]

abbrev Probe (P : PauliParams) := P.Point × P.K

theorem χ_probe (x : Probe P) (h : P.Register) :
    χ (probe x) h = ZMod.stdAddChar (binTrace P.K (x.2 * pauliEncoded h x.1)) := by
  rw [χ_comm, χ, pairing, probe, dotProduct_smul, pauliEncoded, smul_eq_mul, sign_eq_char]

theorem expect_pair (f : α × β → ℝ) : (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a,b) := by
  simpa using Finset.expect_product Finset.univ Finset.univ f

open MvPolynomial in
private theorem enc_zero (a : P.Register) (ha : a ≠ 0) :
    (𝔼 u, if pauliEncoded a u = 0 then (1 : ℝ) else 0) ≤ P.m / (P.q : ℝ) := by
  let p : MvPolynomial (Fin P.m) P.K := pauliEncoded (fun y => C (a y)) X
  have ev (u) : eval u p = pauliEncoded a u := by
    simp [p, pauliEncoded, dotProduct, pauliIndicator, apply_ite]
  have hd : p.totalDegree ≤ P.m := by
    refine totalDegree_finsetSum_le fun y _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    apply (Finset.sum_le_sum (g := fun _ => 1) ?_).trans (by simp)
    intro i _
    split
    · simp
    exact (totalDegree_sub _ _).trans (by simp)
  have hn : p ≠ 0 := by
    intro he
    apply ha
    funext y
    let u : P.Point := fun i => if y i then 1 else 0
    have h := ev u
    rw [he, map_zero, pauliEncoded, dotProduct, Finset.sum_eq_single y] at h
    · have hx : pauliIndicator u y = 1 := Finset.prod_eq_one fun i _ => by
        unfold u; cases y i <;> simp
      simpa [hx] using h.symm
    · intro z _ hz
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by
        unfold u; cases e : y i <;> cases f : z i <;> simp [e,f] at hi ⊢))
    · simp
  have h := (NNRat.cast_le (K := ℝ)).mpr (schwartzZippel_totalDegree hn hd (by simp))
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_filter]
  simpa [polynomialAgreementProbability, ev,
    show Fintype.card P.K = P.q from @FieldModel.card P.q P.model.toFieldModel] using! h

/-- Parseval for Hilbert-space-valued functions on the register. -/
theorem parseval (v : P.Register → EuclideanSpace ℂ I) :
    (𝔼 u, ‖∑ h, χ u h • v h‖ ^ 2) = ∑ h, ‖v h‖ ^ 2 := by
  have h (a : EuclideanSpace ℂ I) : ‖a‖ ^ 2 = (inner ℂ a a).re := by
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) a).symm
  simp_rw [h, sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_χ,
    ← mul_assoc, ← Complex.re_sum, ← Complex.re_expect, Finset.expect_sum_comm,
    ← Finset.expect_mul, χ_orthogonal]
  simp

/-- On any two vectors, replacing the sampled sign by an arbitrary character
costs a factor two, plus the collision probability of the encoding. -/
private theorem probe_bound (a b : P.Register) (x y : EuclideanSpace ℂ I) :
    ‖x - χ b a • y‖ ^ 2 ≤ 2 * (𝔼 u, ‖x - χ (probe u) a • y‖ ^ 2) +
      2 * (P.m / (P.q : ℝ)) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  by_cases ha : a = 0
  · have : ∀ b : P.Register, χ b 0 = 1 := fun b => (χ_comm b 0).trans (χ_zero b)
    simp [ha, this]; nlinarith [show 0 ≤ 2 * (P.m / (P.q : ℝ)) * (‖x‖ ^ 2 + ‖y‖ ^ 2) by positivity]
  have ub : ‖x - χ b a • y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have h := norm_sub_le x (χ b a • y)
    rw [norm_smul, norm_χ, one_mul] at h
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), norm_nonneg (x - χ b a • y)]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (enc_zero a ha) (by norm_num)) (by positivity)))
  rw [expect_pair, mul_assoc 2 _ (‖x‖ ^ 2 + ‖y‖ ^ 2), Finset.expect_mul,
    Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  apply Finset.le_expect Finset.univ_nonempty
  intro u _
  by_cases hu : pauliEncoded a u = 0
  · simp [hu]
    exact ub.trans (le_add_of_nonneg_left (by positivity))
  have hz : (𝔼 r, χ (probe (P := P) (u,r)) a) = 0 := by
    simpa [χ_probe, binTrace, ffChar_apply, hu] using fourier_fact_scalar (p := 2) (pauliEncoded a u)
  simp only [hu, ite_eq_right, zero_mul, mul_zero, add_zero]
  simp_rw [norm_sub_sq (𝕜 := ℂ) x (χ (probe _) a • y), norm_smul, norm_χ, one_mul,
    inner_smul_right, RCLike.re_eq_complex_re, Finset.expect_add_distrib,
    Finset.expect_sub_distrib, ← Finset.mul_expect, ← Complex.re_expect,
    ← Finset.expect_mul, hz]
  simpa using ub

namespace PVM

section
variable (A : PVM α I)

theorem resolve (x : EuclideanSpace ℂ I) : ∑ i, ‖A.E i ▶ x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h (i) : ‖A.E i ▶ x‖ ^ 2 = stateQForm x (A.E i) := by
    rw [gram, A.adj, A.idem]; rfl
  simp_rw [h, ← stateQForm_finset_sum, A.sum_E, stateQForm_one]

theorem eigen (c : α → ℂ) (a : α) (x : EuclideanSpace ℂ I) :
    A.E a ▶ A.signed c ▶ x = c a • (A.E a ▶ x) := by
  rw [← act_mul, A.mul_signed]; simp

end

variable (A : PVM P.Register I)

@[simp] theorem obs_norm (a) (x : EuclideanSpace ℂ I) : ‖A.obs a ▶ x‖ = ‖x‖ :=
  iso_norm (by simp) _

theorem obs_left (J : Type) [Fintype J] [DecidableEq J] (a) :
    (A.left J).obs a = heteroKron (A.obs a) 1 := (heteroKron_left_sum_smul _ _ _).symm

theorem obs_right (J : Type) [Fintype J] [DecidableEq J] (a) :
    (A.right J).obs a = heteroKron 1 (A.obs a) := (heteroKron_right_sum_smul _ _ _).symm

end PVM

/-- Resolve the difference into orthogonal joint outcome spaces. The input
vectors need not coincide: this is what makes the estimate stable under
multiplication by a different observable on each player. -/
theorem joint {α β : Type} [Fintype α] [Fintype β]
    (A : PVM α I) (B : PVM β I) (h : ∀ i j, Commute (A.E i) (B.E j))
    (c : α → ℂ) (d : β → ℂ) (x y : EuclideanSpace ℂ I) :
    ‖A.signed c ▶ x - B.signed d ▶ y‖ ^ 2 =
      ∑ i, ∑ j, ‖c i • (B.E j ▶ A.E i ▶ x) - d j • (B.E j ▶ A.E i ▶ y)‖ ^ 2 := by
  rw [← A.resolve]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← B.resolve]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_sub, A.eigen, map_smul]
  have swap (v) : B.E j ▶ A.E i ▶ v = A.E i ▶ B.E j ▶ v := by
    rw [← act_mul, (h i j).symm.eq, act_mul]
  rw [swap (B.signed d ▶ y), B.eigen, map_smul, swap y]

private theorem joint_char (A B : PVM P.Register I)
    (h : ∀ i j, Commute (A.E i) (B.E j)) (a t : P.Register)
    (x y : EuclideanSpace ℂ I) :
    ‖A.obs a ▶ x - χ a t • (B.obs a ▶ y)‖ ^ 2 =
      ∑ i, ∑ j, ‖B.E j ▶ A.E i ▶ x - χ a (i + (t + j)) • (B.E j ▶ A.E i ▶ y)‖ ^ 2 := by
  have he : χ a t • (B.obs a ▶ y) = B.signed (fun j => χ a (t+j)) ▶ y := by
    simp [PVM.obs, PVM.signed, χ_sum, mul_smul, Finset.smul_sum]
  rw [he, PVM.obs, joint A B h]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [χ_sum a i, mul_smul]
  have he (v w : EuclideanSpace ℂ I) : ‖χ a i • v - w‖ = ‖v - χ a i • w‖ := by
    simpa [smul_sub, smul_smul, norm_smul] using
      (show ‖χ a i • (χ a i • v - w)‖ = ‖χ a i • v - w‖ by simp [norm_smul]).symm
  rw [he]

/-- Amplify the random encoded-character estimate to *any* group element. -/
theorem lift_probe (A B : PVM P.Register I)
    (h : ∀ i j, Commute (A.E i) (B.E j)) (a t : P.Register)
    (x y : EuclideanSpace ℂ I) :
    ‖A.obs a ▶ x - χ a t • (B.obs a ▶ y)‖ ^ 2 ≤
      2 * (𝔼 u, ‖A.obs (probe u) ▶ x - χ (probe u) t • (B.obs (probe u) ▶ y)‖ ^ 2) +
      2 * (P.m / (P.q : ℝ)) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      probe_bound (i + (t + j)) a (B.E j ▶ A.E i ▶ x) (B.E j ▶ A.E i ▶ y)
  simp_rw [joint_char A B h, Finset.expect_sum_comm]
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, B.resolve, A.resolve] using b

theorem PVM.comm (A : PVM α I) (B : PVM β J) (a b) :
    Commute ((A.left J).E a) ((B.right I).E b) := left_right_commute (A.E a) (B.E b)

/-- The two projective measurements on a player. -/
abbrev Frame (P : PauliParams) (I : Type) [Fintype I] [DecidableEq I] :=
  PauliKind → PVM P.Register I

section
variable (A B : Frame P I) (v : EuclideanSpace ℂ I)

/-- Cross-player form of the twisted commutator. Each term uses only one
operation on each player; no consistency estimate is needed to amplify it. -/
def cost (a b : P.Register) : ℝ :=
  ‖(A .X).obs a ▶ (B .Z).obs b ▶ v - χ a b • ((A .Z).obs b ▶ (B .X).obs a ▶ v)‖ ^ 2

def Apart : Prop := ∀ W V i j, Commute ((A W).E i) ((B V).E j)

theorem move (h : Apart A B) (W V : PauliKind) (a b : P.Register) :
    (A W).obs a ▶ (B V).obs b ▶ v = (B V).obs b ▶ (A W).obs a ▶ v := by
  rw [← act_mul, ← act_mul]
  exact congrArg (fun M : Op I => M ▶ v)
    (Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
      ((h W V i j).smul_left (χ a i)).smul_right (χ b j)).eq

theorem amplified (h : Apart A B) (hv : ‖v‖ = 1) (a b : P.Register) :
    cost A B v a b ≤ 4 * (𝔼 x, 𝔼 z, cost A B v (probe x) (probe z)) +
      12 * (P.m / (P.q : ℝ)) := by
  have hx : cost A B v a b ≤ 2 * (𝔼 x, cost A B v (probe x) b) +
      4 * (P.m / (P.q : ℝ)) := by
    simpa only [cost, move A B v h .Z .X, PVM.obs_norm, hv, one_pow,
      show (1:ℝ) + 1 = 2 by norm_num, mul_right_comm 2 (P.m / (P.q : ℝ)) 2,
      show (2:ℝ) * 2 = 4 by norm_num] using
      lift_probe (A .X) (B .X) (h .X .X) a b ((B .Z).obs b ▶ v) ((A .Z).obs b ▶ v)
  have hz (x) : cost A B v (probe x) b ≤ 2 * (𝔼 z, cost A B v (probe x) (probe z)) +
      4 * (P.m / (P.q : ℝ)) := by
    simpa only [cost, move A B v h .X .Z, χ_comm (probe x), PVM.obs_norm, hv, one_pow,
      show (1:ℝ) + 1 = 2 by norm_num, mul_right_comm 2 (P.m / (P.q : ℝ)) 2,
      show (2:ℝ) * 2 = 4 by norm_num] using
      lift_probe (B .Z) (A .Z) (fun i j => (h .Z .Z j i).symm) b (probe x)
        ((A .X).obs (probe x) ▶ v) ((B .X).obs (probe x) ▶ v)
  have e := Finset.expect_le_expect (s := Finset.univ) fun x _ => hz x
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at e
  linarith

end

theorem via {H : Type} [SeminormedAddCommGroup H] (x y z : H) :
    ‖x - z‖ ^ 2 ≤ 2 * (‖x - y‖ ^ 2 + ‖y - z‖ ^ 2) := by
  nlinarith [norm_sub_le_norm_sub_add_norm_sub x y z, norm_nonneg (x-z),
    sq_nonneg (‖x-y‖ - ‖y-z‖)]

theorem three {H : Type} [SeminormedAddCommGroup H] (x y z w : H) :
    ‖x - w‖ ^ 2 ≤ 4 * (‖x - y‖ ^ 2 + ‖y - z‖ ^ 2 + ‖z - w‖ ^ 2) := by
  linarith [via x y w, via y z w, sq_nonneg ‖x - y‖]

@[simp] theorem phase_dist (a b : P.Register) (x y : EuclideanSpace ℂ I) :
    ‖χ a b • x - χ a b • y‖ = ‖x - y‖ := by rw [← smul_sub, norm_smul, norm_χ, one_mul]

@[simp] theorem obs_dist (A : PVM P.Register I) (a) (x y : EuclideanSpace ℂ I) :
    ‖A.obs a ▶ x - A.obs a ▶ y‖ = ‖x - y‖ := by rw [← map_sub, A.obs_norm]

@[simp] theorem one_act (x : EuclideanSpace ℂ I) : (1 : Op I) ▶ x = x :=
  by simp

section
variable {A B : Frame P I} {v : EuclideanSpace ℂ I} {δ : ℝ}

def Bounded (A B : Frame P I) (v : EuclideanSpace ℂ I) (δ : ℝ) :=
  ∀ a b, cost A B v a b ≤ δ

theorem Bounded.flip (d : Bounded A B v δ) (h : Apart A B) : Bounded B A v δ := by
  intro a b
  unfold cost
  rw [← move A B v h .Z .X, ← move A B v h .X .Z]
  have := d a b
  unfold cost at this
  rw [← phase_dist a b, smul_smul, χ_sq, one_smul, norm_sub_rev]
  exact this

theorem Bounded.agree (d : Bounded A B v δ) (W : PauliKind) (a : P.Register) :
    ‖(A W).obs a ▶ v - (B W).obs a ▶ v‖ ^ 2 ≤ δ := by
  cases W
  · simpa [cost, χ_comm a 0] using d a 0
  · rw [norm_sub_rev]; simpa [cost] using d 0 a

theorem Bounded.local_bound (d : Bounded A B v δ) : Bounded A A v (12 * δ) := by
  intro a b
  refine (three _ ((A .X).obs a ▶ (B .Z).obs b ▶ v)
    (χ a b • ((A .Z).obs b ▶ (B .X).obs a ▶ v)) _).trans ?_
  rw [phase_dist, obs_dist, obs_dist, norm_sub_rev ((B .X).obs a ▶ v)]
  have := d a b
  unfold cost at this
  linarith [d.agree .X a, d.agree .Z b]

end

def onL (A : Frame P I) (J : Type) [Fintype J] [DecidableEq J] : Frame P (I × J) :=
  fun W => (A W).left J

def onR (I : Type) [Fintype I] [DecidableEq I] (B : Frame P J) : Frame P (I × J) :=
  fun W => (B W).right I

end

end MIPStarRE.QPBT.Palomar
