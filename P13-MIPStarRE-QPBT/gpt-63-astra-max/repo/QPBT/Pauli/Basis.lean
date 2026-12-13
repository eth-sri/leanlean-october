module

public import QPBT.Palomar.Definitions
public import QPBT.Algebra.SelfDualBasisTheorems
public import QPBT.Games.Sandwich.Support
public import MIPStarRE.LDT.Preliminaries.PolynomialAgreement

/-! # Fourier analysis of the prescribed Pauli basis -/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker

namespace MIPStarRE.QPBT.Palomar

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.LDT.Preliminaries MIPStarRE.Quantum
open DistanceCalculus

noncomputable section

variable {I J α β γ : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype α] [Fintype β] [Fintype γ]

theorem PauliParams.is_admissible_size (P : PauliParams) : IsAdmissibleSize P.q := P.hq

abbrev PauliParams.model (P : PauliParams) := fixedFieldModel P.q P.is_admissible_size
abbrev PauliParams.K (P : PauliParams) := P.model.K
abbrev PauliParams.Point (P : PauliParams) := Fin P.m → P.K
abbrev PauliParams.Register (P : PauliParams) := PauliRegister P P.K
abbrev PauliParams.Seed (P : PauliParams) := PauliSpace P P.K
abbrev PauliParams.Question (P : PauliParams) := PauliQuestion P P.K
abbrev PauliParams.Answer (P : PauliParams) := PauliAnswer P P.K
abbrev PauliParams.enc (P : PauliParams) := binaryRepresentation P.model
abbrev PauliParams.trace (P : PauliParams) := fixedBinTrace P.model
abbrev PauliParams.test (P : PauliParams) := pauliGame P P.enc P.trace

variable {P : PauliParams}

/-- Basic Fourier identities for the additive character over a binary field. -/
theorem sign_eq_char (t : ZMod 2) : pauliPhaseSign t = ZMod.stdAddChar t := by
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) t with rfl | rfl
  · simp [pauliPhaseSign]
  rw [pauliPhaseSign, ite_eq_right one_ne_zero]
  change _ = ZMod.stdAddChar (N := 2) ((1 : ℤ) : ZMod 2)
  rw [ZMod.stdAddChar_coe]
  convert Complex.exp_pi_mul_I.symm using 1
  all_goals ring_nf

theorem phaseSign_add (s t : ZMod 2) :
    pauliPhaseSign (s+t) = pauliPhaseSign s * pauliPhaseSign t := by simp [sign_eq_char, AddChar.map_add_eq_mul]

@[simp] theorem star_phaseSign (t) : star (pauliPhaseSign t) = pauliPhaseSign t := by
  unfold pauliPhaseSign; split <;> simp

@[simp] theorem phaseSign_mul_self (t) : pauliPhaseSign t * pauliPhaseSign t = 1 := by
  unfold pauliPhaseSign; split <;> simp

@[simp] theorem norm_phaseSign (t) : ‖pauliPhaseSign t‖ = 1 := by
  unfold pauliPhaseSign; split <;> simp

section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 2) K]

def pairing (x y : I → K) := pauliPhaseSign (binTrace K (dotProduct x y))

theorem pairing_add (x y z : I → K) : pairing (x+y) z = pairing x z * pairing y z := by
  simp [pairing, add_dotProduct, phaseSign_add]

theorem pairing_comm (x y : I → K) : pairing x y = pairing y x := by
  rw [pairing, pairing, dotProduct_comm]

@[simp] theorem cancel_add (x : I → K) : x + x = 0 := by
  letI : CharP K 2 := (Algebra.charP_iff (ZMod 2) K 2).mp (ZMod.charP 2)
  ext; simp [CharTwo.add_self_eq_zero]

theorem pairing_mean (x : I → K) :
    (𝔼 z, pairing x z) = if x = 0 then 1 else 0 := by
  simp_rw [pairing_comm x]
  simpa only [pairing, sign_eq_char, ffChar_apply, dotProduct,
    binTrace] using expect_ffChar_sum_mul (p := 2) x

private theorem sign_sum (f : I → ZMod 2) :
    pauliPhaseSign (∑ i, f i) = ∏ i, pauliPhaseSign (f i) := by
  simp_rw [sign_eq_char]
  simpa only [← ofAdd_sum] using! map_prod (ZMod.stdAddChar (N := 2)).toMonoidHom (fun i => Multiplicative.ofAdd (f i)) Finset.univ

private theorem x_vec (e x : I → K) : pauliVec (binTrace K) .X e x =
    (Real.sqrt (Fintype.card (I → K) : ℝ) : ℂ)⁻¹ * pairing e x := by
  simp only [pauliVec, singlePauliVec, Finset.prod_mul_distrib, ← sign_sum,
    pairing, dotProduct, map_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    mul_comm (Fintype.card I : ℝ), Real.rpow_mul_natCast (Nat.cast_nonneg _), Complex.ofReal_pow, inv_pow]

private theorem z_vec (e x : I → K) : pauliVec (binTrace K) .Z e x = if x = e then 1 else 0 := by
  classical
  by_cases h : x = e
  · simp [pauliVec, singlePauliVec, h]
  have ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [singlePauliVec,hi])

theorem projX (e x y : I → K) : pauliProj (binTrace K) .X e x y =
    (Fintype.card (I → K) : ℂ)⁻¹ * pairing (x+y) e := by
  have h : (Real.sqrt (Fintype.card (I → K) : ℝ) : ℂ) ^ 2 = (Fintype.card (I → K) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  rw [pauliProj, Matrix.vecMulVec_apply, x_vec, x_vec, star_mul, pairing_comm e x,
    pairing_comm e y, pairing_add]
  simp only [pairing, star_phaseSign, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← h, ← inv_pow]
  ring

theorem projZ (e x y : I → K) : pauliProj (binTrace K) .Z e x y =
    if x = e ∧ y = e then 1 else 0 := by
  simp [pauliProj, Matrix.vecMulVec_apply, z_vec, ite_and]
  grind

theorem add_zero_iff (x y : I → K) : x + y = 0 ↔ x = y := by
  rw [← cancel_add y, add_left_inj]

end

def χ (x y : P.Register) := pairing x y

@[simp] theorem norm_χ (x y : P.Register) : ‖χ x y‖ = 1 := norm_phaseSign _
@[simp] theorem star_χ (x y : P.Register) : star (χ x y) = χ x y := star_phaseSign _
@[simp] theorem χ_zero (x : P.Register) : χ 0 x = 1 := by simp [χ, pairing, pauliPhaseSign]
@[simp] theorem χ_sq (x y : P.Register) : χ x y * χ x y = 1 := phaseSign_mul_self _
theorem χ_comm (x y : P.Register) : χ x y = χ y x := pairing_comm _ _
theorem χ_add (x y z : P.Register) : χ (x+y) z = χ x z * χ y z := pairing_add _ _ _

theorem χ_orthogonal (a b : P.Register) :
    (𝔼 u, χ u a * χ u b) = if a = b then 1 else 0 := by
  simp_rw [fun u => χ_comm u a, fun u => χ_comm u b, ← χ_add, χ, pairing_mean, add_zero_iff]

/-- Fourier expansion of the prescribed projectors. -/
abbrev proj (W) (e : P.Register) := pauliProj P.trace W e

def τ (W) (a : P.Register) := ∑ e, χ a e • proj W e

private theorem x_eval (e x y : P.Register) : proj .X e x y =
    (Fintype.card P.Register : ℂ)⁻¹ * χ (x+y) e := projX e x y
private theorem z_eval (e x y : P.Register) : proj .Z e x y =
    if x = e ∧ y = e then 1 else 0 := projZ e x y

theorem τ_Z (a x y : P.Register) : τ .Z a x y = if x = y then χ a x else 0 := by
  simp [τ, Matrix.sum_apply, z_eval, ite_and, eq_comm]

theorem τ_X (a x y : P.Register) : τ .X a x y = if x = y + a then 1 else 0 := by
  have h (e) : χ a e * ((Fintype.card P.Register : ℂ)⁻¹ * χ (x+y) e) =
      (Fintype.card P.Register : ℂ)⁻¹ * pairing (a+(x+y)) e := by
    rw [mul_left_comm, ← χ_add]; rfl
  have eq : a = x + y ↔ x = y + a := by
    rw [← add_left_inj y, add_assoc, cancel_add, add_zero, add_comm a, eq_comm]
  simp only [τ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, x_eval, h,
    ← Finset.mul_sum]
  rw [← div_eq_inv_mul, ← Fintype.expect_eq_sum_div_card, pairing_mean]
  simp only [add_zero_iff,eq]

/-- Projective measurements and their Fourier observables. -/
structure PVM (α I : Type) [Fintype α] [Fintype I] [DecidableEq I] where
  M : Measurement α I
  proj : Measurement.IsProjective M

namespace PVM

section
variable (A : PVM α I)

abbrev E := A.M.effect

def signed (c : α → ℂ) := ∑ a, c a • A.E a

@[simp] theorem sum_E : ∑ a, A.E a = 1 := A.M.sum_eq_one
@[simp] theorem adj (i) : (A.E i)ᴴ = A.E i := measurement_effect_hermitian _ _
@[simp] theorem idem (i) : A.E i * A.E i = A.E i := (A.proj i).isIdempotentElem

theorem mul_signed (c : α → ℂ) (a : α) : A.E a * A.signed c = c a • A.E a := by
  unfold signed
  rw [Finset.mul_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [E, projective_effect_mul_effect_eq_zero _ A.proj hb.symm]
  · simp

def left (J : Type) [Fintype J] [DecidableEq J] : PVM α (I × J) :=
  ⟨Measurement.leftPlacement A.M, Measurement.isProjective_leftPlacement A.M A.proj⟩

def right (J : Type) [Fintype J] [DecidableEq J] : PVM α (J × I) :=
  ⟨Measurement.rightPlacement A.M, Measurement.isProjective_rightPlacement A.M A.proj⟩

end

variable (A : PVM P.Register I)

def obs (a : P.Register) := A.signed (χ a)

@[simp] theorem obs_zero : A.obs 0 = 1 := by simp [obs, signed]
@[simp] theorem obs_adj (a) : (A.obs a)ᴴ = A.obs a := by
  simp [obs, signed, Matrix.conjTranspose_sum]
theorem obs_mul (a b) : A.obs a * A.obs b = A.obs (a + b) := by
  unfold obs
  rw [signed, Finset.sum_mul]
  simp_rw [smul_mul_assoc, A.mul_signed, smul_smul, signed, χ_add]

@[simp] theorem obs_sq (a) : A.obs a * A.obs a = 1 := by rw [obs_mul, cancel_add, obs_zero]
end PVM

/-- Orthogonal resolutions usable on either side of the maximally entangled state. -/
structure RealPVM (α I : Type) [Fintype α] [Fintype I] [DecidableEq I] extends PVM α I where
  tr : ∀ i, (M.effect i)ᵀ = M.effect i

namespace RealPVM

variable (A : RealPVM α I)

def of (E : α → Op I) (h : ∀ i, IsStarProjection (E i))
    (ht : ∀ i, (E i)ᵀ = E i) (s : ∑ i, E i = 1) : RealPVM α I :=
  ⟨⟨Measurement.ofSumEqOne E (fun i => (h i).nonneg) s, h⟩, ht⟩

def povm : POVM α I := ⟨A.E, fun a => Matrix.nonneg_iff_posSemidef.mp (A.M.pos a), A.sum_E⟩

@[ext] theorem ext {X Y : RealPVM α I} (h : ∀ a, X.E a = Y.E a) : X = Y := by
  have e : X.M = Y.M := Quantum.Measurement.ext h
  rcases X with ⟨⟨_,_⟩,_⟩; rcases Y with ⟨⟨_,_⟩,_⟩
  congr

section
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def map (f : α → β) : RealPVM β I :=
  ⟨⟨A.M.postprocess f, SandwichProduct.postprocess_isProjective _ A.proj f⟩,
    fun b => by simp only [Measurement.postprocess_effect, Matrix.transpose_sum, A.tr]⟩

theorem map_E (f : α → β) (b) : (A.map f).E b = ∑ i, if f i = b then A.E i else 0 := by
  simp only [PVM.E, map, Measurement.postprocess_effect, Finset.sum_filter]

@[simp] theorem map_map (f : α → β) (g : β → γ) : (A.map f).map g = A.map fun i => g (f i) := by
  apply ext; simp [map, PVM.E, Measurement.postprocess_comp]

end

end RealPVM

theorem proj_proj (W : PauliKind) (e : P.Register) : IsStarProjection (proj W e) := by
  constructor
  · change proj W e * proj W e = _
    ext i j
    rw [Matrix.mul_apply]
    cases W
    · have h (k) : proj .X e i k * proj .X e k j =
          (Fintype.card P.Register : ℂ)⁻¹ * proj .X e i j := by
        simp only [x_eval, mul_mul_mul_comm, ← χ_add, add_assoc, ← add_assoc k k j, cancel_add, zero_add]
        ring
      have ne : (Fintype.card P.Register : ℂ) ≠ 0 := by positivity
      simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ne, one_mul]
    · simp [z_eval, ite_and, ite_mul, mul_ite]; grind
  · exact (Matrix.posSemidef_vecMulVec_self_star _).isHermitian

def basis (P : PauliParams) (W : PauliKind) : RealPVM P.Register P.Register :=
  .of (proj W) (proj_proj W) (by
    intro e
    ext i j
    cases W <;> simp [x_eval, z_eval, and_comm, add_comm]) (by
      have eq : τ W (0 : P.Register) = 1 := by
        ext; cases W <;> simp [τ_X, τ_Z, Matrix.one_apply]
      simpa only [τ, χ_zero, one_smul] using eq)

@[simp] theorem τ_sq (W) (a : P.Register) : τ W a * τ W a = 1 := (basis P W).obs_sq a
@[simp] theorem τ_adj (W) (a : P.Register) : (τ W a)ᴴ = τ W a := (basis P W).obs_adj a

theorem τ_twist (a b : P.Register) : τ .Z b * τ .X a = χ a b • (τ .X a * τ .Z b) := by
  ext i j
  simp [Matrix.mul_apply, τ_X, τ_Z, ite_mul, mul_ite]
  split
  · subst i; rw [χ_comm, χ_add, χ_comm j, mul_comm]
  · simp

/-- Relabelling an observable pulls the weights back along the answer function. -/
theorem signed_post [DecidableEq α] [DecidableEq β] (M : Measurement α I) (f : α → β) (c : β → ℂ) :
    ∑ b, c b • (M.postprocess f).effect b = ∑ a, c (f a) • M.effect a := by
  simp only [Measurement.postprocess_effect, Finset.smul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem heteroKron_left_sum_smul (c : α → ℂ) (M : α → Op I) (N : Op J) :
    heteroKron (∑ i, c i • M i) N = ∑ i, c i • heteroKron (M i) N := by
  rw [heteroKron_finset_sum_left]
  simp [heteroKron, Matrix.kronecker, Matrix.smul_kronecker]

theorem heteroKron_right_sum_smul (c : α → ℂ) (M : α → Op J) (N : Op I) :
    heteroKron N (∑ i, c i • M i) = ∑ i, c i • heteroKron N (M i) := by
  rw [heteroKron_finset_sum_right]
  simp [heteroKron, Matrix.kronecker, Matrix.kronecker_smul]

def probe (s : P.Point × P.K) : P.Register := s.2 • pauliIndicator s.1

def readBit (z : P.Seed) (W : PauliKind) (e : P.Register) :=
  P.trace (pauliEncoded e (pauliPointBlock W z) * if W = .X then z.2.2.2.2.1 else z.2.2.2.2.2)

def label (z : P.Seed) (W : PauliKind) : P.Register :=
  probe (pauliPointBlock W z, if W = .X then z.2.2.2.2.1 else z.2.2.2.2.2)

theorem read_eq (z : P.Seed) (W) (e : P.Register) :
    pauliPhaseSign (readBit z W e) = χ (label z W) e := by
  rw [χ_comm]; rw [χ, pairing, label, probe, dotProduct_smul, readBit, pauliEncoded, smul_eq_mul, mul_comm]
  rfl

def ask (z : P.Seed) (t : PauliType) : P.Question := (t, pauliMap P P.enc t z)

abbrev wins (z : P.Seed) (t u : PauliType) := pauliWin P P.enc P.trace (ask z t) (ask z u)

theorem epr_norm (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    ‖normalizedEPRState I‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, normalizedEPRState, apply_ite,
    ite_pow, Real.sq_sqrt, Fintype.card_ne_zero]

theorem Strategy.mass {X : Type} [Fintype X] (S : Strategy X X α α) (x y : X) :
    ∑ a, ∑ b, S.outcomeWeight x y a b = 1 := by
  have h : ∑ a, ∑ b, heteroKron ((S.alice x).effect a) ((S.bob y).effect b) = 1 := by
    simp only [← heteroKron_finset_sum_right, ← heteroKron_finset_sum_left, POVM.sum_eq_one]
    simp [heteroKron]
  unfold outcomeWeight
  simp only [← Complex.re_sum, ← inner_sum, ← LinearMap.sum_apply, ← map_sum]
  unfold heteroKron at h
  rw [h]
  simp [inner_self_eq_norm_sq_to_K, S.ψ_norm]

end

end MIPStarRE.QPBT.Palomar
