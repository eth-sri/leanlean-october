module

public import QPBT.Pauli.Sampling
public import QPBT.Pauli.Isometry

/-! # Raw Pauli effect estimates and their qubit-coordinate form -/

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

theorem adj_le {U : Matrix J I ℂ} (h : Uᴴ * U = 1) : (Uᴴ)ᴴ * Uᴴ ≤ 1 := by
  rw [Matrix.conjTranspose_conjTranspose]
  have hp : IsStarProjection (U * Uᴴ) := by
    constructor
    · exact show U * Uᴴ * (U * Uᴴ) = U * Uᴴ by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, h, Matrix.one_mul]
    · simp [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul]
  exact hp.le_one

theorem contract_mul {X : Matrix L J ℂ} {Y : Matrix J I ℂ}
    (hx : Xᴴ * X ≤ 1) (hy : Yᴴ * Y ≤ 1) : (X * Y)ᴴ * (X * Y) ≤ 1 := by
  refine le_trans ?_ hy
  rw [Matrix.le_iff, Matrix.conjTranspose_mul]
  simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using
    (Matrix.le_iff.mp hx).conjTranspose_mul_mul_same Y

theorem contract_left {X : Op I} (hx : Xᴴ * X ≤ 1) :
    (heteroKron X (1 : Op J))ᴴ * heteroKron X 1 ≤ 1 := by
  erw [leftTensor_conjTranspose, leftTensor_mul_leftTensor]
  exact leftTensor_le_one hx

theorem contract_right {X : Op J} (hx : Xᴴ * X ≤ 1) :
    (heteroKron (1 : Op I) X)ᴴ * heteroKron 1 X ≤ 1 := by
  erw [rightTensor_conjTranspose, rightTensor_mul_rightTensor]
  exact rightTensor_le_one hx

theorem act_left {U : Matrix J I ℂ} (V : Matrix H L ℂ) (h : Uᴴ * U = 1) (X : Op I) (v) :
    heteroKron (U * X * Uᴴ) 1 ▶ (U ⊗ₖ V) ▶ v =
      (U ⊗ₖ V) ▶ heteroKron X 1 ▶ v := by
  rw [← act_mul, ← act_mul]
  simp only [heteroKron, Matrix.kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc, h,
    Matrix.one_mul, Matrix.mul_one]

theorem act_right (U : Matrix J I ℂ) {V : Matrix H L ℂ} (h : Vᴴ * V = 1) (X : Op L) (v) :
    heteroKron 1 (V * X * Vᴴ) ▶ (U ⊗ₖ V) ▶ v =
      (U ⊗ₖ V) ▶ heteroKron 1 X ▶ v := by
  rw [← act_mul, ← act_mul]
  simp only [heteroKron, Matrix.kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc, h,
    Matrix.one_mul, Matrix.mul_one]

def push (U : Matrix J I ℂ) (M : Op I) := U * M * Uᴴ

theorem push_contract {U : Matrix J I ℂ} (h : Uᴴ * U = 1)
    {X : Op I} (hx : Xᴴ * X ≤ 1) : (push U X)ᴴ * push U X ≤ 1 :=
  contract_mul (contract_mul h.le hx) (adj_le h)

/-- Raw readout: malformed answers have weight zero. -/
def read (a : P.Register) : P.Answer → ℂ
  | .pauliOutcome i => χ a i
  | _ => 0

private theorem read_le (a : P.Register) (i) : ‖read a i‖ ≤ 1 := by cases i <;> simp [read]

private theorem read_contract (M : PVM P.Answer I) (a : P.Register) :
    (M.signed (read a))ᴴ * M.signed (read a) ≤ 1 := by
  conv_lhs => lhs; arg 1; rw [PVM.signed]
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, ← M.sum_E]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Matrix.conjTranspose_smul, M.adj, smul_mul_assoc, M.mul_signed, smul_smul]
  cases i <;> simp [read, PVM.E, M.M.pos]

section
variable (M : PVM P.Answer I) (Q : Op I)

def cut (a : P.Register) := Q * M.signed (read a) * Q

private theorem cut_contract (hQ : Qᴴ * Q ≤ 1) (a : P.Register) :
    (cut M Q a)ᴴ * cut M Q a ≤ 1 :=
  contract_mul (contract_mul hQ (read_contract M a)) hQ

private theorem cut_fourier (φ : Matrix J I ℂ) (a) :
    push φ (cut M Q a) = ∑ h, χ a h • push φ (Q * M.E (.pauliOutcome h) * Q) := by
  have h : M.signed (read a) = ∑ h, χ a h • M.E (.pauliOutcome h) := by
    symm
    apply Fintype.sum_of_injective PauliAnswer.pauliOutcome (fun _ _ => PauliAnswer.pauliOutcome.inj)
    · intro i hi
      cases i <;> simp_all [read]
    · intro i; rfl
  simp [cut, h, push, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul]

end

/-- Intertwining on the extracted vector controls the *sum* of squared
errors of all effects on the ideal vector. Use Parseval in reverse. -/
private theorem transfer (M N U V : P.Register → Op I) {s t : EuclideanSpace ℂ I} {δ : ℝ}
    (ht : ‖s - t‖ ^ 2 ≤ 1600 * δ)
    (hM : ∀ a, U a = ∑ h, χ a h • M h) (hN : ∀ a, V a = ∑ h, χ a h • N h)
    (hU : ∀ a, (U a)ᴴ * U a ≤ 1) (hV : ∀ a, (V a)ᴴ * V a = 1)
    (hd : ∀ a, ‖V a ▶ s - U a ▶ s‖ ^ 2 ≤ 56 * δ) :
    (∑ h, ‖(M h - N h) ▶ t‖ ^ 2) ≤ 14000 * δ := by
  rw [← parseval (fun h => (M h - N h) ▶ t)]
  apply Finset.expect_le Finset.univ_nonempty
  intro a _
  rw [act_char]
  simp only [smul_sub, Finset.sum_sub_distrib, ← hM, ← hN, map_sub, LinearMap.sub_apply]
  rw [norm_sub_rev]
  refine (three _ (V a ▶ s) (U a ▶ s) _).trans ?_
  rw [← map_sub, iso_norm (hV a),
    norm_sub_rev t, ← map_sub]
  have h : ‖U a ▶ (s-t)‖ ≤ ‖s-t‖ := contract (hU a) _
  nlinarith [norm_nonneg (U a ▶ (s-t)), hd a, sq_nonneg ‖s-t‖]

/-- The other player's observable preserves the range of the embedding.
Thus it witnesses consistency even after projecting the raw readout. -/
private theorem through {T : Matrix J I ℂ} {X Y R Q : Op I} {V : Op J}
    {v : EuclideanSpace ℂ I} {δ : ℝ} (ht : Tᴴ * T = 1)
    (hx : ‖V ▶ T ▶ v - T ▶ X ▶ v‖ ^ 2 ≤ 12 * δ)
    (hy : ‖X ▶ v - Y ▶ v‖ ^ 2 ≤ δ) (hr : ‖R ▶ v - Y ▶ v‖ ^ 2 ≤ δ)
    (hp : Qᴴ * Q ≤ 1) (hf : Q ▶ v = v) (hc : Commute Q Y) :
    ‖V ▶ T ▶ v - T ▶ (Q * R * Q) ▶ v‖ ^ 2 ≤ 56 * δ := by
  have h : ‖Q ▶ R ▶ v - Y ▶ v‖ ^ 2 ≤ δ := by
    have eq : Q ▶ Y ▶ v = Y ▶ v := by
      rw [← act_mul, hc.eq, act_mul, hf]
    rw [← eq, ← map_sub]
    exact (pow_le_pow_left₀ (norm_nonneg _) (contract hp _) 2).trans hr
  refine (three _ (T ▶ X ▶ v) (T ▶ Y ▶ v) _).trans ?_
  rw [← map_sub, iso_norm ht,
    norm_sub_rev (T ▶ Y ▶ v), ← map_sub, iso_norm ht,
    act_mul, hf, act_mul]
  linarith only [hx, hy, h]

local instance : DecidableEq (Output P I J) := inferInstanceAs (DecidableEq ((I × P.Register) × (J × P.Register)))

namespace Direct
section
variable {ε δ : ℝ} (S : P.Player) (hε : 0 ≤ ε) (hw : 1 - ε ≤ S.value P.test)

local notation "A" => source S.alice
local notation "B" => source S.bob
local notation "ψ" => S.pad

include hε hw in
theorem operators_near (d : Bounded (alice S) (bob S) ψ δ) (he : 3000 * ε ≤ δ)
    (u : EuclideanSpace ℂ S.AB) (hu : ‖both A B ▶ ψ - idealState P u‖ ≤ 4 * Real.sqrt (100 * δ))
    (Q : Op (anc P.Answer S.ιA)) (R : Op (anc P.Answer S.ιB))
    (hQ : Qᴴ * Q ≤ 1) (hR : Rᴴ * R ≤ 1) (fQ : heteroKron Q 1 ▶ ψ = ψ)
    (fR : heteroKron 1 R ▶ ψ = ψ) (W : PauliKind) :
    let t := idealState P u
    let q := pauliMeasurementQuestion P W
    (∑ h, ‖(heteroKron (push (extract A)
      (Q * (S.alice q).lift.E (.pauliOutcome h) * Q)) 1 - auxL _ _ (proj W h)) ▶ t‖ ^ 2)
        ≤ 14000 * δ ∧
    (∑ h, ‖(heteroKron 1 (push (extract B)
      (R * (S.bob q).lift.E (.pauliOutcome h) * R)) - auxR _ _ (proj W h)) ▶ t‖ ^ 2)
        ≤ 14000 * δ := by
  intro t q
  let M := (S.alice q).lift
  let N := (S.bob q).lift
  have h0 := (sq_nonneg _).trans (d 0 0)
  have ht : ‖both A B ▶ ψ - t‖ ^ 2 ≤ 1600 * δ := by
    exact (pow_le_pow_left₀ (by positivity) hu 2).trans_eq (by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)
  have ha := intertwine A B d W
  have hb : (both A B)ᴴ * both A B = 1 := kron_iso (extract_gram A) (extract_gram B)
  refine ⟨transfer _ _ (fun a => heteroKron (push (extract A) (cut M Q a)) 1)
      (fun a => auxL _ _ (τ W a)) ht ?_ ?_ ?_ (fun a => (aux_unit _ _ _ a).1) ?_,
    transfer _ _ (fun a => heteroKron 1 (push (extract B) (cut N R a)))
      (fun a => auxR _ _ (τ W a)) ht ?_ ?_ ?_ (fun a => (aux_unit _ _ _ a).2) ?_⟩
  · intro a; rw [cut_fourier, heteroKron_left_sum_smul]
  · intro a; rw [auxL, τ, heteroKron_right_sum_smul,
      heteroKron_left_sum_smul]; rfl
  · exact fun a => contract_left
      (push_contract (extract_gram _) (cut_contract M Q hQ a))
  · intro a
    have h := through hb (ha a).1 (d.agree W a)
      (R := heteroKron (M.signed (read a)) 1) (by
        unfold bob onR; rw [PVM.obs_right, read_source]
        exact (loop_compare S hε hw W (read a) (fun i => χ a (register i))
          (read_le a) (by simp) (fun _ => rfl)).trans he)
      (contract_left hQ) fQ (by
        unfold bob onR; rw [PVM.obs_right]; exact left_right_commute _ _)
    rw [push, both, Matrix.kronecker, act_left (extract B) (extract_gram _)]
    simp only [heteroKron_mul, one_mul] at h
    exact h
  · intro a; rw [cut_fourier, heteroKron_right_sum_smul]
  · intro a; rw [auxR, τ, heteroKron_right_sum_smul,
      heteroKron_right_sum_smul]; rfl
  · exact fun a => contract_right
      (push_contract (extract_gram _) (cut_contract N R hR a))
  · intro a
    have h := through hb (ha a).2 ((d.flip (apart S)).agree W a)
      (R := heteroKron 1 (N.signed (read a))) (by
        unfold alice onL; rw [PVM.obs_left, read_source, norm_sub_rev]
        exact (loop_compare S hε hw W (fun i => χ a (register i)) (read a)
          (by simp) (read_le a) (fun _ => rfl)).trans he)
      (contract_right hR) fR (by
        unfold alice onL; rw [PVM.obs_left]; exact Eq.symm (left_right_commute _ _))
    rw [push, both, Matrix.kronecker, act_right (extract A) (extract_gram _)]
    simp only [heteroKron_mul, one_mul] at h
    exact h

end

end Direct

variable [DecidableEq α] [Nonempty α]

def ground (I α : Type) [Fintype I] [DecidableEq I] [DecidableEq α] := D I α * (D I α)ᴴ

theorem ground_le : (ground I α)ᴴ * ground I α ≤ 1 := contract_mul D_iso.le (adj_le D_iso)

def embed (U : Matrix J (anc α I) ℂ) (h : Uᴴ * U = 1) :=
  iso (U * D I α) (by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, h,
    Matrix.one_mul, D_iso])

theorem compress (U : Matrix J (anc α I) ℂ) (h) (M : POVM α I) (a) :
    conjIsometry (embed U h) (M.effect a) = push U (ground I α * M.lift.E a * ground I α) := by
  rw [embed, iso_conj, ← M.compression a]
  simp only [push, ground, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem lift_a (φ : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ (L × H)) (M : Op I) :
    liftedPauliAliceEffect (J' := J) φ M = heteroKron (conjIsometry φ M) 1 := by
  ext; simp [liftedPauliAliceEffect, heteroKron, Matrix.kronecker, Matrix.one_apply]

theorem lift_b (φ : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ (L × H)) (M : Op I) :
    liftedPauliBobEffect (I' := J) φ M = heteroKron 1 (conjIsometry φ M) := by
  ext; simp [liftedPauliBobEffect, heteroKron, Matrix.kronecker, Matrix.one_apply]

theorem ideal_a (M : Op H) : idealProjectorAlice (I' := I) (J' := J) M =
    heteroKron (heteroKron 1 M) 1 := by
  ext i j
  simp [idealProjectorAlice, heteroKron, Matrix.kronecker, Matrix.one_apply, ite_and]
  grind

theorem ideal_b (M : Op H) : idealProjectorBob (I' := I) (J' := J) M =
    heteroKron 1 (heteroKron 1 M) := by
  ext i j
  simp [idealProjectorBob, heteroKron, Matrix.kronecker, Matrix.one_apply, ite_and]
  grind

def error (P : PauliParams) (ε : ℝ) := 10^8 * ε + 12 * (P.m / (P.q : ℝ))

private theorem scale {n m x y : ℝ} (hm : 0 ≤ m) (hmn : m ≤ n) (hn : 1 ≤ n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 1) (hy' : y ≤ 1) :
    let d := 10^8 * x + 12 * (m * y)
    let b := 10^13 * n * (Real.sqrt x + Real.sqrt y)
    4 * Real.sqrt (100 * d) ≤ b ∧ 14000 * d ≤ b := by
  have : 0 ≤ n := hm.trans hmn
  have hx1 : x ≤ n * Real.sqrt x := ((Real.le_sqrt hx hx).mpr (by nlinarith)).trans
    (le_mul_of_one_le_left (by positivity) hn)
  have hy1 : m*y ≤ n * Real.sqrt y := mul_le_mul hmn
    ((Real.le_sqrt hy hy).mpr (by nlinarith)) hy this
  constructor
  · have hs : 1 ≤ n^2 := by nlinarith
    rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 4)]
    apply (Real.sqrt_le_left (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right hs hx,
      mul_le_mul_of_nonneg_right (show m ≤ n^2 by nlinarith) hy,
      congrArg (fun a => n^2 * a) (Real.sq_sqrt hx),
      congrArg (fun a => n^2 * a) (Real.sq_sqrt hy),
      show 0 ≤ n^2 * Real.sqrt x * Real.sqrt y by positivity, mul_nonneg hm hy, hx]
  · linarith [mul_nonneg hm hy]

theorem absorb (P : PauliParams) {ε : ℝ} (hε : 0 ≤ ε) :
    let δ := error P (min ε 1)
    let D := deltaQld (10^13) (1/2) ε P.m P.d P.q
    4 * Real.sqrt (100 * δ) ≤ D ∧ 14000 * δ ≤ D := by
  have hq : (1:ℝ) ≤ P.q := by
    obtain ⟨k, -, hk⟩ := P.hq
    rw [hk]
    exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  let n : ℝ := (P.m * P.d : ℕ)
  have hn : 1 ≤ n := Nat.one_le_cast.mpr (Nat.mul_pos P.hm P.hd)
  have hm : (P.m : ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ P.hd)
  have v := scale (Nat.cast_nonneg _) hm hn (le_min hε zero_le_one)
    (inv_nonneg.mpr (Nat.cast_nonneg P.q)) (min_le_right _ _) (inv_le_one_of_one_le₀ hq)
  have a : n ≤ n ^ (10^13:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (1:ℝ) ≤ 10^13)
  have b : 10^13 * n * (Real.sqrt (min ε 1) + Real.sqrt (P.q:ℝ)⁻¹) ≤
      deltaQld (10^13) (1/2) ε P.m P.d P.q := by
    simp only [deltaQld, Real.rpow_eq_pow, Real.sqrt_inv, Real.rpow_neg (Nat.cast_nonneg P.q),
      ← Real.sqrt_eq_rpow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left a (by positivity))
      (le_add_of_le_of_nonneg (add_le_add_left (Real.sqrt_le_sqrt (min_le_left _ _)) _) (by positivity))
      (by positivity) (by positivity)
  unfold error
  rw [div_eq_mul_inv]
  exact ⟨v.1.trans b, v.2.trans b⟩

open Direct

/-- Every measurement of the original strategy is the compression of its dilation.
The EPR and readout estimates use the *same* pair of local isometries. -/
theorem bounds {ε : ℝ} (S : P.Player) (hε : 0 ≤ ε) (hw : 1 - ε ≤ S.value P.test) :
    ∃ w : ExtractionWitness (R := P.Register) S,
      stateError w ≤ 4 * Real.sqrt (100 * error P ε) ∧
      (∀ W, rawPauliAliceError P S w P.trace W ≤ 14000 * error P ε) ∧
      ∀ W, rawPauliBobError P S w P.trace W ≤ 14000 * error P ε := by
  let A := source S.alice
  let B := source S.bob
  have d := game_bound S hw hε
  have he : 3000 * ε ≤ error P ε := by
    unfold error
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by norm_num) hε) (by positivity)
  obtain ⟨u,hu,hs⟩ := state_near A B d S.pad_norm
  have hop := operators_near S hε hw d he u hs _ _ ground_le ground_le
    (by simpa [ground, Strategy.pad, heteroKron_one_one] using act_left (D S.ιB P.Answer) (D_iso (I := S.ιA) (α := P.Answer)) 1 S.ψ)
    (by simpa [ground, Strategy.pad, heteroKron_one_one] using act_right (D S.ιA P.Answer) (D_iso (I := S.ιB) (α := P.Answer)) 1 S.ψ)
  let w : ExtractionWitness (R := P.Register) S := {
    ιA' := anc P.Answer S.ιA, ιB' := anc P.Answer S.ιB
    φA := embed (extract A) (extract_gram _)
    φB := embed (extract B) (extract_gram _)
    aux := u, aux_norm := hu }
  refine ⟨w, ?_, fun W => ?_, fun W => ?_⟩
  · simp only [stateError, w, embed, iso_tensor, Matrix.kronecker, Matrix.mul_kronecker_mul, act_mul]
    exact hs
  · simp only [w, rawPauliAliceError, aliceOperatorError, lift_a, compress, ideal_a]
    exact (hop W).1
  · simp only [w, rawPauliBobError, bobOperatorError, lift_b, compress, ideal_b]
    exact (hop W).2

/-- Soundness of the Pauli basis test with raw prescribed-answer effects. -/
theorem pauli_soundness :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 < b ∧ b < 1 ∧
      ∀ (P : PauliParams) (epsilon : ℝ), 0 ≤ epsilon →
        ∀ S : PauliStrategy P
            (fixedFieldModel P.q P.is_admissible_size).K,
          1 - epsilon ≤ S.value
            (pauliGame P
              (binaryRepresentation
                (fixedFieldModel P.q P.is_admissible_size))
              (fixedBinTrace
                (fixedFieldModel P.q P.is_admissible_size))) →
          ∃ w : ExtractionWitness
              (R := PauliRegister P
                (fixedFieldModel P.q P.is_admissible_size).K) S,
            stateError w ≤ deltaQld a b epsilon P.m P.d P.q ∧
            (∀ W : PauliKind,
              rawPauliAliceError P S w
                  (fixedBinTrace
                    (fixedFieldModel P.q P.is_admissible_size)) W ≤
                deltaQld a b epsilon P.m P.d P.q) ∧
            ∀ W : PauliKind,
              rawPauliBobError P S w
                  (fixedBinTrace
                    (fixedFieldModel P.q P.is_admissible_size)) W ≤
                deltaQld a b epsilon P.m P.d P.q := by
  refine ⟨10^13, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
  intro P ε hε S hw
  have h : 1 - min ε 1 ≤ S.value P.test := by
    rw [← max_sub_sub_left, sub_self]
    exact max_le hw (S.value_nonneg _)
  obtain ⟨w,s,l,r⟩ := bounds S (le_min hε zero_le_one) h
  have d := absorb P hε
  exact ⟨w, s.trans d.1, fun W => (l W).trans d.2, fun W => (r W).trans d.2⟩

namespace Binary

abbrev Q (P : PauliParams) := QubitRegister P P.model.basisDim

def label (P : PauliParams) : P.Register ≃ Q P :=
  (Equiv.piCongrRight fun _ => P.model.binaryCoordinates.toEquiv).trans (Equiv.curry _ _ _).symm

theorem pair (x y : P.Register) : pairing (label P x) (label P y) = pairing x y := by
  unfold pairing
  rw [show binTrace (ZMod 2) _ = _ from Algebra.trace_self_apply _]
  congr 1
  simp only [dotProduct, Fintype.sum_prod_type, map_sum, binTrace_mul_eq_dotProduct P.model]
  rfl

theorem projector (W) (u x y : P.Register) :
    qubitPauliProj W (label P u) (label P x) (label P y) = proj W u x y := by
  have h : label P (x + y) = label P x + label P y := by
    ext i; exact congrFun (map_add P.model.binaryCoordinates (x i.1) (y i.1)) i.2
  change pauliProj (binTrace (ZMod 2)) _ _ _ _ = pauliProj (binTrace P.K) _ _ _ _
  cases W
  · rw [projX, projX, ← h, pair, ← Fintype.card_congr (label P)]
  · rw [projZ, projZ]; simp

private theorem norm_eq (e : I ≃ J) {x : EuclideanSpace ℂ I} {y : EuclideanSpace ℂ J}
    (h : ∀ i, y (e i) = x i) : ‖y‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← e.sum_comp]
  simp_rw [h]

private theorem act_eq (e : I ≃ J) {x : EuclideanSpace ℂ I} {y : EuclideanSpace ℂ J}
    (h : ∀ i, y (e i) = x i) {A : Op I} {B : Op J} (m : ∀ i j, B (e i) (e j) = A i j) :
    ‖B ▶ y‖ ^ 2 = ‖A ▶ x‖ ^ 2 := by
  congr 1
  apply norm_eq e
  intro i
  change ∑ j, B (e i) j * y j = ∑ j, A i j * x j
  rw [← e.sum_comp]; simp only [m, h]

private def expand (e : J ≃ H) (f : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ J) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearIsometry.comp f

private theorem conjugate (e : J ≃ H) (f : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (A : Op I) (i j) : conjIsometry (expand e f) A (e i) (e j) = conjIsometry f A i j := by
  change conjIsometry f A (e.symm (e i)) (e.symm (e j)) = _
  simp

end Binary

open Binary in
/-- Self-duality takes the field projectors to the ordinary qubit projectors
without changing any of the three errors. -/
theorem pauli_soundness_qubit :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 < b ∧ b < 1 ∧
      ∀ (P : PauliParams) (epsilon : ℝ), 0 ≤ epsilon →
        ∀ S : PauliStrategy P
            (fixedFieldModel P.q P.is_admissible_size).K,
          1 - epsilon ≤ S.value
            (pauliGame P
              (binaryRepresentation
                (fixedFieldModel P.q P.is_admissible_size))
              (fixedBinTrace
                (fixedFieldModel P.q P.is_admissible_size))) →
          ∃ w : ExtractionWitness
              (R := QubitRegister P
                (fixedFieldModel P.q
                  P.is_admissible_size).basisDim) S,
            stateError w ≤ deltaQld a b epsilon P.m P.d P.q ∧
            (∀ W : PauliKind,
              rawQubitAliceError P S w
                  (fixedFieldModel P.q
                    P.is_admissible_size).binaryCoordinates W ≤
                deltaQld a b epsilon P.m P.d P.q) ∧
            ∀ W : PauliKind,
              rawQubitBobError P S w
                  (fixedFieldModel P.q
                    P.is_admissible_size).binaryCoordinates W ≤
                deltaQld a b epsilon P.m P.d P.q := by
  obtain ⟨a,b,ha,hb,hb',hs⟩ := pauli_soundness
  refine ⟨a,b,ha,hb,hb',?_⟩
  intro P ε hε S hw
  obtain ⟨w,h,l,r⟩ := hs P ε hε S hw
  let f := Equiv.prodCongr (Equiv.refl w.ιA') (Binary.label P)
  let g := Equiv.prodCongr (Equiv.refl w.ιB') (Binary.label P)
  let e := Equiv.prodCongr f g
  let w' : ExtractionWitness (R := Q P) S := {
    ιA' := w.ιA', ιB' := w.ιB'
    φA := expand f w.φA, φB := expand g w.φB
    aux := w.aux, aux_norm := w.aux_norm }
  have ideal (p) : idealExtractionState w' (e p) = idealExtractionState w p := by
    simp [w', idealExtractionState, normalizedEPRState, e, f, g, ← Fintype.card_congr (Binary.label P)]
  refine ⟨w', le_trans (le_of_eq (Binary.norm_eq e ?_)) h,
    fun W => le_trans (le_of_eq ?_) (l W), fun W => le_trans (le_of_eq ?_) (r W)⟩
  · intro i
    rw [PiLp.sub_apply, PiLp.sub_apply, ideal]
    change localIsometryTensor w.φA w.φB S.ψ (e.symm (e i)) - _ = _
    rw [e.symm_apply_apply]
  all_goals
    refine Finset.sum_congr rfl fun u _ => act_eq e ideal (fun i j => ?_)
    rw [Matrix.sub_apply, Matrix.sub_apply]
    congr 1
    · simp only [w', liftedQubitAliceEffect, liftedQubitBobEffect, lift_a, lift_b,
        heteroKron, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]
      simp [e, conjugate]
    · simp [idealProjectorAlice, idealProjectorBob, e]
      
      simp [f,g]
      split <;> [exact projector W u _ _; rfl]

end

end MIPStarRE.QPBT.Palomar
