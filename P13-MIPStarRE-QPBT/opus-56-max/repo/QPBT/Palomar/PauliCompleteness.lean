module

public import QPBT.Palomar.PauliSoundness

/-!
# Pauli basis test completeness

The honest strategy measures two maximally entangled registers.  On every edge of the question
graph both players read one common measurement through deterministic functions, so the answers
commute and always satisfy the verifier.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Matrix Kronecker
open Finset

namespace MIPStarRE.QPBT.Palomar

noncomputable section
open Matrix
section
variable {R : Type*} [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R] {Ω A B : Type*}

/-- Relabel outcomes along a deterministic function. -/
def cm (g : Ω → A) : (A → ℂ) →⋆ₐ[ℂ] Ω → ℂ where
  toFun f := f ∘ g
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

theorem cm_apply (g : Ω → A) (f w ) : cm g f w = f (g w) := rfl

/-- The spectral measurement of a reflection. -/
def refl (a : R) (h1 : star a = a) (h2 : a * a = 1) : (ZMod 2 → ℂ) →⋆ₐ[ℂ] R where
  toFun f := ((f 0 + f 1) / 2) • 1 + ((f 0 - f 1) / 2) • a
  map_one' := by simp
  map_mul' f g := by
    simp  [mul_add, add_mul, h2]
    module
  map_zero' := by simp
  map_add' f g := by simp  []; module
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]
  map_star' f := by simp_all

theorem sgn_expand (f : ZMod 2 → ℂ) (s : Ω → ZMod 2) :
    f ∘ s = ((f 0 + f 1) / 2) • 1 + ((f 0 - f 1) / 2) • fun w => pauliPhaseSign (s w) := by
  ext w
  obtain h | h : s w = 0 ∨ s w = 1 := by generalize s w = x; revert x; decide
  all_goals simp [h, pauliPhaseSign]; ring

/-- Any measurement reproducing the reflection also reproduces its spectral measurement. -/
theorem refl_eq (π : (Ω → ℂ) →⋆ₐ[ℂ] R) (s ) {a } (h1 h2) (h : π (fun w => pauliPhaseSign (s w)) = a) :
    refl a h1 h2 = π.comp (cm s) := by
  ext f
  change _ = π (f ∘ s)
  rw [sgn_expand, map_add, map_smul, map_smul, map_one, h]; rfl

theorem hom_sum [Fintype A] [DecidableEq A] (π : (A → ℂ) →⋆ₐ[ℂ] R) (f ) : ∑ a, f a • π (Pi.single a 1) = π f := by
  simp  [← map_smul, ← map_sum]; congr 1; ext a <;> simp [Pi.single_apply]

/-- Joint measurement of two commuting measurements. -/
theorem exists_joint [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (π ρ )
    (hc : ∀ f g, Commute (π f) (ρ g)) :
    ∃ J : (A × B → ℂ) →⋆ₐ[ℂ] R, J.comp (cm Prod.fst) = π ∧ J.comp (cm Prod.snd) = ρ ∧ ∀ f, J f = ∑ p, f p • (π (Pi.single p.1 1) * ρ (Pi.single p.2 1)) := by
  let T (p : A × B) : R := π (Pi.single p.1 1) * ρ (Pi.single p.2 1)
  have hπ : ∑ a, π (Pi.single a 1) = 1 := by simpa using hom_sum π 1
  have hρ : ∑ a, ρ (Pi.single a 1) = 1 := by simpa using hom_sum ρ 1
  have h1 (a b : A) : (Pi.single a 1 * Pi.single b 1 : A → ℂ) = if a = b then Pi.single a 1 else 0 := by
    ext i; by_cases h : a = b <;> by_cases h' : i = a <;> simp_all [Pi.single_apply]
  have h2 (a b : B) : (Pi.single a 1 * Pi.single b 1 : B → ℂ) = if a = b then Pi.single a 1 else 0 := by
    ext i; by_cases h : a = b <;> by_cases h' : i = a <;> simp_all [Pi.single_apply]
  have hT p q : T p * T q = if p = q then T p else 0 := by
    calc _ = π (Pi.single p.1 1 * Pi.single q.1 1) * ρ (Pi.single p.2 1 * Pi.single q.2 1) := by
          simp only [T, map_mul, mul_assoc]; rw [← mul_assoc (ρ _) (π _), ← (hc _ _).eq, mul_assoc]
      _ = _ := by
          rw [h1, h2]
          by_cases h : p.1 = q.1 <;> by_cases h' : p.2 = q.2 <;> simp [h, h', Prod.ext_iff, T]
  have h1' : ∑ p, T p = 1 := by simp only [T, Fintype.sum_prod_type, ← mul_sum, hρ, mul_one, hπ]
  let J : (A × B → ℂ) →⋆ₐ[ℂ] R :=
    { toFun := fun f => ∑ p, f p • T p
      map_one' := by simpa using h1'
      map_mul' := fun f g => by
        simp only [sum_mul_sum, smul_mul_smul_comm, hT, smul_ite, smul_zero, sum_ite_eq, mem_univ, if_true]; rfl
      map_zero' := by simp
      map_add' := fun f g => by simp [add_smul, sum_add_distrib]
      commutes' := fun r => by simp [Algebra.algebraMap_eq_smul_one, ← smul_sum, h1']
      map_star' := fun f => by
        have hs p : star (T p) = T p := by
          simp only [T, star_mul, ← map_star, ← Pi.single_star, star_one, (hc _ _).eq]
        simp [star_sum, hs] }
  refine ⟨J, ?_, ?_, fun _ => rfl⟩
  · ext f
    calc _ = ∑ a, f a • π (Pi.single a 1) * ∑ b, ρ (Pi.single b 1) := by
          change ∑ p, f p.1 • T p = _
          simp only [Fintype.sum_prod_type, T, mul_sum, smul_mul_assoc]
      _ = _ := by simp only [hρ, mul_one, hom_sum]
  · ext f
    calc _ = (∑ a, π (Pi.single a 1)) * ∑ b, f b • ρ (Pi.single b 1) := by
          change ∑ p, f p.2 • T p = _
          simp only [Fintype.sum_prod_type, T, mul_sum, sum_mul, mul_smul_comm, smul_sum]
          exact sum_comm
      _ = _ := by rw [hπ, one_mul, hom_sum]
end

end

noncomputable section
open Matrix
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} {tr : K →+ ZMod 2} {enc : K ≃ Fin P.q}

section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
/-- Place operators on the first or second factor. -/
def tL : Matrix I I ℂ →⋆ₐ[ℂ] Matrix (I × J) (I × J) ℂ where
  toFun M := M ⊗ₖ 1
  map_one' := by simp
  map_mul' M N := by rw [← mul_kronecker_mul, one_mul]
  map_zero' := by simp
  map_add' _ _ := by aesop
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one, smul_kronecker]
  map_star' M := by simp [star_eq_conjTranspose, conjTranspose_kronecker]
end

/-- The normalized character table. -/
def had (tr : K →+ ZMod 2) : Matrix (PauliRegister P K) (PauliRegister P K) ℂ := of fun x y => (√(Fintype.card (PauliRegister P K)) : ℂ)⁻¹ * ch tr x y

theorem had_mul (htr : ∃ r, tr r ≠ 0) [CharP K 2] : had tr * had tr = (1 : Matrix (PauliRegister P K) _ ℂ) := by
  ext x y
  have hN : (Fintype.card (PauliRegister P K)) ≠ 0 := by simp
  have hs : (√(Fintype.card (PauliRegister P K))) * ((√(Fintype.card (PauliRegister P K))) : ℂ) = Fintype.card (PauliRegister P K) := by
    grind [Complex.ofReal_mul, Real.mul_self_sqrt, Complex.ofReal_natCast]
  have h := ch_sum htr (x + y)
  simp  [ch_add] at h
  calc _ = ((√(Fintype.card (PauliRegister P K))) * ((√(Fintype.card (PauliRegister P K))) : ℂ))⁻¹ * ∑ l, ch tr x l * ch tr y l := by
        rw [mul_sum]; refine sum_congr rfl fun l _ => ?_
        simp  [had, ch_comm l y]; ring
    _ = _ := by
      rw [h, hs, Matrix.one_apply]; simp only [reg_add_eq_zero]; · simp

/-- Measurement of the register in one Pauli basis. -/
theorem exists_basis (htr : ∃ r, tr r ≠ 0) [CharP K 2] : ∃ B : PauliKind → (PauliRegister P K → ℂ) →⋆ₐ[ℂ] Matrix (PauliRegister P K) (PauliRegister P K) ℂ,
    (∀ W f, (B W f)ᵀ = B W f) ∧ ∀ k l, B .X (fun h => ch tr h k) * B .Z (fun h => ch tr h l) =
      ch tr k l • (B .Z (fun h => ch tr h l) * B .X fun h => ch tr h k) := by
  have ht : (had tr)ᵀ = (had tr : Matrix (PauliRegister P K) _ ℂ) := by ext x y <;> simp [had, ch_comm]
  have hh : (had tr)ᴴ = (had tr : Matrix (PauliRegister P K) _ ℂ) := by
    ext x y <;> simp [had, ch_comm, ch_conj]
  have hm := had_mul (P := P) htr
  let B : PauliKind → (PauliRegister P K → ℂ) →⋆ₐ[ℂ] Matrix (PauliRegister P K) (PauliRegister P K) ℂ := fun W =>
    { toFun := fun f => match W with | .X => had tr * diagonal f * had tr | .Z => diagonal f
      map_one' := by aesop
      map_mul' := fun f g => by
        cases W
        · calc _ = had tr * diagonal f * 1 * diagonal g * had tr := by
                simp only [Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal f), diagonal_mul_diagonal]; rfl
            _ = _ := by rw [← hm]; simp only [Matrix.mul_assoc]
        · exact by simp
      map_zero' := by cases W <;> simp
      map_add' := fun f g => by
        rw [show diagonal (f + g) = diagonal f + diagonal g from (diagonal_add _ _).symm]; cases W
        · rw [Matrix.mul_add, Matrix.add_mul]
        · rfl
      commutes' := fun r => by
        cases W <;> simp [Algebra.algebraMap_eq_smul_one, ← smul_one_eq_diagonal, hm, Pi.smul_def]
      map_star' := fun f => by
        cases W <;> simp [star_eq_conjTranspose, conjTranspose_mul, hh, diagonal_conjTranspose, Matrix.mul_assoc] }
  refine ⟨B, fun W f => ?_, fun k l => ?_⟩
  · cases W
    · change (had tr * diagonal f * had tr)ᵀ = had tr * diagonal f * had tr
      simp [transpose_mul, ht, Matrix.mul_assoc]
    · exact diagonal_transpose f
  · have hx (f : PauliRegister P K → ℂ) (x y) : (had tr * diagonal f * had tr : Matrix (PauliRegister P K) (PauliRegister P K) ℂ) x y =
        ((√(Fintype.card (PauliRegister P K)) : ℝ) : ℂ)⁻¹ * ((√(Fintype.card (PauliRegister P K)) : ℝ) : ℂ)⁻¹ * ∑ h, f h * ch tr (x + y) h := by
      rw [Matrix.mul_apply, mul_sum]; refine sum_congr rfl fun h _ => ?_
      rw [mul_diagonal]; simp only [had, of_apply, ch_comm h y, ch_add]; ring
    have hX x y : B .X (fun h => ch tr h k) x y = if y = x + k then 1 else 0 := by
      refine (hx _ x y).trans ?_
      have hs : ((√(Fintype.card (PauliRegister P K)) : ℝ) : ℂ) * ((√(Fintype.card (PauliRegister P K)) : ℝ) : ℂ) = Fintype.card (PauliRegister P K) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      have h0 : x + y + k = 0 ↔ y = x + k := by rw [add_right_comm, reg_add_eq_zero, eq_comm]
      rw [← mul_inv, hs, sum_congr rfl fun h _ => (by rw [ch_comm h k, mul_comm, ← ch_add] : ch tr h k * ch tr (x + y) h = ch tr (x + y + k) h),
        ch_sum htr]
      simp only [h0]; split_ifs
      · exact inv_mul_cancel₀ (by simp)
      · simp
    change B .X (fun h => ch tr h k) * diagonal (fun h => ch tr h l) = ch tr k l • (diagonal (fun h => ch tr h l) * B .X (fun h => ch tr h k))
    ext x y
    rw [mul_diagonal, Matrix.smul_apply, diagonal_mul, hX]
    split_ifs with h
    · rw [h, ch_add]; simp [mul_comm]
    · simp

end

noncomputable section
open Matrix
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} {tr : K →+ ZMod 2} {enc : K ≃ Fin P.q}

/-- Coefficients of a multilinear encoding along a line. -/
theorem exists_line (h : PauliRegister P K) (a v ) {D } (hD : #{j | v j ≠ 0} ≤ D) :
    ∃ c : Fin (D + 1) → K, ∀ t, lowDegreeEval c t = pauliEncoded h (a + t • v) := by
  open Polynomial in
  let p : K[X] := ∑ y, C (h y) * ∏ i, (if y i then C (a i) + C (v i) * X else 1 - (C (a i) + C (v i) * X))
  have hp : p.natDegree ≤ D := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun y _ => (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans (le_trans ?_ hD)
    rw [card_filter]
    refine sum_le_sum fun i _ => ?_
    have h1 : (C (a i) + C (v i) * X).natDegree ≤ if v i ≠ 0 then 1 else 0 := by
      split_ifs with hv
      · compute_degree
      · simp_all
    grind [Polynomial.natDegree_sub_le]
  refine ⟨fun i => p.coeff i, fun t => ?_⟩
  rw [lowDegreeEval, Fin.sum_univ_eq_sum_range (fun i => p.coeff i * t ^ i), ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, pauliEncoded, dotProduct, pauliIndicator]
  refine sum_congr rfl fun y _ => congrArg _ (prod_congr rfl fun i _ => ?_)
  split_ifs <;> simp <;> ring

/-- Coefficients of the encoding along the line sampled by a question. -/
def lc (D h ) (a v : Fin P.m → K)  :=
  open Classical in if hD : #{j | v j ≠ 0} ≤ D then (exists_line h a v hD).choose else 0

theorem lc_eval {D } (h a ) {v : Fin P.m → K} (hD : #{j | v j ≠ 0} ≤ D) (t ) :
    lowDegreeEval (lc D h a v) t = pauliEncoded h (a + t • v) := by
  grind [lc]

/-- Honest answer of a question type that only reads one basis outcome. -/
def ans (enc : K ≃ Fin P.q) (tr : K →+ ZMod 2) (x : PauliQuestion P K) (h : PauliRegister P K) : PauliAnswer P K :=
  match x.1 with
  | .point W => .value (pauliEncoded h (pauliPointBlock W x.2))
  | .aline W => .alinePoly (lc _ h (pauliPointBlock W x.2) (Pi.single (pauliChiIndex P enc x.2.2.2.1) 1))
  | .dline W => .dlinePoly (lc _ h (pauliPointBlock W x.2) x.2.2.2.2.1)
  | .pauli _ => .pauliOutcome h
  | .pairW W => .bit (tr (h ⬝ᵥ smp W x.2))
  | _ => .bit 0

/-- The basis read by a question type. -/
def bas : PauliType → PauliKind
  | .point W | .aline W | .dline W | .pauli W | .pairW W => W
  | _ => .X

end

noncomputable section
open Matrix
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The nine Magic Square observables built from two anticommuting reflections. -/
def mo (x z : Matrix V V ℂ) (j : Fin 9) : Matrix (V × V) (V × V) ℂ :=
  ![x, 1, x, 1, z, z, x, z, x * z] j ⊗ₖ ![1, x, x, z, 1, z, z, x, z * x] j

theorem neg_kron (M N : Matrix V V ℂ) : (-M) ⊗ₖ N = -M ⊗ₖ N := by aesop
theorem kron_neg (M N : Matrix V V ℂ) : M ⊗ₖ (-N) = -M ⊗ₖ N := by aesop

section
variable {x z : Matrix V V ℂ} (hx : x * x = 1) (hz : z * z = 1) (h : x * z = -(z * x))
include hx hz h

theorem mo_mul (j ) : mo x z j * mo x z j = 1 := by
  fin_cases j <;> simp [mo, ← mul_kronecker_mul, hx, hz, h, (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc x, h, Matrix.neg_mul, Matrix.mul_assoc, hx, Matrix.mul_one, Matrix.mul_neg, hz] : z * x * (z * x) = -1), neg_kron, kron_neg]

omit hx hz in
theorem mo_third (i ) : Commute (mo x z (magicVariable i 0)) (mo x z (magicVariable i 1)) ∧
    mo x z (magicVariable i 2) = pauliPhaseSign (magicParity i) • (mo x z (magicVariable i 0) * mo x z (magicVariable i 1)) := by
  fin_cases i <;> simp [mo, magicVariable, magicParity, pauliPhaseSign, Commute, SemiconjBy, ← mul_kronecker_mul, h, neg_kron, kron_neg]

omit hx hz in
theorem mo_star (hx' : star x = x) (hz' : star z = z) (j ) : star (mo x z j) = mo x z j := by
  simp  [star_eq_conjTranspose] at *
  fin_cases j <;> simp [mo, conjTranspose_kronecker, hx', hz', h, neg_kron, kron_neg]

omit hx hz in
theorem mo_tr (hx' : xᵀ = x) (hz' : zᵀ = z) (j ) : (mo x z j)ᵀ = mo x z j := by
  fin_cases j <;> simp [mo, ← kroneckerMap_transpose, hx', hz', h, neg_kron, kron_neg]
end

end

noncomputable section
open Matrix
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} {tr : K →+ ZMod 2} {enc : K ≃ Fin P.q}

/-- Operators of the honest strategy, on two copies of the register. -/
abbrev HO (P K ) [Field K] [Fintype K] := Matrix (PauliRegister P K × PauliRegister P K) (PauliRegister P K × PauliRegister P K) ℂ
/-- Honest measurements. -/
abbrev Hm (P K ) [Field K] [Fintype K] [DecidableEq K] := (PauliAnswer P K → ℂ) →⋆ₐ[ℂ] HO P K

/-- Two honest measurements read a common one through functions that always satisfy the verifier. -/
def Good (enc ) (tr : K →+ ZMod 2) (x y ) (π ρ : Hm P K)  :=
  ∃ (Ω : Type) (B : (Ω → ℂ) →⋆ₐ[ℂ] HO P K) (g g' : Ω → PauliAnswer P K), π = B.comp (cm g) ∧ ρ = B.comp (cm g') ∧
    ∀ w, pauliWin P enc tr x y (g w) (g' w) ∧ pauliWin P enc tr y x (g' w) (g w)

theorem const_eq {R Ω Ω' A } [Ring R] [Algebra ℂ R] [StarRing R] (B : (Ω → ℂ) →⋆ₐ[ℂ] R) (B' : (Ω' → ℂ) →⋆ₐ[ℂ] R) (a : A) :
    B.comp (cm fun _ => a) = B'.comp (cm fun _ => a) := by
  ext f
  exact (AlgHomClass.commutes B _).trans (AlgHomClass.commutes B' _).symm

theorem comp_cm {R Ω Ω' A } [Ring R] [Algebra ℂ R] [StarRing R] {π } {J : (Ω' → ℂ) →⋆ₐ[ℂ] R} {s }
    (h : J.comp (cm s) = π) (g : Ω → A) : π.comp (cm g) = J.comp (cm (g ∘ s)) := by
  aesop

theorem exists_tuple (B : PauliKind → (PauliRegister P K → ℂ) →⋆ₐ[ℂ] Matrix (PauliRegister P K) (PauliRegister P K) ℂ)
    (hB : ∀ W f, (B W f)ᵀ = B W f) (hc : ∀ k l, B .X (fun h => ch tr h k) * B .Z (fun h => ch tr h l) =
      ch tr k l • (B .Z (fun h => ch tr h l) * B .X (fun h => ch tr h k))) (w : PauliSpace P K) :
    ∃ T : PauliType → Hm P K, (∀ t f, (T t f)ᵀ = T t f) ∧
      (∀ t W, t ∈ ({.point W, .aline W, .dline W, .pauli W, .pairW W} : Finset PauliType) →
        T t = (tL.comp (B W)).comp (cm (ans enc tr (t, w)))) ∧
      (∀ W, Good enc tr (.pairW W, w) (.pair, w) (T (.pairW W)) (T .pair)) ∧
      (∀ i k, Good enc tr (.constraint i, w) (.variable (magicVariable i k), w) (T (.constraint i)) (T (.variable (magicVariable i k)))) ∧
      (∀ W p, pauliPointBlock W p = pauliPointBlock W w →
        Good enc tr (.variable (match W with | .X => 0 | .Z => 4), w) (.point W, p) (T (.variable (match W with | .X => 0 | .Z => 4)))
          ((tL.comp (B W)).comp (cm (ans enc tr (.point W, p))))) ∧
      Good enc tr (.pair, w) (.pair, w) (T .pair) (T .pair) ∧
      (∀ i, Good enc tr (.constraint i, w) (.constraint i, w) (T (.constraint i)) (T (.constraint i))) ∧
      ∀ j, Good enc tr (.variable j, w) (.variable j, w) (T (.variable j)) (T (.variable j)) := by
  let E W := (tL (J := PauliRegister P K)).comp (B W)
  have hE W f : (E W f)ᵀ = E W f := by
    change ((B W f) ⊗ₖ 1)ᵀ = _ ⊗ₖ 1
    rw [← kroneckerMap_transpose, hB, transpose_one]; rfl
  let r W : (ZMod 2 → ℂ) →⋆ₐ[ℂ] HO P K := (E W).comp (cm fun h => tr (h ⬝ᵥ smp W w))
  have hr W f : r W f = ((f 0 + f 1) / 2) • 1 + ((f 0 - f 1) / 2) • E W (fun h => ch tr h (smp W w)) := by
    change E W (f ∘ _) = _
    rw [sgn_expand, map_add, map_smul, map_smul, map_one]; rfl
  have hcg : ch tr (smp .X w) (smp .Z w) = pauliPhaseSign (pauliGamma tr w) := rfl
  by_cases hg : pauliGamma tr w = 0
  · have hxz : Commute (E .X fun h => ch tr h (smp .X w)) (E .Z fun h => ch tr h (smp .Z w)) := by
      change tL _ * tL _ = tL _ * tL _
      rw [← map_mul, ← map_mul]; congr 1; refine (hc _ _).trans ?_
      rw [hcg, hg]; simp [pauliPhaseSign]
    have hcr f g : Commute (r .X f) (r .Z g) := by
      rw [hr, hr]
      exact (((Commute.one_left _).smul_left _).add_left ((((Commute.one_right _).smul_right _).add_right (hxz.smul_right _)).smul_left _))
    obtain ⟨J, h1, h2, h3⟩ := exists_joint (r .X) (r .Z) hcr
    have hJ f : (J f)ᵀ = J f := by
      have hr' W f : (r W f)ᵀ = r W f := hE _ _
      rw [h3]; simp only [transpose_sum, transpose_smul, transpose_mul, hr', (hcr _ _).eq]
    refine ⟨fun t => match t with
      | .pair => J.comp (cm .pairBits) | .constraint _ => J.comp (cm fun _ => .msTriple 0) | .variable _ => J.comp (cm fun _ => .bit 0)
      | t => (E (bas t)).comp (cm (ans enc tr (t, w))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (W|W|W|W|W|_|i|j) f
      all_goals first | exact hE _ _ | exact hJ _
    · intro t W ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro W
      refine ⟨_, J, fun s => .bit (match W with | .X => s.1 | .Z => s.2), .pairBits, ?_, rfl, ?_⟩
      · cases W
        · exact comp_cm h1 PauliAnswer.bit
        · exact comp_cm h2 PauliAnswer.bit
      · cases W <;> simp [pauliWin, validPauliAnswer, dec_eq]
    · exact fun i k => ⟨_, J, _, _, rfl, rfl, by simp [pauliWin, validPauliAnswer, dec_eq, hg]⟩
    · exact fun W p hp => ⟨_, E W, _, _, const_eq _ _ _, rfl, by cases W <;> simp [pauliWin, validPauliAnswer, dec_eq, hg, ans]⟩
    · exact ⟨_, J, _, _, rfl, rfl, by simp [pauliWin, validPauliAnswer, dec_eq]⟩
    · exact fun i => ⟨_, J, _, _, rfl, rfl, by simp [pauliWin, validPauliAnswer, dec_eq]⟩
    · exact fun i => ⟨_, J, _, _, rfl, rfl, by simp [pauliWin, validPauliAnswer, dec_eq]⟩
  · have hg1 : pauliGamma tr w = 1 := by revert hg; generalize pauliGamma tr w = g; revert g; decide
    have hsq W k : B W (fun h => ch tr h k) * B W (fun h => ch tr h k) = 1 := by
      rw [← map_mul, ← map_one (B W)]; congr 1; ext h; exact ch_mul_self _ _
    have hst W k : star (B W fun h => ch tr h k) = B W fun h => ch tr h k := by
      rw [← map_star]; congr 1; ext h; exact ch_conj _ _
    have hxz : (B .X fun h => ch tr h (smp .X w)) * (B .Z fun h => ch tr h (smp .Z w)) =
        -((B .Z fun h => ch tr h (smp .Z w)) * (B .X fun h => ch tr h (smp .X w))) := by
      rw [hc, hcg, hg1]; simp [pauliPhaseSign]
    let a := mo (B .X fun h => ch tr h (smp .X w)) (B .Z fun h => ch tr h (smp .Z w))
    let v j := refl (a j) (mo_star hxz (hst _ _) (hst _ _) j) (mo_mul (hsq _ _) (hsq _ _) hxz j)
    have hv j f : v j f = ((f 0 + f 1) / 2) • 1 + ((f 0 - f 1) / 2) • a j := rfl
    have hvt j f : (v j f)ᵀ = v j f := by
      rw [hv, transpose_add, transpose_smul, transpose_smul, transpose_one, mo_tr hxz (hB _ _) (hB _ _)]
    have hvc i f g : Commute (v (magicVariable i 0) f) (v (magicVariable i 1) g) := by
      rw [hv, hv]
      exact (((Commute.one_left _).smul_left _).add_left ((((Commute.one_right _).smul_right _).add_right ((mo_third hxz i).1.smul_right _)).smul_left _))
    choose J h1 h2 h3 using fun i => exists_joint (v (magicVariable i 0)) (v (magicVariable i 1)) (hvc i)
    have hJ i f : (J i f)ᵀ = J i f := by
      rw [h3]; simp only [transpose_sum, transpose_smul, transpose_mul, hvt, (hvc _ _ _).eq]
    have hs j : v j pauliPhaseSign = a j := by rw [hv]; simp [pauliPhaseSign]
    have hk i k : (J i).comp (cm fun s => (![s.1, s.2, magicParity i + (s.1 + s.2)] : Fin 3 → ZMod 2) k) = v (magicVariable i k) := by
      fin_cases k
      · exact h1 i
      · exact h2 i
      · refine (refl_eq (J i) _ _ _ ?_).symm
        have e1 : J i (fun s => pauliPhaseSign s.1) = a (magicVariable i 0) := (congr($(h1 i) pauliPhaseSign)).trans (hs _)
        have e2 : J i (fun s => pauliPhaseSign s.2) = a (magicVariable i 1) := (congr($(h2 i) pauliPhaseSign)).trans (hs _)
        have e3 : a (magicVariable i 2) = pauliPhaseSign (magicParity i) • (a (magicVariable i 0) * a (magicVariable i 1)) := (mo_third hxz i).2
        refine Eq.trans ?_ e3.symm
        rw [← e1, ← e2, ← map_mul, ← map_smul]; congr 1; ext s; simp [sgn_add]
    have h0 W : (E W).comp (cm fun h => tr (h ⬝ᵥ smp W w)) = v (match W with | .X => 0 | .Z => 4) := by
      cases W <;> exact (refl_eq (E _) _ _ _ rfl).symm
    refine ⟨fun t => match t with
      | .pair => (E .X).comp (cm fun _ => .pairBits 0)
      | .constraint i => (J i).comp (cm fun s => .msTriple ![s.1, s.2, magicParity i + (s.1 + s.2)])
      | .variable j => (v j).comp (cm .bit)
      | t => (E (bas t)).comp (cm (ans enc tr (t, w))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (W|W|W|W|W|_|i|j) f
      all_goals first | exact hE _ _ | exact hJ _ _ | exact hvt _ _
    · intro t W ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact fun W => ⟨_, E W, ans enc tr (.pairW W, w), _, by cases W <;> rfl, const_eq _ _ _, by
        cases W <;> simp [pauliWin, validPauliAnswer, dec_eq, hg, ans]⟩
    · refine fun i k => ⟨_, J i, _, _, rfl, comp_cm (hk i k) PauliAnswer.bit, fun s => ?_⟩
      have h : ∀ a b p : ZMod 2, a + b + (p + (a + b)) = p := by decide
      simp [pauliWin, validPauliAnswer, dec_eq, mv_inj, Fin.sum_univ_three, h]
    · refine fun W p hp => ⟨_, E W, _, _, comp_cm (h0 W) PauliAnswer.bit, rfl, fun h => ?_⟩
      cases W <;> simp [pauliWin, validPauliAnswer, dec_eq, ans, hp, smp, pauliEncoded, mul_comm]
    · exact ⟨_, E .X, _, _, rfl, rfl, by simp [pauliWin, validPauliAnswer, dec_eq]⟩
    · exact fun i => ⟨_, J i, _, _, rfl, rfl, by simp [pauliWin, validPauliAnswer, dec_eq]⟩
    · exact fun j => ⟨_, v j, _, _, rfl, rfl, by simp [pauliWin, validPauliAnswer, dec_eq]⟩

end

noncomputable section
open Matrix
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} {tr : K →+ ZMod 2} {enc : K ≃ Fin P.q}

theorem Good.symm {x y π ρ } (h : Good enc tr x y π ρ) : Good enc tr y x ρ π := by
  obtain ⟨Ω, B, g, g', h1, h2, h3⟩ := h
  exact ⟨Ω, B, g', g, h2, h1, by simp_all⟩

theorem edge_cases {G : PauliType → PauliType → Prop} (hs : ∀ t t', G t t' → G t' t) (h0 : ∀ t, G t t)
    (h1 : ∀ W, G (.aline W) (.point W)) (h2 : ∀ W, G (.dline W) (.point W)) (h3 : ∀ W, G (.pauli W) (.point W))
    (h4 : ∀ W, G (.pairW W) (.point W)) (h5 : ∀ W, G (.pairW W) .pair)
    (h6 : ∀ W, G (.variable (match W with | .X => 0 | .Z => 4)) (.point W))
    (h7 : ∀ i k, G (.constraint i) (.variable (magicVariable i k))) (t t') (h : s(t, t') ∈ pauliEdges) : G t t' := by
  have h6X := h6 .X
  have h6Z := h6 .Z
  simp [pauliEdges, Sym2.eq_iff] at h
  aesop

/-- All honest measurements on edges are good. -/
theorem exists_honest (htr : ∃ r, tr r ≠ 0) [CharP K 2] : ∃ T : PauliQuestion P K → Hm P K, (∀ x f, (T x f)ᵀ = T x f) ∧
    ∀ z t t', s(t, t') ∈ pauliEdges → Good enc tr (t, pauliMap P enc t z) (t', pauliMap P enc t' z)
      (T (t, pauliMap P enc t z)) (T (t', pauliMap P enc t' z)) := by
  obtain ⟨B, hB, hc⟩ := exists_basis (P := P) htr
  choose T h1 h2 h3 h4 h5 h6 h7 h8 using exists_tuple (enc := enc) B hB hc
  refine ⟨fun x => T x.2 x.1, fun x => by grind, fun z => edge_cases (fun _ _ h => h.symm) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rintro (W|W|W|W|W|_|i|j)
    iterate 5 exact ⟨_, tL.comp (B W), _, _, h2 _ _ W (by simp), h2 _ _ W (by simp), by simp [pauliWin, validPauliAnswer, dec_eq, ans]⟩
    · exact h6 _
    · exact h7 _ _
    grind
  · refine fun W => ⟨_, tL.comp (B W), _, _, h2 _ _ W (by simp), h2 _ _ W (by simp), fun h => ?_⟩
    have hd (i : Fin P.m) : #{j | (Pi.single i 1 : Fin P.m → K) j ≠ 0} ≤ P.d := by simpa [Pi.single_apply, filter_eq'] using P.hd
    simp +contextual [pauliWin, validPauliAnswer, dec_eq, ans, lc_eval _ _ (hd _)]
  · refine fun W => ⟨_, tL.comp (B W), _, _, h2 _ _ W (by simp), h2 _ _ W (by simp), fun h => ?_⟩
    have hd (v : Fin P.m → K) : #{j | v j ≠ 0} ≤ P.m * P.d :=
      ((card_filter_le _ _).trans_eq (by simp)).trans (Nat.le_mul_of_pos_right _ P.hd)
    simp +contextual [pauliWin, validPauliAnswer, dec_eq, ans, lc_eval _ _ (hd _)]
  · refine fun W => ⟨_, tL.comp (B W), _, _, h2 _ _ W (by simp), h2 _ _ W (by simp), fun h => ?_⟩
    simp [pauliWin, validPauliAnswer, dec_eq, ans]
  · refine fun W => ⟨_, tL.comp (B W), _, _, h2 _ _ W (by simp), h2 _ _ W (by simp), fun h => ?_⟩
    cases W <;> simp [pauliWin, validPauliAnswer, dec_eq, ans, smp, pauliEncoded, pauliMap, pauliEmbedLowDegree, pauliPointBlock,
      lowDegreeMap, pauliLowDegreeSpace, mul_comm]
  · exact fun W => h3 _ W
  · intro W
    dsimp only
    rw [h2 _ (.point W) W (by simp)]
    exact h5 _ W _ (by cases W <;> rfl)
  · exact fun i k => h4 _ i k

end

noncomputable section
open Matrix

section
variable {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]

/-- A star homomorphism on answers gives a projective measurement. -/
def toPOVM (π : (A → ℂ) →⋆ₐ[ℂ] Matrix V V ℂ) : POVM A V where
  effect a := π (Pi.single a 1)
  pos a := by
    have : π (Pi.single a 1) = (π (Pi.single a 1))ᴴ * π (Pi.single a 1) := by
      rw [← star_eq_conjTranspose, ← map_star, ← map_mul]; congr 1; ext i <;> simp [Pi.single_apply]
    grind [posSemidef_conjTranspose_mul_self]
  sum_eq_one := by simpa using hom_sum π 1

theorem toPOVM_proj (π : (A → ℂ) →⋆ₐ[ℂ] Matrix V V ℂ) : (toPOVM π).IsProjective := fun a => by
  refine ⟨?_, ?_⟩
  · change π _ * π _ = _
    rw [← map_mul]; congr 1; ext i <;> simp [Pi.single_apply]
  · change star (π _) = π _
    grind [map_star, Pi.single_star, star_one]

/-- Symmetric operators act in the same way on both halves of the maximally entangled state. -/
theorem epr_mirror (c ) (M : Matrix V V ℂ) (h : Mᵀ = M) :
    (kronecker M 1).mulVec (fun p  => if p.1 = p.2 then c else 0) = (kronecker 1 M).mulVec fun p => if p.1 = p.2 then c else 0 := by
  ext ⟨i, j⟩
  have := congrFun (congrFun h i) j
  simp_all [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
end

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {P : PauliParams} {tr : K →+ ZMod 2} (enc : K ≃ Fin P.q)

theorem complete (htr : ∃ r, tr r ≠ 0) [CharP K 2] :
    ∃ S : SymmetricPauliStrategy P K, S.IsPauliSPCC P enc ∧ S.toStrategy.value (pauliGame P enc tr) = 1 := by
  obtain ⟨T, hT, hG⟩ := exists_honest (enc := enc) htr
  let ψ : EuclideanSpace ℂ ((PauliRegister P K × PauliRegister P K) × (PauliRegister P K × PauliRegister P K)) := normalizedEPRState _
  have hψ : ‖ψ‖ = 1 := by
    have h0 : (0 : ℝ) < Fintype.card (PauliRegister P K × PauliRegister P K) := by exact_mod_cast Fintype.card_pos
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have h1 (i j : PauliRegister P K × PauliRegister P K) : ‖ψ (i, j)‖ ^ 2 = if i = j then (Fintype.card (PauliRegister P K × PauliRegister P K) : ℝ)⁻¹ else 0 := by
      change ‖(if i = j then ((√(Fintype.card (PauliRegister P K × PauliRegister P K) : ℝ) : ℝ) : ℂ)⁻¹ else 0 : ℂ)‖ ^ 2 = _
      split_ifs
      · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt h0.le]
      · simp
    simp only [h1, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_inv_cancel₀ h0.ne', one_pow]
  let S : SymmetricPauliStrategy P K :=
    { ι := _, ψ := ψ, ψ_norm := hψ, ψ_swap := by simp [reindexState, ψ, normalizedEPRState, eq_comm], meas := fun x => toPOVM (T x) }
  have hk x y a b : kv (T x (Pi.single a 1)) (T y (Pi.single b 1)) ψ = kL (T x (Pi.single a 1) * T y (Pi.single b 1)) ψ := by
    have h1 : kR (T y (Pi.single b 1)) ψ = kL (T y (Pi.single b 1)) ψ := congrArg (WithLp.toLp 2) (epr_mirror _ _ (hT y _)).symm
    have h2 := kv_kv (T x (Pi.single a 1)) (1 : Matrix (PauliRegister P K × PauliRegister P K) (PauliRegister P K × PauliRegister P K) ℂ)
      (1 : Matrix (PauliRegister P K × PauliRegister P K) _ ℂ) (T y (Pi.single b 1)) ψ
    rw [Matrix.mul_one, Matrix.one_mul] at h2
    exact (h2.symm.trans (congrArg (kv _ 1) h1)).trans (by rw [kL, kv_kv, Matrix.one_mul])
  have hw z t t' (h : s(t, t') ∈ pauliEdges) : ∑ a, ∑ b, (if pauliWin P enc tr (t, pauliMap P enc t z) (t', pauliMap P enc t' z) a b then
      S.toStrategy.outcomeWeight (t, pauliMap P enc t z) (t', pauliMap P enc t' z) a b else 0) = 1 := by
    obtain ⟨Ω, B, g, g', h1, h2, h3⟩ := hG z t t' h
    let π := T (t, pauliMap P enc t z)
    let ρ := T (t', pauliMap P enc t' z)
    calc _ = ∑ a, ∑ b, (inner ℂ ψ (kvl 1 ψ (π (Pi.single a 1) * ρ (Pi.single b 1)))).re := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          have h4 : S.toStrategy.outcomeWeight (t, pauliMap P enc t z) (t', pauliMap P enc t' z) a b = _ :=
            congrArg (fun v => (inner ℂ ψ v).re) (hk _ _ a b)
          rw [h4]
          split_ifs with hw
          · rfl
          · have h0 : π (Pi.single a 1) * ρ (Pi.single b 1) = 0 := by
              change T _ _ * T _ _ = 0
              rw [h1, h2]; change B _ * B _ = 0
              rw [← map_mul, ← map_zero B]; congr 1; ext w
              have := (h3 w).1
              by_cases ha : g w = a <;> by_cases hb : g' w = b <;> simp_all [cm_apply, Pi.single_apply]
            rw [h0]; simp
      _ = 1 := by
          simp only [← Complex.re_sum, ← inner_sum, ← map_sum, ← mul_sum, ← sum_mul]
          rw [show ∑ a : PauliAnswer P K, Pi.single a 1 = (1 : PauliAnswer P K → ℂ) from univ_sum_single 1, map_one, map_one, Matrix.one_mul]
          rw [show kvl (1 : Matrix (PauliRegister P K × PauliRegister P K) _ ℂ) ψ (1 : Matrix (PauliRegister P K × PauliRegister P K) _ ℂ) = ψ by simp [kvl, kv]]
          exact (inner_self_eq_norm_sq (𝕜 := ℂ) ψ).trans (by rw [hψ, one_pow])
  refine ⟨S, ⟨fun x => toPOVM_proj _, fun x a => epr_mirror _ _ (hT x _), fun x y hxy a b => ?_⟩, ?_⟩
  · obtain ⟨⟨⟨⟨t, t'⟩, he⟩, z⟩, -, hs⟩ := (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 hxy.ne')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    obtain ⟨Ω, B, g, g', h1, h2, -⟩ := hG z t t' he
    change T _ _ * T _ _ = T _ _ * T _ _
    rw [h1, h2]
    change B _ * B _ = B _ * B _
    rw [← map_mul, ← map_mul, mul_comm]
  · refine (expect_map (α := PauliEdge × PauliSpace P K) _ fun xy : PauliQuestion P K × PauliQuestion P K =>
      ∑ a, ∑ b, if pauliWin P enc tr xy.1 xy.2 a b then S.toStrategy.outcomeWeight xy.1 xy.2 a b else 0).trans ?_
    rw [expect_congr rfl fun s _ => hw s.2 _ _ s.1.2, Fintype.expect_const]

theorem field_complete (F ) : ∃ S : SymmetricPauliStrategy P F.K,
    S.IsPauliSPCC P (binaryRepresentation F) ∧ S.toStrategy.value (pauliGame P (binaryRepresentation F) (fixedBinTrace F)) = 1 := by
  obtain ⟨_, htr⟩ := field_facts P F
  have := complete (binaryRepresentation F) htr
  assumption

/-- Compact form of paper `lem:pauli-completeness`. -/
theorem exists_spcc_value_one (P ) :
    ∃ S : SymmetricPauliStrategy P
        (MIPStarRE.QPBT.fixedFieldModel P.q P.is_admissible_size).K,
      S.IsPauliSPCC P
          (MIPStarRE.QPBT.binaryRepresentation
            (MIPStarRE.QPBT.fixedFieldModel P.q P.is_admissible_size)) ∧
      S.toStrategy.value
          (pauliGame P
            (MIPStarRE.QPBT.binaryRepresentation
              (MIPStarRE.QPBT.fixedFieldModel P.q P.is_admissible_size))
            (MIPStarRE.QPBT.fixedBinTrace
              (MIPStarRE.QPBT.fixedFieldModel P.q P.is_admissible_size))) = 1 :=
  field_complete _

end

end MIPStarRE.QPBT.Palomar
