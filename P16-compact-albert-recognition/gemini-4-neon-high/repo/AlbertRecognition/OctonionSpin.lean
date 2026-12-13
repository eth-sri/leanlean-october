module

public import AlbertRecognition.Reference

@[expose] public section
namespace AlbertRecognition.FixedFrame
noncomputable section

open Glennie
open scoped Quaternion

def qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
def qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
def qk : Quaternion ℝ := ⟨0, 0, 0, 1⟩

@[simp] private theorem star_qi : star qi = -qi := by ext <;> simp [qi]
@[simp] private theorem star_qj : star qj = -qj := by ext <;> simp [qj]
@[simp] private theorem star_qk : star qk = -qk := by ext <;> simp [qk]
@[simp] private theorem qi_mul_qj : qi * qj = qk := by ext <;> norm_num [qi, qj, qk]
@[simp] private theorem qj_mul_qi : qj * qi = -qk := by ext <;> norm_num [qi, qj, qk]

def octBasis : Fin 8 → Octonion :=
  ![octScalar 1, (qi, 0), (qj, 0), (qk, 0), (0, 1), (0, qi), (0, qj), (0, qk)]

@[simp] theorem octBasis_zero : octBasis 0 = octScalar 1 := rfl

theorem octBasis_conj_imag (t : Fin 8) (ht : t ≠ 0) : octConj (octBasis t) = -octBasis t := by
  fin_cases t <;> simp_all [octBasis, octConj]

theorem oct_decompose (x : Octonion) :
    x = x.1.re • octBasis 0 + x.1.imI • octBasis 1 + x.1.imJ • octBasis 2 + x.1.imK • octBasis 3 +
      x.2.re • octBasis 4 + x.2.imI • octBasis 5 + x.2.imJ • octBasis 6 + x.2.imK • octBasis 7 := by
  apply Prod.ext <;> apply Quaternion.ext <;> simp [octBasis, octScalar, qi, qj, qk, smul_eq_mul]

theorem oct_domain_linear_ext {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (f g : Octonion →ₗ[ℝ] M) (h : ∀ t : Fin 8, f (octBasis t) = g (octBasis t)) : f = g :=
  LinearMap.ext fun z => by rw [oct_decompose z]; simp only [map_add, map_smul, h]

private def octLeft (a : Octonion) : Module.End ℝ Octonion :=
  { toFun := octMul a, map_add' := octMul_add_right a, map_smul' := fun r x => octMul_smul_right r a x }

private def octConjLinear : Module.End ℝ Octonion :=
  { toFun := octConj, map_add' := octConj_add, map_smul' := octConj_smul }

@[simp] theorem octMul_zero_left (a : Octonion) : octMul 0 a = 0 := by simp [octMul]
@[simp] theorem octMul_zero_right (a : Octonion) : octMul a 0 = 0 := by simp [octMul]

private theorem quat_right_k_neg_zero (p : Quaternion ℝ) (hp : -(p * qk) = p * qk) : p = 0 := by
  have h1 := congrArg QuaternionAlgebra.re hp; have h2 := congrArg QuaternionAlgebra.imI hp
  have h3 := congrArg QuaternionAlgebra.imJ hp; have h4 := congrArg QuaternionAlgebra.imK hp
  simp [qk] at h1 h2 h3 h4
  ext <;> simp <;> linarith

private theorem oct_right_commutant_scalar (P : Module.End ℝ Octonion)
    (hP : ∀ t : Fin 8, ∀ x : Octonion, P (octMul x (octBasis t)) = octMul (P x) (octBasis t)) :
    ∃ b : ℝ, P = b • LinearMap.id := by
  have hall (x a : Octonion) : P (octMul x a) = octMul (P x) a :=
    LinearMap.congr_fun (oct_domain_linear_ext (P.comp (octLeft x)) (octLeft (P x)) fun t => hP t x) a
  rcases h1 : P (octScalar 1) with ⟨p, q⟩
  have hx (x : Octonion) : P x = octMul (p, q) x := by simpa [h1] using hall (octScalar 1) x
  have hn (x a : Octonion) : octMul (p, q) (octMul x a) = octMul (octMul (p, q) x) a := by
    rw [← hx, hall, hx]
  have hq0 : q = 0 := quat_right_k_neg_zero q (by simpa [octMul, mul_assoc] using congrArg Prod.snd (hn (qi, 0) (qj, 0)))
  have hi : qi * p = p * qi := by simpa [octMul, neg_mul, mul_neg] using congrArg (Neg.neg ∘ Prod.snd) (hn (0, 1) (qi, 0))
  have hj : qj * p = p * qj := by simpa [octMul, neg_mul, mul_neg] using congrArg (Neg.neg ∘ Prod.snd) (hn (0, 1) (qj, 0))
  have hiJ := congrArg QuaternionAlgebra.imJ hi; have hiK := congrArg QuaternionAlgebra.imK hi
  have hjK := congrArg QuaternionAlgebra.imK hj
  simp [qi, qj] at hiJ hiK hjK
  have hp : (p, q) = octScalar p.re := Prod.ext (by ext <;> simp [octScalar] <;> linarith) hq0
  exact ⟨p.re, LinearMap.ext fun x => by simpa [hp] using hx x⟩

private theorem oct_imaginary_right_anticommutant_zero (Q : Module.End ℝ Octonion)
    (hQ : ∀ t : Fin 8, t ≠ 0 → ∀ x : Octonion, Q (octMul x (octBasis t)) = -octMul (Q x) (octBasis t)) :
    Q = 0 := by
  have hall (x a : Octonion) : Q (octMul x a) = octMul (Q x) (octConj a) :=
    LinearMap.congr_fun (oct_domain_linear_ext (Q.comp (octLeft x)) ((octLeft (Q x)).comp octConjLinear) fun t => by
      by_cases ht : t = 0
      · subst t; change Q (octMul x (octScalar 1)) = octMul (Q x) (octConj (octScalar 1)); simp
      · change Q (octMul x (octBasis t)) = octMul (Q x) (octConj (octBasis t))
        rw [octBasis_conj_imag t ht, hQ t ht x]; exact (map_neg (octLeft (Q x)) _).symm) a
  rcases h1 : Q (octScalar 1) with ⟨p, q⟩
  have hx (x : Octonion) : Q x = octMul (p, q) (octConj x) := by simpa [h1] using hall (octScalar 1) x
  have hd (a x : Octonion) : octMul (p, q) (octMul a x) = octMul (octMul (p, q) x) a := by
    have h := hall (octConj x) (octConj a)
    rw [hx, hx] at h; simpa only [octConj_mul, octConj_conj] using h
  have hp0 : p = 0 := quat_right_k_neg_zero p (by simpa [octMul, mul_assoc] using (congrArg Prod.fst (hd (qi, 0) (qj, 0))).symm)
  have hi : qi * q = -(q * qi) := by simpa [octMul, neg_mul, mul_neg] using congrArg (Neg.neg ∘ Prod.fst) (hd (0, 1) (qi, 0))
  have hj : qj * q = -(q * qj) := by simpa [octMul, neg_mul, mul_neg] using congrArg (Neg.neg ∘ Prod.fst) (hd (0, 1) (qj, 0))
  have hk : qk * q = -(q * qk) := by simpa [octMul, neg_mul, mul_neg] using congrArg (Neg.neg ∘ Prod.fst) (hd (0, 1) (qk, 0))
  have h1 := congrArg QuaternionAlgebra.re hi; have h2 := congrArg QuaternionAlgebra.imI hi
  have h3 := congrArg QuaternionAlgebra.re hj; have h4 := congrArg QuaternionAlgebra.re hk
  simp [qi, qj, qk] at h1 h2 h3 h4
  have hq0 : q = 0 := by ext <;> simp <;> linarith
  exact LinearMap.ext fun x => by change Q x = 0; rw [hx, hp0, hq0]; exact octMul_zero_left _

def spinJ (a : Octonion) : Module.End ℝ Spin where
  toFun x := (-octMul x.2 (octConj a), octMul x.1 a)
  map_add' x y := Prod.ext (by change -octMul (x.2 + y.2) (octConj a) = -octMul x.2 (octConj a) + -octMul y.2 (octConj a); rw [octMul_add_left, neg_add])
    (octMul_add_left x.1 y.1 a)
  map_smul' r x := Prod.ext (by simp [octMul_smul_left, smul_neg]) (by simp [octMul_smul_left])

@[simp] theorem spinJ_apply (a u v : Octonion) : spinJ a (u, v) = (-octMul v (octConj a), octMul u a) := rfl

theorem spinJ_imag_apply (a : Octonion) (ha : octConj a = -a) (u v : Octonion) :
    spinJ a (u, v) = (octMul v a, octMul u a) :=
  Prod.ext (by change -octMul v (octConj a) = _; rw [ha]; change -(octLeft v) (-a) = _; rw [map_neg, neg_neg]; rfl) rfl

theorem spin_commutant_scalar (F : Module.End ℝ Spin)
    (hF : ∀ t : Fin 8, F.comp (spinJ (octBasis t)) = (spinJ (octBasis t)).comp F) :
    ∃ b : ℝ, F = b • LinearMap.id := by
  let P : Module.End ℝ Octonion := (LinearMap.fst ℝ Octonion Octonion).comp (F.comp (LinearMap.inl ℝ Octonion Octonion))
  let Q : Module.End ℝ Octonion := (LinearMap.fst ℝ Octonion Octonion).comp (F.comp (LinearMap.inr ℝ Octonion Octonion))
  have hf (u v : Octonion) : F (u, v) = (P u + Q v, -Q u + P v) := by
    have h0 := LinearMap.congr_fun (hF 0) (u, 0)
    have h1 : (F (0, u)).1 = -(F (u, 0)).2 := by simpa [spinJ] using congrArg Prod.fst h0
    have h1' : (F (u, 0)).2 = -Q u := by simpa [Q] using congrArg Neg.neg h1.symm
    have h0v := LinearMap.congr_fun (hF 0) (v, 0)
    have h2v : (F (0, v)).2 = (F (v, 0)).1 := by simpa [spinJ] using congrArg Prod.snd h0v
    have hsp : (u, v) = (u, 0) + (0, v) := by simp
    rw [hsp, map_add]
    exact Prod.ext rfl (by change (F (u, 0)).2 + (F (0, v)).2 = -Q u + P v; rw [h2v, h1']; rfl)
  have himag (t : Fin 8) (ht : t ≠ 0) (x : Octonion) :
      Q (octMul x (octBasis t)) = -octMul (Q x) (octBasis t) ∧
      P (octMul x (octBasis t)) = octMul (P x) (octBasis t) := by
    have h := LinearMap.congr_fun (hF t) (x, 0)
    change F (spinJ (octBasis t) (x, 0)) = spinJ (octBasis t) (F (x, 0)) at h
    rw [spinJ_imag_apply _ (octBasis_conj_imag t ht), hf, hf] at h
    simp only [octMul_zero_left, map_zero, zero_add, add_zero, neg_zero] at h
    rw [spinJ_imag_apply _ (octBasis_conj_imag t ht)] at h
    have hh : Q (octMul x (octBasis t)) = octMul (-Q x) (octBasis t) := congrArg Prod.fst h
    rw [← neg_one_smul ℝ (Q x), octMul_smul_left, neg_one_smul] at hh
    exact ⟨hh, congrArg Prod.snd h⟩
  obtain ⟨b, hb⟩ := oct_right_commutant_scalar P fun t x => by
    by_cases ht : t = 0
    · subst t; simp
    · exact (himag t ht x).2
  have hq : Q = 0 := oct_imaginary_right_anticommutant_zero Q fun t ht x => (himag t ht x).1
  exact ⟨b, LinearMap.ext fun ⟨u, v⟩ => by rw [hf, hb, hq]; simp⟩

end
end AlbertRecognition.FixedFrame
