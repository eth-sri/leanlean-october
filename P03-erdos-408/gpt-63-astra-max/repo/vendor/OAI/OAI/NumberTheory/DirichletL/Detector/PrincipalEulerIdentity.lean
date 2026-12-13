module

public import OAI.NumberTheory.DirichletL.Detector.UnramifiedScalar
public import OAI.NumberTheory.DirichletL.Detector.LocalWeights
public import OAI.NumberTheory.DirichletL.Detector.EulerCoordinates

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler

section
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge ProbePrimePower
variable (p : Eis) (hp : Prime p) [(⟮p⟯ : EisIdeal).IsMaximal]
  (hg : goodLambda ∉ ⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)

def principalMarkedTerm (eta a X W V : ℂ) (e l k m : ℕ) : ℂ :=
  if e+3*l=0 then 0 else
    weightedScalar (Ideal.absNorm ⟮p⟯) eta a
      (primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg) 1)
      (star <| localGamma p hp.ne_zero hg 3) (actualSextic ⟮p⟯ hg <| -1) X W V
      (positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) (e+3*l-1) k <| 6*m) e l k m

include hc in
lemma localGamma_conjugate_three_sq :
    (star <| localGamma p hp.ne_zero hg 3)^2 = actualSextic ⟮p⟯ hg (-1) := by
  have hg3 : localGamma p hp.ne_zero hg 3 ^ 2 = actualSextic ⟮p⟯ hg (-1) :=
    ProbePhase.normalizedTraceGauss_three_sq p hp.ne_zero hg hc
  rw [← star_pow, hg3]
  have hω := actualSextic_neg_one_sq ⟮p⟯ hg
  rcases (sq_eq_one_iff).mp hω with h | h
  · simp [h]
  · simp [h]

include hc in
lemma firstGauss_ne_zero : primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg) 1 ≠ 0 := by
  have hχ : actualSextic ⟮p⟯ hg ≠ 1 := by
    intro h
    have hd := actualSextic_pow_eq_one_iff _ hg hc 1 |>.mp <| by simpa using h
    norm_num at hd
  have he := primeGauss_inverse_pair p hp.ne_zero (actualSextic ⟮p⟯ hg) hχ
  have hω :=
    actualSextic ⟮p⟯ hg |>.apply_ne_zero_iff.mpr isUnit_one.neg
  have hQ : (Ideal.absNorm ⟮p⟯:ℂ) ≠ 0 := by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  intro hz
  rw [hz, zero_mul] at he
  exact mul_ne_zero hω hQ he.symm

omit [⟮p⟯.IsMaximal] in
include hp in
lemma primeNorm_ne_zero : (Ideal.absNorm ⟮p⟯:ℂ) ≠ 0 := by
  exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero

include hc

variable (eta a X W V : ℂ)

omit hc in
@[simp] theorem markedTerm_zero_index (k m : ℕ) :
    principalMarkedTerm p hp hg eta a X W V 0 0 k m = 0 := rfl

omit hc in
lemma markedTerm_higher_outer (e l k m : ℕ) :
    principalMarkedTerm p hp hg eta a X W V e l (k+2) m = 0 := by
  unfold principalMarkedTerm
  split_ifs
  · rfl
  · rw [positiveScalar_kge_two p hp, weightedScalar_zero]

lemma markedTerm_odd (e r k m : ℕ) (he : e ≤ 1) :
    principalMarkedTerm p hp hg eta a X W V e (2*r+1) k m = 0 := by
  unfold principalMarkedTerm
  rw [ite_eq_right <| by omega]
  rw [show e+3*(2*r+1)-1 = 6*r+(e+2) by omega, unramified_odd_zero p hp hg hc r m k (e+2) <| by omega, weightedScalar_zero]

lemma markedTerm_squarefree_boundary (r : ℕ) :
    principalMarkedTerm p hp hg eta a X W V 1 (2*r) 0 r =
      evenRatio (Ideal.absNorm ⟮p⟯) a X V ^ r * (-eta*X) := by
  unfold principalMarkedTerm
  rw [ite_eq_right <| by omega, show 1+3*(2*r)-1=6*r by omega,
    unramified_squarefree_kzero p hp hg hc, ite_eq_left rfl]
  exact weighted_squarefree_boundary _ _ _ _ _ _ _ _ _ (primeNorm_ne_zero p hp)
    (firstGauss_ne_zero p hp hg hc) (localGamma_conjugate_three_sq p hp hg hc)
    (actualSextic_neg_one_sq _ hg) r

lemma markedTerm_squarefree_boundary_off (r m : ℕ) (hm : m ≠ r) :
    principalMarkedTerm p hp hg eta a X W V 1 (2*r) 0 m = 0 := by
  unfold principalMarkedTerm
  rw [ite_eq_right <| by omega, show 1+3*(2*r)-1=6*r by omega,
    unramified_squarefree_kzero p hp hg hc, ite_eq_right hm, weightedScalar_zero]

lemma markedTerm_even_bulk (r d : ℕ) :
    principalMarkedTerm p hp hg eta a X W V 0 (2*r+2) 0 (r+1+d) =
      evenRatio (Ideal.absNorm ⟮p⟯) a X V ^ r *
        (evenRatio (Ideal.absNorm ⟮p⟯) a X V *
          (1-(Ideal.absNorm ⟮p⟯:ℂ)⁻¹)*V^d) := by
  unfold principalMarkedTerm
  rw [ite_eq_right <| by omega, show 0+3*(2*r+2)-1=6*r+5 by omega,
    unramified_even_kzero p hp hg hc, ite_eq_left <| by omega]
  exact weighted_even_bulk _ _ _ _ _ _ _ _ _ (primeNorm_ne_zero p hp)
    (localGamma_conjugate_three_sq p hp hg hc) (actualSextic_neg_one_sq _ hg) r d

lemma markedTerm_even_bulk_off (r m : ℕ) (hm : m < r+1) :
    principalMarkedTerm p hp hg eta a X W V 0 (2*r+2) 0 m = 0 := by
  unfold principalMarkedTerm
  rw [ite_eq_right <| by omega, show 0+3*(2*r+2)-1=6*r+5 by omega,
    unramified_even_kzero p hp hg hc, ite_eq_right <| by omega, weightedScalar_zero]

lemma markedTerm_even_kone (r : ℕ) :
    principalMarkedTerm p hp hg eta a X W V 0 (2*r+2) 1 (r+1) =
      evenRatio (Ideal.absNorm ⟮p⟯) a X V ^ r *
        (W*evenRatio (Ideal.absNorm ⟮p⟯) a X V) := by
  unfold principalMarkedTerm
  rw [ite_eq_right <| by omega, show 0+3*(2*r+2)-1=6*r+5 by omega,
    unramified_even_kone p hp hg hc, ite_eq_left rfl]
  exact weighted_even_kone _ _ _ _ _ _ _ _ _ (primeNorm_ne_zero p hp)
    (localGamma_conjugate_three_sq p hp hg hc) (actualSextic_neg_one_sq _ hg) r

lemma markedTerm_even_kone_off (r m : ℕ) (hm : m ≠ r+1) :
    principalMarkedTerm p hp hg eta a X W V 0 (2*r+2) 1 m = 0 := by
  unfold principalMarkedTerm
  rw [ite_eq_right <| by omega, show 0+3*(2*r+2)-1=6*r+5 by omega,
    unramified_even_kone p hp hg hc, ite_eq_right hm, weightedScalar_zero]

lemma markedTerm_squarefree_bulk (r d : ℕ) :
    principalMarkedTerm p hp hg eta a X W V 1 (2*r) 1 (r+1+d) =
      evenRatio (Ideal.absNorm ⟮p⟯) a X V ^ r *
        (-eta*((Ideal.absNorm ⟮p⟯:ℂ)-1)*X*W*V^(d+1)) := by
  unfold principalMarkedTerm
  rw [ite_eq_right <| by omega, show 1+3*(2*r)-1=6*r by omega,
    unramified_squarefree_kone p hp hg hc, ite_eq_left <| by omega]
  exact weighted_squarefree_bulk _ _ _ _ _ _ _ _ _ (primeNorm_ne_zero p hp)
    (firstGauss_ne_zero p hp hg hc) (localGamma_conjugate_three_sq p hp hg hc)
    (actualSextic_neg_one_sq _ hg) r d

lemma markedTerm_squarefree_bulk_off (r m : ℕ) (hm : m < r+1) :
    principalMarkedTerm p hp hg eta a X W V 1 (2*r) 1 m = 0 := by
  unfold principalMarkedTerm
  rw [ite_eq_right <| by omega, show 1+3*(2*r)-1=6*r by omega,
    unramified_squarefree_kone p hp hg hc, ite_eq_right <| by omega, weightedScalar_zero]

end

section
open scoped Classical
open ActualEisensteinCubic ConcretePrimeRowBridge

section
variable (f : ℕ → ℂ)

lemma hasSum_geometric_tail (a : ℕ) (B V : ℂ) (hV : ‖V‖<1)
    (hz : ∀ m, m<a → f m=0) (hf : ∀ n, f (n+a)=B*V^n) :
    HasSum f <| B/(1-V) := by
  have ht : HasSum (fun n => f <| n+a) <| B/(1-V) := by
    simpa only [hf, div_eq_mul_inv] using hasSum_geometric_of_norm_lt_one hV |>.mul_left B
  simpa only [Finset.sum_eq_zero fun i hi => hz i <| Finset.mem_range.mp hi, zero_add] using ht.sum_range_add

lemma tsum_two_of_rest_zero (hf : ∀ k, f (k+2)=0) :
    (∑' k, f k) = f 0+f 1 := by
  rw [tsum_eq_sum (s := {0,1})]
  · simp
  · intro k hk
    have hk2 : 2 ≤ k := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hk2
    simpa only [Nat.add_comm] using hf k

end
variable (p : Eis) (hp : Prime p) [(⟮p⟯ : EisIdeal).IsMaximal]
  (hg : goodLambda ∉ ⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)

def principalInner (eta a X W V : ℂ) (e l : ℕ) : ℂ :=
  ∑' k : ℕ, ∑' m : ℕ, principalMarkedTerm p hp hg eta a X W V e l k m

include hc

variable (eta a X W V : ℂ)

lemma squarefree_boundary_hasSum (r : ℕ) :
    HasSum (principalMarkedTerm p hp hg eta a X W V 1 (2*r) 0)
      <| evenRatio (Ideal.absNorm ⟮p⟯) a X V ^ r * (-eta*X) := by
  apply hasSum_ite_eq r _ |>.congr
  intro s
  apply Finset.sum_congr rfl
  intro m hmS
  dsimp only
  by_cases hm : m=r
  · subst m
    rw [ite_eq_left rfl, markedTerm_squarefree_boundary p hp hg hc]
  · rw [ite_eq_right hm, markedTerm_squarefree_boundary_off p hp hg hc _ _ _ _ _ _ _ hm]

lemma even_kone_hasSum (r : ℕ) :
    HasSum (principalMarkedTerm p hp hg eta a X W V 0 (2*r+2) 1)
      <| evenRatio (Ideal.absNorm ⟮p⟯) a X V ^ r *
        (W*evenRatio (Ideal.absNorm ⟮p⟯) a X V) := by
  apply hasSum_ite_eq (r+1) _ |>.congr
  intro s
  apply Finset.sum_congr rfl
  intro m hmS
  dsimp only
  by_cases hm : m=r+1
  · subst m
    rw [ite_eq_left rfl, markedTerm_even_kone p hp hg hc]
  · rw [ite_eq_right hm, markedTerm_even_kone_off p hp hg hc _ _ _ _ _ _ _ hm]

section
variable (hV : ‖V‖<1) (r : ℕ)
include hV

lemma even_bulk_hasSum :
    HasSum (principalMarkedTerm p hp hg eta a X W V 0 (2*r+2) 0)
      <| evenRatio (Ideal.absNorm ⟮p⟯) a X V ^ r *
        (evenRatio (Ideal.absNorm ⟮p⟯) a X V *
          (1-(Ideal.absNorm ⟮p⟯:ℂ)⁻¹)) / (1-V) := by
  apply hasSum_geometric_tail _ (r+1) _ V hV
  · apply markedTerm_even_bulk_off <;> assumption
  · intro n
    rw [Nat.add_comm n <| r+1, markedTerm_even_bulk p hp hg hc]
    ring

lemma squarefree_bulk_hasSum :
    HasSum (principalMarkedTerm p hp hg eta a X W V 1 (2*r) 1)
      <| evenRatio (Ideal.absNorm ⟮p⟯) a X V ^ r *
        (-eta*((Ideal.absNorm ⟮p⟯:ℂ)-1)*X*W*V) / (1-V) := by
  apply hasSum_geometric_tail _ (r+1) _ V hV
  · apply markedTerm_squarefree_bulk_off <;> assumption
  · intro n
    rw [Nat.add_comm n <| r+1, markedTerm_squarefree_bulk p hp hg hc, pow_succ]
    ring

end

omit hc in
lemma principalInner_two (e l : ℕ) :
    principalInner p hp hg eta a X W V e l =
      (∑' m, principalMarkedTerm p hp hg eta a X W V e l 0 m) +
      (∑' m, principalMarkedTerm p hp hg eta a X W V e l 1 m) := by
  apply tsum_two_of_rest_zero
  intro k
  simp only [markedTerm_higher_outer p hp hg, tsum_zero]

section
variable (hV : ‖V‖<1) (r : ℕ)
include hV

lemma principalInner_squarefree :
    principalInner p hp hg eta a X W V 1 (2*r) =
      evenRatio (Ideal.absNorm ⟮p⟯) a X V ^ r *
        (-eta*X - eta*((Ideal.absNorm ⟮p⟯:ℂ)-1)*X*W*V/(1-V)) := by
  rw [principalInner_two p hp hg, squarefree_boundary_hasSum p hp hg hc _ _ _ _ _ r |>.tsum_eq,
    squarefree_bulk_hasSum p hp hg hc _ _ _ _ _ hV r |>.tsum_eq]
  ring

lemma principalInner_even :
    principalInner p hp hg eta a X W V 0 (2*r+2) =
      evenRatio (Ideal.absNorm ⟮p⟯) a X V ^ r *
        (evenRatio (Ideal.absNorm ⟮p⟯) a X V *
          (1-(Ideal.absNorm ⟮p⟯:ℂ)⁻¹)/(1-V) +
          W*evenRatio (Ideal.absNorm ⟮p⟯) a X V) := by
  rw [principalInner_two p hp hg, even_bulk_hasSum p hp hg hc _ _ _ _ _ hV r |>.tsum_eq,
    even_kone_hasSum p hp hg hc _ _ _ _ _ r |>.tsum_eq]
  ring

end

lemma principalInner_odd (e r : ℕ) (he : e≤1) :
    principalInner p hp hg eta a X W V e (2*r+1) = 0 := by
  simp only [principalInner, markedTerm_odd p hp hg hc _ _ _ _ _ e r _ _ he, tsum_zero]

omit hc in
@[simp] lemma principalInner_zero :
    principalInner p hp hg eta a X W V 0 0 = 0 := by
  simp only [principalInner, markedTerm_zero_index p hp hg, tsum_zero]

section
variable (hV : ‖V‖<1) (hR : ‖evenRatio (Ideal.absNorm ⟮p⟯) a X V‖<1)
include hV hR

lemma principalInner_squarefree_hasSum :
    HasSum (principalInner p hp hg eta a X W V 1)
      <| (-eta*X-eta*((Ideal.absNorm ⟮p⟯:ℂ)-1)*X*W*V/(1-V)) /
        (1-evenRatio (Ideal.absNorm ⟮p⟯) a X V) := by
  let B := -eta*X-eta*((Ideal.absNorm ⟮p⟯:ℂ)-1)*X*W*V/(1-V)
  have he : HasSum (fun r => principalInner p hp hg eta a X W V 1 <| 2*r)
      <| (1-evenRatio (Ideal.absNorm ⟮p⟯) a X V)⁻¹ * B := by
    simpa only [principalInner_squarefree p hp hg hc eta a X W V hV, B] using
      hasSum_geometric_of_norm_lt_one hR |>.mul_right B
  convert he.even_add_odd <| by
    simp only [principalInner_odd p hp hg hc eta a X W V 1 _ <| by omega]
    exact hasSum_zero using 1
  ring

lemma principalInner_even_hasSum :
    HasSum (principalInner p hp hg eta a X W V 0)
      <| (evenRatio (Ideal.absNorm ⟮p⟯) a X V *
          (1-(Ideal.absNorm ⟮p⟯:ℂ)⁻¹)/(1-V) +
          W*evenRatio (Ideal.absNorm ⟮p⟯) a X V) /
        (1-evenRatio (Ideal.absNorm ⟮p⟯) a X V) := by
  let B := evenRatio (Ideal.absNorm ⟮p⟯) a X V *
          (1-(Ideal.absNorm ⟮p⟯:ℂ)⁻¹)/(1-V) +
          W*evenRatio (Ideal.absNorm ⟮p⟯) a X V
  have he : HasSum (fun r => principalInner p hp hg eta a X W V 0 <| 2*r)
      <| B/(1-evenRatio (Ideal.absNorm ⟮p⟯) a X V) := by
    apply hasSum_geometric_tail _ 1 B _ hR
    · simp
    · intro r
      rw [show 2*(r+1)=2*r+2 by ring, principalInner_even p hp hg hc _ _ _ _ _ hV]
      ring
  have ho : HasSum (fun r => principalInner p hp hg eta a X W V 0 <| 2*r+1) 0 := by
    simp only [principalInner_odd p hp hg hc eta a X W V 0 _ <| by omega]
    exact hasSum_zero
  simpa only [add_zero, B] using he.even_add_odd ho

end

def principalMarkedSeries : ℂ :=
  ∑ e : Fin 2, ∑' l : ℕ, principalInner p hp hg eta a X W V e.val l

theorem principalMarkedSeries_eq (hV : ‖V‖<1)
    (hR : ‖evenRatio (Ideal.absNorm ⟮p⟯) a X V‖<1) :
    principalMarkedSeries p hp hg eta a X W V =
      markedFactor (evenRatio (Ideal.absNorm ⟮p⟯) a X V) V
        (Ideal.absNorm ⟮p⟯:ℂ)⁻¹
        (eta*((Ideal.absNorm ⟮p⟯:ℂ)-1)*X*W)
        (-eta*X+W*evenRatio (Ideal.absNorm ⟮p⟯) a X V) 1 := by
  unfold principalMarkedSeries
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  rw [principalInner_even_hasSum p hp hg hc eta a X W V hV hR |>.tsum_eq,
    principalInner_squarefree_hasSum p hp hg hc eta a X W V hV hR |>.tsum_eq]
  unfold markedFactor
  ring

end
open scoped Classical
open ActualEisensteinCubic ConcretePrimeRowBridge

section
variable (Q : ℝ) (hQ : 0<Q)
include hQ

lemma evenRatio_eq_coordR (a x z : ℂ) :
    evenRatio Q a ((Q:ℂ)^(-x)) (coordV Q z) = coordR Q (a^2) x z := by
  have hn : (Q:ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  unfold evenRatio coordR coordV
  calc
    _ = a^2 * ((Q:ℂ)^4 * ((Q:ℂ)^(-x))^6 * (Q:ℂ)^(-6*z)) := by ring
    _ = a^2 * ((Q:ℂ)^(4:ℂ) * (Q:ℂ)^((6:ℂ)*(-x)) * (Q:ℂ)^(-6*z)) := by
      rw [Complex.cpow_ofNat]
      rw [show (Q:ℂ)^((6:ℂ)*(-x)) = ((Q:ℂ)^(-x))^6 by
        simpa using Complex.cpow_nat_mul (Q:ℂ) 6 <| -x]
    _ = a^2 * (Q:ℂ)^((4:ℂ)+6*(-x)+-6*z) := by
      rw [← Complex.cpow_add _ _ hn, ← Complex.cpow_add _ _ hn]
  ring

lemma coordK_eq_geometric (eta x w : ℂ) :
    coordK Q eta x w = eta*((Q:ℂ)-1)*(Q:ℂ)^(-x)*(Q:ℂ)^(-w) := by
  have hn : (Q:ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  unfold coordK
  rw [show -x-w = -x+(-w) by ring, Complex.cpow_add _ _ hn]
  ring

end

lemma one_sub_ne_zero_of_norm_lt_one (a : ℂ) (ha : ‖a‖<1) : 1-a ≠ 0 := by
  intro h
  rw [show a=1 by linear_combination -h, norm_one] at ha
  exact lt_irrefl _ ha

variable (p : Eis) (hp : Prime p) [(⟮p⟯ : EisIdeal).IsMaximal]
  (hg : goodLambda ∉ ⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)

def principalFullSeries (eta a X W V : ℂ) : ℂ :=
  1/(1-V)+W/(1-W)+principalMarkedSeries p hp hg eta a X W V

include hc

theorem principalFullSeries_euler_identity (eta a x w z : ℂ)
    (hV : ‖coordV (Ideal.absNorm ⟮p⟯) z‖<1)
    (hR : ‖coordR (Ideal.absNorm ⟮p⟯) (a^2) x z‖<1)
    (hW : ‖coordW (Ideal.absNorm ⟮p⟯) 1 w‖<1)
    (hD : 1-coordD (Ideal.absNorm ⟮p⟯) eta 1 x ≠ 0) :
    let Q : ℝ := Ideal.absNorm ⟮p⟯
    principalFullSeries p hp hg eta a ((Q:ℂ)^(-x)) ((Q:ℂ)^(-w)) (coordV Q z) =
      (1-coordD Q eta 1 x) / ((1-coordV Q z)*(1-coordW Q 1 w)) *
        unramifiedClosed Q (a^2) eta 1 x w z := by
  dsimp only
  have hQ : 0 < 𝒩 ⟮p⟯ := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  simp only [Complex.ofReal_natCast]
  have hratio := evenRatio_eq_coordR 𝒩 ⟮p⟯ hQ a x z
  simp only [Complex.ofReal_natCast] at hratio
  rw [principalFullSeries, principalMarkedSeries_eq p hp hg hc _ _ _ _ _ hV <| by
    rw [hratio]
    exact hR,
    hratio]
  unfold unramifiedClosed
  dsimp only
  rw [coordK_eq_geometric _ hQ]
  have hv := one_sub_ne_zero_of_norm_lt_one _ hV
  have hw := one_sub_ne_zero_of_norm_lt_one _ hW
  simp only [coordW, coordD, star_one, mul_one, one_mul, Complex.ofReal_natCast] at hD hw ⊢
  unfold ProbeLocal.continuedCorrection
  field_simp [hD, hv, hw]
  ring

omit hc

def actualACube (eta : HeckeFamily.Character) (p : Eis) : ℂ :=
  star (FiniteGaussPhase.angularFactor p)^3 * HeckeFamily.elementCoeff eta p^3

lemma actualACube_sq (eta : HeckeFamily.Character) (p : Eis) :
    actualACube eta p ^ 2 = actualAPhase eta p := by
  unfold actualACube actualAPhase
  ring

end OAI.SevenEighths.ProbeEuler
