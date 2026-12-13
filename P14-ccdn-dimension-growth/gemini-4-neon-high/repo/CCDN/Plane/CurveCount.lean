/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Plane.RationalPlaneAssembly
import CCDN.Algebra.CharZeroOrGT
import CCDN.Algebra.PointSeparation
import CCDN.Algebra.SectionImageRank
import CCDN.Determinant.PlaneSingularities
import CCDN.ForMathlib.MvPolynomial
import CCDN.ForMathlib.MvPolynomialDerivative
import CCDN.Hilbert.FilteredIntersection
import CCDN.Hilbert.PlaneHilbert
import CCDN.Noether.FormalBranchFaithful
import CCDN.Plane.Bezout
import CCDN.Plane.NonabsolutePlaneCount
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

private def planeTangent {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) (j : Fin 2) :
    Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  (pderiv j.rev f) • pderiv j - (pderiv j f) • pderiv j.rev

private lemma powerSeries_quotient_powers_independent {K : Type*} [Field K]
    (g : PowerSeries K) (N : ℕ) (hvan : PowerSeries.X ^ N ∣ g) :
    LinearIndependent K (fun i : Fin N =>
      (Ideal.Quotient.mkₐ K (Ideal.span {g})) (PowerSeries.X ^ i.val)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro a ha i
  have hP : ∑ j : Fin N, a j • (PowerSeries.X : PowerSeries K) ^ j.val ∈ Ideal.span {g} :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by
      change (Ideal.Quotient.mkₐ K (Ideal.span {g})) _ = 0
      simpa only [map_sum, map_smul] using ha)
  have hc := PowerSeries.X_pow_dvd_iff.mp (hvan.trans (Ideal.mem_span_singleton.mp hP)) i.val i.isLt
  simpa only [map_sum, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow, Fin.val_inj,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hc

private lemma formal_plane_frobenius_relation_trivial {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] [CharP K p]
    (f : MvPolynomial (Fin 2) K) (hf : Irreducible f)
    (ψ : MvPolynomial (Fin 2) K →ₐ[K] PowerSeries K) (hψ : ψ f = 0)
    (j : Fin 2) (a : K) (hparam : ψ (X j - C a) = PowerSeries.X)
    {D : ℕ} (hD : f.totalDegree * D < p) (h : ι → MvPolynomial (Fin 2) K)
    (hd : ∀ i, (h i).totalDegree ≤ D)
    (hi : LinearIndependent K (fun i => (Ideal.Quotient.mkₐ K (Ideal.span {f})) (h i)))
    (g : ι → PowerSeries K) (hrel : ∑ i, ψ (h i) * (g i) ^ p = 0) : ∀ i, g i = 0 := by
  classical
  have hjet (c : ι → K) (hc : ∀ n < p, PowerSeries.coeff n (∑ i, c i • ψ (h i)) = 0) : ∀ i, c i = 0 := by
    let u := ∑ i, c i • h i
    have hu : u.totalDegree ≤ D :=
      (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (totalDegree_smul_le _ _).trans (hd i))
    have hdiv : f ∣ u := by
      by_contra hnd
      let P : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {f}
      have : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hf.prime
      let J : Ideal (PowerSeries K) := Ideal.span {ψ u}
      let φ : (MvPolynomial (Fin 2) K ⧸ P) →ₐ[K] (PowerSeries K ⧸ J) :=
        Ideal.Quotient.liftₐ P ((Ideal.Quotient.mkₐ K J).comp ψ) fun l hl => by
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hl; simp [hψ]
      have hli : LinearIndependent K (fun i : Fin p => φ ((Ideal.Quotient.mk P) ((X j - C a) ^ i.val))) := by
        convert powerSeries_quotient_powers_independent (ψ u) p
          (PowerSeries.X_pow_dvd_iff.mpr (by simpa only [u, map_sum, map_smul] using hc)) using 1
        funext i; change (Ideal.Quotient.mkₐ K J) (ψ ((X j - C a) ^ i.val)) = _; rw [map_pow, hparam]
      have hord := section_image_rank_le P f.totalDegree
        ⟨f.totalDegree, (f.totalDegree : ℤ) - f.totalDegree.choose 2, fun M hM => principal_plane_hilbert_function f hf.ne_zero hM⟩
        φ (fun i : Fin p => (X j - C a) ^ i.val) hli u (by simpa only [P, Ideal.mem_span_singleton] using hnd)
        u.totalDegree le_rfl (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
      rw [Fintype.card_fin] at hord
      exact not_lt_of_ge (hord.trans (Nat.mul_le_mul_left _ hu)) hD
    exact Fintype.linearIndependent_iff.mp hi c (by
      have h0 : (Ideal.Quotient.mkₐ K (Ideal.span {f})) u = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdiv)
      simpa only [u, map_sum, map_smul] using h0)
  by_contra! hn
  let S := Finset.univ.filter (fun i => g i ≠ 0)
  obtain ⟨j₀, hj₀, hmin⟩ := S.exists_min_image (fun i => (g i).order.toNat) (by obtain ⟨i, hi⟩ := hn; exact ⟨i, by simp [S, hi]⟩)
  let m := (g j₀).order.toNat
  have hdiv (i : ι) : PowerSeries.X ^ m ∣ g i := by
    by_cases hi : g i = 0
    · simp [hi]
    · exact (pow_dvd_pow PowerSeries.X (hmin i (by simp [S, hi]))).trans (PowerSeries.X_pow_order_dvd (φ := g i))
  choose q hq using hdiv
  have hjc : (q j₀).constantCoeff ≠ 0 := by
    have hc : PowerSeries.coeff m (g j₀) ≠ 0 := PowerSeries.coeff_order (Finset.mem_filter.mp hj₀).2
    rw [hq j₀] at hc
    simpa only [PowerSeries.coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
  have hfactor : (∑ i, ψ (h i) * (g i) ^ p) = (PowerSeries.X : PowerSeries K) ^ (m * p) * ∑ i, ψ (h i) * (q i) ^ p := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [hq i, mul_pow, ← pow_mul]; ring
  have hz : ∑ i, ψ (h i) * (q i) ^ p = 0 :=
    (mul_eq_zero.mp (hfactor ▸ hrel)).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
  let : CharP (PowerSeries K) p := charP_of_injective_algebraMap (algebraMap K (PowerSeries K)).injective p
  have hdiff : PowerSeries.X ^ p ∣ (∑ i, ψ (h i) * (q i) ^ p) - ∑ i, ((q i).constantCoeff ^ p) • ψ (h i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    have ht := pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (show PowerSeries.constantCoeff (q i - PowerSeries.C (q i).constantCoeff) = 0 by simp)) p
    rw [sub_pow_char, ← map_pow] at ht
    convert dvd_mul_of_dvd_right ht (ψ (h i)) using 1
    rw [Algebra.smul_def, PowerSeries.algebraMap_eq]; ring
  rw [hz, zero_sub] at hdiff
  exact hjc (eq_zero_of_pow_eq_zero (hjet (fun i => (q i).constantCoeff ^ p) (PowerSeries.X_pow_dvd_iff.mp (dvd_neg.mp hdiff)) j₀))

private lemma formal_plane_multiplicity_of_tangent {K : Type*} [Field K]
    (f : MvPolynomial (Fin 2) K)
    (ψ : MvPolynomial (Fin 2) K →ₐ[K] PowerSeries K) (hψ : ψ f = 0)
    (z : Fin 2 → K) (hconst : ∀ h, PowerSeries.constantCoeff (ψ h) = eval z h)
    (j : Fin 2) (hparam : ψ (X j - C (z j)) = PowerSeries.X)
    (hsmooth : eval z (pderiv j.rev f) ≠ 0) (g : MvPolynomial (Fin 2) K) (N : ℕ)
    (hchar : ∀ n, 0 < n → n < N → (n : K) ≠ 0)
    (hzero : ∀ r < N, eval z ((planeTangent f j)^[r] g) = 0) :
    PowerSeries.X ^ N ∣ ψ g := by
  have hchain (h : MvPolynomial (Fin 2) K) :
      PowerSeries.derivative (ψ h) = ψ (pderiv j h) * PowerSeries.derivative (ψ (X j)) +
        ψ (pderiv j.rev h) * PowerSeries.derivative (ψ (X j.rev)) := by
    induction h using MvPolynomial.induction_on with
    | C c => simp
    | add h l hh hl => simp only [map_add, hh, hl]; ring
    | mul_X h k hh => fin_cases j <;> fin_cases k <;> simp [map_mul, Derivation.leibniz, smul_eq_mul, hh] <;> ring
  have hdX : PowerSeries.derivative (ψ (X j)) = 1 := by
    have hC : ψ (C (z j)) = PowerSeries.C (z j) := ψ.commutes (z j)
    simpa only [map_sub, hC, PowerSeries.derivative_C, sub_zero, PowerSeries.derivative_X] using
      congrArg PowerSeries.derivative hparam
  have hf := hchain f; rw [hψ, map_zero, hdX, mul_one] at hf
  let u := ψ (pderiv j.rev f)
  have hu : IsUnit u := by rw [PowerSeries.isUnit_iff_constantCoeff, hconst]; exact isUnit_iff_ne_zero.mpr hsmooth
  have hiter (r : ℕ) : (fun h => u * PowerSeries.derivative h)^[r] (ψ g) = ψ ((planeTangent f j)^[r] g) := by
    induction r with
    | zero => rfl
    | succ r hr =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hr, hchain _, hdX, mul_one]
      change _ = ψ (pderiv j.rev f * pderiv j _ - pderiv j f * pderiv j.rev _)
      rw [map_sub, map_mul, map_mul]
      linear_combination -(ψ (pderiv j.rev ((planeTangent f j)^[r] g)) * hf)
  have hvan : ∀ (M : ℕ) (s : PowerSeries K), (∀ n, 0 < n → n < M → (n : K) ≠ 0) →
      (∀ r < M, PowerSeries.constantCoeff ((fun h => u * PowerSeries.derivative h)^[r] s) = 0) →
      PowerSeries.X ^ M ∣ s := by
    intro M; induction M with
    | zero => intros; simp
    | succ M ih =>
      intro s hc hz
      have hd := hu.dvd_mul_left.mp (ih (u * PowerSeries.derivative s) (fun n h1 h2 => hc n h1 (by omega))
        fun r hr => by simpa only [Function.iterate_succ_apply] using hz (r + 1) (by omega))
      refine PowerSeries.X_pow_dvd_iff.mpr fun n hn => ?_
      cases n with
      | zero => simpa only [Function.iterate_zero, id_eq, PowerSeries.coeff_zero_eq_constantCoeff] using hz 0 (by omega)
      | succ n =>
        have he := PowerSeries.X_pow_dvd_iff.mp hd n (by omega)
        rw [PowerSeries.coeff_derivative] at he
        exact (mul_eq_zero.mp he).resolve_right (by simpa only [Nat.cast_add, Nat.cast_one] using hc (n + 1) (by omega) hn)
  exact hvan N (ψ g) hchar fun r hr => by rw [hiter, hconst]; exact hzero r hr

private lemma formal_plane_multiplicity_bound {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (f : MvPolynomial (Fin 2) K) (hf : Irreducible f)
    (z : ι → Fin 2 → K) (hz : Function.Injective z)
    (ψ : ι → MvPolynomial (Fin 2) K →ₐ[K] PowerSeries K) (hψ : ∀ i, ψ i f = 0)
    (hconst : ∀ i h, PowerSeries.constantCoeff (ψ i h) = eval (z i) h) (j : Fin 2)
    (hparam : ∀ i, ψ i (X j - C (z i j)) = PowerSeries.X)
    (g : MvPolynomial (Fin 2) K) (hnd : ¬ f ∣ g) (N : ℕ)
    (hvan : ∀ i, PowerSeries.X ^ N ∣ ψ i g) :
    Fintype.card ι * N ≤ f.totalDegree * g.totalDegree := by
  classical
  by_cases hN : N = 0
  · simp [hN]
  let J : Ideal (PowerSeries K) := Ideal.span {(PowerSeries.X : PowerSeries K) ^ N}
  let Q := PowerSeries K ⧸ J
  let π : PowerSeries K →ₐ[K] Q := Ideal.Quotient.mkₐ K J
  let q : MvPolynomial (Fin 2) K →ₐ[K] (ι → Q) := AlgHom.pi fun i => π.comp (ψ i)
  obtain ⟨s, hs⟩ := exists_point_separators z hz
  let h : ι × Fin N → MvPolynomial (Fin 2) K := fun t => s t.1 ^ N * (X j - C (z t.1 j)) ^ t.2.val
  have himage (i k : ι) (b : Fin N) :
      q (h (k, b)) i = if i = k then π (ψ i (s i) ^ N) * π (PowerSeries.X ^ b.val) else 0 := by
    change π (ψ i (s k ^ N * (X j - C (z k j)) ^ b.val)) = _
    rw [map_mul, map_pow, map_pow, map_mul]
    by_cases hik : i = k
    · subst k; simp only [ite_true, hparam]
    · have hoff : π (ψ i (s k) ^ N) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr <|
        Ideal.mem_span_singleton.mpr <| pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr (by rw [hconst, hs, ite_eq_right hik])) _
      rw [hoff, zero_mul, ite_eq_right hik]
  have hi : LinearIndependent K (fun t => q (h t)) := Fintype.linearIndependent_iff.mpr fun a ha t => by
    have he := congrFun ha t.1
    change (∑ b, a b • q (h b)) t.1 = 0 at he
    simp only [Finset.sum_apply, Pi.smul_apply, Fintype.sum_prod_type, himage] at he
    have he' : π (ψ t.1 (s t.1) ^ N) * (∑ b : Fin N, a (t.1, b) • π (PowerSeries.X ^ b.val)) = 0 := by
      rw [Finset.mul_sum]; simpa only [mul_smul_comm] using (by simpa using he :
        (∑ b : Fin N, a (t.1, b) • (π (ψ t.1 (s t.1) ^ N) * π (PowerSeries.X ^ b.val))) = 0)
    have hu : IsUnit (π (ψ t.1 (s t.1) ^ N)) :=
      ((PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hconst, hs]; simp)).pow N).map π
    exact Fintype.linearIndependent_iff.mp (powerSeries_quotient_powers_independent (PowerSeries.X ^ N) N dvd_rfl)
      (fun b => a (t.1, b)) (hu.mul_left_cancel (by simpa only [mul_zero] using he')) t.2
  let p : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {f}
  have : p.IsPrime := Ideal.isPrime_span_singleton_of_prime hf.prime
  let φ : (MvPolynomial (Fin 2) K ⧸ p) →ₐ[K] (ι → Q) := Ideal.Quotient.liftₐ p q fun l hl => by
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hl
    ext i; change π (ψ i (f * u)) = 0; simp only [map_mul, hψ, zero_mul, map_zero]
  simpa only [Fintype.card_prod, Fintype.card_fin] using section_image_rank_le p f.totalDegree
    ⟨f.totalDegree, (f.totalDegree : ℤ) - f.totalDegree.choose 2, fun M hM => principal_plane_hilbert_function f hf.ne_zero hM⟩
    φ h hi g (by simpa only [p, Ideal.mem_span_singleton] using hnd) g.totalDegree le_rfl
    (funext fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hvan i)))

private lemma plane_stepanov_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] (f : MvPolynomial (Fin 2) (ZMod p)) (hf : Irreducible f)
    (hpos : 0 < f.totalDegree) (hchar : f.totalDegree < p)
    (z : ι → Fin 2 → ZMod p) (hz : Function.Injective z) (hzero : ∀ i, eval (z i) f = 0)
    {D A N : ℕ} (hD : f.totalDegree * D < p) (hN : N ≤ p)
    (hdim : (∑ r : Fin N, Module.finrank (ZMod p)
      (filteredCoordinateSpace (Ideal.span {f}) (D + A + r.val * f.totalDegree))) <
      Module.finrank (ZMod p) (filteredCoordinateSpace (Ideal.span {f}) D) *
      Module.finrank (ZMod p) (filteredCoordinateSpace (Ideal.span {f}) A)) :
    Fintype.card ι * N ≤ f.totalDegree * (D + p * A) + f.totalDegree * (f.totalDegree - 1) * N := by
  classical
  obtain ⟨k, hk⟩ := exists_pderiv_ne_zero hpos (CharZeroOrGT.of_charP hchar)
  let P (i : ι) := eval (z i) (pderiv k f) = 0
  obtain ⟨h, hd, hi⟩ := exists_filtered_polynomial_basis (Ideal.span {f}) D
  obtain ⟨b, hb, hbi⟩ := exists_filtered_polynomial_basis (Ideal.span {f}) A
  let j := k.rev
  have hit (q : MvPolynomial (Fin 2) (ZMod p)) (r : ℕ) :
      ((planeTangent f j)^[r] q).totalDegree ≤ q.totalDegree + r * f.totalDegree := by
    induction r with
    | zero => simp
    | succ r hr =>
      rw [Function.iterate_succ_apply']
      change (pderiv j.rev f * pderiv j _ - pderiv j f * pderiv j.rev _).totalDegree ≤ _
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))
      · have := pderiv_totalDegree_le f j.rev; have := pderiv_totalDegree_le ((planeTangent f j)^[r] q) j
        have := Nat.sub_le f.totalDegree 1; have := Nat.sub_le ((planeTangent f j)^[r] q).totalDegree 1; nlinarith
      · have := pderiv_totalDegree_le f j; have := pderiv_totalDegree_le ((planeTangent f j)^[r] q) j.rev
        have := Nat.sub_le f.totalDegree 1; have := Nat.sub_le ((planeTangent f j)^[r] q).totalDegree 1; nlinarith
  let I : Ideal (MvPolynomial (Fin 2) (ZMod p)) := Ideal.span {f}
  let π := Ideal.Quotient.mkₐ (ZMod p) I
  let V (r : Fin N) := filteredCoordinateSpace I (D + A + r.val * f.totalDegree)
  let v (r : Fin N) (t : Fin (Module.finrank (ZMod p) (filteredCoordinateSpace I D)) ×
      Fin (Module.finrank (ZMod p) (filteredCoordinateSpace I A))) : V r :=
    ⟨π ((planeTangent f j)^[r.val] (h t.1) * b t.2), Submodule.mem_map.mpr
      ⟨_, (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul _ _).trans (by
        have := hit (h t.1) r.val; have := hd t.1; have := hb t.2; omega)), rfl⟩⟩
  let F : (Fin (Module.finrank (ZMod p) (filteredCoordinateSpace I D)) ×
      Fin (Module.finrank (ZMod p) (filteredCoordinateSpace I A)) → ZMod p) →ₗ[ZMod p] (∀ r, V r) :=
    { toFun := fun c r => ∑ t, c t • v r t
      map_add' := fun _ _ => funext fun _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => funext fun _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  obtain ⟨c, hFc, hc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <|
    LinearMap.ker_ne_bot_of_finrank_lt (f := F) (by rw [Module.finrank_pi, Fintype.card_prod, Module.finrank_pi_fintype, Fintype.card_fin, Fintype.card_fin]; exact hdim)
  rw [LinearMap.mem_ker] at hFc
  let a : Fin (Module.finrank (ZMod p) (filteredCoordinateSpace I D)) → MvPolynomial (Fin 2) (ZMod p) :=
    fun i => ∑ t, c (i, t) • b t
  have ha (i) : (a i).totalDegree ≤ A := totalDegree_finsetSum_le fun t _ => (totalDegree_smul_le _ _).trans (hb t)
  have hne : ∃ i, ¬ f ∣ a i := by
    by_contra! hn; apply hc; funext t
    have he : π (a t.1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hn t.1))
    exact Fintype.linearIndependent_iff.mp hbi (fun l => c (t.1, l)) (by simpa only [a, map_sum, map_smul] using he) t.2
  have hdiv (r : ℕ) (hr : r < N) : f ∣ ∑ i, (planeTangent f j)^[r] (h i) * a i := by
    refine Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    change π (∑ i, (planeTangent f j)^[r] (h i) * a i) = 0
    simpa only [F, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Submodule.coe_smul, v,
      Fintype.sum_prod_type, a, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Pi.zero_apply,
      ZeroMemClass.coe_zero] using congrArg Subtype.val (congrFun hFc (⟨r, hr⟩ : Fin N))
  have hgood : Fintype.card {i // ¬ P i} * N ≤ f.totalDegree * (D + p * A) := by
    cases isEmpty_or_nonempty {i // ¬ P i} with
    | inl _ => simp
    | inr he =>
      let G := ∑ l, h l * (a l) ^ p
      have hsmooth : ∀ i : {i // ¬ P i}, eval (z i.1) (pderiv j.rev f) ≠ 0 := by
        simpa only [j, Fin.rev_rev] using fun i : {i // ¬ P i} => i.2
      choose ψ hconst hparam hfaith using fun i : {i // ¬ P i} =>
        exists_faithful_formal_plane_branch f hf (z i.1) j.rev (hzero i.1) (hsmooth i)
      have hndG : ¬ f ∣ G := fun hdvd => by
        obtain ⟨i₀⟩ := he
        have hrel : ∑ l, ψ i₀ (h l) * (ψ i₀ (a l)) ^ p = 0 := by
          simpa only [G, map_sum, map_mul, map_pow] using (hfaith i₀ _).mpr hdvd
        have h0 := formal_plane_frobenius_relation_trivial p f hf (ψ i₀) ((hfaith i₀ f).mpr dvd_rfl)
          j.rev.rev (z i₀.1 j.rev.rev) (hparam i₀) hD h hd hi (fun l => ψ i₀ (a l)) hrel
        obtain ⟨l, hal⟩ := hne
        exact hal ((hfaith i₀ (a l)).mp (h0 l))
      have hiter : ∀ r, (planeTangent f j)^[r] G = ∑ l, (planeTangent f j)^[r] (h l) * (a l) ^ p := fun r => by
        induction r with
        | zero => rfl
        | succ r hr =>
          rw [Function.iterate_succ_apply', hr, map_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
            smul_zero, zero_add, smul_eq_mul, Function.iterate_succ_apply', mul_comm]
      have hdeg : G.totalDegree ≤ D + p * A :=
        totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans
          (Nat.add_le_add (hd l) ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left p (ha l))))
      have hb' := formal_plane_multiplicity_bound f hf (fun i : {i // ¬ P i} => z i.1) (hz.comp Subtype.val_injective)
        ψ (fun i => (hfaith i f).mpr dvd_rfl) hconst j (by simpa only [Fin.rev_rev] using hparam) G hndG N fun i =>
        formal_plane_multiplicity_of_tangent f (ψ i) ((hfaith i f).mpr dvd_rfl) (z i.1) (hconst i) j
          (by simpa only [Fin.rev_rev] using hparam i) (hsmooth i) G N
          (fun _ hn hnN => CharP.natCast_ne_zero_of_lt (ZMod p) hn.ne' (hnN.trans_le hN)) fun r hr => by
            rw [hiter]
            obtain ⟨u, hu⟩ := hdiv r hr
            have hev : eval (z i.1) (∑ l, (planeTangent f j)^[r] (h l) * a l) = 0 := by
              rw [hu, map_mul, hzero i.1, zero_mul]
            simpa only [map_sum, map_mul, map_pow, ZMod.pow_card] using hev
      exact hb'.trans (Nat.mul_le_mul_left _ hdeg)
  have hnd : ¬ f ∣ pderiv k f := fun ⟨u, hu⟩ => by
    have hun : u ≠ 0 := fun h => hk (by simp [hu, h])
    have he := totalDegree_mul_of_isDomain hf.ne_zero hun; rw [← hu] at he
    have := pderiv_totalDegree_le f k; omega
  have hbad := (plane_common_zeros_card_le f (pderiv k f) hf hnd
    (fun i : {i // P i} => z i.1) (hz.comp Subtype.val_injective) (fun i => hzero i.1) (fun i => i.2)).trans
    (Nat.mul_le_mul_left _ (pderiv_totalDegree_le f k))
  have hpart : Fintype.card {i // P i} + Fintype.card {i // ¬ P i} = Fintype.card ι := by
    rw [Fintype.card_subtype_compl]; exact Nat.add_sub_of_le (Fintype.card_subtype_le P)
  nlinarith

private lemma stepanov_numeric_dimension (d p x y N : ℕ) (hd : 0 < d)
    (hp : 27 * d ^ 4 < p) (hx : x ^ 2 ≤ p) (hy : p ≤ y + d)
    (hN : N + 4 * d ^ 2 = x) (hNpos : 0 < N) :
    N * (x + y + d + d ^ 2 * N) < (x - d ^ 2) * (y - d ^ 2) := by
  let b := d ^ 2
  have hb : d ≤ b := by simpa only [b, pow_two] using Nat.le_mul_self d
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hp' : 27 * b ^ 2 < p := by dsimp [b]; nlinarith [hp]
  have hNx : N + 4 * b = x := hN
  have hyb : b ≤ y := by nlinarith [show b ≤ b ^ 2 by simpa only [pow_two] using Nat.le_mul_self b]
  have hxp : 5 * x ≤ p := by nlinarith [Nat.mul_le_mul_left x (show 5 ≤ x by omega)]
  have hNN : N ^ 2 ≤ p := by nlinarith [Nat.mul_self_le_mul_self (show N ≤ x by omega)]
  have hNx' : N * x ≤ p := by nlinarith [Nat.mul_le_mul_right x (show N ≤ x by omega)]
  have hbp : p ≤ b * p := by nlinarith [Nat.mul_le_mul_right p hbpos]
  have hc : 2 * b * x + 6 * b ^ 2 < b * p := by nlinarith only [hp', hbp, Nat.mul_le_mul_left (2 * b) hxp]
  have hv : N * (b + d + x + b * N) + 3 * b ^ 2 < 3 * b * y := by
    nlinarith only [hc, hbp, Nat.mul_le_mul_left (3 * b) hy, Nat.mul_le_mul_left b hb,
      Nat.mul_le_mul_left b (show N ≤ x by omega), Nat.mul_le_mul hb (show N ≤ x by omega),
      hNx', Nat.mul_le_mul_left b hNN]
  have hi : (x - b) * (y - b) + N * (b + d + x + b * N) + 3 * b ^ 2 =
      N * (x + y + d + b * N) + 3 * b * y := by
    rw [show x - b = N + 3 * b by omega]; nlinarith only [Nat.sub_add_cancel hyb, hNx]
  change N * (x + y + d + b * N) < (x - b) * (y - b); omega

theorem plane_finite_field_card_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℕ) [Fact p.Prime] (f : MvPolynomial (Fin 2) (ZMod p)) (hf : Irreducible f)
    (hsize : stepanovThreshold (f.totalDegree : ℝ) < p)
    (z : ι → Fin 2 → ZMod p) (hz : Function.Injective z)
    (hzero : ∀ i, eval (z i) f = 0) :
    (Fintype.card ι : ℝ) ≤ p + planeResidueConstant * (f.totalDegree : ℝ) ^ 2 * Real.sqrt p := by
  set d := f.totalDegree
  have hd : 0 < d := totalDegree_pos_of_ne_zero_of_not_isUnit hf.ne_zero hf.not_isUnit
  have hp : 27 * d ^ 4 < p := by exact_mod_cast hsize
  have hchar : d < p := by nlinarith only [hp, Nat.le_mul_self d, Nat.le_mul_self (d * d)]
  let A := Nat.sqrt p / d; let D := (p - 1) / d; let x := d * A; let y := d * D
  have hb : d ≤ d ^ 2 := by simpa only [pow_two] using Nat.le_mul_self d
  have hbb : d ^ 2 ≤ (d ^ 2) ^ 2 := by nlinarith only [Nat.le_mul_self (d ^ 2)]
  have hp' : 27 * (d ^ 2) ^ 2 < p := by nlinarith only [hp]
  have hs := Nat.mod_add_div (Nat.sqrt p) d; have hsm := Nat.mod_lt (Nat.sqrt p) hd
  have hx : x ^ 2 ≤ p := (Nat.pow_le_pow_left (show x ≤ Nat.sqrt p by dsimp [x, A]; omega) 2).trans (Nat.sqrt_le' p)
  have hpx : p < (x + d) ^ 2 := (Nat.lt_succ_sqrt' p).trans_le (Nat.pow_le_pow_left (show Nat.sqrt p + 1 ≤ x + d by dsimp [x, A]; omega) 2)
  have hydiv := Nat.mod_add_div (p - 1) d; have hymod := Nat.mod_lt (p - 1) hd
  have hDp : y < p := by dsimp [y, D]; omega
  have hpy : p ≤ y + d := by dsimp [y, D]; omega
  have hx4 : 4 * d ^ 2 < x := by
    by_contra! hn; nlinarith only [hp', hpx, Nat.pow_le_pow_left (show x + d ≤ 5 * d ^ 2 by omega) 2]
  have hA : d ≤ A := by dsimp only [x] at hx4; nlinarith only [hx4, hd]
  have hD : d ≤ D := by
    have hdy : d ^ 2 ≤ y := by nlinarith only [hp', hpy, hb, hbb]
    dsimp only [y] at hdy; nlinarith only [hdy, hd]
  have hxp : x ≤ p := (by simpa only [pow_two] using Nat.le_mul_self x : x ≤ x ^ 2).trans hx
  let N := x - 4 * d ^ 2
  have hN : N + 4 * d ^ 2 = x := Nat.sub_add_cancel hx4.le
  have hNpos : 0 < N := Nat.sub_pos_of_lt hx4
  have hhilb (M : ℕ) (hM : d ≤ M) :
      d * M - d ^ 2 ≤ Module.finrank (ZMod p) (filteredCoordinateSpace (Ideal.span {f}) M) ∧
      Module.finrank (ZMod p) (filteredCoordinateSpace (Ideal.span {f}) M) ≤ d * (M + 1) := by
    have hh : (Module.finrank (ZMod p) (filteredCoordinateSpace (Ideal.span {f}) M) : ℤ) =
        (d : ℤ) * M + ((d : ℤ) - d.choose 2) := principal_plane_hilbert_function f hf.ne_zero hM
    have he : Module.finrank (ZMod p) (filteredCoordinateSpace (Ideal.span {f}) M) + d.choose 2 = d * M + d := by
      exact_mod_cast (show (Module.finrank (ZMod p) (filteredCoordinateSpace (Ideal.span {f}) M) : ℤ) +
        d.choose 2 = (d : ℤ) * M + d by omega)
    have := Nat.choose_le_pow d 2; exact ⟨by omega, by nlinarith⟩
  have hsum : (∑ r : Fin N, Module.finrank (ZMod p) (filteredCoordinateSpace (Ideal.span {f}) (D + A + r.val * d))) ≤
      N * (x + y + d + d ^ 2 * N) :=
    (Finset.sum_le_sum (g := fun _ => d * (D + A + N * d + 1)) fun r _ =>
      (hhilb _ (by omega)).2.trans <| Nat.mul_le_mul_left _ <| by
        have := Nat.mul_le_mul_right d (Nat.le_of_lt r.isLt); omega).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, x, y]; ring)
  have hdim : (∑ r : Fin N, Module.finrank (ZMod p) (filteredCoordinateSpace (Ideal.span {f}) (D + A + r.val * d))) <
      Module.finrank (ZMod p) (filteredCoordinateSpace (Ideal.span {f}) D) *
      Module.finrank (ZMod p) (filteredCoordinateSpace (Ideal.span {f}) A) :=
    hsum.trans_lt <| (stepanov_numeric_dimension d p x y N hd hp hx hpy hN hNpos).trans_le
      (by nlinarith only [Nat.mul_le_mul (hhilb A hA).1 (hhilb D hD).1])
  have hcount := plane_stepanov_bound p f hf hd hchar z hz hzero hDp (by omega) hdim
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hdR]
  have hdle : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hdR]
  have hpR : 27 * (d : ℝ) ^ 4 < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by nlinarith only [hpR, pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) 4]
  let s := Real.sqrt (p : ℝ)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = p := Real.sq_sqrt hp0.le
  have hs1 : 1 ≤ s := by nlinarith only [hs0, hs2, hpR, hd2]
  have hNR : (N : ℝ) + 4 * (d : ℝ) ^ 2 = (d : ℝ) * A := by exact_mod_cast hN
  have hpxR : (p : ℝ) < ((d : ℝ) * A + d) ^ 2 := by exact_mod_cast hpx
  have hsnear : s < (N : ℝ) + 5 * (d : ℝ) ^ 2 := by
    have hh : s < (d : ℝ) * A + d := by nlinarith only [hpxR, hs2, hs0, show (0 : ℝ) ≤ (d : ℝ) * A + d by positivity]
    nlinarith only [hh, hNR, hdle]
  have hsN : s < 32 * (N : ℝ) := by
    by_contra! hn
    have hsq := mul_self_lt_mul_self (by positivity : 0 ≤ 31 * s) (show 31 * s < 160 * (d : ℝ) ^ 2 by linarith only [hn, hsnear])
    nlinarith only [hsq, hpR, hs2]
  have hsp : (p : ℝ) ≤ 32 * N * s := by nlinarith only [mul_le_mul_of_nonneg_right hsN.le hs0, hs2]
  have hprod1 := mul_le_mul_of_nonneg_right (show 4 * (d : ℝ) ^ 2 + 1 ≤ 5 * (d : ℝ) ^ 2 by linarith only [hd2]) hp0.le
  have hprod2 := mul_le_mul_of_nonneg_left hsp (by positivity : 0 ≤ 5 * (d : ℝ) ^ 2)
  have hsmall := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ (d : ℝ) ^ 2 * N)
  have hc : Fintype.card ι * N ≤ d * D + p * (d * A) + d ^ 2 * N := by
    nlinarith only [hcount, Nat.mul_le_mul_right N (show d * (d - 1) ≤ d ^ 2 by nlinarith only [Nat.sub_le d 1])]
  have hcR : (Fintype.card ι : ℝ) * N ≤ (d : ℝ) * D + p * ((d : ℝ) * A) + (d : ℝ) ^ 2 * N := by exact_mod_cast hc
  have hDR : (d : ℝ) * D ≤ p := by exact_mod_cast hDp.le
  rw [← hNR] at hcR
  exact (mul_le_mul_iff_left₀ (by exact_mod_cast hNpos : (0 : ℝ) < N)).mp
    (show (Fintype.card ι : ℝ) * N ≤ (p + 161 * (d : ℝ) ^ 2 * s) * N by nlinarith only [hcR, hDR, hprod1, hprod2, hsmall])

theorem planeResidueBound : PlaneResidueBound planeResidueConstant := by
  intro f _hd p hp hsize hir
  let : Fact p.Prime := ⟨hp⟩
  classical
  let q := MvPolynomial.map (Int.castRingHom (ZMod p)) f
  have hqd : q.totalDegree ≤ f.totalDegree := totalDegree_map_le _ _
  let S := {x : Fin 2 → ZMod p // eval x q = 0}
  have hcard : Nat.card (PlaneResidue f p) = Nat.card S :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp only [q, eval_map])
  rw [hcard, Nat.card_eq_fintype_card]
  refine (plane_finite_field_card_bound p q hir (lt_of_le_of_lt (by gcongr) hsize)
    (fun x : S => x.1) Subtype.val_injective (fun x => x.2)).trans ?_
  have := planeResidueConstant_pos.le; gcongr

theorem planeCurveBound : PlaneCurveBound := by
  classical
  let K := 2 * Real.exp 1 * affineNonzeroConstantBound planeResidueConstant
  have hK : 0 < K := mul_pos (by positivity) (affineNonzeroConstantBound_pos _)
  refine ⟨K + 1, by linarith, fun f hf hd B hB => ?_⟩
  have hG : 0 ≤ curveBound f.totalDegree B := (by positivity : (0 : ℝ) ≤ (f.totalDegree : ℝ) ^ 4).trans (degree_four_le_curveBound hd hB)
  by_cases habs : AbsolutelyIrreducibleRat f
  · exact (count_rational_plane_of_residue_bound f habs hd hB planeResidueConstant_pos.le planeResidueBound).trans
      (mul_le_mul_of_nonneg_right (by linarith) hG)
  · let S := integralPoints (zeroLocus f) B
    have hh : count (zeroLocus f) B ≤ f.totalDegree ^ 2 := by
      simpa only [Fintype.card_coe, S, count] using nonabsolute_plane_points_card_le f hf hd habs
        (fun i : S => rationalPoint i.1) (fun _ _ he => Subtype.ext (funext fun k => Int.cast_injective (congrFun he k)))
        (fun i => (mem_integralPoints.mp i.2).2)
    have ht : (count (zeroLocus f) B : ℝ) ≤ (f.totalDegree : ℝ) ^ 2 := by exact_mod_cast hh
    have hd1 : (1 : ℝ) ≤ f.totalDegree := by exact_mod_cast hd
    have hpow : (f.totalDegree : ℝ) ^ 2 ≤ (f.totalDegree : ℝ) ^ 4 := by nlinarith [sq_nonneg ((f.totalDegree : ℝ) ^ 2 - 1)]
    exact (ht.trans (hpow.trans (degree_four_le_curveBound hd hB))).trans (by nlinarith)

end
end CCDN
