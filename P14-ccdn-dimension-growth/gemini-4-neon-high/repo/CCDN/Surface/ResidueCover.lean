/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Height.Box
public import CCDN.Height.IntegerCoefficientHeight
public import CCDN.Hypersurface.SingularHypersurfaceCount
public import CCDN.Surface.CurveComponents
import CCDN.Analysis.SmallDegreeSurfaceNumerics
import CCDN.AuxiliaryPolynomial.BadPrimeCharge
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount
import CCDN.AuxiliaryPolynomial.ScalingPrime
import CCDN.Determinant.PlaneMultiplicity
import CCDN.Determinant.PlaneSingularities
import CCDN.Height.PolynomialBoxHeight
import CCDN.Plane.FiniteFieldPolynomialZeros
import CCDN.Surface.CompleteIntersectionDegreeBudget
import CCDN.Surface.CongruenceCutoff
import CCDN.Surface.CurveCrossing
import CCDN.Surface.NonlinearCount
import Mathlib.Algebra.Order.Star.Real

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Finset

private def SmoothResidue (f : MvPolynomial (Fin 3) ℤ) (p : ℕ) :=
  {a : Fin 3 → ZMod p //
    eval₂ (Int.castRingHom (ZMod p)) a f = 0 ∧
    ∃ j, eval a (pderiv j (map (Int.castRingHom (ZMod p)) f)) ≠ 0}

private instance (f : MvPolynomial (Fin 3) ℤ) (p : ℕ) [NeZero p] :
    Fintype (SmoothResidue f p) := by
  classical unfold SmoothResidue; infer_instance

private abbrev SmoothResidueFam (f : MvPolynomial (Fin 3) ℤ) (P : Finset ℕ) :=
  (p : P) → SmoothResidue f p.val

private def liftResidue {f : MvPolynomial (Fin 3) ℤ} {P : Finset ℕ}
    (r : SmoothResidueFam f P) : ℕ → IntPoint 3 :=
  fun p j => if hp : p ∈ P then ((r ⟨p, hp⟩).val j).val else 0

private lemma liftResidue_cast {f : MvPolynomial (Fin 3) ℤ} {P : Finset ℕ}
    (r : SmoothResidueFam f P) (p : P) [NeZero p.val] (j : Fin 3) :
    (liftResidue r p.val j : ZMod p.val) = (r p).val j := by
  simp only [liftResidue, dite_eq_left p.property, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma smoothResidueFam_card_le (f : MvPolynomial (Fin 3) ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    Nat.card (SmoothResidueFam f P) ≤ f.totalDegree ^ P.card * (∏ p ∈ P, p) ^ 2 := by
  classical
  let (p : P) : Fact p.val.Prime := ⟨hP p.val p.property⟩
  let (p : P) : NeZero p.val := ⟨(hP p.val p.property).ne_zero⟩
  let : Fintype (SmoothResidueFam f P) := Pi.instFintype
  rw [Nat.card_eq_fintype_card]; change Fintype.card ((p : P) → SmoothResidue f p.val) ≤ _; rw [Fintype.card_pi]
  have h1 (p : P) : Fintype.card (SmoothResidue f p.val) ≤ f.totalDegree * p.val ^ 2 := by
    let g := map (Int.castRingHom (ZMod p.val)) f
    by_cases hg : g = 0
    · have : IsEmpty (SmoothResidue f p.val) := ⟨fun a => by
        obtain ⟨j, hj⟩ := a.property.2; change eval a.val (pderiv j g) ≠ 0 at hj; simp [hg] at hj⟩
      simp
    · have hcard := Fintype.card_le_of_injective
        (fun a : SmoothResidue f p.val => (⟨a.val, by simpa only [g, eval_map] using a.property.1⟩ :
          {a : Fin 3 → ZMod p.val // eval a g = 0}))
        (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
      have hsz := finite_field_polynomial_zeros_mul_card g hg
      rw [Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fin] at hsz
      have hdeg : g.totalDegree ≤ f.totalDegree := by
        dsimp only [g]; rw [map_eq_eval₂Hom_C_comp]
        exact linear_eval₂_totalDegree_le _ X (fun j => (totalDegree_X j).le) f
      have hbound := ((Nat.mul_le_mul_right p.val hcard).trans hsz).trans
        (Nat.mul_le_mul_right (p.val ^ 3) hdeg)
      rw [pow_succ, ← Nat.mul_assoc] at hbound
      exact le_of_mul_le_mul_right hbound (hP p.val p.property).pos
  refine (prod_le_prod fun p _ => h1 p).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe, Finset.prod_pow, Finset.prod_coe_sort P fun p : ℕ => p]

private def primeWindow (L : ℝ) : Finset ℕ :=
  ((Ioc 0 ⌊scalingPrimeRatio * L⌋₊).filter Nat.Prime) \ ((Ioc 0 ⌊L⌋₊).filter Nat.Prime)

private lemma mem_primeWindow {L : ℝ} (hL : 1 ≤ L) {p : ℕ} :
    p ∈ primeWindow L ↔ p.Prime ∧ L < (p : ℝ) ∧ (p : ℝ) ≤ scalingPrimeRatio * L := by
  have hA := scalingPrimeRatio_one_le
  have hAL : 0 ≤ scalingPrimeRatio * L := by positivity
  constructor
  · intro hp
    obtain ⟨hpV, hpU⟩ := mem_sdiff.mp hp
    have hprime := (mem_filter.mp hpV).2
    exact ⟨hprime, lt_of_not_ge fun h => hpU ((prime_mem_upto_iff (by linarith) hprime).mpr h),
      (prime_mem_upto_iff hAL hprime).mp hpV⟩
  · rintro ⟨hp, hlo, hhi⟩
    exact mem_sdiff.mpr ⟨(prime_mem_upto_iff hAL hp).mpr hhi,
      fun hh => (not_le_of_gt hlo) ((prime_mem_upto_iff (by linarith) hp).mp hh)⟩

private lemma primeWindow_log_upper {L : ℝ} (hL : 1 ≤ L) :
    (∑ p ∈ primeWindow L, Real.log p) ≤ (Real.log 4 + 4) * scalingPrimeRatio * L := by
  have hA := scalingPrimeRatio_one_le
  exact (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Real.log_natCast_nonneg _).trans
    ((Chebyshev.theta_le_psi _).trans (by simpa only [mul_assoc] using Chebyshev.psi_le_const_mul_self (by positivity : 0 ≤ scalingPrimeRatio * L)))

private lemma primeWindow_residual_bound {K R : ℝ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 5 ≤ d → ∀ B : ℝ, 1 ≤ B →
      ((primeWindow (K * (Real.log B + 1))).card *
        R ^ (primeWindow (K * (Real.log B + 1))).card) *
        B ^ (2 / Real.sqrt (d : ℝ)) * (Real.log B + 1) ^ 4 ≤ C * B := by
  set A := (Real.log 4 + 4) * scalingPrimeRatio
  have hA : 0 < A := by
    have := scalingPrimeRatio_one_le; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); positivity
  set R' := 2 * R
  have hR' : 1 ≤ R' := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR' : 0 ≤ Real.log R' := Real.log_nonneg hR'
  set D := A * K * Real.log R' / (1 / 40 : ℝ) + 1
  set E := A * Real.exp D / Real.log 2 * Real.log R'
  set C₁ := Real.exp (E + 1 / 40)
  set C₂ := ((4 : ℕ).factorial : ℝ) / (1 / 40 : ℝ) ^ (4 : ℕ) * Real.exp (1 / 40)
  refine ⟨C₁ * C₂, by positivity, fun d hd B hB => ?_⟩
  have hB0 : 0 < B := by linarith
  have hlogB := Real.log_nonneg hB
  set L := K * (Real.log B + 1)
  set m := (primeWindow L).card
  have hL : 1 ≤ L := by nlinarith
  have h1 : (m : ℝ) * R ^ m ≤ C₁ * B ^ (1 / 40 : ℝ) := by
    have hmR : (m : ℝ) * R ^ m ≤ R' ^ m := calc
      _ ≤ (2 : ℝ) ^ m * R ^ m := by gcongr; exact_mod_cast m.lt_two_pow_self.le
      _ = R' ^ m := (mul_pow _ _ _).symm
    have hlogm : (m : ℝ) * Real.log R' ≤ E + (1 / 40 : ℝ) * (Real.log B + 1) := by
      by_cases hlg : D ≤ Real.log L
      · have hcard : (m : ℝ) * Real.log L ≤ A * L := calc
          _ = ∑ _p ∈ primeWindow L, Real.log L := by dsimp [m]; simp
          _ ≤ ∑ p ∈ primeWindow L, Real.log p := sum_le_sum fun p hp =>
              Real.log_le_log (by linarith) ((mem_primeWindow hL).mp hp).2.1.le
          _ ≤ _ := primeWindow_log_upper hL
        have : A * K * Real.log R' ≤ (1 / 40 : ℝ) * Real.log L := by dsimp [D] at hlg; linarith
        have : (m : ℝ) * Real.log R' ≤ (1 / 40 : ℝ) * (Real.log B + 1) := by
          apply (mul_le_mul_iff_left₀ (by positivity : 0 < A * K)).mp
          nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) m),
            mul_le_mul_of_nonneg_left hcard (by norm_num : (0 : ℝ) ≤ 1 / 40)]
        have : 0 ≤ E := by positivity
        linarith
      · have hcard2 : (m : ℝ) * Real.log 2 ≤ A * L := calc
          _ = ∑ _p ∈ primeWindow L, Real.log 2 := by dsimp [m]; simp
          _ ≤ ∑ p ∈ primeWindow L, Real.log p := sum_le_sum fun p hp =>
              Real.log_le_log (by norm_num) (by exact_mod_cast ((mem_primeWindow hL).mp hp).1.two_le)
          _ ≤ _ := primeWindow_log_upper hL
        have hLb : L ≤ Real.exp D := by
          simpa [Real.exp_log (by linarith : 0 < L)] using Real.exp_le_exp.mpr (le_of_not_ge hlg)
        have hm' : (m : ℝ) ≤ A * Real.exp D / Real.log 2 :=
          (le_div_iff₀ hlog2).mpr (hcard2.trans (by gcongr))
        nlinarith [mul_le_mul_of_nonneg_right hm' hlogR']
    have hexp := Real.exp_le_exp.mpr hlogm
    rw [← Real.log_pow, Real.exp_log (by positivity),
      show Real.exp (E + (1 / 40 : ℝ) * (Real.log B + 1)) = C₁ * B ^ (1 / 40 : ℝ) by
        rw [Real.rpow_def_of_pos hB0, ← Real.exp_add]; congr 1; ring] at hexp
    exact hmR.trans hexp
  have h2 : (Real.log B + 1) ^ 4 ≤ C₂ * B ^ (1 / 40 : ℝ) :=
    logarithm_add_one_pow_le_rpow 4 (by norm_num) hB
  have hα : 2 / Real.sqrt (d : ℝ) ≤ 19 / 20 := by
    have := surface_inverse_sqrt_le_nine_twentieths hd
    rw [show 2 / Real.sqrt (d : ℝ) = 2 * (1 / Real.sqrt (d : ℝ)) by ring]; linarith
  calc _ ≤ (C₁ * B ^ (1 / 40 : ℝ)) * B ^ (2 / Real.sqrt (d : ℝ)) * (C₂ * B ^ (1 / 40 : ℝ)) := by gcongr
    _ = C₁ * C₂ * B ^ (2 / Real.sqrt (d : ℝ) + 1 / 20) := by
        rw [Real.rpow_add hB0, show B ^ (1 / 20 : ℝ) = B ^ (1 / 40 : ℝ) * B ^ (1 / 40 : ℝ) by
          rw [← Real.rpow_add hB0]; norm_num]; ring
    _ ≤ C₁ * C₂ * B ^ (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB (by linarith)) (by positivity)
    _ = C₁ * C₂ * B := by rw [Real.rpow_one]

private lemma exists_smooth_primeWindow_subset (f : MvPolynomial (Fin 3) ℤ) {H B L : ℝ}
    (hH : 1 ≤ H) (hB : 1 ≤ B) (hL : 1 ≤ L) (hcoeff : CoefficientHeightLE f H)
    (hheight : 4 * Real.log ((f.totalDegree : ℝ) + 1) + Real.log H + f.totalDegree * Real.log B ≤ L)
    (x : IntPoint 3) (hx : InBox x B) (hsmooth : ∃ j, eval x (pderiv j f) ≠ 0) :
    ∃ P : Finset ℕ, P ⊆ primeWindow L ∧ Real.exp L ≤ ∏ p ∈ P, (p : ℝ) ∧
      ∀ p ∈ P, ∃ j, eval (fun i => (x i : ZMod p))
        (pderiv j (map (Int.castRingHom (ZMod p)) f)) ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ := hsmooth
  let D := eval x (pderiv j f)
  have hpc (e : Fin 3 →₀ ℕ) : |((pderiv j f).coeff e : ℝ)| ≤ ((f.totalDegree : ℝ) + 1) * H := by
    rw [coeff_pderiv]
    by_cases hz : f.coeff (e + Finsupp.single j 1) = 0
    · simp only [hz, zero_mul, Int.cast_zero, abs_zero]; positivity
    · have he : e j + 1 ≤ f.totalDegree := by
        simpa using degreeOf_le_iff.mp (degreeOf_le_totalDegree f j) _ (mem_support_iff.mpr hz)
      push_cast; rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ e j + 1)]
      have heR : (e j : ℝ) + 1 ≤ (f.totalDegree : ℝ) + 1 := by exact_mod_cast (by omega : e j + 1 ≤ f.totalDegree + 1)
      calc _ ≤ H * ((e j : ℝ) + 1) := by gcongr; exact hcoeff _
        _ ≤ H * ((f.totalDegree : ℝ) + 1) := by gcongr
        _ = _ := by ring
  have hdeg : (pderiv j f).totalDegree ≤ f.totalDegree := by
    rw [← rational_map_totalDegree (pderiv j f), ← pderiv_map]
    exact (pderiv_totalDegree_le (map (Int.castRingHom ℚ) f) j).trans (by rw [rational_map_totalDegree]; omega)
  have heval : |(D : ℝ)| ≤ ((f.totalDegree : ℝ) + 1) ^ 4 * H * B ^ f.totalDegree := by
    have hb := polynomial_eval₂_box_bound (pderiv j f) (((f.totalDegree : ℝ) + 1) * H) B
      (by positivity) hB hpc (fun i => (x i : ℝ)) hx
    have hD : (D : ℝ) = eval₂ (Int.castRingHom ℝ) (fun i => (x i : ℝ)) (pderiv j f) := by
      simpa [D, Function.comp_def] using eval₂_comp_left (Int.castRingHom ℝ) (RingHom.id ℤ) x (pderiv j f)
    rw [← hD, Fintype.card_fin] at hb
    calc _ ≤ (((pderiv j f).totalDegree : ℝ) + 1) ^ 3 * (((f.totalDegree : ℝ) + 1) * H) *
            B ^ (pderiv j f).totalDegree := hb
      _ ≤ ((f.totalDegree : ℝ) + 1) ^ 3 * (((f.totalDegree : ℝ) + 1) * H) * B ^ f.totalDegree := by gcongr
      _ = _ := by ring
  have hlogD : Real.log |(D : ℝ)| ≤ L := by
    have hlog := Real.log_le_log (abs_pos.mpr (by exact_mod_cast hj)) heval
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at hlog
    exact (by simpa only [Nat.cast_ofNat] using hlog : Real.log |(D : ℝ)| ≤ _).trans hheight
  have hA := scalingPrimeRatio_one_le
  have hw := prime_interval_weight_lower hL (show L ≤ scalingPrimeRatio * L by nlinarith)
  rw [Real.log_mul (by linarith) (by linarith), show Real.log scalingPrimeRatio = 2 * mertensError + 2 from Real.log_exp _] at hw
  have hmass : 2 * L ≤ ∑ p ∈ primeWindow L, Real.log p := by
    have hterm : L * (∑ p ∈ primeWindow L, Real.log p / p) ≤ ∑ p ∈ primeWindow L, Real.log p := by
      rw [mul_sum]; refine sum_le_sum fun p hp => ?_
      have hm := (mem_primeWindow hL).mp hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hm.1.pos
      calc _ ≤ (p : ℝ) * (Real.log p / p) := by gcongr; exact hm.2.1.le
        _ = _ := by field_simp
    dsimp only [primeWindow] at hterm ⊢; nlinarith
  have hbad : ∑ p ∈ (primeWindow L).filter (fun p : ℕ => (p : ℤ) ∣ D), Real.log p ≤ Real.log |(D : ℝ)| := by
    simpa only [Int.cast_abs] using prime_divisor_log_sum_le _ (abs_pos.mpr hj)
      (fun p hp => ((mem_primeWindow hL).mp (mem_filter.mp hp).1).1)
      (fun p hp => (dvd_abs _ _).mpr (mem_filter.mp hp).2)
  have hsplit := sum_filter_add_sum_filter_not (primeWindow L) (fun p : ℕ => (p : ℤ) ∣ D) (fun p : ℕ => Real.log p)
  have hlo : L ≤ ∑ p ∈ (primeWindow L).filter (fun p : ℕ => ¬ (p : ℤ) ∣ D), Real.log p := by linarith
  have hp : ∀ p ∈ (primeWindow L).filter (fun p : ℕ => ¬ (p : ℤ) ∣ D), (0 : ℝ) < p := fun p hp => by
    exact_mod_cast ((mem_primeWindow hL).mp (mem_filter.mp hp).1).1.pos
  rw [← Real.log_prod fun p hp' => (hp p hp').ne'] at hlo
  refine ⟨(primeWindow L).filter fun p : ℕ => ¬(p : ℤ) ∣ D, filter_subset _ _,
    (Real.exp_le_exp.mpr hlo).trans_eq (Real.exp_log (prod_pos hp)), fun p hp => ⟨j, fun h => ?_⟩⟩
  have he : eval (fun i => (x i : ZMod p)) (pderiv j (map (Int.castRingHom (ZMod p)) f)) = (D : ZMod p) := by
    rw [pderiv_map]; exact (map_eval (Int.castRingHom (ZMod p)) x (pderiv j f)).symm
  rw [he] at h
  exact (mem_filter.mp hp).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h)

open Classical in
private def resLocus (f : MvPolynomial (Fin 3) ℤ)
    (aux : (P : Finset ℕ) → (∀ p ∈ P, p.Prime) → SmoothResidueFam f P → MvPolynomial (Fin 3) ℤ)
    (S : Finset (Ideal (CoordinatePolynomial 3))) (L X : ℝ) (hL : 1 ≤ L) : Set (RatPoint 3) :=
  ⋃ R ∈ (primeWindow L).powerset,
    if hR : R ⊆ primeWindow L then
      if (∏ p ∈ R, (p : ℝ)) ≤ scalingPrimeRatio * L * X then
        ⋃ p ∈ R, ⋃ r : SmoothResidueFam f R,
          ⋃ I ∈ S.filter (fun I =>
            map (Int.castRingHom ℚ) (aux (R.erase p) (fun _ hq => ((mem_primeWindow hL).mp (hR (mem_of_mem_erase hq))).1)
              (fun q => r ⟨q.val, erase_subset p R q.property⟩)) ∈ I ∧
            map (Int.castRingHom ℚ) (aux R (fun _ hq => ((mem_primeWindow hL).mp (hR hq)).1) r) ∉ I),
            idealZeroLocus I ∩ zeroLocus (map (Int.castRingHom ℚ) (aux R (fun _ hq => ((mem_primeWindow hL).mp (hR hq)).1) r))
      else ∅
    else ∅

private lemma residual_count_le (f : MvPolynomial (Fin 3) ℤ) (hir : Irreducible (map (Int.castRingHom ℚ) f))
    (hd : 5 ≤ f.totalDegree) {A B L X T : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) (hL : 1 ≤ L) (hX1 : 1 < X)
    (hroot : B ^ (1 / Real.sqrt (f.totalDegree : ℝ)) ≤ X)
    (hT : 1 + Real.log B + (Real.log 4 + 4) * scalingPrimeRatio * L = T)
    (aux : (P : Finset ℕ) → (∀ p ∈ P, p.Prime) → SmoothResidueFam f P → MvPolynomial (Fin 3) ℤ)
    (hauxpr : ∀ P hP r, ¬ map (Int.castRingHom ℚ) f ∣ map (Int.castRingHom ℚ) (aux P hP r))
    (hauxdeg : ∀ P hP r, ((aux P hP r).totalDegree : ℝ) ≤
      A * (B ^ (1 / Real.sqrt (f.totalDegree : ℝ)) / Real.exp (∑ p ∈ P, Real.log p) + 1) *
        (1 + Real.log B + ∑ p ∈ P, Real.log p))
    (S : Finset (Ideal (CoordinatePolynomial 3))) (δ : Ideal (CoordinatePolynomial 3) → ℕ)
    (hS : ∀ I ∈ S, IsSurfaceCurve (map (Int.castRingHom ℚ) f) I (δ I)) :
    (count (resLocus f aux S L X hL) B : ℝ) ≤
      2 * f.totalDegree * A ^ 2 * T ^ 2 * (scalingPrimeRatio * L + 1) ^ 2 * X ^ 2 *
        (primeWindow L).card * (2 * f.totalDegree : ℝ) ^ (primeWindow L).card := by
  classical
  set W := primeWindow L
  set U := scalingPrimeRatio * L
  set Cedge : ℝ := 2 * f.totalDegree * A ^ 2 * T ^ 2 * (U + 1) ^ 2 * X ^ 2
  have hlogB := Real.log_nonneg hB
  have hratio := scalingPrimeRatio_one_le
  have hU0 : 0 ≤ U := by positivity
  have hT0 : 0 ≤ T := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    rw [← hT]; positivity
  have hX0 : 0 ≤ X := by linarith
  have hC0 : 0 ≤ Cedge := by dsimp only [Cedge]; positivity
  have hdR : (1 : ℝ) ≤ f.totalDegree := by exact_mod_cast (by omega : 1 ≤ f.totalDegree)
  let cross (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) (p : ℕ) (r : SmoothResidueFam f R) : Set (RatPoint 3) :=
    let g := map (Int.castRingHom ℚ) (aux (R.erase p) (fun q hq => hR q (mem_of_mem_erase hq))
      (fun q => r ⟨q.val, erase_subset p R q.property⟩))
    let h := map (Int.castRingHom ℚ) (aux R hR r)
    ⋃ I ∈ S.filter (fun I => g ∈ I ∧ h ∉ I), idealZeroLocus I ∩ zeroLocus h
  let resLoc (R : Finset ℕ) : Set (RatPoint 3) :=
    if hR : R ⊆ W then
      if (∏ p ∈ R, (p : ℝ)) ≤ U * X then
        ⋃ p ∈ R, ⋃ r : SmoothResidueFam f R, cross R (fun q hq => ((mem_primeWindow hL).mp (hR hq)).1) p r
      else ∅
    else ∅
  have hexp_prod (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) : Real.exp (∑ q ∈ Q, Real.log q) = ∏ q ∈ Q, (q : ℝ) := by
    rw [Real.exp_sum]; exact prod_congr rfl fun q hq => Real.exp_log (by exact_mod_cast (hQ q hq).pos)
  have hdeg_aux (Q : Finset ℕ) (hQW : Q ⊆ W) (hQ : ∀ t ∈ Q, t.Prime) (r : SmoothResidueFam f Q) :
      ((aux Q hQ r).totalDegree : ℝ) * (∏ t ∈ Q, (t : ℝ)) ≤ A * (X + ∏ t ∈ Q, (t : ℝ)) * T := by
    have hlog : (∑ t ∈ Q, Real.log t) ≤ (Real.log 4 + 4) * scalingPrimeRatio * L :=
      (sum_le_sum_of_subset_of_nonneg hQW fun t _ _ => Real.log_natCast_nonneg t).trans (primeWindow_log_upper hL)
    have hQp : 0 < ∏ t ∈ Q, (t : ℝ) := prod_pos fun t ht => by exact_mod_cast (hQ t ht).pos
    have hdq := hauxdeg Q hQ r; rw [hexp_prod Q hQ] at hdq
    have h1 := mul_le_mul_of_nonneg_right hdq hQp.le
    rw [show A * (B ^ (1 / Real.sqrt (f.totalDegree : ℝ)) / (∏ t ∈ Q, (t : ℝ)) + 1) *
        (1 + Real.log B + ∑ t ∈ Q, Real.log t) * (∏ t ∈ Q, (t : ℝ)) =
        A * (B ^ (1 / Real.sqrt (f.totalDegree : ℝ)) + ∏ t ∈ Q, (t : ℝ)) *
          (1 + Real.log B + ∑ t ∈ Q, Real.log t) by field_simp] at h1
    refine h1.trans ?_
    have : 0 ≤ ∑ t ∈ Q, Real.log t := sum_nonneg fun t _ => Real.log_natCast_nonneg t
    have : 0 ≤ B ^ (1 / Real.sqrt (f.totalDegree : ℝ)) := Real.rpow_nonneg (by linarith) _
    rw [← hT]; gcongr
  have hsubset (R : Finset ℕ) (hRW : R ∈ W.powerset) :
      (count (resLoc R) B : ℝ) ≤ Cedge * W.card * (f.totalDegree : ℝ) ^ W.card := by
    have hRW' : R ⊆ W := mem_powerset.mp hRW
    have hR (p : ℕ) (hp : p ∈ R) : p.Prime := ((mem_primeWindow hL).mp (hRW' hp)).1
    by_cases hq : (∏ p ∈ R, (p : ℝ)) ≤ U * X
    · have hedge (p : ℕ) (hp : p ∈ R) :
          (count (⋃ r : SmoothResidueFam f R, cross R hR p r) B : ℝ) ≤
            Cedge * (f.totalDegree : ℝ) ^ R.card := by
        let (q : R) : NeZero q.val := ⟨(hR q.val q.property).ne_zero⟩
        let : Fintype (SmoothResidueFam f R) := Pi.instFintype
        set qR : ℝ := ∏ t ∈ R, (t : ℝ)
        have hqpos : 0 < qR := prod_pos fun t ht => by exact_mod_cast (hR t ht).pos
        have hpt (r : SmoothResidueFam f R) : (count (cross R hR p r) B : ℝ) * qR ^ 2 ≤ Cedge := by
          let gp := aux (R.erase p) (fun t ht => hR t (mem_of_mem_erase ht)) (fun t => r ⟨t.val, erase_subset p R t.property⟩)
          let hc := aux R hR r
          have hcnt : (count (cross R hR p r) B : ℝ) ≤ f.totalDegree * gp.totalDegree * hc.totalDegree := by
            have hh := surface_curve_crossing_count_le (map (Int.castRingHom ℚ) f) (map (Int.castRingHom ℚ) gp)
              (map (Int.castRingHom ℚ) hc) hir (hauxpr _ _ _)
              (S.filter fun I => map (Int.castRingHom ℚ) gp ∈ I) δ
              (fun I hI => ⟨hS I (mem_filter.mp hI).1, (mem_filter.mp hI).2⟩) B
            rw [show (S.filter fun I => map (Int.castRingHom ℚ) gp ∈ I).filter
                (fun I => map (Int.castRingHom ℚ) hc ∉ I) =
                S.filter (fun I => map (Int.castRingHom ℚ) gp ∈ I ∧ map (Int.castRingHom ℚ) hc ∉ I) by ext; simp; tauto] at hh
            exact_mod_cast (by simpa only [rational_map_totalDegree] using hh : count (cross R hR p r) B ≤ _)
          have hpU : (p : ℝ) ≤ U := ((mem_primeWindow hL).mp (hRW' hp)).2.2
          have hqp : (∏ t ∈ R.erase p, (t : ℝ)) * p = qR := prod_erase_mul R _ hp
          have hpar := mul_le_mul_of_nonneg_right
            (hdeg_aux (R.erase p) ((erase_subset p R).trans hRW') (fun t ht => hR t (mem_of_mem_erase ht))
              (fun t => r ⟨t.val, erase_subset p R t.property⟩))
            (Nat.cast_nonneg (α := ℝ) p)
          have hpar' : (gp.totalDegree : ℝ) * qR ≤ A * (2 * (U + 1) * X) * T := by
            rw [mul_assoc, hqp] at hpar
            rw [show A * (X + ∏ t ∈ R.erase p, (t : ℝ)) * T * p = A * (X * p + qR) * T by rw [← hqp]; ring] at hpar
            exact hpar.trans (by gcongr; nlinarith only [hpU, hq, hX0])
          have hch' : (hc.totalDegree : ℝ) * qR ≤ A * ((U + 1) * X) * T :=
            (hdeg_aux R hRW' hR r).trans (by gcongr; linarith only [hq])
          have hm1 := mul_le_mul_of_nonneg_right hcnt (sq_nonneg qR)
          have hm2 := mul_le_mul_of_nonneg_left (mul_le_mul hpar' hch' (by positivity) (by positivity))
            (Nat.cast_nonneg (α := ℝ) f.totalDegree)
          nlinarith only [hm1, hm2, (show (f.totalDegree : ℝ) * (A * (2 * (U + 1) * X) * T * (A * ((U + 1) * X) * T)) = Cedge by dsimp only [Cedge]; ring)]
        have hcard : (Fintype.card (SmoothResidueFam f R) : ℝ) ≤ (f.totalDegree : ℝ) ^ R.card * qR ^ 2 := by
          have hh := smoothResidueFam_card_le f R hR; rw [Nat.card_eq_fintype_card] at hh
          simpa only [qR, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hh
        have hunion : (count (⋃ r : SmoothResidueFam f R, cross R hR p r) B : ℝ) ≤
            ∑ r : SmoothResidueFam f R, (count (cross R hR p r) B : ℝ) := by
          exact_mod_cast (by simpa using count_biUnion_finset_le (univ : Finset (SmoothResidueFam f R)) (cross R hR p) B :
            count (⋃ r, cross R hR p r) B ≤ _)
        refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hqpos)
        calc _ ≤ (∑ r, (count (cross R hR p r) B : ℝ)) * qR ^ 2 := by gcongr
          _ = ∑ r, (count (cross R hR p r) B : ℝ) * qR ^ 2 := sum_mul _ _ _
          _ ≤ ∑ _r : SmoothResidueFam f R, Cedge := sum_le_sum fun r _ => hpt r
          _ = (Fintype.card (SmoothResidueFam f R) : ℝ) * Cedge := by simp
          _ ≤ ((f.totalDegree : ℝ) ^ R.card * qR ^ 2) * Cedge := by gcongr
          _ = _ := by ring
      have hc : (count (resLoc R) B : ℝ) ≤ ∑ p ∈ R, (count (⋃ r : SmoothResidueFam f R, cross R hR p r) B : ℝ) := by
        simp only [resLoc, dite_eq_left hRW', ite_eq_left hq]
        exact_mod_cast count_biUnion_finset_le R (fun p => ⋃ r, cross R hR p r) B
      have hcard : R.card ≤ W.card := card_le_card hRW'
      calc _ ≤ _ := hc
        _ ≤ ∑ _p ∈ R, Cedge * (f.totalDegree : ℝ) ^ R.card := sum_le_sum hedge
        _ = Cedge * R.card * (f.totalDegree : ℝ) ^ R.card := by simp; ring
        _ ≤ Cedge * W.card * (f.totalDegree : ℝ) ^ W.card := by gcongr
    · simp only [resLoc, dite_eq_left hRW', ite_eq_right hq]
      rw [show count (∅ : Set (RatPoint 3)) B = 0 by simp [count, integralPoints], Nat.cast_zero]; positivity
  calc (count (⋃ R ∈ W.powerset, resLoc R) B : ℝ)
      ≤ ∑ R ∈ W.powerset, (count (resLoc R) B : ℝ) := by exact_mod_cast count_biUnion_finset_le W.powerset resLoc B
    _ ≤ ∑ _R ∈ W.powerset, Cedge * W.card * (f.totalDegree : ℝ) ^ W.card := sum_le_sum hsubset
    _ = (2 : ℝ) ^ W.card * (Cedge * W.card * (f.totalDegree : ℝ) ^ W.card) := by simp
    _ = _ := by rw [mul_pow]; ring

private lemma large_curve_point_mem_resLocus (f : MvPolynomial (Fin 3) ℤ)
    (hir : Irreducible (map (Int.castRingHom ℚ) f))
    {A B H L X T : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) (hH : 1 ≤ H) (hL : 1 ≤ L) (hX1 : 1 < X)
    (hcoeff : CoefficientHeightLE f H)
    (hwinheight : 4 * Real.log ((f.totalDegree : ℝ) + 1) + Real.log H + f.totalDegree * Real.log B ≤ L)
    (hroot : B ^ (1 / Real.sqrt (f.totalDegree : ℝ)) ≤ X) (hXexp : X ≤ Real.exp L)
    (hT : 1 + Real.log B + (Real.log 4 + 4) * scalingPrimeRatio * L = T)
    (aux : (P : Finset ℕ) → (∀ p ∈ P, p.Prime) → SmoothResidueFam f P → MvPolynomial (Fin 3) ℤ)
    (hauxpr : ∀ P hP r, ¬ map (Int.castRingHom ℚ) f ∣ map (Int.castRingHom ℚ) (aux P hP r))
    (hauxdeg : ∀ P hP r, ((aux P hP r).totalDegree : ℝ) ≤
      A * (B ^ (1 / Real.sqrt (f.totalDegree : ℝ)) / Real.exp (∑ p ∈ P, Real.log p) + 1) *
        (1 + Real.log B + ∑ p ∈ P, Real.log p))
    (hauxz : ∀ P hP r x, x ∈ affineCongruencePoints f B P (liftResidue r) → eval x (aux P hP r) = 0)
    (S : Finset (Ideal (CoordinatePolynomial 3))) (I : Ideal (CoordinatePolynomial 3)) (hIS : I ∈ S)
    {dI : ℕ} (hI : IsSurfaceCurve (map (Int.castRingHom ℚ) f) I dI)
    (hinitI : map (Int.castRingHom ℚ) (aux ∅ (by simp) fun p => (notMem_empty p.val p.property).elim) ∈ I)
    (hlarge : 2 * f.totalDegree * A * T < dI)
    (x : IntPoint 3) (hbox : InBox x B) (hxf : eval x f = 0)
    (hxI : rationalPoint x ∈ idealZeroLocus I) (hsm : ∃ j, eval x (pderiv j f) ≠ 0) :
    rationalPoint x ∈ resLocus f aux S L X hL := by
  classical
  have hlogB := Real.log_nonneg hB
  obtain ⟨P, hPW, hPprod, hPsmooth⟩ := exists_smooth_primeWindow_subset f hH hB hL hcoeff hwinheight x hbox hsm
  have hPprime (p : ℕ) (hp : p ∈ P) : p.Prime := ((mem_primeWindow hL).mp (hPW hp)).1
  let minS := P.powerset.filter fun R : Finset ℕ => X ≤ ∏ p ∈ R, (p : ℝ)
  obtain ⟨R₀, hR₀S, hminR₀⟩ := minS.exists_min_image Finset.card
    ⟨P, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hXexp.trans hPprod⟩⟩
  have hR₀P : R₀ ⊆ P := mem_powerset.mp (mem_filter.mp hR₀S).1
  have hR₀prod : X ≤ ∏ p ∈ R₀, (p : ℝ) := (mem_filter.mp hR₀S).2
  have hR₀W : R₀ ⊆ primeWindow L := hR₀P.trans hPW
  have hR₀prime (q : ℕ) (hq : q ∈ R₀) := hPprime q (hR₀P hq)
  have hR₀smooth (q : ℕ) (hq : q ∈ R₀) := hPsmooth q (hR₀P hq)
  have hR₀upper : (∏ p ∈ R₀, (p : ℝ)) < scalingPrimeRatio * L * X := by
    obtain ⟨q₀, hq₀⟩ := (nonempty_iff_ne_empty (s := R₀)).mpr fun he => by rw [he, prod_empty] at hR₀prod; linarith only [hR₀prod, hX1]
    have hpr : (∏ p ∈ R₀.erase q₀, (p : ℝ)) < X := by
      by_contra hn
      exact (not_le_of_gt (card_lt_card (erase_ssubset hq₀)))
        (hminR₀ _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset q₀ R₀).trans hR₀P), le_of_not_gt hn⟩))
    have hm := mul_lt_mul_of_pos_left hpr (by exact_mod_cast (hR₀prime q₀ hq₀).pos : (0 : ℝ) < q₀)
    rw [mul_prod_erase R₀ _ hq₀] at hm
    exact hm.trans_le (mul_le_mul_of_nonneg_right ((mem_primeWindow hL).mp (hR₀W hq₀)).2.2 (by linarith only [hX1]))
  let rOf (T' : Finset ℕ) (hT' : T' ⊆ R₀) : SmoothResidueFam f T' := fun q =>
    ⟨fun j => (x j : ZMod q.val),
      by have h := congrArg (Int.castRingHom (ZMod q.val)) hxf; rwa [map_eval, map_zero, eval_map] at h,
      hR₀smooth q.val (hT' q.property)⟩
  let auxT (T' : Finset ℕ) : MvPolynomial (Fin 3) ℤ :=
    if hT' : T' ⊆ R₀ then aux T' (fun q hq => hR₀prime q (hT' hq)) (rOf T' hT') else 1
  have hterm : map (Int.castRingHom ℚ) (auxT R₀) ∉ I := by
    intro hmem; simp only [auxT, dite_eq_left Subset.rfl] at hmem
    have hlog := (sum_le_sum_of_subset_of_nonneg hR₀W fun p _ _ => Real.log_natCast_nonneg p).trans (primeWindow_log_upper hL)
    have hden : 0 < ∏ p ∈ R₀, (p : ℝ) := prod_pos fun p hp => by exact_mod_cast (hR₀prime p hp).pos
    have hexp : Real.exp (∑ p ∈ R₀, Real.log p) = ∏ p ∈ R₀, (p : ℝ) := by
      rw [Real.exp_sum]; exact prod_congr rfl fun q hq => Real.exp_log (by exact_mod_cast (hR₀prime q hq).pos)
    have hrat' : B ^ (1 / Real.sqrt (f.totalDegree : ℝ)) / Real.exp (∑ p ∈ R₀, Real.log p) ≤ 1 := by
      rw [hexp]; exact (div_le_one hden).mpr (hroot.trans hR₀prod)
    have hdegR₀ : ((aux R₀ hR₀prime (rOf R₀ Subset.rfl)).totalDegree : ℝ) ≤ 2 * A * T := by
      have hd' := hauxdeg R₀ hR₀prime (rOf R₀ Subset.rfl)
      have hsum0 : 0 ≤ ∑ p ∈ R₀, Real.log p := sum_nonneg fun p _ => Real.log_natCast_nonneg p
      have hh2 : A * (B ^ (1 / Real.sqrt (f.totalDegree : ℝ)) / Real.exp (∑ p ∈ R₀, Real.log p) + 1) *
          (1 + Real.log B + ∑ p ∈ R₀, Real.log p) ≤ A * 2 * T :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hrat']) hA)
          (by linarith only [hlog, hT]) (by linarith only [hlogB, hsum0]) (by linarith only [hA])
      linarith only [hd', hh2]
    have hcurve := surface_prime_curve_degree_sum_le (map (Int.castRingHom ℚ) f)
      (map (Int.castRingHom ℚ) (aux R₀ hR₀prime (rOf R₀ Subset.rfl))) hir (hauxpr _ _ _) {I} (fun _ => dI)
      (fun Q hQ => by rw [mem_singleton.mp hQ]; exact ⟨hI, hmem⟩)
    rw [sum_singleton, rational_map_totalDegree, rational_map_totalDegree] at hcurve
    have hcurveR : (dI : ℝ) ≤ f.totalDegree * (aux R₀ hR₀prime (rOf R₀ Subset.rfl)).totalDegree := by exact_mod_cast hcurve
    have hm := mul_le_mul_of_nonneg_left hdegR₀ (Nat.cast_nonneg (α := ℝ) f.totalDegree)
    nlinarith only [hcurveR, hlarge, hm]
  let bndS := R₀.powerset.filter fun T' => map (Int.castRingHom ℚ) (auxT T') ∉ I
  obtain ⟨R, hRS, hminR⟩ := bndS.exists_min_image Finset.card ⟨R₀, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hterm⟩⟩
  have hRR₀ : R ⊆ R₀ := mem_powerset.mp (mem_filter.mp hRS).1
  have hchild : map (Int.castRingHom ℚ) (auxT R) ∉ I := (mem_filter.mp hRS).2
  have hRne : R.Nonempty := (nonempty_iff_ne_empty (s := R)).mpr fun he => hchild <| by
    subst he; simp only [auxT, dite_eq_left (empty_subset R₀)]
    rw [show rOf ∅ (empty_subset R₀) = fun p => (notMem_empty p.val p.property).elim from
      funext fun p => (notMem_empty p.val p.property).elim]
    exact hinitI
  obtain ⟨p, hp⟩ := hRne
  have hpar : map (Int.castRingHom ℚ) (auxT (R.erase p)) ∈ I := by
    by_contra hn
    exact (not_le_of_gt (card_lt_card (erase_ssubset hp)))
      (hminR _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset p R).trans hRR₀), hn⟩))
  simp only [auxT, dite_eq_left hRR₀] at hchild
  simp only [auxT, dite_eq_left ((erase_subset p R).trans hRR₀)] at hpar
  have hRprod : (∏ q ∈ R, (q : ℝ)) ≤ scalingPrimeRatio * L * X :=
    ((prod_le_prod_of_subset_of_one_le₀ hRR₀ (fun _ _ => Nat.cast_nonneg _)
      (fun q hq _ => by exact_mod_cast (hR₀prime q hq).one_le)).trans_lt hR₀upper).le
  have hchild_van : eval x (aux R (fun q hq => hR₀prime q (hRR₀ hq)) (rOf R hRR₀)) = 0 :=
    hauxz R _ _ x (mem_affineCongruencePoints.mpr ⟨hbox, hxf, fun q hq j => by
      let : NeZero q := ⟨(hR₀prime q (hRR₀ hq)).ne_zero⟩
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
        (by rw [Int.cast_sub, liftResidue_cast _ ⟨q, hq⟩]; exact sub_self _)⟩)
  refine Set.mem_iUnion.mpr ⟨R, Set.mem_iUnion.mpr ⟨mem_powerset.mpr (hRR₀.trans hR₀W), ?_⟩⟩
  simp only [dite_eq_left (hRR₀.trans hR₀W), ite_eq_left hRprod]
  refine Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, Set.mem_iUnion.mpr ⟨rOf R hRR₀,
    Set.mem_iUnion.mpr ⟨I, Set.mem_iUnion.mpr ⟨mem_filter.mpr ⟨hIS, hpar, hchild⟩, hxI, ?_⟩⟩⟩⟩⟩
  have hh := congrArg (Int.castRingHom ℚ) hchild_van; rwa [map_eval, map_zero] at hh

theorem exists_surface_small_curve_linear_cover (d : ℕ) (hd : 5 ≤ d) (K : ℝ) (hK : 0 ≤ K) :
    ∃ (A₀ D C : ℝ), 0 ≤ A₀ ∧ 0 ≤ D ∧ 0 < C ∧
      ∀ (f : MvPolynomial (Fin 3) ℤ), AbsolutelyIrreducible f → f.totalDegree = d →
      ∀ {B H : ℝ}, 1 ≤ B → 1 ≤ H → CoefficientHeightLE f H → Real.log H ≤ K * (Real.log B + 1) →
      ∃ (S : Finset (Ideal (CoordinatePolynomial 3))) (δ : Ideal (CoordinatePolynomial 3) → ℕ),
        (∀ I ∈ S, IsSurfaceCurve (map (Int.castRingHom ℚ) f) I (δ I) ∧ 0 < δ I) ∧
        (∀ I ∈ S, (δ I : ℝ) ≤ D * (Real.log B + 1)) ∧
        (∑ I ∈ S, (δ I : ℝ)) ≤ A₀ * B ^ (1 / Real.sqrt (d : ℝ)) * (Real.log B + 1) ∧
        (count (zeroLocus (map (Int.castRingHom ℚ) f)) B : ℝ) ≤
          (count (singularHypersurfaceLocus (map (Int.castRingHom ℚ) f)) B : ℝ) +
          (count (⋃ I ∈ S, idealZeroLocus I) B : ℝ) + C * B := by
  classical
  let A := surfaceCongruenceDegreeConstant d K
  have hA := (surfaceCongruenceDegreeConstant_pos d K).le
  let A₀ := 2 * (d : ℝ) * A
  let wScale : ℝ := 4 * Real.log ((d : ℝ) + 1) + K + d + 2
  have hwScale : 2 ≤ wScale := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ d + 1 by linarith [Nat.cast_nonneg (α := ℝ) d])
    dsimp only [wScale]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hratio := scalingPrimeRatio_one_le
  let logScale : ℝ := 1 + (Real.log 4 + 4) * scalingPrimeRatio * wScale
  have hlogScale : 1 ≤ logScale := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    dsimp only [logScale]; nlinarith [show 0 ≤ (Real.log 4 + 4) * scalingPrimeRatio * wScale by positivity]
  let D := A₀ * logScale
  let Uscale := scalingPrimeRatio * wScale + 1
  have hdR : (5 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C₀, hC₀, hresbound⟩ := primeWindow_residual_bound (show 1 ≤ wScale by linarith) (show 1 ≤ 2 * (d : ℝ) by linarith)
  let E := 8 * (d : ℝ) * A ^ 2 * logScale ^ 2 * Uscale ^ 2
  refine ⟨A₀, D, E * C₀ + 1, by positivity, by positivity, by positivity, fun f habs hfd {B H} hB hH hcoeff hheight => ?_⟩
  subst d
  have hB0 : 0 < B := by linarith
  have hlogB := Real.log_nonneg hB
  have hir := rational_irreducible_of_charZero_map f habs
  let L := wScale * (Real.log B + 1)
  have hL : 1 ≤ L := by dsimp only [L]; nlinarith
  let X := 2 * B ^ (1 / Real.sqrt (f.totalDegree : ℝ))
  have hroot : 1 ≤ B ^ (1 / Real.sqrt (f.totalDegree : ℝ)) := Real.one_le_rpow hB (by positivity)
  have hX1 : 1 < X := by dsimp only [X]; linarith
  have hXexp : X ≤ Real.exp L := by
    have hroot1 : 1 / Real.sqrt (f.totalDegree : ℝ) ≤ 1 := by
      simpa using one_div_le_one_div_of_le zero_lt_one (Real.le_sqrt_of_sq_le (by linarith : (1 : ℝ) ^ 2 ≤ f.totalDegree))
    have hlogX : Real.log X ≤ L := by
      dsimp only [X, L]; rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hB0]
      nlinarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2), mul_le_mul_of_nonneg_right hroot1 hlogB]
    simpa only [Real.exp_log (by positivity : 0 < X)] using Real.exp_le_exp.mpr hlogX
  have hwinheight : 4 * Real.log ((f.totalDegree : ℝ) + 1) + Real.log H + f.totalDegree * Real.log B ≤ L := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ f.totalDegree + 1 by linarith)
    dsimp only [L, wScale]; nlinarith
  choose aux haux0 hauxpr hauxdeg hauxz using fun (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (r : SmoothResidueFam f P) =>
    exists_surface_congruence_auxiliary f habs (by omega) hK hH hB hcoeff hheight P hP (liftResidue r)
      (fun p hp => let : NeZero p := ⟨(hP p hp).ne_zero⟩
                   by simpa only [liftResidue_cast r ⟨p, hp⟩] using (r ⟨p, hp⟩).property.1)
      (fun p hp => let : NeZero p := ⟨(hP p hp).ne_zero⟩
                   by simpa only [liftResidue_cast r ⟨p, hp⟩] using (r ⟨p, hp⟩).property.2)
  let r0 : SmoothResidueFam f ∅ := fun p => (notMem_empty p.val p.property).elim
  let g0 := aux ∅ (by simp) r0
  obtain ⟨S, δ, hS, hcover0, hbudget0, _⟩ := exists_completeIntersection_curve_components
    (map (Int.castRingHom ℚ) f) (map (Int.castRingHom ℚ) g0) hir (hauxpr ∅ (by simp) r0)
  rw [rational_map_totalDegree, rational_map_totalDegree] at hbudget0
  let small := S.filter fun I => (δ I : ℝ) ≤ D * (Real.log B + 1)
  have hT_eq : 1 + Real.log B + (Real.log 4 + 4) * scalingPrimeRatio * L = logScale * (Real.log B + 1) := by
    dsimp only [L, logScale]; ring
  have hbudget : (∑ I ∈ small, (δ I : ℝ)) ≤ A₀ * B ^ (1 / Real.sqrt (f.totalDegree : ℝ)) * (Real.log B + 1) := by
    have hinit : (g0.totalDegree : ℝ) ≤ A * (B ^ (1 / Real.sqrt (f.totalDegree : ℝ)) + 1) * (1 + Real.log B) := by
      simpa only [g0, sum_empty, Real.exp_zero, div_one, add_zero] using hauxdeg ∅ (by simp) r0
    calc _ ≤ ∑ I ∈ S, (δ I : ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ ≤ (f.totalDegree : ℝ) * g0.totalDegree := by exact_mod_cast hbudget0
      _ ≤ (f.totalDegree : ℝ) * (A * (B ^ (1 / Real.sqrt (f.totalDegree : ℝ)) + 1) * (1 + Real.log B)) := by gcongr
      _ ≤ (f.totalDegree : ℝ) * (A * (2 * B ^ (1 / Real.sqrt (f.totalDegree : ℝ))) * (1 + Real.log B)) := by gcongr; linarith
      _ = _ := by dsimp only [A₀]; ring
  let W := primeWindow L
  let res := resLocus f aux S L X hL
  have hres_count : (count res B : ℝ) ≤ (E * C₀ + 1) * B := by
    have hpoly := residual_count_le f hir hd hA hB hL hX1 (by dsimp only [X]; linarith only [hroot]) hT_eq
      aux hauxpr hauxdeg S δ fun I hI => (hS I hI).toIsSurfaceCurve
    have hXsq : X ^ 2 = 4 * B ^ (2 / Real.sqrt (f.totalDegree : ℝ)) := by
      dsimp only [X]; rw [mul_pow, ← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hB0.le]
      norm_num only [Nat.cast_ofNat]; congr 2; ring
    have hu : (scalingPrimeRatio * L + 1) ^ 2 ≤ (Uscale * (Real.log B + 1)) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (mul_nonneg (zero_le_one.trans hratio) (zero_le_one.trans hL)) zero_le_one)
        (by dsimp only [L, Uscale]; nlinarith only [hlogB]) 2
    have h1 : 2 * (f.totalDegree : ℝ) * A ^ 2 * (logScale * (Real.log B + 1)) ^ 2 * (scalingPrimeRatio * L + 1) ^ 2 ≤
        2 * (f.totalDegree : ℝ) * A ^ 2 * (logScale * (Real.log B + 1)) ^ 2 * (Uscale * (Real.log B + 1)) ^ 2 :=
      mul_le_mul_of_nonneg_left hu (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg A)) (sq_nonneg _))
    have hstep : (count res B : ℝ) ≤ E * (W.card * (2 * (f.totalDegree : ℝ)) ^ W.card *
        B ^ (2 / Real.sqrt (f.totalDegree : ℝ)) * (Real.log B + 1) ^ 4) := by
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg X)) (Nat.cast_nonneg W.card))
        (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * f.totalDegree) W.card)
      refine (hpoly.trans h2).trans_eq ?_
      rw [hXsq]; dsimp only [E]; ring
    have hE0 : 0 ≤ E := by dsimp only [E]; positivity
    have hresb := hstep.trans (mul_le_mul_of_nonneg_left (hresbound f.totalDegree hd B hB) hE0)
    rw [← mul_assoc] at hresb
    exact hresb.trans (by rw [add_mul, one_mul]; exact le_add_of_nonneg_right hB0.le)
  have hcover_pts : count (zeroLocus (map (Int.castRingHom ℚ) f)) B ≤
      count (singularHypersurfaceLocus (map (Int.castRingHom ℚ) f)) B +
      count (⋃ I ∈ small, idealZeroLocus I) B + count res B := by
    let sing := singularHypersurfaceLocus (map (Int.castRingHom ℚ) f)
    let ret := ⋃ I ∈ small, idealZeroLocus I
    suffices hsub : count (zeroLocus (map (Int.castRingHom ℚ) f)) B ≤ count (sing ∪ ret ∪ res) B from
      hsub.trans ((count_union_le (sing ∪ ret) res B).trans (Nat.add_le_add_right (count_union_le sing ret B) _))
    refine card_le_card fun x hx => ?_
    obtain ⟨hbox, hzero⟩ := mem_integralPoints.mp hx
    have hxf : eval x f = 0 := Int.cast_injective (α := ℚ) (by
      change (Int.castRingHom ℚ) (eval x f) = (Int.castRingHom ℚ) 0; rwa [map_eval, map_zero])
    have hrat {g : MvPolynomial (Fin 3) ℤ} (hg : eval x g = 0) :
        eval (rationalPoint x) (map (Int.castRingHom ℚ) g) = 0 := by
      have := congrArg (Int.castRingHom ℚ) hg; rwa [map_eval, map_zero] at this
    refine mem_integralPoints.mpr ⟨hbox, ?_⟩
    by_cases hsm : ∃ j, eval x (pderiv j f) ≠ 0
    · have hg0x : eval x g0 = 0 := hauxz ∅ (by simp) r0 x (mem_affineCongruencePoints.mpr ⟨hbox, hxf, by simp⟩)
      have hxcover : rationalPoint x ∈ ⋃ I ∈ S, idealZeroLocus I := hcover0 ▸ ⟨hrat hxf, hrat hg0x⟩
      obtain ⟨I, hxI⟩ := Set.mem_iUnion.mp hxcover
      obtain ⟨hIS, hxI⟩ := Set.mem_iUnion.mp hxI
      by_cases hle : (δ I : ℝ) ≤ D * (Real.log B + 1)
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨I, Set.mem_iUnion.mpr ⟨mem_filter.mpr ⟨hIS, hle⟩, hxI⟩⟩))
      · exact Or.inr (large_curve_point_mem_resLocus f hir hA hB hH hL hX1 hcoeff hwinheight
          (by dsimp only [X]; linarith only [hroot]) hXexp hT_eq aux hauxpr hauxdeg hauxz S I hIS
          (hS I hIS).toIsSurfaceCurve (hS I hIS).mem_right
          (by have hlt := lt_of_not_ge hle; dsimp only [D, A₀] at hlt; linarith only [hlt])
          x hbox hxf hxI hsm)
    · exact Or.inl (Or.inl ⟨hrat hxf, fun j => by rw [pderiv_map]; exact hrat (not_not.mp fun hn => hsm ⟨j, hn⟩)⟩)
  refine ⟨small, δ, fun I hI => ⟨(hS I (mem_filter.mp hI).1).toIsSurfaceCurve, (hS I (mem_filter.mp hI).1).pos⟩,
    fun I hI => (mem_filter.mp hI).2, hbudget, ?_⟩
  have hcR : (count (zeroLocus (map (Int.castRingHom ℚ) f)) B : ℝ) ≤
      (count (singularHypersurfaceLocus (map (Int.castRingHom ℚ) f)) B : ℝ) +
      (count (⋃ I ∈ small, idealZeroLocus I) B : ℝ) + count res B := by exact_mod_cast hcover_pts
  exact hcR.trans (add_le_add le_rfl hres_count)

end
end CCDN
