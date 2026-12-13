/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.ClassGroup.NumberFieldEuclideanLattice
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
namespace CCDN
noncomputable section
open Module Submodule InnerProductSpace MeasureTheory NumberField
open scoped NumberField

private lemma lattice_flag_minima_product_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 0 < n) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (c : OrthonormalBasis (Fin n) ℝ E) (a : Fin n → ℝ)
    (hpos : ∀ i, 0 < a i) (hmono : Monotone a)
    (hminimum : ∀ i x, x ∈ L → x ∉ span ℝ (c '' Set.Iio i) → a i ≤ ‖x‖) :
    ∏ i, a i ≤ (n : ℝ) ^ n * ZLattice.covolume L := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let r : Fin n → ℝ := fun i => a i / n
  have hr (i) : 0 < r i := div_pos (hpos i) hnR
  let u := c.toBasis.unitsSMul fun i => Units.mk0 (r i) (hr i).ne'
  have hcoord (x : E) (hx : x ∈ ZSpan.fundamentalDomain u) (i : Fin n) :
      0 ≤ c.toBasis.repr x i ∧ c.toBasis.repr x i < r i := by
    have hi := (ZSpan.mem_fundamentalDomain u).mp hx i
    have hrepr : c.toBasis.repr x i = r i * u.repr x i := by
      simp only [u, Basis.repr_unitsSMul, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (hr i).ne', one_mul]
    rw [hrepr]
    exact ⟨mul_nonneg (hr i).le hi.1, by simpa using mul_lt_mul_of_pos_left hi.2 (hr i)⟩
  have hsep : ∀ x ∈ ZSpan.fundamentalDomain u, ∀ y ∈ ZSpan.fundamentalDomain u, x - y ∈ L → x = y := fun x hx y hy hxy => by
    refine sub_eq_zero.mp (by_contra fun hz0 => ?_)
    have hS : (c.toBasis.repr (x - y)).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he =>
      hz0 (c.toBasis.repr.injective (by simpa using Finsupp.support_eq_empty.mp he))
    let j := (c.toBasis.repr (x - y)).support.max' hS
    have hmin : a j ≤ ‖x - y‖ := hminimum j (x - y) hxy fun h =>
      lt_irrefl j (c.toBasis.repr_support_subset_of_mem_span (Set.Iio j) h (Finset.max'_mem _ hS))
    have hstrict : ∑ i : Fin n, ‖c.toBasis.repr (x - y) i • c i‖ < a j := by
      have hsum : ∑ i : Fin n, ‖c.toBasis.repr (x - y) i • c i‖ < ∑ _i : Fin n, a j / n :=
        Finset.sum_lt_sum_of_nonempty
          (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨⟨0, hn⟩, Finset.mem_univ _⟩) fun i _ => by
            rw [norm_smul, c.orthonormal.1 i, mul_one, Real.norm_eq_abs]
            by_cases hi : i ≤ j
            · have := hcoord x hx i; have := hcoord y hy i
              rw [map_sub, Finsupp.sub_apply]
              exact (abs_lt.mpr ⟨by linarith, by linarith⟩).trans_le (div_le_div_of_nonneg_right (hmono hi) hnR.le)
            · rw [Finsupp.notMem_support_iff.mp fun him => hi (Finset.le_max' _ _ him), abs_zero]
              exact div_pos (hpos j) hnR
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hnR.ne'] using hsum
    exact (not_lt_of_ge hmin) (((congrArg norm (c.toBasis.sum_repr (x - y)).symm).trans_le (norm_sum_le _ _)).trans_lt hstrict)
  let bL := Module.Free.chooseBasis ℤ L
  have hF : IsAddFundamentalDomain L (ZSpan.fundamentalDomain (bL.ofZLatticeBasis ℝ L)) volume :=
    ZLattice.isAddFundamentalDomain bL volume
  have hle : volume (ZSpan.fundamentalDomain u) ≤ volume (ZSpan.fundamentalDomain (bL.ofZLatticeBasis ℝ L)) := by
    by_contra! hlt
    let : MeasurableVAdd L E := inferInstanceAs (MeasurableVAdd L.toAddSubgroup E)
    let : VAddInvariantMeasure L E volume := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E volume)
    obtain ⟨p, q, hpq, hdis⟩ := exists_pair_mem_lattice_not_disjoint_vadd hF
      (ZSpan.fundamentalDomain_measurableSet u).nullMeasurableSet hlt
    obtain ⟨z, ⟨x, hx, hpx⟩, y, hy, hqy⟩ := Set.not_disjoint_iff.mp hdis
    change (p : E) + x = z at hpx; change (q : E) + y = z at hqy
    have hdiff : x - y = (q : E) - p := (sub_eq_sub_iff_add_eq_add).mpr ((add_comm _ _).trans (hpx.trans hqy.symm))
    exact hpq (Subtype.ext (add_right_cancel (hpx.trans (hqy.symm.trans (congrArg ((q : E) + ·) (hsep x hx y hy (hdiff ▸ L.sub_mem q.2 p.2)).symm)))))
  have hbound : volume.real (ZSpan.fundamentalDomain u) ≤ ZLattice.covolume L := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hF]
    exact ENNReal.toReal_mono (ZSpan.fundamentalDomain_isBounded (bL.ofZLatticeBasis ℝ L)).measure_lt_top.ne hle
  have hunit : volume.real (ZSpan.fundamentalDomain c.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped c.toBasis volume)]
    change (volume (parallelepiped c)).toReal = 1
    rw [c.volume_parallelepiped, ENNReal.toReal_one]
  rw [ZSpan.measureReal_fundamentalDomain u volume c.toBasis, hunit, mul_one] at hbound
  change |c.toBasis.det (c.toBasis.unitsSMul _)| ≤ _ at hbound
  rw [Basis.det_unitsSMul_self] at hbound; simp only [Units.val_mk0] at hbound
  rw [abs_of_pos (Finset.prod_pos fun i _ => hr i)] at hbound
  simp only [r, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hbound
  exact ((div_le_iff₀ (pow_pos hnR n)).mp hbound).trans_eq (mul_comm _ _)

private lemma field_basis_mul_product_le {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] (b : Basis ι F K) (p q : ι) (hpq : p ≠ q) (hp : b p = 1)
    (N : K → ℝ) (hN : ∀ x, 0 ≤ N x) (hmul : ∀ x y, N (x * y) ≤ N x * N y) (hunit : 1 ≤ N (b p))
    (hminimum : ∀ i j : {i : ι // i ≠ p ∧ i ≠ q}, b.coord q (b i * b j) ≠ 0 → N (b q) ≤ N (b i * b j)) :
    N (b q) ^ Fintype.card ι ≤ (∏ i, N (b i)) ^ 2 := by
  let ℓ := b.coord q; let μ := b.coord p
  let W : Submodule F K := LinearMap.ker ℓ ⊓ LinearMap.ker μ
  have hℓ : ℓ ≠ 0 := fun h => by simpa [ℓ] using LinearMap.congr_fun h (b q)
  have hℓ1 : ℓ 1 = 0 := by rw [← hp]; simp [ℓ, Basis.coord_apply, hpq]
  have hμ1 : μ 1 = 1 := by rw [← hp]; simp [μ, Basis.coord_apply]
  have hWspan : span F (Set.range (fun i : {i : ι // i ≠ p ∧ i ≠ q} ↦ b i)) = W := by
    rw [show Set.range (fun i : {i : ι // i ≠ p ∧ i ≠ q} ↦ b i) = b '' {i : ι | i ≠ p ∧ i ≠ q} by ext; simp]
    ext x; rw [b.mem_span_image]
    change (↑(b.repr x).support ⊆ {i : ι | i ≠ p ∧ i ≠ q}) ↔ b.repr x q = 0 ∧ b.repr x p = 0
    exact ⟨fun hx => ⟨by_contra fun hq => (hx (Finsupp.mem_support_iff.mpr hq)).2 rfl,
        by_contra fun hp' => (hx (Finsupp.mem_support_iff.mpr hp')).1 rfl⟩,
      fun ⟨hq, hp'⟩ i hi => ⟨fun h => Finsupp.mem_support_iff.mp hi (h ▸ hp'),
        fun h => Finsupp.mem_support_iff.mp hi (h ▸ hq)⟩⟩
  let bm : Basis {i : ι // i ≠ p ∧ i ≠ q} F W :=
    (Basis.span (b.linearIndependent.comp (fun i : {i : ι // i ≠ p ∧ i ≠ q} ↦ (i : ι))
      Subtype.val_injective)).map (LinearEquiv.ofEq _ _ hWspan)
  have hbm (i : {i : ι // i ≠ p ∧ i ≠ q}) : (bm i : K) = b i := by simp [bm]
  let B : LinearMap.BilinForm F W :=
    LinearMap.mk₂ F (fun a c => ℓ ((a : K) * (c : K)))
      (by intros; simp [add_mul]) (by intros; simp) (by intros; simp [mul_add]) (by intros; simp)
  have hl (a : W) (ha : ∀ c, B a c = 0) : a = 0 := by
    by_contra hn
    have ha0 : (a : K) ≠ 0 := fun h => hn (Subtype.ext h)
    have hℓa : ℓ a = 0 := a.2.1; have hμa : μ a = 0 := a.2.2
    have hex : ∃ c : K, ℓ c = 0 ∧ ℓ ((a : K) * c) ≠ 0 := by
      by_contra! h
      obtain ⟨z, hz⟩ : ∃ z : K, ℓ z ≠ 0 := by by_contra! hz; exact hℓ (LinearMap.ext hz)
      let u : K := (ℓ z)⁻¹ • z
      have hu : ℓ u = 1 := by simp [u, hz]
      let k : F := ℓ ((a : K) * u)
      have hkt (t : K) : ℓ ((a : K) * t) = k * ℓ t := by
        have ht := h (t - ℓ t • u) (by simp [hu])
        rw [mul_sub, mul_smul_comm, map_sub, map_smul] at ht
        exact (sub_eq_zero.mp ht).trans (mul_comm _ _)
      have haeq : (a : K) = algebraMap F K k := by
        by_contra hne
        have h0 : ℓ (((a : K) - algebraMap F K k) * (((a : K) - algebraMap F K k)⁻¹ * u)) = 0 := by
          rw [sub_mul, ← Algebra.smul_def, map_sub, map_smul, hkt]; simp
        rw [mul_inv_cancel_left₀ (sub_ne_zero.mpr hne), hu] at h0; exact one_ne_zero h0
      rw [haeq, Algebra.algebraMap_eq_smul_one, map_smul, hμ1, smul_eq_mul, mul_one] at hμa
      exact ha0 (by rw [haeq, hμa, map_zero])
    obtain ⟨c, hc, hac⟩ := hex
    have hne : ℓ ((a : K) * (c - μ c • (1 : K))) ≠ 0 := by
      simpa only [mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, hℓa, smul_zero, sub_zero] using hac
    exact hne (ha ⟨c - μ c • (1 : K), by simp [hc, hℓ1], by simp [hμ1]⟩)
  have hdet : (LinearMap.BilinForm.toMatrix bm B).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bm).mp
      ⟨hl, fun c hc => hl c fun a => by simpa only [B, LinearMap.mk₂_apply, mul_comm] using hc a⟩
  have hperm : ∃ σ : Equiv.Perm {i : ι // i ≠ p ∧ i ≠ q}, ∀ i, (LinearMap.BilinForm.toMatrix bm B) (σ i) i ≠ 0 := by
    by_contra! h; apply hdet; rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    obtain ⟨i, hi⟩ := h σ
    rw [Finset.prod_eq_zero (f := fun j => (LinearMap.BilinForm.toMatrix bm B) (σ j) j) (Finset.mem_univ i) hi, smul_zero]
  obtain ⟨σ, hσ⟩ := hperm
  have hs (i : ι) : i ∈ (Finset.univ.erase p).erase q ↔ i ≠ p ∧ i ≠ q := by simp [and_comm]
  have hq : q ∈ Finset.univ.erase p := by simp [hpq.symm]
  have hcard : Fintype.card {i : ι // i ≠ p ∧ i ≠ q} + 2 = Fintype.card ι := by
    rw [Fintype.card_of_subtype _ hs]
    have := Finset.card_erase_add_one hq; have := Finset.card_erase_add_one (Finset.mem_univ p)
    simpa only [Finset.card_univ] using (show ((Finset.univ.erase p).erase q).card + 2 = Finset.univ.card by omega)
  have hmid : N (b q) ^ Fintype.card {i : ι // i ≠ p ∧ i ≠ q} ≤ (∏ i : {i : ι // i ≠ p ∧ i ≠ q}, N (b i)) ^ 2 := calc
    _ = ∏ _i : {i : ι // i ≠ p ∧ i ≠ q}, N (b q) := by simp
    _ ≤ ∏ i : {i : ι // i ≠ p ∧ i ≠ q}, N (b (σ i)) * N (b i) :=
        Finset.prod_le_prod₀ (fun _ _ => hN _) fun i _ =>
          (hminimum (σ i) i (by simpa only [LinearMap.BilinForm.toMatrix_apply, B, LinearMap.mk₂_apply, hbm] using hσ i)).trans
            (hmul _ _)
    _ = (∏ i : {i : ι // i ≠ p ∧ i ≠ q}, N (b i)) ^ 2 := by
        rw [Finset.prod_mul_distrib, Equiv.prod_comp σ (fun i : {i : ι // i ≠ p ∧ i ≠ q} => N (b i)), sq]
  have hpair : N (b q) ^ Fintype.card ι ≤ (N (b q) * ∏ i : {i : ι // i ≠ p ∧ i ≠ q}, N (b i)) ^ 2 := by
    rw [← hcard, pow_add]
    exact (mul_le_mul_of_nonneg_right hmid (sq_nonneg _)).trans_eq (by ring)
  have hprod : 0 ≤ N (b q) * ∏ i : {i : ι // i ≠ p ∧ i ≠ q}, N (b i) :=
    mul_nonneg (hN _) (Finset.prod_nonneg fun _ _ => hN _)
  have hfull : N (b q) * ∏ i : {i : ι // i ≠ p ∧ i ≠ q}, N (b i) ≤ ∏ i, N (b i) := by
    rw [show ∏ i, N (b i) = N (b p) * (N (b q) * ∏ i : {i : ι // i ≠ p ∧ i ≠ q}, N (b i)) by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => N (b i)) (Finset.mem_univ p),
        ← Finset.mul_prod_erase _ (fun i => N (b i)) hq, Finset.prod_subtype _ hs]]
    exact le_mul_of_one_le_left hprod hunit
  exact hpair.trans (pow_le_pow_left₀ hprod hfull 2)

open Classical in
theorem exists_numberField_short_basis (K : Type*) [Field K] [NumberField K]
    (hd : 2 ≤ Module.finrank ℚ K) :
    ∃ b : Basis (Fin (Module.finrank ℚ K)) ℝ (mixedEmbedding.euclidean.mixedSpace K),
      (∀ i, b i ∈ mixedEmbedding.euclidean.integerLattice K) ∧
      ∀ i, ‖b i‖ ≤ (Module.finrank ℚ K : ℝ) ^ 3 * |(discr K : ℝ)| ^ (1 / (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Module.finrank ℚ K = n + 2 := ⟨Module.finrank ℚ K - 2, by omega⟩
  rw [hn]; simp only [Nat.cast_add, Nat.cast_ofNat]
  let E := mixedEmbedding.euclidean.mixedSpace K
  let L : Submodule ℤ E := mixedEmbedding.euclidean.integerLattice K
  let w : E := euclideanNumberFieldEmbedding K 1
  have hwL : w ∈ L := euclideanNumberFieldEmbedding_mem_integerLattice K 1
  have hw0 : w ≠ 0 := (map_ne_zero (euclideanNumberFieldEmbedding K)).mpr one_ne_zero
  have hEdim : Module.finrank ℝ E = n + 2 := by rw [mixedEmbedding.euclidean.finrank, hn]
  have hshort (U : Submodule ℝ E) (hU : U ≠ ⊤) : ∃ v : E, v ∈ L ∧ v ∉ U ∧ ∀ x : E, x ∈ L → x ∉ U → ‖v‖ ≤ ‖x‖ := by
    obtain ⟨x₀, hx₀, hx₀U⟩ : ∃ x : E, x ∈ L ∧ x ∉ U := by_contra fun h => by
      push Not at h; exact hU (top_le_iff.mp (IsZLattice.span_top (K := ℝ) (L := L) ▸ span_le.mpr h))
    let S : Set E := {x | x ∈ L ∧ x ∉ U ∧ ‖x‖ ≤ ‖x₀‖}
    have : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    have hfinite : S.Finite := (Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      (Metric.isBounded_closedBall (x := (0 : E)) (r := ‖x₀‖))
      L.toAddSubgroup.isClosed_of_discreteTopology).subset fun _ hx => ⟨by simpa using hx.2.2, hx.1⟩
    obtain ⟨v, hv, hmin⟩ := Set.exists_min_image S norm hfinite ⟨x₀, hx₀, hx₀U, le_rfl⟩
    exact ⟨v, hv.1, hv.2.1, fun x hx hxU => if hh : ‖x‖ ≤ ‖x₀‖ then hmin x ⟨hx, hxU, hh⟩ else hv.2.2.trans (le_of_not_ge hh)⟩
  have hfam : ∀ k, k + 1 ≤ Module.finrank ℝ E →
      ∃ v : Fin (k + 1) → E, LinearIndependent ℝ v ∧ v 0 = w ∧ (∀ i, v i ∈ L) ∧
        ∀ i, i ≠ 0 → ∀ x, x ∈ L → x ∉ span ℝ (v '' Set.Iio i) → ‖v i‖ ≤ ‖x‖ := fun k => by
    induction k with
    | zero =>
      intro _; let : Subsingleton (Fin 1) := Fin.subsingleton_iff_le_one.mpr le_rfl
      exact ⟨fun _ => w, (linearIndependent_subsingleton_index_iff _).mpr fun _ => hw0, rfl,
        fun _ => hwL, fun i hi => (hi (Subsingleton.elim _ _)).elim⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, hli, hv0, hvL, hvmin⟩ := ih (by omega)
      obtain ⟨x, hxL, hxU, hmin⟩ := hshort (span ℝ (Set.range v)) fun he => by
        have := finrank_span_eq_card hli; rw [he, finrank_top, Fintype.card_fin] at this; omega
      have hcast (j : Fin (k + 1)) : Fin.snoc v x '' Set.Iio j.castSucc = v '' Set.Iio j := by
        rw [← Fin.image_castSucc_Iio, Set.image_image]; simp only [Fin.snoc_castSucc]
      have hlast : Fin.snoc v x '' Set.Iio (Fin.last (k + 1)) = Set.range v := by
        rw [show Set.Iio (Fin.last (k + 1)) = Set.range Fin.castSucc from Set.ext fun _ => by simp [Fin.range_castSucc, Fin.lt_def],
          ← Set.range_comp, Fin.snoc_comp_castSucc]
      refine ⟨Fin.snoc v x, hli.finSnoc hxU, by simpa using hv0,
        Fin.lastCases (by simpa using hxL) fun j => by simpa using hvL j,
        Fin.lastCases (fun _ => by simpa only [Fin.snoc_last, hlast] using hmin) fun j hj => by
          simpa only [Fin.snoc_castSucc, hcast] using fun y hy hyU => hvmin j (fun hz => hj (by simp [hz])) y hy hyU⟩
  obtain ⟨v0, hli0, hv0_eq, hv0L, hv0min⟩ := hfam (n + 1) (by omega)
  let b := basisOfLinearIndependentOfCardEqFinrank' v0 hli0 (by simpa using hEdim.symm)
  have hb_coe : (b : Fin (n + 2) → E) = v0 := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hb0 : b 0 = w := by rw [hb_coe]; exact hv0_eq
  have hbL (i) : b i ∈ L := by rw [hb_coe]; exact hv0L i
  have hbmin {i} (hi : i ≠ 0) {x} (hx : x ∈ L) (hxU : x ∉ span ℝ (b '' Set.Iio i)) : ‖b i‖ ≤ ‖x‖ := by
    rw [hb_coe] at hxU ⊢; exact hv0min i hi x hx hxU
  have hD : 1 ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hcov : ZLattice.covolume L ≤ Real.sqrt |(discr K : ℝ)| := by
    change ZLattice.covolume (mixedEmbedding.euclidean.integerLattice K) ≤ _
    rw [euclidean_integerLattice_covolume]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have hwbound : ‖w‖ ≤ Real.sqrt (n + 2 : ℕ) := by simpa only [hn] using euclideanNumberFieldEmbedding_one_norm_le K
  let a : Fin (n + 2) → ℝ := fun i => if i = 0 then 1 else ‖b i‖
  have hlower (x : E) (hx : x ∈ L) (hx0 : x ≠ 0) : (1 : ℝ) ≤ ‖x‖ := one_le_euclidean_integerLattice_norm K hx hx0
  have hprod : (∏ i, ‖b i‖) ≤ Real.sqrt (n + 2 : ℕ) * ((n + 2 : ℕ) : ℝ) ^ (n + 2) * Real.sqrt |(discr K : ℝ)| := by
    let c := gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b
    have hc : (c : Fin (n + 2) → E) = gramSchmidtNormed ℝ b := funext fun i =>
      gramSchmidtOrthonormalBasis_apply _ fun he => by
        have := gramSchmidtNormed_unit_length i b.linearIndependent; rw [he, norm_zero] at this; norm_num at this
    have hflag (i) : span ℝ (c '' Set.Iio i) = span ℝ (b '' Set.Iio i) := by rw [hc, span_gramSchmidtNormed, span_gramSchmidt_Iio]
    have ha_pos (i) : 0 < a i := by dsimp only [a]; split_ifs; exacts [zero_lt_one, norm_pos_iff.mpr (b.linearIndependent.ne_zero i)]
    have ha_mono : Monotone a := fun i j hij => by
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · simp [a, hi, hj]
        · simpa [a, hi, hj] using hlower (b j) (hbL j) (b.linearIndependent.ne_zero j)
      · have hj : j ≠ 0 := fun hz => hi (le_antisymm (hz ▸ hij) (Fin.zero_le i))
        simp only [a, ite_eq_right hi, ite_eq_right hj]
        exact hbmin hi (hbL j) (b.linearIndependent.notMem_span_image (not_lt_of_ge hij))
    have ha_out (i) (x) (hx : x ∈ L) (hxU : x ∉ span ℝ (c '' Set.Iio i)) : a i ≤ ‖x‖ := by
      rw [hflag] at hxU
      by_cases hi : i = 0
      · rw [show a i = 1 by simp [a, hi]]; exact hlower x hx fun hz => hxU (hz ▸ Submodule.zero_mem _)
      · rw [show a i = ‖b i‖ by simp [a, hi]]; exact hbmin hi hx hxU
    have hp := lattice_flag_minima_product_le (by omega) L c a ha_pos ha_mono ha_out
    have hpa : (∏ i, ‖b i‖) = ‖w‖ * ∏ i, a i := by
      conv_lhs => rw [Fin.prod_univ_succ]
      conv_rhs => rw [Fin.prod_univ_succ]
      simp only [a, Fin.succ_ne_zero, ↓reduceIte, hb0, one_mul]
    rw [hpa]
    exact (mul_le_mul_of_nonneg_left hp (norm_nonneg w)).trans <|
      (show ‖w‖ * (((n + 2 : ℕ) : ℝ) ^ (n + 2) * ZLattice.covolume L) =
          ‖w‖ * ((n + 2 : ℕ) : ℝ) ^ (n + 2) * ZLattice.covolume L by ring).trans_le <|
        mul_le_mul (mul_le_mul_of_nonneg_right hwbound (by positivity)) hcov (ZLattice.covolume_pos L _).le (by positivity)
  have hmin_pow : ‖b (Fin.last (n + 1))‖ ^ (n + 2) ≤ (∏ i, ‖b i‖) ^ 2 := by
    choose v hv using fun i => (mem_euclidean_integerLattice_iff K (b i)).mp (hbL i)
    have hqi : LinearIndependent ℚ (fun i => (v i : K)) := LinearIndependent.of_comp (euclideanNumberFieldLinearMap K)
      (by simpa only [Function.comp_def, euclideanNumberFieldLinearMap_apply, hv] using b.linearIndependent.restrict_scalars' ℚ)
    let q := basisOfLinearIndependentOfCardEqFinrank' (fun i => (v i : K)) hqi
      ((Module.finrank_eq_card_basis b).symm.trans (mixedEmbedding.euclidean.finrank K))
    have hq (i) : q i = (v i : K) := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ hqi _) i
    have hmap (i) : euclideanNumberFieldEmbedding K (q i) = b i := (congrArg (euclideanNumberFieldEmbedding K) (hq i)).trans (hv i)
    have hpq : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := fun he => by simpa using congrArg Fin.val he
    have hq0 : q 0 = 1 := euclideanNumberFieldEmbedding_injective K (by rw [hmap, hb0])
    simpa only [Fintype.card_fin, hmap] using field_basis_mul_product_le q 0 (Fin.last (n + 1))
      hpq hq0 (fun x => ‖euclideanNumberFieldEmbedding K x‖) (fun _ => norm_nonneg _)
      (euclideanNumberFieldEmbedding_norm_mul_le K)
      (hq0 ▸ one_le_euclidean_norm_integer K (x := 1) one_ne_zero)
      fun i j hij => by
        rw [hmap]
        refine hbmin hpq.symm
          (by simpa only [hq, RingOfIntegers.coe_eq_algebraMap, map_mul] using
            euclideanNumberFieldEmbedding_mem_integerLattice K (v i * v j)) fun hmem => ?_
        have hrepr : b.repr (euclideanNumberFieldEmbedding K (q i * q j)) (Fin.last (n + 1)) =
            (q.repr (q i * q j) (Fin.last (n + 1)) : ℝ) :=
          congrArg (fun f => f (q i * q j)) (q.ext fun k => by
            change b.repr (euclideanNumberFieldEmbedding K (q k)) (Fin.last (n + 1)) = ((q.repr (q k) (Fin.last (n + 1)) : ℚ) : ℝ)
            rw [hmap, Basis.repr_self, Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
            split_ifs <;> norm_num :
            ((b.coord (Fin.last (n + 1))).restrictScalars ℚ).comp (euclideanNumberFieldLinearMap K) =
              (Algebra.linearMap ℚ ℝ).comp (q.coord (Fin.last (n + 1))))
        exact (by simp : Fin.last (n + 1) ∉ Set.Iio (Fin.last (n + 1)))
          (b.repr_support_subset_of_mem_span _ hmem (Finsupp.mem_support_iff.mpr (by rw [hrepr]; exact_mod_cast hij)))
  have hmR : (0 : ℝ) < (n + 2 : ℕ) := by positivity
  have hm1 : (1 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
  have hlast : ‖b (Fin.last (n + 1))‖ ≤ (n + 2 : ℝ) ^ 3 * |(discr K : ℝ)| ^ (1 / (n + 2 : ℝ)) := by
    have hsq := (sq_le_sq₀ (Finset.prod_nonneg fun i _ => norm_nonneg (b i)) (by positivity)).mpr hprod
    have hsq' : (∏ i, ‖b i‖) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) ^ (2 * (n + 2) + 1) * |(discr K : ℝ)| := by
      convert hsq using 1
      rw [mul_pow, mul_pow, Real.sq_sqrt hmR.le, Real.sq_sqrt (abs_nonneg _), pow_succ, pow_mul]; ring
    refine le_of_pow_le_pow_left₀ (by omega : n + 2 ≠ 0) (by positivity) ?_
    rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast (abs_nonneg _),
      show 1 / ((n : ℝ) + 2) * ↑(n + 2) = 1 by push_cast; field_simp, Real.rpow_one]
    exact hmin_pow.trans (hsq'.trans (mul_le_mul_of_nonneg_right
      (by push_cast at hm1 ⊢; exact pow_le_pow_right₀ hm1 (by omega)) (abs_nonneg _)))
  refine ⟨b, hbL, fun i => ?_⟩
  by_cases hi : i = 0
  · rw [hi, hb0]
    refine hwbound.trans <| ((sq_le_sq₀ (Real.sqrt_nonneg _) hmR.le).mp
      (by rw [Real.sq_sqrt hmR.le]; nlinarith)).trans ?_
    have hcube : ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 3 := by simpa using pow_le_pow_right₀ hm1 (by omega : 1 ≤ 3)
    have hroot : 1 ≤ |(discr K : ℝ)| ^ (1 / ((n : ℝ) + 2)) := Real.one_le_rpow hD (by positivity)
    push_cast at hcube ⊢
    nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 2) ^ 3 by positivity]
  · exact (hbmin hi (hbL _) (b.linearIndependent.notMem_span_image (not_lt_of_ge (Fin.le_last i)))).trans hlast

end
end CCDN
