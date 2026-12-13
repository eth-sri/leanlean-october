/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GaussianFields.WhiteNoise.Haar
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public noncomputable section

namespace GaussianFields

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

/-!
# GaussianFields multidimensional Haar packets

Port of the corresponding GaussianFields source module.
-/

/-- The tensor-product Haar packet on `R^d`. -/
def haarPacket {d : Nat} (idx : HaarIndex d) : Vec d → ℝ :=
  fun x => ∏ r : Fin d, haar1D idx.scale (idx.cell r) (idx.signature r) (x r)

/-- The child cell selected by a Boolean left/right side vector. -/
def haarChildCell {d : Nat} (cell : Fin d → ℤ) (side : Fin d → Bool) : Fin d → ℤ :=
  fun r => (2 : ℤ) * cell r + if side r then 1 else 0

/-- The coefficient of a parent packet in the tensor expansion of a father child. -/
def haarChildCoefficient {d : Nat}
    (side signature : Fin d → Bool) : ℝ :=
  ∏ r : Fin d,
    (Real.sqrt 2)⁻¹ * (if side r && signature r then (-1 : ℝ) else 1)

/-- The dyadic box in `R^d` associated with scale `j` and integer cell `cell`. -/
def dyadicBox {d : Nat} (j : ℤ) (cell : Fin d → ℤ) : Set (Vec d) :=
  Set.pi Set.univ fun r => dyadicInterval j (cell r)

theorem measurableSet_dyadicBox {d : Nat} (j : ℤ) (cell : Fin d → ℤ) :
    MeasurableSet (dyadicBox j cell) := by
  exact MeasurableSet.pi Set.countable_univ fun r _ => by exact measurableSet_Ico

theorem volume_dyadicBox_ne_top {d : Nat} (j : ℤ) (cell : Fin d → ℤ) :
    volume (dyadicBox j cell) ≠ ∞ := by
  unfold dyadicBox dyadicInterval
  rw [Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top fun r _ => ENNReal.ofReal_ne_top

@[fun_prop]
theorem measurable_haarPacket {d : Nat} (idx : HaarIndex d) :
    Measurable (haarPacket idx) := by
  unfold haarPacket
  fun_prop

theorem haarPacket_sq {d : Nat} (idx : HaarIndex d) (x : Vec d) :
    haarPacket idx x ^ 2 =
      ∏ r : Fin d, haar1D idx.scale (idx.cell r) (idx.signature r) (x r) ^ 2 := by
  unfold haarPacket
  rw [pow_two, ← Finset.prod_mul_distrib]
  ring_nf

theorem memLp_haarPacket {d : Nat} (idx : HaarIndex d) :
    MemLp (haarPacket idx) 2 volume := by
  rw [memLp_two_iff_integrable_sq]
  · have hprod :
        Integrable
          (fun x : Vec d =>
            ∏ r : Fin d, haar1D idx.scale (idx.cell r) (idx.signature r) (x r) ^ 2)
          volume := by
      rw [MeasureTheory.volume_pi]
      exact MeasureTheory.Integrable.fintype_prod
       
       
        (fun r => integrable_haar1D_sq idx.scale _ _)
    refine hprod.congr (ae_of_all _ ?_)
    intro x
    exact (haarPacket_sq idx x).symm
  · fun_prop

/-- The tensor-product Haar packet as an `L²(R^d)` vector. -/
def haarPacketLp {d : Nat} (idx : HaarIndex d) :
    Lp ℝ 2 (volume : Measure (Vec d)) :=
  (memLp_haarPacket idx).toLp (haarPacket idx)

theorem inner_haarPacketLp_eq_integral {d : Nat} (idx₁ idx₂ : HaarIndex d) :
    ⟪haarPacketLp idx₁, haarPacketLp idx₂⟫_ℝ =
      ∫ x : Vec d, haarPacket idx₁ x * haarPacket idx₂ x ∂volume := by
  rw [haarPacketLp, haarPacketLp, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_haarPacket idx₁).coeFn_toLp,
    (memLp_haarPacket idx₂).coeFn_toLp] with x hx₁ hx₂
  simp [hx₁, hx₂, mul_comm]

private theorem coeFn_finset_sum_lp_real {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      exact hx
  | insert i s hi ih =>
      filter_upwards [Lp.coeFn_add (f i) _, ih] with x hadd hsum
      rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, Pi.add_apply, hsum]

theorem haarPacketLp_child_father_refine {d : Nat} (j : ℤ)
    (cell : Fin d → ℤ) (side : Fin d → Bool) :
    haarPacketLp
        { scale := j + 1
          cell := haarChildCell cell side
          signature := fun _ => false } =
      ∑ signature : Fin d → Bool,
        haarChildCoefficient side signature •
          haarPacketLp { scale := j, cell := cell, signature := signature } := by
  refine Lp.ext ?_
  let child : HaarIndex d :=
    { scale := j + 1
      cell := haarChildCell cell side
      signature := fun _ => false }
  let parent : (Fin d → Bool) → HaarIndex d :=
    fun signature => { scale := j, cell := cell, signature := signature }
  filter_upwards [(memLp_haarPacket child).coeFn_toLp,
    coeFn_finset_sum_lp_real (Finset.univ : Finset (Fin d → Bool))
      (fun signature =>
        haarChildCoefficient side signature • haarPacketLp (parent signature)),
    ae_all_iff.2 fun signature =>
      Lp.coeFn_smul (haarChildCoefficient side signature) (haarPacketLp (parent signature)),
    ae_all_iff.2 fun signature => (memLp_haarPacket (parent signature)).coeFn_toLp] with
    x hchild hsum hsmul hparent
  erw [hchild, hsum]
  simp_rw [hsmul]
  change _ =
    ∑ signature : Fin d → Bool,
      haarChildCoefficient side signature * (haarPacketLp (parent signature)) x
  unfold haarPacketLp
  simp_rw [hparent]
  change haarPacket
      { scale := j + 1
        cell := haarChildCell cell side
        signature := fun _ => false } x =
    ∑ signature : Fin d → Bool,
      haarChildCoefficient side signature *
        haarPacket { scale := j, cell := cell, signature := signature } x
  unfold haarPacket haarChildCell haarChildCoefficient
  simp_rw [haar1D_child_father_refine_bool]
  rw [Finset.prod_univ_sum]
  congr
  ext signature
  rw [← Finset.prod_mul_distrib]

theorem integral_haarPacket_mul_product {d : Nat} (idx₁ idx₂ : HaarIndex d) :
    ∫ x : Vec d, haarPacket idx₁ x * haarPacket idx₂ x ∂volume =
      ∏ r : Fin d,
        ∫ y : ℝ,
          haar1D idx₁.scale (idx₁.cell r) (idx₁.signature r) y *
            haar1D idx₂.scale (idx₂.cell r) (idx₂.signature r) y ∂volume := by
  trans ∫ x : Vec d,
    ∏ r : Fin d,
      haar1D idx₁.scale (idx₁.cell r) (idx₁.signature r) (x r) *
        haar1D idx₂.scale (idx₂.cell r) (idx₂.signature r) (x r) ∂volume
  · refine integral_congr_ae (ae_of_all _ ?_)
    intro x
    change _ * _ =
      ∏ r : Fin d,
        haar1D idx₁.scale (idx₁.cell r) (idx₁.signature r) (x r) *
          haar1D idx₂.scale (idx₂.cell r) (idx₂.signature r) (x r)
    unfold haarPacket
    rw [← Finset.prod_mul_distrib]
  exact MeasureTheory.integral_fintype_prod_volume_eq_prod
    (𝕜 := ℝ) (ι := Fin d) (E := fun _ => ℝ)
    (fun r y =>
      haar1D idx₁.scale (idx₁.cell r) (idx₁.signature r) y *
        haar1D idx₂.scale (idx₂.cell r) (idx₂.signature r) y)

theorem integral_haarPacket_mul_finer_of_signature_true_nat_succ {d : Nat}
    (idx₁ idx₂ : HaarIndex d) (n : ℕ)
    (hscale : idx₂.scale = idx₁.scale + (n + 1 : ℤ))
    {r : Fin d} (hsig : idx₂.signature r = true) :
    ∫ x : Vec d, haarPacket idx₁ x * haarPacket idx₂ x ∂volume = 0 := by
  rw [integral_haarPacket_mul_product idx₁ idx₂]
  apply Finset.prod_eq_zero (Finset.mem_univ r)
  rw [hscale, hsig]
  exact integral_haar1D_mul_finer_mother_nat_succ idx₁.scale
    _ _ _ n

theorem inner_haarPacketLp_finer_of_signature_true_nat_succ {d : Nat}
    (idx₁ idx₂ : HaarIndex d) (n : ℕ)
    (hscale : idx₂.scale = idx₁.scale + (n + 1 : ℤ))
    {r : Fin d} (hsig : idx₂.signature r = true) :
    ⟪haarPacketLp idx₁, haarPacketLp idx₂⟫_ℝ = 0 := by
  rw [inner_haarPacketLp_eq_integral]
  exact integral_haarPacket_mul_finer_of_signature_true_nat_succ idx₁ idx₂ n hscale hsig

theorem integral_haarPacket_mul_same_scale {d : Nat} (idx₁ idx₂ : HaarIndex d)
    (hscale : idx₁.scale = idx₂.scale) :
    ∫ x : Vec d, haarPacket idx₁ x * haarPacket idx₂ x ∂volume =
      ∏ r : Fin d,
        (if idx₁.cell r = idx₂.cell r then
          if idx₁.signature r = idx₂.signature r then 1 else 0
        else 0) := by
  trans ∫ x : Vec d,
    ∏ r : Fin d,
      haar1D idx₁.scale (idx₁.cell r) (idx₁.signature r) (x r) *
        haar1D idx₁.scale (idx₂.cell r) (idx₂.signature r) (x r) ∂volume
  · refine integral_congr_ae (ae_of_all _ ?_)
    intro x
    change _ * _ =
      ∏ r : Fin d,
        haar1D idx₁.scale (idx₁.cell r) (idx₁.signature r) (x r) *
          haar1D idx₁.scale (idx₂.cell r) (idx₂.signature r) (x r)
    unfold haarPacket
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    grind
  trans ∏ r : Fin d,
    ∫ y : ℝ,
      haar1D idx₁.scale (idx₁.cell r) (idx₁.signature r) y *
        haar1D idx₁.scale (idx₂.cell r) (idx₂.signature r) y ∂volume
  · exact MeasureTheory.integral_fintype_prod_volume_eq_prod
      (𝕜 := ℝ) (ι := Fin d) (E := fun _ => ℝ)
      (fun r y =>
        haar1D idx₁.scale (idx₁.cell r) (idx₁.signature r) y *
          haar1D idx₁.scale (idx₂.cell r) (idx₂.signature r) y)
  congr 1
  ext r
  exact integral_haar1D_mul_haar1D_same_scale idx₁.scale
    _ _ _ _

theorem prod_haarPacket_same_scale_inner_eq_ite {d : Nat} (idx₁ idx₂ : HaarIndex d)
    (hscale : idx₁.scale = idx₂.scale) :
    (∏ r : Fin d,
        (if idx₁.cell r = idx₂.cell r then
          if idx₁.signature r = idx₂.signature r then (1 : ℝ) else 0
        else 0)) =
      if idx₁ = idx₂ then 1 else 0 := by
  by_cases hidx : idx₁ = idx₂
  · subst idx₂
    simp
  · have hne : ∃ r : Fin d, idx₁.cell r ≠ idx₂.cell r ∨
        idx₁.signature r ≠ idx₂.signature r := by
      by_contra hnot
      push Not at hnot
      apply hidx
      have hcell := funext fun r => (hnot r).1
      have hsig := funext fun r => (hnot r).2
      cases idx₁
      cases idx₂
      simp at hscale hcell hsig ⊢
      exact ⟨hscale, hcell, hsig⟩
    rcases hne with ⟨r, hrcell | hrsig⟩
    · rw [ite_eq_right hidx]
      apply Finset.prod_eq_zero (Finset.mem_univ r)
      simp [hrcell]
    · rw [ite_eq_right hidx]
      apply Finset.prod_eq_zero (Finset.mem_univ r)
      simp [hrsig]

theorem integral_haarPacket_mul_same_scale_ite {d : Nat} (idx₁ idx₂ : HaarIndex d)
    (hscale : idx₁.scale = idx₂.scale) :
    ∫ x : Vec d, haarPacket idx₁ x * haarPacket idx₂ x ∂volume =
      if idx₁ = idx₂ then 1 else 0 := by
  exact integral_haarPacket_mul_same_scale idx₁ idx₂ hscale ▸ prod_haarPacket_same_scale_inner_eq_ite idx₁ idx₂ hscale

/-- Same-scale tensor Haar `L²` inner products reduce to equality of full packet indices. -/
theorem inner_haarPacketLp_same_scale {d : Nat} (idx₁ idx₂ : HaarIndex d)
    (hscale : idx₁.scale = idx₂.scale) :
    ⟪haarPacketLp idx₁, haarPacketLp idx₂⟫_ℝ =
      if idx₁ = idx₂ then 1 else 0 := by
  rw [haarPacketLp, haarPacketLp, MeasureTheory.L2.inner_def]
  refine Eq.trans ?_ (integral_haarPacket_mul_same_scale_ite idx₁ idx₂ hscale)
  refine integral_congr_ae ?_
  filter_upwards [(memLp_haarPacket idx₁).coeFn_toLp,
    (memLp_haarPacket idx₂).coeFn_toLp] with x hx₁ hx₂
  simp [hx₁, hx₂, mul_comm]

/-- The corrected tensor-product Haar wavelet packet. -/
def haarWaveletPacket {d : Nat} (idx : HaarWaveletIndex d) : Vec d → ℝ :=
  haarPacket idx.toHaarIndex

theorem exists_true_of_ne_false_signature {d : Nat} {signature : Fin d → Bool}
    (h : signature ≠ fun _ => false) :
    ∃ r : Fin d, signature r = true := by
  grind

theorem memLp_haarWaveletPacket {d : Nat} (idx : HaarWaveletIndex d) :
    MemLp (haarWaveletPacket idx) 2 volume := by
  exact memLp_haarPacket idx.toHaarIndex

/-- The corrected tensor-product Haar wavelet packet as an `L²(R^d)` vector. -/
def haarWaveletPacketLp {d : Nat} (idx : HaarWaveletIndex d) :
    Lp ℝ 2 (volume : Measure (Vec d)) :=
  (memLp_haarWaveletPacket idx).toLp (haarWaveletPacket idx)

theorem haarWaveletPacketLp_eq_haarPacketLp {d : Nat} (idx : HaarWaveletIndex d) :
    haarWaveletPacketLp idx = haarPacketLp idx.toHaarIndex :=
  rfl

theorem inner_haarWaveletPacketLp_finer_nat_succ {d : Nat}
    (idx₁ idx₂ : HaarWaveletIndex d) (n : ℕ)
    (hscale : idx₂.scale = idx₁.scale + (n + 1 : ℤ)) :
    ⟪haarWaveletPacketLp idx₁, haarWaveletPacketLp idx₂⟫_ℝ = 0 := by
  have integral_haarWaveletPacket_mul_finer_nat_succ :
      ∫ x : Vec d, haarWaveletPacket idx₁ x * haarWaveletPacket idx₂ x ∂volume = 0 := by
    rcases exists_true_of_ne_false_signature idx₂.signature.property with ⟨r, hsig⟩
    exact integral_haarPacket_mul_finer_of_signature_true_nat_succ
      idx₁.toHaarIndex idx₂.toHaarIndex n hscale hsig
  rw [haarWaveletPacketLp, haarWaveletPacketLp, MeasureTheory.L2.inner_def]
  refine Eq.trans ?_ (integral_haarWaveletPacket_mul_finer_nat_succ)
  refine integral_congr_ae ?_
  filter_upwards [(memLp_haarWaveletPacket idx₁).coeFn_toLp,
    (memLp_haarWaveletPacket idx₂).coeFn_toLp] with x hx₁ hx₂
  simp [hx₁, hx₂, mul_comm]

theorem exists_nat_succ_scale_gap {j₁ j₂ : ℤ} (h : j₁ < j₂) :
    ∃ n : ℕ, j₂ = j₁ + (n + 1 : ℤ) := by
  let m := (j₂ - j₁).toNat
  have hm_cast : m = j₂ - j₁ := by
    grind
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (by
    have hdiff_pos : 0 < j₂ - j₁ := sub_pos.mpr h
    have hdiff_cast_pos : 0 < (m : ℤ) := by
      bound
    exact_mod_cast hdiff_cast_pos))
  refine ⟨n, ?_⟩
  omega

theorem inner_haarWaveletPacketLp (d : Nat) (idx₁ idx₂ : HaarWaveletIndex d) :
    ⟪haarWaveletPacketLp idx₁, haarWaveletPacketLp idx₂⟫_ℝ =
      if idx₁ = idx₂ then 1 else 0 := by
  by_cases hscale_eq : idx₁.scale = idx₂.scale
  · have inner_haarWaveletPacketLp_same_scale :
        ⟪haarWaveletPacketLp idx₁, haarWaveletPacketLp idx₂⟫_ℝ =
          if idx₁ = idx₂ then 1 else 0 := by
      rw [haarWaveletPacketLp, haarWaveletPacketLp, MeasureTheory.L2.inner_def]
      trans ∫ x : Vec d, haarWaveletPacket idx₁ x * haarWaveletPacket idx₂ x ∂volume
      · refine integral_congr_ae ?_
        filter_upwards [(memLp_haarWaveletPacket idx₁).coeFn_toLp,
          (memLp_haarWaveletPacket idx₂).coeFn_toLp] with x hx₁ hx₂
        simp [hx₁, hx₂, mul_comm]
      erw [integral_haarPacket_mul_same_scale_ite idx₁.toHaarIndex idx₂.toHaarIndex hscale_eq]
      by_cases hidx : idx₁ = idx₂
      · simp [hidx]
      · have hraw : idx₁.toHaarIndex ≠ idx₂.toHaarIndex := by
          intro hraw
          exact hidx (HaarWaveletIndex.toHaarIndex_injective hraw)
        simp [hidx, hraw]
    rw [inner_haarWaveletPacketLp_same_scale]
  · have hlt_or_gt :=
      lt_or_gt_of_ne hscale_eq
    rw [ite_eq_right]
    · rcases hlt_or_gt with hlt | hgt
      · obtain ⟨n, hn⟩ := exists_nat_succ_scale_gap hlt
        exact inner_haarWaveletPacketLp_finer_nat_succ idx₁ idx₂ n hn
      · obtain ⟨n, hn⟩ := exists_nat_succ_scale_gap hgt
        rw [← inner_conj_symm]
        simp [inner_haarWaveletPacketLp_finer_nat_succ idx₂ idx₁ n hn]
    · grind

end GaussianFields

namespace GaussianFields

open Filter MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Topology symmDiff

/-!
# GaussianFields Haar basis indices and orthogonality

Port of the corresponding GaussianFields source module.
-/

instance instFact_two_ne_top_haarBasis : Fact (2 ≠ ∞) :=
  ⟨ENNReal.ofNat_ne_top⟩

/-- Nonnegative-scale tensor Haar wavelet indices. -/
abbrev HaarNonnegativeWaveletIndex (d : Nat) :=
  { idx : HaarWaveletIndex d // 0 ≤ idx.scale }

/-- The inhomogeneous Haar basis index: scale-zero father packets and all wavelets at scales
`j ≥ 0`. -/
inductive HaarBasisIndex (d : Nat) where
  | father (cell : Fin d → ℤ)
  | wavelet (idx : HaarNonnegativeWaveletIndex d)
deriving DecidableEq

instance instCountable_haarNonnegativeWaveletIndex (d : Nat) :
    Countable (HaarNonnegativeWaveletIndex d) := by
  infer_instance

instance instCountable_haarBasisIndex (d : Nat) :
    Countable (HaarBasisIndex d) := by
  classical
  exact (show Function.Injective
      (fun idx =>
        match idx with
        | HaarBasisIndex.father cell => Sum.inl cell
        | HaarBasisIndex.wavelet idx => Sum.inr idx) by
    intro idx idx' hidx
    grind).countable

instance instEncodable_haarBasisIndex (d : Nat) :
    Encodable (HaarBasisIndex d) :=
  Encodable.ofCountable _

/-- The raw all-father Haar packet index at scale zero. -/
def haarFatherPacketIndex {d : Nat} (cell : Fin d → ℤ) : HaarIndex d where
  scale := 0
  cell := cell
  signature := fun _ => false

/-- The scale-zero father packet as an `L²(R^d)` vector. -/
def haarFatherPacketLp {d : Nat} (cell : Fin d → ℤ) :
    Lp ℝ 2 (volume : Measure (Vec d)) :=
  haarPacketLp (haarFatherPacketIndex cell)

/-- The inhomogeneous Haar basis vector associated to an index. -/
def haarBasisLp {d : Nat} :
    HaarBasisIndex d → Lp ℝ 2 (volume : Measure (Vec d))
  | HaarBasisIndex.father cell => haarFatherPacketLp cell
  | HaarBasisIndex.wavelet idx => haarWaveletPacketLp idx.1

theorem inner_haarFatherPacketLp_haarWaveletPacketLp {d : Nat}
    (cell : Fin d → ℤ) (idx : HaarNonnegativeWaveletIndex d) :
    ⟪haarFatherPacketLp cell, haarWaveletPacketLp idx.1⟫_ℝ = 0 := by
  rw [haarWaveletPacketLp_eq_haarPacketLp]
  by_cases hzero : idx.1.scale = 0
  · simpa [haarFatherPacketLp, show haarFatherPacketIndex cell ≠ (idx.1).toHaarIndex by
      intro hidx
      exact (idx.1).signature.2 (by
        funext r
        simpa [haarFatherPacketIndex, HaarWaveletIndex.toHaarIndex] using congrArg (·.signature r) hidx)] using inner_haarPacketLp_same_scale
      (haarFatherPacketIndex cell) idx.1.toHaarIndex (by
        simp [haarFatherPacketIndex, HaarWaveletIndex.toHaarIndex, hzero])
  · obtain ⟨n, hn⟩ := exists_nat_succ_scale_gap (lt_of_le_of_ne idx.2 (Ne.symm hzero))
    rcases exists_true_of_ne_false_signature idx.1.signature.property with ⟨r, hsig⟩
    exact inner_haarPacketLp_finer_of_signature_true_nat_succ
      _ _ n (by assumption) hsig

/-- The inhomogeneous Haar system is orthonormal in `L²(R^d)`. -/
theorem orthonormal_haarBasisLp (d : Nat) :
    Orthonormal ℝ (haarBasisLp : HaarBasisIndex d → Lp ℝ 2 volume) := by
  classical
  rw [orthonormal_iff_ite]
  intro idx₁ idx₂
  /- Inner products in the inhomogeneous Haar system are Kronecker deltas. -/
  cases idx₁ with
  | father cell₁ =>
      cases idx₂ with
      | father cell₂ =>
          simpa [haarBasisLp] using (by
              simpa [haarFatherPacketLp, haarFatherPacketIndex] using inner_haarPacketLp_same_scale
                (haarFatherPacketIndex cell₁) (haarFatherPacketIndex cell₂) rfl)
      | wavelet idx₂ =>
          rw [ite_eq_right]
          · exact inner_haarFatherPacketLp_haarWaveletPacketLp cell₁ idx₂
          · intro h
            cases h
  | wavelet idx₁ =>
      cases idx₂ with
      | father cell₂ =>
          rw [ite_eq_right]
          · change ⟪haarWaveletPacketLp idx₁.1, haarFatherPacketLp cell₂⟫_ℝ = 0
            rw [← inner_conj_symm]
            simp [inner_haarFatherPacketLp_haarWaveletPacketLp]
          · intro h
            cases h
      | wavelet idx₂ =>
          rw [haarBasisLp]
          have h := inner_haarWaveletPacketLp d idx₁.1 idx₂.1
          by_cases hidx : idx₁ = idx₂
          · subst idx₂
            simpa [haarBasisLp] using h
          · have hval : idx₁.1 ≠ idx₂.1 := by
              intro hval
              exact hidx (Subtype.ext hval)
            simp [hidx, hval] at h ⊢
            exact h

/-- The algebraic span of the inhomogeneous Haar basis vectors. -/
def haarBasisSubmodule (d : Nat) :
    Submodule ℝ (Lp ℝ 2 (volume : Measure (Vec d))) :=
  Submodule.span ℝ
    (Set.range (haarBasisLp : HaarBasisIndex d → Lp ℝ 2 (volume : Measure (Vec d))))

theorem haarBasisLp_mem_haarBasisSubmodule {d : Nat} (idx : HaarBasisIndex d) :
    haarBasisLp idx ∈ haarBasisSubmodule d := Submodule.subset_span ⟨idx, rfl⟩

theorem haarFatherPacketLp_mem_haarBasisSubmodule {d : Nat} (cell : Fin d → ℤ) :
    haarFatherPacketLp cell ∈ haarBasisSubmodule d := haarBasisLp_mem_haarBasisSubmodule (HaarBasisIndex.father cell)

theorem haarPacketLp_mem_haarBasisSubmodule_of_signature
    {d : Nat} {j : ℤ} (hj : 0 ≤ j) (cell : Fin d → ℤ)
    (signature : Fin d → Bool)
    (hfather :
      haarPacketLp { scale := j, cell := cell, signature := fun _ => false } ∈
        haarBasisSubmodule d) :
    haarPacketLp { scale := j, cell := cell, signature := signature } ∈
      haarBasisSubmodule d := by
  by_cases hsig : signature = fun _ => false
  · subst signature
    exact hfather
  · let idx : HaarWaveletIndex d :=
      { scale := j
        cell := cell
        signature := ⟨signature, hsig⟩ }
    have hmem := haarBasisLp_mem_haarBasisSubmodule
      (HaarBasisIndex.wavelet ⟨idx, hj⟩)
    assumption

theorem haarPacketLp_child_father_mem_haarBasisSubmodule
    {d : Nat} {j : ℤ} (hj : 0 ≤ j) (cell : Fin d → ℤ)
    (side : Fin d → Bool)
    (hparent :
      haarPacketLp { scale := j, cell := cell, signature := fun _ => false } ∈
        haarBasisSubmodule d) :
    haarPacketLp
        { scale := j + 1
          cell := haarChildCell cell side
          signature := fun _ => false } ∈
      haarBasisSubmodule d := by
  rw [haarPacketLp_child_father_refine]
  exact Submodule.sum_mem _ fun signature _ =>
    Submodule.smul_mem _ _
      (haarPacketLp_mem_haarBasisSubmodule_of_signature hj cell signature hparent)

/-- The parent cell of an integer dyadic cell. -/
def haarParentCell {d : Nat} (cell : Fin d → ℤ) : Fin d → ℤ :=
  fun r => cell r / 2

/-- The left/right side vector of an integer dyadic cell relative to its parent. -/
def haarCellSide {d : Nat} (cell : Fin d → ℤ) : Fin d → Bool :=
  fun r => cell r % 2 = 1

theorem haarChildCell_parent_side {d : Nat} (cell : Fin d → ℤ) :
    haarChildCell (haarParentCell cell) (haarCellSide cell) = cell := by
  funext r
  unfold haarChildCell haarParentCell haarCellSide
  grind

/-!
# GaussianFields Haar dyadic algebra

Port of the corresponding GaussianFields source module.
-/

/-- The tensor-product normalization factor of an all-father Haar packet. -/
def haarBoxScaleFactor (d : Nat) (j : ℤ) : ℝ :=
  ∏ _r : Fin d, haarScaleFactor j

theorem haarBoxScaleFactor_ne_zero (d : Nat) (j : ℤ) :
    haarBoxScaleFactor d j ≠ 0 := by
  exact Finset.prod_ne_zero_iff.2 fun _r _hr => ne_of_gt (by
      unfold haarScaleFactor
      positivity)

theorem haarPacketLp_father_eq_smul_indicatorConstLp {d : Nat}
    (j : ℤ) (cell : Fin d → ℤ) :
    haarPacketLp { scale := j, cell := cell, signature := fun _ => false } =
      haarBoxScaleFactor d j •
        indicatorConstLp 2 (measurableSet_dyadicBox j cell)
          (volume_dyadicBox_ne_top j cell) (1 : ℝ) := by
  refine Lp.ext ?_
  let idx : HaarIndex d := { scale := j, cell := cell, signature := fun _ => false }
  filter_upwards [(memLp_haarPacket idx).coeFn_toLp,
    Lp.coeFn_smul (haarBoxScaleFactor d j)
      (indicatorConstLp 2 (measurableSet_dyadicBox j cell)
        (volume_dyadicBox_ne_top j cell) (1 : ℝ)),
    indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := (volume : Measure (Vec d)))
      (hs := measurableSet_dyadicBox j cell)
      (hμs := volume_dyadicBox_ne_top j cell) (c := (1 : ℝ))] with
    x hpacket hsmul hind
  erw [hpacket, hsmul]
  dsimp [HSMul.hSMul]
  rw [hind]
  unfold haarPacket
  trans ∏ r : Fin d,
    haarScaleFactor j *
      Set.indicator (dyadicInterval j (cell r)) (fun _ => 1) (x r)
  · refine Finset.prod_congr rfl ?_
    intro r _hr
    exact haar1D_father_eq_indicator_dyadicInterval j _ _
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [show (fun _ => 1) = (1 : ℝ → ℝ) by
    funext y
    rfl]
  conv_rhs => arg 2; equals (1 : Vec d → ℝ) =>
    funext y
    rfl
  rw [dyadicBox]
  simpa using (Set.indicator_pi_one_apply
    (M₀ := ℝ) (s := Finset.univ)
    (t := fun r => dyadicInterval j (cell r)) (f := x)).symm

theorem indicatorConstLp_dyadicBox_mem_haarBasisSubmodule_of_nonnegative
    {d : Nat} {j : ℤ} (hj : 0 ≤ j) (cell : Fin d → ℤ) :
    indicatorConstLp 2 (measurableSet_dyadicBox j cell)
      (volume_dyadicBox_ne_top j cell) 1 ∈ haarBasisSubmodule d := by
  have hpacket :
      haarPacketLp { scale := j, cell := cell, signature := fun _ => false } ∈
        haarBasisSubmodule d := by
    have haarPacketLp_father_mem_haarBasisSubmodule_nat_scale :
        haarPacketLp
            { scale := j.toNat, cell := cell, signature := fun _ => false } ∈
          haarBasisSubmodule d := by
      revert cell
      induction j.toNat with
      | zero =>
          intro cell
          simpa [haarFatherPacketLp, haarFatherPacketIndex] using
            haarFatherPacketLp_mem_haarBasisSubmodule cell
      | succ j.toNat ih =>
          intro cell
          let parent := haarParentCell cell
          let side := haarCellSide cell
          have hchild := haarPacketLp_child_father_mem_haarBasisSubmodule
            (by norm_num)
            parent side (ih parent)
          have hcell : haarChildCell parent side = cell := haarChildCell_parent_side cell
          simpa [hcell, Nat.cast_add, Nat.cast_one] using hchild
    exact (Int.eq_natCast_toNat).2 hj ▸ haarPacketLp_father_mem_haarBasisSubmodule_nat_scale
  have heq := haarPacketLp_father_eq_smul_indicatorConstLp j cell
  have hsmul :
      (haarBoxScaleFactor d j)⁻¹ •
        haarPacketLp { scale := j, cell := cell, signature := fun _ => false } ∈
        haarBasisSubmodule d :=
    Submodule.smul_mem _ _ hpacket
  rw [heq, smul_smul] at hsmul
  simpa [inv_mul_cancel₀ (haarBoxScaleFactor_ne_zero d j)] using hsmul

/-- The countable family of dyadic boxes at nonnegative scales. -/
def nonnegativeDyadicBoxFamily (d : Nat) : Set (Set (Vec d)) :=
  Set.range fun p : ℕ × (Fin d → ℤ) => dyadicBox (p.1 : ℤ) p.2

theorem measurableSet_of_mem_nonnegativeDyadicBoxFamily {d : Nat}
    {s : Set (Vec d)} (hs : s ∈ nonnegativeDyadicBoxFamily d) :
    MeasurableSet s := by
  rcases hs with ⟨p, rfl⟩
  exact measurableSet_dyadicBox _ _

/-- At sufficiently fine nonnegative dyadic scale, the mesh is smaller than any positive real. -/
theorem exists_nat_inv_dyadicPower_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (dyadicPower n)⁻¹ < ε := by
  have hlim :
      Tendsto (fun n => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rcases eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hε)) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  simpa [dyadicPower, zpow_natCast, one_div, inv_pow] using hN N le_rfl

/-- The integer floor cell contains the point at any nonnegative dyadic scale. -/
theorem mem_dyadicInterval_floor (n : ℕ) (x : ℝ) :
    x ∈ dyadicInterval n ⌊dyadicPower n * x⌋ := by
  rw [mem_dyadicInterval_iff]
  constructor
  · have hfloor : ⌊dyadicPower n * x⌋ ≤
        dyadicPower n * x :=
      Int.floor_le _
    linarith
  · have hfloor : dyadicPower n * x <
        ⌊dyadicPower n * x⌋ + 1 :=
      Int.lt_floor_add_one _
    linarith

/-- Distinct dyadic intervals at the same scale are disjoint. -/
theorem disjoint_dyadicInterval_same_scale {j k₁ k₂ : ℤ} (hk : k₁ ≠ k₂) :
    Disjoint (dyadicInterval j k₁) (dyadicInterval j k₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact not_both_mem_Ico_sub_int hk
    ⟨(mem_dyadicInterval_iff j k₁ x).1 hx₁,
      (mem_dyadicInterval_iff j k₂ x).1 hx₂⟩

/-- A dyadic interval is the union of its two children at the next scale. -/
theorem dyadicInterval_eq_union_children (j k : ℤ) :
    dyadicInterval j k =
      dyadicInterval (j + 1) (2 * k) ∪ dyadicInterval (j + 1) (2 * k + 1) := by
  ext x
  let y := dyadicPower j * x - k
  have hleft :
      dyadicPower (j + 1) * x - (2 * k : ℤ) = 2 * y := by
    simp [y, dyadicPower_add_one]
    ring
  have hright :
      dyadicPower (j + 1) * x - (2 * k + 1 : ℤ) = 2 * y - 1 := by
    simp [y, dyadicPower_add_one]
    ring
  constructor
  · intro hx
    have hy := (mem_dyadicInterval_iff j k x).1 hx
    by_cases hyhalf : y < 1 / 2
    · left
      rw [mem_dyadicInterval_iff, hleft]
      grind
    · right
      rw [mem_dyadicInterval_iff, hright]
      grind
  · intro hx
    rw [mem_dyadicInterval_iff]
    rcases hx with hx | hx
    · have hchild : 2 * y ∈ Set.Ico 0 1 := by
        have hraw := (mem_dyadicInterval_iff _ _ x).1 hx
        rw [hleft] at hraw
        exact hraw
      grind
    · have hchild : 2 * y - 1 ∈ Set.Ico 0 1 := by
        have hraw := (mem_dyadicInterval_iff _ _ x).1 hx
        rw [hright] at hraw
        exact hraw
      grind

/-- Distinct dyadic boxes at the same scale are disjoint. -/
theorem disjoint_dyadicBox_same_scale {d : Nat} {j : ℤ}
    {cell₁ cell₂ : Fin d → ℤ} (hcell : cell₁ ≠ cell₂) :
    Disjoint (dyadicBox j cell₁) (dyadicBox j cell₂) := by
  classical
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hcoord : ∃ r : Fin d, cell₁ r ≠ cell₂ r := by
    by_contra h
    apply hcell
    funext r
    by_contra hr
    exact h ⟨r, hr⟩
  rcases hcoord with ⟨r, hr⟩
  have hdisj := disjoint_dyadicInterval_same_scale (j := j) hr
  rw [Set.disjoint_left] at hdisj
  exact hdisj (hx₁ r trivial) (hx₂ r trivial)

/-- A dyadic box is the union of its `2^d` children at the next scale. -/
theorem dyadicBox_eq_iUnion_children {d : Nat} (j : ℤ) (cell : Fin d → ℤ) :
    dyadicBox j cell =
      ⋃ side : Fin d → Bool, dyadicBox (j + 1) (haarChildCell cell side) := by
  classical
  ext x
  constructor
  · intro hx
    let side : Fin d → Bool := fun r =>
      if x r ∈ dyadicInterval (j + 1) (2 * cell r) then false else true
    refine Set.mem_iUnion.2 ⟨side, ?_⟩
    intro r _hr
    have hxparent := hx r trivial
    have hxsplit :
        x r ∈ dyadicInterval (j + 1) (2 * cell r) ∪
          dyadicInterval (j + 1) (2 * cell r + 1) := by
      rwa [← dyadicInterval_eq_union_children j (cell r)]
    by_cases hleft : x r ∈ dyadicInterval (j + 1) (2 * cell r)
    · simp [side, haarChildCell, hleft]
    · simpa [side, haarChildCell, hleft] using hxsplit.resolve_left hleft
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨side, hxside⟩
    intro r _hr
    have hchild :=
      hxside r trivial
    change x r ∈ dyadicInterval j _
    rw [dyadicInterval_eq_union_children j (cell r)]
    by_cases hside : side r
    · right
      simpa [haarChildCell, hside] using hchild
    · left
      simpa [haarChildCell, hside] using hchild

/-- The finite set of children of a dyadic cell. -/
def dyadicChildCellFinset {d : Nat} (cell : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d → Bool)).image (haarChildCell cell)

theorem mem_dyadicChildCellFinset {d : Nat} {cell child : Fin d → ℤ} :
    child ∈ dyadicChildCellFinset cell ↔
      ∃ side : Fin d → Bool, haarChildCell cell side = child := by
  classical
  simp [dyadicChildCellFinset]

/-- A finite union of dyadic boxes at one common scale. -/
def dyadicBoxFinsetUnion {d : Nat} (j : ℤ) (s : Finset (Fin d → ℤ)) : Set (Vec d) :=
  ⋃ cell ∈ s, dyadicBox j cell

/-- A dyadic box is a finite union of its children at the next scale. -/
theorem dyadicBox_eq_dyadicBoxFinsetUnion_children {d : Nat}
    (j : ℤ) (cell : Fin d → ℤ) :
    dyadicBox j cell =
      dyadicBoxFinsetUnion (d := d) (j + 1) (dyadicChildCellFinset cell) := by
  rw [dyadicBox_eq_iUnion_children]
  simp [dyadicBoxFinsetUnion, mem_dyadicChildCellFinset]

/-- A coordinate half-line is the union of dyadic boxes whose coordinate upper edge lies below
the half-line endpoint. -/
theorem preimage_eval_Iio_eq_iUnion_dyadicBox {d : Nat} (r : Fin d) (a : ℝ) :
    {x : Vec d | x r < a} =
      ⋃ p : ℕ × (Fin d → ℤ),
        ⋃ _h : ((p.2 r + 1) / dyadicPower p.1 < a),
          dyadicBox p.1 p.2 := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_inv_dyadicPower_lt (sub_pos.2 hx)
    refine Set.mem_iUnion.2 ⟨(n, (fun r => ⌊dyadicPower n * x r⌋)), ?_⟩
    refine Set.mem_iUnion.2 ⟨?_, ?_⟩
    · let p : ℝ := dyadicPower n
      have hp : 0 < p := dyadicPower_pos n
      have hfloor : ⌊p * x r⌋ ≤ p * x r :=
        Int.floor_le _
      have hupper_le : (⌊p * x r⌋ + 1) / p ≤ x r + p⁻¹ := by
        refine le_of_le_of_eq (b := (p * x r + 1) / p) ?_ ?_
        · gcongr
        field_simp
      have hlt : x r + p⁻¹ < a := by
        have hn' := hn
        linarith
      bound
    · intro s _hs
      exact mem_dyadicInterval_floor n _
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨p, hp⟩
    rcases Set.mem_iUnion.1 hp with ⟨hupper, hbox⟩
    have hr := hbox r trivial
    unfold dyadicInterval at hr
    grind

/-- Nonnegative dyadic boxes generate the Borel sigma-algebra on `R^d`. -/
theorem generateFrom_nonnegativeDyadicBoxFamily_eq (d : Nat) :
    MeasurableSpace.generateFrom (nonnegativeDyadicBoxFamily d) =
      (inferInstance : MeasurableSpace (Vec d)) := by
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_le fun s => measurableSet_of_mem_nonnegativeDyadicBoxFamily
  · rw [MeasurableSpace.pi]
    refine iSup_le fun r => ?_
    have hmeas :
        @Measurable (Vec d) ℝ
          (MeasurableSpace.generateFrom (nonnegativeDyadicBoxFamily d)) (borel ℝ)
          (· r) := by
      rw [borel_eq_generateFrom_Iio]
      refine @measurable_generateFrom (Vec d) ℝ
        (MeasurableSpace.generateFrom (nonnegativeDyadicBoxFamily d))
        (Set.range Set.Iio) (· r) ?_
      intro t ht
      rcases ht with ⟨a, rfl⟩
      /- Coordinate half-lines are measurable for the sigma-algebra generated by nonnegative dyadic
boxes. -/
      conv => rhs; change {x : Vec d | x r < a}
      rw [preimage_eval_Iio_eq_iUnion_dyadicBox r a]
      refine MeasurableSet.iUnion fun p =>
        MeasurableSet.iUnion fun _h =>
          MeasurableSpace.measurableSet_generateFrom ?_
      exact ⟨p, rfl⟩
    exact hmeas.comap_le

/-- The set algebra generated by nonnegative dyadic boxes. -/
def nonnegativeDyadicBoxAlgebra (d : Nat) : Set (Set (Vec d)) :=
  generateSetAlgebra (nonnegativeDyadicBoxFamily d)

theorem isSetAlgebra_nonnegativeDyadicBoxAlgebra (d : Nat) :
    IsSetAlgebra (nonnegativeDyadicBoxAlgebra d) := isSetAlgebra_generateSetAlgebra

theorem nonnegativeDyadicBoxFamily_subset_algebra (d : Nat) :
    nonnegativeDyadicBoxFamily d ⊆ nonnegativeDyadicBoxAlgebra d := self_subset_generateSetAlgebra

theorem dyadicBoxFinsetUnion_empty {d : Nat} (j : ℤ) :
    dyadicBoxFinsetUnion (d := d) j ∅ = ∅ := by
  simp [dyadicBoxFinsetUnion]

theorem dyadicBoxFinsetUnion_insert {d : Nat} (j : ℤ)
    {cell : Fin d → ℤ} {s : Finset (Fin d → ℤ)} :
    dyadicBoxFinsetUnion j (insert cell s) =
      dyadicBox j cell ∪ dyadicBoxFinsetUnion j s := by
  simp [dyadicBoxFinsetUnion, Finset.mem_insert]

theorem mem_dyadicBoxFinsetUnion {d : Nat} {j : ℤ} {s : Finset (Fin d → ℤ)}
    {x : Vec d} :
    x ∈ dyadicBoxFinsetUnion j s ↔ ∃ cell ∈ s, x ∈ dyadicBox j cell := by
  simp [dyadicBoxFinsetUnion]

theorem dyadicBoxFinsetUnion_singleton {d : Nat} (j : ℤ) (cell : Fin d → ℤ) :
    dyadicBoxFinsetUnion j {cell} = dyadicBox j cell := by
  ext x
  simp [mem_dyadicBoxFinsetUnion]

theorem dyadicBoxFinsetUnion_union {d : Nat} (j : ℤ)
    (s t : Finset (Fin d → ℤ)) :
    dyadicBoxFinsetUnion j (s ∪ t) =
      dyadicBoxFinsetUnion j s ∪ dyadicBoxFinsetUnion j t := by
  ext x
  simp [mem_dyadicBoxFinsetUnion, or_and_right, exists_or]

theorem dyadicBoxFinsetUnion_inter {d : Nat} (j : ℤ)
    (s t : Finset (Fin d → ℤ)) :
    dyadicBoxFinsetUnion j (s ∩ t) =
      dyadicBoxFinsetUnion j s ∩ dyadicBoxFinsetUnion j t := by
  classical
  ext x
  constructor
  · intro hx
    rcases (mem_dyadicBoxFinsetUnion.1 hx) with ⟨cell, hcell, hxcell⟩
    exact ⟨mem_dyadicBoxFinsetUnion.2 ⟨cell, (Finset.mem_inter.1 hcell).1, hxcell⟩,
      mem_dyadicBoxFinsetUnion.2 ⟨cell, (Finset.mem_inter.1 hcell).2, hxcell⟩⟩
  · intro hx
    rcases (mem_dyadicBoxFinsetUnion.1 hx.1) with ⟨cell₁, hcell₁, hxcell₁⟩
    rcases (mem_dyadicBoxFinsetUnion.1 hx.2) with ⟨cell₂, hcell₂, hxcell₂⟩
    have hcell_eq : cell₁ = cell₂ := by
      by_contra hne
      have hdisj := disjoint_dyadicBox_same_scale (j := j) hne
      rw [Set.disjoint_left] at hdisj
      exact hdisj hxcell₁ hxcell₂
    subst cell₂
    exact mem_dyadicBoxFinsetUnion.2 ⟨cell₁, Finset.mem_inter.2 ⟨hcell₁, hcell₂⟩, hxcell₁⟩

theorem dyadicBoxFinsetUnion_diff {d : Nat} (j : ℤ)
    (s t : Finset (Fin d → ℤ)) :
    dyadicBoxFinsetUnion j (s \ t) =
      dyadicBoxFinsetUnion j s \ dyadicBoxFinsetUnion j t := by
  classical
  ext x
  constructor
  · intro hx
    rcases (mem_dyadicBoxFinsetUnion.1 hx) with ⟨cell, hcell, hxcell⟩
    refine ⟨mem_dyadicBoxFinsetUnion.2 ⟨cell, (Finset.mem_sdiff.1 hcell).1, hxcell⟩, ?_⟩
    intro hxt
    rcases (mem_dyadicBoxFinsetUnion.1 hxt) with ⟨cell', hcell', hxcell'⟩
    by_cases hEq : cell = cell'
    · exact (Finset.mem_sdiff.1 hcell).2 (hEq ▸ hcell')
    · have hdisj := disjoint_dyadicBox_same_scale (j := j) hEq
      rw [Set.disjoint_left] at hdisj
      exact hdisj hxcell hxcell'
  · intro hx
    rcases (mem_dyadicBoxFinsetUnion.1 hx.1) with ⟨cell, hcell, hxcell⟩
    exact mem_dyadicBoxFinsetUnion.2
      ⟨cell, Finset.mem_sdiff.2 ⟨hcell, (by
        intro hcellt
        exact hx.2 (mem_dyadicBoxFinsetUnion.2 ⟨cell, hcellt, hxcell⟩))⟩, hxcell⟩

/-- The finite set of descendants of a dyadic cell after `n` bisections in every coordinate. -/
def dyadicDescendantCellFinset {d : Nat} :
    ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ)
  | 0, cell => {cell}
  | n + 1, cell => (dyadicDescendantCellFinset n cell).biUnion dyadicChildCellFinset

theorem dyadicBoxFinsetUnion_refine_once {d : Nat} (j : ℤ)
    (s : Finset (Fin d → ℤ)) :
    dyadicBoxFinsetUnion j s =
      dyadicBoxFinsetUnion (j + 1) (s.biUnion dyadicChildCellFinset) := by
  classical
  ext x
  constructor
  · intro hx
    rcases mem_dyadicBoxFinsetUnion.1 hx with ⟨cell, hcell, hxcell⟩
    rw [dyadicBox_eq_dyadicBoxFinsetUnion_children] at hxcell
    rcases mem_dyadicBoxFinsetUnion.1 hxcell with ⟨child, hchild, hxchild⟩
    exact mem_dyadicBoxFinsetUnion.2
      ⟨child, Finset.mem_biUnion.2 ⟨cell, hcell, hchild⟩, hxchild⟩
  · intro hx
    rcases mem_dyadicBoxFinsetUnion.1 hx with ⟨child, hchild, hxchild⟩
    rcases Finset.mem_biUnion.1 hchild with ⟨cell, hcell, hchildcell⟩
    exact mem_dyadicBoxFinsetUnion.2 ⟨cell, hcell, by
      rw [dyadicBox_eq_dyadicBoxFinsetUnion_children]
      exact mem_dyadicBoxFinsetUnion.2 ⟨child, hchildcell, hxchild⟩⟩

theorem dyadicBoxFinsetUnion_refine_steps {d : Nat} (j : ℤ) (n : ℕ)
    (s : Finset (Fin d → ℤ)) :
    dyadicBoxFinsetUnion j s =
      dyadicBoxFinsetUnion (j + n)
        (s.biUnion (dyadicDescendantCellFinset n)) := by
  classical
  induction n generalizing j s with
  | zero =>
      simp [dyadicDescendantCellFinset]
  | succ n ih =>
      rw [ih, dyadicBoxFinsetUnion_refine_once (j + (n : ℤ))]
      congr 1
      · omega
      · ext cell
        constructor
        · intro hcell
          rcases Finset.mem_biUnion.1 hcell with ⟨childParent, hchildParent, hchild⟩
          rcases Finset.mem_biUnion.1 hchildParent with ⟨parent, hparent, hdesc⟩
          exact Finset.mem_biUnion.2
            ⟨parent, hparent, Finset.mem_biUnion.2 ⟨childParent, hdesc, hchild⟩⟩
        · intro hcell
          rcases Finset.mem_biUnion.1 hcell with ⟨parent, hparent, hchildren⟩
          rcases Finset.mem_biUnion.1 hchildren with ⟨childParent, hdesc, hchild⟩
          grind

theorem dyadicBoxFinsetUnion_refine_nat {d : Nat} {n N : ℕ} (hnN : n ≤ N)
    (s : Finset (Fin d → ℤ)) :
    dyadicBoxFinsetUnion n s =
      dyadicBoxFinsetUnion N
        (s.biUnion (dyadicDescendantCellFinset (N - n))) := by
  have hscale : n + ((N - n : ℕ) : ℤ) = N := by
    omega
  simpa [hscale] using
    dyadicBoxFinsetUnion_refine_steps (d := d) (j := n) (n := N - n) s

theorem measurableSet_dyadicBoxFinsetUnion {d : Nat} (j : ℤ)
    (s : Finset (Fin d → ℤ)) :
    MeasurableSet (dyadicBoxFinsetUnion j s) := by
  exact MeasurableSet.biUnion s.countable_toSet fun cell _hcell =>
    measurableSet_dyadicBox j cell

theorem volume_dyadicBoxFinsetUnion_ne_top {d : Nat} (j : ℤ)
    (s : Finset (Fin d → ℤ)) :
    volume (dyadicBoxFinsetUnion j s) ≠ ∞ := by
  exact (measure_biUnion_lt_top
    (Finset.finite_toSet _) fun cell _hcell =>
      lt_top_iff_ne_top.2 (volume_dyadicBox_ne_top j cell)).ne

/-- Finite unions of dyadic boxes at a common nonnegative scale. -/
def nonnegativeDyadicBoxFinsetUnionFamily (d : Nat) : Set (Set (Vec d)) :=
  Set.range fun p : ℕ × Finset (Fin d → ℤ) =>
    dyadicBoxFinsetUnion (d := d) (p.1 : ℤ) p.2

theorem measurableSet_of_mem_nonnegativeDyadicBoxFinsetUnionFamily {d : Nat}
    {s : Set (Vec d)} (hs : s ∈ nonnegativeDyadicBoxFinsetUnionFamily d) :
    MeasurableSet s := by
  rcases hs with ⟨p, rfl⟩
  exact measurableSet_dyadicBoxFinsetUnion _ _

theorem indicatorConstLp_dyadicBoxFinsetUnion_mem_haarBasisSubmodule_of_nonnegative
    {d : Nat} {j : ℤ} (hj : 0 ≤ j) (s : Finset (Fin d → ℤ)) :
    indicatorConstLp 2 (measurableSet_dyadicBoxFinsetUnion j s)
      (volume_dyadicBoxFinsetUnion_ne_top j s) (1 : ℝ) ∈
      haarBasisSubmodule d := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp [dyadicBoxFinsetUnion_empty]
  | insert cell s hcell ih =>
      have hbox :=
        indicatorConstLp_dyadicBox_mem_haarBasisSubmodule_of_nonnegative hj cell
      have hEq :
          indicatorConstLp 2 (measurableSet_dyadicBoxFinsetUnion j (insert cell s))
            (volume_dyadicBoxFinsetUnion_ne_top j (insert cell s)) (1 : ℝ) =
            indicatorConstLp 2 (measurableSet_dyadicBox j cell)
              (volume_dyadicBox_ne_top j cell) (1 : ℝ) +
            indicatorConstLp 2 (measurableSet_dyadicBoxFinsetUnion j s)
              (volume_dyadicBoxFinsetUnion_ne_top j s) (1 : ℝ) := by
        have disjoint_dyadicBox_dyadicBoxFinsetUnion_of_notMem :
            Disjoint (dyadicBox j cell) (dyadicBoxFinsetUnion j s) := by
          rw [Set.disjoint_left]
          intro x hx hxs
          rw [dyadicBoxFinsetUnion] at hxs
          rcases Set.mem_iUnion.1 hxs with ⟨cell', hcell'⟩
          rcases Set.mem_iUnion.1 hcell' with ⟨hmem, hx'⟩
          have hne : cell ≠ cell' := by
            intro h
            exact hcell (h ▸ hmem)
          have hdisj := disjoint_dyadicBox_same_scale (j := j) hne
          rw [Set.disjoint_left] at hdisj
          exact hdisj hx hx'
        refine Lp.ext ?_
        filter_upwards [
          indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := (volume : Measure (Vec d)))
            (hs := measurableSet_dyadicBoxFinsetUnion j (insert cell s))
            (hμs := volume_dyadicBoxFinsetUnion_ne_top j (insert cell s))
            (c := (1 : ℝ)),
          Lp.coeFn_add
            (indicatorConstLp 2 (measurableSet_dyadicBox j cell)
              (volume_dyadicBox_ne_top j cell) (1 : ℝ))
            (indicatorConstLp 2 (measurableSet_dyadicBoxFinsetUnion j s)
              (volume_dyadicBoxFinsetUnion_ne_top j s) (1 : ℝ)),
          indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := (volume : Measure (Vec d)))
            (hs := measurableSet_dyadicBox j cell)
            (hμs := volume_dyadicBox_ne_top j cell)
            (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := (volume : Measure (Vec d)))
            (hs := measurableSet_dyadicBoxFinsetUnion j s)
            (hμs := volume_dyadicBoxFinsetUnion_ne_top j s)
            (c := (1 : ℝ))] with x hleft hadd hbox hunion
        rw [hleft, hadd]
        change Set.indicator (dyadicBoxFinsetUnion j (insert cell s))
            (fun _ : Vec d => (1 : ℝ)) x =
          (indicatorConstLp 2 (measurableSet_dyadicBox j cell)
              (volume_dyadicBox_ne_top j cell) (1 : ℝ) :
            Lp ℝ 2 (volume : Measure (Vec d))) x +
            (indicatorConstLp 2 (measurableSet_dyadicBoxFinsetUnion j s)
              (volume_dyadicBoxFinsetUnion_ne_top j s) (1 : ℝ) :
            Lp ℝ 2 (volume : Measure (Vec d))) x
        rw [hbox, hunion]
        exact dyadicBoxFinsetUnion_insert j ▸ congrFun (Set.indicator_union_of_disjoint (disjoint_dyadicBox_dyadicBoxFinsetUnion_of_notMem) (fun _ : Vec d => (1 : ℝ))) x
      exact hEq ▸ Submodule.add_mem _ hbox ih

theorem indicatorConstLp_mem_haarBasisSubmodule_of_mem_nonnegativeDyadicBoxFinsetUnionFamily
    {d : Nat} {s : Set (Vec d)}
    (hs : s ∈ nonnegativeDyadicBoxFinsetUnionFamily d)
    (hsm : MeasurableSet s) (hμs : volume s ≠ ∞) :
    indicatorConstLp 2 hsm hμs 1 ∈ haarBasisSubmodule d := by
  rcases hs with ⟨p, rfl⟩
  simpa using
    indicatorConstLp_dyadicBoxFinsetUnion_mem_haarBasisSubmodule_of_nonnegative
      (by norm_num) _

/-!
# GaussianFields Haar basis completeness

Port of the corresponding GaussianFields source module.
-/

/-- The finite scale-zero cell window with radius `n`. -/
def dyadicCellWindow (d n : Nat) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) (n : ℤ)

@[simp]
theorem mem_dyadicCellWindow {d n : Nat} {cell : Fin d → ℤ} :
    cell ∈ dyadicCellWindow d n ↔
      ∀ r : Fin d, -n ≤ cell r ∧ cell r ≤ n := by
  simp [dyadicCellWindow, Fintype.mem_piFinset]

theorem dyadicCellWindow_mono {d m n : Nat} (hmn : m ≤ n) :
    dyadicCellWindow d m ⊆ dyadicCellWindow d n := by
  intro cell hcell
  rw [mem_dyadicCellWindow] at hcell ⊢
  intro r
  have hmn_int : (m : ℤ) ≤ n := by exact_mod_cast hmn
  exact ⟨le_trans (neg_le_neg hmn_int) (hcell r).1, le_trans (hcell r).2 hmn_int⟩

/-- The finite union of scale-zero dyadic boxes in a coordinate radius `n`. -/
def dyadicBoxWindow (d n : Nat) : Set (Vec d) :=
  ⋃ cell ∈ dyadicCellWindow d n, dyadicBox 0 cell

theorem dyadicBoxWindow_eq_finsetUnion (d n : Nat) :
    dyadicBoxWindow d n = dyadicBoxFinsetUnion (d := d) 0 (dyadicCellWindow d n) := by
  rfl

/-- The cells of a fixed scale `N` whose dyadic boxes make up the scale-zero window. -/
def dyadicWindowCellFinsetAtScale (d m N : Nat) : Finset (Fin d → ℤ) :=
  (dyadicCellWindow d m).biUnion (dyadicDescendantCellFinset N)

theorem dyadicBoxWindow_eq_finsetUnion_atScale (d m N : Nat) :
    dyadicBoxWindow d m =
      dyadicBoxFinsetUnion (d := d) N (dyadicWindowCellFinsetAtScale d m N) := by
  rw [dyadicBoxWindow_eq_finsetUnion]
  simpa [dyadicWindowCellFinsetAtScale] using
    dyadicBoxFinsetUnion_refine_nat (Nat.zero_le N)
      _

/-- Every dyadic-algebra set becomes a finite union of same-scale dyadic boxes after restriction to
a finite dyadic window. -/
theorem nonnegativeDyadicBoxAlgebra_inter_window_eq_finsetUnion {d : Nat}
    {s : Set (Vec d)} (hs : s ∈ nonnegativeDyadicBoxAlgebra d) (m : Nat) :
    ∃ n : Nat, ∃ cells : Finset (Fin d → ℤ),
      s ∩ dyadicBoxWindow d m =
        dyadicBoxFinsetUnion (d := d) n cells := by
  classical
  unfold nonnegativeDyadicBoxAlgebra at hs
  induction hs using generateSetAlgebra_induction with
  | base t ht =>
      rcases ht with ⟨p, rfl⟩
      refine ⟨p.1, {p.2} ∩ dyadicWindowCellFinsetAtScale d m p.1, ?_⟩
      rw [dyadicBoxFinsetUnion_inter, dyadicBoxFinsetUnion_singleton,
        dyadicBoxWindow_eq_finsetUnion_atScale]
  | empty =>
      refine ⟨0, ∅, ?_⟩
      simp [dyadicBoxFinsetUnion_empty]
  | compl t _ ih =>
      rcases ih with ⟨n, cells, hcells⟩
      refine ⟨n, dyadicWindowCellFinsetAtScale d m n \ cells, ?_⟩
      rw [dyadicBoxFinsetUnion_diff, ← dyadicBoxWindow_eq_finsetUnion_atScale, ← hcells]
      grind
  | union t u _ _ iht ihu =>
      rcases iht with ⟨nt, cellsT, hcellsT⟩
      rcases ihu with ⟨nu, cellsU, hcellsU⟩
      let N := max nt nu
      let cellsT' :=
        cellsT.biUnion (dyadicDescendantCellFinset (N - nt))
      let cellsU' :=
        cellsU.biUnion (dyadicDescendantCellFinset (N - nu))
      refine ⟨N, cellsT' ∪ cellsU', ?_⟩
      trans (t ∩ dyadicBoxWindow d m) ∪ (u ∩ dyadicBoxWindow d m)
      · grind
      rw [hcellsT, hcellsU, dyadicBoxFinsetUnion_refine_nat (n := nt) (N := N)
              (Nat.le_max_left nt nu) cellsT, dyadicBoxFinsetUnion_refine_nat (d := d) (n := nu) (N := N)
              (Nat.le_max_right nt nu) cellsU,
        dyadicBoxFinsetUnion_union]

theorem nonnegativeDyadicBoxAlgebra_inter_window_mem_finsetUnionFamily {d : Nat}
    {s : Set (Vec d)} (hs : s ∈ nonnegativeDyadicBoxAlgebra d) (m : Nat) :
    s ∩ dyadicBoxWindow d m ∈ nonnegativeDyadicBoxFinsetUnionFamily d := by
  rcases nonnegativeDyadicBoxAlgebra_inter_window_eq_finsetUnion hs m with
    ⟨n, cells, hcells⟩
  exact ⟨(n, cells), hcells.symm⟩

theorem measurableSet_dyadicBoxWindow (d n : Nat) :
    MeasurableSet (dyadicBoxWindow d n) := by
  simpa [dyadicBoxWindow_eq_finsetUnion] using
    measurableSet_dyadicBoxFinsetUnion 0 _

theorem dyadicBoxWindow_mono {d m n : Nat} (hmn : m ≤ n) :
    dyadicBoxWindow d m ⊆ dyadicBoxWindow d n := by
  intro x hx
  unfold dyadicBoxWindow at hx ⊢
  rcases Set.mem_iUnion.1 hx with ⟨cell, hcell⟩
  rcases Set.mem_iUnion.1 hcell with ⟨hmem, hxcell⟩
  exact Set.mem_iUnion.2 ⟨cell, Set.mem_iUnion.2 ⟨dyadicCellWindow_mono hmn hmem, hxcell⟩⟩

theorem dyadicBoxWindow_mem_nonnegativeDyadicBoxAlgebra (d n : Nat) :
    dyadicBoxWindow d n ∈ nonnegativeDyadicBoxAlgebra d := by
  exact (isSetAlgebra_nonnegativeDyadicBoxAlgebra d).biUnion_mem
    _ fun cell _hcell =>
      nonnegativeDyadicBoxFamily_subset_algebra d ⟨(0, cell), rfl⟩

theorem volume_dyadicBoxWindow_lt_top (d n : Nat) :
    volume (dyadicBoxWindow d n) < ∞ := by
  exact measure_biUnion_lt_top (μ := volume)
   
    (Finset.finite_toSet _) fun cell _hcell =>
      lt_top_iff_ne_top.2 (volume_dyadicBox_ne_top 0 cell)

theorem iUnion_dyadicBoxWindow_eq_univ (d : Nat) :
    (⋃ n : ℕ, dyadicBoxWindow d n) = Set.univ := by
  refine Set.eq_univ_iff_forall.2 ?_
  intro x
  let cell : Fin d → ℤ := fun r => ⌊x r⌋
  let n := ∑ r : Fin d, Int.natAbs (cell r)
  refine Set.mem_iUnion.2 ⟨n, ?_⟩
  refine Set.mem_iUnion.2 ⟨cell, ?_⟩
  refine Set.mem_iUnion.2 ⟨?_, ?_⟩
  · rw [mem_dyadicCellWindow]
    intro r
    apply abs_le.1
    have hcast : (Int.natAbs (cell r) : ℤ) ≤ n := by
      exact_mod_cast Finset.single_le_sum (fun i _hi => Nat.zero_le (Int.natAbs (cell i)))
        (Finset.mem_univ r)
    simpa [Int.natCast_natAbs] using hcast
  · intro r _hr
    simpa [cell, dyadicPower] using mem_dyadicInterval_floor 0 _

theorem iInter_diff_dyadicBoxWindow_eq_empty {d : Nat} (s : Set (Vec d)) :
    (⋂ n : ℕ, s \ dyadicBoxWindow d n) = ∅ := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.1 (by
      rw [iUnion_dyadicBoxWindow_eq_univ d]
      trivial) with ⟨n, hxn⟩
    exact ((Set.mem_iInter.1 hx) n).2 hxn
  · intro hx
    cases hx

/-- The measure of the part of a finite-measure set outside the dyadic windows tends to zero. -/
theorem tendsto_measure_diff_dyadicBoxWindow {d : Nat}
    {s : Set (Vec d)} (hs : MeasurableSet s)
    (hμs : volume s ≠ ∞) :
    Tendsto
      (fun n => (volume : Measure (Vec d)) (s \ dyadicBoxWindow d n))
      atTop (𝓝 0) := by
  let μ : Measure (Vec d) := volume
  let tail : ℕ → Set (Vec d) := fun n => s \ dyadicBoxWindow d n
  have h :=
    tendsto_measure_iInter_atTop (μ := μ) (by
      intro n
      exact (hs.diff (measurableSet_dyadicBoxWindow d n)).nullMeasurableSet) (by
      intro m n hmn x hx
      exact ⟨hx.1, fun hxWm => hx.2 (dyadicBoxWindow_mono hmn hxWm)⟩) (by
      refine ⟨0, ne_top_of_le_ne_top hμs ?_⟩
      exact measure_mono Set.sdiff_subset)
  simpa [Function.comp_def, iInter_diff_dyadicBoxWindow_eq_empty, tail, μ] using h

/-- The dyadic scale-zero windows give finite spanning sets belonging to the dyadic algebra. -/
def finiteSpanningSetsIn_nonnegativeDyadicBoxAlgebra (d : Nat) :
    (volume : Measure (Vec d)).FiniteSpanningSetsIn (nonnegativeDyadicBoxAlgebra d) where
  set := dyadicBoxWindow d
  set_mem := dyadicBoxWindow_mem_nonnegativeDyadicBoxAlgebra d
  finite := volume_dyadicBoxWindow_lt_top d
  spanning := iUnion_dyadicBoxWindow_eq_univ d

/-- The dyadic algebra is measure-dense for Lebesgue measure on `R^d`. -/
theorem measureDense_nonnegativeDyadicBoxAlgebra (d : Nat) :
    volume.MeasureDense (nonnegativeDyadicBoxAlgebra d) :=
  Measure.MeasureDense.of_generateFrom_isSetAlgebra_sigmaFinite
    (μ := volume)
   
    (isSetAlgebra_nonnegativeDyadicBoxAlgebra d)
    (finiteSpanningSetsIn_nonnegativeDyadicBoxAlgebra d)
    (by
        rw [nonnegativeDyadicBoxAlgebra, generateFrom_generateSetAlgebra_eq]
        exact (generateFrom_nonnegativeDyadicBoxFamily_eq d).symm)

/-- Finite unions of same-scale nonnegative dyadic boxes are measure-dense.  This is the concrete
AKM/Haar approximation statement: start with a dyadic-algebra approximant, truncate it to a large
dyadic window, and refine that finite Boolean expression to one common dyadic scale. -/
theorem measureDense_nonnegativeDyadicBoxFinsetUnionFamily (d : Nat) :
    (volume : Measure (Vec d)).MeasureDense
      (nonnegativeDyadicBoxFinsetUnionFamily d) where
  measurable s hs := measurableSet_of_mem_nonnegativeDyadicBoxFinsetUnionFamily hs
  approx s hs hμs ε hε := by
    classical
    have hε_half : 0 < ε / 2 := by linarith
    rcases (measureDense_nonnegativeDyadicBoxAlgebra d).fin_meas_approx
        hs hμs (ε / 2) hε_half with
      ⟨t, ht_alg, hμt, hst⟩
    rcases eventually_atTop.1 ((tendsto_measure_diff_dyadicBoxWindow
      (d := d) ((measureDense_nonnegativeDyadicBoxAlgebra d).measurable t ht_alg) hμt).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hε_half))) with ⟨N, hN⟩
    let u := t ∩ dyadicBoxWindow d N
    refine ⟨u, nonnegativeDyadicBoxAlgebra_inter_window_mem_finsetUnionFamily
      (d := d) ht_alg N, ?_⟩
    have htu : t ∆ u = t \ dyadicBoxWindow d N := by
      ext x
      by_cases hxt : x ∈ t <;> by_cases hxW : x ∈ dyadicBoxWindow d N <;>
        simp [u, Set.symmDiff_def, hxt, hxW]
    refine lt_of_le_of_lt (measure_symmDiff_le s t u) ?_
    refine lt_of_lt_of_eq (b := ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2)) ?_ ?_
    · exact ENNReal.add_lt_add hst (by grind)
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring

/-- Any finite-measure indicator belongs to the closed span of the explicit inhomogeneous Haar
system. -/
theorem indicatorConstLp_mem_haarBasisSubmodule_topologicalClosure
    {d : Nat} {s : Set (Vec d)} (hs : MeasurableSet s)
    (hμs : (volume : Measure (Vec d)) s ≠ ∞) :
    indicatorConstLp 2 hs hμs (1 : ℝ) ∈
      (haarBasisSubmodule d).topologicalClosure := by
  let 𝒟 :=
    {indicatorConstLp 2
      ((measureDense_nonnegativeDyadicBoxFinsetUnionFamily d).measurable t ht) hμt (1 : ℝ) |
        (t : Set (Vec d)) (ht : t ∈ nonnegativeDyadicBoxFinsetUnionFamily d)
          (hμt : volume t ≠ ∞)}
  exact closure_minimal (by
    intro f hf
    rcases hf with ⟨t, ht, hμt, rfl⟩
    exact (haarBasisSubmodule d).le_topologicalClosure
      (indicatorConstLp_mem_haarBasisSubmodule_of_mem_nonnegativeDyadicBoxFinsetUnionFamily
        ht _ hμt))
    (haarBasisSubmodule d).isClosed_topologicalClosure ((measureDense_nonnegativeDyadicBoxFinsetUnionFamily d).indicatorConstLp_subset_closure
      (p := 2) (c := 1) ⟨s, hs, hμs, rfl⟩)

/-- Multiplying a unit-valued constant indicator in `L²` gives the corresponding constant
indicator. -/
theorem smul_indicatorConstLp_one {d : Nat} {s : Set (Vec d)}
    (hs : MeasurableSet s) (hμs : volume s ≠ ∞) (c : ℝ) :
    c • indicatorConstLp 2 hs hμs (1 : ℝ) =
      indicatorConstLp 2 hs hμs c := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul c (indicatorConstLp 2 hs hμs (1 : ℝ)),
    indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := (volume : Measure (Vec d)))
      (hs := hs) (hμs := hμs) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := volume)
      (hs := hs) (hμs := hμs) (c := c)] with x hsmul hone hc
  rw [hsmul]
  dsimp [HSMul.hSMul]
  rw [hone, hc]
  by_cases hx : x ∈ s
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-- The explicit inhomogeneous Haar system has dense span in `L²(R^d)`. -/
theorem haarBasisSubmodule_topologicalClosure_eq_top (d : Nat) :
    (haarBasisSubmodule d).topologicalClosure = ⊤ :=
  by
  /- If every finite-measure indicator belongs to the closed Haar span, then the Haar span is
  dense in `L²(R^d)`.  This is the `Lp.induction` bridge used by the completeness proof. -/
  classical
  let M :=
    (haarBasisSubmodule d).topologicalClosure
  have hall : ∀ f : Lp ℝ 2 (volume : Measure (Vec d)), f ∈ M := by
    refine Lp.induction (E := ℝ) (μ := (volume : Measure (Vec d)))
      (p := (2 : ℝ≥0∞)) (motive := fun f => f ∈ M)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) ?_ ?_ ((haarBasisSubmodule d).isClosed_topologicalClosure)
    · intro c s hs hμs_lt
      have hμs := ne_of_lt hμs_lt
      rw [Lp.simpleFunc.coe_indicatorConst, ← smul_indicatorConstLp_one hs hμs c]
      exact M.smul_mem c (indicatorConstLp_mem_haarBasisSubmodule_topologicalClosure hs hμs)
    · intro f g _hf _hg _hdisjoint hf_mem hg_mem
      exact M.add_mem hf_mem hg_mem
  exact eq_top_iff.2 fun f _hf => hall f

/-- The explicit inhomogeneous Haar system as a Hilbert basis of `L²(R^d)`. -/
def haarHilbertBasis (d : Nat) :
    HilbertBasis (HaarBasisIndex d) ℝ (Lp ℝ 2 (volume : Measure (Vec d))) :=
  HilbertBasis.mk (orthonormal_haarBasisLp d) (by
    change ⊤ ≤ (haarBasisSubmodule d).topologicalClosure
    rw [haarBasisSubmodule_topologicalClosure_eq_top d])

end GaussianFields

section

/-!
# GaussianFields.WhiteNoise/Isonormal

Port of the corresponding GaussianFields source module.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory lp
open scoped Topology
open Filter

namespace GaussianFields

theorem inner_toLp_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ ω, f ω * g ω ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hfω hgω
  simp [hfω, hgω, mul_comm]

section GaussianL2

variable {ι : Type*}

/-- A single standard Gaussian coordinate as an element of `L²` of the product Gaussian space. -/
def gaussianCoordinateLp (i : ι) :
    Lp ℝ 2 (gaussianSequenceMeasure ι) :=
  (memLp_gaussianCoordinate i).toLp (gaussianCoordinate i)

/-- Product Gaussian coordinates are orthonormal in `L²(Ω)`. -/
theorem inner_gaussianCoordinateLp [DecidableEq ι] (i j : ι) :
    ⟪gaussianCoordinateLp i, gaussianCoordinateLp j⟫_ℝ =
      if i = j then 1 else 0 := by
  rw [gaussianCoordinateLp, gaussianCoordinateLp, inner_toLp_real]
  /- Coordinate covariance is the Kronecker delta. -/
  have hcov :
      cov[gaussianCoordinate i, gaussianCoordinate j; gaussianSequenceMeasure ι] =
        if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      simp [covariance_gaussianCoordinate_self]
    · simp [hij, covariance_gaussianCoordinate_eq_zero]
  rw [covariance_eq_sub (memLp_gaussianCoordinate i) (memLp_gaussianCoordinate j)] at hcov
  simpa [integral_gaussianCoordinate] using hcov

/-- Each Gaussian coordinate has `L²` norm one. -/
theorem norm_gaussianCoordinateLp [DecidableEq ι] (i : ι) :
    ‖gaussianCoordinateLp i‖ = 1 := by
  have hsq : ‖gaussianCoordinateLp i‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), inner_gaussianCoordinateLp]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-- The concrete Gaussian coordinate vectors form an orthonormal family in `L²(Ω)`. -/
theorem orthonormal_gaussianCoordinateLp [DecidableEq ι] :
    Orthonormal ℝ (fun i : ι => gaussianCoordinateLp i) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  exact inner_gaussianCoordinateLp i j

/-- The one-dimensional line generated by a Gaussian coordinate. -/
def gaussianCoordinateLine [DecidableEq ι] (i : ι) :
    ℝ →ₗᵢ[ℝ] Lp ℝ 2 (gaussianSequenceMeasure ι) :=
  LinearIsometry.toSpanSingleton ℝ (Lp ℝ 2 (gaussianSequenceMeasure ι))
    (norm_gaussianCoordinateLp i)

@[simp]
theorem gaussianCoordinateLine_apply [DecidableEq ι] (i : ι) (c : ℝ) :
    gaussianCoordinateLine i c = c • gaussianCoordinateLp i :=
  LinearIsometry.toSpanSingleton_apply _ c

/-- The isonormal Gaussian map on `ℓ²(ι)`, constructed as the Hilbert-space sum of independent
standard Gaussian coordinates. -/
def gaussianL2Isometry [DecidableEq ι] :
    ℓ²(ι, ℝ) →ₗᵢ[ℝ] Lp ℝ 2 (gaussianSequenceMeasure ι) :=
  (orthonormal_gaussianCoordinateLp (ι := ι)).orthogonalFamily.linearIsometry

/-- The finite set of encoded indices below `n`. -/
def gaussianIndexTruncation (ι : Type*) [Encodable ι] [DecidableEq ι]
    (n : ℕ) : Finset ι :=
  (Finset.range n).preimage (Encodable.encode : ι → ℕ) (by
    intro i _ j _ hij
    exact Encodable.encode_injective hij)

theorem tendsto_gaussianIndexTruncation (ι : Type*) [Encodable ι] [DecidableEq ι] :
    Tendsto (gaussianIndexTruncation ι) atTop (atTop : Filter (Finset ι)) := by
  exact (Filter.tendsto_finset_preimage_atTop_atTop
    Encodable.encode_injective).comp
      Filter.tendsto_finset_range

/-- The deterministic finite `ℓ²` partial sum over a finite set of indices. -/
def gaussianL2CoefficientPartialSum [DecidableEq ι] (s : Finset ι)
    (c : ℓ²(ι, ℝ)) : ℓ²(ι, ℝ) :=
  ∑ i ∈ s, lp.single (E := fun _ : ι => ℝ) 2 i (c i)

theorem norm_gaussianL2CoefficientPartialSum_sq [DecidableEq ι] (s : Finset ι)
    (c : ℓ²(ι, ℝ)) :
    ‖gaussianL2CoefficientPartialSum s c‖ ^ (2 : Nat) =
      ∑ i ∈ s, (c i) ^ (2 : Nat) := by
  have h := lp.norm_sum_single (E := fun _ : ι => ℝ) (p := (2 : ℝ≥0∞))
    (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (fun i => c i) s
  norm_num at h
  assumption

theorem tendsto_gaussianL2CoefficientPartialSum [DecidableEq ι] (c : ℓ²(ι, ℝ)) :
    Tendsto (fun s : Finset ι => gaussianL2CoefficientPartialSum s c) atTop (𝓝 c) := by
  have hasSum_gaussianL2CoefficientPartialSum :
      HasSum (fun i : ι => lp.single (E := fun _ : ι => ℝ) 2 i (c i)) c := by
    simpa using
      (lp.hasSum_single
        ENNReal.ofNat_ne_top c)
  simpa [HasSum, gaussianL2CoefficientPartialSum] using
    (hasSum_gaussianL2CoefficientPartialSum)

/-- The finite `L²(Ω)` partial sum associated to an `ℓ²` coefficient vector. -/
def gaussianPartialSumLp [DecidableEq ι] (s : Finset ι)
    (c : ℓ²(ι, ℝ)) : Lp ℝ 2 (gaussianSequenceMeasure ι) :=
  ∑ i ∈ s, c i • gaussianCoordinateLp i

/-- The finite `Lp` partial sum is represented by the corresponding concrete finite Gaussian sum. -/
theorem gaussianPartialSumLp_coeFn [DecidableEq ι] (s : Finset ι)
    (c : ℓ²(ι, ℝ)) :
    ⇑(gaussianPartialSumLp s c) =ᵐ[gaussianSequenceMeasure ι]
      gaussianLinearCombination s (fun i => c i) := by
  classical
  induction s using Finset.induction with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 _] with ω hω
      simp [gaussianPartialSumLp, gaussianLinearCombination] at hω ⊢
  | insert i s hi ih =>
      conv => arg 2; rhs; rhs; equals c i • gaussianCoordinateLp i + gaussianPartialSumLp s c =>
        simp [gaussianPartialSumLp, Finset.sum_insert, hi]
      filter_upwards [Lp.coeFn_add (c i • gaussianCoordinateLp i)
          (gaussianPartialSumLp s c),
        Lp.coeFn_smul (c i) (gaussianCoordinateLp i),
        (memLp_gaussianCoordinate i).coeFn_toLp,
        ih] with ω hadd hsmul hcoord hih
      rw [hadd]
      change ((c i • gaussianCoordinateLp i : Lp ℝ 2 (gaussianSequenceMeasure ι)) ω +
          (gaussianPartialSumLp s c) ω) =
        gaussianLinearCombination (insert i s) (fun i => c i) ω
      simp only [hsmul, hih, Pi.smul_apply, smul_eq_mul]
      unfold gaussianCoordinateLp
      simp [hcoord, gaussianLinearCombination, Finset.sum_insert, hi]

/-- Finite `Lp` partial sums have the expected centered Gaussian law. -/
theorem map_gaussianPartialSumLp_eq_gaussianReal [DecidableEq ι] (s : Finset ι)
    (c : ℓ²(ι, ℝ)) :
    Measure.map (gaussianPartialSumLp s c) (gaussianSequenceMeasure ι) =
      ProbabilityTheory.gaussianReal 0
        (gaussianLinearCombinationVariance s fun i => c i) := Measure.map_congr (gaussianPartialSumLp_coeFn s c) ▸ map_gaussianLinearCombination_eq_gaussianReal s c

/-- The finite partial-sum net converges to the infinite white-noise evaluation in `L²(Ω)`. -/
theorem tendsto_gaussianPartialSumLp [DecidableEq ι] (c : ℓ²(ι, ℝ)) :
    Tendsto (fun s : Finset ι => gaussianPartialSumLp s c) atTop
      (𝓝 (gaussianL2Isometry (ι := ι) c)) := by
  /- Finite coefficient partial sums converge in `L²(Ω)` to the infinite Gaussian sum. -/
  have hasSum_gaussianPartialSumLp :
      HasSum (fun i : ι => c i • gaussianCoordinateLp i)
        (gaussianL2Isometry (ι := ι) c) := by
    rw [gaussianL2Isometry]
    simpa [gaussianCoordinateLine_apply] using
      (orthonormal_gaussianCoordinateLp).orthogonalFamily.hasSum_linearIsometry c
  simpa [HasSum, gaussianPartialSumLp] using
    (hasSum_gaussianPartialSumLp)

/-- The infinite `ℓ²` Gaussian-coordinate evaluation is centered Gaussian with variance `‖c‖²`. -/
theorem map_gaussianL2Isometry_eq_gaussianReal [Encodable ι] [DecidableEq ι]
    (c : ℓ²(ι, ℝ)) :
    Measure.map (gaussianL2Isometry (ι := ι) c) (gaussianSequenceMeasure ι) =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (‖c‖ ^ (2 : Nat))) := by
  refine Measure.ext_of_charFun ?_
  ext t
  /- Characteristic function of the infinite `ℓ²` Gaussian-coordinate evaluation. -/
  let μ : Measure (GaussianSequenceSpace ι) := gaussianSequenceMeasure ι
  let X := gaussianL2Isometry (ι := ι) c
  let Xn : ℕ → Lp ℝ 2 μ := fun n =>
    gaussianPartialSumLp (gaussianIndexTruncation ι n) c
  have hInMeasure :=
    tendstoInMeasure_of_tendsto_Lp (p := (2 : ℝ≥0∞)) ((tendsto_gaussianPartialSumLp c).comp (tendsto_gaussianIndexTruncation ι))
  have hWeak :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp (TendstoInMeasure.tendstoInDistribution hInMeasure fun n =>
      (Lp.aestronglyMeasurable (Xn n)).aemeasurable).tendsto
  have hCharLimit :
      Tendsto
        (fun n => charFun (Measure.map (Xn n) μ) t)
        atTop
        (𝓝 (charFun (Measure.map X μ) t)) := by
    simpa [charFun_eq_integral_innerProbChar] using
      hWeak (BoundedContinuousFunction.innerProbChar t)
  have hVarianceLimit :
      Tendsto
        (fun n : ℕ =>
          (gaussianLinearCombinationVariance (gaussianIndexTruncation ι n) fun i => c i : ℝ))
        atTop (𝓝 (‖c‖ ^ (2 : Nat))) := by
    convert ((continuous_norm.tendsto _).comp
      ((tendsto_gaussianL2CoefficientPartialSum c).comp (tendsto_gaussianIndexTruncation ι))).pow 2 using 1
    simp [coe_gaussianLinearCombinationVariance, norm_gaussianL2CoefficientPartialSum_sq]
  have hVarianceLimitComplex :=
    (Complex.continuous_ofReal.tendsto _).comp hVarianceLimit
  have hArgumentLimit :
      Tendsto
        (fun n : ℕ =>
          (t : ℂ) * (0 : ℂ) * Complex.I -
            (((gaussianLinearCombinationVariance (gaussianIndexTruncation ι n)
              fun i => c i : ℝ)) : ℂ) * (t : ℂ) ^ (2 : Nat) / 2)
        atTop
        (𝓝 (t * 0 * Complex.I -
          ((‖c‖ ^ 2 : ℝ) : ℂ) * t ^ 2 / 2)) := by
    exact tendsto_const_nhds.sub
      ((hVarianceLimitComplex.mul tendsto_const_nhds).div tendsto_const_nhds
        (by norm_num))
  have hGaussianLimit :
      Tendsto
        (fun n : ℕ =>
          charFun
            (ProbabilityTheory.gaussianReal 0
              (gaussianLinearCombinationVariance (gaussianIndexTruncation ι n) fun i => c i))
            t)
        atTop
        (𝓝 (charFun
          (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (‖c‖ ^ (2 : Nat)))) t)) := by
    simpa [Function.comp_def, ProbabilityTheory.charFun_gaussianReal,
      Real.coe_toNNReal] using (Complex.continuous_exp.tendsto _).comp hArgumentLimit
  exact tendsto_nhds_unique hCharLimit (by
    simpa [Xn, μ, map_gaussianPartialSumLp_eq_gaussianReal] using hGaussianLimit)

end GaussianL2

section SeparableHilbert

end SeparableHilbert

section ScalarWhiteNoise

/-- The deterministic Hilbert space on which scalar white noise over `R^d` is isonormal. -/
abbrev ScalarWhiteNoiseHilbert (d : Nat) :=
  Lp ℝ 2 (volume : Measure (Vec d))

/-- The explicit inhomogeneous Haar Hilbert basis of `L²(R^d)`. -/
def scalarWhiteNoiseHilbertBasis (d : Nat) :
    HilbertBasis (HaarBasisIndex d) ℝ (ScalarWhiteNoiseHilbert d) :=
  haarHilbertBasis d

/-- The concrete sample space for scalar white noise over `R^d`. -/
abbrev ScalarWhiteNoiseSpace (d : Nat) :=
  GaussianSequenceSpace (HaarBasisIndex d)

/-- The concrete product probability measure for scalar white noise over `R^d`. -/
def scalarWhiteNoiseMeasure (d : Nat) : Measure (ScalarWhiteNoiseSpace d) :=
  gaussianSequenceMeasure (HaarBasisIndex d)

instance instIsProbabilityMeasure_scalarWhiteNoiseMeasure (d : Nat) :
    IsProbabilityMeasure (scalarWhiteNoiseMeasure d) := by
  rw [scalarWhiteNoiseMeasure]
  infer_instance

/-- Scalar white noise as a concrete linear isometry from `L²(R^d)` to `L²(Ω)`. -/
def scalarWhiteNoiseL2 (d : Nat) :
    ScalarWhiteNoiseHilbert d →ₗᵢ[ℝ] Lp ℝ 2 (scalarWhiteNoiseMeasure d) :=
  (gaussianL2Isometry (ι := HaarBasisIndex d)).comp
    (scalarWhiteNoiseHilbertBasis d).repr.toLinearIsometry

/-- Scalar white noise preserves the `L²(R^d)` inner product. -/
theorem inner_scalarWhiteNoiseL2 {d : Nat}
    (f g : ScalarWhiteNoiseHilbert d) :
    ⟪scalarWhiteNoiseL2 d f, scalarWhiteNoiseL2 d g⟫_ℝ = ⟪f, g⟫_ℝ :=
  (scalarWhiteNoiseL2 d).inner_map_map f g

/-- The scalar white-noise evaluation of any `L²(R^d)` vector is centered Gaussian with variance
its squared `L²` norm. -/
theorem map_scalarWhiteNoiseL2_eq_gaussianReal {d : Nat}
    (f : ScalarWhiteNoiseHilbert d) :
    Measure.map (scalarWhiteNoiseL2 d f) (scalarWhiteNoiseMeasure d) =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (‖f‖ ^ 2)) := by
  change Measure.map
      (gaussianL2Isometry
        ((scalarWhiteNoiseHilbertBasis d).repr.toLinearIsometry f))
      (gaussianSequenceMeasure _) =
    _
  simp [map_gaussianL2Isometry_eq_gaussianReal]

/-- Scalar white-noise evaluations have mean zero. -/
theorem integral_scalarWhiteNoiseL2 {d : Nat} (f : ScalarWhiteNoiseHilbert d) :
    ∫ ω, scalarWhiteNoiseL2 d f ω ∂scalarWhiteNoiseMeasure d = 0 := by
  let v := Real.toNNReal (‖f‖ ^ 2)
  exact Eq.trans (HasLaw.integral_eq (by
    refine ⟨?_, ?_⟩
    · exact (Lp.aestronglyMeasurable (scalarWhiteNoiseL2 d f)).aemeasurable
    · exact map_scalarWhiteNoiseL2_eq_gaussianReal f)) (ProbabilityTheory.integral_id_gaussianReal)

/-- The product integral of two scalar white-noise evaluations is the deterministic `L²` inner
product. -/
theorem integral_mul_scalarWhiteNoiseL2 {d : Nat}
    (f g : ScalarWhiteNoiseHilbert d) :
    ∫ ω, scalarWhiteNoiseL2 d f ω * scalarWhiteNoiseL2 d g ω
        ∂scalarWhiteNoiseMeasure d =
      ⟪f, g⟫_ℝ := by
  rw [← inner_scalarWhiteNoiseL2, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards with ω
  simp [mul_comm]

/-- Scalar white noise has covariance equal to the deterministic `L²` inner product. -/
theorem covariance_scalarWhiteNoiseL2 {d : Nat}
    (f g : ScalarWhiteNoiseHilbert d) :
    cov[scalarWhiteNoiseL2 d f, scalarWhiteNoiseL2 d g; scalarWhiteNoiseMeasure d] =
      ⟪f, g⟫_ℝ := by
  rw [ProbabilityTheory.covariance_eq_sub (Lp.memLp (scalarWhiteNoiseL2 d f))
    (Lp.memLp (scalarWhiteNoiseL2 d g))]
  simp [integral_mul_scalarWhiteNoiseL2, integral_scalarWhiteNoiseL2]

end ScalarWhiteNoise

end GaussianFields

end
