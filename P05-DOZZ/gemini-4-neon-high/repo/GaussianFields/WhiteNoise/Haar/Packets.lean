/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Amélie Loher
-/
module

public import GaussianFields.WhiteNoise.Haar.OneDimensional

public section

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace GaussianFields

@[expose]
noncomputable def haarPacket {d : Nat} (idx : HaarIndex d) : Vec d → ℝ :=
  fun x => ∏ r : Fin d, haar1D idx.scale (idx.cell r) (idx.signature r) (x r)

@[expose]
def haarChildCell {d : Nat} (cell : Fin d → ℤ) (side : Fin d → Bool) : Fin d → ℤ :=
  fun r => (2 : ℤ) * cell r + if side r then 1 else 0

@[expose]
noncomputable def haarChildCoefficient {d : Nat} (side signature : Fin d → Bool) : ℝ :=
  ∏ r : Fin d, (Real.sqrt 2)⁻¹ * (if side r && signature r then (-1 : ℝ) else 1)

@[expose]
def dyadicBox {d : Nat} (j : ℤ) (cell : Fin d → ℤ) : Set (Vec d) :=
  Set.pi Set.univ fun r => dyadicInterval j (cell r)

theorem measurableSet_dyadicBox {d : Nat} (j : ℤ) (cell : Fin d → ℤ) :
    MeasurableSet (dyadicBox j cell) :=
  MeasurableSet.pi Set.countable_univ fun r _ => measurableSet_dyadicInterval j (cell r)

theorem volume_dyadicBox_ne_top {d : Nat} (j : ℤ) (cell : Fin d → ℤ) :
    volume (dyadicBox j cell) ≠ ∞ := by
  unfold dyadicBox dyadicInterval; rw [Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

theorem haarPacket_father_eq_indicator_dyadicBox {d : Nat} (j : ℤ) (cell : Fin d → ℤ) (x : Vec d) :
    haarPacket { scale := j, cell := cell, signature := fun _ => false } x =
      (∏ _r : Fin d, haarScaleFactor j) * Set.indicator (dyadicBox j cell) (fun _ : Vec d => (1 : ℝ)) x := by
  unfold haarPacket
  calc ∏ r : Fin d, haar1D j (cell r) false (x r)
      = ∏ r : Fin d, haarScaleFactor j * Set.indicator (dyadicInterval j (cell r)) (fun _ : ℝ => (1 : ℝ)) (x r) :=
          Finset.prod_congr rfl fun r _ => haar1D_father_eq_indicator_dyadicInterval j (cell r) (x r)
    _ = (∏ _r : Fin d, haarScaleFactor j) * ∏ r : Fin d, Set.indicator (dyadicInterval j (cell r)) (fun _ : ℝ => (1 : ℝ)) (x r) := by
          rw [← Finset.prod_mul_distrib]
    _ = _ := by
          congr 1
          rw [dyadicBox, ← Finset.coe_univ]
          exact (Set.indicator_pi_one_apply (M₀ := ℝ) (s := (Finset.univ : Finset (Fin d)))
            (t := fun r => dyadicInterval j (cell r)) (f := x)).symm

theorem memLp_haarPacket {d : Nat} (idx : HaarIndex d) :
    MemLp (haarPacket idx) 2 (volume : Measure (Vec d)) := by
  have hm : Measurable (haarPacket idx) := by unfold haarPacket; fun_prop
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have hprod : Integrable (fun x : Vec d => ∏ r : Fin d, haar1D idx.scale (idx.cell r) (idx.signature r) (x r) ^ (2 : Nat))
      (volume : Measure (Vec d)) := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod (𝕜 := ℝ) (ι := Fin d) (E := ℝ) (μ := fun _ => (volume : Measure ℝ))
      (f := fun r y => haar1D idx.scale (idx.cell r) (idx.signature r) y ^ (2 : Nat))
      fun r => integrable_haar1D_sq idx.scale (idx.cell r) (idx.signature r)
  exact hprod.congr (ae_of_all _ fun x => by dsimp only; unfold haarPacket; rw [pow_two, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => pow_two _)

@[expose]
noncomputable def haarPacketLp {d : Nat} (idx : HaarIndex d) :
    Lp ℝ 2 (volume : Measure (Vec d)) :=
  (memLp_haarPacket idx).toLp (haarPacket idx)

private theorem inner_haarPacketLp_eq_prod {d : Nat} (idx₁ idx₂ : HaarIndex d) :
    ⟪haarPacketLp idx₁, haarPacketLp idx₂⟫_ℝ =
      ∏ r : Fin d, ∫ y : ℝ, haar1D idx₁.scale (idx₁.cell r) (idx₁.signature r) y *
        haar1D idx₂.scale (idx₂.cell r) (idx₂.signature r) y ∂volume := by
  rw [haarPacketLp, haarPacketLp, MeasureTheory.L2.inner_def]
  have h1 : (∫ x : Vec d, inner (𝕜 := ℝ) ((memLp_haarPacket idx₁).toLp _ x) ((memLp_haarPacket idx₂).toLp _ x) ∂volume) =
      ∫ x : Vec d, ∏ r : Fin d, haar1D idx₁.scale (idx₁.cell r) (idx₁.signature r) (x r) *
        haar1D idx₂.scale (idx₂.cell r) (idx₂.signature r) (x r) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_haarPacket idx₁).coeFn_toLp, (memLp_haarPacket idx₂).coeFn_toLp] with x hx₁ hx₂
    rw [hx₁, hx₂, real_inner_comm]; change haarPacket idx₁ x * haarPacket idx₂ x = _
    unfold haarPacket; rw [← Finset.prod_mul_distrib]
  rw [h1]
  exact MeasureTheory.integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (ι := Fin d) (E := fun _ => ℝ)
    fun r y => haar1D idx₁.scale (idx₁.cell r) (idx₁.signature r) y * haar1D idx₂.scale (idx₂.cell r) (idx₂.signature r) y

theorem haarPacketLp_child_father_refine {d : Nat} (j : ℤ) (cell : Fin d → ℤ) (side : Fin d → Bool) :
    haarPacketLp { scale := j + 1, cell := haarChildCell cell side, signature := fun _ => false } =
      ∑ signature : Fin d → Bool, haarChildCoefficient side signature •
        haarPacketLp { scale := j, cell := cell, signature := signature } := by
  classical
  have hsum_ae : ∀ (s : Finset (Fin d → Bool)) (f : (Fin d → Bool) → Lp ℝ 2 (volume : Measure (Vec d))),
      ⇑(∑ i ∈ s, f i) =ᵐ[volume] fun x => ∑ i ∈ s, f i x := fun s f => by
    induction s using Finset.induction with
    | empty => filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Vec d))] with x hx; simp
    | insert i s hi ih =>
        filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x hadd hs
        rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, Pi.add_apply, hs]
  let child : HaarIndex d := { scale := j + 1, cell := haarChildCell cell side, signature := fun _ => false }
  let parent : (Fin d → Bool) → HaarIndex d := fun signature => { scale := j, cell := cell, signature := signature }
  refine Lp.ext ?_
  filter_upwards [(memLp_haarPacket child).coeFn_toLp,
    hsum_ae Finset.univ (fun sig => haarChildCoefficient side sig • haarPacketLp (parent sig)),
    ae_all_iff.2 fun sig => Lp.coeFn_smul (haarChildCoefficient side sig) (haarPacketLp (parent sig)),
    ae_all_iff.2 fun sig => (memLp_haarPacket (parent sig)).coeFn_toLp] with x hch hs hsm hp
  change ((memLp_haarPacket child).toLp (haarPacket child)) x = _
  rw [hch, hs]; simp_rw [hsm]
  change haarPacket child x = ∑ sig : Fin d → Bool, haarChildCoefficient side sig * (haarPacketLp (parent sig)) x
  unfold haarPacketLp; simp_rw [hp]
  dsimp only [child, parent]; unfold haarPacket haarChildCell haarChildCoefficient
  simp_rw [haar1D_child_father_refine_bool]
  rw [Finset.prod_univ_sum]; congr; ext sig; rw [← Finset.prod_mul_distrib]

theorem inner_haarPacketLp_finer_of_signature_true_nat_succ {d : Nat}
    (idx₁ idx₂ : HaarIndex d) (n : ℕ) (hscale : idx₂.scale = idx₁.scale + ((n + 1 : ℕ) : ℤ))
    {r : Fin d} (hsig : idx₂.signature r = true) :
    ⟪haarPacketLp idx₁, haarPacketLp idx₂⟫_ℝ = 0 := by
  rw [inner_haarPacketLp_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  rw [hscale, hsig]
  exact integral_haar1D_mul_finer_mother_nat_succ idx₁.scale (idx₁.cell r) (idx₂.cell r) (idx₁.signature r) n

theorem inner_haarPacketLp_same_scale {d : Nat} (idx₁ idx₂ : HaarIndex d)
    (hscale : idx₁.scale = idx₂.scale) :
    ⟪haarPacketLp idx₁, haarPacketLp idx₂⟫_ℝ = if idx₁ = idx₂ then 1 else 0 := by
  rw [inner_haarPacketLp_eq_prod]
  have h1 : (∏ r : Fin d, ∫ y : ℝ, haar1D idx₁.scale (idx₁.cell r) (idx₁.signature r) y *
      haar1D idx₂.scale (idx₂.cell r) (idx₂.signature r) y ∂volume) =
      ∏ r : Fin d, if idx₁.cell r = idx₂.cell r then if idx₁.signature r = idx₂.signature r then (1 : ℝ) else 0 else 0 :=
    Finset.prod_congr rfl fun r _ => by rw [← hscale]; exact integral_haar1D_mul_haar1D_same_scale _ _ _ _ _
  rw [h1]
  by_cases hidx : idx₁ = idx₂
  · subst idx₂; simp
  · rw [ite_eq_right hidx]
    have ⟨r, hr⟩ : ∃ r : Fin d, idx₁.cell r ≠ idx₂.cell r ∨ idx₁.signature r ≠ idx₂.signature r := by
      by_contra hnot; push Not at hnot; apply hidx
      cases idx₁; cases idx₂; simp at hscale ⊢
      exact ⟨hscale, funext fun r => (hnot r).1, funext fun r => (hnot r).2⟩
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    rcases hr with hc | hs
    · simp [hc]
    · simp [hs]

theorem exists_true_of_ne_false_signature {d : Nat} {signature : Fin d → Bool}
    (h : signature ≠ fun _ => false) : ∃ r : Fin d, signature r = true := by
  by_contra hnot; push Not at hnot; apply h; funext r
  cases hs : signature r
  · rfl
  · exact (hnot r hs).elim

@[expose]
noncomputable def haarWaveletPacketLp {d : Nat} (idx : HaarWaveletIndex d) :
    Lp ℝ 2 (volume : Measure (Vec d)) :=
  haarPacketLp idx.toHaarIndex

theorem haarWaveletPacketLp_eq_haarPacketLp {d : Nat} (idx : HaarWaveletIndex d) :
    haarWaveletPacketLp idx = haarPacketLp idx.toHaarIndex := rfl

theorem exists_nat_succ_scale_gap {j₁ j₂ : ℤ} (h : j₁ < j₂) :
    ∃ n : ℕ, j₂ = j₁ + ((n + 1 : ℕ) : ℤ) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (j₂ - j₁).toNat ≠ 0)
  exact ⟨n, by omega⟩

theorem inner_haarWaveletPacketLp (d : Nat) (idx₁ idx₂ : HaarWaveletIndex d) :
    ⟪haarWaveletPacketLp idx₁, haarWaveletPacketLp idx₂⟫_ℝ = if idx₁ = idx₂ then 1 else 0 := by
  rw [haarWaveletPacketLp_eq_haarPacketLp, haarWaveletPacketLp_eq_haarPacketLp]
  by_cases hscale : idx₁.scale = idx₂.scale
  · rw [inner_haarPacketLp_same_scale _ _ hscale]
    by_cases hidx : idx₁ = idx₂
    · simp [hidx]
    · have hne : idx₁.toHaarIndex ≠ idx₂.toHaarIndex := fun h => hidx (HaarWaveletIndex.toHaarIndex_injective h)
      simp [hidx, hne]
  · rw [ite_eq_right fun h => hscale (congrArg HaarWaveletIndex.scale h)]
    rcases lt_or_gt_of_ne hscale with hlt | hgt
    · obtain ⟨n, hn⟩ := exists_nat_succ_scale_gap hlt
      obtain ⟨r, hr⟩ := exists_true_of_ne_false_signature idx₂.signature.property
      exact inner_haarPacketLp_finer_of_signature_true_nat_succ idx₁.toHaarIndex idx₂.toHaarIndex n hn hr
    · obtain ⟨n, hn⟩ := exists_nat_succ_scale_gap hgt
      obtain ⟨r, hr⟩ := exists_true_of_ne_false_signature idx₁.signature.property
      rw [real_inner_comm]
      exact inner_haarPacketLp_finer_of_signature_true_nat_succ idx₂.toHaarIndex idx₁.toHaarIndex n hn hr

end GaussianFields

end
