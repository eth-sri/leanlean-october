module

public import OAI.NumberTheory.DirichletL.Descent.Reconstruction
public import OAI.NumberTheory.DirichletL.Descent.SieveComposition

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open CanonicalQuadraticSieve

noncomputable section

variable (S : Finset (Ideal Eis × Ideal Eis))

def hybridSquarePool  :=
  (hybridColumnSupport S).image HybridColumnData.square

def hybridCommonBlock (N)
    (i) (t)  :=
  (hybridColumnSupport S).filter fun d =>
    d.square = t ∧ divisorDyadicLabel N d.common = i

theorem hybridSquarePool_bounds (B : ℝ)
    (hS : ∀ p ∈ S, (Ideal.absNorm p.2 : ℝ) ≤ B)
    (t) (ht : t ∈ hybridSquarePool S) :
    1 ≤ (Ideal.absNorm t : ℝ) ∧ Ideal.absNorm t ≤ B := by
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
  have hb0 : d.common * d.residualB * d.square ^ 2 ≠ 0 :=
    mul_ne_zero d.g_squarefree.ne_zero (pow_ne_zero _ d.square_ne_zero)
  refine ⟨QuadraticMainBoundary.norm_one_le d.square_ne_zero, ?_⟩
  apply (QuadraticMainBoundary.norm_le_of_dvd hb0 ?_).trans
    (hS d.reconstruct ((mem_hybridColumnSupport S d).mp hd))
  exact dvd_mul_of_dvd_right (dvd_pow_self d.square (by norm_num)) _

theorem hybridCommonBlock_bounds (N B : ℝ) (hN : 0 ≤ N) (hB : 0 ≤ B)
    (hS : ∀ p ∈ S, Ideal.absNorm p.1 ≤ N ∧ Ideal.absNorm p.2 ≤ B)
    (i : Fin (columnDyadicLength N + 1)) (j : Fin (columnDyadicLength B + 1))
    (t : Ideal Eis) (ht : t ∈ divisorDyadicBin (hybridSquarePool S) B j)
    (d) (hd : d ∈ hybridCommonBlock S N i t) :
    let C := divisorDyadicScale i.val
    let T := divisorDyadicScale j.val
    C ≤ Ideal.absNorm d.common ∧ Ideal.absNorm d.common ≤ 2 * C ∧
    Ideal.absNorm d.residualN ≤ N / C ∧
    Ideal.absNorm d.residualB ≤ B / (C * T ^ 2) ∧
    Ideal.absNorm (d.residualN * d.residualB) ≤ N * B / (C ^ 2 * T ^ 2) := by
  obtain ⟨hdS, hdt, hdi⟩ := Finset.mem_filter.mp hd
  have hs := hS d.reconstruct ((mem_hybridColumnSupport S d).mp hdS)
  have hc1 := QuadraticMainBoundary.norm_one_le d.common_ne_zero
  have hcb := divisorDyadicLabel_bounds N d.common hc1 ((QuadraticMainBoundary.norm_le_of_dvd d.n_squarefree.ne_zero (dvd_mul_right _ _)).trans hs.1)
  rw [hdi] at hcb
  have hcLow := max_le hc1 hcb.1.le
  have hcHigh : Ideal.absNorm d.common ≤ 2 * divisorDyadicScale i.val := by
    have hh : 2 ^ i.val / 2 ≤ divisorDyadicScale i.val := le_max_right _ _
    linarith
  have htLow := (divisorDyadicBin_bounds (hybridSquarePool S) B
    (hybridSquarePool_bounds S B (fun p hp => (hS p hp).2)) j t ht).1
  rw [← hdt] at htLow
  refine ⟨hcLow, hcHigh, ?_⟩
  exact d.residual_norm_bounds N B (divisorDyadicScale i.val) (divisorDyadicScale j.val)
    hN hB (by linarith)
    (by linarith [divisorDyadicScale_ge_one j.val]) hs.1 hs.2 hcLow htLow
