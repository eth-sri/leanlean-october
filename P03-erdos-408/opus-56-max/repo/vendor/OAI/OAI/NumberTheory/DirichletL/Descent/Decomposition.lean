module

public import OAI.NumberTheory.DirichletL.Descent.IdealMasks
public import Mathlib.Algebra.BigOperators.Group.Finset.Preimage

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

structure HybridColumnData where
  common : Ideal Eis
  residualN : Ideal Eis
  residualB : Ideal Eis
  square : Ideal Eis
  n_squarefree : Squarefree (common * residualN)
  g_squarefree : Squarefree (common * residualB)
  residual_coprime : IsCoprime residualN residualB
  square_ne_zero : square ≠ 0

section
variable (d : HybridColumnData)

def HybridColumnData.reconstruct  :=
  (d.common * d.residualN, d.common * d.residualB * d.square ^ 2)

theorem HybridColumnData.common_ne_zero : d.common ≠ 0 :=
  ne_zero_of_dvd_ne_zero d.n_squarefree.ne_zero (dvd_mul_right _ _)

theorem HybridColumnData.common_eq_gcd :
    d.common = gcd (d.common * d.residualN) (d.common * d.residualB) := by
  rw [gcd_mul_left, normalize_eq, Ideal.isCoprime_iff_gcd.mp d.residual_coprime, mul_one]

theorem HybridColumnData.primary_factors
    (hn : CompletedGauss.primaryGenerator (d.common * d.residualN) ≠ 0)
    (hb : CompletedGauss.primaryGenerator (d.common * d.residualB * d.square ^ 2) ≠ 0) :
    CompletedGauss.primaryGenerator d.common ≠ 0 ∧
    CompletedGauss.primaryGenerator d.residualN ≠ 0 ∧
    CompletedGauss.primaryGenerator d.residualB ≠ 0 ∧
    CompletedGauss.primaryGenerator d.square ≠ 0 ∧
    CompletedGauss.primaryGenerator (d.common * d.square) ≠ 0 := by
  rw [CompletedGauss.primaryGenerator_mul] at hn
  rw [CompletedGauss.primaryGenerator_mul, CompletedGauss.primaryGenerator_mul, show CompletedGauss.primaryGenerator (d.square ^ 2) = CompletedGauss.primaryGenerator d.square ^ 2 from map_pow CompletedGauss.primaryGeneratorHom d.square 2] at hb
  have hc := (mul_ne_zero_iff.mp hn).1
  have ht : CompletedGauss.primaryGenerator d.square ≠ 0 := by
    grind
  refine ⟨hc, (mul_ne_zero_iff.mp hn).2, (mul_ne_zero_iff.mp ((mul_ne_zero_iff.mp hb).1)).2, ht, ?_⟩
  rw [CompletedGauss.primaryGenerator_mul]
  exact mul_ne_zero hc ht

theorem HybridColumnData.residual_norm_bounds
    (N B C T : ℝ) (hN : 0 ≤ N) (_hB : 0 ≤ B) (hC : 0 < C) (hT : 0 < T)
    (hn : (Ideal.absNorm (d.common * d.residualN) : ℝ) ≤ N)
    (hb : (Ideal.absNorm (d.common * d.residualB * d.square ^ 2) : ℝ) ≤ B)
    (hc : C ≤ (Ideal.absNorm d.common : ℝ))
    (ht : T ≤ (Ideal.absNorm d.square : ℝ)) :
    Ideal.absNorm d.residualN ≤ N / C ∧
    Ideal.absNorm d.residualB ≤ B / (C * T ^ 2) ∧
    Ideal.absNorm (d.residualN * d.residualB) ≤ N * B / (C ^ 2 * T ^ 2) := by
  have hb' := hb
  simp only [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow] at hn hb'
  have hm : Ideal.absNorm d.residualN ≤ N / C := by
    apply (le_div_iff₀ hC).mpr
    nlinarith
  have hh : Ideal.absNorm d.residualB ≤ B / (C * T ^ 2) := by
    apply (le_div_iff₀ (mul_pos hC (sq_pos_of_pos hT))).mpr
    calc
      _ ≤ _ := by
        calc
          _ = C * Ideal.absNorm d.residualB * T ^ 2 := by ring
          _ ≤ _ := by gcongr
      _ ≤ B := hb'
  refine ⟨hm, hh, ?_⟩
  calc
    _ = _ := by
      simp
    _ ≤ _ :=
      mul_le_mul hm hh (Nat.cast_nonneg _) (div_nonneg hN hC.le)
    _ = _ := by ring

end

theorem HybridColumnData.reconstruct_injective :
    Function.Injective HybridColumnData.reconstruct := by
  intro d e he
  have hn : d.common * d.residualN = e.common * e.residualN := congrArg Prod.fst he
  have hb : d.square ^ 2 * (d.common * d.residualB) =
      e.square ^ 2 * (e.common * e.residualB) := by
    simpa only [HybridColumnData.reconstruct, mul_comm] using congrArg Prod.snd he
  obtain ⟨ht, hg⟩ := QuadraticSquarefreeKernel.squarefree_decomposition_unique
    d.square_ne_zero e.square_ne_zero d.g_squarefree e.g_squarefree hb
  have hc : d.common = e.common := by
    calc
      _ = gcd (d.common * d.residualN) (d.common * d.residualB) := d.common_eq_gcd
      _ = gcd (e.common * e.residualN) (e.common * e.residualB) := by grind
      _ = e.common := e.common_eq_gcd.symm
  rw [hc] at hn hg
  have hm := mul_left_cancel₀ e.common_ne_zero hn
  have hh := mul_left_cancel₀ e.common_ne_zero hg
  cases d
  cases e
  grind

def HybridColumnData.toOriginal (d : HybridColumnData) :
    {p : Ideal Eis × Ideal Eis // Squarefree p.1 ∧ p.2 ≠ 0} :=
  ⟨d.reconstruct, d.n_squarefree,
    mul_ne_zero d.g_squarefree.ne_zero (pow_ne_zero 2 d.square_ne_zero)⟩

theorem HybridColumnData.toOriginal_bijective : Function.Bijective HybridColumnData.toOriginal := by
  constructor
  · intro d e he
    exact reconstruct_injective (congrArg Subtype.val he)
  · intro p
    obtain ⟨c, m, h, t, hn, hb, hcs, hms, hhs, hcm, hch, hmh, ht⟩ :=
      show ∃ c m h t : Ideal ActualEisensteinCubic.O, p.val.1 = c * m ∧ p.val.2 = c * h * t ^ 2 ∧ Squarefree c ∧ Squarefree m ∧ Squarefree h ∧ IsRelPrime c m ∧ IsRelPrime c h ∧ IsCoprime m h ∧ t ≠ 0 by
          have hn := p.property.1
          let g := QuadraticSquarefreeKernel.squarefreePart p.val.2
          let t := QuadraticSquarefreeKernel.squarePart p.val.2
          let c := gcd p.val.1 g
          let m := CanonicalQuadraticSieve.idealQuotient c p.val.1
          let h := CanonicalQuadraticSieve.idealQuotient c g
          have hcn : c ∣ p.val.1 := gcd_dvd_left p.val.1 g
          have hcg : c ∣ g := gcd_dvd_right p.val.1 g
          have hnm : p.val.1 = c * m := (CanonicalQuadraticSieve.idealQuotient_mul hcn).symm
          have hgh : g = c * h := (CanonicalQuadraticSieve.idealQuotient_mul hcg).symm
          have hbgt : p.val.2 = g * t ^ 2 := by
            rw [mul_comm]
            exact (QuadraticSquarefreeKernel.squarePart_sq_mul_squarefreePart p.val.2).symm
          obtain ⟨hcm, hcs, hms⟩ := squarefree_mul_iff.mp (hnm ▸ hn)
          obtain ⟨hch, _, hhs⟩ := squarefree_mul_iff.mp (hgh ▸ show Squarefree g from QuadraticSquarefreeKernel.squarefree_squarefreePart p.val.2)
          exact ⟨c, m, h, t, hnm, by grind, hcs, hms, hhs, hcm, hch, (CanonicalQuadraticSieve.gcd_eq_iff_quotient_coprime c p.val.1 g (ne_zero_of_dvd_ne_zero hn.ne_zero hcn) hcn hcg).mp rfl,
            QuadraticSquarefreeKernel.squarePart_ne_zero p.property.2⟩
    refine ⟨⟨c, m, h, t, ?_, squarefree_mul_iff.mpr ⟨hch, hcs, hhs⟩, hmh, ht⟩, ?_⟩
    · grind
    · apply Subtype.ext
      exact Prod.ext hn.symm hb.symm

section
variable (S : Finset (Ideal Eis × Ideal Eis))

def hybridColumnSupport  :=
  S.preimage HybridColumnData.reconstruct HybridColumnData.reconstruct_injective.injOn

@[simp] theorem mem_hybridColumnSupport
    (d : HybridColumnData) :
    d ∈ hybridColumnSupport S ↔ d.reconstruct ∈ S := Finset.mem_preimage

end

theorem hybrid_finite_column_reindex {A } [AddCommMonoid A]
    (S)
    (hS : ∀ p ∈ S, Squarefree p.1 ∧ p.2 ≠ 0)
    (f : Ideal Eis × Ideal Eis → A) :
    ∑ p ∈ S, f p = ∑ d ∈ hybridColumnSupport S, f d.reconstruct := by
  symm
  apply Finset.sum_preimage
  intro p hp hn
  obtain ⟨d, hd⟩ := HybridColumnData.toOriginal_bijective.surjective ⟨p, hS p hp⟩
  exact (hn ⟨d, congrArg Subtype.val hd⟩).elim
