module

public import OAI.NumberTheory.DirichletL.MeanSquare.HighRadialBounds
public import OAI.NumberTheory.DirichletL.CubicSieve.PaddedPassage

public section

namespace OAI

open MulChar Finset Complex ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped SchwartzMap

namespace FirstPassCubeLabels

section

open ConcreteTraceCRT (eisEmbedding eisEmbedding_ne_zero)

open EisensteinSchwartzPoisson (paperRadialFourier)

open MixedCrossSeparation (columnCoefficient columnPrimeCoprime)

section

variable {ι : Type*} [DecidableEq ι]

variable (N P B : Finset ι) (v : ι→ℕ) (ε₁ ε₂ : ι→Bool)

lemma threeBlockExponent_ne_zero_on :
    ∀i∈ N∪P ∪cubeActiveSupport B v ε₁ ε₂,threeBlockExponent N P v ε₁ ε₂ i≠0 := by
  intro i hi
  by_cases hn:i∈N
  · simp [threeBlockExponent,hn]
  by_cases hp':i∈P
  · simp [threeBlockExponent,hn,hp']
  · simp only [threeBlockExponent,ite_eq_right hn,ite_eq_right hp']
    exact (ZMod.val_eq_zero _).not.mpr (Finset.mem_filter.mp (show i∈cubeActiveSupport B v ε₁ ε₂ by grind)).2

lemma threeBlockExponent_lt_six_on :
    ∀i∈ N∪P ∪cubeActiveSupport B v ε₁ ε₂,threeBlockExponent N P v ε₁ ε₂ i<6 := by
  intro i hi
  unfold threeBlockExponent
  grind

end

theorem full_uniform_canonicalPairMode_remainder (A) :
    ∃ (s : Finset (ℕ×ℕ)) (C : ℝ),0<C ∧
    ∀ {ι : Type*} [DecidableEq ι]
      (p : ι→O) (hp : ∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal]
      (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
      (hg : ∀i,lambda∉Ideal.span {p i}) (_hc : ∀i,ringChar (O⧸Ideal.span {p i})≠2)
      (N P B : Finset ι) (v : ι→ℕ) (ε₁ ε₂ : ι→Bool)
      (C₁ C₂ : Finset ι→ℂ) (W : 𝓢(ℝ,ℂ)) (V₁ V₂ : ℝ→ℂ)
      (X₁ X₂ K H : ℝ),0<K → 0≤H → ∀(d : O),d≠0 → ∀T:Finset O,
      let S := N∪P ∪cubeActiveSupport B v ε₁ ε₂
      let scale := K/(‖eisEmbedding d‖^2*primeProductNorm p S)
      (∀h:O,h∉T → H≤scale*‖eisEmbedding h‖^2) →
      ‖∑'h:{h:O // h∉T},canonicalPairMode p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K d h.val‖≤
      ‖V₁ (columnLog p X₁ N)‖*‖V₂ (columnLog p X₂ P)‖*
        (K/‖eisEmbedding (∏i∈S,p i)‖)*(‖C₁ N‖*‖C₂ P‖) *
      (C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W /(min 1 scale ^2*(1+H)^A)) := by
  obtain ⟨s,C,hC,hb⟩ := EisensteinSchwartzPoisson.paperRadialFourier_lattice_tail A
  refine ⟨s,C,hC,?_⟩
  intro ι _ p hp _ hcop hg hc N P B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K H hK hH d hd T
  dsimp only
  intro hT
  let S := N∪P ∪cubeActiveSupport B v ε₁ ε₂
  let scale := K/(‖eisEmbedding d‖^2*primeProductNorm p S)
  let c := ‖V₁ (columnLog p X₁ N)‖*‖V₂ (columnLog p X₂ P)‖*
        (K/‖eisEmbedding (∏i∈S,p i)‖)*(‖C₁ N‖*‖C₂ P‖)
  have hscale := div_pos hK (mul_pos
    (sq_pos_of_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero hd))) (primeProductNorm_pos p hp S))
  have hc0 : 0≤c := by positivity
  let small : Set O := {h|h∉T}
  let large : Set O := {h|H≤scale*‖eisEmbedding h‖^2}
  let f : small→large := fun h=>⟨h.val,hT h.val h.property⟩
  have hrad := EisensteinSchwartzPoisson.paperRadialFourier_lattice_summable_norm W scale hscale
  have hmajor := (hrad.subtype small).mul_left c
  have hpnt (h:small) :
      ‖canonicalPairMode p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K d h.val‖≤
      c*‖paperRadialFourier W (scale*‖eisEmbedding h.val‖^2)‖ :=
    by
        simp only [canonicalPairMode,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos hK,abs_of_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i hi=>hp i)))),show K*‖eisEmbedding h.val‖^2/(‖eisEmbedding d‖^2* primeProductNorm p (N∪P ∪cubeActiveSupport B v ε₁ ε₂)) = K/(‖eisEmbedding d‖^2*primeProductNorm p (N∪P ∪cubeActiveSupport B v ε₁ ε₂)) * ‖eisEmbedding h.val‖^2 by ring]
        calc
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (by
                  let S := N∪P ∪cubeActiveSupport B v ε₁ ε₂
                  let e := threeBlockExponent N P v ε₁ ε₂
                  change ‖star (columnCoefficient p hp hcop hg N*C₁ N)*
                    (columnCoefficient p hp hcop hg P*C₂ P)*
                    FiniteGaussPhase.canonicalProductGauss (fun i:S=>p i.val) (fun i=>hp i.val)
                      (columnPrimeCoprime p hcop S) (fun i=>hg i.val) (fun i=>e i.val)*
                    (blockRow p hg S e d*star (blockRow p hg S e h.val))‖≤_
                  simp only [norm_mul,norm_star,SecondPassArithmetic.columnCoefficient_norm_one p hp hcop hg hc,
                    FiniteGaussPhase.norm_canonicalProductGauss
                          (fun i:S=>p i.val) (fun i=>hp i.val) (columnPrimeCoprime p hcop S)
                          (fun i=>hg i.val) (fun i=>hc i.val) (fun i=>e i.val)
                          (fun i=>threeBlockExponent_ne_zero_on N P B v ε₁ ε₂ i.val i.property)
                          (fun i=>threeBlockExponent_lt_six_on N P B v ε₁ ε₂ i.val i.property),one_mul,mul_one]
                  apply mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  exact (mul_le_of_le_one_left (norm_nonneg _)
                    (blockRow_norm_le_one p hg S e d)).trans (blockRow_norm_le_one p hg S e h.val)) (by positivity)
          _ = _ := by ring
  have hsmall := Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hpnt hmajor
  calc
    _ ≤ _ :=
      norm_tsum_le_tsum_norm hsmall
    _ ≤ _ :=
      hsmall.tsum_le_tsum hpnt hmajor
    _ = _ := tsum_mul_left
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left ((hrad.subtype small).tsum_le_tsum_of_inj f (by
          intro a b hab
          grind)
        (fun _ _=>norm_nonneg _) (fun _=>le_rfl) (hrad.subtype large)) hc0
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb W scale H hscale hH) hc0
