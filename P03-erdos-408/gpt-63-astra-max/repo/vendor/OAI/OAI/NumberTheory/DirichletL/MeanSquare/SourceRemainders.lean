module

public import OAI.NumberTheory.DirichletL.MeanSquare.HighRadialBounds
public import OAI.NumberTheory.DirichletL.CubicSieve.PaddedPassage

@[expose] public noncomputable section

namespace OAI.FirstPassCubeLabels
open scoped Topology SchwartzMap
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff
open EisensteinSchwartzPoisson (paperRadialFourier)
open MixedCrossSeparation (columnCoefficient columnPrimeCoprime)

section
variable {ι : Type*} [DecidableEq ι]
  (p : ι→O) (hp : ∀i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀i,lambda∉⟮p i⟯)

section
variable (N P B : Finset ι) (v : ι→ℕ) (ε₁ ε₂ : ι→Bool)

lemma threeBlockExponent_ne_zero_on :
    ∀i∈N∪P∪cubeActiveSupport B v ε₁ ε₂,threeBlockExponent N P v ε₁ ε₂ i≠0 := by
  intro i hi
  by_cases hn:i∈N
  · simp [threeBlockExponent,hn]
  by_cases hp':i∈P
  · simp [threeBlockExponent,hn,hp']
  · have hiC:i∈cubeActiveSupport B v ε₁ ε₂ := by simpa [hn,hp'] using hi
    simp only [threeBlockExponent,ite_eq_right hn,ite_eq_right hp']
    exact ZMod.val_eq_zero _ |>.not.mpr (Finset.mem_filter.mp hiC).2

lemma threeBlockExponent_lt_six_on :
    ∀i∈N∪P∪cubeActiveSupport B v ε₁ ε₂,threeBlockExponent N P v ε₁ ε₂ i<6 := by
  intro i hi
  unfold threeBlockExponent
  split_ifs <;> first | omega | exact ZMod.val_lt _

end

variable (hc : ∀i,ringChar (O⧸⟮p i⟯)≠2) (N P B : Finset ι) (v : ι→ℕ) (ε₁ ε₂ : ι→Bool)
  (C₁ C₂ : Finset ι→ℂ)
include hc

lemma threeGaussRowFactor_norm_le (d h : O) :
    ‖threeGaussRowFactor p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ d h‖≤‖C₁ N‖*‖C₂ P‖ := by
  let S := N∪P∪cubeActiveSupport B v ε₁ ε₂
  let e := threeBlockExponent N P v ε₁ ε₂
  have hG := FiniteGaussPhase.norm_canonicalProductGauss
    (fun i:S=>p i.val) (fun i=>hp i.val) (columnPrimeCoprime p hcop S)
    (fun i=>hg i.val) (fun i=>hc i.val) (fun i=>e i.val)
    (fun i=>threeBlockExponent_ne_zero_on N P B v ε₁ ε₂ i.val i.property)
    fun i=>threeBlockExponent_lt_six_on N P B v ε₁ ε₂ i.val i.property
  change ‖star (columnCoefficient p hp hcop hg N*C₁ N)*
    (columnCoefficient p hp hcop hg P*C₂ P)*
    FiniteGaussPhase.canonicalProductGauss (fun i:S=>p i.val) (fun i=>hp i.val)
      (columnPrimeCoprime p hcop S) (fun i=>hg i.val) (fun i=>e i.val)*
    (blockRow p hg S e d*star (blockRow p hg S e h))‖≤_
  simp only [norm_mul,norm_star,SecondPassArithmetic.columnCoefficient_norm_one p hp hcop hg hc,
    hG,one_mul,mul_one]
  apply mul_le_of_le_one_right <| mul_nonneg (norm_nonneg _) <| norm_nonneg _
  exact mul_le_of_le_one_left (norm_nonneg _)
    (blockRow_norm_le_one p hg S e d) |>.trans <| blockRow_norm_le_one p hg S e h

lemma canonicalPairMode_norm_le (W : 𝒮ℂ) (V₁ V₂ : ℝ→ℂ)
    (X₁ X₂ K : ℝ) (hK : 0<K) (d h : O) :
    ‖canonicalPairMode p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K d h‖≤
      ‖V₁ <| columnLog p X₁ N‖*‖V₂ <| columnLog p X₂ P‖*
        (K/‖eisEmbedding <| ∏i∈N∪P∪cubeActiveSupport B v ε₁ ε₂,p i‖)*
        (‖C₁ N‖*‖C₂ P‖)*
      ‖paperRadialFourier W <| K/(‖eisEmbedding d‖^2*
        primeProductNorm p (N∪P∪cubeActiveSupport B v ε₁ ε₂))*‖eisEmbedding h‖^2‖ := by
  have hn : 0<‖eisEmbedding <| ∏i∈N∪P∪cubeActiveSupport B v ε₁ ε₂,p i‖ :=
    norm_pos_iff.mpr <| eisEmbedding_ne_zero <| Finset.prod_ne_zero_iff.mpr fun i hi=>hp i
  have ha : K*‖eisEmbedding h‖^2/(‖eisEmbedding d‖^2*
      primeProductNorm p (N∪P∪cubeActiveSupport B v ε₁ ε₂)) =
      K/(‖eisEmbedding d‖^2*primeProductNorm p (N∪P∪cubeActiveSupport B v ε₁ ε₂))*
        ‖eisEmbedding h‖^2 := by ring
  simp only [canonicalPairMode,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hK,abs_of_pos hn,ha]
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left
        (threeGaussRowFactor_norm_le p hp hcop hg hc N P B v ε₁ ε₂ C₁ C₂ d h) <| by positivity) <| by ring

end

theorem full_uniform_canonicalPairMode_remainder (A : ℕ) :
    ∃ (s : Finset (ℕ×ℕ)) (C : ℝ),0<C ∧
    ∀ {ι : Type*} [DecidableEq ι]
      (p : ι→O) (hp : ∀i,p i≠0) [MaximalSpans p]
      (hcop : CoprimeSpans p)
      (hg : ∀i,lambda∉⟮p i⟯) (_hc : ∀i,ringChar (O⧸⟮p i⟯)≠2)
      (N P B : Finset ι) (v : ι→ℕ) (ε₁ ε₂ : ι→Bool)
      (C₁ C₂ : Finset ι→ℂ) (W : 𝒮ℂ) (V₁ V₂ : ℝ→ℂ)
      (X₁ X₂ K H : ℝ),0<K → 0≤H → ∀(d : O),d≠0 → ∀T:Finset O,
      let S := (N∪P)∪cubeActiveSupport B v ε₁ ε₂
      let scale := K/(‖eisEmbedding d‖^2*primeProductNorm p S)
      (∀h:O,h∉T → H≤scale*‖eisEmbedding h‖^2) →
      ‖∑'h:{h:O // h∉T},canonicalPairMode p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K d h.val‖≤
      (‖V₁ (columnLog p X₁ N)‖*‖V₂ (columnLog p X₂ P)‖*
        (K/‖eisEmbedding (∏i∈S,p i)‖)*(‖C₁ N‖*‖C₂ P‖))*
      ((C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)/((min 1 scale)^2*(1+H)^A)) := by
  obtain ⟨s,C,hC,hb⟩ := EisensteinSchwartzPoisson.paperRadialFourier_lattice_tail A
  refine ⟨s,C,hC,?_⟩
  intro ι _ p hp _ hcop hg hc N P B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K H hK hH d hd T
  dsimp only
  intro hT
  let S := (N∪P)∪cubeActiveSupport B v ε₁ ε₂
  let scale := K/(‖eisEmbedding d‖^2*primeProductNorm p S)
  let c := ‖V₁ (columnLog p X₁ N)‖*‖V₂ (columnLog p X₂ P)‖*
        (K/‖eisEmbedding (∏i∈S,p i)‖)*(‖C₁ N‖*‖C₂ P‖)
  have hscale := div_pos hK (mul_pos
    (sq_pos_of_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero hd))) (primeProductNorm_pos p hp S))
  have hc0 : 0≤c := by dsimp [c]; positivity
  let small := {h|h∉T}
  let large := {h|H≤scale*‖eisEmbedding h‖^2}
  let f : small→large := fun h=>⟨h.val,hT h.val h.property⟩
  have hfi : Function.Injective f := fun a b hab => Subtype.ext (congrArg (fun x =>x.val) hab)
  have hrad := EisensteinSchwartzPoisson.paperRadialFourier_lattice_summable_norm W scale hscale
  have hmajor := (hrad.subtype small).mul_left c
  have hpnt (h:small) :=
    canonicalPairMode_norm_le p hp hcop hg hc N P B v ε₁ ε₂ C₁ C₂ W V₁ V₂ X₁ X₂ K hK d h.val
  have hsmall := Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hpnt hmajor
  exact le_trans
    (le_trans (norm_tsum_le_tsum_norm hsmall) (hsmall.tsum_le_tsum hpnt hmajor))
    (le_of_eq_of_le
      tsum_mul_left
      (le_trans
        (mul_le_mul_of_nonneg_left ((hrad.subtype small).tsum_le_tsum_of_inj f hfi
        (fun _ _=>norm_nonneg _) (fun _=>le_rfl) (hrad.subtype large)) hc0)
        (mul_le_mul_of_nonneg_left (hb W scale H hscale hH) hc0)))

end OAI.FirstPassCubeLabels
