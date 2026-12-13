module

public import OAI.NumberTheory.DirichletL.Descent.SecondSourceEncoding
public import OAI.NumberTheory.DirichletL.Descent.SecondCauchy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open FirstPassCubeLabels SecondPassArithmetic InverseSecondFibers
open InverseInitialArithmetic (sourceIdeal sourceIdeal_ne_zero)
variable {ι : Type*} [DecidableEq ι] (p : ι → Eis)
  [MaximalSpans p]

section
variable {Jo Jn : ℕ} (u v : Eisˣ)

def actualSecondChild (x : MarkedSecondSource ι Jo Jn) : SecondChild :=
  secondChild <| originalSecondTuple p u v <| markedSecondOriginal p x

def actualSecondTriples
    (source : Finset <| MarkedSecondSource ι Jo Jn) : Finset OuterTriple :=
  source.image fun x => actualSecondChild p u v x |>.1

end

theorem actualSecondChild_nonzero (hp : ∀ i, p i ≠ 0)
    {Jo Jn : ℕ} (u v : Eisˣ) (x : MarkedSecondSource ι Jo Jn) (ht : x.quotient ≠ 0) :
    (actualSecondChild p u v x).2.1 ≠ 0 ∧
    (actualSecondChild p u v x).1.q0 ≠ 0 ∧
    (actualSecondChild p u v x).1.quotient ≠ 0 ∧
    (actualSecondChild p u v x).1.residual ≠ 0 := by
  refine ⟨?_,(Ideal.span_singleton_eq_bot.not.mpr <| primeProduct_ne_zero p hp _ _),ht,sourceIdeal_ne_zero p hp _⟩
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Ideal.span_singleton_eq_bot.not.mpr <| primeProduct_ne_zero p hp _ _) <| sourceIdeal_ne_zero p hp _)
    <| sourceIdeal_ne_zero p hp _) <| sourceIdeal_ne_zero p hp _

structure ActualSecondSourceConditions {Jo Jn : ℕ}
    (source : Finset <| MarkedSecondSource ι Jo Jn) : Prop where
  admissible : ∀ x ∈ source, x.cube.Admissible
  common_disjoint : ∀ x ∈ source, Disjoint x.firstCommon x.cube.support
  first_divisor : ∀ x ∈ source, x.firstDivisor ⊆ x.firstCommon∪x.cube.support
  second_divisor : ∀ x ∈ source, x.second.divisor ⊆ x.second.sourceCommon
  old_support : ∀ x ∈ source, ∀ i, (x.oldAssigned i).val ∣
      sourceIdeal p x.cube.support*sourceIdeal p x.firstCommon*x.quotient
  new_support : ∀ x ∈ source, ∀ i, x.newAssigned i ∈ x.second.sourceCommon∪x.second.overlap
  quotient_nonzero : ∀ x ∈ source, x.quotient ≠ 0

variable (hp : ∀ i, p i ≠ 0) (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1)
  (hcop : CoprimeSpans p)
  (hinj : Function.Injective <| spans p) {Jo Jn : ℕ} (u v : Eisˣ)
  (source : Finset <| MarkedSecondSource ι Jo Jn) (hs : ActualSecondSourceConditions p source)
include hp hpr hcop hinj hs

theorem actual_second_fiber_weight (c : SecondChild)
    (K : ℕ) (ho : Jo ≤ 2*K) (hn : Jn ≤ 2*K)
    (w : MarkedSecondSource ι Jo Jn → ℝ) (hw : ∀ x ∈ source, w x ≤ 1) :
    ∑ x ∈ source with actualSecondChild p u v x = c, w x ≤ secondDivisorWeight K c := by
  by_cases he : (source.filter (actualSecondChild p u v · = c)).Nonempty
  · obtain ⟨x,hx⟩ := he
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
    obtain ⟨hf,hq,ht,hr⟩ := actualSecondChild_nonzero p hp u v x <| hs.quotient_nonzero x hx
    rw [he] at hf hq ht hr
    calc
      _ ≤ (source.filter (fun x => actualSecondChild p u v x = c) |>.card : ℝ) :=
        le_of_le_of_eq (Finset.sum_le_sum fun x hx => hw x (Finset.mem_filter.mp hx).1) <| by simp
      _ ≤ _ := by
        dsimp only [secondDivisorWeight,actualSecondChild]
        exact_mod_cast (actual_marked_second_source_fiber p hp hpr hcop hinj u v source
          hs.admissible hs.common_disjoint hs.first_divisor hs.second_divisor hs.old_support hs.new_support
          c.1 c.2.1 c.2.2 hf hq ht hr K ho hn)
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp only [Finset.sum_empty]
    unfold secondDivisorWeight
    positivity

variable (labels : EisIdeals) (rows : Finset Eis)
  (hchild : ∀ x ∈ source, (actualSecondChild p u v x).2.1 ∈ labels ∧
    (actualSecondChild p u v x).2.2 ∈ rows)
  (K : ℕ) (ho : Jo ≤ 2*K) (hn : Jn ≤ 2*K)
include hchild ho hn

theorem actual_second_energy_projection
    (w : MarkedSecondSource ι Jo Jn → ℝ) (hw : ∀ x ∈ source, w x ≤ 1) (F : SecondChild → ℂ) :
    ∑ x ∈ source, w x * ‖F <| actualSecondChild p u v x‖^2 ≤
      ∑ γ ∈ actualSecondTriples p u v source,
        tripleDivisorWeight K γ * secondLabelEnergy K labels rows F γ := by
  have hb := fiber_energy_bound source (actualSecondTriples p u v source ×ˢ (labels ×ˢ rows))
    (actualSecondChild p u v) w (secondDivisorWeight K) (‖F ·‖^2) (by
      intro x hx
      exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,Finset.mem_product.mpr <| hchild x hx⟩)
    (fun _ _ => sq_nonneg _) fun c _ => actual_second_fiber_weight p hp hpr hcop hinj u v source hs c K ho hn w hw
  apply hb.trans_eq
  simp only [Finset.sum_product,secondDivisorWeight,tripleDivisorWeight,secondLabelEnergy,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro γ hγ
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem actual_second_weighted_count
    (w : MarkedSecondSource ι Jo Jn → ℂ) (hw : ∀ x ∈ source, ‖w x‖ ≤ 1)
    (F G : SecondChild → ℂ) :
    ‖∑ x ∈ source, w x * F (actualSecondChild p u v x) * star (G <| actualSecondChild p u v x)‖ ≤
      Real.sqrt (∑ γ ∈ actualSecondTriples p u v source,
        tripleDivisorWeight K γ * secondLabelEnergy K labels rows F γ) *
      Real.sqrt (∑ γ ∈ actualSecondTriples p u v source,
        tripleDivisorWeight K γ * secondLabelEnergy K labels rows G γ) := by
  apply DescentWeightedCauchy.weighted_cauchy source w (F ∘ actualSecondChild p u v)
    (G ∘ actualSecondChild p u v) |>.trans
  exact mul_le_mul
    (Real.sqrt_le_sqrt (actual_second_energy_projection p hp hpr hcop hinj u v source hs labels rows hchild K ho hn (‖w ·‖) hw F))
    (Real.sqrt_le_sqrt (actual_second_energy_projection p hp hpr hcop hinj u v source hs labels rows hchild K ho hn (‖w ·‖) hw G))
    (Real.sqrt_nonneg _) <| Real.sqrt_nonneg _

end OAI.SevenEighths.InverseMoment
