module

public import OAI.NumberTheory.DirichletL.Descent.DescentProfiles
public import OAI.NumberTheory.DirichletL.Descent.Marks

@[expose] public noncomputable section

namespace OAI

open MeasureTheory FourierBridge

open scoped SchwartzMap FourierTransform

namespace SevenEighths.InverseInitialOverlapFourier

open InverseMoment

variable {σ ι : Type*} [DecidableEq σ] [DecidableEq ι]

section
variable (g : 𝓢(ℝ,ℂ)) (xj t : ℝ)

def density  := (𝓕 g) t*logPhase t xj

theorem density_norm : ‖density g xj t‖=‖(𝓕 g) t‖ := by
  simp only [density,norm_mul,logPhase_norm,mul_one]

end

lemma phase_neg (t x) : logPhase (-t) x=logPhase t (-x) := by
  unfold logPhase
  simp

lemma phase_sub (t xj xc y) :
    logPhase t xj*logPhase t xc*logPhase (-t) y=logPhase t (xj+xc-y) := by
  rw [phase_neg,←logPhase_add,←logPhase_add]
  rfl

lemma fourier_phase_integrable (g : 𝓢(ℝ,ℂ)) (x) (a) :
    Integrable (fun t:ℝ=>(𝓕 g) t*logPhase t x*a) := ((𝓕 g).integrable.mul_bdd (c:=1)
      (logPhase_continuous_left x).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t=>le_of_eq (logPhase_norm t x)))).mul_const a

theorem tuple_mark_phase (I) (L) (a : σ→ι→ℂ)
    (y : σ→ι→ℝ) (A) (t) :
    primeMark I L (fun i p=>a i p*logPhase (-t) (y i p)) A =
      ∑p∈I.pi L,(∏i∈I.attach,if p i.val i.property∈A then a i.val (p i.val i.property) else 0)*
        logPhase (-t) (∑i∈I.attach,y i.val (p i.val i.property)) := by
  rw [primeMark_eq_tuple_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [logPhase_sum,←Finset.prod_mul_distrib]
  simp

variable (g : 𝓢(ℝ,ℂ)) (I : Finset σ) (L : σ→Finset ι) (a : σ→ι→ℂ) (y : σ→ι→ℝ) (A : Finset ι) (xj xc : ℝ)

theorem overlap_tuple_separation :
    ∑p∈I.pi L,(∏i∈I.attach,if p i.val i.property∈A then a i.val (p i.val i.property) else 0)*
      g (xj+xc-∑i∈I.attach,y i.val (p i.val i.property)) =
      ∫t:ℝ,density g xj t*logPhase t xc*
        primeMark I L (fun i p=>a i p*logPhase (-t) (y i p)) A := by
  simp_rw [tuple_mark_phase]
  simp only [Finset.mul_sum,density]
  have he (p : ∀i∈I,ι) (t:ℝ) :
      (𝓕 g) t*logPhase t xj*logPhase t xc*
        ((∏i∈I.attach,if p i.val i.property∈A then a i.val (p i.val i.property) else 0)*
          logPhase (-t) (∑i∈I.attach,y i.val (p i.val i.property))) =
      (𝓕 g) t*logPhase t (xj+xc-∑i∈I.attach,y i.val (p i.val i.property))*
        ∏i∈I.attach,if p i.val i.property∈A then a i.val (p i.val i.property) else 0 := by
    rw [←phase_sub]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun p hp=>fourier_phase_integrable g _ _)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [integral_mul_const]
  have hinv := schwartz_logPhase_inversion g
    (xj+xc-∑i∈I.attach,y i.val (p i.val i.property))
  grind

theorem overlap_mode_integrable :
    Integrable (fun t =>density g xj t*logPhase t xc*
      primeMark I L (fun i p=>a i p*logPhase (-t) (y i p)) A) := by
  simp_rw [tuple_mark_phase]
  simp only [Finset.mul_sum,density]
  apply integrable_finsetSum
  intro p hp
  convert fourier_phase_integrable g
    (xj+xc-∑i∈I.attach,y i.val (p i.val i.property))
    (∏i∈I.attach,if p i.val i.property∈A then a i.val (p i.val i.property) else 0) using 1
  funext t
  rw [←phase_sub]
  ring
