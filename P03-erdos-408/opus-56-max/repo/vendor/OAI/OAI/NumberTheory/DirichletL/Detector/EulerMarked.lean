module

public import OAI.NumberTheory.DirichletL.Detector.EulerFinsupp

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped Classical Topology

namespace SevenEighths.ProbeEulerFinsupp

variable {α β : Type*} [AddCommMonoid β]

variable (T : Finset α) (m f : α→β→ℂ)

def markedArray (v : α→₀β)  :=
  (∏a∈T,m a (v a))*v.prod f

def markedLocal (a) (b)  :=
  (if a∈T then m a b else 1)*f a b

theorem marked_hasProd (h0 : ∀a,f a 0=1)
    (hs : Summable (fun v : α→₀β=>‖v.prod f‖))
    (hm : ∀a∈T,∀b,‖m a b‖≤1) :
    HasProd (fun a=>∑'b,markedLocal T m f a b) (∑'v : α→₀β,markedArray T m f v) := by
  have hf (a : α) : Summable (fun b=>‖f a b‖) := by
    have hh := hs.comp_injective (Finsupp.single_injective a)
    simpa only [Function.comp_def,Finsupp.prod_single_index (h0 a)] using hh
  change Tendsto (fun S=>∏a∈S,∑'b,markedLocal T m f a b) atTop _
  apply (show Tendsto (fun S=>∑'v : α→₀β, if v.support⊆S then markedArray T m f v else 0) atTop (𝓝 (∑'v : α→₀β,markedArray T m f v)) by
      apply tendsto_tsum_of_dominated_convergence hs
      · intro v
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop v.support] with S hS
        grind
      · apply Filter.Eventually.of_forall
        intro S v
        split_ifs
        · rw [markedArray,norm_mul]
          apply mul_le_of_le_one_left (norm_nonneg _)
          rw [norm_prod]
          exact Finset.prod_le_one₀ (fun _ _=>norm_nonneg _) (fun a ha=>hm a ha _)
        simp).congr'
  filter_upwards [eventually_ge_atTop T] with S hTS
  rw [← show ∑'v : {v : α→₀β // (v.support:Set α)⊆S},markedArray T m f v.val = ∏a∈S,∑'b,markedLocal T m f a b by
      let e : {v : α→₀β // (v.support:Set α)⊆S} ≃ (S→β) :=
        (Finsupp.restrictSupportEquiv (S:Set α) β).trans Finsupp.equivFunOnFinite
      have he (v : {v : α→₀β // (v.support:Set α)⊆S}) :
          markedArray T m f v.val=∏a:S,markedLocal T m f a.val (e v a) := by
        rw [show markedArray T m f v.val=∏a∈S,markedLocal T m f a (v.val a) by
            simp only [markedArray,markedLocal,Finset.prod_mul_distrib]
            congr 1
            · symm
              rw [←Finset.prod_subset hTS]
              · simp
              grind
            · exact Finsupp.prod_of_support_subset v.val v.property _ (fun a _=>h0 a)]
        exact (Finset.prod_coe_sort S _).symm
      have hg (a : α) : Summable (fun b=>‖markedLocal T m f a b‖) := by
        apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (hf a)
        intro b
        rw [markedLocal,norm_mul]
        apply mul_le_of_le_one_left (norm_nonneg _)
        split_ifs with ha
        · grind
        · simp
      simp_rw [he]
      rw [e.tsum_eq (fun v : S→β=>∏a:S,markedLocal T m f a.val (v a)), (finitePi (fun a:S=>markedLocal T m f a.val) (fun a=>hg a.val)).2]
      exact Finset.prod_coe_sort S (fun a=>∑'b,markedLocal T m f a b)]
  trans ∑'v : α→₀β,{v : α→₀β | (v.support:Set α)⊆S}.indicator (markedArray T m f) v
  · apply tsum_congr
    intro v
    simp only [Set.indicator,Set.mem_ofPred_eq,Finset.coe_subset]
  · exact (tsum_subtype {v : α→₀β | v.support⊆S} (markedArray T m f)).symm
