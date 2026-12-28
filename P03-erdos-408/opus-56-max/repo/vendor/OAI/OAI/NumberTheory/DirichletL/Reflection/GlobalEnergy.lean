module

public import OAI.NumberTheory.DirichletL.Reflection.WholePair

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CanonicalQuadraticSieve

open scoped Classical

noncomputable section

variable {φ σ : Type*} [Fintype φ] [Fintype σ] {N a c : Eis} {mode : Bool}

lemma fullRaySector_subset (N) (rows) (r) :
    fullRaySector N rows r⊆rows := Finset.filter_subset _ _

theorem literal_global_sector_energy [Fintype (Eis⧸Ideal.span {N^2})]
    (F : PrimeFamily φ) (rows Pset : Finset (Ideal Eis))
    (S : Ideal Eis→PrimeFamily σ) (hrows : ∀ K∈rows,Admissible K) (jF : φ→ℕ)
    (D : ∀ K : rows,∀ P : Pset,IsCoprime K.val P.val→
      ControlledStratumArithmetic (F.reflected K.val (hrows K.val K.property) (S P.val)).generator N a c mode)
    (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode)) (hc : c≠0)
    (W : ℝ→ℂ) (θ X : ℝ) (r aw : Ideal Eis→ℂ) (B : ℝ)
    (hsector : ∀ r₀ p₀ : Eis⧸Ideal.span {N^2},
      ∃ E : SectorArithmetic (N:=N) F (fullRaySector N rows r₀) (fullRaySector N Pset p₀) S
        (fun K hK => hrows K (fullRaySector_subset N rows r₀ hK)) s hc,
        (∀ (K : fullRaySector N rows r₀) (P : fullRaySector N Pset p₀) hp,
          E.completion K P hp=D ⟨K.val, fullRaySector_subset N rows r₀ K.property⟩
            ⟨P.val, fullRaySector_subset N Pset p₀ P.property⟩ hp) ∧
        ∑ K : fullRaySector N rows r₀,‖literalWholeRow F K.val
          (hrows K.val (fullRaySector_subset N rows r₀ K.property)) S jF (fullRaySector N Pset p₀)
          (E.completion K) s hc W θ X r aw‖^2 ≤B) :
    ∑ K : rows,‖literalWholeRow F K.val (hrows K.val K.property) S jF Pset
      (D K) s hc W θ X r aw‖^2 ≤(Fintype.card (Eis⧸Ideal.span {N^2}):ℝ)^3*B := by
  let f := literalPairEntry F rows Pset S hrows jF D s hc W θ X r aw
  have hs (r₀ p₀ : Eis⧸Ideal.span {N^2}) :
      ∑ K∈fullRaySector N rows r₀,‖∑ P∈fullRaySector N Pset p₀,f K P‖^2 ≤B := by
    obtain ⟨E,hE,hbound⟩ := hsector r₀ p₀
    have he : ∑ K : fullRaySector N rows r₀,‖literalWholeRow F K.val
          (hrows K.val (fullRaySector_subset N rows r₀ K.property)) S jF (fullRaySector N Pset p₀)
          (E.completion K) s hc W θ X r aw‖^2 =
        ∑ K∈fullRaySector N rows r₀,‖∑ P∈fullRaySector N Pset p₀,f K P‖^2 := by
      let fl := literalPairEntry F (fullRaySector N rows r₀) (fullRaySector N Pset p₀) S
        (fun K hK => hrows K (fullRaySector_subset N rows r₀ hK)) jF E.completion s hc W θ X r aw
      calc
        _ = _ := by
          apply Finset.sum_congr rfl
          intro K hK
          apply congrArg (fun z => ‖z‖^2)
          exact literalWholeRow_eq_pairs F (fullRaySector N rows r₀) (fullRaySector N Pset p₀) S
            (fun K hK => hrows K (fullRaySector_subset N rows r₀ hK)) jF E.completion s hc W θ X r aw K
        _ = _ :=
          Finset.sum_coe_sort _ (fun K => ‖∑ P∈fullRaySector N Pset p₀,fl K P‖^2)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro K hK
          apply congrArg (fun z => ‖z‖^2)
          apply Finset.sum_congr rfl
          intro P hP
          exact show literalPairEntry F (fullRaySector N rows r₀) (fullRaySector N Pset p₀) S (fun K hK => hrows K ((fullRaySector_subset N rows r₀) hK)) jF E.completion s hc W θ X r aw K P= literalPairEntry F rows Pset S hrows jF D s hc W θ X r aw K P by
              simp only [literalPairEntry,dite_eq_left hK,dite_eq_left hP,dite_eq_left ((fullRaySector_subset N rows r₀) hK),dite_eq_left ((fullRaySector_subset N Pset p₀) hP)]
              grind
    linarith
  have he : ∑ K : rows,‖literalWholeRow F K.val (hrows K.val K.property) S jF Pset
      (D K) s hc W θ X r aw‖^2 =∑ K∈rows,‖∑ P∈Pset,f K P‖^2 := by
    calc
      _ = _ := by
        apply Finset.sum_congr rfl
        intro K hK
        exact congrArg (fun z => ‖z‖^2) (literalWholeRow_eq_pairs F rows Pset S hrows jF D s hc W θ X r aw K)
      _ = _ := Finset.sum_coe_sort rows (fun K => ‖∑ P∈Pset,f K P‖^2)
  linarith [show ∑ K∈rows,‖∑ P∈Pset,f K P‖^2 ≤(Fintype.card (Eis⧸Ideal.span {N^2}):ℝ)^3*B by
      rw [←sum_fullRaySectors N rows _]
      calc
        _ ≤ ∑ r : Eis⧸Ideal.span {N^2}, Fintype.card (Eis⧸Ideal.span {N^2}) ^2*B := by
          apply Finset.sum_le_sum
          intro r hr
          have hh := weighted_finite_row_energy_uniform (Finset.univ : Finset (Eis⧸Ideal.span {N^2}))
            (fullRaySector N rows r) (fun _ => (1:ℂ))
            (fun p K => ∑ P∈fullRaySector N Pset p,f K P) B (fun p _ => hs r p)
          simp only [one_mul,norm_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hh
          grind [sum_fullRaySectors]
        _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring]
