module

public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerCanonical

@[expose] public noncomputable section

namespace OAI

open IdealMobiusDivisorSum SevenEighths.InverseMoment

namespace SevenEighths.InverseInitialEnergyCallerOpposite

def negativeChild (c : InitialChild) : InitialChild := (c.1,c.2.1,-c.2.2)

theorem energy_neg_rows (T labels : Finset (Ideal Eis)) (rows)
    (hneg : ∀ k∈rows,-k∈rows) (J) (F : InitialChild→ℂ) :
    ∑ t∈T,((idealDivisors t).card:ℝ)^J *
      ∑ f∈labels,((idealDivisors f).card:ℝ)^(J+1) *
        ∑ k∈rows,‖F (negativeChild (t,f,k))‖^2 =
    ∑ t∈T,((idealDivisors t).card:ℝ)^J *
      ∑ f∈labels,((idealDivisors f).card:ℝ)^(J+1) *
        ∑ k∈rows,‖F (t,f,k)‖^2 := by
  apply Finset.sum_congr rfl
  intro t ht
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  congr 1
  apply Finset.sum_bij (fun k _=>-k)
  · exact hneg
  · simp
  · grind
  · intro k hk
    rfl
