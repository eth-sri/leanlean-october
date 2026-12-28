module

public import Erdos821.P3Clean.BigRefresh
public import Erdos821.P3Clean.DensityIdentification

/-! Density factors for the tilted active labels and their fresh integrations. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable (F : FixedData) (n : ℕ)

def activeDensity {M } (a : P.BigLabels M)  :=
  bigProductMass (fun _ p => (baselinePrime F n p.val)⁻¹) a

def freshDensity (ν : Pattern P J F.ell m)
    (a)  :=
  bigFreshMass ν (fun _ p => (baselinePrime F n p.val)⁻¹) a

theorem tiltedIdealMass_density {M : ℕ} (a : P.BigLabels M) :
    tiltedIdealMass F n a = P.idealMass a * activeDensity F n a := by
  unfold tiltedIdealMass PrimeGroups.idealMass activeDensity bigProductMass
  simp only [tiltedMu_eq_mu_mul, Finset.prod_mul_distrib]

theorem tiltedFreshMass_density (ν : Pattern P J F.ell m)
    (a : P.BigLabels (J + F.ell)) :
    tiltedFreshMass F n ν a = ν.freshMass a * freshDensity F n ν a := by
  unfold tiltedFreshMass Pattern.freshMass freshDensity bigFreshMass
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : ν.shared g.val i
  · grind
  · simp only [ite_eq_right hi, tiltedMu_eq_mu_mul]

theorem activeDensity_pos
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    {M : ℕ} (a : P.BigLabels M) : 0 < activeDensity F n a := by
  unfold activeDensity bigProductMass
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  exact inv_pos.mpr (hb g _)

theorem freshDensity_pos (ν : Pattern P J F.ell m)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (a : P.BigLabels (J + F.ell)) : 0 < freshDensity F n ν a := by
  unfold freshDensity bigFreshMass
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact zero_lt_one
  · exact inv_pos.mpr (hb g _)

end

theorem bigProductMass_actBig {M : ℕ}
    (mu : (g : P.BigGroup) → P.Prime g.val → ℝ) (p : P.BigPermutations M) (a : P.BigLabels M) :
    bigProductMass mu (P.actBig p a) = bigProductMass mu a := by
  apply Finset.prod_congr rfl
  intro g _
  exact Equiv.prod_comp (p g) (fun i => mu g _)

variable (F : FixedData) (n : ℕ) {M : ℕ} (p : P.BigPermutations M) (a : P.BigLabels M)

theorem activeDensity_actBig :
    activeDensity F n (P.actBig p a) = activeDensity F n a :=
  bigProductMass_actBig _ p a

theorem tiltedIdealMass_actBig :
    tiltedIdealMass F n (P.actBig p a) = tiltedIdealMass F n a :=
  bigProductMass_actBig _ p a
