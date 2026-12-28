module

public import OAI.NumberTheory.DirichletL.Detector.LowInverseEnergy
public import OAI.NumberTheory.DirichletL.Detector.LowActualEnergies

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open ConcretePrimeRowBridge

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

local instance : Fintype Oˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

def lowElementRowPoint (m : O) : Oˣ×Id :=
  (InitialMeanSquare.sourceLabelUnit m,Ideal.span {m})

def lowIdealRowElement (p : Oˣ×Id)  := p.1.val*idealGenerator p.2

lemma lowIdealRowElement_point (m) : lowIdealRowElement (lowElementRowPoint m)=m :=
  (InitialMeanSquare.sourceLabelUnit_spec m).symm

lemma lowElementRowPoint_injective : Function.Injective lowElementRowPoint :=
  Function.LeftInverse.injective lowIdealRowElement_point

def lowIdealRows (R : Finset O)  := R.image (fun m=>Ideal.span {m})

theorem low_element_energy_le_units (R : Finset O) (_hR : ∀m∈R,m≠0) (F : O→ℂ) :
    ∑m∈R,‖F m‖^2 ≤∑u : Oˣ,∑I∈lowIdealRows R,‖F (u.val*idealGenerator I)‖^2 := by
  let P : Finset (Oˣ×Id) := Finset.univ×ˢlowIdealRows R
  have hsub : R.image lowElementRowPoint⊆P := by
    intro p hp
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨m,hm,rfl⟩⟩
  have he : ∑m∈R,‖F m‖^2 =∑p∈R.image lowElementRowPoint,‖F (lowIdealRowElement p)‖^2 := by
    rw [Finset.sum_image (fun m _ n _ h=>lowElementRowPoint_injective h)]
    simp only [lowIdealRowElement_point]
  rw [he]
  simpa only [P,Finset.sum_product,lowIdealRowElement] using Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _=>sq_nonneg ‖F (lowIdealRowElement p)‖)

lemma low_rowTwist_label_one (Ψ) (m) (u : Oˣ) (I : Id) :
    CanonicalRowCompletion.rowTwist Ψ m 1 (u.val*idealGenerator I)=
      CanonicalRowCompletion.rowTwist Ψ m (idealGenerator (1:Id))
        ((InitialMeanSquare.sourceLabelUnit 1 ^4*u).val*idealGenerator I) := by
  have he : (InitialMeanSquare.sourceLabelUnit 1).val*idealGenerator 1=1 := by
    simpa  using (InitialMeanSquare.sourceLabelUnit_spec 1).symm
  unfold CanonicalRowCompletion.rowTwist
  rw [show m^6* idealGenerator 1 ^4* ((InitialMeanSquare.sourceLabelUnit 1 ^4*u).val*idealGenerator I)=m^6*1^4*(u.val*idealGenerator I) by
      simp only [Units.val_mul,Units.val_pow_eq_pow_val,one_pow]
      grind]

lemma low_element_rowTwist_energy (R : Finset O) (hR : ∀z∈R,z≠0)
    (Ψ : O→*ℂ) (m : O) (F : (O→*ℂ)→ℂ) :
    ∑z∈R,‖F (CanonicalRowCompletion.rowTwist Ψ m 1 z)‖^2 ≤
      ∑u : Oˣ,∑I∈lowIdealRows R,
        ‖F (CanonicalRowCompletion.rowTwist Ψ m (idealGenerator (1:Id)) (u.val*idealGenerator I))‖^2 := by
  apply (low_element_energy_le_units R hR (fun z=>F (CanonicalRowCompletion.rowTwist Ψ m 1 z))).trans_eq
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun (u : Oˣ) I=>
    ‖F _‖^2)]
  apply Finset.sum_congr rfl
  intro I hI
  simp_rw [low_rowTwist_label_one]
  exact Equiv.sum_comp (Equiv.mulLeft (InitialMeanSquare.sourceLabelUnit (1:O) ^4))
    (fun u : Oˣ=>(fun Ψ=>‖F Ψ‖^2) (CanonicalRowCompletion.rowTwist Ψ m (idealGenerator 1) (u.val*idealGenerator I)))
