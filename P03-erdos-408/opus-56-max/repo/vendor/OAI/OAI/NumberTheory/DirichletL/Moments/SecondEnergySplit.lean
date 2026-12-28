module

public import OAI.NumberTheory.DirichletL.Moments.SecondLiveBlock
public import OAI.NumberTheory.DirichletL.Moments.SecondActivePhysicalDictionary
public import OAI.NumberTheory.DirichletL.Moments.RestrictedEnergy

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSecondEnergySplit

open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondLiveBlock CenteredMomentSecondBlockAggregate CenteredMomentSecondPhysicalBlock CenteredMomentSecondRetainedAggregate CenteredMomentSecondCanonical CenteredMomentSecondCanonicalNonunit CenteredMomentCanonicalFirst CenteredMomentSecondRetainedRows CenteredMomentSectorLocalization CenteredMomentHeckeColumnWindow CenteredMomentActiveSource CenteredMomentRestrictedEnergy CenteredMomentChildRows RayFourExpansion

local notation "O"=>HeckeFamily.O

lemma physicalBlock_filter_split (η)(t)(S:Finset (Ideal O))(β:Ideal O→ℂ)
    (C D:Ideal O)(hC:Supported C)(hD:Supported D)(U)
    (R)(rows:Finset O)(W)(K)(n)(p:O→Prop):
    physicalBlock η t S β C D hC hD U R rows W K n=
      physicalBlock η t S β C D hC hD U R (rows.filter p) W K n+
      physicalBlock η t S β C D hC hD U R (rows.filter (fun z=>¬p z)) W K n :=by
  unfold physicalBlock
  exact (Finset.sum_filter_add_sum_filter_not rows p _).symm

section
variable (C D : Ideal O) (U : Finset (CommonIndex C D)) (R : ℝ)

def sourceRows :=
  liveRows C D U R (retainedRows R (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U))

lemma sourceRows_nonzero
    (z)(hz:z∈sourceRows C D U R):z≠0 :=
  (liveRows_geometry C D U R _ z hz).2.1

end

def partRows (exceptional:Bool)(η)(χ)(Q)(m)
    (C D)(U)(R) :=
  (sourceRows C D U R).filter (fun z=>if exceptional then
    CenteredExceptionalProfile.FixedInducingRow (childCharacter η χ) Q m
      (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z
    else nonexceptional η χ Q m (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z)

lemma partRows_false (η)(χ)(Q)(m)
    (C D)(U)(R):
    partRows false η χ Q m C D U R=(sourceRows C D U R).filter (fun z=>
      ¬CenteredExceptionalProfile.FixedInducingRow (childCharacter η χ) Q m
        (commonFrequencyGenerator C D*nonunitFrequencyGenerator C D U) z) :=by
  ext z
  simp only [partRows,Bool.false_eq_true,ite_false,Finset.mem_filter,nonexceptional]
  grind [sourceRows_nonzero]

variable (exceptional : Bool) (η : Character) (χ : RayCharacter) (Q : Ideal O) (m : O) (t : ℝ) (S : Finset (Ideal O)) (β : Ideal O→ℂ) (W : 𝓢(ℝ,ℂ)) (K Tsec Z ξ H : ℝ)

def partEnergy :=
  ∑p∈liveLabels η S β,heightCoeff η t p.val.1*star (heightCoeff η t p.val.2)*
    ∑U:Finset (CommonIndex p.val.1 p.val.2),
      ∑n:SourceBlocks p.val.1 p.val.2 U K (frequencyRadius Tsec Z ξ) H,
        physicalBlock η t (activeSource S β) β p.val.1 p.val.2
          (commonLabels_supported (activeSource S β) _ _ p.property).1
          (commonLabels_supported (activeSource S β) _ _ p.property).2 U
          (frequencyRadius Tsec Z ξ)
          (partRows exceptional η χ Q m p.val.1 p.val.2 U (frequencyRadius Tsec Z ξ))
          W K (fun i=>(n i))

theorem partEnergy_norm_le:
    ‖partEnergy exceptional η χ Q m t S β W K Tsec Z ξ H‖≤
  ∑p∈liveLabels η S β,
    ∑U:Finset (CommonIndex p.val.1 p.val.2),
      ∑n:SourceBlocks p.val.1 p.val.2 U K (frequencyRadius Tsec Z ξ) H,
        ‖physicalBlock η t (activeSource S β) β p.val.1 p.val.2
          (commonLabels_supported (activeSource S β) _ _ p.property).1
          (commonLabels_supported (activeSource S β) _ _ p.property).2 U
          (frequencyRadius Tsec Z ξ)
          (partRows exceptional η χ Q m p.val.1 p.val.2 U (frequencyRadius Tsec Z ξ))
          W K (fun i=>(n i))‖ :=by
  unfold partEnergy
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro p hp
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _)
    (by
        rw [norm_mul,norm_star]
        nlinarith [norm_nonneg (heightCoeff η t p.1.2), CenteredMomentSourceSecondZeroEnergy.heightCoeff_norm_le_one η t p.1.1 ((commonLabels_supported (activeSource S β) _ _ p.property).1.1), CenteredMomentSourceSecondZeroEnergy.heightCoeff_norm_le_one η t p.1.2 ((commonLabels_supported (activeSource S β) _ _ p.property).2.1)])).trans
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro U hU
  exact norm_sum_le _ _
