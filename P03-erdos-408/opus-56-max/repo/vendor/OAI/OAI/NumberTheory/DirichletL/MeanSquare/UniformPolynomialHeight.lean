module

public import OAI.NumberTheory.DirichletL.MeanSquare.PolynomialHeight
public import OAI.NumberTheory.DirichletL.CubicSieve.RankMargins

@[expose] public noncomputable section

namespace OAI

open Finset Complex NumberField Set

open scoped Classical

namespace CompletedUnitRows

open ConcretePrimeRowBridge hiding O

open UnrestrictedIdealReindex (unitIdealEquiv span_unit_generator)

local instance : Fintype ActualEisensteinCubic.Oˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

section
variable (z : ActualEisensteinCubic.O)

def rowUnit : ActualEisensteinCubic.Oˣ :=
  if hz : z=0 then 1 else (unitIdealEquiv.symm ⟨z,hz⟩).1

lemma rowUnit_spec (hz : z≠0) :
    (rowUnit z).val * idealGenerator (Ideal.span {z}) = z := by
  let p := unitIdealEquiv.symm ⟨z,hz⟩
  have hp : p.1.val*idealGenerator p.2.val=z :=
    congrArg Subtype.val (unitIdealEquiv.apply_symm_apply ⟨z,hz⟩)
  have hI : p.2.val=Ideal.span {z} := by
    rw [←hp,span_unit_generator]
  simpa only [rowUnit,dite_eq_right hz,←hI] using hp

def unitIdealPoint  := (rowUnit z,Ideal.span {z})

lemma unitIdealPoint_inj (w) (hz : z≠0) (hw : w≠0)
    (h : unitIdealPoint z=unitIdealPoint w) : z=w := by
  have hu : rowUnit z=rowUnit w := congrArg Prod.fst h
  have hI : Ideal.span {z}=Ideal.span {w} := congrArg Prod.snd h
  grind [rowUnit_spec]

end

theorem sum_nonzero_element_le_units (T : Finset ActualEisensteinCubic.O) (hT : ∀z∈T,z≠0)
    (v : ActualEisensteinCubic.O→ℝ) (hv : ∀z,0≤v z) :
    ∑z∈T,v z ≤ ∑u : ActualEisensteinCubic.Oˣ,∑I∈T.image (fun z=>Ideal.span {z}),
      v (u.val*idealGenerator I) := by
  let f : ActualEisensteinCubic.Oˣ×Ideal ActualEisensteinCubic.O→ℝ := fun p=>v (p.1.val*idealGenerator p.2)
  have hinj : Set.InjOn unitIdealPoint T := by
    intro z hz w hw he
    grind [unitIdealPoint_inj]
  rw [show ∑z∈T,v z =∑p∈T.image unitIdealPoint,f p by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro z hz
      dsimp [f,unitIdealPoint]
      rw [rowUnit_spec z (hT z hz)]]
  calc
    _ ≤ _ :=
      Finset.sum_le_sum_of_subset_of_nonneg (show T.image unitIdealPoint ⊆ Finset.univ ×ˢ T.image (fun z=>Ideal.span {z}) by
          intro p hp
          obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
          exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨z,hz,rfl⟩⟩) (fun p _ _=>hv _)
    _ = _ := by rw [Finset.sum_product]

lemma unit_card : Fintype.card ActualEisensteinCubic.Oˣ=6 := by
  simpa  using PrimaryIdealUnitReindex.card_units_eq_six
