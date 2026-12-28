module

public import PottsDiscontinuity.SixVertex.InfinityDefectMotion
public import PottsDiscontinuity.SixVertex.InfinityMoves

/-! # Admissible labelled defect choices and their upper row -/

@[expose] public section

open Finset Matrix

namespace PottsDiscontinuity.SixVertex

variable {N n : ℕ}

/-- Defects indexed by their actual cyclic sites. -/
abbrev DefectSite (x : Finset (Fin N)) := {i : Fin N // i ∈ defects x}

/-- `true` chooses a left unit move and `false` a right unit move. -/
abbrev DefectChoice (x : Finset (Fin N)) := DefectSite x → Bool

/-- A right-then-left choice at adjacent defects would exchange them and is forbidden. -/
def AdmissibleDefectChoice (x : Finset (Fin N)) (d : DefectChoice x) : Prop :=
  ∀ i : DefectSite x, ∀ hj : nxt i.1 ∈ defects x,
    d i = false → d ⟨nxt i.1, hj⟩ = false

instance (x : Finset (Fin N)) (d : DefectChoice x) : Decidable (AdmissibleDefectChoice x d) := by
  unfold AdmissibleDefectChoice
  infer_instance

/-- Horizontal arrows are reconstructed from the defect choices and the forced up switches. -/
def horizontalOfDefectChoice (x : Finset (Fin N)) (d : DefectChoice x) : Fin N → Bool :=
  fun i => if hd : nxt i ∈ defects x then d ⟨nxt i, hd⟩ else decide (i ∈ x)

/-- The upper up arrows are exactly the down switches of the horizontal arrows. -/
def upperOfHorizontal (h : Fin N → Bool) : Finset (Fin N) :=
  univ.filter fun i => h (prv i) = true ∧ h i = false

@[simp] theorem mem_upperOfHorizontal (h : Fin N → Bool) (i : Fin N) :
    i ∈ upperOfHorizontal h ↔ h (prv i) = true ∧ h i = false := by
  simp only [upperOfHorizontal, mem_filter, mem_univ, true_and]

/-- A choice is recovered exactly at the predecessor of its defect. -/
theorem horizontalOfDefectChoice_prv (x : Finset (Fin N)) (d : DefectChoice x)
    (i : DefectSite x) : horizontalOfDefectChoice x d (prv i.1) = d i := by
  grind [horizontalOfDefectChoice]

theorem horizontalOfDefectChoice_up {x : Finset (Fin N)} (hx : NoConsecutiveUp x)
    (d : DefectChoice x) {i : Fin N} (hi : i ∈ x) :
    horizontalOfDefectChoice x d (prv i) = false ∧ horizontalOfDefectChoice x d i = true := by
  have hn : nxt i ∉ defects x := by
    grind [mem_defects_iff]
  have hd : i ∉ defects x := by simp_all
  have hp : prv i ∉ x := by
    intro hp
    exact hx _ hp (by grind)
  grind [horizontalOfDefectChoice]

/-- Admissibility excludes every additional up switch. -/
theorem horizontalOfDefectChoice_up_iff {x : Finset (Fin N)} (hx : NoConsecutiveUp x)
    (d : DefectChoice x) (ha : AdmissibleDefectChoice x d) (i : Fin N) :
    i ∈ x ↔ horizontalOfDefectChoice x d (prv i) = false ∧
      horizontalOfDefectChoice x d i = true := by
  constructor
  · exact horizontalOfDefectChoice_up hx d
  rintro ⟨hp, hi⟩
  by_contra hix
  by_cases hdi : i ∈ defects x
  · by_cases hdn : nxt i ∈ defects x
    · have hdnext := ha ⟨i, hdi⟩ hdn ((horizontalOfDefectChoice_prv x d ⟨i, hdi⟩).symm.trans hp)
      grind [horizontalOfDefectChoice]
    grind [horizontalOfDefectChoice]
  simp_all [horizontalOfDefectChoice_up]

/-- Every admissible choice realizes an ice-rule row. -/
theorem flux_horizontalOfDefectChoice {x : Finset (Fin N)} (hx : NoConsecutiveUp x)
    (d : DefectChoice x) (ha : AdmissibleDefectChoice x d) :
    Flux x (upperOfHorizontal (horizontalOfDefectChoice x d)) (horizontalOfDefectChoice x d) := by
  intro i
  grind [horizontalOfDefectChoice_up_iff, mem_upperOfHorizontal]

theorem disjoint_upperOfDefectChoice {x : Finset (Fin N)} (hx : NoConsecutiveUp x)
    (d : DefectChoice x) : Disjoint x (upperOfHorizontal (horizontalOfDefectChoice x d)) := by
  apply disjoint_left.mpr
  simp_all [horizontalOfDefectChoice_up]

/-- Cardinality conservation for the generic cyclic flux equation. -/
theorem Flux.card_eq_generic {x y : Finset (Fin N)} {h : Fin N → Bool} (hf : Flux x y h) :
    x.card = y.card := by
  cases N with
  | zero => exact congrArg Finset.card (Subsingleton.elim _ _)
  | succ k => exact hf.card_eq

/-- The actual independent upper state associated to an admissible choice. -/
def defectChoiceUpperState (x : IndependentState N n)
    (d : {d : DefectChoice x.1.1 // AdmissibleDefectChoice x.1.1 d}) : IndependentState N n :=
  let y := upperOfHorizontal _
  have hf := flux_horizontalOfDefectChoice x.2 d.1 d.2
  have hd := disjoint_upperOfDefectChoice x.2 d.1
  ⟨⟨y, hf.card_eq_generic.symm.trans x.1.2⟩,
    noConsecutiveUp_of_interlaced_disjoint (interlaced_of_flux hf).symm hd.symm⟩

/-- Admissible choices produce genuine limiting-matrix edges. -/
theorem infinityRestriction_defectChoiceUpperState (hn : 0 < n) (x : IndependentState N n)
    (d : {d : DefectChoice x.1.1 // AdmissibleDefectChoice x.1.1 d}) :
    infinityRestriction N n x (defectChoiceUpperState x d) = 1 := by
  apply (infinityBlock_eq_one_iff hn _ _).mpr
  exact ⟨interlaced_of_flux (flux_horizontalOfDefectChoice x.2 d.1 d.2),
    disjoint_upperOfDefectChoice x.2 d.1⟩

/-- The labelled choice read from an ice-rule row. -/
def defectChoiceOfHorizontal (x : Finset (Fin N)) (h : Fin N → Bool) : DefectChoice x :=
  fun i => h (prv i.1)

/-- Every disjoint transfer row is recovered from its choices at the defects. -/
theorem Flux.horizontalOfDefectChoice_inverse {x y : Finset (Fin N)} {h : Fin N → Bool}
    (hf : Flux x y h) (hd : Disjoint x y) :
    horizontalOfDefectChoice x (defectChoiceOfHorizontal x h) = h := by
  funext i
  by_cases hi : nxt i ∈ defects x
  · grind [horizontalOfDefectChoice, defectChoiceOfHorizontal]
  have hdi : i ∈ x ∨ nxt i ∈ x := by
    grind [mem_defects_iff]
  simp only [horizontalOfDefectChoice, dite_eq_right hi]
  rcases hdi with hx | hx
  · have hh := (hf.local_disjoint hd i).1.mp hx
    grind
  have hh := (hf.local_disjoint hd _).1.mp hx |>.1
  simp only [Equiv.symm_apply_apply] at hh
  have hix : i ∉ x := by
    intro hix
    have hi' := (hf.local_disjoint hd i).1.mp hix |>.2
    grind
  grind

/-- The choices of a disjoint transfer row cannot exchange adjacent defects. -/
theorem Flux.admissibleDefectChoice {x y : Finset (Fin N)} {h : Fin N → Bool}
    (hf : Flux x y h) (hd : Disjoint x y) :
    AdmissibleDefectChoice x (defectChoiceOfHorizontal x h) := by
  intro i hj hi
  change h _ = false at hi
  change h _ = false
  have hix := (mem_defects_iff x i.1).mp i.2 |>.1
  have hup := (hf.local_disjoint hd i.1).1
  grind

/-- The upper row of a disjoint flux configuration is its set of horizontal down switches. -/
theorem Flux.upperOfHorizontal_eq {x y : Finset (Fin N)} {h : Fin N → Bool}
    (hf : Flux x y h) (hd : Disjoint x y) : upperOfHorizontal h = y := by
  ext i
  exact (mem_upperOfHorizontal h i).trans (hf.local_disjoint hd i).2.symm

/-- Nonempty disjoint vertical states admit at most one horizontal flux solution. -/
theorem Flux.unique_of_disjoint {x y : Finset (Fin N)} {h g : Fin N → Bool}
    (hf : Flux x y h) (hg : Flux x y g) (hd : Disjoint x y) (hx : x.Nonempty) : h = g := by
  classical
  cases N with
  | zero =>
    obtain ⟨i, _⟩ := hx
    exact i.elim0
  | succ k =>
    have hc := card_flux x y
    rw [ite_eq_right (by
        grind), ite_eq_left (interlaced_of_flux hf)] at hc
    obtain ⟨a, ha⟩ := card_eq_one.mp hc
    have hh : h ∈ (univ.filter fun h  => Flux x y h) := by grind
    have hh' : g ∈ (univ.filter fun h  => Flux x y h) := by grind
    grind

/-- Distinct admissible labelled choices give distinct neighboring row states. -/
theorem defectChoiceUpperState_injective (hn : 0 < n) (x : IndependentState N n) :
    Function.Injective (defectChoiceUpperState x) := by
  intro d e he
  have he' := flux_horizontalOfDefectChoice x.2 e.1 e.2
  have hval := congrArg (fun y  => y.1.1) he
  change upperOfHorizontal _ =
    upperOfHorizontal _ at hval
  rw [← hval] at he'
  apply Subtype.ext
  funext i
  have hh' := congrFun ((flux_horizontalOfDefectChoice x.2 d.1 d.2).unique_of_disjoint he' (disjoint_upperOfDefectChoice x.2 d.1) (by grind)) (prv i.1)
  grind [horizontalOfDefectChoice_prv]

/-- Every genuine neighbor comes from an admissible labelled choice. -/
theorem exists_defectChoiceUpperState (hn : 0 < n) (x y : IndependentState N n)
    (hxy : infinityRestriction N n x y = 1) :
    ∃ d : {d : DefectChoice x.1.1 // AdmissibleDefectChoice x.1.1 d},
      defectChoiceUpperState x d = y := by
  obtain ⟨hi, hd⟩ := (infinityBlock_eq_one_iff hn x.1 y.1).mp hxy
  obtain ⟨h, hf⟩ := exists_flux_of_interlaced hi
  let d : {d : DefectChoice x.1.1 // AdmissibleDefectChoice x.1.1 d} :=
    ⟨defectChoiceOfHorizontal x.1.1 h, hf.admissibleDefectChoice hd⟩
  refine ⟨d, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change upperOfHorizontal _ = y.1.1
  rw [hf.horizontalOfDefectChoice_inverse hd, hf.upperOfHorizontal_eq hd]

/-- Exact finite-state row summation over the admissible labelled choices. -/
theorem infinityRestriction_mulVec_eq_sum_choices (hn : 0 < n) (x : IndependentState N n)
    (v : IndependentState N n → ℝ) :
    (infinityRestriction N n *ᵥ v) x =
      ∑ d : {d : DefectChoice x.1.1 // AdmissibleDefectChoice x.1.1 d}, v (defectChoiceUpperState x d) := by
  classical
  have hs : (∑ d : {d : DefectChoice x.1.1 // AdmissibleDefectChoice x.1.1 d},
      v (defectChoiceUpperState x d)) =
      ∑ y ∈ univ.filter fun y => infinityRestriction N n x y = 1, v y := by
    apply sum_bij fun d _ => defectChoiceUpperState x d
    · grind [infinityRestriction_defectChoiceUpperState]
    · grind [defectChoiceUpperState_injective]
    · grind [exists_defectChoiceUpperState]
    simp
  rw [hs, Matrix.mulVec, sum_filter]
  apply sum_congr rfl
  intro y _
  change infinityBlock N n x.1 y.1 * v y =
    if infinityBlock N n x.1 y.1 = 1 then v y else 0
  grind [infinityBlock]

end PottsDiscontinuity.SixVertex
