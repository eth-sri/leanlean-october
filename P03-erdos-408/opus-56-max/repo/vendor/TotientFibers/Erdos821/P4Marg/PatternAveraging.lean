module

public import Erdos821.P4Probe.PatternAveragingTask
public import Erdos821.P4Probe.PatternMasses
public import Erdos821.P4Probe.BigDuality

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Marg

open Blueprint.Graph P4Probe

noncomputable section

variable {P : PrimeGroups} {J ell m : ℕ}

def replaceBigLabels {P : PrimeGroups} {M }
    (S : P.BigGroup → Finset (Fin M)) (a y : P.BigLabels M) : P.BigLabels M :=
  fun g i => if i ∈ S g then y g i else a g i

section
variable (ν : Pattern P J ell m)

lemma slot_injective : Function.Injective ν.slot := by
  intro i j hij
  apply Fin.ext
  simpa [Pattern.slot] using congrArg Fin.val hij

lemma shared_not_mem_patternSideCoordinates
    (block) (side) (g)
    (i) (hi : ν.shared g.val i) :
    i ∉ patternSideCoordinates ν block side g := by
  intro hmem
  by_cases hb : block g = side
  · simp only [patternSideCoordinates, hb, ite_true] at hmem
    obtain ⟨j, hj, hslot⟩ := Finset.mem_image.mp hmem
    obtain ⟨j', hshared, hnot⟩ := hi
    grind [slot_injective]
  · simp [patternSideCoordinates, hb] at hmem

section
variable (S : P.BigGroup → Finset (Fin (J + ell))) (hS : ∀ g i, ν.shared g.val i → i ∉ S g) (a : P.BigLabels (J + ell))
include hS

lemma sharedLabelMass_replace_eq (y) :
    sharedLabelMass ν (replaceBigLabels S a y) = sharedLabelMass ν a := by
  unfold sharedLabelMass
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : ν.shared g.val i
  · simp [hi, replaceBigLabels, hS g i hi]
  grind

lemma matchesBig_replace_left (y b) :
    ν.matchesBig (replaceBigLabels S a y) b ↔ ν.matchesBig a b := by
  constructor
  · intro h g i hi
    simpa [replaceBigLabels, hS g i hi] using h g i hi
  · intro h g i hi
    simpa [replaceBigLabels, hS g i hi] using h g i hi

lemma matchesBig_replace_right (b y) :
    ν.matchesBig a (replaceBigLabels S b y) ↔ ν.matchesBig a b := by
  constructor
  · intro h g i hi
    simpa [replaceBigLabels, hS g i hi] using h g i hi
  · intro h g i hi
    simpa [replaceBigLabels, hS g i hi] using h g i hi

end

lemma selectedEndpoint_replace_other
    (block) (side)
    (a y) :
    selectedEndpoint ν block (!side)
      (replaceBigLabels (patternSideCoordinates ν block side) a y) =
    selectedEndpoint ν block (!side) a := by
  unfold selectedEndpoint
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : block g = !side ∧ i ∈ ν.changed g.val
  · simp [h, replaceBigLabels, patternSideCoordinates]
  grind

def patternDensity (θ ζ)
    (a b)  :=
  ∑ u : P.BigAux J,
    if ν.matchesBig a b then
      (ν.bigAuxMass u / sharedLabelMass ν a : ℝ) * ν.coefficient a b u *
        imaginaryPower (ν.DBig a u) ζ * phase (θ * ν.DBig a u)
    else 0

end

def modelDensity {F } (A : Model F P J m) (θ ζ)
    (a b)  :=
  ∑ v, patternDensity (A.pattern v) θ ζ a b

section
variable (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ) (c : ProbeChoice P m block) (a : P.BigLabels (J + ell))

lemma signedPattern_coefficient_source_mix (y b) (u) :
    (signedPattern (ell := ell) hj block Q h ξ c).coefficient
        (replaceBigLabels
          (patternSideCoordinates (signedPattern (ell := ell) hj block Q h ξ c) block false) a y) b u =
      (signedPattern (ell := ell) hj block Q h ξ c).coefficient a b u := by
  rw [show patternSideCoordinates (signedPattern (ell := ell) hj block Q h ξ c) block false = patternSideCoordinates (choiceBase (ell := ell) hj c.val) block false from rfl]
  simp only [signedPattern]
  have hendpoint :
      selectedEndpoint (choiceBase (ell := ell) hj c.val) block true
          (replaceBigLabels (patternSideCoordinates (choiceBase (ell := ell) hj c.val)
            block false) a y) =
        selectedEndpoint (choiceBase (ell := ell) hj c.val) block true a := by
    simpa using selectedEndpoint_replace_other
      _ block false a y
  grind

lemma signedPattern_coefficient_target_mix (b y) (u) :
    (signedPattern (ell := ell) hj block Q h ξ c).coefficient a
        (replaceBigLabels
          (patternSideCoordinates (signedPattern (ell := ell) hj block Q h ξ c) block true) b y) u =
      (signedPattern (ell := ell) hj block Q h ξ c).coefficient a b u := by
  rw [show patternSideCoordinates (signedPattern (ell := ell) hj block Q h ξ c) block true = patternSideCoordinates (choiceBase (ell := ell) hj c.val) block true from rfl]
  simp only [signedPattern]
  have hendpoint :
      selectedEndpoint (choiceBase (ell := ell) hj c.val) block false
          (replaceBigLabels (patternSideCoordinates (choiceBase (ell := ell) hj c.val)
            block true) b y) =
        selectedEndpoint (choiceBase (ell := ell) hj c.val) block false b := by
    simpa using selectedEndpoint_replace_other
      _ block true b y
  grind

end

section
variable (ν : Pattern P J ell m) (S : P.BigGroup → Finset (Fin (J + ell))) (hS : ∀ g i, ν.shared g.val i → i ∉ S g) (θ ζ : ℝ) (a : P.BigLabels (J + ell))
include hS

lemma patternDensity_replace_left (y b)
    (hcoef : ∀ u, ν.coefficient (replaceBigLabels S a y) b u = ν.coefficient a b u)
    (hDBig : ∀ u, ν.DBig (replaceBigLabels S a y) u = ν.DBig a u) :
    patternDensity ν θ ζ (replaceBigLabels S a y) b = patternDensity ν θ ζ a b := by
  unfold patternDensity
  grind [matchesBig_replace_left, sharedLabelMass_replace_eq]

lemma patternDensity_replace_right (b y)
    (hcoef : ∀ u, ν.coefficient a (replaceBigLabels S b y) u = ν.coefficient a b u) :
    patternDensity ν θ ζ a (replaceBigLabels S b y) = patternDensity ν θ ζ a b := by
  unfold patternDensity
  grind [matchesBig_replace_right]

end

lemma modelDensity_replace_left {F : FixedData} (A : Model F P J m)
    (S : P.BigGroup → Finset (Fin (J + F.ell)))
    (hS : ∀ v g i, (A.pattern v).shared g.val i → i ∉ S g)
    (θ ζ : ℝ) (a y b : P.BigLabels (J + F.ell))
    (hcoef : ∀ v u,
      (A.pattern v).coefficient (replaceBigLabels S a y) b u =
        (A.pattern v).coefficient a b u)
    (hDBig : ∀ v u,
      (A.pattern v).DBig (replaceBigLabels S a y) u = (A.pattern v).DBig a u) :
    modelDensity A θ ζ (replaceBigLabels S a y) b = modelDensity A θ ζ a b := by
  unfold modelDensity
  grind [patternDensity_replace_left]

lemma bigCoordinateAverage_eq_self_of_replace_invariant (P) (M)
    (hV : ∀ g, 0 < P.V g) (S)
    (f)
    (hinv : ∀ a y, f (replaceBigLabels S a y) = f a) :
    bigCoordinateAverage P M S f = f := by
  funext a
  unfold bigCoordinateAverage
  calc
    ∑ y, (P.idealMass y : ℂ) * f (replaceBigLabels S a y) =
        ∑ y, (P.idealMass y : ℂ) * f a := by
      apply Finset.sum_congr rfl
      grind
    _ = _ := by rw [← Finset.sum_mul, show ∑ y : P.BigLabels M, (P.idealMass y : ℂ) = 1 by exact_mod_cast idealMass_sum P M hV]; simp

theorem PatternAveragingTask_proof : P4Probe.PatternAveragingTask := by
  intro F P J m hj block Q h ξ θ ζ c hV f g
  let ν : Pattern P J F.ell m := signedPattern hj block Q h ξ c
  let A : Model F P J m := (onePatternFamily F P J m ν).model 1 ζ
  let S₀ : P.BigGroup → Finset (Fin (J + F.ell)) :=
    patternSideCoordinates ν block false
  let S₁ : P.BigGroup → Finset (Fin (J + F.ell)) :=
    patternSideCoordinates ν block true
  let H : P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → ℂ :=
    modelDensity A θ ζ
  let K : P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → ℂ :=
    A.idealRaw θ
  let fA := bigCoordinateAverage P (J + F.ell) S₀ f
  let gB := bigCoordinateAverage P (J + F.ell) S₁ g
  have hK : K = fun a b => P.idealMass b * H a b := by
    funext a b
    exact show ((onePatternFamily F P J m ν).model 1 ζ).idealRaw θ a b = (P.idealMass b : ℂ) * modelDensity ((onePatternFamily F P J m ν).model 1 ζ) θ ζ a b by
        simpa [modelDensity, patternDensity, onePatternFamily, Family.model] using
          idealRaw_eq_targetMass
            (A := (onePatternFamily F P J m ν).model 1 ζ) hV θ a b
  have hS₀ : ∀ v g i, (A.pattern v).shared g.val i → i ∉ S₀ g := by
    intro v g i hi
    change ν.shared g.val i at hi
    grind [shared_not_mem_patternSideCoordinates]
  have hsource := idealFullPair_source_average
    P (J + F.ell) S₀ K (by
        intro b
        apply bigCoordinateAverage_eq_self_of_replace_invariant P _ hV S₀
          _
        intro a y
        have hcoef : ∀ v u,
            (A.pattern v).coefficient (replaceBigLabels S₀ a y) b u =
              (A.pattern v).coefficient a b u := by
          intro v u
          change ν.coefficient (replaceBigLabels S₀ a y) b u = ν.coefficient a b u
          grind [signedPattern_coefficient_source_mix]
        have hDBig : ∀ v u,
            (A.pattern v).DBig (replaceBigLabels S₀ a y) u = (A.pattern v).DBig a u := by
          intro v u
          exact show ν.DBig (replaceBigLabels (patternSideCoordinates ν block false) a y) u = ν.DBig a u by
              rw [DBig_split ν block (replaceBigLabels (patternSideCoordinates ν block false) a y) u,
                DBig_split ν block a u,
                show sharedPrefixProduct ν (replaceBigLabels (patternSideCoordinates ν block false) a y) = sharedPrefixProduct ν a by
                    unfold sharedPrefixProduct
                    apply Finset.prod_congr rfl
                    intro g _
                    apply Finset.prod_congr rfl
                    intro i _
                    by_cases hi : i ∈ ν.changed g.val
                    · grind
                    · simp [hi, replaceBigLabels,
                        show ν.slot i ∉ patternSideCoordinates ν block false g by
                            intro hmem
                            by_cases hb : block g = false
                            · simp only [patternSideCoordinates, hb, ite_true] at hmem
                              grind [slot_injective]
                            · simp [patternSideCoordinates, hb] at hmem]]
        grind [modelDensity_replace_left]) f g
  have hsource' :
      idealFullPair (fun a b => P.idealMass b * H a b) fA g =
        idealFullPair (fun a b => P.idealMass b * H a b) f g := by
    grind
  have htarget := idealFullPair_target_average
    P (J + F.ell) S₁ H (by
        intro a
        apply bigCoordinateAverage_eq_self_of_replace_invariant P _ hV S₁
          _
        intro b y
        exact show modelDensity A θ ζ a (replaceBigLabels S₁ b y) = modelDensity A θ ζ a b by
            have hS : ∀ v g i, (A.pattern v).shared g.val i → i ∉ S₁ g := (by
                  intro v g i hi
                  change ν.shared g.val i at hi
                  grind [shared_not_mem_patternSideCoordinates])
            have hcoef : ∀ v u, (A.pattern v).coefficient a (replaceBigLabels S₁ b y) u = (A.pattern v).coefficient a b u := (by
              intro v u
              change ν.coefficient a (replaceBigLabels S₁ b y) u = ν.coefficient a b u
              grind [signedPattern_coefficient_target_mix])
            unfold modelDensity
            grind [patternDensity_replace_right]) fA g
  grind
