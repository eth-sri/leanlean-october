module

public import Erdos821.P4Probe.RawAssembly
public import Erdos821.P4Probe.BigDuality

@[expose] public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

open Blueprint.Graph

noncomputable section

section
variable (P : PrimeGroups) (J ell : ℕ)

def tailCoordinates : P.BigGroup → Finset (Fin (J + ell)) :=
  fun _ => Finset.univ.filter (fun i => J ≤ i.val)

lemma tailMix_prefix (a y : P.BigLabels (J + ell)) :
    (splitBigLabels P J ell (fun g i =>
      if i ∈ tailCoordinates P J ell g then y g i else a g i)).1 =
        (splitBigLabels P J ell a).1 := by
  funext g i
  simp [splitBigLabels, tailCoordinates, not_le_of_gt i.isLt]

lemma tailAverage_prefix_function
    (hV : ∀ g, 0 < P.V g) (F : P.BigLabels J → ℂ) :
    bigCoordinateAverage P (J + ell) (tailCoordinates P J ell)
      (fun a => F ((splitBigLabels P J ell a).1)) =
        fun a => F ((splitBigLabels P J ell a).1) := by
  funext a
  unfold bigCoordinateAverage
  simp_rw [tailMix_prefix]
  rw [← Finset.sum_mul, show ∑ y : P.BigLabels (J + ell), (P.idealMass y : ℂ) = 1 by exact_mod_cast idealMass_sum P (J + ell) hV, one_mul]

def rawPrefixDensity (θ ζ)
    (a b)  :=
  if (splitBigLabels P J ell a).1 = (splitBigLabels P J ell b).1 then
    (P.idealMass ((splitBigLabels P J ell a).1) : ℂ)⁻¹ *
      imaginaryPower (prefixProduct ((splitBigLabels P J ell a).1)) ζ *
      phase (θ * prefixProduct ((splitBigLabels P J ell a).1))
  else 0

end

lemma rawFullPair_tail_average (F) (P) (J m)
    (hV : ∀ g, 0 < P.V g) (θ ζ) (f g) :
    idealFullPair (((rawFamily F P J m).model 1 ζ).idealRaw θ) f g =
      idealFullPair (((rawFamily F P J m).model 1 ζ).idealRaw θ)
        (bigCoordinateAverage P (J + F.ell) (tailCoordinates P J F.ell) f)
        (bigCoordinateAverage P (J + F.ell) (tailCoordinates P J F.ell) g) := by
  have hk : ((rawFamily F P J m).model 1 ζ).idealRaw θ = rawPrefixKernel P J F.ell θ ζ := by
    funext a b
    exact rawModel_idealRaw_eq F P J m hV θ ζ a b
  rw [hk]
  calc
    _ = _ :=
      (idealFullPair_source_average P (J + F.ell) (tailCoordinates P J F.ell) _ (by
          intro b
          simpa [rawPrefixKernel, rawTransition, mul_ite, ite_mul] using
            tailAverage_prefix_function P J F.ell hV (fun p =>
              ((if p = (splitBigLabels P J F.ell b).1 then
                P.idealMass ((splitBigLabels P J F.ell b).2) else 0 : ℝ) : ℂ) *
                imaginaryPower (prefixProduct p) ζ * phase (θ * prefixProduct p))) f g).symm
    _ = _ := by
      rw [show rawPrefixKernel P J F.ell θ ζ = fun a b => P.idealMass b * rawPrefixDensity P J F.ell θ ζ a b by
          funext a b
          by_cases hp : (splitBigLabels P J F.ell a).1 = (splitBigLabels P J F.ell b).1
          · have hμ : (P.idealMass ((splitBigLabels P J F.ell a).1) : ℂ) ≠ 0 := by
              exact_mod_cast (idealMass_pos P J hV ((splitBigLabels P J F.ell a).1)).ne'
            simp only [rawPrefixKernel, rawTransition, rawPrefixDensity, hp, ite_true]
            rw [idealMass_split P J F.ell b, ← hp]
            simp only [Complex.ofReal_mul]
            field_simp
          · simp [rawPrefixKernel, rawTransition, rawPrefixDensity, hp]]
      exact (idealFullPair_target_average P (J + F.ell) (tailCoordinates P J F.ell)
        _ (by
            intro a
            exact tailAverage_prefix_function P J F.ell hV (fun p =>
              if (splitBigLabels P J F.ell a).1 = p then
                (P.idealMass ((splitBigLabels P J F.ell a).1) : ℂ)⁻¹ *
                  imaginaryPower (prefixProduct ((splitBigLabels P J F.ell a).1)) ζ *
                  phase (θ * prefixProduct ((splitBigLabels P J F.ell a).1)) else 0)) _ g).symm
