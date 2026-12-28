module

public import OAI.NumberTheory.DirichletL.Energy.OriginalSource
public import OAI.NumberTheory.DirichletL.Moments.AllocatedRayDictionary

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentEnergyNaturalInputMatches

open HeckeFamily HeckePrimeAnnular CenteredMomentPrimeSlot CenteredMomentEnergyState CenteredMomentFiniteProfileExceptional CenteredMomentCommonRadialData CenteredMomentNaturalFixedRaySource

section
variable (W : ℝ → ℂ)

def profile (σ freq y)  :=
  W y * y ^(-HeckeDyadic.shift σ freq)

lemma profile_norm (a b) (ha : 0 < a)
    (hWs : Function.support W ⊆ Set.Icc a b) (σ freq y) :
    ‖profile W σ freq y‖ = ‖W y‖ * y^(-σ) := by
  by_cases hz : W y = 0
  · simp only [profile, hz, zero_mul, norm_zero]
  · simp only [profile, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans_le (hWs hz).1),
      Complex.neg_re, HeckeDyadic.shift_re]

theorem exists_profile_bound (hW : Continuous W)
    (a b lo hi) (ha : 0 < a)
    (hWs : Function.support W ⊆ Set.Icc a b) :
    ∃ C, 1 ≤ C ∧ ∀ σ ∈ Set.Icc lo hi, ∀ freq y,
      ‖profile W σ freq y‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := fixed_profile_norm_bound W hW a b lo hi ha
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro σ hσ freq y
  by_cases hz : W y = 0
  · simpa only [profile, hz, zero_mul, norm_zero] using
      zero_le_one.trans (le_max_left 1 C)
  · rw [profile_norm W a b ha hWs]
    exact (hb σ hσ y (hWs hz)).trans (le_max_right _ _)

section
variable (hW : Continuous W) (a b lo hi : ℝ) (ha : 0 < a) (hWs : Function.support W ⊆ Set.Icc a b)

def profileBound  :=
  (exists_profile_bound W hW a b lo hi ha hWs).choose

lemma profileBound_ge_one :
    1 ≤ profileBound W hW a b lo hi ha hWs :=
  (exists_profile_bound W hW a b lo hi ha hWs).choose_spec.1

end

end

section

variable {ι : Type*} [Fintype ι]

variable (Q : Ideal O) [NeZero Q]

local instance : Finite (O ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne Q)

variable (H : Subgroup (O ⧸ Q)ˣ) (hH : RayOrthogonality.globalUnits Q ≤ H)

variable (η₀ : Character) (θ : ι → RayQuotient.Characters Q H)

variable (W : ℝ → ℂ) (hW : Continuous W)

variable (aslot bslot lo hi : ℝ) (haslot : 0 < aslot)

variable (hWs : Function.support W ⊆ Set.Icc aslot bslot)

variable (w σ freq : ι → ℝ) (hσ : ∀ i, σ i ∈ Set.Icc lo hi)

variable {Z Bmask bΦ a b : ℝ}

variable (state : NaturalState Z Bmask bΦ) (p : Profiles a b) (ha : 0 < a)

variable (t X₁ X₂ Y₁ Y₂ : ℝ) (hX₁ : 0 < X₁) (hX₂ : 0 < X₂)

variable (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hsame : Y₁ * Y₂ = X₁ * X₂)

def input : Input ι :=
  CenteredMomentEnergyOriginalSource.naturalInput state p ha
    (fun i => primePool Q H bslot (Z^(w i)))
    (fun _ _ hI => (Finset.mem_filter.mp hI).2.1)
    (fun i => relativeCharacter Q H hH η₀ (θ i))
    (fun i => profile W (σ i) (freq i)) (fun i => Z^(w i))
    (fun _ => profileBound W hW aslot bslot lo hi haslot hWs)
    (fun _ => Real.rpow_pos_of_pos (zero_lt_one.trans_le state.base_ge_one) _)
    (fun _ => profileBound_ge_one W hW aslot bslot lo hi haslot hWs)
    aslot bslot haslot (fun i => by
        intro y hy
        apply hWs
        intro hz
        exact hy (by simp only [profile, hz, zero_mul]))
    (fun i => fun y => (exists_profile_bound W hW aslot bslot lo hi haslot hWs).choose_spec.2 (σ i) (hσ i) (freq i) y)
    t X₁ X₂ Y₁ Y₂ hX₁ hX₂ hY₁ hY₂ hsame

