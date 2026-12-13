module

public import OAI.NumberTheory.DirichletL.Moments.DetectorPlainStateDictionary
public import OAI.NumberTheory.DirichletL.Energy.Reindex

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentDetectorPlainUnmarkedState
open scoped Classical SchwartzMap
open HeckeFamily HeckeDetectorRawFiber CenteredMomentEnergyState
open CenteredMomentDetectorEnergyInitialState CenteredMomentDetectorPlainStateDictionary
open CenteredMomentDetectorPlainExceptional

section
variable (δ m:ℝ)

def allowance :ℝ:=δ+max 0 (2*m-1)

lemma allowance_nonneg (hδ:0≤δ):0≤allowance δ m:=
  add_nonneg hδ <| le_max_left _ _

lemma padded_width :1+allowance δ m=max 1 (2*m)+δ:=by
  unfold allowance
  by_cases hm:1≤2*m
  · grind
  grind

end

lemma padded_modulus (η:Character)(U δ m:ℝ)(hU:1≤U)
    (hη:(η.modulus.absNorm:ℝ)≤U^δ):
    (η.modulus.absNorm:ℝ)≤U^allowance δ m:=
  hη.trans <| Real.rpow_le_rpow_of_exponent_le hU <| le_add_of_nonneg_right <| le_max_left _ _

variable {M:HeckeIdeal}[NeZero M]{H:Subgroup (HeckeO⧸M)ˣ}{Label Slot:Type*}
variable {U a ε tstar T heightAllowance:ℝ}{i:ℕ}

variable (F:Fiber M H Label Slot U a ε tstar T heightAllowance i) (η:Character) (Q:HeckeIdeal)
  (Φ:𝒮ℂ) (bΦ δ:ℝ) (hU:1≤U) (hδ:0≤δ) (hs:Function.support (Φ:ℝ→ℂ)⊆Set.Iic bΦ)
  (hp:∀x,0≤(Φ x).re) (hη:(η.modulus.absNorm:ℝ)≤U^δ)

def state :NaturalState U 0 bΦ:=
  initialState η Q Φ bΦ U (allowance δ F.m) hU (allowance_nonneg _ _ hδ) hs hp
    <| padded_modulus η U δ F.m hU hη

omit [NeZero M] in
theorem actual_source_eq (j k:ℕ)(σ t:ℝ):
    retainedSourceEnergy (initialKeep η Q) F η ∅ j k σ t Φ=
      (state F η Q Φ bΦ δ hU hδ hs hp hη).plainEnergy
        (detectorProfiles F.reverse j k σ t) 0 (U^F.m) (U^F.m):=
  retainedSourceEnergy_empty_eq_plainEnergy F η Q Φ bΦ (allowance δ F.m)
    hU (allowance_nonneg _ _ hδ) hs hp (padded_modulus η U δ F.m hU hη) j k σ t

end OAI.SevenEighths.CenteredMomentDetectorPlainUnmarkedState
