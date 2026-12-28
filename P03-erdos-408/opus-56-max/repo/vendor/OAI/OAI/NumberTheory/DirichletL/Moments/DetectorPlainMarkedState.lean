module

public import OAI.NumberTheory.DirichletL.Moments.DetectorPlainStateDictionary
public import OAI.NumberTheory.DirichletL.Moments.DetectorPlainCapacity
public import OAI.NumberTheory.DirichletL.Energy.Bands
public import OAI.NumberTheory.DirichletL.Hecke.DetectorRawBranches

public section

namespace OAI

open Filter

open scoped SchwartzMap ComplexConjugate

namespace SevenEighths.CenteredMomentDetectorPlainMarkedState

open HeckeFamily HeckeDetectorRawFiber HeckePrimeAnnular CenteredMomentDetectorPlainStateDictionary CenteredMomentDetectorPlainExceptional CenteredMomentDetectorPlainFiberSource CenteredMomentDetectorEnergyInitialState CenteredMomentDetectorDictionary CenteredMomentEnergyState CenteredMomentEnergyBands CenteredMomentInductionEnergy

local notation "O" => HeckeFamily.O

variable {M:Ideal O}{H:Subgroup (O⧸M)ˣ}{Label Slot:Type*}

variable {U a ε tstar T allowance:ℝ}{i:ℕ}

variable {Δ:ℝ}{D:Parameters.HighData Δ}

theorem retained_eq_initial_energy (S:ProbeFinalAssembly.SourceData D)
    (F:Fiber M H Label Slot U a ε tstar T allowance i)
    (hprofile:∀s x,F.profile s x=S.W x)(hupper:∀s,F.upper s=2)
    (η)(Q:Ideal O)(selected:Finset Slot)
    (hreal:∀s∈selected,(F.external s).re=17/50)
    (Φ:𝓢(ℝ,ℂ))(bΦ δ)(hU:1≤U)(hδ:0≤δ)
    (hs:Function.support Φ ⊆Set.Iic bΦ)(hp:∀x,0≤(Φ x).re)
    (hη: η.modulus.absNorm ≤U^δ)(j k)(σ t:ℝ):
    let state:=initialState η Q Φ bΦ U δ hU hδ hs hp hη
    retainedSourceEnergy state.radial.keep F η selected j k σ t Φ=
      energy state.character state.mask 1 0
        ((detectorProfiles F.reverse j k σ t).profile 0)
        ((detectorProfiles F.reverse j k σ t).profile 1)
        (fun s:selected=>CenteredMomentPrimeSlot.primePool M H 2 (U^ F.widths s.val))
        (fun (s:selected) I=>idealCoeff η.inverse I*
          annularWeight (fun x=>conj (S.W x)) (U^ F.widths s.val) (33/50)
            (-(F.external s.val).im) I)
        (fun s:selected=>U^ F.widths s.val) (U^F.m) (U^F.m)
        state.radial.keep state.radial.profile state.radial.scale := by
  dsimp only
  rw [retainedSourceEnergy_eq_energy _ _ _ _ _ _ _ _ _ (zero_lt_one.trans_le hU), show (fun (s:selected) I=>idealCoeff η.inverse I* slotWindow F s.val (I.absNorm/ U^ F.widths s.val))= fun s I=>idealCoeff η.inverse I* annularWeight (fun x=>conj (S.W x)) (U^ F.widths s.val) (33/50) (-(F.external s.val).im) I by
      funext s I
      have he:=show physicalSlotCoefficient η S.W (U^ F.widths s.val) (F.external s.val) I= idealCoeff η.inverse I*annularWeight (fun x=>conj (S.W x)) (U^ F.widths s.val) (1-(F.external s.val).re) (-(F.external s.val).im) I by
          by_cases hI:I=0
          · subst I
            simp [physicalSlotCoefficient,annularWeight,show S.W 0=0 by
                by_contra hh
                have hs:=S.complex_support hh
                norm_num at hs]
          · unfold physicalSlotCoefficient HeckePrimeAnnular.annularWeight
            rw [map_mul,HeckeInverseAmplification.conj_positive_cpow _ (div_pos (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI)) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hU) _))]
            have he : conj (F.external s.val -1)= -HeckeDyadic.shift (1-(F.external s.val).re) (-(F.external s.val).im) := by
              apply Complex.ext <;> simp [HeckeDyadic.shift]
            grind
      rw [hreal s.val s.property] at he
      norm_num at he
      simpa only [physicalSlotCoefficient,slotWindow,hprofile] using he]
  simp only [hupper,plainProfile_eq_detectorSchwartz,initialState,NaturalState.mask,
    detectorProfiles,reduceIte,Fin.one_eq_zero_iff]
  norm_num

theorem plain_length_eq [NeZero M]
    (F:Fiber M H Label Slot U a ε tstar T allowance i)(hU:1<U):
    length U (U^F.m)=F.m := by
  rw [length,max_eq_right (Real.one_le_rpow hU.le ((F.lengths hU).2.2.2.2)),
    Real.logb_rpow (zero_lt_one.trans hU) hU.ne']
