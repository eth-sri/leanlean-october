module

public import OAI.NumberTheory.DirichletL.Moments.DetectorPlainMarkedState
public import OAI.NumberTheory.DirichletL.Moments.DetectorPlainUnmarkedState

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentDetectorPlainMomentParameters

open HeckeFamily HeckeDetectorRawFiber CenteredMomentEnergyBands CenteredMomentDetectorEnergyInitialState CenteredMomentDetectorPlainMarkedState CenteredMomentDetectorPlainUnmarkedState

variable {Δ:ℝ}

section
variable (D : Parameters.HighData Δ)

def delta := D.t/4

def stageError := D.t/4

end

def kappaPlain (_D:Parameters.HighData Δ) := 3/4+2*Δ

theorem fixed_parameters (D:Parameters.HighData Δ):
    0<delta D ∧ delta D≤1/4 ∧ 0<stageError D ∧
    delta D+stageError D≤D.t ∧ 3/4<kappaPlain D ∧ 0<kappaPlain D := by
  have hΔ:0<Δ:=by linarith [D.t_pos,D.t_delta]
  dsimp [delta,stageError,kappaPlain]
  constructor
  · exact div_pos D.t_pos (by norm_num)
  constructor
  · linarith [D.t_small]
  constructor
  · exact div_pos D.t_pos (by norm_num)
  constructor
  · linarith [D.t_pos]
  grind

lemma source_base_gt_one (_D:Parameters.HighData Δ)(Z d:ℝ)
    (hZ:1<Z)(hd:(1/200:ℝ)≤d):1<Z^d :=
  Real.one_lt_rpow hZ (by linarith)

variable {M:Ideal O}[NeZero M]{H:Subgroup (O⧸M)ˣ}{Label:Type*}

variable {U a tstar T heightAllowance:ℝ}{i:ℕ}

variable (D : Parameters.HighData Δ)

theorem actual_fiber_lengths
    (F:Fiber M H Label (Fin D.N) U a D.ε tstar T heightAllowance i)(hU:1<U):
    0≤F.m ∧ F.m≤1/2+75*D.ε ∧ F.m≤23/40 ∧
    1≤U^F.m ∧ U^F.m≤U ∧ length U (U^F.m)=F.m := by
  have hm:=F.lengths hU
  have hcap:=hm.2.2.1.trans (show 1/2+75*D.ε≤(23/40:ℝ) by linarith [D.epsilon_small])
  refine ⟨hm.2.2.2.2,hm.2.2.1,hcap,Real.one_le_rpow hU.le hm.2.2.2.2,?_,?_⟩
  · simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hU.le (show F.m≤1 by linarith)
  · exact plain_length_eq F hU

lemma width_bands(m)(hm:m≤23/40):
    1≤1+delta D ∧ 1+delta D≤2 ∧
    1≤max 1 (2*m)+delta D ∧ max 1 (2*m)+delta D≤2 := by
  grind [fixed_parameters]

theorem unmarked_state_admission
    (F:Fiber M H Label (Fin D.N) U a D.ε tstar T heightAllowance i)
    (η)(Q)(Φ:𝓢(ℝ,ℂ))(bΦ)(hU:1<U)
    (hs:Function.support Φ ⊆Set.Iic bΦ)(hp:∀x,0≤(Φ x).re)
    (hη: η.modulus.absNorm ≤U^ delta D):
    let s:=state F η Q Φ bΦ (delta D) hU.le (fixed_parameters D).1.le hs hp hη;
    s.character=η ∧ s.fixedModulus=Q ∧ s.puncture=1 ∧
    s.radial.profile=Φ ∧ s.radial.scale=U ∧ s.radial.keep=initialKeep η Q ∧
    s.width=max 1 (2*F.m)+delta D ∧ 1≤s.width ∧ s.width≤2 ∧
    1≤U^F.m ∧ U^F.m≤U ∧ 2*length U (U^F.m)≤s.width := by
  dsimp only
  have hf:=actual_fiber_lengths D F hU
  have hw:=width_bands D F.m hf.2.2.1
  have he:(state F η Q Φ bΦ (delta D) hU.le (fixed_parameters D).1.le hs hp hη).width=
      max 1 (2*F.m)+delta D:=show 1+allowance (OAI.SevenEighths.CenteredMomentDetectorPlainMomentParameters.delta D) F.m=max 1 (2*F.m)+ OAI.SevenEighths.CenteredMomentDetectorPlainMomentParameters.delta D by
          unfold allowance
          grind
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,he,?_,?_,hf.2.2.2.1,hf.2.2.2.2.1,?_⟩
  · linarith
  · linarith
  grind
