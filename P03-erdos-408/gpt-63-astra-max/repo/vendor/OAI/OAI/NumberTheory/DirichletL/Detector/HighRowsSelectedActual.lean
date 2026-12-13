module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsSelectedUnramified

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge

variable (eta : HeckeFamily.Character)

lemma elementCoeff_zero_or_norm_one (p : Eis) :
    HeckeFamily.elementCoeff eta p=0 ∨ ‖HeckeFamily.elementCoeff eta p‖=1 := by
  by_cases h : HeckeFamily.elementCoeff eta p=0
  · exact Or.inl h
  · right
    let := Ring.HasFiniteQuotients.finiteQuotient eta.modulus_ne_bot
    let : Fintype <| Eis ⧸ eta.modulus := Fintype.ofFinite _
    have hu := eta.residue.apply_ne_zero_iff.mp h
    obtain ⟨u,hu⟩ := hu
    change ‖eta.residue <| Ideal.Quotient.mk eta.modulus p‖=1
    rw [←hu]
    exact FiniteRayExpansion.norm_char_unit eta.residue u

variable (p u : Eis) [(⟮p⟯:EisIdeal).IsMaximal] (hg : goodLambda∉⟮p⟯)

def actualUnramifiedSelected (x w z : ℂ) : ℂ :=
  unramifiedSelected (Ideal.absNorm ⟮p⟯) (actualAPhase eta p)
    (HeckeFamily.elementCoeff eta p)
    (actualSextic ⟮p⟯ hg <| Ideal.Quotient.mk _ u) x w z

theorem actualUnramifiedSelected_bound
    (hc : ringChar (Eis ⧸ ⟮p⟯)≠2) (hu : IsCoprime u p)
    (hQ : (4:ℝ)≤Ideal.absNorm ⟮p⟯) (x w z : ℂ)
    (hx : (7/8:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) :
    ‖actualUnramifiedSelected eta p u hg x w z‖≤961 := by
  have hv := Complex.norm_eq_one_of_pow_eq_one (ProbePhysical.actualSextic_unit_six p u hg hc hu) (by decide : (6:ℕ)≠0)
  unfold actualUnramifiedSelected
  rcases elementCoeff_zero_or_norm_one eta p with heta|heta
  · rw [heta,show actualAPhase eta p=0 by simp [actualAPhase,heta]]
    exact unramifiedSelected_zero_bound _ _ x w z hQ hv.le hw hz |>.trans <| by norm_num
  · exact unramifiedSelected_bound _ _ _ _ x w z hQ (actualAPhase_norm_le_one eta p) heta hv hx hw hz

end OAI.SevenEighths.ProbeEuler
