module

public import OAI.NumberTheory.DirichletL.Detector.GramWeightedFrequency

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

lemma nonexceptional_prefactor (c d F P Y Q : ℝ)
    (hc : 0<c) (hd : 0<d) (hF : 0<F) (hP : 0<P) (hY : 0<Y) (A : ℕ) :
    Q/Y^3*c*(Y/(c*d))^2*(P/c)*min 1 ((F*c*(P/c)/(Y/(c*d)))^A)=
      Q/Y*P*(c ^ᵣ (-2)*d ^ᵣ (-2)*min 1 ((c*d/(Y/(F*P)))^A)) := by
  rw [show F*c*(P/c)/(Y/(c*d))=c*d/(Y/(F*P)) by field_simp,Real.rpow_neg hc.le,Real.rpow_neg hd.le,Real.rpow_two,Real.rpow_two]
  field_simp

lemma exceptional_prefactor (c d F P Y Q ε : ℝ)
    (hc : 0<c) (hd : 0<d) (hF : 0<F) (hP : 0<P) (hY : 0<Y) :
    Q/Y^3*c*(Y/(c*d))^2*(F*c)^ε*(P/c) ^ᵣ (1/6)=
      Q/Y*F^ε*P ^ᵣ (1/6)*(c ^ᵣ (-7/6+ε)*d ^ᵣ (-2)) := by
  rw [Real.mul_rpow hF.le hc.le,Real.div_rpow hP.le hc.le,
    show (-7/6+ε:ℝ)=ε+(-1)+(-(1/6)) by ring,
    Real.rpow_add hc,Real.rpow_add hc,Real.rpow_neg_one,
    Real.rpow_neg hc.le,Real.rpow_neg hd.le,Real.rpow_two]
  field_simp

lemma supported_nonexceptional_prefactor (C D : SupportedIdeal) (F P Y Q : ℝ)
    (hF : 0<F) (hP : 0<P) (hY : 0<Y) (A : ℕ) :
    Q/Y^3*gramIdealNorm C*(Y/(gramIdealNorm C*gramIdealNorm D))^2*(P/gramIdealNorm C)*
      min 1 ((F*gramIdealNorm C*(P/gramIdealNorm C)/(Y/(gramIdealNorm C*gramIdealNorm D)))^A)=
      Q/Y*P*(gramIdealNorm C ^ᵣ (-2)*gramIdealNorm D ^ᵣ (-2)*
        min 1 ((gramIdealNorm C*gramIdealNorm D/(Y/(F*P)))^A)) :=
  nonexceptional_prefactor _ _ _ _ _ _ (gramIdealNorm_pos C) (gramIdealNorm_pos D) hF hP hY A

lemma supported_exceptional_prefactor (C D : SupportedIdeal) (F P Y Q ε : ℝ)
    (hF : 0<F) (hP : 0<P) (hY : 0<Y) :
    Q/Y^3*gramIdealNorm C*(Y/(gramIdealNorm C*gramIdealNorm D))^2*
      (F*gramIdealNorm C)^ε*(P/gramIdealNorm C) ^ᵣ (1/6)=
      Q/Y*F^ε*P ^ᵣ (1/6)*(gramIdealNorm C ^ᵣ (-7/6+ε)*gramIdealNorm D ^ᵣ (-2)) :=
  exceptional_prefactor _ _ _ _ _ _ _ (gramIdealNorm_pos C) (gramIdealNorm_pos D) hF hP hY

end OAI.SevenEighths.ProbeGramCommon
