module

public import OAI.NumberTheory.DirichletL.Descent.SecondDeletedMovingMass
public import OAI.NumberTheory.DirichletL.Descent.PhysicalExponents

public section

namespace OAI.SevenEighths.InverseMoment

theorem second_source_scalar_norm (Y E V X : ℝ)
    (hY : 0<Y) (hE : 0<E) (hV : 0<V) (hX : 0<X) (a : ℂ) :
    ‖(Y:ℂ)*a*((E*V*X:ℝ):ℂ)⁻¹‖ = ‖a‖*(Y/(E*V*X)) := by
  rw [norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hY,abs_of_pos (by positivity)]
  ring

theorem physical_block_scalar_budget
    (Z) (hZ : 1≤Z) (M r ell V δ A B R j t g θ v η τ π ε εmass)
    (ray : ℂ) (C) (hC : 0≤C)
    (hclip : max 0 (secondFormalColumn r A B t g v)-secondFormalColumn r A B t g v≤6*η)
    (hεmass : εmass*(secondCount ell R j t g θ+11*η/2)≤π) :
    C * Z^ firstKappa M r ell V δ A B R * Real.exp (9/2 *(η*Real.log Z)) *
      (Real.exp (6*(η*Real.log Z)) *
        ‖ (Z^(firstPhysicalHeight M r ell V δ B j+12*η+τ):ℝ) *ray*
          ((Z^θ*Z^v*Z^ secondFormalColumn r A B t g v :ℝ):ℂ)⁻¹‖) *
      Z^((secondCount ell R j t g θ+11*η/2)*(1+εmass)) *
      Z^(2*(max 0 (secondFormalColumn r A B t g v)+secondFormalLabel B θ v j)+ε) ≤
    C*‖ray‖*Z^(r+3*ell+V+40*η+τ+π+ε) := by
  rw [second_source_scalar_norm _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)]
  have hh := mul_le_mul_of_nonneg_left
    (show Z^ firstKappa M r ell V δ A B R * Real.exp ((9/2:ℝ)*(η*Real.log Z)) * (Z^(firstPhysicalHeight M r ell V δ B j+12*η+τ) / (Z^θ*Z^v*Z^ secondFormalColumn r A B t g v) * Real.exp (6*(η*Real.log Z))) * Z^((secondCount ell R j t g θ+11*η/2)*(1+εmass)) * Z^(2*(max 0 (secondFormalColumn r A B t g v)+secondFormalLabel B θ v j)+ε) ≤ Z^(r+3*ell+V+40*η+τ+π+ε) by
        have hZpos := lt_of_lt_of_le zero_lt_one hZ
        rw [second_physical_scalar Z hZpos, show Real.exp (9/2 *(η*Real.log Z))=Z^(9/2 *η) by
            rw [Real.rpow_def_of_pos hZpos]
            congr 1
            ring,←Real.rpow_add hZpos,←Real.rpow_add hZpos,←Real.rpow_add hZpos,←Real.rpow_add hZpos]
        apply Real.rpow_le_rpow_of_exponent_le hZ
        nlinarith [show firstKappa M r ell V δ A B R + secondLambda M r ell V δ A B j t g θ + secondCount ell R j t g θ + 2*(secondFormalColumn r A B t g v+secondFormalLabel B θ v j+(max 0 (secondFormalColumn r A B t g v)-secondFormalColumn r A B t g v)) + (9/2+18+11/2)*η+τ+π+ε ≤ r+3*ell+V+40*η+τ+π+ε by grind [physical_prefactor_identity]])
    (mul_nonneg hC (norm_nonneg ray))
  grind
