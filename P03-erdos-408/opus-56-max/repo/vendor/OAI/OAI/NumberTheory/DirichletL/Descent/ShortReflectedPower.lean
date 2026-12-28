module

public import OAI.NumberTheory.DirichletL.Descent.ShortReflectedEnergy

public section

namespace OAI.SevenEighths.InverseMoment

open CanonicalQuadraticSieve

universe v

theorem short_harmonic_small_power (L e:ℝ) (hL:0≤L) (he:0<e):
    ∃C,0<C ∧ ∀Z h,1≤Z → 0≤h → h≤L →
      (256*(columnDyadicLength (Z^h)+1:ℝ))^2≤C*Z^e := by
  let a:=e/(2*(L+1))
  let B:=256*(2+1/(a*Real.log 2))
  refine ⟨B^2,pow_pos (by positivity) _,?_⟩
  intro Z h hZ hh hhL
  have hz := zero_lt_one.trans_le hZ
  have hb:=mul_le_mul_of_nonneg_left (columnDyadicLength_small_power a (show 0<a by positivity) (Z^h) (Real.one_le_rpow hZ hh))
    (by norm_num:(0:ℝ)≤256)
  apply (show (256*(columnDyadicLength (Z^h)+1))^2≤B^2*Z^(h*a*2) by
      calc
        _≤(B*(Z^h)^a)^2:=pow_le_pow_left₀ (by positivity) (by linarith) 2
        _=B^2*Z^(h*a*2):=by rw [mul_pow,←Real.rpow_mul hz.le,←Real.rpow_mul_natCast hz.le (h*a) 2]; norm_num).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg B)
  apply Real.rpow_le_rpow_of_exponent_le hZ
  have heq:a*(2*(L+1))=e:=by grind
  nlinarith
