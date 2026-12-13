module

public import OAI.NumberTheory.DirichletL.Reflection.CompletedCanonicalEnergy
public import OAI.NumberTheory.DirichletL.Reflection.LowPunctureLists
public import OAI.NumberTheory.DirichletL.Reflection.CubeSlotEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical ContDiff
universe v

section
variable {σ:Type v} [Fintype σ] [DecidableEq σ] (lists:σ→EisIdeals) (w:∀i,lists i→ℂ)

def tupleDivisibilityMark (A:EisIdeal):ℂ :=
  ∑p:∀i,lists i,(∏i,w i (p i))*∏i,if (p i).val∣A then (1:ℂ) else 0

theorem completed_tuple_mark (Ψ:Eis→*ℂ) (W:ℝ→ℂ) (hW:HasCompactSupport W)
    (X:ℝ) (hX:0<X) (H:EisIdeal):
    markedCompletedT Ψ W X (fun A=>tupleDivisibilityMark lists w <| H^3*A)=
      ∑p:∀i,lists i,(∏i,w i (p i))*markedCompletedT Ψ W X
        (fun A=>∏i,if (p i).val∣H^3*A then (1:ℂ) else 0) := by
  unfold tupleDivisibilityMark
  rw [markedCompletedT_finset_sum Finset.univ Ψ W hW X hX]
  simp only [markedCompletedT_const_mul]

end

theorem short_cube_exact_scale (Z N:ℝ) (hZ:1<Z) (H:EisIdeal) (hH:H≠0):
    Z^(N-3*Real.logb Z 𝒩 H)=Z^N/𝒩 H^3 := by
  have hz :=zero_lt_one.trans hZ
  rw [Real.rpow_sub hz,show 3*Real.logb Z 𝒩 H=Real.logb Z 𝒩 H*3 by ring,
    show Z^(Real.logb Z 𝒩 H*3)=(Z^Real.logb Z 𝒩 H)^3 from
      Real.rpow_mul_natCast hz.le _ 3,Real.rpow_logb hz (ne_of_gt hZ) <| by exact_mod_cast Nat.pos_of_ne_zero fun hn=>hH <| Ideal.absNorm_eq_zero_iff.mp hn]

open CanonicalQuadraticSieve

theorem short_harmonic_small_power (L e:ℝ) (hL:0≤L) (he:0<e):
    ∃C:ℝ,0<C ∧ ∀Z h:ℝ,1≤Z → 0≤h → h≤L →
      (256*(columnDyadicLength (Z^h)+1:ℝ))^2≤C*Z^e := by
  let a:=e/(2*(L+1))
  have ha:0<a:=by dsimp [a]; positivity
  let B:=256*(2+1/(a*Real.log 2))
  refine ⟨B^2,pow_pos (by dsimp [B]; positivity) _,?_⟩
  intro Z h hZ hh hhL
  have hz :=zero_lt_one.trans_le hZ
  have hb:=mul_le_mul_of_nonneg_left (columnDyadicLength_small_power a ha (Z^h) <| Real.one_le_rpow hZ hh)
    (by norm_num:(0:ℝ)≤256)
  have hs:(256*(columnDyadicLength (Z^h)+1:ℝ))^2≤B^2*Z^(h*a*2):=by
    calc
      _≤(B*(Z^h)^a)^2:=pow_le_pow_left₀ (by positivity) (by simpa [B,mul_assoc] using hb) 2
      _=_:=by rw [mul_pow,←Real.rpow_mul hz.le,←Real.rpow_mul_natCast hz.le (h*a) 2]; norm_num
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ <| sq_nonneg B
  apply Real.rpow_le_rpow_of_exponent_le hZ
  have heq:a*(2*(L+1))=e:=by dsimp [a]; field_simp
  nlinarith

end OAI.SevenEighths.InverseMoment
