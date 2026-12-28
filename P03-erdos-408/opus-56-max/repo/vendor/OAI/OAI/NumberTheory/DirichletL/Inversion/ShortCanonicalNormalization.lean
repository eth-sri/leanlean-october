module

public import OAI.NumberTheory.DirichletL.Descent.ShortReflectedPower
public import OAI.NumberTheory.DirichletL.Descent.SecondNormalizedEnergy

public section

namespace OAI.SevenEighths.InverseShortCanonicalNormalization

open ActualEisensteinCubic IdealMobiusDivisorSum

lemma normalization_norm_sq (Z N V : ℝ) (hZ : 0<Z) (x) :
    ‖((Z^(-(N+V)/2):ℝ):ℂ)* Real.sqrt (Z^N) *x‖^2 =
      Z^(-V)*‖x‖^2 := by
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hZ.le _),Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,mul_pow,
    Real.sq_sqrt (Real.rpow_nonneg hZ.le _),←Real.rpow_mul_natCast hZ.le _ 2,
    ←Real.rpow_add hZ]
  congr 2
  norm_num

lemma divisor_weight_sum (K) (L ε) (hL : 0≤L) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (Z V : ℝ),1≤Z → 0≤V → V≤L →
      ∀ labels : Finset (Ideal Eis),
      (∀ f∈labels,f≠0 ∧ Ideal.absNorm f ≤Z^V) →
      ∑ f∈labels,((idealDivisors f).card:ℝ)^(9+4*K) ≤C*Z^(V+ε) := by
  let n : ℕ := 9+4*K
  let δ : ℝ := ε/((L+1)*(n:ℝ))
  have hδ : 0<δ := by positivity
  obtain ⟨D,hD,hd⟩ := IdealDivisorBound.ideal_divisor_small_power δ hδ
  refine ⟨128*D^n,by positivity,?_⟩
  intro Z V hZ hV hVL labels hf
  have hz : 0<Z := zero_lt_one.trans_le hZ
  have hbudget : L*(δ*(n:ℝ))≤ε := by
    have heq : (L+1)*(δ*(n:ℝ))=ε := by grind
    nlinarith
  have hb (f : Ideal Eis) (hfl : f∈labels) :
      (idealDivisors f).card ^n≤D^n*Z^ε := by
    have hfN : Ideal.absNorm f ≤Z^L :=
      (hf f hfl).2.trans (Real.rpow_le_rpow_of_exponent_le hZ hVL)
    calc
      _ ≤ (D* Ideal.absNorm f ^δ)^n := by gcongr; exact hd f (hf f hfl).1
      _ = D^n* Ideal.absNorm f ^(δ*(n:ℝ)) := by
        rw [mul_pow,Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      _ ≤ D^n*(Z^L)^(δ*(n:ℝ)) := by gcongr
      _ = _ := by rw [←Real.rpow_mul hz.le]
      _ ≤ _ := by gcongr
  calc
    _ ≤ _ := Finset.sum_le_sum (fun f hfl => hb f hfl)
    _ = labels.card*(D^n*Z^ε) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (DescentFiberCost.finite_ideal_count_real labels (Z^V)
          (Real.one_le_rpow hZ hV) (fun f hfl => (hf f hfl).1) (fun f hfl => (hf f hfl).2)) (by positivity)
    _ = 128*D^n *Z^(V+ε) := by rw [Real.rpow_add hz]; ring

lemma rowTwist_label_transfer (Ψ) (m a f k) :
    CanonicalRowCompletion.rowTwist Ψ m (a*f) k =
      CanonicalRowCompletion.rowTwist Ψ m f (a^4*k) := by
  unfold CanonicalRowCompletion.rowTwist
  ring

universe v
