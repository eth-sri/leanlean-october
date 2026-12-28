import GS.Key
open Matrix Complex Filter Topology
namespace GS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem cone' (d e : ℕ) (hd : 2 ≤ d) :
    ¬ EuclideanAtSubset
      {p : (Fin e → ℝ) × Matrix (Fin 2) (Fin d) ℝ | p.2.rank ≤ 1} (0, 0) := by
  let c (f : Fin 2 → ℝ) (j : Fin d) : ℝ := if h : j.1 ≤ 1 then f ⟨j, Nat.lt_succ_of_le h⟩ else 0
  obtain ⟨T, hT⟩ : ∃ T : (Fin e → ℝ) × (Fin 2 → ℂ) →ₗ[ℝ] (Fin e → ℝ) × Matrix (Fin 2) (Fin d) ℝ, ∀ v, T v = (v.1, of ![c (re ∘ v.2), c (im ∘ v.2)]) :=
    ⟨{ toFun v := (v.1, of ![c (re ∘ v.2), c (im ∘ v.2)])
       map_add' x y := Prod.ext rfl (by ext r j; by_cases h : j.1 ≤ 1 <;> fin_cases r <;> simp [c, h])
       map_smul' x y := Prod.ext rfl (by ext r j; by_cases h : j.1 ≤ 1 <;> fin_cases r <;> simp [c, h]) }, fun _ => rfl⟩
  refine quad (F := T) T.toContinuousLinearMap.hasStrictFDerivAt T.toContinuousLinearMap.continuous (map_zero T) (fun w z t _ => ?_) (.fst ..) (fun M => ⟨M.1, by exact congr(($(hT (M.1, 0))).1)⟩) (fun _ _ _ => by simp [hT])
    (P := fun p => ∑ j, (p.2 0 j + p.2 1 j * I) ^ 2) (by fun_prop) (fun z t _ => ⟨∑ j, c t j ^ 2, by positivity, ?_⟩) ?_
    (.pi fun k => ((entryLinearMap ℝ ℝ 0 (k.castLE hd)).smulRight (1 : ℂ) + (entryLinearMap ℝ ℝ 1 (k.castLE hd)).smulRight I) ∘ₗ .snd ..) fun w => ?_
  · refine (congrArg rank ?_).trans_le (rank_vecMulVec_le ![z.re, z.im] (c t))
    ext r j
    by_cases h : j.1 ≤ 1 <;> fin_cases r <;> simp [hT, c, h, vecMulVec_apply]
  · push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j.1 ≤ 1 <;> simp [hT, c, h]
    rw [← mul_pow]; congr 1; apply Complex.ext <;> simp
  · filter_upwards [self_mem_nhdsWithin] with p hp h h2
    obtain ⟨U, V, hW⟩ := rank_fac (κ := Unit) hp
    simp [hW, mul_apply, ← add_mul, mul_right_comm _ _ I, mul_pow, ← Finset.mul_sum] at h2
    refine Prod.ext h (hW.trans ?_)
    rcases h2 with h2 | h2
    · ext i j
      simp [Complex.ext_iff] at h2
      fin_cases i <;> simp [mul_apply, h2]
    · norm_cast at h2
      ext i j
      simp [mul_apply, pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h2 j (Finset.mem_univ j))]
  · refine (congrArg _ (hT (0, w))).trans (funext fun k => ?_)
    apply Complex.ext <;> simp [c, Nat.le_of_lt_succ k.2]
end GS
