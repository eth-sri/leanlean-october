module
public import GeneralCenteredReflection

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
namespace Montgomery.RationalMoment

theorem centered_energy_of_shell (w : MathCollab.Density.ReflectionCutoff)
    {P : ℝ → ℝ → Prop} (hP : ∀ T L, P T L → 1 < T ∧ 1 ≤ L)
    (budget : ℝ → ℝ → Finset ℝ → ℝ) {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hB0 : ∀ T L W, P T L → 0 ≤ budget T L W)
    (hQuad : ∀ T t₀ L W, P T L → (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (W.card:ℝ)^2 ≤ c * budget T L W)
    (hshell_ex : ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ T t₀ L H : ℝ, P T L → 0 < H → H ≤ 2*T →
      ∀ W : Finset ℝ, (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      MathCollab.Density.shellEnergy w L H W ≤
        C*T^(η/2)*budget T L W + B*(W.card:ℝ)^2*L^(2-2*(2:ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ L : ℝ, P T L → ∀ W : Finset ℝ,
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∑ t ∈ W, ∑ u ∈ W, ‖MathCollab.Density.hKernel w L (t-u)‖^2) ≤
        C*T^η*budget T L W := by
  have hδ : 0 < η/2 := by positivity
  obtain ⟨C,B,hC,hB,hshell⟩ := hshell_ex
  obtain ⟨B₀,hB₀,hnear⟩ := GuthMaynard.Improvement.centeredKernel_near w (A := 2) (by norm_num)
  let D : ℝ := 4+1/((η/2)*Real.log 2)
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < D := by positivity
  refine ⟨1+c*B₀^2+D*(C+c*B),by positivity,?_⟩
  intro T t₀ L hPTL W hW hsep
  obtain ⟨hT,hL⟩ := hP T L hPTL
  have hTp : 0 < T := by linarith
  have hLp : 0 < L := by linarith
  let Y : ℝ := Real.pi*L/8
  have hYp : 0 < Y := by positivity
  have hd1 : 1 ≤ T^(η/2) := Real.one_le_rpow hT.le hδ.le
  have hη1 : 1 ≤ T^η := Real.one_le_rpow hT.le hη.le
  have hpow : T^(η/2)*T^(η/2)=T^η := by rw [← Real.rpow_add hTp]; congr 1; ring
  have hdist (t : ℝ) (ht : t ∈ W) (u : ℝ) (hu : u ∈ W) : |t-u| ≤ T := by
    obtain ⟨ht1,ht2⟩ := hW t ht; obtain ⟨hu1,hu2⟩ := hW u hu
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hn (v : ℝ) (hv : |v| ≤ Y) : ‖MathCollab.Density.hKernel w L v‖^2 ≤ B₀^2 := by
    have hh := hnear L v hLp hv
    rw [GuthMaynard.Improvement.centeredKernel_eq_density_hKernel w hLp] at hh
    have hfrac : B₀*L/L^2 ≤ B₀ := by
      rw [show B₀*L/L^2=B₀/L by field_simp]; exact (div_le_iff₀ hLp).mpr (by nlinarith)
    exact pow_le_pow_left₀ (norm_nonneg _) (hh.trans hfrac) 2
  have hnearSum : (∑ p ∈ (W ×ˢ W).filter (fun p => |p.1-p.2| < Y),
      ‖MathCollab.Density.hKernel w L (p.1-p.2)‖^2) ≤ B₀^2*(W.card:ℝ)^2 := by
    calc _ ≤ ∑ _p ∈ (W ×ˢ W).filter (fun p => |p.1-p.2| < Y), B₀^2 :=
          sum_le_sum (fun p hp => hn _ (mem_filter.mp hp).2.le)
      _ ≤ ∑ _p ∈ W ×ˢ W, B₀^2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ = _ := by simp [card_product]; ring
  have hX := hB0 T L W hPTL
  have hQ := hQuad T t₀ L W hPTL hW
  have hbase : B₀^2*(W.card:ℝ)^2 ≤ c*B₀^2*T^η*budget T L W := by
    have h₁ := mul_le_mul_of_nonneg_left hQ (sq_nonneg B₀)
    have h₂ := mul_le_mul_of_nonneg_left hη1 (show 0 ≤ c*B₀^2*budget T L W by positivity)
    nlinarith
  by_cases hYT : Y ≤ T
  · obtain ⟨J,hcover,hmin,hJ⟩ := reflection_shell_count hT hL hYT
    have hfilter : (W ×ˢ W).filter (fun p => |p.1-p.2| < (2:ℝ)^J*Y) = W ×ˢ W :=
      filter_eq_self.mpr fun p hp => (hdist p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2).trans_lt hcover
    have he := strict_dyadic_prefix (W ×ˢ W) (fun p => |p.1-p.2|)
      (fun p => ‖MathCollab.Density.hKernel w L (p.1-p.2)‖^2) hYp.le J
    rw [hfilter] at he
    have hs (j : ℕ) (hj : j ∈ range J) :
        (∑ p ∈ (W ×ˢ W).filter (fun p => (2:ℝ)^j*Y ≤ |p.1-p.2| ∧ |p.1-p.2| < (2:ℝ)^(j+1)*Y),
          ‖MathCollab.Density.hKernel w L (p.1-p.2)‖^2) ≤
        (C+c*B)*T^(η/2)*budget T L W := by
      let H := (2:ℝ)^j*Y
      have hHp : 0 < H := by positivity
      have hh := hshell T t₀ L H hPTL hHp (hmin j (mem_range.mp hj)).le W hW hsep
      have her : L^(2-2*(2:ℝ)) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (2:ℝ)-2*2 ≤ 0)
      have heq : (∑ p ∈ (W ×ˢ W).filter (fun p => (2:ℝ)^j*Y ≤ |p.1-p.2| ∧ |p.1-p.2| < (2:ℝ)^(j+1)*Y),
          ‖MathCollab.Density.hKernel w L (p.1-p.2)‖^2) = MathCollab.Density.shellEnergy w L H W := by
        simp only [sum_filter,sum_product,MathCollab.Density.shellEnergy,H,pow_succ]
        congr 1; funext t; congr 1; funext u; congr 3; ring
      rw [heq]
      calc _ ≤ C*T^(η/2)*budget T L W + B*(W.card:ℝ)^2*L^(2-2*(2:ℝ)) := hh
        _ ≤ C*T^(η/2)*budget T L W + B*(W.card:ℝ)^2 :=
          add_le_add le_rfl ((mul_le_mul_of_nonneg_left her (by positivity)).trans_eq (mul_one _))
        _ ≤ C*T^(η/2)*budget T L W + B*(c*budget T L W) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hQ hB)
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hd1 (show 0 ≤ c*B*budget T L W by positivity)]
    have hJD : (J:ℝ) ≤ D*T^(η/2) := by
      calc _ ≤ 4+Real.log T/Real.log 2 := hJ
        _ ≤ 4*T^(η/2)+(T^(η/2)/(η/2))/Real.log 2 :=
          add_le_add (by linarith) (div_le_div_of_nonneg_right (Real.log_le_rpow_div hTp.le hδ) htwo.le)
        _ = _ := by dsimp [D]; field_simp
    calc _ = ∑ p ∈ W ×ˢ W, ‖MathCollab.Density.hKernel w L (p.1-p.2)‖^2 := (sum_product _ _ _).symm
      _ = _ := he
      _ ≤ B₀^2*(W.card:ℝ)^2+∑ _j ∈ range J, (C+c*B)*T^(η/2)*budget T L W := add_le_add hnearSum (sum_le_sum hs)
      _ = B₀^2*(W.card:ℝ)^2+(J:ℝ)*((C+c*B)*T^(η/2)*budget T L W) := by simp
      _ ≤ c*B₀^2*T^η*budget T L W+(D*T^(η/2))*((C+c*B)*T^(η/2)*budget T L W) := by gcongr
      _ = (c*B₀^2+D*(C+c*B))*T^η*budget T L W := by rw [← hpow]; ring
      _ ≤ _ := by gcongr; linarith
  · have hfull : (∑ t ∈ W, ∑ u ∈ W, ‖MathCollab.Density.hKernel w L (t-u)‖^2) ≤ B₀^2*(W.card:ℝ)^2 := by
      calc _ ≤ ∑ _t ∈ W, ∑ _u ∈ W, B₀^2 :=
            sum_le_sum fun t ht => sum_le_sum fun u hu => hn _ ((hdist t ht u hu).trans (le_of_not_ge hYT))
        _ = _ := by simp; ring
    exact hfull.trans (hbase.trans (by gcongr; have := mul_nonneg hD.le (show 0 ≤ C+c*B by positivity); linarith))

theorem centered_energy_general (w : MathCollab.Density.ReflectionCutoff)
    {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ L : ℝ, 1 < T → 1 ≤ L → ∀ W : Finset ℝ,
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      (∑ t ∈ W, ∑ u ∈ W, ‖MathCollab.Density.hKernel w L (t-u)‖^2) ≤
        C*T^η*adjacentCenteredBudget K T L W.card := by
  obtain ⟨C,hC,hb⟩ := centered_energy_of_shell w (P := fun T L => 1 < T ∧ 1 ≤ L) (fun _ _ h => h)
    (fun T L W => adjacentCenteredBudget K T L W.card) (c := 1) one_pos hη
    (fun T L W h => adjacentCenteredBudget_nonneg K (by linarith [h.1]) (by linarith [h.2]) (Nat.cast_nonneg _))
    (fun T _ L W h _ => by
      have hfirst := adjacentCenteredBudget_first K (T := T) (L := L) (R := (W.card:ℝ)) (by linarith [h.1]) (by linarith [h.2]) (Nat.cast_nonneg _)
      have : (W.card:ℝ)^2 ≤ L*(W.card:ℝ)^2 := by nlinarith [h.2, sq_nonneg (W.card:ℝ)]
      linarith)
    (by
      obtain ⟨C,B,hC,hB,hs⟩ := centered_shell_general w hK (A := 2) (by norm_num) (by positivity : 0 < η/2)
      exact ⟨C,B,hC,hB,fun T t₀ L H h => hs T t₀ L H h.1 h.2⟩)
  exact ⟨C,hC,fun T t₀ L hT hL => hb T t₀ L ⟨hT,hL⟩⟩

theorem centered_trace_general (w : MathCollab.Density.ReflectionCutoff)
    {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ L : ℝ, 1 < T → 1 ≤ L → ∀ W : Finset ℝ,
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      ‖Matrix.trace (cutoffCenteredMatrix w L W*cutoffCenteredMatrix w L W)‖ ≤
        C*T^η*adjacentCenteredBudget K T L W.card := by
  obtain ⟨C,hC,hbound⟩ := centered_energy_general (reflectionSquare w) hK hη
  refine ⟨C,hC,fun T t₀ L hT hL W hW hsep => ?_⟩
  rw [cutoff_centered_trace_identity,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
  exact hbound T t₀ L hT hL W hW hsep

end Montgomery.RationalMoment
