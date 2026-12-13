module
public import ThirdWindow

@[expose] public section

set_option autoImplicit false
namespace Montgomery.RationalMoment

/-- Every exponent and detecting length for the full third orange segment. -/
theorem third_window_parameters (s : ℝ) (hl : (113/153:ℝ) ≤ s) (hr : s ≤ (3/4:ℝ)) :
    ThirdWindow s (85/(153*s+7)) (255*(1-s)/(153*s+7)) ((408*s-248)/((153*s+7)*(2*s-1))) := by
  set D : ℝ := 153*s + 7
  set E : ℝ := 2*s - 1
  have hD : 0 < D := by linarith
  have hE : 0 < E := by linarith
  have hprod : 0 ≤ (s - 113/153) * (3/4 - s) := mul_nonneg (by linarith) (by linarith)
  have hsq1 : 0 ≤ (s - 113/153)^2 := sq_nonneg _
  have hsq2 : 0 ≤ (3/4 - s)^2 := sq_nonneg _
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp; dsimp only [D]; linarith
  · field_simp; dsimp only [D]; linarith
  · field_simp; dsimp only [D]; linarith
  · field_simp; dsimp only [E]; linarith
  · field_simp; dsimp only [D, E]; nlinarith [hprod, hsq1, hsq2]
  · field_simp; ring
  · field_simp; dsimp only [D, E]; ring
  · field_simp; dsimp only [D]; nlinarith [hprod, hsq1, hsq2]
  · intro x hx hx'
    have hsub (A B q r : ℝ) (he : B - A = q*x + r)
        (h1 : 0 ≤ q*(85/D) + r) (h2 : 0 ≤ q*((408*s-248)/(D*E)) + r) : A ≤ B :=
      sub_nonneg.mp (he ▸ affine_nonneg_between hx hx' h1 h2)
    let p : ℝ := 255*(1-s)/D
    dsimp only [thirdAmplifierExponent]
    simp only [max_le_iff]
    refine ⟨⟨hsub _ _ (-1) 1 (by ring) ?_ ?_, by norm_num, hsub _ _ (6*s - 4) (-1 + 3*p/2) (by ring) ?_ ?_⟩,
      ⟨hsub _ _ (2*s - 2) p (by ring) ?_ ?_, hsub _ _ (2*s - 1) (p - 5/6) (by ring) ?_ ?_, hsub _ _ (8*s - 5) (5*p/2 - 2) (by ring) ?_ ?_⟩,
      ⟨hsub _ _ (6*s - 5) p (by ring) ?_ ?_, hsub _ _ (6*s - 4) (p - 5/6) (by ring) ?_ ?_, hsub _ _ (12*s - 8) (5*p/2 - 2) (by ring) ?_ ?_⟩,
      ⟨hsub _ _ (6*s - 5) ((49/40)*p - 1/8) (by ring) ?_ ?_, hsub _ _ (6*s - 4) ((49/40)*p - 23/24) (by ring) ?_ ?_, hsub _ _ (12*s - 8) ((109/40)*p - 17/8) (by ring) ?_ ?_⟩,
      hsub _ _ (16*s - 12) (4*p - 2) (by ring) ?_ ?_,
      hsub _ _ (14*s - 9) (2*p - 2) (by ring) ?_ ?_,
      hsub _ _ (14*s - 8) ((5/2)*p - 3) (by ring) ?_ ?_,
      hsub _ _ (14*s - 9) ((29/12)*p - 9/4) (by ring) ?_ ?_,
      hsub _ _ (6*s - 4) ((5/4)*p - 1) (by ring) ?_ ?_⟩
    all_goals (try dsimp only [p]); field_simp; (try dsimp only [D, E]); nlinarith [hprod, hsq1, hsq2]

end Montgomery.RationalMoment
