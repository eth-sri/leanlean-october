module

public import OAI.NumberTheory.DirichletL.Descent.FirstOriginalProfileAssembly
public import OAI.NumberTheory.DirichletL.Descent.CubeSupportNorm

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.InverseMomentFirstLiveCaps

open InverseMoment ActualEisensteinCubic

lemma factor_four_bound (a b c d L:ℝ)(ha:1≤a)(hb:1≤b)(hc:1≤c)(hd:1≤d)
    (h:a*b*c*d≤L): a≤L ∧ b≤L ∧ c≤L ∧ d≤L:=by
  have hab:1≤a*b:=by nlinarith
  have habd:1≤a*b*d:=by nlinarith
  exact ⟨(show a≤a*b*c*d by nlinarith).trans h,(show b≤a*b*c*d by nlinarith).trans h,(show c≤a*b*c*d by nlinarith).trans h,(le_mul_of_one_le_left (zero_le_one.trans hd) (by nlinarith)).trans h⟩

theorem first_profile_live_factors (W)(Φ)(K L)(q)
    (hq:∀i,1≤q i)(hW:∀x,W x≠0→x≤L)
    (hn:firstNormProfile (fun y=>star (W y)) W Φ (fun _ _=>1) K q≠0):
    q 0≤L ∧ q 1≤L ∧ q 2≤L ∧ q 5≤L :=by
  have h₁:W (q 0*q 2*q 5*q 7)≠0:=by
    intro h
    apply hn
    simp [firstNormProfile,h]
  have hb₁:=factor_four_bound _ _ _ _ L (hq _) (hq _) (hq _) (hq _) (hW _ h₁)
  have hb₂:=factor_four_bound _ _ _ _ L (hq _) (hq _) (hq _) (hq _) (hW _ (show W (q 1*q 2*q 5*q 8)≠0 by
      intro h
      apply hn
      simp [firstNormProfile,h]))
  grind
