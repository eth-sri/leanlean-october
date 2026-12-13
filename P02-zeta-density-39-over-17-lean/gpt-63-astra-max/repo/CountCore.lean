module

public import Mathlib.NumberTheory.LSeries.ZetaZeros
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import MathCollab.Density.ZetaCounting

set_option autoImplicit false
noncomputable section
open scoped BigOperators ENNReal

@[expose] public section

namespace LewkoDensityPalomar

/-- Analytic multiplicity of an actual global zeta zero in the closed height window.
The critical strip is open; the density and height cutoffs are closed. -/
noncomputable def zeroWeight (σ T : ℝ) (ρ : ℂ) : ℝ≥0∞ := by
  classical
  exact if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T
    then (analyticOrderNatAt riemannZeta ρ : ℝ≥0∞) else 0

/-- The full count of actual zeta zeros with analytic multiplicity and both signs
of the ordinate. This is a genuine nonnegative extended-real sum. -/
noncomputable def zeroCount (σ T : ℝ) : ℝ≥0∞ := ∑' ρ : ℂ, zeroWeight σ T ρ

open MathCollab.Density

theorem count_eq (σ T : ℝ) : zeroCount σ T = (zetaDensityCount σ T : ℝ≥0∞) := by
  classical
  rw [zeroCount,tsum_eq_sum (s := zetaZeroFinset σ (-T) T),zetaDensityCount,zetaSlabCount,
    Nat.cast_sum]
  · refine Finset.sum_congr rfl fun ρ h => ?_
    simp only [mem_zetaDensityFinset,IsNontrivialZetaZero,and_assoc] at h
    exact ite_eq_left h
  · intro ρ h
    simp only [mem_zetaDensityFinset,IsNontrivialZetaZero,and_assoc] at h
    exact ite_eq_right h

abbrev Bound (σ ε p : ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
  zeroCount σ T ≤ ENNReal.ofReal (C*T^(p+ε))

abbrev Curve (σ ε A : ℝ) := Bound σ ε (A*(1-σ))

abbrev Uniform (a b ε : ℝ) (p : ℝ → ℝ) := ∃ C : ℝ, 0 < C ∧
  ∀ σ T : ℝ, a ≤ σ → σ ≤ b → 2 ≤ T → zeroCount σ T ≤ ENNReal.ofReal (C*T^(p σ+ε))

theorem transfer {σ ε c d : ℝ} (h : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    (zetaDensityCount σ T:ℝ) ≤ C*T^(c*(1-σ)/d+ε)) : Curve σ ε (c/d) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun T hT => ?_⟩
  rw [count_eq,← ENNReal.ofReal_natCast,div_mul_eq_mul_div]
  exact ENNReal.ofReal_le_ofReal (h T hT)

theorem extend {σ τ T p q C D : ℝ} (hs : σ ≤ τ) (hT : 2 ≤ T)
    (hc : 0 < C) (hd : C ≤ D) (he : p ≤ q)
    (h : zeroCount σ T ≤ ENNReal.ofReal (C*T^p)) :
    zeroCount τ T ≤ ENNReal.ofReal (D*T^q) := by
  have hm : zeroCount τ T ≤ zeroCount σ T := by
    rw [count_eq,count_eq]; exact_mod_cast zetaDensityCount_mono hs (le_refl T)
  have : 1 ≤ T := by linarith
  refine (hm.trans h).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr; linarith

theorem weaken {σ ε a b c d : ℝ} (h : Curve σ ε (a/b)) (hs : σ ≤ 1)
    (hb : 0 < b) (hd : 0 < d) (h' : a*d ≤ c*b) : Curve σ ε (c/d) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun T hT => extend le_rfl hT hC le_rfl ?_ (h T hT)⟩
  have := (div_le_div_iff₀ hb hd).mpr h'
  gcongr

/-- Spend half of epsilon to pass from a pointwise bound on a compact
interval to one constant. Round sigma down on a uniform-continuity mesh. -/
theorem uniform {a b ε : ℝ} {f : ℝ → ℝ} (he : 0 < ε)
    (hc : ContinuousOn f (Set.Icc a b))
    (h : ∀ σ : ℝ, a ≤ σ → σ ≤ b → Bound σ (ε/2) (f σ)) : Uniform a b ε f := by
  obtain ⟨δ,hd,hm⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (ε/2) (by positivity)
  have aux (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, a ≤ σ → σ ≤ b → σ < a+n*δ → 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C*T^(f σ+ε)) := by
    induction n with
    | zero => exact ⟨1,one_pos,fun _ _ hl _ hu => by simp at hu; linarith⟩
    | succ n ih =>
      obtain ⟨C,hC,hc⟩ := ih
      by_cases hu : a+n*δ ≤ b
      · have hl : a ≤ a+n*δ := le_add_of_nonneg_right (by positivity)
        obtain ⟨D,hD,hb⟩ := h _ hl hu
        refine ⟨C+D,by positivity,?_⟩
        intro σ T hs hs' hg ht
        rcases lt_or_ge σ (a+n*δ) with hl'|hl'
        · exact extend le_rfl ht hC (by linarith) le_rfl (hc σ T hs hs' hl' ht)
        apply extend hl' ht hD (by linarith) _ (hb T ht)
        have hg' : dist (a+n*δ) σ < δ := by
          rw [Real.dist_eq,abs_lt]; push_cast at hg; constructor <;> linarith
        have hv := hm _ ⟨hl,hu⟩ _ ⟨hs,hs'⟩ hg'
        rw [Real.dist_eq,abs_lt] at hv
        linarith
      · exact ⟨C,hC,fun σ T hl hs _ => hc σ T hl hs (by linarith)⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/δ)
  obtain ⟨C,hC,hb⟩ := aux n
  exact ⟨C,hC,fun σ T hl hr => hb σ T hl hr (by linarith [(div_lt_iff₀ hd).mp hn])⟩

end LewkoDensityPalomar
