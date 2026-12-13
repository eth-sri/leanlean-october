module

public import HypoellipticAleksandrov.Statements.BellmanExponentWellDefined
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.VagueAdjointLimit
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.VagueAdjointLimitStationary
public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.VagueAdjointLimitScaling
import HypoellipticAleksandrov.KineticAleksandrov.Bellman.ExponentWellDefined
import HypoellipticAleksandrov.KineticAleksandrov.Bellman.RadialMeasuresComparison
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import HypoellipticAleksandrov.KineticAleksandrov.Bellman.AxisAnnihilationJets

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov

variable (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)

section
open Set
section
variable (ratio : ℝ) (hRatio : 1 ≤ ratio)

/-- The unique real supremum of the source's admissible normalized adjoint degrees. -/
def bellmanAdjointExponent : ℝ :=
  (existsUnique_bellmanAdjointExponent ratio hRatio).choose

/-- Full characteristic property and uniqueness of the same chosen real exponent.
This does not assert that the supremal degree is attained by an admissible pair. -/
theorem bellmanAdjointExponent_characterization :
    IsLUB (bellmanAdmissibleDegrees ratio) (bellmanAdjointExponent ratio hRatio) ∧
      ∀ β : ℝ, IsLUB (bellmanAdmissibleDegrees ratio) β →
        β = bellmanAdjointExponent ratio hRatio := by
  exact (existsUnique_bellmanAdjointExponent ratio hRatio).choose_spec
end

end

section
open Set MeasureTheory Filter Topology
section
variable (R : ℝ) (hR : 1 ≤ R)

/-- Degree two provides the lower bound for the chosen exponent. -/
theorem bellmanAdjointExponent_two_le :
    2 ≤ bellmanAdjointExponent R hR :=
  (bellmanAdjointExponent_characterization R hR).1.1
    (two_mem_bellmanAdmissibleDegrees R hR)

/-- The excluded endpoint remains excluded after taking the supremum of admissible degrees. -/
theorem bellmanAdjointExponent_lt_three :
    bellmanAdjointExponent R hR < 3 := by
  have hlu := (bellmanAdjointExponent_characterization R hR).1
  have hle :=
    hlu.2 (fun b hb => (admissible_degree_lt_three R hR b hb).le)
  by_contra hlt
  have heq := le_antisymm hle (le_of_not_gt hlt)
  have hex (n : ℕ) : ∃ b ∈ bellmanAdmissibleDegrees R,
      3 - 1 / ((n : ℝ) + 1) < b ∧ b ≤ 3 := by
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    simpa only [heq] using hlu.exists_between (by rw [heq]; linarith)
  choose beta hb hlo hhi using hex
  have hpairs (n : ℕ) :=
    (mem_bellmanAdmissibleDegrees_iff R (beta n)).mp (hb n)
  choose mu eta hp using hpairs
  have hbeta : Tendsto beta atTop (𝓝 (3 : ℝ)) := by
    have ht : Tendsto (fun n : ℕ => 3 - 1 / ((n : ℝ) + 1)) atTop (𝓝 3) := by
      simpa using (tendsto_const_nhds (x := (3 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun n => (hlo n).le) hhi
  have hbounded : ∃ a b : ℝ, ∀ n, a ≤ beta n ∧ beta n ≤ b := by
    refine ⟨2, 3, fun n => ⟨?_, hhi n⟩⟩
    have hd : 1 ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    have hi : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr hd
    linarith [hlo n]
  obtain ⟨chi, hchi, hc, hs, _, _, _, c, hcp, hcn, k, hk,
    muInf, etaInf, hmInf, heInf, hmv, hev⟩ :=
    homogeneous_pairs_subsequence R hR beta mu eta hp hbounded
  have hs0 : tsupport chi ⊆ {q | q ≠ (0, 0)} := by
    intro q hq hz
    have hg := (hs hq).1
    rw [hz] at hg
    norm_num [bellmanGauge, bellmanGaugePower] at hg
  have hlim := bellman_vague_limit_pair R 3 hR (fun n => beta (k n))
    (fun n => ENNReal.ofReal (c (k n)) • mu (k n))
    (fun n => ENNReal.ofReal (c (k n)) • eta (k n)) muInf etaInf
    (hbeta.comp hk.tendsto_atTop)
    (fun n => (hp (k n)).smul (c (k n)) (hcp (k n)))
    hmInf heInf hmv hev chi hchi.continuous hc hs0 (fun n => hcn (k n))
  have hmem :=
    (mem_bellmanAdmissibleDegrees_iff R 3).mpr ⟨muInf, etaInf, hlim.1⟩
  exact (lt_irrefl (3 : ℝ)) (admissible_degree_lt_three R hR 3 hmem)

/-- The normalized homogeneous adjoint exponent lies in the source's half-open interval. -/
theorem bellmanAdjointExponent_range :
    2 ≤ bellmanAdjointExponent R hR ∧ bellmanAdjointExponent R hR < 3 :=
  ⟨bellmanAdjointExponent_two_le R hR, bellmanAdjointExponent_lt_three R hR⟩
end

end

/-- The source interval implies positivity and places the radial pair above the adjoint exponent. -/
theorem bellman_barrier_parameter_range (alpha : ℝ)
    (ha : bellmanAdjointExponent (Lam / lam)
      (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam) - 2 < alpha)
    (ha1 : alpha < 1) :
    0 < alpha ∧ alpha < 1 ∧
      bellmanAdjointExponent (Lam / lam)
        (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam) < 2 + alpha := by
  have ht := bellmanAdjointExponent_two_le (Lam / lam)
    (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam)
  exact ⟨by linarith, ha1, by linarith⟩

section
open Set MeasureTheory
/-- Above the adjoint threshold a homogeneous function has strictly positive sphere image. -/
theorem exists_positive_bellman_image
    (alpha : ℝ)
    (ha : bellmanAdjointExponent (Lam / lam)
      (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam) - 2 < alpha)
    (ha1 : alpha < 1) :
    ∃ phi : (ℝ × ℝ) → ℝ, IsBellmanHomogeneous alpha phi ∧
      ∀ z : BellmanSphere, ∀ b : BellmanCoefficient lam Lam,
        0 < bellmanOperator b.val phi z.val := by
  obtain ⟨hapos, _, hgap⟩ := bellman_barrier_parameter_range lam Lam hlam hLam alpha ha ha1
  by_contra hno
  obtain ⟨pi, hpi, hann⟩ :=
    exists_annihilating_bellman_probability lam Lam alpha hlam hLam hapos ha1 hno
  let := hpi
  have hp := radial_bellman_pair_stationary lam Lam alpha hlam hLam hapos ha1 pi hann
  have hd : 2 + alpha ∈ bellmanDegrees lam Lam := ⟨radialMu alpha pi, radialEta alpha pi, hp⟩
  rw [bellman_degrees_normalize lam Lam hlam hLam] at hd
  have hupper := (bellmanAdjointExponent_characterization (Lam / lam)
    (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam)).1.1 hd
  exact (not_le_of_gt hgap) hupper
end

section
open Set
/-- One homogeneous barrier and constant work for all punctured points and coefficients. -/
theorem exists_bellman_barrier :
    2 ≤ bellmanAdjointExponent (Lam / lam)
      (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam) ∧
    bellmanAdjointExponent (Lam / lam)
      (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam) < 3 ∧
    ∀ alpha : ℝ, bellmanAdjointExponent (Lam / lam)
      (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam) - 2 < alpha →
      alpha < 1 → ∃ phi : (ℝ × ℝ) → ℝ, ∃ c : ℝ,
        IsBellmanHomogeneous alpha phi ∧ 0 < c ∧
          ∀ q ∈ bellmanPuncturedSet, ∀ b ∈ Icc lam Lam,
            c * bellmanGauge q ^ (alpha - 2) ≤ bellmanOperator b phi q := by
  have hr : 1 ≤ Lam / lam := by
    apply (le_div_iff₀ hlam).2
    simpa only [one_mul] using hLam
  obtain ⟨hlo, hhi⟩ := bellmanAdjointExponent_range (Lam / lam) hr
  refine ⟨hlo, hhi, ?_⟩
  intro alpha ha ha1
  obtain ⟨phi, hhom, hpos⟩ := exists_positive_bellman_image lam Lam hlam hLam alpha ha ha1
  obtain ⟨c, hc, hbound⟩ :=
    positive_bellman_image_lower_bound lam Lam hlam hLam alpha phi hhom hpos
  exact ⟨phi, c, hhom, hc, hbound⟩
end

end HypoellipticAleksandrov.KineticAleksandrov
