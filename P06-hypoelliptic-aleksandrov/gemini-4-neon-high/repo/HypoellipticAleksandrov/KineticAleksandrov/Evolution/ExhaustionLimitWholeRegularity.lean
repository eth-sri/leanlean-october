module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitBall
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierIntervalGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCollarApproximation
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitMeasure
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitClassical
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionLimitAdjoint
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExternalRegularity

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE Real
open HypoellipticAleksandrov Set
open scoped Topology

/-- Actual classical solutions on sufficiently large balls satisfy the pure-growth
Cauchy estimate on a common whole-space inner cylinder. -/
theorem abs_sub_le_growth_ball_solutions {n : ℕ} {lam Lam Lb : ℝ}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    (hb : HasEuclideanLipschitzDrift Lb b) {ε τ α S C : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
    (r : Fin 2 → ℝ) (hr : ∀ i, S < r i) (v : Fin 2 → KineticPoint n → ℝ)
    (hv : ∀ i, IsClassicalViscousTerminalSolution (euclideanBall 0 (r i))
      (fun _ => 0) B b ε τ F (v i)) :
    ∀ p ∈ movingClosedSlab univ (fun _ => 0) α τ ∩ {q | radialSq q ≤ S ^ 2},
      |v 0 p - v 1 p| ≤ 2 * C *
        (growthBarrier (growthConstant n Lam (vecEuclideanNorm (b 0)) Lb) τ p /
          (1 + S ^ 2)) := by
  let K := movingClosedSlab univ (fun _ : ℝ => (0 : Vec n)) α τ ∩
    {q | radialSq q ≤ S ^ 2}
  let A := movingActiveSlab univ (fun _ : ℝ => (0 : Vec n)) α τ ∩
    {q | radialSq q < S ^ 2}
  let cg := growthConstant n Lam (vecEuclideanNorm (b 0)) Lb
  let Φ := growthBarrier (n := n) cg τ
  let k := 2 * C / (1 + S ^ 2)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hcg : 0 ≤ cg := by
    dsimp [cg, growthConstant]
    have := vecEuclideanNorm_nonneg (b 0)
    positivity
  have hmem (i : Fin 2) (p : KineticPoint n) (hp : p ∈ K) :
      p.position ∈ movingDomain (euclideanBall 0 (r i)) (fun _ => 0) p.time := by
    have hsq : vecNormSq p.position ≤ S ^ 2 := by
      have ht : radialSq p ≤ S ^ 2 := hp.2
      dsimp only [radialSq] at ht
      linarith [vecNormSq_nonneg p.velocity]
    have hn : vecEuclideanNorm p.position ≤ S := sqrt_le_iff.mpr ⟨hS, hsq⟩
    apply (mem_movingBall_iff_norm_lt (hS.trans_lt (hr i))).mpr
    simpa only [sub_zero] using hn.trans_lt (hr i)
  have hclosed (i : Fin 2) (p : KineticPoint n) (hp : p ∈ K) :
      p ∈ evolutionPastClosedCylinder (euclideanBall 0 (r i)) (fun _ => 0) τ :=
    ⟨hp.1.2.1, subset_closure (hmem i p hp)⟩
  have hvc (i : Fin 2) := (hv i).2.1.mono (hclosed i)
  have hAK : A ⊆ K := fun p hp =>
    ⟨⟨hp.1.1, hp.1.2.1.le, subset_closure hp.1.2.2⟩,
      (show radialSq p < S ^ 2 from hp.2).le⟩
  have hopen (i : Fin 2) (p : KineticPoint n) (hp : p ∈ A) :
      p ∈ evolutionPastOpenCylinder (euclideanBall 0 (r i)) (fun _ => 0) τ :=
    ⟨hp.1.2.1, hmem i p (hAK hp)⟩
  have hreg (i : Fin 2) (p : KineticPoint n) (hp : p ∈ A) :=
    (hv i).isSliceRegularAt (isOpen_euclideanBall 0 (r i)) continuous_const
      (hopen i p hp)
  have hop (i : Fin 2) (p : KineticPoint n) (hp : p ∈ A) := (hv i).2.2.2.1 p (hopen i p hp)
  have hbound (i : Fin 2) (p : KineticPoint n) (hp : p ∈ K) :=
    classical_abs_le_const (isOpen_euclideanBall 0 (r i)) continuous_const
      hlam hB hb hε hε1 (hv i) hFC p (hclosed i p hp)
  have hterm (i : Fin 2) (p : KineticPoint n) (hp : p ∈ K) (ht : p.time = τ) :
      v i p = F (p.position, p.velocity) :=
    (hv i).2.2.2.2.1 p ⟨ht, by simpa only [ht] using (hclosed i p hp).2⟩
  have hΦreg (p : KineticPoint n) := isSliceRegularAt_growthBarrier cg τ p
  have hΦop (p : KineticPoint n) : viscousTransportedOperator B b ε Φ p ≤ -Φ p :=
    viscousTransportedOperator_growthBarrier_le hε1 (fun t y z => (hB t y z).2) hb τ p
  have hΦpos (p : KineticPoint n) : 0 < Φ p := growthBarrier_pos cg τ p
  have hwhole (t : ℝ) : movingDomain univ (fun _ : ℝ => (0 : Vec n)) t = univ := by
    ext y
    rw [mem_movingDomain_iff]
    simp only [mem_univ]
  have side (s : ℝ) (hs : s = 1 ∨ s = -1) : ∀ p ∈ K,
      s * (v 0 p - v 1 p) ≤ k * Φ p := by
    have hmax := bounded_comparison (b := b) isOpen_univ continuous_const hlam hB hε
      (Ω := univ) (γ := fun _ => 0) (a := α) (T := τ) (R := S)
      (u := fun p => s * (v 0 p - v 1 p) - k * Φ p)
      ((((hvc 0).sub (hvc 1)).const_smul s).sub
        ((continuous_const.mul (continuous_growthBarrier cg τ)).continuousOn))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have := hmax p hp
      linarith
    · intro p hp
      exact (((hreg 0 p hp).sub (hreg 1 p hp)).const_mul s).sub ((hΦreg p).const_mul k)
    · intro p hp
      rw [viscousTransportedOperator_sub
          (((hreg 0 p hp).sub (hreg 1 p hp)).const_mul s) ((hΦreg p).const_mul k),
        viscousTransportedOperator_const_mul s ((hreg 0 p hp).sub (hreg 1 p hp)),
        viscousTransportedOperator_sub (hreg 0 p hp) (hreg 1 p hp), hop 0 p hp, hop 1 p hp,
        viscousTransportedOperator_const_mul k (hΦreg p)]
      have hn := mul_nonpos_of_nonneg_of_nonpos hk
        ((hΦop p).trans (by linarith [hΦpos p]))
      linarith
    · intro p hp ht
      rw [hterm 0 p hp ht, hterm 1 p hp ht, sub_self, mul_zero]
      simpa only [zero_sub] using neg_nonpos.mpr (mul_nonneg hk (hΦpos p).le)
    · intro p _ hfr
      rw [hwhole, frontier_univ] at hfr
      exact hfr.elim
    · intro p hp he
      have h0 := abs_le.mp (hbound 0 p hp)
      have h1 := abs_le.mp (hbound 1 p hp)
      have hdom := one_add_radialSq_le_growthBarrier hcg hp.1.2.1
      rw [he] at hdom
      have hb' : 2 * C ≤ k * Φ p := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hdom (by positivity)
      rcases hs with rfl | rfl <;> linarith
  intro p hp
  have h0 := side 1 (Or.inl rfl) p hp
  have h1 := side (-1) (Or.inr rfl) p hp
  have he : k * Φ p = 2 * C * (Φ p / (1 + S ^ 2)) := by dsimp [k]; ring
  rw [he] at h0 h1
  exact abs_le.mpr ⟨by linarith, by simpa only [one_mul] using h0⟩

section
open HypoellipticAleksandrov.Parabolic Filter Evolution
open scoped MatrixOrder
section
variable {n : ℕ}

private theorem piecewiseC1_add_const {Γ : ℝ → Vec n}
    (hΓ : IsContinuousPiecewiseC1 Γ) (c : Vec n) :
    IsContinuousPiecewiseC1 (fun t => Γ t + c) := by
  refine ⟨hΓ.1.add continuous_const, fun a b hab => ?_⟩
  obtain ⟨N, t, ht, h0, hl, hpiece⟩ := hΓ.2 a b hab
  exact ⟨N, t, ht, h0, hl, fun i => (hpiece i).add contDiffOn_const⟩

/-- A moving ball with centre c is the zero-centred ball moved by the curve Γ + c. -/
theorem movingDomain_ball_add_const (c : Vec n) (r0 : ℝ)
    (Γ : ℝ → Vec n) (σ : ℝ) :
    movingDomain (euclideanBall c r0) Γ σ =
      movingDomain (euclideanBall 0 r0) (fun s => Γ s + c) σ := by
  ext y
  simp only [mem_movingDomain_euclideanBall_iff, add_zero]

/-- Moving the constant ball centre into the centre curve preserves the entire
classical viscous terminal-solution predicate, with coefficients and operator unchanged. -/
theorem isClassicalViscousTerminalSolution_ball_add_const_iff
    (c : Vec n) (r0 : ℝ) (Γ : ℝ → Vec n)
    (B : FullKineticCoefficient n) (b : Vec n → Vec n) (ε τ : ℝ)
    (F : BoundedBorel (EvolutionAmbientState n)) (v : KineticPoint n → ℝ) :
    IsClassicalViscousTerminalSolution (euclideanBall c r0) Γ B b ε τ F v ↔
      IsClassicalViscousTerminalSolution (euclideanBall 0 r0)
        (fun s => Γ s + c) B b ε τ F v := by
  simp only [IsClassicalViscousTerminalSolution, evolutionPastClosedCylinder,
    evolutionPastInteriorRaw, evolutionPastOpenCylinder, evolutionTerminalClosure,
    evolutionLateralFrontier, movingDomain_ball_add_const c r0 Γ]

end

section Data

variable (hLE : LiebermanEllipsoidDirichletStatement) (hH : HormanderHypoellipticityStatement)
variable {n : ℕ} (hn : 1 ≤ n) {lam Lam m Lb : ℝ}
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ Lb)
variable {B : FullKineticCoefficient n} {b : Vec n → Vec n}
variable (hBs : IsSmoothFullKineticCoefficient B) (hBsym : IsSymmetricFullKineticCoefficient B)
variable (hB : HasEverywhereLoewnerBounds lam Lam B) (hbs : IsSmoothDrift b)
variable (hb : HasEuclideanLipschitzDrift Lb b) (hbco : HasUnitDirectionDriftCoercivity m b)
variable {c : Vec n}
variable {Γ : ℝ → Vec n} (hΓ : IsContinuousPiecewiseC1 Γ) {r0 : ℝ} (hr0 : 0 < r0)

include hLE hH hn hlam hlamLam hm hmLb hBs hBsym hB hbs hb hbco hΓ hr0

/-- The ball branch of the exhaustion limit with arbitrary centre: actual bounded classical
viscous evolution and uniqueness, relative to explicit Lieberman and Hörmander inputs. -/
theorem exists_viscous_terminalSolution_ball
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum (euclideanBall c r0) Γ τ F)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (C : ℝ) (hC : 0 ≤ C) (hFC : ∀ q, |F q| ≤ C) :
    ∃ v : KineticPoint n → ℝ,
      IsClassicalViscousTerminalSolution (euclideanBall c r0) Γ B b ε τ F v ∧
      (∀ p ∈ evolutionPastClosedCylinder (euclideanBall c r0) Γ τ, |v p| ≤ C) ∧
      (∀ w : KineticPoint n → ℝ,
        IsClassicalViscousTerminalSolution (euclideanBall c r0) Γ B b ε τ F w →
          EqOn w v (evolutionPastClosedCylinder (euclideanBall c r0) Γ τ)) := by
  have hF0 : IsSmoothCompactTerminalDatum (euclideanBall 0 r0)
      (fun s => Γ s + c) τ F := by
    simpa only [IsSmoothCompactTerminalDatum, evolutionStateSet,
      movingDomain_ball_add_const c r0 Γ] using hF
  obtain ⟨v, hv, hbound, huniq⟩ := exists_viscous_terminalSolution_innerBall
    hLE hH hn hlam hlamLam hm hmLb hBs hBsym hB hbs hb hbco (piecewiseC1_add_const hΓ c) hr0
    τ F hF0 ε hε hε1 C hC hFC
  have hK : evolutionPastClosedCylinder (euclideanBall c r0) Γ τ =
      evolutionPastClosedCylinder (euclideanBall 0 r0) (fun s => Γ s + c) τ := by
    simp only [evolutionPastClosedCylinder, movingDomain_ball_add_const c r0 Γ]
  refine ⟨v, (isClassicalViscousTerminalSolution_ball_add_const_iff
    c r0 Γ B b ε τ F v).mpr hv, ?_, ?_⟩
  · simpa only [hK] using hbound
  · intro w hw
    have hw0 := (isClassicalViscousTerminalSolution_ball_add_const_iff
      c r0 Γ B b ε τ F w).mp hw
    simpa only [hK] using huniq w hw0

end Data
end

section
open HypoellipticAleksandrov.Parabolic Filter Evolution
open scoped MatrixOrder
section Data

variable (hLE : LiebermanEllipsoidDirichletStatement) (hH : HormanderHypoellipticityStatement)
variable {n : ℕ} (hn : 1 ≤ n) {lam Lam m Lb : ℝ}
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ Lb)
variable {B : FullKineticCoefficient n} {b : Vec n → Vec n}
variable (hBs : IsSmoothFullKineticCoefficient B) (hBsym : IsSymmetricFullKineticCoefficient B)
variable (hB : HasEverywhereLoewnerBounds lam Lam B) (hbs : IsSmoothDrift b)
variable (hb : HasEuclideanLipschitzDrift Lb b) (hbco : HasUnitDirectionDriftCoercivity m b)
variable {Γ : ℝ → Vec n} (hΓ : IsContinuousPiecewiseC1 Γ)

include hLE hH hn hlam hlamLam hm hmLb hBs hBsym hB hbs hb hbco hΓ

/-- The interval branch of the exhaustion limit follows from its exact Euclidean-ball
identification, with the source constants, operator and terminal datum preserved. -/
theorem exists_viscous_terminalSolution_interval
    (hN : n = 1) (Ω : Set (Vec n)) (lo hi : ℝ) (hlohi : lo < hi)
    (hΩ : hN ▸ Ω = oneDimensionalAxisBox lo hi)
    (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω Γ τ F)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (C : ℝ) (hC : 0 ≤ C) (hFC : ∀ q, |F q| ≤ C) :
    ∃ v : KineticPoint n → ℝ,
      IsClassicalViscousTerminalSolution Ω Γ B b ε τ F v ∧
      (∀ p ∈ evolutionPastClosedCylinder Ω Γ τ, |v p| ≤ C) ∧
      (∀ w : KineticPoint n → ℝ,
        IsClassicalViscousTerminalSolution Ω Γ B b ε τ F w →
          EqOn w v (evolutionPastClosedCylinder Ω Γ τ)) := by
  cases hN
  have hΩ' : Ω = oneDimensionalAxisBox lo hi := by simpa using hΩ
  rw [hΩ', oneDimensionalAxisBox_eq_euclideanBall hlohi] at hF ⊢
  exact exists_viscous_terminalSolution_ball hLE hH hn hlam hlamLam hm hmLb
    hBs hBsym hB hbs hb hbco hΓ (show 0 < (hi - lo) / 2 by linarith)
    τ F hF ε hε hε1 C hC hFC

end Data
end

section
open Filter
open scoped MatrixOrder
/-- A Euclidean radial cutoff lies strictly inside every larger diffused ball. -/
theorem mem_movingBall_of_radialSq_le {n : ℕ} {S r : ℝ} (hS : 0 ≤ S) (hr : S < r)
    {p : KineticPoint n} (hp : radialSq p ≤ S ^ 2) :
    p.position ∈ movingDomain (euclideanBall 0 r) (fun _ => 0) p.time := by
  have hsq : vecNormSq p.position ≤ S ^ 2 := by
    dsimp only [radialSq] at hp
    linarith [vecNormSq_nonneg p.velocity]
  have hn : vecEuclideanNorm p.position ≤ S := sqrt_le_iff.mpr ⟨hS, hsq⟩
  apply (mem_movingBall_iff_norm_lt (hS.trans_lt hr)).mpr
  simpa only [sub_zero] using hn.trans_lt hr

section Data

variable {n : ℕ} {lam Lam Lb : ℝ} {B : FullKineticCoefficient n}
variable {b : Vec n → Vec n} (hlam : 0 < lam)
variable (hB : HasEverywhereLoewnerBounds lam Lam B) (hb : HasEuclideanLipschitzDrift Lb b)
variable {ε τ α S0 C : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
variable (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
variable (r : ℕ → ℝ) (hrlim : Tendsto r atTop atTop) (v : ℕ → KineticPoint n → ℝ)
variable (hv : ∀ j, IsClassicalViscousTerminalSolution (euclideanBall 0 (r j))
  (fun _ => 0) B b ε τ F (v j))
include hlam hB hb hε hε1 hC hFC hrlim hv

/-- Actual expanding-ball solutions are uniformly Cauchy on every fixed bounded whole-space
cylinder, by the proved pure-growth comparison estimate. -/
theorem uniformCauchySeqOn_wholeSpace_ball_solutions :
    UniformCauchySeqOn v atTop
      (movingClosedSlab univ (fun _ => 0) α τ ∩ {p | radialSq p ≤ S0 ^ 2}) := by
  let K := movingClosedSlab univ (fun _ : ℝ => (0 : Vec n)) α τ ∩
    {p | radialSq p ≤ S0 ^ 2}
  let cg := growthConstant n Lam (vecEuclideanNorm (b 0)) Lb
  obtain ⟨M0, hM0⟩ := (isCompact_movingClosedSlab_inter (Ω := univ)
    (γ := fun _ : ℝ => (0 : Vec n)) continuous_const α τ S0).bddAbove_image
    (continuous_growthBarrier cg τ).continuousOn
  let M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hΦ : ∀ p ∈ K, growthBarrier cg τ p ≤ M :=
    fun p hp => (hM0 ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro e he
  obtain ⟨δ, A, S, hδ, -, -, hA, -, -, hS, herr⟩ :=
    exists_small_dirichlet_comparison_parameters (κ := 1) (d := 1) (δ0 := 1) (r0 := 1)
      (by norm_num : (0 : ℝ) < 1) (by norm_num) (by norm_num) (by norm_num) hC hM he S0
  have hw : 0 ≤ barrierW 1 (δ + 3 / 2 * A) / barrierW 1 1 :=
    div_nonneg (barrierW_pos (by norm_num) (by linarith)).le
      (barrierW_pos (by norm_num) (by norm_num)).le
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hrlim.eventually (eventually_gt_atTop |S|))
  refine ⟨N, ?_⟩
  intro j hj k hk p hp
  let ix (i : Fin 2) := if i = 0 then j else k
  have hix (i : Fin 2) : N ≤ ix i := by dsimp [ix]; split_ifs <;> assumption
  have hpS : p ∈ movingClosedSlab univ (fun _ => 0) α τ ∩
      {q | radialSq q ≤ |S| ^ 2} := ⟨hp.1, by
        rw [sq_abs]
        exact (hp.2).trans hS⟩
  have hc := abs_sub_le_growth_ball_solutions hlam hB hb hε hε1 (abs_nonneg S) hC
    F hFC (fun i => r (ix i)) (fun i => hN _ (hix i)) (fun i => v (ix i))
    (fun i => hv _) p hpS
  have hden : 0 ≤ 1 + S ^ 2 := by positivity
  have hnum :=
    div_le_div_of_nonneg_right (hΦ p hp) hden
  have hfinal := hc.trans_lt (by
    rw [sq_abs]
    exact (mul_le_mul_of_nonneg_left
      (hnum.trans (le_add_of_nonneg_right hw)) (by positivity)).trans_lt herr)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simpa only [ix, ite_true, h10, ite_false, dist_eq] using hfinal

/-- Actual expanding-ball solutions converge uniformly to one bounded continuous limit
on every fixed whole-space cylinder. -/
theorem tendstoUniformlyOn_wholeSpace_ball_solutions :
    TendstoUniformlyOn v (fun p => limUnder atTop (fun j => v j p)) atTop
      (movingClosedSlab univ (fun _ => 0) α τ ∩ {p | radialSq p ≤ S0 ^ 2}) ∧
    ContinuousOn (fun p => limUnder atTop (fun j => v j p))
      (movingClosedSlab univ (fun _ => 0) α τ ∩ {p | radialSq p ≤ S0 ^ 2}) ∧
    ∀ p ∈ movingClosedSlab univ (fun _ => 0) α τ ∩ {p | radialSq p ≤ S0 ^ 2},
      |limUnder atTop (fun j => v j p)| ≤ C := by
  let K := movingClosedSlab univ (fun _ : ℝ => (0 : Vec n)) α τ ∩
    {p | radialSq p ≤ S0 ^ 2}
  have hCau := uniformCauchySeqOn_wholeSpace_ball_solutions (α := α) (S0 := S0)
    hlam hB hb hε hε1 hC F hFC r hrlim v hv
  have hU := hCau.tendstoUniformlyOn_of_tendsto
    (f := fun p => limUnder atTop (fun j => v j p))
    (fun p hp => (hCau.cauchySeq hp).tendsto_limUnder)
  have hnear :=
    hrlim.eventually (eventually_gt_atTop |S0|)
  have hclosed (j : ℕ) (hj : |S0| < r j) :
      K ⊆ evolutionPastClosedCylinder (euclideanBall 0 (r j)) (fun _ => 0) τ :=
    fun p hp => ⟨hp.1.2.1, subset_closure (mem_movingBall_of_radialSq_le
      (abs_nonneg S0) hj (by simpa only [sq_abs] using (show radialSq p ≤ S0 ^ 2 from hp.2)))⟩
  refine ⟨hU, hU.continuousOn ?_, fun p hp => ?_⟩
  · exact (hnear.mono fun j hj => (hv j).2.1.mono (hclosed j hj)).frequently
  · apply le_of_tendsto (hU.tendsto_at hp |>.abs)
    exact hnear.mono fun j hj => classical_abs_le_const
      (isOpen_euclideanBall 0 (r j)) continuous_const hlam hB hb hε hε1
      (hv j) hFC p (hclosed j hj hp)

end Data
end

section
open Filter
section
variable {n : ℕ}

/-- A strict bounded whole-space cylinder, using the explicit Euclidean radial cutoff. -/
def wholeSpaceInnerCylinder (α τ S : ℝ) : Set (KineticPoint n) :=
  {p | α < p.time ∧ p.time < τ ∧ radialSq p < S ^ 2}

/-- Strict bounded whole-space cylinders are open. -/
theorem isOpen_wholeSpaceInnerCylinder (α τ S : ℝ) :
    IsOpen (wholeSpaceInnerCylinder (n := n) α τ S) :=
  (isOpen_lt continuous_const continuous_time).inter
    ((isOpen_lt continuous_time continuous_const).inter
      (isOpen_lt continuous_radialSq continuous_const))

/-- The strict whole-space cylinder lies in its compact closed counterpart. -/
theorem wholeSpaceInnerCylinder_subset_closed (α τ S : ℝ) :
    wholeSpaceInnerCylinder (n := n) α τ S ⊆
      movingClosedSlab univ (fun _ => 0) α τ ∩ {p | radialSq p ≤ S ^ 2} := by
  intro p hp
  have hm : p.position ∈ movingDomain univ (fun _ : ℝ => (0 : Vec n)) p.time :=
    mem_movingDomain_iff.mpr (mem_univ _)
  exact ⟨⟨hp.1.le, hp.2.1.le, subset_closure hm⟩, hp.2.2.le⟩

/-- Compact radial cylinders are relative neighbourhoods of all points of a whole-space
closed slab, including its time faces. -/
theorem exists_wholeSpace_closedCylinder_mem_nhdsWithin {α τ : ℝ}
    {p : KineticPoint n}
    (_hp : p ∈ movingClosedSlab univ (fun _ => 0) α τ) :
    ∃ S : ℝ, 0 < S ∧ radialSq p < S ^ 2 ∧
      (movingClosedSlab univ (fun _ : ℝ => (0 : Vec n)) α τ ∩
        {p | radialSq p ≤ S ^ 2}) ∈
        𝓝[movingClosedSlab univ (fun _ : ℝ => (0 : Vec n)) α τ] p := by
  let S := radialSq p + 1
  have hrad0 : 0 ≤ radialSq p :=
    add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
  have hS : 0 < S := by dsimp [S]; linarith
  have hrad : radialSq p < S ^ 2 := by dsimp [S]; nlinarith
  refine ⟨S, hS, hrad, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (continuous_radialSq.continuousAt.eventually (gt_mem_nhds hrad)).filter_mono
      nhdsWithin_le_nhds] with q hq hrq
  exact ⟨hq, hrq.le⟩
end

end

section
open Filter MeasureTheory
open scoped MatrixOrder
section Data

variable {n : ℕ} {lam Lam Lb : ℝ} {B : FullKineticCoefficient n}
variable {b : Vec n → Vec n} (hlam : 0 < lam)
variable (hB : HasEverywhereLoewnerBounds lam Lam B) (hb : HasEuclideanLipschitzDrift Lb b)
variable {ε τ α S0 C : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
variable (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
variable (r : ℕ → ℝ) (hrlim : Tendsto r atTop atTop) (v : ℕ → KineticPoint n → ℝ)
variable (hv : ∀ j, IsClassicalViscousTerminalSolution (euclideanBall 0 (r j))
  (fun _ => 0) B b ε τ F (v j))
include hlam hB hb hε hε1 hC hFC hrlim hv

/-- Integration against a continuous test on a fixed bounded whole-space cylinder
commutes with the actual expanding-ball limit. -/
theorem tendsto_setIntegral_mul_wholeSpace_ball_solutions
    (φ : KineticPoint n → ℝ) (hφ : Continuous φ) :
    Tendsto (fun j => ∫ p in movingClosedSlab univ (fun _ => 0) α τ ∩
      {p | radialSq p ≤ S0 ^ 2}, v j p * φ p) atTop
      (𝓝 (∫ p in movingClosedSlab univ (fun _ => 0) α τ ∩ {p | radialSq p ≤ S0 ^ 2},
        limUnder atTop (fun j => v j p) * φ p)) := by
  let K := movingClosedSlab univ (fun _ : ℝ => (0 : Vec n)) α τ ∩
    {p | radialSq p ≤ S0 ^ 2}
  have hK : IsCompact K := isCompact_movingClosedSlab_inter continuous_const α τ S0
  have hU := (tendstoUniformlyOn_wholeSpace_ball_solutions (α := α) (S0 := S0)
    hlam hB hb hε hε1 hC F hFC r hrlim v hv).1
  have hnear :=
    hrlim.eventually (eventually_gt_atTop |S0|)
  have hclosed (j : ℕ) (hj : |S0| < r j) :
      K ⊆ evolutionPastClosedCylinder (euclideanBall 0 (r j)) (fun _ => 0) τ :=
    fun p hp => ⟨hp.1.2.1, subset_closure (mem_movingBall_of_radialSq_le
      (abs_nonneg S0) hj (by simpa only [sq_abs] using (show radialSq p ≤ S0 ^ 2 from hp.2)))⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun p => C * |φ p|)
  · exact hnear.mono fun j hj => ((hv j).2.1.mono (hclosed j hj) |>.mul
      hφ.continuousOn).aestronglyMeasurable hK.measurableSet
  · refine hnear.mono fun j hj => ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    have hbnd := classical_abs_le_const (isOpen_euclideanBall 0 (r j)) continuous_const
      hlam hB hb hε hε1 (hv j) hFC p (hclosed j hj hp)
    rw [norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hbnd (abs_nonneg _)
  · exact (continuous_const.mul hφ.abs).continuousOn.integrableOn_compact hK
  · filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    exact (hU.tendsto_at hp).mul tendsto_const_nhds

end Data
end

section
open Filter MeasureTheory Evolution
open scoped MatrixOrder
section Data

variable {n : ℕ} {lam Lam Lb : ℝ} {B : FullKineticCoefficient n}
variable {b : Vec n → Vec n} (hlam : 0 < lam)
variable (hB : HasEverywhereLoewnerBounds lam Lam B) (hb : HasEuclideanLipschitzDrift Lb b)
variable {ε τ α S0 C : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
variable (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
variable (r : ℕ → ℝ) (hrlim : Tendsto r atTop atTop) (v : ℕ → KineticPoint n → ℝ)
variable (hv : ∀ j, IsClassicalViscousTerminalSolution (euclideanBall 0 (r j))
  (fun _ => 0) B b ε τ F (v j))
variable (hBs : IsSmoothFullKineticCoefficient B) (hBsym : IsSymmetricFullKineticCoefficient B)
variable (hbs : IsSmoothDrift b)
include hBs hBsym hbs
include hlam hB hb hε hε1 hC hFC hrlim hv

/-- The actual expanding-ball limit satisfies the regularized weak equation on
strict bounded whole-space cylinders. No weak equation or limit estimate is assumed. -/
theorem weakRegularized_wholeSpace_ball_limit :
    IsKineticWeakRegularizedSolution B b ε (wholeSpaceInnerCylinder α τ S0)
      (fun p => limUnder atTop (fun j => v j p)) (fun _ => 0) := by
  let U := wholeSpaceInnerCylinder (n := n) α τ S0
  let K := movingClosedSlab univ (fun _ : ℝ => (0 : Vec n)) α τ ∩
    {p | radialSq p ≤ S0 ^ 2}
  have hU : IsOpen U := isOpen_wholeSpaceInnerCylinder α τ S0
  have hUK : U ⊆ K := wholeSpaceInnerCylinder_subset_closed α τ S0
  have hcont := (tendstoUniformlyOn_wholeSpace_ball_solutions (α := α) (S0 := S0)
    hlam hB hb hε.le hε1 hC F hFC r hrlim v hv).2.1.mono hUK
  refine ⟨hcont.locallyIntegrableOn hU.measurableSet, ?_⟩
  intro ψ hψ hc hs
  let φ (p : KineticPoint n) := regularizedAdjoint B b ε ψ
    ((evolutionHomeomorph n).symm p)
  have hφ : Continuous φ := (contDiff_regularizedAdjoint hBs hbs hψ ε).continuous.comp
    (evolutionHomeomorph n).symm.continuous
  have hzeroU (p : KineticPoint n) (hp : p ∉ U) : φ p = 0 := by
    apply regularizedAdjoint_eq_zero_of_notMem_tsupport
    intro hx
    exact hp (by simpa using hs hx)
  have hzeroK (p : KineticPoint n) (hp : p ∉ K) :=
    hzeroU p (fun h => hp (hUK h))
  have hInt := tendsto_setIntegral_mul_wholeSpace_ball_solutions (α := α) (S0 := S0)
    hlam hB hb hε.le hε1 hC F hFC r hrlim v hv φ hφ
  have hnear :=
    hrlim.eventually (eventually_gt_atTop |S0|)
  have hIz : ∀ᶠ j : ℕ in atTop, (∫ p in K, v j p * φ p) = 0 := by
    filter_upwards [hnear] with j hj
    let V := evolutionHomeomorph n ⁻¹' U
    have hV := hU.preimage (evolutionHomeomorph n).continuous
    have hball (p : KineticPoint n) (hp : p ∈ U) :=
      mem_movingBall_of_radialSq_le (abs_nonneg S0) hj
        (by simpa only [sq_abs] using (hp.2.2).le)
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (v j ∘ evolutionHomeomorph n) V := by
      exact (hv j).2.2.1.comp (evolutionProdCLE n).contDiff.contDiffOn
        (fun x hx => ⟨hx.2.1, hball _ hx⟩)
    have hop : ∀ x ∈ V, regularizedOperator B b ε (v j ∘ evolutionHomeomorph n) x = 0 := by
      intro x hx
      have hc2 : ContDiffAt ℝ 2 (v j ∘ evolutionHomeomorph n) x :=
        (hsm.contDiffAt (hV.mem_nhds hx)).of_le (by norm_num)
      rw [regularizedOperator_comp ε hc2]
      exact (hv j).2.2.2.1 _ ⟨hx.2.1, hball _ hx⟩
    have hePack : (∫ x in V, v j (evolutionHomeomorph n x) *
        regularizedAdjoint B b ε ψ x) = 0 := by
      change (∫ x in V, (v j ∘ evolutionHomeomorph n) x *
        regularizedAdjoint B b ε ψ x) = 0
      rw [integral_regularizedAdjoint_contDiffOn hV hBs hBsym hbs ε hsm ψ hψ hc hs]
      have he : (∫ x in V, regularizedOperator B b ε
          (v j ∘ evolutionHomeomorph n) x * ψ x) = ∫ x in V, (0 : ℝ) :=
        setIntegral_congr_fun hV.measurableSet
        (fun x hx => by rw [hop x hx, zero_mul])
      exact he.trans (by simp only [integral_zero])
    have heU : (∫ p in U, v j p * φ p) = 0 := by
      have ht := setIntegral_comp_evolutionHomeomorph (fun p => v j p * φ p) U
      simp only [φ, Homeomorph.symm_apply_apply] at ht
      exact ht.symm.trans hePack
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => by rw [hzeroK p hp, mul_zero])]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => by rw [hzeroU p hp, mul_zero])] at heU
    exact heU
  have heLim :=
    tendsto_nhds_unique hInt (tendsto_const_nhds.congr' (hIz.mono fun j hj => hj.symm))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun p hp => by rw [hzeroK p hp, mul_zero])] at heLim
  simp only [zero_mul, integral_zero]
  change (∫ p in U, limUnder atTop (fun j => v j p) * φ p) = 0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun p hp => by rw [hzeroU p hp, mul_zero])]
  exact heLim

end Data
end

section
open Filter MeasureTheory Evolution
open scoped MatrixOrder
section Data

variable {n : ℕ} {lam Lam Lb : ℝ} {B : FullKineticCoefficient n}
variable {b : Vec n → Vec n} (hlam : 0 < lam)
variable (hB : HasEverywhereLoewnerBounds lam Lam B) (hb : HasEuclideanLipschitzDrift Lb b)
variable {ε τ α S0 C : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
variable (F : BoundedBorel (EvolutionAmbientState n)) (hFC : ∀ q, |F q| ≤ C)
variable (r : ℕ → ℝ) (hrlim : Tendsto r atTop atTop) (v : ℕ → KineticPoint n → ℝ)
variable (hv : ∀ j, IsClassicalViscousTerminalSolution (euclideanBall 0 (r j))
  (fun _ => 0) B b ε τ F (v j))
variable (hBs : IsSmoothFullKineticCoefficient B) (hBsym : IsSymmetricFullKineticCoefficient B)
variable (hbs : IsSmoothDrift b)
include hBs hBsym hbs
include hlam hB hb hε hε1 hC hFC hrlim hv

/-- Relative to the explicit Hörmander input, the actual whole-space ball limit
is smooth and satisfies the pointwise viscous equation on each bounded inner cylinder. -/
theorem classical_wholeSpace_ball_limit (hH : HormanderHypoellipticityStatement) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((fun p => limUnder atTop (fun j => v j p)) ∘
      evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' wholeSpaceInnerCylinder α τ S0) ∧
    ∀ p ∈ wholeSpaceInnerCylinder α τ S0,
      viscousTransportedOperator B b ε (fun p => limUnder atTop (fun j => v j p)) p = 0 := by
  let U := wholeSpaceInnerCylinder (n := n) α τ S0
  let f (p : KineticPoint n) := limUnder atTop (fun j => v j p)
  have hU : IsOpen U := isOpen_wholeSpaceInnerCylinder α τ S0
  have hV : IsOpen (evolutionHomeomorph n ⁻¹' U) := hU.preimage
    (evolutionHomeomorph n).continuous
  have hw := weakRegularized_wholeSpace_ball_limit (α := α) (S0 := S0)
    hlam hB hb hε hε1 hC F hFC r hrlim v hv hBs hBsym hbs
  obtain ⟨w, hws, hae⟩ := exists_smooth_viscous_kinetic_representative
    hH hlam hBs hB hbs U hU ε hε f hw
  have hcf :=
    (tendstoUniformlyOn_wholeSpace_ball_solutions (α := α) (S0 := S0)
      hlam hB hb hε.le hε1 hC F hFC r hrlim v hv).2.1.mono
        (wholeSpaceInnerCylinder_subset_closed α τ S0)
  have hcPack :=
    hcf.comp (evolutionHomeomorph n).continuous.continuousOn (fun _ hx => hx)
  have heq := eqOn_of_ae_eq_of_continuousOn_kinetic hU hcPack hws.continuousOn hae
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ evolutionHomeomorph n)
      (evolutionHomeomorph n ⁻¹' U) := hws.congr (fun _ hx => heq hx)
  have hwPack := (isWeakRegularizedSolution_comp_iff B b ε U f (fun _ => 0)).mpr hw
  have hOp := regularizedOperator_eq_zero_of_smooth_weak hV hBs hBsym hbs ε hsm hwPack
  refine ⟨hsm, ?_⟩
  intro p hp
  let x := (evolutionHomeomorph n).symm p
  have hx : x ∈ evolutionHomeomorph n ⁻¹' U := by
    change evolutionHomeomorph n x ∈ U
    simpa only [x, Homeomorph.apply_symm_apply] using hp
  have hc2 : ContDiffAt ℝ 2 (f ∘ evolutionHomeomorph n) x :=
    (hsm.contDiffAt (hV.mem_nhds hx)).of_le (by norm_num)
  have hz := hOp x hx
  rw [regularizedOperator_comp ε hc2] at hz
  simpa only [x, Homeomorph.apply_symm_apply, viscousTransportedOperator] using hz

end Data
end

end HypoellipticAleksandrov.KineticAleksandrov
