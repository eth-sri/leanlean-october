module

public import HypoellipticAleksandrov.KineticAleksandrov.Bellman.RadialStationary
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Common positive normalization preserves the complete adjoint-pair condition -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open MeasureTheory

/-- Multiplying both measures preserves the literal weak equation. -/
theorem IsBellmanStationaryAdjointPair.smul {mu eta}
    (h : IsBellmanStationaryAdjointPair mu eta) (c : ENNReal) :
    IsBellmanStationaryAdjointPair (c • mu) (c • eta) := by
  intro phi hphi hc hs
  rw [integral_smul_measure, integral_smul_measure, ← smul_add, h phi hphi hc hs, smul_zero]

/-- Positive finite common scaling preserves every source condition of an admissible pair. -/
theorem IsBellmanAdjointPair.smul {lam Lam beta}
    {mu eta} (h : IsBellmanAdjointPair lam Lam beta mu eta)
    c (hc : 0 < c) :
    IsBellmanAdjointPair lam Lam beta (ENNReal.ofReal c • mu) (ENNReal.ofReal c • eta) := by
  rcases h with ⟨hm, he, hn, hlo, hhi, hstat, hdm, hde⟩
  refine ⟨hm.smul _ ENNReal.ofReal_ne_top, he.smul _ ENNReal.ofReal_ne_top, ?_, ?_, ?_,
    hstat.smul _, hdm.smul _, hde.smul _⟩
  · simp_all
  · simpa [smul_smul, mul_comm] using smul_le_smul_left (ENNReal.ofReal c) hlo
  · simpa [smul_smul, mul_comm] using smul_le_smul_left (ENNReal.ofReal c) hhi

open Set Filter Topology
open scoped CompactlySupported

/-! # Elliptic comparison survives vague convergence -/

/-- Constant scalar multiplication preserves vague convergence. -/
theorem IsBellmanVagueLimit.smul {mu}
    {nu} (h : IsBellmanVagueLimit mu nu) (c : ENNReal) :
    IsBellmanVagueLimit (fun n => c • mu n) (c • nu) := by
  intro f hf hfc
  simp [integral_smul_measure]
  exact (h f hf hfc).const_smul c.toReal

/-- Positive compact tests transfer an ordered sequence to ordered Radon limits. -/
theorem bellman_vague_limit_le mu eta
    muInf etaInf
    (he : ∀ n, IsFiniteMeasureOnCompacts (eta n))
    (hmInf : IsBellmanRadon muInf) (heInf : IsBellmanRadon etaInf)
    (hmv : IsBellmanVagueLimit mu muInf) (hev : IsBellmanVagueLimit eta etaInf)
    (hle : ∀ n, mu n ≤ eta n) : muInf ≤ etaInf := by
  let : LocallyCompactSpace BellmanPuncturedPlane :=
    isOpen_compl_singleton.locallyCompactSpace
  let := hmInf.1
  let := hmInf.2
  let := heInf.1
  let (n : ℕ) : IsFiniteMeasureOnCompacts (eta n) := he n
  apply bellman_measure_le_of_positive_tests
  intro f hf
  exact le_of_tendsto_of_tendsto' (hmv f f.continuous f.hasCompactSupport)
    (hev f f.continuous f.hasCompactSupport) (fun n => integral_mono_measure (hle n)
      (Eventually.of_forall hf) f.integrable)

/-! # Normalized vague limits retain the complete homogeneous adjoint-pair condition -/

/-! # The homogeneous adjoint exponent

Definition of β_* (companion paper, Appendix B) as the unique real
least upper bound of the admissible normalized degrees, chosen from the
well-definedness theorem, together with its full characterization.
-/

/-- The unique real supremum of the source's admissible normalized adjoint degrees. -/
def bellmanAdjointExponent (ratio : ℝ) (hRatio : 1 ≤ ratio) : ℝ :=
  (existsUnique_bellmanAdjointExponent ratio hRatio).choose

/-- Full characteristic property and uniqueness of the same chosen real exponent.
This does not assert that the supremal degree is attained by an admissible pair. -/
theorem bellmanAdjointExponent_characterization ratio hRatio :
    IsLUB (bellmanAdmissibleDegrees ratio) (bellmanAdjointExponent ratio hRatio) ∧
      ∀ β, IsLUB (bellmanAdmissibleDegrees ratio) β →
        β = bellmanAdjointExponent ratio hRatio := (existsUnique_bellmanAdjointExponent ratio hRatio).choose_spec

/-! # Strict upper gap for the homogeneous adjoint exponent -/

/-- Degree two provides the lower bound for the chosen exponent. -/
theorem bellmanAdjointExponent_two_le R hR :
    2 ≤ bellmanAdjointExponent R hR :=
  (bellmanAdjointExponent_characterization R hR).1.1
    (two_mem_bellmanAdmissibleDegrees R hR)

/-- The excluded endpoint remains excluded after taking the supremum of admissible degrees. -/
theorem bellmanAdjointExponent_lt_three R hR :
    bellmanAdjointExponent R hR < 3 := by
  have hlu := (bellmanAdjointExponent_characterization R hR).1
  by_contra hlt
  have heq := le_antisymm
    (hlu.2 (fun b hb => (admissible_degree_lt_three R hR b hb).le)) (le_of_not_gt hlt)
  have hex (n : ℕ) : ∃ b ∈ bellmanAdmissibleDegrees R,
      3 - 1 / ((n : ℝ) + 1) < b ∧ b ≤ 3 := by
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    simpa only [heq] using hlu.exists_between (by linarith)
  choose beta hb hlo hhi using hex
  have hpairs n :=
    (mem_bellmanAdmissibleDegrees_iff R (beta n)).mp (hb n)
  choose mu eta hp using hpairs
  have hbeta : Tendsto beta atTop (𝓝 3) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n => (hlo n).le) hhi
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨chi, hchi, hc, hs, _, _, _, c, hcp, hcn, k, hk,
    muInf, etaInf, hmInf, heInf, hmv, hev⟩ :=
    homogeneous_pairs_subsequence R hR beta mu eta hp (by
      refine ⟨2, 3, fun n => ⟨?_, hhi n⟩⟩
      have hi : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr
        (by linarith)
      linarith [hlo n])
  have hlim : IsBellmanAdjointPair 1 R 3 muInf etaInf ∧ (∫ q, chi q.val ∂muInf) = 1 := by
    let beta₀ := fun n => beta (k n)
    let mu₀ := fun n => ENNReal.ofReal (c (k n)) • mu (k n)
    let eta₀ := fun n => ENNReal.ofReal (c (k n)) • eta (k n)
    have hp₀ := fun n => (hp (k n)).smul (c (k n)) (hcp (k n))
    have ht := hmv (chi ·.val) (hchi.continuous.comp continuous_subtype_val)
      (bellman_test_compact_subtype hc (by
        intro q hq hz
        have hg := (hs hq).1
        rw [hz] at hg
        norm_num [bellmanGauge, bellmanGaugePower] at hg))
    have hn : (∫ q, chi q.val ∂muInf) = 1 := by
      rw [funext (fun n => hcn (k n))] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have hlo := bellman_vague_limit_le mu₀ eta₀ muInf etaInf
      (fun n => (hp₀ n).2.1.1) hmInf heInf hmv hev
      (fun n => by simpa using (hp₀ n).2.2.2.1)
    have hhi := bellman_vague_limit_le eta₀
      (ENNReal.ofReal R • mu₀ ·) etaInf (ENNReal.ofReal R • muInf)
      (fun n => ((hp₀ n).1.smul _ ENNReal.ofReal_ne_top).1)
      heInf (hmInf.smul _ ENNReal.ofReal_ne_top) hev (hmv.smul _) (fun n => (hp₀ n).2.2.2.2.1)
    have hstat := bellman_vague_limit_stationary mu₀ eta₀ muInf etaInf
      (fun n => (hp₀ n).2.2.2.2.2.1) hmv hev
    have hdm := bellman_vague_limit_degree beta₀ 3 mu₀ muInf (hbeta.comp hk.tendsto_atTop)
      (fun n => (hp₀ n).2.2.2.2.2.2.1) hmInf hmv
    refine ⟨⟨hmInf, heInf, Or.inl ?_, by
      simpa using hlo, hhi, hstat, hdm,
        (bellman_vague_limit_degree beta₀ 3 eta₀ etaInf (hbeta.comp hk.tendsto_atTop)
          (fun n => (hp₀ n).2.2.2.2.2.2.2) heInf hev)⟩, hn⟩
    intro hz
    rw [hz, integral_zero_measure] at hn
    norm_num at hn
  exact (lt_irrefl (3 : ℝ)) (admissible_degree_lt_three R hR 3
    ((mem_bellmanAdmissibleDegrees_iff R 3).mpr ⟨muInf, etaInf, hlim.1⟩))

/-- The normalized homogeneous adjoint exponent lies in the source's half-open interval. -/
theorem bellmanAdjointExponent_range R hR :
    2 ≤ bellmanAdjointExponent R hR ∧ bellmanAdjointExponent R hR < 3 :=
  ⟨bellmanAdjointExponent_two_le R hR, bellmanAdjointExponent_lt_three R hR⟩

/-! # The permitted barrier interval and the occupation exponent arithmetic -/

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Separation of a continuous image subspace from the open positive cone -/

open Set
namespace HypoellipticAleksandrov.KineticAleksandrov

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The strictly positive cone in the uniform continuous-function space. -/
def bellmanPositiveCone : Set C(X, ℝ) := {f | ∀ x, 0 < f x}

/-- Strict positivity is open in the uniform topology on a compact domain. -/
theorem bellmanPositiveCone_isOpen : IsOpen (bellmanPositiveCone (X := X)) := by
  simpa [bellmanPositiveCone] using
    ContinuousMap.isOpen_setOfPred_mapsTo (X := X) (Y := ℝ) isCompact_univ isOpen_Ioi

omit [CompactSpace X] in
/-- The strictly positive cone is convex. -/
theorem bellmanPositiveCone_convex : Convex ℝ (bellmanPositiveCone (X := X)) := by
  intro f hf g hg a b ha hb hab x
  change 0 < a * f x + b * g x
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb' : b = 1 := by linarith only [hab]
    simpa only [zero_mul, zero_add, hb', one_mul] using hg x
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hf x)) (mul_nonneg hb (hg x).le)

end HypoellipticAleksandrov.KineticAleksandrov

/-! # Riesz representation of the normalized positive separator -/

open Set MeasureTheory
open scoped CompactlySupported
namespace HypoellipticAleksandrov.KineticAleksandrov

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

/-- A continuous subspace avoiding strict positivity has an annihilating probability. -/
theorem exists_bellman_subspace_probability (S : Submodule ℝ C(X, ℝ))
    (hno : Disjoint (bellmanPositiveCone) (S : Set C(X, ℝ))) :
    ∃ mu : Measure X, IsProbabilityMeasure mu ∧
      ∀ f ∈ S, ∫ x, f x ∂mu = 0 := by
  obtain ⟨L, h1, hpos, hS⟩ :
    ∃ L : C(X, ℝ) →L[ℝ] ℝ,
    L 1 = 1 ∧ (∀ f, (∀ x, 0 ≤ f x) → 0 ≤ L f) ∧
    ∀ f ∈ S, L f = 0 := by
    obtain ⟨l, u, hl, hu⟩ := geometric_hahn_banach_open bellmanPositiveCone_convex
      bellmanPositiveCone_isOpen S.topologicalClosure.convex (hno.closure_right bellmanPositiveCone_isOpen)
    have hu0 := by simpa using hu 0 S.topologicalClosure.zero_mem
    have hz : ∀ f ∈ S.topologicalClosure, l f = 0 := by
      intro f hf
      by_contra hn
      have hc := hu (((u - 1) / l f) • f) (S.topologicalClosure.smul_mem _ hf)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hc
      linarith only [hc]
    let g := -l
    have hgp : ∀ f ∈ bellmanPositiveCone, 0 < g f := by
      intro f hf
      change 0 < -l f
      linarith only [hl f hf, hu0]
    have hg1 := hgp 1 (fun _ => zero_lt_one)
    have hgn : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ g f := by
      intro f hf
      by_contra hn
      have hneg := lt_of_not_ge hn
      let c := (g 1 + 1) / (-g f)
      have h := hgp (1 + c • f) (by
        intro x
        exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg
          (div_pos (by positivity) (neg_pos.mpr hneg)).le (hf x)))
      rw [map_add, map_smul, smul_eq_mul] at h
      have he : c * g f = -(g 1 + 1) := by
        dsimp [c]
        field_simp [hneg.ne]
      linarith
    refine ⟨(g 1)⁻¹ • g, ?_, ?_, ?_⟩
    · simp [smul_apply, smul_eq_mul, inv_mul_cancel₀ hg1.ne']
    · intro f hf
      exact mul_nonneg (inv_nonneg.mpr hg1.le) (hgn f hf)
    · intro f hf
      simp [smul_apply, smul_eq_mul, g, neg_apply, hz f (S.le_topologicalClosure hf), neg_zero,
        mul_zero]
  obtain ⟨mu, hmu, ht⟩ : ∃ mu : Measure X, IsProbabilityMeasure mu ∧ ∀ f, ∫ x, f x ∂mu = L f := by
    let ell : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
      { toFun := fun f => L f.toContinuousMap
        map_add' := fun f g => map_add L _ _
        map_smul' := fun c f => map_smul L _ _
        monotone' := fun f g hfg => by
          have hp := hpos (g.toContinuousMap - f.toContinuousMap)
            (fun x => sub_nonneg.mpr (hfg x))
          rw [map_sub] at hp
          exact sub_nonneg.mp hp }
    have ht f := RealRMK.integral_rieszMeasure ell ⟨f, HasCompactSupport.of_compactSpace f⟩
    refine ⟨(RealRMK.rieszMeasure ell), isProbabilityMeasure_iff_real.mpr ?_, ht⟩
    simpa using (ht 1).trans h1
  grind

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open Set MeasureTheory

/-! # The source probability separation alternative for C² homogeneous images -/

open Filter Topology

/-! # Operator homogeneity for propagating the positive sphere bound -/

/-- Equality on a neighborhood identifies the complete Bellman expression. -/
theorem bellman_operator_germ_eq {phi psi} {q}
    (h : phi =ᶠ[𝓝 q] psi) b : bellmanOperator b phi q = bellmanOperator b psi q := by
  have hv : bellmanDv phi =ᶠ[𝓝 q] bellmanDv psi :=
    (h.fderiv (𝕜 := ℝ)).mono (fun x hx => congrArg (· (0, 1)) hx)
  unfold bellmanOperator bellmanDx bellmanDvv
  rw [h.fderiv_eq, hv.fderiv_eq]

/-- Constant multiplication scales the complete Bellman expression. -/
theorem bellman_operator_mul c b phi q :
    bellmanOperator b (fun z => c * phi z) q = c * bellmanOperator b phi q := by
  change bellmanOperator b (c • phi) q = _
  rw [bellmanOperator, bellmanDx, fderiv_const_smul_field, bellmanDvv_smul]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul, bellmanOperator, bellmanDx]
  ring

/-! # Compact minimum of the positive Bellman image and its global homogeneous bound -/

/-- Normalizing a punctured point by its literal gauge puts it on the source sphere. -/
def bellmanSpherePoint (q : ℝ × ℝ) (hq : q ∈ bellmanPuncturedSet) : BellmanSphere :=
  ⟨bellmanPlaneDilation (bellmanGauge q)⁻¹ q, by
    rw [bellmanGauge_dilation _ (inv_pos.mpr (bellmanGauge_pos q hq)),
      inv_mul_cancel₀ (bellmanGauge_pos q hq).ne']⟩

/-- Dilating the normalized sphere point by its gauge recovers the original point. -/
theorem bellmanSpherePoint_reconstruct q hq :
    bellmanPlaneDilation (bellmanGauge q) (bellmanSpherePoint q hq).val = q := by
  rw [bellmanSpherePoint, bellmanPlaneDilation_comp,
    mul_inv_cancel₀ (bellmanGauge_pos q hq).ne']
  simp [bellmanPlaneDilation]

/-! # The annihilating probability would produce an adjoint degree above the supremum -/

/-! # The universal homogeneous Bellman barrier with the source adjoint exponent -/

/-- One homogeneous barrier and constant work for all punctured points and coefficients. -/
theorem exists_bellman_barrier lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    2 ≤ bellmanAdjointExponent (Lam / lam)
      (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam) ∧
    bellmanAdjointExponent (Lam / lam)
      (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam) < 3 ∧
    ∀ alpha, bellmanAdjointExponent (Lam / lam)
      (by apply (le_div_iff₀ hlam).2; simpa only [one_mul] using hLam) - 2 < alpha →
      alpha < 1 → ∃ phi, ∃ c,
        IsBellmanHomogeneous alpha phi ∧ 0 < c ∧
          ∀ q ∈ bellmanPuncturedSet, ∀ b ∈ Icc lam Lam,
            c * bellmanGauge q ^ (alpha - 2) ≤ bellmanOperator b phi q := by
  obtain ⟨hlo, hhi⟩ := bellmanAdjointExponent_range (Lam / lam) (by
    apply (le_div_iff₀ hlam).2
    simpa using hLam)
  refine ⟨hlo, hhi, ?_⟩
  intro alpha ha ha1
  obtain ⟨phi, hhom, hpos⟩ :
    ∃ phi, IsBellmanHomogeneous alpha phi ∧
    ∀ z : BellmanSphere, ∀ b : BellmanCoefficient lam Lam,
      0 < bellmanOperator b.val phi z.val := by
    have ht := bellmanAdjointExponent_two_le (Lam / lam)
      (by grind)
    have hgap : bellmanAdjointExponent (Lam / lam) (by grind) < 2 + alpha := by linarith
    by_contra hno
    obtain ⟨pi, hpi, ht⟩ := exists_bellman_subspace_probability
      (bellmanImageSpace alpha lam Lam) (by
        refine disjoint_left.mpr ?_
        intro f hf hS
        obtain ⟨phi, hphi, he⟩ := (mem_bellmanImageSpace_iff alpha lam Lam f).mp hS
        apply hno
        refine ⟨phi, hphi, ?_⟩
        intro z b
        have h := hf (z, b)
        rw [← he] at h
        exact h)
    let := hpi
    have hd : 2 + alpha ∈ bellmanDegrees lam Lam := ⟨radialMu alpha pi, radialEta alpha pi,
      radial_bellman_pair_stationary lam Lam alpha hlam hLam (by linarith) ha1 pi (by
        intro phi hphi
        exact ht (bellmanImage lam Lam phi hphi)
          ((mem_bellmanImageSpace_iff alpha lam Lam _).mpr ⟨phi, hphi, rfl⟩))⟩
    have bellman_degrees_normalize : bellmanDegrees lam Lam = bellmanAdmissibleDegrees (Lam / lam) := by
      ext β
      rw [mem_bellmanAdmissibleDegrees_iff]
      constructor
      · rintro ⟨μ, η, hp⟩
        refine ⟨Measure.map (bellmanPositionHomeomorph lam hlam) μ,
          ENNReal.ofReal lam⁻¹ • Measure.map (bellmanPositionHomeomorph lam hlam) η, ?_⟩
        simpa only [div_self hlam.ne'] using hp.rescale_position lam hlam
      · rintro ⟨μ, η, hp⟩
        refine ⟨Measure.map (bellmanPositionHomeomorph lam⁻¹ (inv_pos.mpr hlam)) μ,
          ENNReal.ofReal (lam⁻¹)⁻¹ •
            Measure.map (bellmanPositionHomeomorph lam⁻¹ (inv_pos.mpr hlam)) η, ?_⟩
        have hlow : 1 / lam⁻¹ = lam := by simp
        have hhigh : Lam / lam / lam⁻¹ = Lam := by
          simp [div_inv_eq_mul, hlam.ne']
        simpa [hlow, hhigh] using hp.rescale_position lam⁻¹ (inv_pos.mpr hlam)
    rw [bellman_degrees_normalize] at hd
    exact (not_le_of_gt hgap) ((bellmanAdjointExponent_characterization (Lam / lam)
      (by grind)).1.1 hd)
  let : Nonempty (BellmanCoefficient lam Lam) := ⟨⟨lam, le_rfl, hLam⟩⟩
  obtain ⟨w0, _, hmin⟩ := isCompact_univ.exists_isMinOn
      univ_nonempty (hhom.image_continuous (lam := lam) (Lam := Lam)).continuousOn
  let c := bellmanOperator w0.2.val phi w0.1.val
  have hc := hpos w0.1 w0.2
  refine ⟨phi, c, hhom, hc, ?_⟩
  intro q hq b hb
  let z := bellmanSpherePoint q hq
  have hs := by
    let r := bellmanGauge q
    have hr := bellmanGauge_pos q hq
    have he : (fun z => phi (bellmanPlaneDilation r z)) =ᶠ[𝓝 z.val]
        fun z => r ^ alpha * phi z := by
      filter_upwards [bellmanPuncturedSet_isOpen.mem_nhds z.ne_zero] with z hz
      exact hhom.2 r hr z hz
    have hj : r ^ 2 * bellmanOperator b phi (bellmanPlaneDilation r z.val) =
        r ^ alpha * bellmanOperator b phi z.val := by
      rw [← bellmanOperator_comp_dilation r hr phi hhom.1 z.val z.ne_zero b,
        bellman_operator_germ_eq he b, bellman_operator_mul]
    apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
    calc
      r ^ 2 * bellmanOperator b phi (bellmanPlaneDilation r z.val) =
          r ^ alpha * bellmanOperator b phi z.val := hj
      _ = r ^ 2 * (r ^ (alpha - 2) * bellmanOperator b phi z.val) := by
        rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]
        congr 2
        ring
  rw [bellmanSpherePoint_reconstruct] at hs
  rw [hs, mul_comm]
  exact mul_le_mul_of_nonneg_left (hmin (show (z, ⟨b, hb⟩) ∈ univ from trivial)) (Real.rpow_nonneg (bellmanGauge_nonneg q) _)

end HypoellipticAleksandrov.KineticAleksandrov
