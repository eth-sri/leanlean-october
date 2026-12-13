module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.BoxConcentrationSetting
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Assembly
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.GreenPotentialsRegularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IsLUB

/-! # Literal physical semigroup notation for the return-time argument

The physical state order is `(X,v)`. All kernels are taken from the canonical full-space
evolution, with the existence hypotheses visible in the definitions.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open HypoellipticAleksandrov Parabolic Set MeasureTheory
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-- Embed scalar physical coordinates in the one-dimensional vector carrier. -/
def physicalState (z : Z) : EvolutionAmbientState 1 := (fun _ => z.1, fun _ => z.2)

/-- Return from the vector carrier to scalar physical coordinates. -/
def scalarState (z : EvolutionAmbientState 1) : Z := (z.1 0, z.2 0)

/-- Scalar terminal data on the existing evolution carrier. -/
def scalarTerminalDatum (F : BoundedBorel Z) : BoundedBorel (EvolutionAmbientState 1) :=
  F.pullback scalarState (by unfold scalarState; fun_prop)

/-- The scalar physical spacetime point, with order `(t,X,v)`. -/
def point (t X v : ℝ) : Point := ⟨t, fun _ => X, fun _ => v⟩

section
variable {lam Lam : ℝ}

/-- The full-space terminal measure pushed into physical scalar coordinate order. -/
def Kphysical
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    (t : ℝ) (z : Z) : Measure Z :=
  if ht : 0 ≤ t then
    ((fullSpaceEvolution hlam hLam A).2.master
      (wholeSpaceQuery 0 t ht (physicalState z).2 (physicalState z).1)).map
      (fun x => scalarState x.swap)
  else Measure.dirac z

/-- The literal elapsed-time action of the canonical kernel on scalar physical data. -/
def S
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    (t : ℝ) (F : BoundedBorel Z) (z : Z) : ℝ :=
  fullSpaceAction (fullSpaceEvolution hlam hLam A)
    (scalarTerminalDatum F) (point t z.1 z.2)

end

/-! # Scalar-to-ambient bridge for the full source return-time conclusion -/

/-- Repack the scalar return comparison without changing its constant or data quantifiers. -/
theorem return_time_ambient_of_scalar
    {lam Lam} hlam hLam
    (hReturn : ∃ C, 0 < C ∧ ∀ A F,
      (∀ z, 0 ≤ F z) → ∀ t s X v,
      0 < t → 2 * t ≤ s → s ≤ 3 * t → |v| ≤ Real.sqrt t →
      S hlam hLam A t F (X, v) ≤ C * S hlam hLam A s F (X, v)) :
    ∃ C, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam)
      F, (∀ p, 0 ≤ F p) →
      ∀ (t s : NNReal) (z : Z), 0 < (t : ℝ) →
        2 * t ≤ (s : ℝ) → s ≤ 3 * (t : ℝ) →
        |z.2| ≤ Real.sqrt t →
        let E := fullSpaceEvolution hlam hLam A
        fullSpaceAction E F ⟨t, fun _ => z.1, fun _ => z.2⟩ ≤
          C * fullSpaceAction E F ⟨s, fun _ => z.1, fun _ => z.2⟩ := by
  obtain ⟨C, hC, h⟩ := hReturn
  refine ⟨C, hC, ?_⟩
  intro A F hF t s z ht hs hs1 hv
  let G := F.pullback physicalState (by unfold physicalState; fun_prop)
  have he : scalarTerminalDatum G = F := by
    apply BoundedBorel.ext
    intro w
    change F (fun _ => w.1 0, fun _ => w.2 0) = F w
    have hw : (fun _ => w.1 0, fun _ => w.2 0) = w := by
      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
    rw [hw]
  simpa [S, he, point] using h A G (fun w => hF (physicalState w)) t s z.1 z.2 ht hs hs1 hv

open Filter

/-! # The finite-measure Borel extension in the return-time argument

Smooth compact nonnegative tests suffice to compare finite terminal measures.
-/

/-- Smooth nonnegative terminal-test comparison extends to every bounded Borel datum. -/
theorem return_measure_comparison (μ ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] C (hC : 0 ≤ C)
    (htest : ∀ f, ContDiff ℝ (⊤ : ℕ∞) f →
      HasCompactSupport f → (∀ z, 0 ≤ f z) →
      (∫ z, f z ∂μ) ≤ C * ∫ z, f z ∂ν)
    (F : BoundedBorel (ℝ × ℝ)) (hF : ∀ z, 0 ≤ F z) :
    (∫ z, F z ∂μ) ≤ C * ∫ z, F z ∂ν := by
  let c := ENNReal.ofReal C
  let : IsFiniteMeasure (c • ν) := ⟨ENNReal.mul_lt_top (ENNReal.ofReal_ne_top).lt_top (measure_lt_top ν univ)⟩
  have horder : μ ≤ c • ν := by
    apply measure_le_of_smooth_integral_le isOpen_univ (by simp)
    intro f hs hf _ hfn
    simpa [integral_smul_measure, c, ENNReal.toReal_ofReal hC, smul_eq_mul] using
      htest f hs hf hfn
  simpa [integral_smul_measure, c, ENNReal.toReal_ofReal hC, smul_eq_mul] using
    integral_mono_measure horder (Eventually.of_forall hF)
      (integrable_boundedBorel F (c • ν))

/-! # Finite terminal measures for the canonical physical return-time action -/

/-- Every physical terminal measure, including the harmless negative-time extension, is finite. -/
instance instIsFiniteMeasureKphysical
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (t : ℝ) (z : Z) :
    IsFiniteMeasure (Kphysical hlam hLam A t z) := by
  unfold Kphysical
  split
  · let : IsFiniteMeasure ((fullSpaceEvolution hlam hLam A).2.master
        (wholeSpaceQuery 0 t ‹0 ≤ t› (physicalState z).2 (physicalState z).1)) :=
      ⟨((fullSpaceEvolution hlam hLam A).2.mass_le_one _).trans_lt
        ENNReal.one_lt_top⟩
    infer_instance
  · infer_instance

section
variable {lam Lam : ℝ}

/-- The action is exactly the integral against the physical terminal measure. -/
theorem S_eq_integral hlam hLam
    (A : SmoothAutonomous lam Lam) t (ht : 0 ≤ t)
    F z :
    S hlam hLam A t F z = ∫ w, F w ∂Kphysical hlam hLam A t z := by
  unfold S Kphysical
  rw [fullSpaceAction_eq_zeroTime A _ (fullSpaceEvolution_spec hlam hLam A)
    _ _ ht, dite_eq_left ht,
    integral_map_of_stronglyMeasurable (by unfold scalarState; fun_prop)
      F.measurable.stronglyMeasurable]
  rfl

/-- The physical terminal kernel has total mass one at nonnegative elapsed times. -/
theorem Kphysical_mass_one hlam hLam
    (A : SmoothAutonomous lam Lam) t (ht : 0 ≤ t) z :
    Kphysical hlam hLam A t z univ = 1 := by
  unfold Kphysical
  rw [dite_eq_left ht, Measure.map_apply (by unfold scalarState; fun_prop)
    MeasurableSet.univ, preimage_univ]
  exact fullspace_mass_one hlam A _ (fullSpaceEvolution_spec hlam hLam A) _

/-- A smooth-test comparison for the actual semigroup extends to bounded Borel data. -/
theorem return_time_borel_of_smooth_tests hlam hLam
    C (hC : 0 ≤ C) (A : SmoothAutonomous lam Lam)
    t s (ht : 0 ≤ t) (hs : 0 ≤ s) z
    (htest : ∀ F : BoundedBorel Z, (∀ w, 0 ≤ F w) →
      ContDiff ℝ (⊤ : ℕ∞) F →
      S hlam hLam A t F z ≤ C * S hlam hLam A s F z)
    F (hF : ∀ w, 0 ≤ F w) :
    S hlam hLam A t F z ≤ C * S hlam hLam A s F z := by
  rw [S_eq_integral hlam hLam A t ht,
    S_eq_integral hlam hLam A s hs]
  apply return_measure_comparison _ _ C hC ?_ F hF
  intro f hf hfc hfn
  obtain ⟨B, hB⟩ := hf.continuous.bounded_above_of_compact_support hfc
  simpa [S_eq_integral hlam hLam A t ht, S_eq_integral hlam hLam A s hs] using htest ⟨f, hf.continuous.measurable, max B 0,
      le_max_right _ _, fun w =>
        (show |f w| ≤ B by exact hB w).trans (le_max_left _ _)⟩ hfn hf

end

open Holder

/-! # Concrete nested open boxes in the return-time proof -/

/-- Small nested open boxes around `(1,0,v)`, with physical Euclidean coordinate radii. -/
def returnBox (v R : ℝ) : Set Point :=
  {p | |p.time - 1| < R / 64 ∧ PDE.vecEuclideanNorm p.position < R / 64 ∧
    PDE.vecEuclideanNorm (p.velocity - fun _ => v) < R / 64}

/-- The centre lies in every positive-radius return box. -/
theorem returnBox_center v R (hR : 0 < R) : point 1 0 v ∈ returnBox v R := by
  simp only [returnBox, point, mem_ofPred_eq, sub_self, abs_zero, HypoellipticAleksandrov.KineticAleksandrov.vecEuclideanNorm_vec_one,
    Pi.sub_apply]
  exact ⟨by positivity, by positivity, by positivity⟩

/-- Coordinate bounds for every point in the closure of a source backward cylinder. -/
theorem returnCylinder_bounds (z p : Point) r (hr : 0 < r)
    (hp : p ∈ closure (backwardCylinder z r)) :
    |p.time - z.time| ≤ r ^ 2 ∧
      PDE.vecEuclideanNorm (p.velocity - z.velocity) ≤ r ∧
      PDE.vecEuclideanNorm (relativePosition z p) ≤ r ^ 3 := by
  apply closure_minimal ?_ (by
    apply (isClosed_le (continuous_time.sub continuous_const).abs continuous_const).inter
    apply (isClosed_le
      (PDE.continuous_vecEuclideanNorm.comp (continuous_velocity.sub continuous_const))
      continuous_const).inter
    exact isClosed_le
      (PDE.continuous_vecEuclideanNorm.comp
        ((continuous_position.sub continuous_const).sub
          ((continuous_time.sub continuous_const).smul continuous_const)))
      continuous_const) hp
  intro q hq
  refine ⟨abs_le.mpr ⟨by linarith [hq.1], by nlinarith [hq.2.1, sq_nonneg r]⟩,
    ((PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hq.2.2.1).le, ?_⟩
  simpa using
    ((PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3)).mp hq.2.2.2).le

/-- Every return box used in the iteration lies in the reference region. -/
theorem returnBox_subset_reference v R (hv : |v| ≤ 1) (hR : R ≤ 1) :
    returnBox v R ⊆ returnReferenceRegion := by
  intro p hp
  have ht := abs_lt.mp hp.1
  have hvel := PDE.vecEuclideanNorm_add_le (p.velocity - fun _ => v) (fun _ => v)
  rw [sub_add_cancel, HypoellipticAleksandrov.KineticAleksandrov.vecEuclideanNorm_vec_one (fun _ => v)] at hvel
  exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
    by linarith [hp.2.1], by linarith [hp.2.2]⟩

/-- A radius proportional to the box gap leaves room for all surrounding cylinders. -/
theorem returnBox_cylinder_subset v a b (hv : |v| ≤ 1)
    (ha : 1 / 2 ≤ a) (hab : a < b) (hb : b ≤ 1)
    z (hz : z ∈ returnBox v a) :
    closure (backwardCylinder z (2 * ((b - a) / 4096))) ⊆ returnBox v b := by
  let r := 2 * ((b - a) / 4096)
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  have hrsq : r ^ 2 ≤ r := by nlinarith
  have hrcube : r ^ 3 ≤ r := by nlinarith
  intro p hp
  obtain ⟨ht, hvp, hxp⟩ := returnCylinder_bounds z p r hr hp
  have htime := abs_add_le (p.time - z.time) (z.time - 1)
  have hve := PDE.vecEuclideanNorm_add_le (p.velocity - z.velocity)
    (z.velocity - fun _ => v)
  have hxe := PDE.vecEuclideanNorm_add_le (relativePosition z p)
    (z.position + (p.time - z.time) • z.velocity)
  have hxe' := PDE.vecEuclideanNorm_add_le z.position ((p.time - z.time) • z.velocity)
  rw [PDE.vecEuclideanNorm_smul] at hxe'
  have hmul := mul_le_mul ht ((returnBox_subset_reference v a hv (by linarith)) hz).2.2 (PDE.vecEuclideanNorm_nonneg _) (sq_nonneg r)
  have hpos : relativePosition z p +
      (z.position + (p.time - z.time) • z.velocity) = p.position := by
    unfold relativePosition
    module
  rw [hpos] at hxe
  have hvs : p.velocity - z.velocity + (z.velocity - fun _ => v) =
      p.velocity - fun _ => v := by abel
  rw [hvs] at hve
  have hts : p.time - z.time + (z.time - 1) = p.time - 1 := by ring
  rw [hts] at htime
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [r] at * <;>
    linarith [hz.1, hz.2.1, hz.2.2]

/-! # Quasi-distance bounds for the positive return neighbourhood -/

/-- A cylinder of radius `ell` has quasi-distance at most four times its radius from its top. -/
theorem returnCylinder_distance (z p : Point) ell (hell : 0 < ell)
    (hp : p ∈ closure (backwardCylinder z ell)) : quasiDistance z p ≤ 4 * ell := by
  obtain ⟨ht, hv, hx⟩ := returnCylinder_bounds z p ell hell hp
  have hinv : relativePosition p z = -relativePosition z p +
      (p.time - z.time) • (p.velocity - z.velocity) := by
    unfold relativePosition
    module
  have hxi := PDE.vecEuclideanNorm_add_le (-relativePosition z p)
    ((p.time - z.time) • (p.velocity - z.velocity))
  rw [PDE.vecEuclideanNorm_neg, PDE.vecEuclideanNorm_smul, ← hinv] at hxi
  have hmul := mul_le_mul ht hv (PDE.vecEuclideanNorm_nonneg _) (sq_nonneg ell)
  have hmax : max (PDE.vecEuclideanNorm (relativePosition z p))
      (PDE.vecEuclideanNorm (relativePosition p z)) ≤ (2 * ell) ^ 3 := by
    apply max_le <;> nlinarith [pow_pos hell 3]
  have hroot := Real.rpow_le_rpow (le_max_of_le_left (PDE.vecEuclideanNorm_nonneg _)) hmax (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hcube : ((2 * ell) ^ 3) ^ (1 / 3 : ℝ) = 2 * ell := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * ell)]
    norm_num
  rw [hcube] at hroot
  unfold quasiDistance
  rw [PDE.vecEuclideanNorm_sub_comm]
  refine (add_le_add (add_le_add ?_ hv) hroot).trans_eq (by ring)
  rw [abs_sub_comm]
  exact (Real.sqrt_le_iff).mpr ⟨hell.le, ht⟩

/-! # The local Holder modulus relative to the larger return-box supremum -/

/-- The concrete return boxes increase with their radius parameter. -/
theorem returnBox_mono v {a b} (hab : a ≤ b) :
    returnBox v a ⊆ returnBox v b :=
      fun p hp => ⟨hp.1.trans_le (by linarith), hp.2.1.trans_le (by linarith),
        hp.2.2.trans_le (by linarith)⟩

/-- The generic Holder theorem gives a modulus measured against the larger supremum. -/
theorem return_holder_modulus lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hp6 : SmoothAutonomousP6Statement lam Lam) :
    ∃ alpha D : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧ 0 < D ∧
      ∀ (A : SmoothAutonomous lam Lam) u,
      IsNonnegativeHomogeneousSolution A u → ∀ a b v,
      1 / 2 ≤ a → a < b → b ≤ 1 → |v| ≤ 1 →
      ∀ (z p : Point) ell, z ∈ returnBox v a →
      0 < ell → ell ≤ (b - a) / 8192 →
      p ∈ closure (backwardCylinder z ell) →
      |u z - u p| ≤ D * sSup (u '' returnBox v b) *
        (ell / ((b - a) / 8192)) ^ alpha := by
  obtain ⟨C_A, _hCA, hadm⟩ := hp6
  obtain ⟨alpha, C, halpha, halpha1, hholder⟩ :=
    kinetic_holder_of_aleksandrov_aux 1 (by omega) lam Lam 6 C_A
      hlam hLam (by norm_num)
  have hCpos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨alpha, (max C 1 * (4 : ℝ) ^ alpha), halpha, halpha1, mul_pos hCpos (by positivity), ?_⟩
  intro A u hu a b v ha hab hb hv z p ell hz hell hellh hp
  let h := (b - a) / 8192
  let mid := (a + b) / 2
  let O := returnBox v b
  let K : Set Point := {z, p}
  let E := holderNeighbourhood h K
  have hh : 0 < h := by positivity
  have hamid : a < mid := by dsimp [mid]; linarith
  have hmidb : mid < b := by dsimp [mid]; linarith
  have hinner : closure (backwardCylinder z (2 * h)) ⊆ returnBox v mid := by
    have he : 2 * h = 2 * ((mid - a) / 4096) := by ring
    rw [he]
    exact returnBox_cylinder_subset v a mid hv ha hamid (by linarith) z hz
  have hpmid := hinner
    (closure_mono (backwardCylinder_radius_mono z hell (by dsimp [h]; linarith)) hp)
  have hKmid : K ⊆ returnBox v mid := by
    intro q hq
    rcases hq with hq | hq <;> subst q
    · exact returnBox_mono v hamid.le hz
    · exact hpmid
  have hQ : ∀ q ∈ K, closure (backwardCylinder q (2 * h)) ⊆ O := by
    intro q hq
    have he : 2 * h = 2 * ((b - mid) / 4096) := by ring
    rw [he]
    exact returnBox_cylinder_subset v mid b hv (by linarith)
      hmidb hb q (hKmid hq)
  have hOpos : O ⊆ {q | 0 < q.time} := by
    intro q hq
    change 0 < q.time
    linarith [(returnBox_subset_reference v b hv hb hq).1.1]
  have hO : IsOpen (returnBox v b) :=
    (isOpen_lt (continuous_time.sub continuous_const).abs continuous_const).inter
      ((isOpen_lt (PDE.continuous_vecEuclideanNorm.comp continuous_position)
        continuous_const).inter (isOpen_lt
          (PDE.continuous_vecEuclideanNorm.comp (continuous_velocity.sub continuous_const))
          continuous_const))
  obtain ⟨M, hM⟩ := hu.1
  have hbounded := fun q hq => hM q (hOpos hq)
  have hEll := autonomous_fullElliptic A
  have hmod := hholder _ hEll.1 hEll.2.1 hEll.2.2.1 hEll.2.2.2 O hO u
    ⟨M, hbounded⟩ (hadm A O hO u (by
      rcases hu.2.2.1 with ⟨hc, ht, hx, hv, hct, hcx, hcv, hcvv⟩
      exact ⟨hc.mono hOpos, fun q hq => ht q (hOpos hq), fun q hq => hx q (hOpos hq),
        fun q hq => hv q (hOpos hq), hct.mono hOpos, hcx.mono hOpos,
        hcv.mono hOpos, hcvv.mono hOpos⟩)
      (MeasureTheory.ae_restrict_of_forall_mem hO.measurableSet (fun q hq => hu.2.2.2 q (hOpos hq)))) K (hKmid.trans (returnBox_mono v hmidb.le)) (isCompact_singleton.insert z) h hh hQ
    z (by simp [K]) p (by simp [K])
  have hEO : E ⊆ O := by
    intro q hq
    simp only [E, holderNeighbourhood, mem_iUnion] at hq
    obtain ⟨w, hw, hq⟩ := hq
    exact hQ w hw (subset_closure hq)
  have hEne : E.Nonempty := by
    obtain ⟨q, hq⟩ := HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.cylinder_nonempty z (by positivity : 0 < 2 * h)
    exact ⟨q, mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨by simp [K], hq⟩⟩⟩
  have habO : BddAbove (u '' O) := ⟨M, by
    rintro _ ⟨q, hq, rfl⟩
    exact (le_abs_self _).trans (hbounded q hq)⟩
  have hosc0 := oscillationOn_nonneg hEne (habO.mono (image_mono hEO)) ⟨0, by
    rintro _ ⟨q, hq, rfl⟩
    exact hu.2.1 q (hOpos (hEO hq))⟩
  have hosc : oscillationOn u E ≤ sSup (u '' O) := by
    have hs :=
      csSup_le (hEne.image u) (fun _ hx => le_csSup habO (image_mono hEO hx))
    have hi := le_csInf (hEne.image u) (by
      rintro _ ⟨q, hq, rfl⟩
      exact hu.2.1 q (hOpos (hEO hq)))
    unfold oscillationOn
    linarith
  have hd0 := quasiDistance_nonneg z p
  have hratio : quasiDistance z p / h ≤ 4 * (ell / h) := (div_le_div_of_nonneg_right
    (returnCylinder_distance z p ell hell hp) hh.le).trans_eq (by ring)
  have hrpow := Real.rpow_le_rpow (div_nonneg hd0 hh.le) hratio halpha.le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (div_nonneg hell.le hh.le)] at hrpow
  exact (hmod.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C 1) hosc0)
    (Real.rpow_nonneg (div_nonneg hd0 hh.le) alpha)).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hosc hCpos.le)
    (Real.rpow_nonneg (div_nonneg hd0 hh.le) alpha)).trans
    (mul_le_mul_of_nonneg_left hrpow (mul_nonneg hCpos.le (hosc0.trans hosc)))))).trans_eq (by ring)

/-! # The quantitative positive-neighbourhood radius from a Holder modulus -/

/-- A numerical radius factor making the Holder error at most half the positive height. -/
def returnHolderRadiusFactor (alpha D : ℝ) : ℝ := (1 / (2 * (D + 1))) ^ (1 / alpha)

/-- The fixed radius factor is positive and at most one. -/
theorem returnHolderRadiusFactor_bounds alpha D (ha : 0 < alpha) (hD : 0 < D) :
    0 < returnHolderRadiusFactor alpha D ∧ returnHolderRadiusFactor alpha D ≤ 1 := by
  have hb : 0 < 1 / (2 * (D + 1)) := by positivity
  refine ⟨Real.rpow_pos_of_pos hb _, Real.rpow_le_one hb.le ?_ (by positivity)⟩
  bound

/-- A value-relative radius makes the absolute modulus smaller than half that value. -/
theorem return_holder_radius alpha D h value M
    (ha : 0 < alpha) (hD : 0 < D) (hh : 0 < h)
    (hvalue : 0 < value) (hM : 0 < M) (hvalueM : value ≤ M) :
    let ell := returnHolderRadiusFactor alpha D * h * (value / M) ^ (1 / alpha)
    0 < ell ∧ ell ≤ h ∧ D * M * (ell / h) ^ alpha ≤ value / 2 := by
  let δ := returnHolderRadiusFactor alpha D
  have hδ := returnHolderRadiusFactor_bounds alpha D ha hD
  have hratio := div_pos hvalue hM
  have hroot : 0 < (value / M) ^ (1 / alpha) := Real.rpow_pos_of_pos hratio _
  have hroot1 : (value / M) ^ (1 / alpha) ≤ 1 :=
    Real.rpow_le_one hratio.le ((div_le_one hM).mpr hvalueM) (by positivity)
  have hδpower : δ ^ alpha = 1 / (2 * (D + 1)) := by
    dsimp [δ, returnHolderRadiusFactor]
    rw [← Real.rpow_mul (by positivity : 0 ≤ 1 / (2 * (D + 1)))]
    rw [one_div_mul_cancel ha.ne', Real.rpow_one]
  have hpower : (δ * h * (value / M) ^ (1 / alpha) / h) ^ alpha =
      1 / (2 * (D + 1)) * (value / M) := by
    have he : δ * h * (value / M) ^ (1 / alpha) / h =
        δ * (value / M) ^ (1 / alpha) := by field_simp
    rw [he, Real.mul_rpow hδ.1.le hroot.le, hδpower,
      ← Real.rpow_mul hratio.le, one_div_mul_cancel ha.ne', Real.rpow_one]
  refine ⟨mul_pos (mul_pos hδ.1 hh) hroot, ?_, ?_⟩
  · have he := mul_le_mul_of_nonneg_right (mul_le_mul hδ.2 hroot1 hroot.le zero_le_one) hh.le
    nlinarith
  · rw [hpower]
    have he : D * M * (1 / (2 * (D + 1)) * (value / M)) =
        D / (2 * (D + 1)) * value := by field_simp
    rw [he]
    have hcoef : D / (2 * (D + 1)) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * (D + 1))).mpr
      linarith
    exact (mul_le_mul_of_nonneg_right hcoef hvalue.le).trans_eq (by ring)

open SectionTwo Evolution TheoremA

/-! # Classicality and positivity of the canonical reflected return-time solution -/

/-- Reflection preserves the smooth autonomous coefficient class. -/
def returnReflectedCoefficient {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) :
    SmoothAutonomous lam Lam :=
  ⟨reflectedAutonomous A.a, reflectedAutonomous_smooth A, reflectedAutonomous_bounds A⟩

/-! # A positive value yields the nonlinear return-patch height estimate -/

open scoped Topology

/-! # The nonlinear return estimate for nested-box suprema -/

/-- Passing to a smaller-box supremum preserves the nonlinear positive-patch estimate. -/
theorem return_holder_patch_solution lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hp6 : SmoothAutonomousP6Statement lam Lam) :
    ∃ alpha beta c₀ : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧ 0 < beta ∧ 0 < c₀ ∧
      ∀ (A : SmoothAutonomous lam Lam) u,
      IsNonnegativeHomogeneousSolution A u → ∀ a b v,
      1 / 2 ≤ a → a < b → b ≤ 1 → |v| ≤ 1 →
      ∀ zStar ∈ returnFutureRegion,
      0 < sSup (u '' returnBox v b) →
      c₀ * (b - a) ^ beta * sSup (u '' returnBox v a) ^ (1 + beta / alpha) *
        sSup (u '' returnBox v b) ^ (-beta / alpha) ≤ u zStar := by
  obtain ⟨alpha, D, ha, ha1, hD, hmod⟩ := return_holder_modulus lam Lam hlam hLam hp6
  obtain ⟨beta, cp, hb, hcp, hpatch⟩ := return_patch_power lam Lam hlam hLam hp6
  let δ := returnHolderRadiusFactor alpha D
  let c₀ := cp * δ ^ beta / 2 / (8192 : ℝ) ^ beta
  have hδ := returnHolderRadiusFactor_bounds alpha D ha hD
  have hδpos := hδ.1
  have hpoint : ∀ (A : SmoothAutonomous lam Lam) u, IsNonnegativeHomogeneousSolution A u → ∀ a b v, 1 / 2 ≤ a → a < b → b ≤ 1 → |v| ≤ 1 → ∀ z zStar, z ∈ returnBox v a → zStar ∈ returnFutureRegion → 0 < sSup (u '' returnBox v b) → c₀ * (b - a) ^ beta * u z ^ (1 + beta / alpha) * sSup (u '' returnBox v b) ^ (-beta / alpha) ≤ u zStar := by
    intro A u hu a b v habase hab hb1 hv z zStar hz hstar hMb
    have hzref := returnBox_subset_reference v a hv (by linarith) hz
    by_cases huz : u z = 0
    · rw [huz, Real.zero_rpow (by positivity : 1 + beta / alpha ≠ 0), mul_zero, zero_mul]
      exact hu.2.1 zStar (by linarith [hstar.1.1])
    have huzpos := lt_of_le_of_ne (hu.2.1 z (by linarith [hzref.1.1])) (Ne.symm huz)
    let M := sSup (u '' returnBox v b)
    let h := (b - a) / 8192
    let ell := δ * h * (u z / M) ^ (1 / alpha)
    have hh : 0 < h := by positivity
    have hOpos : returnBox v b ⊆ {q | 0 < q.time} := by
      intro q hq
      change 0 < q.time
      linarith [(returnBox_subset_reference v b hv hb1 hq).1.1]
    obtain ⟨B, hB⟩ := hu.1
    have hradius := return_holder_radius alpha D h (u z) M ha hD hh huzpos hMb (le_csSup ⟨B, by
      rintro _ ⟨q, hq, rfl⟩
      exact (le_abs_self _).trans (hB q (hOpos hq))⟩
      (mem_image_of_mem u (returnBox_mono v hab.le hz)))
    change 0 < ell ∧ _ at hradius
    have hheight := hpatch A u hu ell (u z / 2) z zStar hradius.1
      (hradius.2.1.trans (by dsimp [h]; linarith)) (by positivity) hzref hstar (by
        intro q hq
        have hdiff := (hmod A u hu a b v habase hab hb1 hv z q ell hz
          hradius.1 hradius.2.1 (subset_closure hq)).trans hradius.2.2
        linarith [(abs_le.mp hdiff).2])
    rw [show cp * (δ * h * (u z / M) ^ (1 / alpha)) ^ beta * (u z / 2) = cp * δ ^ beta / 2 * h ^ beta * u z ^ (1 + beta / alpha) * M ^ (-beta / alpha) from by
        rw [Real.mul_rpow (mul_nonneg hδ.1.le hh.le) (Real.rpow_nonneg (div_nonneg huzpos.le hMb.le) _),
          Real.mul_rpow hδ.1.le hh.le, ← Real.rpow_mul (div_nonneg huzpos.le hMb.le)]
        have he : 1 / alpha * beta = beta / alpha := by ring
        rw [he, Real.div_rpow huzpos.le hMb.le, Real.rpow_add huzpos,
          Real.rpow_one, neg_div, Real.rpow_neg hMb.le]
        ring, Real.div_rpow (by linarith) (by norm_num) beta] at hheight
    convert hheight using 1; ring
  refine ⟨alpha, beta, c₀, ha, ha1, hb, (by positivity), ?_⟩
  intro A u hu a b v habase hab hb1 hv zStar hstar hMb
  obtain ⟨M, hM⟩ := hu.1
  obtain ⟨f, _hmono, hlim, hf⟩ := exists_seq_tendsto_sSup
    ⟨u (point 1 0 v), mem_image_of_mem u (returnBox_center v a (by linarith))⟩ ⟨M, by
    rintro _ ⟨q, hq, rfl⟩
    exact (le_abs_self _).trans (hM q (by linarith [(returnBox_subset_reference v a hv (by linarith) hq).1.1]))⟩
  let g := fun x => c₀ * (b - a) ^ beta * x ^ (1 + beta / alpha) *
    sSup (u '' returnBox v b) ^ (-beta / alpha)
  have hseq : ∀ n, g (f n) ≤ u zStar := by
    intro n
    obtain ⟨z, hz, hzf⟩ := hf n
    rw [← hzf]
    exact hpoint A u hu a b v habase hab hb1 hv z zStar hz hstar hMb
  exact le_of_tendsto ((((Real.continuous_rpow_const (by positivity : 0 ≤ 1 + beta / alpha)).const_mul
    (c₀ * (b - a) ^ beta)).mul_const _).continuousAt.tendsto.comp hlim) (Eventually.of_forall hseq)

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
