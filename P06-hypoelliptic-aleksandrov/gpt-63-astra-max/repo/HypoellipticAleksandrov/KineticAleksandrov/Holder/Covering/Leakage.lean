module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.LeakageGeometry
import Mathlib.Topology.Order.IntermediateValue

/-! # Exact product-box volumes and quantitative shell estimates -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering

open Set MeasureTheory

/-- Exact volume of a product box in the coordinate measure. -/
theorem volume_roundBox d a b {R} (hR : 0 < R) :
    volume (roundBox d a b R) = ENNReal.ofReal (b-a)*ENNReal.ofReal (R^d)*
      volume (unitCylinder d) := by
  let s := Ioo a b ×ˢ (PDE.euclideanBall (0 : PDE.Vec d) R ×ˢ
    PDE.euclideanBall (0 : PDE.Vec d) 1)
  have heq : roundBox d a b R = KineticPoint.equivProd d ⁻¹' s := by
    ext X
    simp only [roundBox, s, mem_preimage, mem_prod, mem_Ioo, mem_ofPred_eq,
      KineticPoint.equivProd, Equiv.coe_fn_mk, and_assoc]
  have hunit : volume (unitCylinder d) =
      volume (PDE.euclideanBall (0 : PDE.Vec d) 1)*
        volume (PDE.euclideanBall (0 : PDE.Vec d) 1) := by
    rw [unitCylinder, volume_cylinder_product _ zero_lt_one]
    simp
  rw [heq, (KineticPoint.measurePreserving_equivProd d).measure_preimage (measurableSet_Ioo.prod
    ((PDE.measurableSet_euclideanBall _ _).prod (PDE.measurableSet_euclideanBall _ _))).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, PDE.volume_euclideanBall_eq_unit_mul_of_pos _ hR, hunit]
  ring

/-- Finite volume of every positive-radius product box. -/
theorem volume_roundBox_ne_top d a b {R} (hR : 0 < R) :
    volume (roundBox d a b R) ≠ ⊤ := by
  rw [volume_roundBox d a b hR]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (volume_cylinder_pos_ne_top _ zero_lt_one).2

/-- Real volume formula for a nonempty round product box. -/
theorem volume_roundBox_toReal d {a b R} (hab : a ≤ b) (hR : 0 < R) :
    (volume (roundBox d a b R)).toReal = (b-a)*R^d*(volume (unitCylinder d)).toReal := by
  rw [volume_roundBox d a b hR, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal (by positivity)]

/-- Convex chord bound for the particular polynomial controlling spatial leakage. -/
theorem one_add_four_mul_pow_le d {h} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    (1+4*h)^d ≤ 1+((5 : ℝ)^d-1)*h := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ]
    have hpow : 1 ≤ (5 : ℝ)^d := one_le_pow₀ (by norm_num)
    have hs : h^2 ≤ h := by nlinarith
    nlinarith

/-- Bernoulli's lower bound for the inner spatial radius. -/
theorem one_sub_pow_lower (d : ℕ) {z} (_hz : 0 ≤ z) (hz1 : z ≤ 1) :
    1-(d : ℝ)*z ≤ (1-z)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg d) (sq_nonneg z)]

/-- Finite-volume subtraction for a null-measurable subset. -/
theorem volume_sdiff_toReal_of_subset {d} {A B : Set (KineticPoint d)}
    (hB : NullMeasurableSet B volume) (hBA : B ⊆ A) (hA : volume A ≠ ⊤) :
    (volume (A \ B)).toReal = (volume A).toReal-(volume B).toReal := by
  have hs := congrArg ENNReal.toReal (measure_inter_add_sdiff₀ A hB)
  rw [inter_eq_right.mpr hBA, ENNReal.toReal_add (ne_top_of_le_ne_top hA (measure_mono hBA)) (ne_top_of_le_ne_top hA (measure_mono sdiff_subset))] at hs
  linarith

section
variable (d : ℕ)

/-- The spatial core whose complement is charged in the critical-cylinder proof. -/
def spatialCore (R : ℝ) : Set (KineticPoint d) := roundBox d (-1) 0 (1-2*R^2)

section
variable {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1/4)
include hR hRsmall

/-- The spatial core is contained in the unit cylinder for small positive cutoff. -/
theorem spatialCore_subset_unit :
    spatialCore d R ⊆ unitCylinder d := by
  intro X hX
  apply (mem_unitCylinder_iff X).mpr
  refine ⟨hX.1, hX.2.1, ?_, ?_⟩
  · simpa [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt, sub_zero]
      using hX.2.2.2
  · have hp := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (by nlinarith)).mp hX.2.2.1
    rw [sub_zero] at hp
    nlinarith [sq_nonneg R]

end

section
variable {h : ℝ} (h0 : 0 < h)
include h0

/-- Q is contained in the positive-height leakage envelope. -/
theorem unit_subset_leakage_envelope :
    unitCylinder d ⊆ roundBox d (-1) h (1+4*h) := by
  intro X hX
  obtain ⟨htlo, hthi, hv, hx⟩ := (mem_unitCylinder_iff X).mp hX
  refine ⟨htlo, hthi.trans h0, ?_, ?_⟩
  · rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity), sub_zero]
    linarith
  · rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt zero_lt_one, sub_zero]
    exact hv

/-- Linear volume bound for the portion of the leakage envelope outside Q. -/
theorem leakage_shell_volume (h1 : h ≤ 1) :
    (volume (roundBox d (-1) h (1+4*h) \ unitCylinder d)).toReal ≤
      2*5^d*(volume (unitCylinder d)).toReal*h := by
  have hQ : NullMeasurableSet (unitCylinder d) volume :=
    (isOpen_cylinder _ _).measurableSet.nullMeasurableSet
  rw [volume_sdiff_toReal_of_subset hQ
    (unit_subset_leakage_envelope d h0)
    (volume_roundBox_ne_top d (-1) h (by positivity))]
  have hb :
    (volume (roundBox d (-1) h (1+4*h))).toReal ≤
    (volume (unitCylinder d)).toReal+
      2*5^d*(volume (unitCylinder d)).toReal*h := by
    rw [volume_roundBox_toReal d (by linarith) (by positivity)]
    have hpow : 1 ≤ (5 : ℝ)^d := one_le_pow₀ (by norm_num)
    have hs : h^2 ≤ h := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left (one_add_four_mul_pow_le d h0.le h1) (by linarith : 0 ≤ h-(-1))
    have hpoly : (h-(-1))*(1+4*h)^d ≤ 1+2*(5 : ℝ)^d*h := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right hpoly (ENNReal.toReal_nonneg (a := volume (unitCylinder d)))]
  linarith

end

end

/-! # Density transfer to the admissible saturation path -/

/-- Near-full density on a finite superset transfers after accounting for its volume ratio. -/
theorem density_transfer_subset {d} {E A B : Set (KineticPoint d)}
    (hE : NullMeasurableSet E volume) (hAB : A ⊆ B) (hB : volume B ≠ ⊤)
    {eta k} (hk : 0 < k)
    (hvol : (volume B).toReal = k*(volume A).toReal)
    (hdensity : (1-eta/k)*(volume B).toReal ≤ (volume (E ∩ B)).toReal) :
    (1-eta)*(volume A).toReal ≤ (volume (E ∩ A)).toReal := by
  have hA := ne_top_of_le_ne_top hB (measure_mono hAB)
  have hDB : volume (B \ E) ≠ ⊤ := ne_top_of_le_ne_top hB (measure_mono sdiff_subset)
  have ha := congrArg ENNReal.toReal (measure_inter_add_sdiff₀ A hE)
  have hb := congrArg ENNReal.toReal (measure_inter_add_sdiff₀ B hE)
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hA (measure_mono inter_subset_left)) (ne_top_of_le_ne_top hA (measure_mono sdiff_subset)), inter_comm] at ha
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hB (measure_mono inter_subset_left)) hDB, inter_comm] at hb
  have heq : eta/k*(volume B).toReal = eta*(volume A).toReal := by
    rw [hvol]
    field_simp
  nlinarith only [ha, hb, ENNReal.toReal_mono hDB (measure_mono (sdiff_subset_sdiff_left hAB)), hdensity, heq]

open scoped Topology

/-! # Critical cylinders before the prescribed radius cutoff -/

section
variable {d : ℕ}

/-- Intersection volume minus the near-full threshold along the admissible path. -/
def saturationGap (E : Set (KineticPoint d)) (eta : ℝ)
    (X : KineticPoint d) (r : ℝ) : ℝ :=
  (volume (E ∩ backwardCylinder (saturationCenter X r) r)).toReal-
    (1-eta)*(volume (backwardCylinder (saturationCenter X r) r)).toReal

/-- Almost every point away from the spatial shell has an admissible critical cylinder. -/
theorem ae_exists_critical_cylinder {E}
    (hE : NullMeasurableSet E volume) (hbounded : Bornology.IsBounded E)
    (hEQ : E ⊆ unitCylinder d) {eta R} (heta : 0 < eta)
    (hR : 0 < R) (hR1 : R ≤ 1)
    (hcutoff : ∀ P r, 0 < r → backwardCylinder P r ⊆ unitCylinder d →
      (1-eta)*(volume (backwardCylinder P r)).toReal ≤
        (volume (E ∩ backwardCylinder P r)).toReal → r < R) :
    ∀ᵐ X ∂(volume.restrict E), PDE.vecEuclideanNorm X.position < 1-2*R^2 →
      ∃ P r, 0 < r ∧ r < R ∧ X ∈ backwardCylinder P r ∧
        backwardCylinder P r ⊆ unitCylinder d ∧
        (volume (E ∩ backwardCylinder P r)).toReal =
          (1-eta)*(volume (backwardCylinder P r)).toReal := by
  have ae_saturationCylinder_density :
    ∀ᵐ X ∂volume.restrict E, ∀ eta, 0 < eta →
    ∃ r1, 0 < r1 ∧ ∀ r, 0 < r → r < r1 →
      (1-eta)*(volume (backwardCylinder (saturationCenter X r) r)).toReal ≤
        (volume (E ∩ backwardCylinder (saturationCenter X r) r)).toReal := by
    filter_upwards [ae_centeredCylinder_density_all hE hbounded, ae_restrict_mem₀ hE]
      with X hX hXE
    intro eta heta
    let k : ℝ := 2^(4*d+2)
    have hk : 0 < k := by positivity
    obtain ⟨s, hs, hsmall⟩ := hX (eta/k) (div_pos heta hk)
    refine ⟨s/2, half_pos hs, ?_⟩
    intro r hr hrr
    apply density_transfer_subset hE (saturationCylinder_subset_centered (hEQ hXE) hr)
      (volume_cylinder_pos_ne_top (centeredTop X (2*r)) (by positivity)).2 hk
    · unfold centeredCylinder
      rw [volume_cylinder_eq_unit _ (by positivity : 0 < 2*r),
        volume_cylinder_eq_unit _ hr, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ (2*r)^(4*d+2)),
        ENNReal.toReal_ofReal (by positivity : 0 ≤ r^(4*d+2)), mul_pow]
      ring
    · exact hsmall (2*r) (by positivity) (by linarith)
  filter_upwards [ae_saturationCylinder_density, ae_restrict_mem₀ hE]
    with X hd hXE
  intro hx
  obtain ⟨s, hs, hsmall⟩ := hd (eta/2) (half_pos heta)
  let a := min s R/2
  have ha := half_pos (lt_min hs hR)
  have hpos : 0 < saturationGap E eta X a := by
    have hdense := hsmall a ha ((half_lt_self (lt_min hs hR)).trans_le (min_le_left _ _))
    have hvol := ENNReal.toReal_pos
      (volume_cylinder_pos_ne_top (saturationCenter X a) ha).1.ne'
      (volume_cylinder_pos_ne_top (saturationCenter X a) ha).2
    dsimp [saturationGap]
    nlinarith
  have hneg : saturationGap E eta X R < 0 := by
    by_contra hn
    exact (lt_irrefl R) (hcutoff (saturationCenter X R) R hR
      (saturationCylinder_subset_unit (hEQ hXE) hR le_rfl hR1 hx) (by
        dsimp [saturationGap] at hn
        linarith))
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc'
    ((half_lt_self (lt_min hs hR)).trans_le (min_le_right _ _)).le (by
    intro r hr
    exact (show ContinuousAt (saturationGap E eta X) r from by
        refine (continuousAt_cylinder_inter_volume (saturationCenter X)
          (by
            apply KineticPoint.continuous_mk <;> fun_prop) (volume_bounded_ne_top hbounded) (ha.trans_le hr.1)).sub (continuousAt_const.mul ?_)
        have heq : (fun s => (volume (backwardCylinder (saturationCenter X s) s)).toReal)
            =ᶠ[𝓝 r] (·^(4*d+2)*(volume (unitCylinder d)).toReal) := by
          filter_upwards [eventually_gt_nhds (ha.trans_le hr.1)] with s hs
          rw [volume_cylinder_eq_unit _ hs, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by positivity)]
          rfl
        apply ContinuousAt.congr_of_eventuallyEq ?_ heq
        fun_prop).continuousWithinAt) ⟨hneg.le, hpos.le⟩
  have hrpos := ha.trans_le hr.1
  have hrR := lt_of_le_of_ne hr.2 (by
    intro he
    rw [he] at heq
    linarith)
  refine ⟨saturationCenter X r, r, hrpos, hrR,
    self_mem_saturationCylinder (hEQ hXE) hrpos,
    saturationCylinder_subset_unit (hEQ hXE) hrpos hrR.le hR1 hx, ?_⟩
  dsimp [saturationGap] at heq
  linarith

end

/-! # A strict density deficit in the union of critical cylinders -/

/-- Real-valued form of the strict density reduction inside a finite critical union. -/
theorem cylinder_union_density_reduction
    {d : ℕ} {ι : Type*} (P : ι → KineticPoint d) (r : ι → ℝ) (t : Set ι) (R : ℝ) (hr : ∀ i ∈ t, 0 < r i) (hR : ∀ i ∈ t, r i ≤ R)
    E (hE : NullMeasurableSet E volume)
    (hfinite : volume (⋃ i ∈ t, backwardCylinder (P i) (r i)) ≠ ⊤)
    {eta} (heta : 0 ≤ eta)
    (hdensity : ∀ i ∈ t, (volume (E ∩ backwardCylinder (P i) (r i))).toReal ≤
      (1-eta)*(volume (backwardCylinder (P i) (r i))).toReal) :
    (volume (E ∩ (⋃ i ∈ t, backwardCylinder (P i) (r i)))).toReal ≤
      (1-eta/(8^(4*d+2))) *
        (volume (⋃ i ∈ t, backwardCylinder (P i) (r i))).toReal := by
  let H := ⋃ i ∈ t, backwardCylinder (P i) (r i)
  have hD : volume (H \ E) ≠ ⊤ := ne_top_of_le_ne_top hfinite (measure_mono sdiff_subset)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD)
      (by
        let H := ⋃ i ∈ t, backwardCylinder (P i) (r i)
        apply cylinder_family_weak_type P r t R hr hR (H \ E) (ENNReal.ofReal eta)
        intro i hi
        have heq : (H \ E) ∩ backwardCylinder (P i) (r i) =
            backwardCylinder (P i) (r i) \ E := by
          ext X
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨(subset_iUnion₂_of_subset i hi subset_rfl) h.1, h.2⟩, h.1⟩⟩
        rw [heq]
        exact measure_density_defect hE (volume_cylinder_pos_ne_top (P i) (hr i hi)).2
          heta (hdensity i hi))
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal heta,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (8 : ℝ)^(4*d+2))] at hreal
  have hsum := congrArg ENNReal.toReal (measure_inter_add_sdiff₀ H hE)
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hfinite
    (measure_mono inter_subset_left)) hD, inter_comm] at hsum
  have hdiv : eta*(volume H).toReal/(8 : ℝ)^(4*d+2) ≤ (volume (H \ E)).toReal :=
    (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hreal)
  rw [mul_div_right_comm] at hdiv
  linarith

/-! # The literal family of critical cylinders and its measure reduction -/

section
variable {d : ℕ}

/-- Critical cylinders have exactly the prescribed density and lie inside Q. -/
def criticalParameters (E : Set (KineticPoint d)) (eta : ℝ) :
    Set (KineticPoint d × ℝ) :=
  {z | 0 < z.2 ∧ backwardCylinder z.1 z.2 ⊆ unitCylinder d ∧
    (volume (E ∩ backwardCylinder z.1 z.2)).toReal =
      (1-eta)*(volume (backwardCylinder z.1 z.2)).toReal}

/-- The open union of all critical cylinders. -/
def criticalUnion (E : Set (KineticPoint d)) (eta : ℝ) : Set (KineticPoint d) :=
  ⋃ z ∈ criticalParameters E eta, backwardCylinder z.1 z.2

/-- The critical union is open. -/
theorem isOpen_criticalUnion (E : Set (KineticPoint d)) eta :
    IsOpen (criticalUnion E eta) := isOpen_biUnion fun z _ => isOpen_cylinder z.1 z.2

end

/-! # Delayed critical unions with a linear leakage error -/

/-- The critical union is controlled by F inside Q and a linear small-height leakage error. -/
theorem criticalUnion_delay_bound {d} {E F}
    {eta R} (hR : 0 < R) (hR1 : R ≤ 1) (m : ℕ) (hm : 0 < m)
    (hheight : (m : ℝ)*R^2 ≤ 1)
    (hstack : ∀ P r, 0 < r → backwardCylinder P r ⊆ unitCylinder d →
      (1-eta)*(volume (backwardCylinder P r)).toReal ≤
        (volume (E ∩ backwardCylinder P r)).toReal →
      r < R ∧ forwardStack P r m ⊆ F) :
    (volume (criticalUnion E eta)).toReal ≤
      ((m+1)/m)*((volume (F ∩ unitCylinder d)).toReal+
        2*5^d*(volume (unitCylinder d)).toReal*(m*R^2)) := by
  obtain ⟨T, hT, hTc, hcover⟩ := by
    let : SecondCountableTopology (KineticPoint d) :=
      (KineticPoint.homeomorphProd d).secondCountableTopology
    exact TopologicalSpace.isOpen_biUnion_countable (criticalParameters E eta)
      (fun z => backwardCylinder z.1 z.2) (fun z _ => isOpen_cylinder z.1 z.2)
  let : Countable T := hTc.to_subtype
  let P : T → KineticPoint d := fun z => z.1.1
  let r : T → ℝ := fun z => z.1.2
  have hz (z : T) := hT z.2
  have hs z :=
    hstack (P z) (r z) (hz z).1 (hz z).2.1 (hz z).2.2.symm.le
  let J := ⋃ z : T, openForwardStack (P z) (r z) m
  have hJF : J ⊆ F := by
    intro X hX
    obtain ⟨z, hz⟩ := mem_iUnion.mp hX
    exact (hs z).2 hz.1
  have hJbox : J ⊆ roundBox d (-1) (m*R^2) (1+4*(m : ℝ)*R^2) := by
    intro X hX
    obtain ⟨z, hmem⟩ := mem_iUnion.mp hX
    exact forwardStack_subset_roundBox (hz z).1 (hs z).1 hR1 (hz z).2.1 m hm hmem.1
  have hboxfinite := volume_roundBox_ne_top d (-1) (m*R^2)
    (by positivity : 0 < 1+4*(m : ℝ)*R^2)
  have hFQfinite : volume (F ∩ unitCylinder d) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_cylinder_pos_ne_top _ zero_lt_one).2
      (measure_mono inter_subset_right)
  have hDfinite : volume (roundBox d (-1) (m*R^2)
      (1+4*(m : ℝ)*R^2) \ unitCylinder d) ≠ ⊤ :=
    ne_top_of_le_ne_top hboxfinite (measure_mono sdiff_subset)
  have hH : (⋃ z : T, backwardCylinder (P z) (r z)) = criticalUnion E eta := by
    rw [iUnion_subtype]
    exact hcover
  have hdelay := delayed_union_countable P r (fun z => (hz z).1) m hm
  rw [hH] at hdelay
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hboxfinite (measure_mono hJbox))) hdelay
  have hq : 0 ≤ ((m : ℝ)+1)/m := by positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq] at hreal
  refine hreal.trans (mul_le_mul_of_nonneg_left ?_ hq)
  have hsub : J ⊆ (F ∩ unitCylinder d) ∪
      (roundBox d (-1) (m*R^2) (1+4*(m : ℝ)*R^2) \ unitCylinder d) := by
    grind
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFQfinite, hDfinite⟩)
    ((measure_mono (μ := volume) hsub).trans (measure_union_le _ _))
  rw [ENNReal.toReal_add hFQfinite hDfinite] at hreal
  have hshell : (volume (roundBox d (-1) (m*R^2)
      (1+4*(m : ℝ)*R^2) \ unitCylinder d)).toReal ≤
      2*(5 : ℝ)^d*(volume (unitCylinder d)).toReal*(m*R^2) := by
    simpa [mul_assoc] using leakage_shell_volume d
      (mul_pos (by exact_mod_cast hm) (sq_pos_of_pos hR)) hheight
  linarith

end HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering
