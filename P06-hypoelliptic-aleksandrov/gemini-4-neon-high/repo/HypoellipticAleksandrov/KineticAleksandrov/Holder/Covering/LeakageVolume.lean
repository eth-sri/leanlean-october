module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.BoundarySaturationContinuity
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.IntervalDelay
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Group.Prod

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering
open PDE
open scoped Topology
open MeasureTheory Set

section
variable {d : ℕ}

/-- Near-full density on a finite superset transfers after accounting for its volume ratio. -/
theorem density_transfer_subset {E A B : Set (KineticPoint d)}
    (hE : NullMeasurableSet E volume) (hAB : A ⊆ B) (hB : volume B ≠ ⊤)
    {eta k : ℝ} (hk : 0 < k)
    (hvol : (volume B).toReal = k*(volume A).toReal)
    (hdensity : (1-eta/k)*(volume B).toReal ≤ (volume (E ∩ B)).toReal) :
    (1-eta)*(volume A).toReal ≤ (volume (E ∩ A)).toReal := by
  have hA : volume A ≠ ⊤ := ne_top_of_le_ne_top hB (measure_mono hAB)
  have hDA : volume (A \ E) ≠ ⊤ := ne_top_of_le_ne_top hA (measure_mono sdiff_subset)
  have hDB : volume (B \ E) ≠ ⊤ := ne_top_of_le_ne_top hB (measure_mono sdiff_subset)
  have hIA : volume (A ∩ E) ≠ ⊤ := ne_top_of_le_ne_top hA (measure_mono inter_subset_left)
  have hIB : volume (B ∩ E) ≠ ⊤ := ne_top_of_le_ne_top hB (measure_mono inter_subset_left)
  have ha := congrArg ENNReal.toReal (measure_inter_add_sdiff₀ (μ := volume) A hE)
  have hb := congrArg ENNReal.toReal (measure_inter_add_sdiff₀ (μ := volume) B hE)
  rw [ENNReal.toReal_add hIA hDA, inter_comm A E] at ha
  rw [ENNReal.toReal_add hIB hDB, inter_comm B E] at hb
  have hd := ENNReal.toReal_mono hDB (measure_mono (sdiff_subset_sdiff_left hAB))
  have heq : (eta/k)*(volume B).toReal = eta*(volume A).toReal := by
    rw [hvol]
    field_simp
  nlinarith only [ha, hb, hd, hdensity, heq]

/-- Path cylinders have density arbitrarily close to one at almost every point of E in Q. -/
theorem ae_saturationCylinder_density {E : Set (KineticPoint d)}
    (hE : NullMeasurableSet E volume) (hbounded : Bornology.IsBounded E)
    (hEQ : E ⊆ unitCylinder d) :
    ∀ᵐ X ∂(volume.restrict E), ∀ eta : ℝ, 0 < eta →
      ∃ r1 : ℝ, 0 < r1 ∧ ∀ r : ℝ, 0 < r → r < r1 →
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

/-- Intersection volume minus the near-full threshold along the admissible path. -/
def saturationGap (E : Set (KineticPoint d)) (eta : ℝ)
    (X : KineticPoint d) (r : ℝ) : ℝ :=
  (volume (E ∩ backwardCylinder (saturationCenter X r) r)).toReal-
    (1-eta)*(volume (backwardCylinder (saturationCenter X r) r)).toReal

/-- The threshold gap is continuous at every positive radius. -/
theorem continuousAt_saturationGap {E : Set (KineticPoint d)}
    (hE : volume E ≠ ⊤) (eta : ℝ) (X : KineticPoint d) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (saturationGap E eta X) r := by
  have hV : ContinuousAt
      (fun s : ℝ => (volume (backwardCylinder (saturationCenter X s) s)).toReal) r := by
    have heq : (fun s : ℝ => (volume (backwardCylinder (saturationCenter X s) s)).toReal)
        =ᶠ[𝓝 r] (fun s => s^(4*d+2)*(volume (unitCylinder d)).toReal) := by
      filter_upwards [eventually_gt_nhds hr] with s hs
      rw [volume_cylinder_eq_unit _ hs, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      rfl
    apply ContinuousAt.congr_of_eventuallyEq ?_ heq
    fun_prop
  exact (continuousAt_cylinder_inter_volume (saturationCenter X)
    (continuous_saturationCenter X) hE hr).sub (continuousAt_const.mul hV)

/-- Almost every point away from the spatial shell has an admissible critical cylinder. -/
theorem ae_exists_critical_cylinder {E : Set (KineticPoint d)}
    (hE : NullMeasurableSet E volume) (hbounded : Bornology.IsBounded E)
    (hEQ : E ⊆ unitCylinder d) {eta R : ℝ} (heta : 0 < eta)
    (hR : 0 < R) (hR1 : R ≤ 1)
    (hcutoff : ∀ P r, 0 < r → backwardCylinder P r ⊆ unitCylinder d →
      (1-eta)*(volume (backwardCylinder P r)).toReal ≤
        (volume (E ∩ backwardCylinder P r)).toReal → r < R) :
    ∀ᵐ X ∂(volume.restrict E), vecEuclideanNorm X.position < 1-2*R^2 →
      ∃ P r, 0 < r ∧ r < R ∧ X ∈ backwardCylinder P r ∧
        backwardCylinder P r ⊆ unitCylinder d ∧
        (volume (E ∩ backwardCylinder P r)).toReal =
          (1-eta)*(volume (backwardCylinder P r)).toReal := by
  filter_upwards [ae_saturationCylinder_density hE hbounded hEQ, ae_restrict_mem₀ hE]
    with X hd hXE
  intro hx
  obtain ⟨s, hs, hsmall⟩ := hd (eta/2) (half_pos heta)
  let a := min s R/2
  have ha := half_pos (lt_min hs hR)
  have has := (half_lt_self (lt_min hs hR)).trans_le (min_le_left _ _)
  have haR := (half_lt_self (lt_min hs hR)).trans_le (min_le_right _ _)
  have hpos : 0 < saturationGap E eta X a := by
    have hdense := hsmall a ha has
    have hvol := ENNReal.toReal_pos
      (volume_cylinder_pos_ne_top (saturationCenter X a) ha).1.ne'
      (volume_cylinder_pos_ne_top (saturationCenter X a) ha).2
    dsimp [saturationGap]
    nlinarith
  have hneg : saturationGap E eta X R < 0 := by
    by_contra hn
    have hdense : (1-eta)*(volume (backwardCylinder (saturationCenter X R) R)).toReal ≤
        (volume (E ∩ backwardCylinder (saturationCenter X R) R)).toReal := by
      change ¬ _ < 0 at hn
      dsimp [saturationGap] at hn
      linarith
    have h := hcutoff (saturationCenter X R) R hR
      (saturationCylinder_subset_unit (hEQ hXE) hR le_rfl hR1 hx) hdense
    exact (lt_irrefl R) h
  have hc : ContinuousOn (saturationGap E eta X) (Icc a R) := by
    intro r hr
    exact (continuousAt_saturationGap (volume_bounded_ne_top hbounded) eta X
      (ha.trans_le hr.1)).continuousWithinAt
  obtain ⟨r, hr, heq⟩ := intermediate_value_Icc' haR.le hc ⟨hneg.le, hpos.le⟩
  have hrpos := ha.trans_le hr.1
  have hrR : r < R := lt_of_le_of_ne hr.2 (by
    intro he
    rw [he] at heq
    linarith)
  refine ⟨saturationCenter X r, r, hrpos, hrR,
    self_mem_saturationCylinder (hEQ hXE) hrpos,
    saturationCylinder_subset_unit (hEQ hXE) hrpos hrR.le hR1 hx, ?_⟩
  dsimp [saturationGap] at heq
  linarith

/-- Transport coordinates ordered as velocity, transported position, time. -/
def transportChart (z : Vec d × (Vec d × ℝ)) : KineticPoint d :=
  ⟨z.2.2, z.2.1+z.2.2 • z.1, z.1⟩

end

/-- The transport chart is continuous. -/
theorem continuous_transportChart (d : ℕ) : Continuous (@transportChart d) := by
  apply KineticPoint.continuous_mk <;> fun_prop

/-- At fixed velocity, time-dependent position translation preserves product volume. -/
theorem measurePreserving_transport_fiber {d : ℕ} (v : Vec d) :
    MeasurePreserving (fun z : Vec d × ℝ => (z.2, z.1+z.2 • v)) volume volume := by
  have h : MeasurePreserving (fun z : ℝ × Vec d => (z.1, z.2+z.1 • v))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
    refine (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g := fun t x => x+t • v) ?_ ?_
    · exact (continuous_snd.add (continuous_fst.smul continuous_const)).measurable
    · exact Filter.Eventually.of_forall fun t =>
        (measurePreserving_add_right (volume : Measure (Vec d)) (t • v)).map_eq
  simpa only [Measure.volume_eq_prod, Function.comp_def, Prod.swap,
    MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply] using
    h.comp (Measure.measurePreserving_swap (μ := (volume : Measure (Vec d)))
      (ν := (volume : Measure ℝ)))

/-- The full transport chart preserves kinetic volume, with Jacobian one. -/
theorem measurePreserving_transportChart (d : ℕ) :
    MeasurePreserving (@transportChart d) volume volume := by
  have hshear : MeasurePreserving
      (fun z : Vec d × (Vec d × ℝ) => (z.1, z.2.2, z.2.1+z.2.2 • z.1))
      ((volume : Measure (Vec d)).prod volume)
      ((volume : Measure (Vec d)).prod volume) := by
    refine (MeasurePreserving.id (volume : Measure (Vec d))).skew_product
      (g := fun (v : Vec d) (z : Vec d × ℝ) => (z.2, z.1+z.2 • v)) ?_ ?_
    · exact (continuous_snd.snd.prodMk
        (continuous_snd.fst.add (continuous_snd.snd.smul continuous_fst))).measurable
    · exact Filter.Eventually.of_forall fun v => (measurePreserving_transport_fiber v).map_eq
  have hperm : MeasurePreserving
      (fun z : Vec d × (ℝ × Vec d) => (z.2.1, z.2.2, z.1)) volume volume := by
    simpa only [Measure.volume_eq_prod, Function.comp_def, Prod.swap,
    MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply] using
      (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure (Vec d))
        (volume : Measure (Vec d))).comp
        (Measure.measurePreserving_swap (μ := (volume : Measure (Vec d)))
          (ν := (volume : Measure (ℝ × Vec d))))
  have hinv : MeasurePreserving (KineticPoint.equivProd d).symm volume volume :=
    ⟨KineticPoint.measurable_equivProd_symm d, rfl⟩
  change MeasurePreserving
    (fun z : Vec d × (Vec d × ℝ) =>
      KineticPoint.mk z.2.2 (z.2.1+z.2.2 • z.1) z.1) _ _
  simpa only [Measure.volume_eq_prod, Function.comp_def, transportChart,
    KineticPoint.equivProd, Equiv.coe_fn_symm_mk] using hinv.comp (hperm.comp hshear)

section
variable {d : ℕ} (P : KineticPoint d)

/-- Backward transport slices fit in a fixed transported position ball of radius 2r³. -/
theorem cylinder_transport_slice {r : ℝ} (hr : 0 < r)
    (v y : Vec d) (t : ℝ)
    (h : transportChart (v, y, t) ∈ backwardCylinder P r) :
    t ∈ Ioo (P.time-r^2) P.time ∧ v ∈ euclideanBall P.velocity r ∧
      y ∈ euclideanBall (P.position-P.time • v) (2*r^3) := by
  refine ⟨⟨h.1, h.2.1⟩, h.2.2.1, ?_⟩
  have hv := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp h.2.2.1
  have hx := (mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3)).mp h.2.2.2
  rw [sub_zero] at hx
  change vecEuclideanNorm (v-P.velocity) < r at hv
  have htime₁ : P.time-r^2 < t := h.1
  have htime₂ : t < P.time := h.2.1
  have ht : |t-P.time| < r^2 := by
    rw [abs_lt]
    constructor <;> linarith only [htime₁, htime₂]
  have heq : y-(P.position-P.time • v) = relativePosition P (transportChart (v,y,t))-
      (t-P.time) • (v-P.velocity) := by
    ext i
    simp only [relativePosition, transportChart, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < 2*r^3), heq]
  have hn := vecEuclideanNorm_add_le (relativePosition P (transportChart (v,y,t)))
    (-((t-P.time) • (v-P.velocity)))
  rw [vecEuclideanNorm_neg, vecEuclideanNorm_smul] at hn
  rw [sub_eq_add_neg]
  have hm := mul_le_mul ht.le hv.le (vecEuclideanNorm_nonneg _) (sq_nonneg r)
  nlinarith

/-- The delayed transport product is contained in the forward stack. -/
theorem delayed_transport_slice {r : ℝ} (hr : 0 < r)
    (m : ℕ) (v y : Vec d) (t : ℝ)
    (ht : t ∈ Ioo P.time (P.time+(m : ℝ)*r^2))
    (hv : v ∈ euclideanBall P.velocity r)
    (hy : y ∈ euclideanBall (P.position-P.time • v) (2*r^3)) :
    transportChart (v,y,t) ∈ forwardStack P r m := by
  refine ⟨by change 0 < t-P.time; linarith only [ht.1],
    by change t-P.time ≤ (m : ℝ)*r^2; linarith only [ht.2], hv, ?_⟩
  have hvn := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hv
  have hyn := (mem_euclideanBall_iff_vecEuclideanNorm_lt
    (by positivity : 0 < 2*r^3)).mp hy
  have heq : relativePosition P (transportChart (v,y,t)) =
      (y-(P.position-P.time • v))+(t-P.time) • (v-P.velocity) := by
    ext i
    simp only [relativePosition, transportChart, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hrad : 0 < ((m+2 : ℕ) : ℝ)*r^3 := by positivity
  rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hrad, sub_zero, heq]
  have hn := vecEuclideanNorm_add_le (y-(P.position-P.time • v))
    ((t-P.time) • (v-P.velocity))
  rw [vecEuclideanNorm_smul, abs_of_pos (sub_pos.mpr ht.1)] at hn
  have hm := mul_le_mul (by linarith only [ht.2] : t-P.time ≤ (m : ℝ)*r^2)
    hvn.le (vecEuclideanNorm_nonneg _) (by positivity : 0 ≤ (m : ℝ)*r^2)
  push_cast
  nlinarith

/-- Open stack interiors avoid any uncountable union of terminal faces. -/
def openForwardStack (r : ℝ) (m : ℕ) :
    Set (KineticPoint d) :=
  forwardStack P r m ∩ {X | X.time < P.time+(m : ℝ)*r^2}

/-- Open forward stack interiors are open. -/
theorem isOpen_openForwardStack (r : ℝ) (m : ℕ) :
    IsOpen (openForwardStack P r m) := by
  have hx : Continuous (relativePosition P) :=
    (continuous_position.sub continuous_const).sub
      ((continuous_time.sub continuous_const).smul continuous_const)
  have heq : openForwardStack P r m =
      {X | P.time < X.time ∧ X.time < P.time+(m : ℝ)*r^2 ∧
        X.velocity ∈ euclideanBall P.velocity r ∧
        relativePosition P X ∈ euclideanBall 0 (((m+2 : ℕ) : ℝ)*r^3)} := by
    ext X
    change (0 < X.time-P.time ∧ X.time-P.time ≤ (m : ℝ)*r^2 ∧ _ ∧ _) ∧ _ ↔ _
    constructor
    · rintro ⟨⟨ht, _, hv, hx⟩, htop⟩
      exact ⟨by linarith, htop, hv, hx⟩
    · rintro ⟨ht, htop, hv, hx⟩
      exact ⟨⟨by linarith, by linarith, hv, hx⟩, htop⟩
  rw [heq]
  exact (isOpen_lt continuous_const continuous_time).inter
    ((isOpen_lt continuous_time continuous_const).inter
      (((isOpen_euclideanBall _ _).preimage continuous_velocity).inter
        ((isOpen_euclideanBall _ _).preimage hx)))

end

section
variable {d : ℕ}

/-- Kinetic volume equals integration of time-slice volumes in transport coordinates. -/
theorem volume_transport_slices {S : Set (KineticPoint d)}
    (hS : MeasurableSet S) :
    volume S = ∫⁻ v : Vec d, ∫⁻ y : Vec d,
      volume {t : ℝ | transportChart (v,y,t) ∈ S} := by
  have hs :=
    hS.preimage (continuous_transportChart d).measurable
  rw [← (measurePreserving_transportChart d).measure_preimage hS.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hs]
  apply lintegral_congr
  intro v
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurable_prodMk_left hs)]
  rfl

/-- Each transport slice satisfies the sharp one-dimensional delayed-union inequality. -/
theorem delayed_union_slice {ι : Type*} [Countable ι]
    (P : ι → KineticPoint d) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (m : ℕ) (hm : 0 < m) (v y : Vec d) :
    volume {t : ℝ | transportChart (v,y,t) ∈ ⋃ i, backwardCylinder (P i) (r i)} ≤
      ENNReal.ofReal (((m : ℝ)+1)/(m : ℝ)) *
        volume {t : ℝ | transportChart (v,y,t) ∈ ⋃ i, openForwardStack (P i) (r i) m} := by
  let A : Set ι := {i | v ∈ euclideanBall (P i).velocity (r i) ∧
    y ∈ euclideanBall ((P i).position-(P i).time • v) (2*(r i)^3)}
  have hback : {t : ℝ | transportChart (v,y,t) ∈ ⋃ i, backwardCylinder (P i) (r i)} ⊆
      ⋃ i : A, Ioo ((P i).time-(r i)^2) (P i).time := by
    intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    obtain ⟨htime, hv, hy⟩ := cylinder_transport_slice (P i) (hr i) v y t hi
    exact mem_iUnion.mpr ⟨⟨i, hv, hy⟩, htime⟩
  have hforward : (⋃ i : A, Ioo (P i).time ((P i).time+(m : ℝ)*(r i)^2)) ⊆
      {t : ℝ | transportChart (v,y,t) ∈ ⋃ i, openForwardStack (P i) (r i) m} := by
    intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    apply mem_iUnion.mpr
    exact ⟨i, delayed_transport_slice (P i) (hr i) m v y t hi i.2.1 i.2.2, hi.2⟩
  calc
    _ ≤ volume (⋃ i : A, Ioo ((P i).time-(r i)^2) (P i).time) := measure_mono hback
    _ ≤ ENNReal.ofReal (((m : ℝ)+1)/(m : ℝ)) *
        volume (⋃ i : A, Ioo (P i).time ((P i).time+(m : ℝ)*(r i)^2)) :=
      interval_delay_countable (fun i : A => (P i).time) (fun i : A => (r i)^2)
        (by exact_mod_cast hm) (fun i => sq_pos_of_pos (hr i))
    _ ≤ _ := mul_le_mul_right (measure_mono hforward) _

/-- Countable kinetic cylinder families satisfy the sharp delayed-union estimate. -/
theorem delayed_union_countable {ι : Type*} [Countable ι]
    (P : ι → KineticPoint d) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (m : ℕ) (hm : 0 < m) :
    volume (⋃ i, backwardCylinder (P i) (r i)) ≤
      ENNReal.ofReal (((m : ℝ)+1)/(m : ℝ)) *
        volume (⋃ i, openForwardStack (P i) (r i) m) := by
  rw [volume_transport_slices (isOpen_iUnion (fun i => isOpen_cylinder (P i) (r i))).measurableSet,
    volume_transport_slices
      (isOpen_iUnion (fun i => isOpen_openForwardStack (P i) (r i) m)).measurableSet,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun y => delayed_union_slice P r hr m hm v y

end

/-- Round product boxes use native Euclidean spatial and velocity balls. -/
def roundBox (d : ℕ) (a b R : ℝ) : Set (KineticPoint d) :=
  {X | a < X.time ∧ X.time < b ∧
    X.position ∈ euclideanBall 0 R ∧ X.velocity ∈ euclideanBall 0 1}

section
variable {d : ℕ}

/-- The top center with any interior velocity belongs to the cylinder closure. -/
theorem top_mem_closure_cylinder (P : KineticPoint d) {r : ℝ} (hr : 0 < r)
    {v : Vec d} (hv : v ∈ euclideanBall P.velocity r) :
    (⟨P.time, P.position, v⟩ : KineticPoint d) ∈ closure (backwardCylinder P r) := by
  let f : ℝ → KineticPoint d := fun t =>
    ⟨t, P.position+(t-P.time) • P.velocity, v⟩
  have hf : Continuous f := KineticPoint.continuous_mk continuous_id
    (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))
    continuous_const
  have hsub : f '' Ioo (P.time-r^2) P.time ⊆ backwardCylinder P r := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨ht.1, ht.2, hv, ?_⟩
    have heq : relativePosition P (f t) = 0 := by
      ext i
      simp only [relativePosition, f, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul]
      ring
    rw [heq]
    exact center_mem_euclideanBall 0 (pow_pos hr 3)
  have ht : P.time ∈ closure (Ioo (P.time-r^2) P.time) := by
    rw [closure_Ioo (sub_lt_self _ (sq_pos_of_pos hr)).ne]
    exact ⟨by linarith [sq_nonneg r], le_rfl⟩
  have h := closure_mono hsub
    (hf.continuousOn.image_closure (mem_image_of_mem f ht))
  simpa only [f, sub_self, zero_smul, add_zero] using h

/-- A cylinder inside Q has bounded top time, position center, and velocity center. -/
theorem cylinder_subset_unit_center_bounds {P : KineticPoint d} {r : ℝ}
    (hr : 0 < r) (hsub : backwardCylinder P r ⊆ unitCylinder d) :
    -1 ≤ P.time ∧ P.time ≤ 0 ∧ vecEuclideanNorm P.position ≤ 1 ∧
      vecEuclideanNorm P.velocity < 1 := by
  have htop := closure_mono hsub
    (top_mem_closure_cylinder P hr (center_mem_euclideanBall _ hr))
  have hb := closure_cylinder_bounds (⟨0,0,0⟩ : KineticPoint d) 1 htop
  have hp : vecNormSq P.position ≤ 1 := by
    simpa only [relativePosition, sub_zero, smul_zero, one_pow] using hb.2.2.2
  have hpn := vecEuclideanNorm_nonneg P.position
  have hs := vecEuclideanNorm_sq P.position
  obtain ⟨Y, hY⟩ := cylinder_nonempty P hr
  let Z : KineticPoint d := ⟨Y.time, Y.position, P.velocity⟩
  have hZ : Z ∈ backwardCylinder P r :=
    ⟨hY.1, hY.2.1, center_mem_euclideanBall _ hr, hY.2.2.2⟩
  have hv := ((mem_unitCylinder_iff Z).mp (hsub hZ)).2.2.1
  refine ⟨?_, ?_, by nlinarith, hv⟩
  · simpa only [one_pow, zero_sub] using hb.1
  · exact hb.2.1

/-- Every velocity in the source velocity ball of a subcylinder lies in the unit ball. -/
theorem velocity_ball_subset_unit {P : KineticPoint d} {r : ℝ}
    (hr : 0 < r) (hsub : backwardCylinder P r ⊆ unitCylinder d)
    {v : Vec d} (hv : v ∈ euclideanBall P.velocity r) :
    vecEuclideanNorm v < 1 := by
  obtain ⟨Y, hY⟩ := cylinder_nonempty P hr
  let Z : KineticPoint d := ⟨Y.time, Y.position, v⟩
  have hZ : Z ∈ backwardCylinder P r := ⟨hY.1, hY.2.1, hv, hY.2.2.2⟩
  exact ((mem_unitCylinder_iff Z).mp (hsub hZ)).2.2.1

/-- A delayed stack lies in the time-spatial leakage envelope. -/
theorem forwardStack_subset_roundBox {P : KineticPoint d} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hR : R ≤ 1)
    (hsub : backwardCylinder P r ⊆ unitCylinder d) (m : ℕ) (hm : 0 < m) :
    forwardStack P r m ⊆ roundBox d (-1) ((m : ℝ)*R^2) (1+4*(m : ℝ)*R^2) := by
  obtain ⟨htlo, hthi, hx, hv⟩ := cylinder_subset_unit_center_bounds hr hsub
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hr1 := hrR.le.trans hR
  intro Z hZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hz : 0 < Z.time-P.time := hZ.1
    linarith
  · have hz := hZ.2.1
    have hs : r^2 < R^2 := by nlinarith
    nlinarith
  · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity), sub_zero]
    have hy := (mem_euclideanBall_iff_vecEuclideanNorm_lt
      (by positivity : 0 < ((m+2 : ℕ) : ℝ)*r^3)).mp hZ.2.2.2
    rw [sub_zero] at hy
    have heq : Z.position = P.position+relativePosition P Z+(Z.time-P.time) • P.velocity := by
      ext i
      simp only [relativePosition, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
      ring
    have hn₁ := vecEuclideanNorm_add_le P.position (relativePosition P Z)
    have hn₂ := vecEuclideanNorm_add_le (P.position+relativePosition P Z)
      ((Z.time-P.time) • P.velocity)
    rw [vecEuclideanNorm_smul, abs_of_pos hZ.1] at hn₂
    have hprod : (Z.time-P.time)*vecEuclideanNorm P.velocity ≤ (m : ℝ)*r^2 := by
      nlinarith only [hZ.2.1, hv, hZ.1, vecEuclideanNorm_nonneg P.velocity]
    have hc : r^3 ≤ r^2 := by nlinarith [sq_nonneg r]
    have hs : r^2 ≤ R^2 := by nlinarith
    have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast at hy
    rw [heq]
    nlinarith
  · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt zero_lt_one, sub_zero]
    exact velocity_ball_subset_unit hr hsub hZ.2.2.1

end

section
variable (d : ℕ)

/-- Round product boxes are open. -/
theorem isOpen_roundBox (a b R : ℝ) : IsOpen (roundBox d a b R) :=
  (isOpen_lt continuous_const continuous_time).inter
    ((isOpen_lt continuous_time continuous_const).inter
      (((isOpen_euclideanBall 0 R).preimage continuous_position).inter
        ((isOpen_euclideanBall 0 1).preimage continuous_velocity)))

/-- Exact volume of a product box in the coordinate measure. -/
theorem volume_roundBox (a b : ℝ) {R : ℝ} (hR : 0 < R) :
    volume (roundBox d a b R) = ENNReal.ofReal (b-a)*ENNReal.ofReal (R^d)*
      volume (unitCylinder d) := by
  let s := Ioo a b ×ˢ (euclideanBall (0 : Vec d) R ×ˢ
    euclideanBall (0 : Vec d) 1)
  have hs : MeasurableSet s := measurableSet_Ioo.prod
    ((measurableSet_euclideanBall _ _).prod (measurableSet_euclideanBall _ _))
  have heq : roundBox d a b R = (KineticPoint.equivProd d) ⁻¹' s := by
    ext X
    simp only [roundBox, s, mem_preimage, mem_prod, mem_Ioo, mem_ofPred_eq,
      KineticPoint.equivProd, Equiv.coe_fn_mk, and_assoc]
  have hunit : volume (unitCylinder d) =
      volume (euclideanBall (0 : Vec d) 1)*
        volume (euclideanBall (0 : Vec d) 1) := by
    rw [unitCylinder, volume_cylinder_product _ zero_lt_one]
    simp
  rw [heq, (KineticPoint.measurePreserving_equivProd d).measure_preimage hs.nullMeasurableSet]
  rw [show s = Ioo a b ×ˢ (euclideanBall (0 : Vec d) R ×ˢ
    euclideanBall (0 : Vec d) 1) from rfl]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, volume_euclideanBall_eq_unit_mul_of_pos _ hR, hunit]
  ring

/-- Finite volume of every positive-radius product box. -/
theorem volume_roundBox_ne_top (a b : ℝ) {R : ℝ} (hR : 0 < R) :
    volume (roundBox d a b R) ≠ ⊤ := by
  rw [volume_roundBox d a b hR]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (volume_cylinder_pos_ne_top _ zero_lt_one).2

/-- Real volume formula for a nonempty round product box. -/
theorem volume_roundBox_toReal {a b R : ℝ} (hab : a ≤ b) (hR : 0 < R) :
    (volume (roundBox d a b R)).toReal = (b-a)*R^d*(volume (unitCylinder d)).toReal := by
  rw [volume_roundBox d a b hR, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal (by positivity)]

/-- Convex chord bound for the particular polynomial controlling spatial leakage. -/
theorem one_add_four_mul_pow_le {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    (1+4*h)^d ≤ 1+((5 : ℝ)^d-1)*h := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ]
    have hpow : 1 ≤ (5 : ℝ)^d := one_le_pow₀ (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+4*h)
    have hs : h^2 ≤ h := by nlinarith
    nlinarith

end

/-- Linear excess volume of the stack envelope for h between zero and one. -/
theorem leakage_envelope_volume {d : ℕ} {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    (volume (roundBox d (-1) h (1+4*h))).toReal ≤
      (volume (unitCylinder d)).toReal+
        (2*(5 : ℝ)^d)*(volume (unitCylinder d)).toReal*h := by
  rw [volume_roundBox_toReal d (by linarith) (by positivity)]
  have hp := one_add_four_mul_pow_le d h0.le h1
  have hv := ENNReal.toReal_nonneg (a := volume (unitCylinder d))
  have hpow : 1 ≤ (5 : ℝ)^d := one_le_pow₀ (by norm_num)
  have hs : h^2 ≤ h := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ h-(-1))
  have hpoly : (h-(-1))*(1+4*h)^d ≤ 1+2*(5 : ℝ)^d*h := by nlinarith
  nlinarith

/-- Bernoulli's lower bound for the inner spatial radius. -/
theorem one_sub_pow_lower (d : ℕ) {z : ℝ} (_hz : 0 ≤ z) (hz1 : z ≤ 1) :
    1-(d : ℝ)*z ≤ (1-z)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    push_cast
    have hm := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hz1)
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith [mul_nonneg hd (sq_nonneg z)]

/-- Finite-volume subtraction for a null-measurable subset. -/
theorem volume_sdiff_toReal_of_subset {d : ℕ} {A B : Set (KineticPoint d)}
    (hB : NullMeasurableSet B volume) (hBA : B ⊆ A) (hA : volume A ≠ ⊤) :
    (volume (A \ B)).toReal = (volume A).toReal-(volume B).toReal := by
  have hBn : volume B ≠ ⊤ := ne_top_of_le_ne_top hA (measure_mono hBA)
  have hDn : volume (A \ B) ≠ ⊤ := ne_top_of_le_ne_top hA (measure_mono sdiff_subset)
  have hs := congrArg ENNReal.toReal (measure_inter_add_sdiff₀ (μ := volume) A hB)
  rw [inter_eq_right.mpr hBA, ENNReal.toReal_add hBn hDn] at hs
  linarith

section
variable (d : ℕ)

/-- The spatial core whose complement is charged in the critical-cylinder proof. -/
def spatialCore (R : ℝ) : Set (KineticPoint d) := roundBox d (-1) 0 (1-2*R^2)

/-- The spatial core is contained in the unit cylinder for small positive cutoff. -/
theorem spatialCore_subset_unit {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1/4) :
    spatialCore d R ⊆ unitCylinder d := by
  have hrad : 0 < 1-2*R^2 := by nlinarith
  intro X hX
  apply (mem_unitCylinder_iff X).mpr
  refine ⟨hX.1, hX.2.1, ?_, ?_⟩
  · simpa only [mem_euclideanBall_iff_vecEuclideanNorm_lt zero_lt_one, sub_zero]
      using hX.2.2.2
  · have hp := (mem_euclideanBall_iff_vecEuclideanNorm_lt hrad).mp hX.2.2.1
    rw [sub_zero] at hp
    nlinarith [sq_nonneg R]

/-- The excluded spatial layer costs at most twice dimension times unit volume times R². -/
theorem spatial_shell_volume {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1/4) :
    (volume (unitCylinder d \ spatialCore d R)).toReal ≤
      2*(d : ℝ)*(volume (unitCylinder d)).toReal*R^2 := by
  have hrad : 0 < 1-2*R^2 := by nlinarith
  have hcore : NullMeasurableSet (spatialCore d R) volume :=
    (isOpen_roundBox d (-1) 0 (1-2*R^2)).measurableSet.nullMeasurableSet
  rw [volume_sdiff_toReal_of_subset hcore
    (spatialCore_subset_unit d hR hRsmall)
    (volume_cylinder_pos_ne_top _ zero_lt_one).2]
  rw [spatialCore, volume_roundBox_toReal d (by norm_num) hrad]
  have hp := one_sub_pow_lower d (by positivity : 0 ≤ 2*R^2)
    (by nlinarith : 2*R^2 ≤ 1)
  have hv := ENNReal.toReal_nonneg (a := volume (unitCylinder d))
  nlinarith

/-- Q is contained in the positive-height leakage envelope. -/
theorem unit_subset_leakage_envelope {h : ℝ} (h0 : 0 < h) :
    unitCylinder d ⊆ roundBox d (-1) h (1+4*h) := by
  intro X hX
  obtain ⟨htlo, hthi, hv, hx⟩ := (mem_unitCylinder_iff X).mp hX
  refine ⟨htlo, hthi.trans h0, ?_, ?_⟩
  · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity), sub_zero]
    linarith
  · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt zero_lt_one, sub_zero]
    exact hv

/-- Linear volume bound for the portion of the leakage envelope outside Q. -/
theorem leakage_shell_volume {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    (volume (roundBox d (-1) h (1+4*h) \ unitCylinder d)).toReal ≤
      2*(5 : ℝ)^d*(volume (unitCylinder d)).toReal*h := by
  have hQ : NullMeasurableSet (unitCylinder d) volume :=
    (isOpen_cylinder _ _).measurableSet.nullMeasurableSet
  rw [volume_sdiff_toReal_of_subset hQ
    (unit_subset_leakage_envelope d h0)
    (volume_roundBox_ne_top d (-1) h (by positivity))]
  have hb := leakage_envelope_volume (d := d) h0 h1
  linarith

end

end HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering
