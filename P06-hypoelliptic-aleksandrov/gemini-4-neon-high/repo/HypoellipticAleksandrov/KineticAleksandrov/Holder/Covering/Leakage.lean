module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.LeakageVolume
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.BoundarySaturationContinuity
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering
open ENNReal
open MeasureTheory Set

variable {d : ℕ} (E : Set (KineticPoint d)) (eta : ℝ)

section
variable {d : ℕ} (E : Set (KineticPoint d)) (eta : ℝ)
include E eta

/-- Critical cylinders have exactly the prescribed density and lie inside Q. -/
def criticalParameters :
    Set (KineticPoint d × ℝ) :=
  {z | 0 < z.2 ∧ backwardCylinder z.1 z.2 ⊆ unitCylinder d ∧
    (volume (E ∩ backwardCylinder z.1 z.2)).toReal =
      (1-eta)*(volume (backwardCylinder z.1 z.2)).toReal}

/-- The open union of all critical cylinders. -/
def criticalUnion : Set (KineticPoint d) :=
  ⋃ z ∈ criticalParameters E eta, backwardCylinder z.1 z.2

end

/-- The critical union is open. -/
theorem isOpen_criticalUnion :
    IsOpen (criticalUnion E eta) := isOpen_biUnion fun z _ => isOpen_cylinder z.1 z.2

/-- The critical union lies in Q. -/
theorem criticalUnion_subset_unit :
    criticalUnion E eta ⊆ unitCylinder d := by
  intro X hX
  obtain ⟨z, hz, hmem⟩ := mem_iUnion₂.mp hX
  exact hz.2.1 hmem

/-- A countable family of critical cylinders has exactly the same union. -/
theorem exists_countable_critical_subcover :
    ∃ T ⊆ criticalParameters E eta, T.Countable ∧
      (⋃ z ∈ T, backwardCylinder z.1 z.2) = criticalUnion E eta := by
  let : SecondCountableTopology (KineticPoint d) :=
    (KineticPoint.homeomorphProd d).secondCountableTopology
  exact TopologicalSpace.isOpen_biUnion_countable (criticalParameters E eta)
    (fun z => backwardCylinder z.1 z.2) (fun z _ => isOpen_cylinder z.1 z.2)

section
variable {d : ℕ} {E : Set (KineticPoint d)} (hE : NullMeasurableSet E volume)
include hE

/-- Outside the critical union, E costs only the spatial boundary layer. -/
theorem volume_outside_criticalUnion_le (hbounded : Bornology.IsBounded E)
    (hEQ : E ⊆ unitCylinder d) {eta R : ℝ} (heta : 0 < eta)
    (hR : 0 < R) (hRsmall : R ≤ 1/4)
    (hcutoff : ∀ P r, 0 < r → backwardCylinder P r ⊆ unitCylinder d →
      (1-eta)*(volume (backwardCylinder P r)).toReal ≤
        (volume (E ∩ backwardCylinder P r)).toReal → r < R) :
    (volume (E \ criticalUnion E eta)).toReal ≤
      2*(d : ℝ)*(volume (unitCylinder d)).toReal*R^2 := by
  have hc := ae_exists_critical_cylinder hE hbounded hEQ heta hR
    (hRsmall.trans (by norm_num : (1 : ℝ)/4 ≤ 1)) hcutoff
  have hae := (ae_restrict_iff'₀ hE).mp hc
  have hsub : (E \ criticalUnion E eta) ≤ᵐ[volume] (unitCylinder d \ spatialCore d R) := by
    filter_upwards [hae] with X hX
    intro hEX
    refine ⟨hEQ hEX.1, ?_⟩
    intro hcore
    have hx : PDE.vecEuclideanNorm X.position < 1-2*R^2 := by
      have h := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
        (by nlinarith : 0 < 1-2*R^2)).mp hcore.2.2.1
      simpa only [sub_zero] using h
    obtain ⟨P, r, hr, _, hmem, hPQ, heq⟩ := hX hEX.1 hx
    apply hEX.2
    exact mem_iUnion₂.mpr ⟨(P,r), ⟨hr, hPQ, heq⟩, hmem⟩
  have hf : volume (unitCylinder d \ spatialCore d R) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_cylinder_pos_ne_top _ zero_lt_one).2
      (measure_mono sdiff_subset)
  exact (toReal_mono hf (measure_mono_ae hsub)).trans
    (spatial_shell_volume d hR hRsmall)

/-- Exact-density cylinders yield a fixed proportional density reduction in their union. -/
theorem criticalUnion_density_reduction {eta R : ℝ} (heta : 0 ≤ eta)
    (hcutoff : ∀ P r, 0 < r → backwardCylinder P r ⊆ unitCylinder d →
      (1-eta)*(volume (backwardCylinder P r)).toReal ≤
        (volume (E ∩ backwardCylinder P r)).toReal → r < R) :
    (volume (E ∩ criticalUnion E eta)).toReal ≤
      (1-eta/((8 : ℝ)^(4*d+2)))*(volume (criticalUnion E eta)).toReal := by
  have hf :=
    ne_top_of_le_ne_top (volume_cylinder_pos_ne_top _ zero_lt_one).2
      (measure_mono (criticalUnion_subset_unit E eta))
  exact cylinder_union_density_reduction Prod.fst Prod.snd (criticalParameters E eta) R
    (fun _ hz => hz.1)
    (fun z hz => (hcutoff z.1 z.2 hz.1 hz.2.1 (le_of_eq hz.2.2.symm)).le)
    E hE hf heta (fun _ hz => hz.2.2.le)

end

/-- The critical union is controlled by F inside Q and a linear small-height leakage error. -/
theorem criticalUnion_delay_bound {d : ℕ} {E F : Set (KineticPoint d)}
    {eta R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (m : ℕ) (hm : 0 < m)
    (hheight : (m : ℝ)*R^2 ≤ 1)
    (hstack : ∀ P r, 0 < r → backwardCylinder P r ⊆ unitCylinder d →
      (1-eta)*(volume (backwardCylinder P r)).toReal ≤
        (volume (E ∩ backwardCylinder P r)).toReal →
      r < R ∧ forwardStack P r m ⊆ F) :
    (volume (criticalUnion E eta)).toReal ≤
      (((m : ℝ)+1)/(m : ℝ))*((volume (F ∩ unitCylinder d)).toReal+
        2*(5 : ℝ)^d*(volume (unitCylinder d)).toReal*((m : ℝ)*R^2)) := by
  obtain ⟨T, hT, hTc, hcover⟩ := exists_countable_critical_subcover E eta
  let : Countable T := hTc.to_subtype
  let P : T → KineticPoint d := fun z => z.1.1
  let r : T → ℝ := fun z => z.1.2
  have hz (z : T) := hT z.2
  have hs (z : T) :=
    hstack (P z) (r z) (hz z).1 (hz z).2.1 (hz z).2.2.symm.le
  let J := ⋃ z : T, openForwardStack (P z) (r z) m
  have hJopen := isOpen_iUnion fun z => isOpen_openForwardStack (P z) (r z) m
  have hJF : J ⊆ F := by
    intro X hX
    obtain ⟨z, hz⟩ := mem_iUnion.mp hX
    exact (hs z).2 hz.1
  have hJbox : J ⊆ roundBox d (-1) ((m : ℝ)*R^2) (1+4*(m : ℝ)*R^2) := by
    intro X hX
    obtain ⟨z, hmem⟩ := mem_iUnion.mp hX
    exact forwardStack_subset_roundBox (hz z).1 (hs z).1 hR1 (hz z).2.1 m hm hmem.1
  have hheight0 : 0 < (m : ℝ)*R^2 := mul_pos (by exact_mod_cast hm) (sq_pos_of_pos hR)
  have hboxfinite := volume_roundBox_ne_top d (-1) ((m : ℝ)*R^2)
    (by positivity : 0 < 1+4*(m : ℝ)*R^2)
  have hJfinite : volume J ≠ ⊤ := ne_top_of_le_ne_top hboxfinite (measure_mono hJbox)
  have hFQfinite : volume (F ∩ unitCylinder d) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_cylinder_pos_ne_top _ zero_lt_one).2
      (measure_mono inter_subset_right)
  have hDfinite : volume (roundBox d (-1) ((m : ℝ)*R^2)
      (1+4*(m : ℝ)*R^2) \ unitCylinder d) ≠ ⊤ :=
    ne_top_of_le_ne_top hboxfinite (measure_mono sdiff_subset)
  have hJbound : (volume J).toReal ≤ (volume (F ∩ unitCylinder d)).toReal+
      2*(5 : ℝ)^d*(volume (unitCylinder d)).toReal*((m : ℝ)*R^2) := by
    have hsub : J ⊆ (F ∩ unitCylinder d) ∪
        (roundBox d (-1) ((m : ℝ)*R^2) (1+4*(m : ℝ)*R^2) \ unitCylinder d) := by
      intro X hX
      by_cases hQ : X ∈ unitCylinder d
      · exact Or.inl ⟨hJF hX, hQ⟩
      · exact Or.inr ⟨hJbox hX, hQ⟩
    have hb := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
    have hreal := toReal_mono (add_ne_top.mpr ⟨hFQfinite, hDfinite⟩) hb
    rw [toReal_add hFQfinite hDfinite] at hreal
    have hshell : (volume (roundBox d (-1) ((m : ℝ)*R^2)
        (1+4*(m : ℝ)*R^2) \ unitCylinder d)).toReal ≤
        2*(5 : ℝ)^d*(volume (unitCylinder d)).toReal*((m : ℝ)*R^2) := by
      simpa only [mul_assoc] using leakage_shell_volume d hheight0 hheight
    linarith only [hreal, hshell]
  have hH : (⋃ z : T, backwardCylinder (P z) (r z)) = criticalUnion E eta := by
    rw [iUnion_subtype]
    exact hcover
  have hdelay := delayed_union_countable P r (fun z => (hz z).1) m hm
  rw [hH] at hdelay
  have hreal := toReal_mono
    (mul_ne_top ofReal_ne_top hJfinite) hdelay
  have hq : 0 ≤ ((m : ℝ)+1)/(m : ℝ) := by positivity
  rw [toReal_mul, toReal_ofReal hq] at hreal
  exact hreal.trans (mul_le_mul_of_nonneg_left hJbound hq)

end HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering
