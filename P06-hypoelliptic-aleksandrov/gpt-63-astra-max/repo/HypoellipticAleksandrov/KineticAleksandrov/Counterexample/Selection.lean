module

public import HypoellipticAleksandrov.KineticAleksandrov.Counterexample.Profile
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.HormanderBridgeOperator
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital

/-!
# Smooth elliptic selection on a compact shell

A strict inequality can be preserved by adding a little isotropic diffusion.
Patch **constant** local choices by a smooth partition of unity. Include the
lower bound as a coordinate, so compactness then gives a uniform one.
-/

@[expose] public noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Counterexample

open Filter Set Metric
open scoped MatrixOrder Matrix.Norms.L2Operator Topology Manifold
variable {d : ℕ} {H : XV d → ℝ}

theorem continuousAt_stat {X : Type*} [TopologicalSpace X] {x : X}
    {q : X → XV d} {A : X → PDE.Mat d}
    (h : ContDiffAt ℝ (⊤ : ℕ∞) H (q x)) (hq : ContinuousAt q x) (ha : ContinuousAt A x) :
    ContinuousAt (fun z => stat H (q z) (A z)) x := by
  have h' := h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  apply ContinuousAt.sub
  · exact (h'.continuousAt.comp hq).clm_apply (hq.snd.prodMk continuousAt_const)
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro k _
  refine (((continuous_id (X := PDE.Mat d)).matrix_elem i k).continuousAt.comp ha).mul ?_
  have hd := h'.clm_apply (contDiffAt_const (c := ((0, Pi.single k 1) : XV d)))
  exact (hd.continuousAt_fderiv (by simp) |>.comp hq).clm_apply continuousAt_const

theorem smooth_choice (hs : ContDiffOn ℝ (⊤ : ℕ∞) H {0}ᶜ)
    (hp : ∀ q, q ≠ 0 → 0 < H q ∧ ∃ M, 0 ≤ M ∧ 0 < stat H q M) :
    ∃ A : XV d → PDE.Mat d, ContDiff ℝ (⊤ : ℕ∞) A ∧
      (∀ q, rho q = 1 → 0 < stat H q (A q)) ∧
      ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ q, ‖q‖ ≤ 1 → l • 1 ≤ A q ∧ A q ≤ L • 1 := by
  let t (q : XV d) : Set (ℝ × PDE.Mat d) := {p | 0 < p.1 ∧ p.1 • 1 ≤ p.2 ∧
    (rho q = 1 → 0 < stat H q p.2)}
  have hc (q) : Convex ℝ (t q) := by
    rintro ⟨a,M⟩ ⟨ha,hm,hq⟩ ⟨b,N⟩ ⟨hb,hn,hr⟩ s u hs hu he
    refine ⟨show 0 < s * a + u * b from ?_, ?_, ?_⟩
    · rcases hs.eq_or_lt with e|h
      · subst s; simp at he; simpa [he] using hb
      exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg hu hb.le)
    · change (s * a + u * b) • (1 : PDE.Mat d) ≤ s • M + u • N
      rw [add_smul, mul_smul, mul_smul]
      exact add_le_add (smul_le_smul_of_nonneg_left hm hs) (smul_le_smul_of_nonneg_left hn hu)
    · intro h
      change 0 < stat H q (s • M + u • N)
      have h1 := hq h
      have h2 := hr h
      change 0 < stat H q M at h1
      change 0 < stat H q N at h2
      have h0 : 0 < s * stat H q M + u * stat H q N := by
        rcases hs.eq_or_lt with e|h'
        · subst s; simp at he; simpa [he] using h2
        exact add_pos_of_pos_of_nonneg (mul_pos h' h1) (mul_nonneg hu h2.le)
      refine h0.trans_eq ?_
      simp only [stat, matrixContraction_add_left, matrixContraction_smul_left]
      linear_combination fderiv ℝ H q (q.2,0) * he
  have hl (q : XV d) : ∃ c, ∀ᶠ z in 𝓝 q, c ∈ t z := by
    by_cases hq : rho q = 1
    · have hn : q ≠ 0 := fun h => by simp [h] at hq
      have hd := hs.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hn)
      obtain ⟨M, hM, hm⟩ := (hp q hn).2
      have ht : ContinuousAt (fun a : ℝ => stat H q (a • 1 + M)) 0 :=
        continuousAt_stat hd continuousAt_const (by fun_prop)
      obtain ⟨a, ha, h⟩ := (eventually_mem_nhdsWithin.and
        ((ht.eventually_const_lt (u := 0) (by simpa using hm)).filter_mono nhdsWithin_le_nhds :
          ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < stat H q (a • 1 + M))).exists
      refine ⟨(a,a • 1 + M), ?_⟩
      have hk : ContinuousAt (fun z => stat H z (a • 1 + M)) q :=
        continuousAt_stat hd continuousAt_id continuousAt_const
      filter_upwards [hk.eventually_const_lt h] with z hz
      exact ⟨ha, le_add_of_nonneg_right hM, fun _ => hz⟩
    · refine ⟨(1,1), ?_⟩
      filter_upwards [(continuous_rho d).continuousAt.eventually_ne hq] with z hz
      exact ⟨zero_lt_one, by simp, fun h => (hz h).elim⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (n := ⊤) 𝓘(ℝ, XV d) hc hl
  let A := fun q => (g q).2
  have hA : ContDiff ℝ (⊤ : ℕ∞) A := g.contMDiff.contDiff.snd
  refine ⟨A, hA, fun q => (hg q).2.2, ?_⟩
  have hK := isCompact_closedBall (0 : XV d) 1
  obtain ⟨l, h, hl⟩ := hK.exists_forall_le' (a := 0) g.contMDiff.continuous.fst.continuousOn
    (fun q _ => (hg q).1)
  obtain ⟨L, hL⟩ := hK.bddAbove_image (hA.continuous.norm.mul continuous_const).continuousOn
    (f := fun q => ‖A q‖ * ‖(1 : PDE.Mat d)‖)
  refine ⟨l, max l L, h, le_max_left _ _, ?_⟩
  intro q hq
  have hk : q ∈ closedBall 0 1 := by simpa using hq
  have hm : l • 1 ≤ A q := (smul_le_smul_of_nonneg_right (hl q hk) zero_le_one).trans (hg q).2.1
  have hn : 0 ≤ A q := (smul_nonneg h.le zero_le_one).trans hm
  refine ⟨hm, ?_⟩
  rw [← Algebra.algebraMap_eq_smul_one]
  exact le_algebraMap_of_spectrum_le (fun x hx => (Real.le_norm_self x).trans
    ((spectrum.norm_le_norm_mul_of_mem hx).trans ((hL ⟨q,hk,rfl⟩).trans (le_max_right _ _))))
    (IsSelfAdjoint.of_nonneg hn)

end HypoellipticAleksandrov.KineticAleksandrov.Counterexample
