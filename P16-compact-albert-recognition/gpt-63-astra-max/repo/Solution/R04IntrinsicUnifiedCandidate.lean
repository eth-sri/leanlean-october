/- The intrinsic reconstruction and its ordered-frame consequences. -/
module
public import Solution.Observations
import Mathlib.Tactic.MkIffOfInductiveProp
public import AlbertGeometry.Recognition

@[expose] public section
namespace Glennie.SubmissionR04Intrinsic
noncomputable section
namespace Local
open SubmissionR03
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
mk_iff_of_inductive_prop Glennie.SubmissionR04Intrinsic.Local.Frame local_frame_iff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : BasedCubic E} {e : E} {A : E ≃ₗ[ℝ] Albert} (i : Identifies P e A)
local notation "t" => traceAt P e
local notation "j" => product P e

private def push (A : E ≃ₗ[ℝ] Albert) (T : Triple E) : Triple Albert := fun a k => A (T a k)
private def pull (A : E ≃ₗ[ℝ] Albert) (T : Triple Albert) : Triple E := fun a k => A.symm (T a k)

@[simp] private theorem cancel (T) : push A (pull A T) = T := by funext a k; apply A.apply_symm_apply

include i

private theorem frames (T) : (∀ a, Frame e t j (T a)) ↔ ∀ a, Glennie.Frame (push A T a) := by
  simp [push,local_frame_iff, frame_iff, ← i.tr, ← i.mul, ← map_add, ← i.unit]

private theorem book (T) : ledger t j T = fullLedger (push A T) := by
  unfold ledger fullLedger Glennie.ledger push
  simp [f0, f1, f2, pairing, inner, ← i.mul, ← i.tr]

private theorem readings (T) : q26 t j T = SubmissionR03.q26 (push A T) := by
  simp [SubmissionR03.q26, SubmissionR03.qSingle, SubmissionR03.qPair, SubmissionR03.qTriple,
    q26, qSingle, qPair, qTriple, pairing, power, framePower, b0, b1, f0, f1, f2, encoder,
    Glennie.encoder, push, inner, ← map_sub, ← i.mul, ← i.tr]

private theorem response (T) : score e t j T = SubmissionR03.score (push A T) := by
  simp only [SubmissionR03.score, SubmissionR03.delta, SubmissionR03.halfAmplitude,
    SubmissionR03.contrast, Nat.cast_ofNat, score, delta, contrast, pairing, encoder, Glennie.encoder,
    push, half, quad, inner, U, f0, f1, f2, Fin.reduceFinMk, ← i.unit, ← map_sub, ← map_add, ← map_smul,
    ← i.mul, ← i.tr]

private theorem orbit_iff (T S) : T ∈ orbit t j S ↔ push A T ∈ autOrbit (push A S) := by
  constructor
  · rintro ⟨g, rfl⟩
    let f : CompactAutomorphism := ⟨A.symm.trans (g.equiv.trans A),
      by simp [A.surjective.forall,← i.mul,g.map_product],
      by simp [A.surjective.forall,← i.tr,g.map_trace]⟩
    exact ⟨f, by funext a k; simp [f, mapAtoms, push, SubmissionR03.mapAtoms]⟩
  · rintro ⟨g, hg⟩
    let f : Automorphism t j := ⟨A.trans (g.equiv.trans A.symm), by
      intro x y
      apply A.injective
      simp [i.mul, g.map_jordan], by simp [i.tr, g.map_trace]⟩
    refine ⟨f,?_⟩
    simpa [funext_iff,mapAtoms, f, pull, push, SubmissionR03.mapAtoms] using congrArg (pull A) hg

private theorem sections (d : Region) : TwoOrbitSections e t j d.V := by
  have hc : Continuous (pull A) := continuous_pi fun a => continuous_pi fun k =>
    A.symm.toContinuousLinearEquiv.continuous.comp ((continuous_apply k).comp (continuous_apply a))
  have h54 b : fibre54 e t j b = push A ⁻¹' SubmissionR03.fibre54 b := by
    ext; simp [fibre54, SubmissionR03.fibre54, book i, frames i]
  have h20 b : fibre20 e t j b = push A ⁻¹' SubmissionR03.fibre20 b := by
    ext; simp [fibre20, SubmissionR03.fibre20, book i, frames i]
  have ho S : orbit t j (pull A S) = push A ⁻¹' autOrbit S := by
    ext; simp only [orbit_iff i, cancel, Set.mem_preimage]
  refine ⟨pull A ∘ d.pos, pull A ∘ d.neg, hc.comp_continuousOn d.cp, hc.comp_continuousOn d.cn,?_⟩
  simp only [Function.comp_apply,frames i,book i,response i,cancel,SubmissionR03.score_eq_two_phi,
    ho,h20,h54,fibre_eq,← Set.preimage_union]
  exact ⟨fun _ h => (d.plus _ h).1.1,fun _ h => (d.minus _ h).1.1,
    fun _ h => (d.plus _ h).1.2,fun _ h => (d.minus _ h).1.2 ,
    fun _ h => mul_pos zero_lt_two (d.pp _ h),fun _ h => mul_neg_of_pos_of_neg zero_lt_two (d.pn _ h),
    fun b h => by rw [d.cover b h],fun b h => (d.disj b h).preimage _,fun _ _ => trivial⟩

private theorem complete (d : Region) : ScoreComplete e t j d.V := by
  intro T S hT hS h
  simp only [book i] at h
  simp only [SameSign, readings i, response i, orbit_iff i]
  exact d.complete _ _ ((frames i T).mp hT) ((frames i S).mp hS) h

private theorem generate (d : Region) T (hT : Admitted e t j d.V T)
    (K : Submodule ℝ E) (hj : ∀ p ∈ K, ∀ q ∈ K, j p q ∈ K)
    (ha : ∀ a k, T a k ∈ K) : K = ⊤ := by
  have hs := (complete i d T T hT.1 hT.1 hT.2).1
  rw [response i] at hs
  have h := atoms_generate_of_score (push A T) ((frames i T).mp hT.1) hs
    (K.map A.toLinearMap) (by
      rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
      exact ⟨_,hj p hp q hq,i.mul p q⟩) (fun a k => ⟨_,ha a k,rfl⟩)
  simpa using h

end Local
open Local

theorem intrinsic_local_reconstruction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    (P : BasedCubic E) (e : E) (he : cubic P e = 1)
    (hp : ∀ x : E, x ≠ 0 → 0 < metric P e x x)
    (hMatch : ∃ F : NativeTangent ≃ₗ[ℝ] tangent P e,
      (∀ x y : NativeTangent,
        metric P e (F x : E) (F y : E) = nativeMetric x y) ∧
      (∀ x y z : NativeTangent,
        independentCurvature P e (F x) (F y) (F z) =
          F (nativeCurvature x y z))) :
    Nonempty (ReconstructionResult P e) := by
  obtain ⟨F,hg,hr⟩ := hMatch
  obtain ⟨A,i⟩ := identify hp he F hg hr
  let d := SubmissionR03.region
  refine ⟨A,i.unit,i.norm hp he,fun x y => by rw [metric_raw he,i.pair],i.pair,i.tr,i.mul,
    i.conn hp he,i.curv hp he,d.V,d.isOpen,?_,sections i d,complete i d,?_,?_,generate i d,?_,?_⟩
  · change SubmissionR03.encode20 (Local.ledger (traceAt P e) (product P e) (pull A SubmissionR03.flatBase)) ∈ d.V
    rw [book i, cancel]; exact d.base
  · intro T S hT hS
    simp only [book i, readings i]
    exact SubmissionR03.q26_eq_iff_fullLedger_eq _ _ ((frames i T).mp hT)
      ((frames i S).mp hS)
  · intro T
    rw [response i, SubmissionR03.score_eq_two_phi]
    simp only [SubmissionR03.phiOf, SubmissionR03.f0, SubmissionR03.f1, SubmissionR03.f2, Fin.reduceFinMk, push, Local.encoder, Glennie.encoder,
      Local.phi, pairing, Glennie.phi, inner, quad, U, ← map_sub, ← map_smul, ← i.mul, ← i.tr]
  · intro T hT g hf
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.eqLocus_eq_top.mp
    refine generate i d T hT _ ?_ (fun a k => congrFun (congrFun hf a) k)
    intro x hx y hy
    change g.equiv x = x at hx
    change g.equiv y = y at hy
    exact (g.map_product _ _).trans (by rw [hx,hy]; rfl)
  · intro T hT D hd ha
    apply LinearMap.ker_eq_top.mp
    refine generate i d T hT _ ?_ ha
    intro x hx y hy
    simp only [LinearMap.mem_ker] at hx hy ⊢
    apply A.injective
    simp [hd,hx,hy,i.mul]

end
end Glennie.SubmissionR04Intrinsic
