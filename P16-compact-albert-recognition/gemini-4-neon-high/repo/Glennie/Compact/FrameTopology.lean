module
public import Glennie.Compactness
public import Glennie.Compact.Affine20.Relabel
public import Glennie.Compact.FlatBase

@[expose] public section
namespace Glennie.Compact.FrameTopology
open Glennie Glennie.Compact.FlatBase Glennie.Compact.Affine20
noncomputable section
set_option autoImplicit false

private theorem cont_j {α : Type*} [TopologicalSpace α] {f g : α → Albert}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => jordan (f a) (g a)) := by
  simpa only [Function.comp_def] using continuous_jordan.comp (hf.prodMk hg)

private theorem cont_in {α : Type*} [TopologicalSpace α] {f g : α → Albert}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => inner (f a) (g a)) := by
  simpa only [Function.comp_def] using continuous_native_inner.comp (hf.prodMk hg)

private theorem cont_tr {α : Type*} [TopologicalSpace α] {f : α → Albert}
    (hf : Continuous f) : Continuous (fun a => trace (f a)) := by
  simpa only [inner_unit_right] using cont_in hf (continuous_const (y := (1 : Albert)))

theorem continuous_entry (a i : Fin 3) : Continuous (fun T : Triple => T a i) := by
  simpa only [Function.comp_def] using (continuous_apply i).comp (continuous_apply a)

theorem frames_isClosed : IsClosed {p : Fin 3 → Albert | Frame p} := by
  have heq : {p : Fin 3 → Albert | Frame p} =
      (⋂ i : Fin 3, {p : Fin 3 → Albert | trace (p i) = 1}) ∩
        ((⋂ i : Fin 3, {p : Fin 3 → Albert | jordan (p i) (p i) = p i}) ∩
          ((⋂ i : Fin 3, ⋂ j : Fin 3, ⋂ _ : i ≠ j, {p : Fin 3 → Albert | jordan (p i) (p j) = 0}) ∩
            {p : Fin 3 → Albert | p 0 + p 1 + p 2 = 1})) := by
    ext p; constructor
    · intro hp; exact ⟨Set.mem_iInter.mpr hp.trace_one, Set.mem_iInter.mpr hp.idempotent,
        Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr (hp.orthogonal i j),
        hp.sum_unit⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨fun i => Set.mem_iInter.mp h1 i, fun i => Set.mem_iInter.mp h2 i,
        fun i j hij => Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp h3 i) j) hij, h4⟩
  rw [heq]
  exact (isClosed_iInter fun i => isClosed_eq (cont_tr (continuous_apply i)) continuous_const).inter
    ((isClosed_iInter fun i => isClosed_eq (cont_j (continuous_apply i) (continuous_apply i)) (continuous_apply i)).inter
      ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_eq (cont_j (continuous_apply i) (continuous_apply j)) continuous_const).inter
        (isClosed_eq (((continuous_apply (0 : Fin 3)).fun_add (continuous_apply 1)).fun_add (continuous_apply 2))
          continuous_const)))

theorem frameTriples_isCompact : IsCompact {T : Triple | ∀ a, Frame (T a)} :=
  isCompact_pi_infinite fun _ =>
    (isCompact_pi_infinite fun _ => isCompact_closedBall (0 : Albert) 1).of_isClosed_subset
      frames_isClosed fun p hp i => by
        have hsq : ‖p i‖ ^ 2 = 1 := by
          rw [native_norm_sq]; change trace (jordan (p i) (p i)) = 1
          rw [hp.idempotent i, hp.trace_one i]
        simpa only [Metric.mem_closedBall, dist_zero_right] using
          (by nlinarith [norm_nonneg (p i)] : ‖p i‖ ≤ 1)

theorem continuous_ledger54 : Continuous (fun T : Triple => ledger54 T) :=
  (continuous_pi fun i => continuous_pi fun j => continuous_pi fun k =>
    cont_tr (cont_j (cont_j (continuous_entry 0 i) (continuous_entry 1 j)) (continuous_entry 2 k))).prodMk
    ((continuous_pi fun i => continuous_pi fun j => cont_in (continuous_entry 0 i) (continuous_entry 1 j)).prodMk
      ((continuous_pi fun j => continuous_pi fun k => cont_in (continuous_entry 1 j) (continuous_entry 2 k)).prodMk
        (continuous_pi fun k => continuous_pi fun i => cont_in (continuous_entry 2 k) (continuous_entry 0 i))))

def flatBaseTriple : Triple := ![flatFrameP, flatFrameQ, flatFrameR]

theorem flatBaseTriple_ledger54_C (i j k : Fin 3) : (ledger54 flatBaseTriple).1 i j k = 1 / 9 :=
  flat_uniform i j k

theorem flatBaseTriple_ledger54_P (i j : Fin 3) : (ledger54 flatBaseTriple).2.1 i j = 1 / 3 :=
  (uniform_pair_blocks _ _ _ flatFrameP_frame flatFrameQ_frame flatFrameR_frame flat_uniform i j).1

theorem flatBaseTriple_ledger54_Q (j k : Fin 3) : (ledger54 flatBaseTriple).2.2.1 j k = 1 / 3 :=
  (uniform_pair_blocks _ _ _ flatFrameP_frame flatFrameQ_frame flatFrameR_frame flat_uniform j k).2.1

theorem flatBaseTriple_ledger54_R (k i : Fin 3) : (ledger54 flatBaseTriple).2.2.2 k i = 1 / 3 :=
  (uniform_pair_blocks _ _ _ flatFrameP_frame flatFrameQ_frame flatFrameR_frame flat_uniform k i).2.2

theorem flatBase_ledger_saturated {W : Set Triple} (hW : IsOpen W)
    (hWsub : ∀ T : Triple, (∀ a, Frame (T a)) → ledger54 T = ledger54 flatBaseTriple → T ∈ W) :
    ∃ V : Set Ledger54, IsOpen V ∧ ledger54 flatBaseTriple ∈ V ∧
      ∀ T : Triple, (∀ a, Frame (T a)) → ledger54 T ∈ V → T ∈ W := by
  let K : Set Triple := {T : Triple | ∀ a, Frame (T a)}
  have himg : IsCompact (ledger54 '' (K \ W)) :=
    (frameTriples_isCompact.diff hW).image_of_continuousOn
      (continuous_ledger54.continuousOn.mono fun _ h => h.1)
  refine ⟨(ledger54 '' (K \ W))ᶜ, himg.isClosed.isOpen_compl,
    fun ⟨T, hT, hL⟩ => hT.2 (hWsub T hT.1 hL),
    fun T hT hTV => by_contra fun hTW => hTV (Set.mem_image_of_mem ledger54 ⟨hT, hTW⟩)⟩

end
end Glennie.Compact.FrameTopology
