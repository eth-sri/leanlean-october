module

public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterTrees

/-!
# WP-I, part 24: the star map in arrays

* `star_dual_enc`: arrays of length `3N` with the uniform formulas of the star map (opposite
  darts, the face permutation as rotation, faces as tails; `first f = f`) encode the dual of the
  star map (`EnvEnc`), given arrays of `opp`, `fperm` and `fperm⁻¹` of `M`;
* `starTree_isTreeDart_inl/inl_inr/inr_inr`: the tree darts of `starTree T a` are the tree darts
  of `T` and the two spokes of each `a g`;
* `att_fun`: a representative array `att` (a dart of the face of every dart, constant along
  faces) defines the attachment `a : F → D`.
-/

namespace Chazelle.Core.Cluster

open Chazelle.Separator Chazelle.Separator.CombMap Equiv

@[expose] public section

variable {opp fp fpi att : ℕ → ℕ}

variable {μ N : ℕ} {F : Type} [Fintype F] [DecidableEq F] {M : CombMap (Fin μ) F (Fin N)}

omit [Fintype F] [DecidableEq F] in
/-- **The star arrays encode the dual of the star map.** -/
theorem star_dual_enc (hopp : ∀ d : Fin N, opp d = M.opp d)
    (hfp : ∀ d : Fin N, fp d = M.fperm d) (hfpi : ∀ d : Fin N, fpi d = (M.fperm⁻¹ d))
    {G : Env} (hGN : G.N = 3 * N) (hGnv : G.nv = N)
    (hSO : ∀ d, d < N → G.opp d = opp d ∧ G.opp (N + d) = 2 * N + d ∧ G.opp (2 * N + d) = N + d)
    (hSR : ∀ d, d < N → G.rot d = 2 * N + fp d ∧ G.rot (N + d) = d ∧
      G.rot (2 * N + d) = N + fpi d)
    (hSF : ∀ d, d < N → G.vert d = d ∧ G.vert (N + d) = d ∧ G.vert (2 * N + d) = fpi d)
    (hSFi : ∀ d, d < N → G.first d = d) :
    EnvEnc G (star M).dual (fun g => g) (enc N) := by
  refine ⟨by omega, fun v w h => Fin.ext h, fun u hu => ⟨⟨u, by omega⟩, rfl⟩,
    fun x => by grind [enc], fun x y h => enc_inj h, fun e he => ?_,
    fun x => ?_, fun x => ?_, fun x => ?_, fun v => ⟨.inl v, by grind [enc], rfl⟩⟩
  · rw [hGN] at he
    by_cases h1 : e < N
    · exact ⟨.inl ⟨e, h1⟩, rfl⟩
    · by_cases h2 : e < 2 * N
      · exact ⟨.inr (.inl ⟨e - N, by omega⟩), by grind [enc]⟩
      · exact ⟨.inr (.inr ⟨e - 2 * N, by omega⟩), by grind [enc]⟩
  · rcases_x
    all_goals grind [starOpp, dual, enc, star]
  · rcases_x
    · show G.rot d = enc N ((star M).fperm (.inl d))
      rw [(hSR d d.2).1, star_fperm_inl, hfp]; rfl
    · show G.rot (N + d) = enc N ((star M).fperm (.inr (.inl d)))
      rw [(hSR d d.2).2.1, star_fperm_inl_inr]; rfl
    · show G.rot (2 * N + d) = enc N ((star M).fperm (.inr (.inr d)))
      rw [(hSR d d.2).2.2, star_fperm_inr_inr, hfpi]; rfl
  · rcases_x
    · show G.vert d = ((starFace M (.inl d) : Fin N))
      grind [starFace]
    · show G.vert (N + d) = ((starFace M (.inr (.inl d)) : Fin N))
      grind [starFace]
    · show G.vert (2 * N + d) = ((starFace M (.inr (.inr d)) : Fin N))
      grind [starFace]

variable {T : SpanTree M} {a : F → Fin N} {ha : ∀ g, M.face (a g) = g}

section
variable (d : Fin N)

omit [Fintype F] [DecidableEq F] in
theorem starTree_isTreeDart_inl :
    (starTree T a ha).IsTreeDart (.inl d) ↔ T.IsTreeDart d := by
  constructor
  · rintro ⟨y, hy, h⟩
    rcases y with v | g
    · refine ⟨v, fun h' => hy (by grind [starTree]), ?_⟩
      rcases h with h | h
      · left; exact Sum.inl_injective h
      · right; exact Sum.inl_injective h
    · rcases h with h | h <;> cases h
  · rintro ⟨v, hv, h⟩
    refine ⟨.inl v, fun h' => hv (Sum.inl_injective h'), ?_⟩
    rcases h with rfl | rfl
    · left; rfl
    · right; rfl

omit [Fintype F] [DecidableEq F] in
theorem starTree_isTreeDart_inl_inr :
    (starTree T a ha).IsTreeDart (.inr (.inl d)) ↔ d = a (M.face d) := by
  constructor
  · rintro ⟨y, hy, h⟩
    rcases y with v | g
    · rcases h with h | h <;> cases h
    · rcases h with h | h
      · grind [starTree]
      · cases h
  · intro h
    refine ⟨.inr (M.face d), by simp [starTree], Or.inl ?_⟩
    grind [starTree]

omit [Fintype F] [DecidableEq F] in
theorem starTree_isTreeDart_inr_inr :
    (starTree T a ha).IsTreeDart (.inr (.inr d)) ↔ d = a (M.face d) := by
  constructor
  · rintro ⟨y, hy, h⟩
    rcases y with v | g
    · rcases h with h | h <;> cases h
    · rcases h with h | h
      · cases h
      · have : d = a g := by
          simpa [starTree] using congrArg (fun x : Fin N ⊕ Fin N ⊕ Fin N => match x with
              | .inr (.inr e) => e | _ => d) h
        grind
  · intro h
    refine ⟨.inr (M.face d), by simp [starTree], Or.inr ?_⟩
    grind [starTree, starOpp, star]

end

omit [Fintype F] [DecidableEq F] in
/-- **The attachment from a representative array.** -/
theorem att_fun (hlt : ∀ d : Fin N, att d < N)
    (hface : ∀ d : Fin N, ∀ h, M.face ⟨att d, h⟩ = M.face d)
    (hconst : ∀ d e, M.face d = M.face e → att d = att e) :
    ∃ (a : F → Fin N) (_ha : ∀ g, M.face (a g) = g), ∀ d, (a (M.face d)) = att d := by
  classical
  let rep : F → Fin N := fun g => Classical.choose (M.face_surj g)
  refine ⟨fun g => ⟨att (rep g), hlt _⟩, fun g => ?_, fun d => ?_⟩
  all_goals grind
