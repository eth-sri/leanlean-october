module

public import QPBT.Observables.WinImplications.LowDegree
public import QPBT.Test.MagicSquareTheorems.Basic

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum

noncomputable section

namespace WinImplications

theorem applyOperatorToState_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) : applyOperatorToState (1 : Op ι) ψ = ψ := by
  ext i; simp [applyOperatorToState]

theorem reindexOp_sub {ι ι' : Type*} (e : ι ≃ ι') (M N : Op ι') :
    reindexOp e (M - N) = reindexOp e M - reindexOp e N := rfl

theorem reindexOp_smul {ι κ : Type*} (e : ι ≃ κ) (c : ℂ) (M : Op κ) :
    reindexOp e (c • M) = c • reindexOp e M := rfl

theorem reindexOp_one {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) :
    reindexOp e (1 : Op κ) = (1 : Op ι) := by
  ext i j; simp [reindexOp, Matrix.one_apply, e.injective.eq_iff]

theorem reindexOp_mul {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (M N : Op κ) :
    reindexOp e (M * N) = reindexOp e M * reindexOp e N := by
  ext i j
  change (M * N) (e i) (e j) = ∑ k : ι, M (e i) (e k) * N (e k) (e j)
  rw [Matrix.mul_apply, ← e.sum_comp (fun l : κ => M (e i) l * N l (e j))]

theorem reindexOp_prodComm_heteroKron {ιA ιB : Type*} (A : Op ιA) (B : Op ιB) :
    reindexOp (Equiv.prodComm ιA ιB) (heteroKron B A) = heteroKron A B := by
  ext i j; simp [reindexOp, heteroKron, Matrix.kronecker, Matrix.kroneckerMap, Matrix.reindex_apply, mul_comm]

theorem heteroKron_left_right_comm {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (A : Op ιA) (B : Op ιB) :
    heteroKron A (1 : Op ιB) * heteroKron (1 : Op ιA) B = heteroKron (1 : Op ιA) B * heteroKron A 1 := by
  rw [heteroKron_mul, heteroKron_mul, mul_one, one_mul, one_mul, mul_one]

theorem applyOperatorToState_reindexState_ofLp {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (T : Op κ) (ψ : EuclideanSpace ℂ ι) (k : κ) :
    (applyOperatorToState T (reindexState e ψ)).ofLp k =
      (applyOperatorToState (reindexOp e T) ψ).ofLp (e.symm k) := by
  change (T *ᵥ (reindexState e ψ).ofLp) k = (reindexOp e T *ᵥ ψ.ofLp) (e.symm k)
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    ← e.sum_comp (fun l : κ => T k l * (reindexState e ψ).ofLp l)]
  exact Finset.sum_congr rfl fun j _ => by simp [reindexState, reindexOp]

theorem norm_applyOperatorToState_reindexState {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (T : Op κ) (ψ : EuclideanSpace ℂ ι) :
    ‖applyOperatorToState T (reindexState e ψ)‖ = ‖applyOperatorToState (reindexOp e T) ψ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← e.symm.sum_comp (fun i : ι => ‖(applyOperatorToState (reindexOp e T) ψ).ofLp i‖ ^ 2)]
  exact Finset.sum_congr rfl fun k _ => by rw [applyOperatorToState_reindexState_ofLp]

theorem norm_swappedState {P : AdmissibleParams} {ε : ℝ} (S : ProjectiveSetting P ε) :
    ‖S.swappedState‖ = 1 := by
  rw [ProjectiveSetting.swappedState, reindexState_norm_eq, S.toStrategy.ψ_norm]

theorem stateQForm_reindexState {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (T : Op κ) (ψ : EuclideanSpace ℂ ι) :
    DistanceCalculus.stateQForm (reindexState e ψ) T = DistanceCalculus.stateQForm ψ (reindexOp e T) := by
  unfold DistanceCalculus.stateQForm
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  apply congrArg Complex.re
  change (∑ k : κ, (applyOperatorToState T (reindexState e ψ)).ofLp k * star ((reindexState e ψ).ofLp k)) =
    ∑ i : ι, (applyOperatorToState (reindexOp e T) ψ).ofLp i * star (ψ.ofLp i)
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by
    rw [applyOperatorToState_reindexState_ofLp,
      show (reindexState e ψ).ofLp (e i) = ψ.ofLp (e.symm (e i)) from rfl, e.symm_apply_apply]

theorem consistencyDefect_swappedState {X α ιA ιB : Type*}
    [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (μ : Distribution X) (M : X → α → Op ιA) (N : X → α → Op ιB)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    consistencyDefect μ (fun x a => heteroKron (N x a) 1) (fun x a => heteroKron 1 (M x a))
        (reindexState (Equiv.prodComm ιA ιB) ψ) =
      consistencyDefect μ (fun x a => heteroKron (M x a) 1) (fun x a => heteroKron 1 (N x a)) ψ := by
  classical
  refine avgOver_congr _ _ _ fun x => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : b = a
  · simp [hab]
  · simp only [if_neg hab, if_neg (Ne.symm hab)]
    rw [DistanceCalculus.consistency_term_eq_stateQForm, DistanceCalculus.consistency_term_eq_stateQForm,
      stateQForm_reindexState, reindexOp_mul, reindexOp_prodComm_heteroKron,
      reindexOp_prodComm_heteroKron, heteroKron_left_right_comm]

theorem opDistSq_smul_swappedState {X ιA ιB : Type*}
    [Fintype X] [DecidableEq X] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (μ : Distribution X) (c : X → ℂ) (M N : X → Op ιB) (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    opDistSq μ (fun x => heteroKron (M x) (1 : Op ιA)) (fun x => c x • heteroKron (N x) (1 : Op ιA))
        (reindexState (Equiv.prodComm ιA ιB) ψ) =
      opDistSq μ (fun x => heteroKron (1 : Op ιA) (M x)) (fun x => c x • heteroKron (1 : Op ιA) (N x)) ψ := by
  refine avgOver_congr _ _ _ fun x => Finset.sum_congr rfl fun _ _ => ?_
  rw [norm_applyOperatorToState_reindexState, reindexOp_sub, reindexOp_smul,
    reindexOp_prodComm_heteroKron, reindexOp_prodComm_heteroKron]

theorem opFamilyDistSq_placed_le_two_mul_consistencyDefect
    {X α ιA ιB : Type*} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (μ : Distribution X) (A : X → Measurement α ιA) (B : X → Measurement α ιB)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) :
    opFamilyDistSq μ (fun x a => heteroKron ((A x).effect a) 1)
        (fun x a => heteroKron 1 ((B x).effect a)) ψ ≤
      2 * consistencyDefect μ (fun x a => heteroKron ((A x).effect a) 1)
        (fun x a => heteroKron 1 ((B x).effect a)) ψ :=
  opFamilyDistSq_le_two_mul_consistencyDefect μ
    (fun x => DistanceCalculus.leftPlacedMeasurement (A x))
    (fun x => DistanceCalculus.rightPlacedMeasurement (B x)) ψ

theorem opFamilyDistSq_placed_le_of_consistencyDefect_le
    {X α ιA ιB : Type*} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (μ : Distribution X) (A : X → Measurement α ιA) (B : X → Measurement α ιB)
    (ψ : EuclideanSpace ℂ (ιA × ιB)) {c : ℝ}
    (h : consistencyDefect μ (fun x a => heteroKron ((A x).effect a) 1)
      (fun x a => heteroKron 1 ((B x).effect a)) ψ ≤ c) :
    opFamilyDistSq μ (fun x a => heteroKron ((A x).effect a) 1)
      (fun x a => heteroKron 1 ((B x).effect a)) ψ ≤ 2 * c :=
  (opFamilyDistSq_placed_le_two_mul_consistencyDefect μ A B ψ).trans (by linarith)

def pauliPointEdge (W : PauliKind) : PauliEdge := ⟨(.pauli W, .point W), by simp [pauliEdges]⟩

private theorem pauliWinPredicate_symm (P : AdmissibleParams)
    (q₁ q₂ : PauliQuestion P) (a b : PauliAnswer P) :
    pauliWinPredicate P q₂ q₁ b a = pauliWinPredicate P q₁ q₂ a b := by
  rcases q₁ with ⟨t₁, x₁⟩; rcases q₂ with ⟨t₂, x₂⟩
  by_cases hv : validPauliAnswer t₁ a && validPauliAnswer t₂ b
  · have hv' : (validPauliAnswer t₂ b && validPauliAnswer t₁ a) = true := by rwa [Bool.and_comm]
    by_cases ht : t₁ = t₂
    · subst ht; by_cases hab : a = b <;> simp [pauliWinPredicate, hv, hab, Ne.symm]
    · have ht' : t₂ ≠ t₁ := Ne.symm ht
      simp only [pauliWinPredicate, hv, hv', ht, ht', ↓reduceIte]
      rcases Bool.and_eq_true_iff.mp hv with ⟨hva, hvb⟩
      cases t₁ with
      | ms m₁ =>
        cases m₁ <;> cases a <;>
          first | (simp [validPauliAnswer] at hva; done) |
            (cases t₂ with
            | ms m₂ => cases m₂ <;> cases b <;>
                first | (simp [validPauliAnswer] at hvb; done) | rfl | simp [msWinPredicate_symm]
            | _ => cases b <;> first | (simp [validPauliAnswer] at hvb; done) | rfl)
      | _ =>
        cases a <;>
          first | (simp [validPauliAnswer] at hva; done) |
            (cases t₂ with
            | ms m₂ => cases m₂ <;> cases b <;> first | (simp [validPauliAnswer] at hvb; done) | rfl
            | _ => cases b <;>
                first | (simp [validPauliAnswer] at hvb; done) | rfl |
                  (dsimp only; split_ifs with h1 h2 h3
                   · subst h1; rfl
                   · exact absurd h1.symm h2
                   · exact absurd h3.symm h1
                   · rfl))
  · have hv' : (validPauliAnswer t₂ b && validPauliAnswer t₁ a) = false := by
      rw [Bool.and_comm]; exact Bool.eq_false_iff.mpr hv
    simp [pauliWinPredicate, Bool.eq_false_iff.mpr hv, hv']

def _root_.MIPStarRE.QPBT.ProjectiveSetting.swap {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) : ProjectiveSetting P ε where
  toStrategy :=
    { ιA := S.toStrategy.ιB
      ιB := S.toStrategy.ιA
      ψ := S.swappedState
      ψ_norm := norm_swappedState S
      A := S.toStrategy.B
      B := S.toStrategy.A }
  isProjective := ⟨S.isProjective.2, S.isProjective.1⟩
  win := by
    refine S.win.trans (le_of_eq ?_)
    let S' : Strategy (pauliBasisTest P) :=
      { ιA := S.toStrategy.ιB, ιB := S.toStrategy.ιA, ψ := S.swappedState,
        ψ_norm := norm_swappedState S, A := S.toStrategy.B, B := S.toStrategy.A }
    have hwt (q₁ q₂ : PauliQuestion P) (a b : PauliAnswer P) :
        outcomeWeight S' q₂ q₁ b a = outcomeWeight S.toStrategy q₁ q₂ a b := by
      change DistanceCalculus.stateQForm (reindexState (Equiv.prodComm _ _) S.toStrategy.ψ)
          (heteroKron ((S.toStrategy.B q₂).effect b) ((S.toStrategy.A q₁).effect a)) =
        DistanceCalculus.stateQForm S.toStrategy.ψ
          (heteroKron ((S.toStrategy.A q₁).effect a) ((S.toStrategy.B q₂).effect b))
      rw [stateQForm_reindexState, reindexOp_prodComm_heteroKron]
    let edgeSwap : PauliEdge ≃ PauliEdge :=
      { toFun := fun e => ⟨(e.1.2, e.1.1), by rw [Sym2.eq_swap]; exact e.2⟩
        invFun := fun e => ⟨(e.1.2, e.1.1), by rw [Sym2.eq_swap]; exact e.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    let g (T : Strategy (pauliBasisTest P)) (s : PauliEdge × PauliSpace P) : ℝ :=
      ∑ a, ∑ b,
        if pauliWinPredicate P (s.1.1.1, pauliCL P s.1.1.1 s.2)
            (s.1.1.2, pauliCL P s.1.1.2 s.2) a b = true then
          outcomeWeight T (s.1.1.1, pauliCL P s.1.1.1 s.2)
            (s.1.1.2, pauliCL P s.1.1.2 s.2) a b else 0
    have hval (T : Strategy (pauliBasisTest P)) :
        T.value = avgOver (uniformDistribution (PauliEdge × PauliSpace P)) (g T) := by
      unfold Strategy.value; exact Distribution.avgOver_map _ _ _
    change S.toStrategy.value = S'.value
    rw [hval S.toStrategy, hval S', avgOver_uniform_eq_inv_card_mul_sum,
      avgOver_uniform_eq_inv_card_mul_sum]
    refine congrArg _
      (Fintype.sum_equiv (edgeSwap.prodCongr (Equiv.refl (PauliSpace P))) _ _ fun ⟨e, z⟩ => ?_)
    dsimp only [g, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, edgeSwap]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [pauliWinPredicate_symm, hwt]; rfl

theorem win_low_degree_interchanged_explicit :
    ∀ (P : AdmissibleParams) (ε : ℝ) (S : ProjectiveSetting P ε),
      0 ≤ ε → ∀ W : PauliKind,
      consistencyDefect (linePointDist P.toLdParams)
        (fun sample a => heteroKron ((S.pointMeasOption .alice W sample.2).effect a) 1)
        (fun sample a => heteroKron 1 ((S.lineEvalMeas .bob W sample.1 sample.2).effect a))
        S.toStrategy.ψ ≤ 86 * ε := fun P ε S hε W =>
  (consistencyDefect_swappedState (linePointDist P.toLdParams)
    (fun s a => (S.pointMeasOption .alice W s.2).effect a)
    (fun s a => (S.lineEvalMeas .bob W s.1 s.2).effect a) S.toStrategy.ψ).symm.trans_le
    (win_low_degree_explicit P ε S.swap hε W)

theorem win_pauli_basis_cons_interchanged_explicit :
    ∀ (P : AdmissibleParams) (ε : ℝ) (S : ProjectiveSetting P ε),
      0 ≤ ε → ∀ W : PauliKind,
      consistencyDefect (uniformDistribution (Fin P.m → PauliScalar P))
        (fun u a => heteroKron ((S.pauliEvalMeas .alice W u).effect a) 1)
        (fun u a => heteroKron 1 ((S.pointMeas .bob W u).effect a))
        S.toStrategy.ψ ≤ 86 * ε := fun P ε S hε W =>
  (consistencyDefect_swappedState (uniformDistribution (Fin P.m → PauliScalar P))
    (fun u a => (S.pauliEvalMeas .alice W u).effect a)
    (fun u a => (S.pointMeas .bob W u).effect a) S.toStrategy.ψ).symm.trans_le
    (win_pauli_basis_cons_explicit P ε S.swap hε W)

end WinImplications

end

end MIPStarRE.QPBT
