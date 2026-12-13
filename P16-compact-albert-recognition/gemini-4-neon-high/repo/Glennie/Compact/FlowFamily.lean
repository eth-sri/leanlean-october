module
public import Glennie.Compact.InnerDerivation
public import Glennie.Compact.NativeDictionary
public import Glennie.Automorphism
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section
namespace Glennie.Compact.FlowFamily
open Glennie.Compact.NativeDictionary
noncomputable section
set_option autoImplicit false

abbrev C27 := Fin 27 → ℝ

def toCoord (D : Albert →ₗ[ℝ] Albert) : C27 →L[ℝ] C27 :=
  LinearMap.toContinuousLinearMap (extEquiv.symm.toLinearMap ∘ₗ D ∘ₗ extEquiv.toLinearMap)

private theorem toCoord_apply (D : Albert →ₗ[ℝ] Albert) (a : C27) :
    toCoord D a = extEquiv.symm (D (extEquiv a)) := rfl

def prodC : C27 →L[ℝ] C27 →L[ℝ] C27 :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    ((jordanLinear.compl₁₂ extEquiv.toLinearMap extEquiv.toLinearMap).compr₂ extEquiv.symm.toLinearMap))

private theorem prodC_apply (a b : C27) :
    prodC a b = extEquiv.symm (jordan (extEquiv a) (extEquiv b)) := rfl

def traceC : C27 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (traceLinear ∘ₗ extEquiv.toLinearMap)

private theorem traceC_apply (a : C27) : traceC a = trace (extEquiv a) := rfl

def flowC (D : Albert →ₗ[ℝ] Albert) (t : ℝ) : C27 →L[ℝ] C27 := NormedSpace.exp (t • toCoord D)
def flowInvC (D : Albert →ₗ[ℝ] Albert) (t : ℝ) : C27 →L[ℝ] C27 := NormedSpace.exp (t • -toCoord D)

private theorem flowC_mul_inv (D : Albert →ₗ[ℝ] Albert) (t : ℝ) :
    flowC D t * flowInvC D t = 1 := by
  let +nondep : NormedAlgebra ℚ (C27 →L[ℝ] C27) := .restrictScalars ℚ ℝ _
  have hc : Commute (t • toCoord D) (t • -toCoord D) :=
    (((Commute.refl (toCoord D)).neg_right).smul_left t).smul_right t
  rw [flowC, flowInvC, ← NormedSpace.exp_add_of_commute hc, ← smul_add, add_neg_cancel,
    smul_zero, NormedSpace.exp_zero]

private theorem flowInv_mul_flowC (D : Albert →ₗ[ℝ] Albert) (t : ℝ) :
    flowInvC D t * flowC D t = 1 := by
  let +nondep : NormedAlgebra ℚ (C27 →L[ℝ] C27) := .restrictScalars ℚ ℝ _
  have hc : Commute (t • -toCoord D) (t • toCoord D) :=
    (((Commute.refl (toCoord D)).neg_left).smul_left t).smul_right t
  rw [flowC, flowInvC, ← NormedSpace.exp_add_of_commute hc, ← smul_add, neg_add_cancel,
    smul_zero, NormedSpace.exp_zero]

private theorem hasDerivAt_flowC_apply (D : Albert →ₗ[ℝ] Albert) (c : C27) (t : ℝ) :
    HasDerivAt (fun s => flowC D s c) (toCoord D (flowC D t c)) t :=
  ((hasDerivAt_exp_smul_const' (toCoord D) t).clm_apply (hasDerivAt_const t c)).congr_deriv
    (by rw [mul_apply_eq_comp, map_zero, add_zero]; rfl)

def flowAut (D : Albert →ₗ[ℝ] Albert) (hD : IsJordanDerivation D) (hT : TraceFree D) :
    CompactAutomorphism where
  equiv := LinearEquiv.ofLinearMap
    (extEquiv.toLinearMap ∘ₗ (flowC D 1 : C27 →ₗ[ℝ] C27) ∘ₗ extEquiv.symm.toLinearMap)
    (extEquiv.toLinearMap ∘ₗ (flowInvC D 1 : C27 →ₗ[ℝ] C27) ∘ₗ extEquiv.symm.toLinearMap)
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
        ContinuousLinearMap.coe_coe, LinearEquiv.symm_apply_apply]
      rw [← mul_apply_eq_comp, flowC_mul_inv, one_apply_eq_self, LinearEquiv.apply_symm_apply])
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
        ContinuousLinearMap.coe_coe, LinearEquiv.symm_apply_apply]
      rw [← mul_apply_eq_comp, flowInv_mul_flowC, one_apply_eq_self, LinearEquiv.apply_symm_apply])
  map_jordan x y := by
    have hleib (a b : C27) : toCoord D (prodC a b) = prodC (toCoord D a) b + prodC a (toCoord D b) := by
      have h := hD (extEquiv a) (extEquiv b)
      simp only [toCoord_apply, prodC_apply, LinearEquiv.apply_symm_apply, h, map_add]
    have hprod (a b : C27) : flowC D 1 (prodC a b) = prodC (flowC D 1 a) (flowC D 1 b) := by
      have hd (s : ℝ) : HasDerivAt (fun r => flowInvC D r (prodC (flowC D r a) (flowC D r b))) 0 s := by
        have hw := (prodC.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_flowC_apply D a s)).clm_apply
          (hasDerivAt_flowC_apply D b s)
        exact ((hasDerivAt_exp_smul_const (-toCoord D) s).clm_apply hw).congr_deriv (by
          simp only [Function.comp_apply]
          rw [mul_apply_eq_comp, neg_apply, ← map_add, ← hleib, neg_add_cancel, map_zero])
      have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) 1 0
      have hz1 : flowC D 0 = 1 := by simp [flowC]
      have hz2 : flowInvC D 0 = 1 := by simp [flowInvC]
      simp only [hz1, hz2, one_apply_eq_self] at hc
      have h2 := congrArg (flowC D 1) hc
      rw [← mul_apply_eq_comp, flowC_mul_inv, one_apply_eq_self] at h2
      exact h2.symm
    have hps : prodC (extEquiv.symm x) (extEquiv.symm y) = extEquiv.symm (jordan x y) := by
      simp only [prodC_apply, LinearEquiv.apply_symm_apply]
    change extEquiv (flowC D 1 (extEquiv.symm (jordan x y))) =
      jordan (extEquiv (flowC D 1 (extEquiv.symm x))) (extEquiv (flowC D 1 (extEquiv.symm y)))
    rw [← hps, hprod, prodC_apply, LinearEquiv.apply_symm_apply]
  map_trace x := by
    have hd (s : ℝ) : HasDerivAt (fun r => traceC (flowC D r (extEquiv.symm x))) 0 s :=
      (traceC.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_flowC_apply D (extEquiv.symm x) s)).congr_deriv
        (by rw [traceC_apply, toCoord_apply, LinearEquiv.apply_symm_apply, hT])
    have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) 1 0
    simp only [flowC, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, traceC_apply,
      LinearEquiv.apply_symm_apply] at hc
    exact hc

def spanCoord {k : ℕ} (D : Fin k → Albert →ₗ[ℝ] Albert) :
    (Fin k → ℝ) →L[ℝ] (C27 →L[ℝ] C27) :=
  ∑ n, (ContinuousLinearMap.proj n : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (toCoord (D n))

def spanDer {k : ℕ} (D : Fin k → Albert →ₗ[ℝ] Albert) (s : Fin k → ℝ) :
    Albert →ₗ[ℝ] Albert := ∑ n, s n • D n

private theorem toCoord_spanDer {k : ℕ} (D : Fin k → Albert →ₗ[ℝ] Albert) (s : Fin k → ℝ) :
    toCoord (spanDer D s) = spanCoord D s :=
  ContinuousLinearMap.ext fun a => by
    simp only [toCoord_apply, spanDer, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
      map_smul, spanCoord, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]

def familyC {k : ℕ} (D : Fin k → Albert →ₗ[ℝ] Albert) (s : Fin k → ℝ) : C27 →L[ℝ] C27 :=
  NormedSpace.exp (spanCoord D s)

def familyAut {k : ℕ} (D : Fin k → Albert →ₗ[ℝ] Albert)
    (hD : ∀ n, IsJordanDerivation (D n)) (hT : ∀ n, TraceFree (D n)) (s : Fin k → ℝ) :
    CompactAutomorphism :=
  flowAut (spanDer D s)
    (IsJordanDerivation.sum Finset.univ _ fun n _ => (hD n).smul _)
    (TraceFree.sum Finset.univ _ fun n _ => (hT n).smul _)

private theorem familyAut_apply {k : ℕ} (D : Fin k → Albert →ₗ[ℝ] Albert)
    (hD : ∀ n, IsJordanDerivation (D n)) (hT : ∀ n, TraceFree (D n)) (s : Fin k → ℝ) (x : Albert) :
    (familyAut D hD hT s).equiv x = extEquiv (familyC D s (extEquiv.symm x)) := by
  change extEquiv (flowC (spanDer D s) 1 (extEquiv.symm x)) = _
  rw [flowC, one_smul, toCoord_spanDer]; rfl

def movedFrame {k : ℕ} (D : Fin 3 → Fin k → Albert →ₗ[ℝ] Albert)
    (hD : ∀ a n, IsJordanDerivation (D a n)) (hT : ∀ a n, TraceFree (D a n))
    (T : Fin 3 → Fin 3 → Albert) (a : Fin 3) (s : Fin k → ℝ) : Fin 3 → Albert :=
  fun i => (familyAut (D a) (hD a) (hT a) s).equiv (T a i)

theorem movedFrame_frame {k : ℕ} (D : Fin 3 → Fin k → Albert →ₗ[ℝ] Albert)
    (hD : ∀ a n, IsJordanDerivation (D a n)) (hT : ∀ a n, TraceFree (D a n))
    (T : Fin 3 → Fin 3 → Albert) (a : Fin 3) (hF : Frame (T a)) (s : Fin k → ℝ) :
    Frame (movedFrame D hD hT T a s) := (familyAut (D a) (hD a) (hT a) s).map_frame (T a) hF

theorem movedFrame_zero {k : ℕ} (D : Fin 3 → Fin k → Albert →ₗ[ℝ] Albert)
    (hD : ∀ a n, IsJordanDerivation (D a n)) (hT : ∀ a n, TraceFree (D a n))
    (T : Fin 3 → Fin 3 → Albert) (a : Fin 3) : movedFrame D hD hT T a 0 = T a := funext fun i => by
  show (familyAut (D a) (hD a) (hT a) 0).equiv (T a i) = T a i
  rw [familyAut_apply, familyC, map_zero, NormedSpace.exp_zero, one_apply_eq_self,
    LinearEquiv.apply_symm_apply]

theorem continuous_movedFrame_coord {k : ℕ} (D : Fin 3 → Fin k → Albert →ₗ[ℝ] Albert)
    (hD : ∀ a n, IsJordanDerivation (D a n)) (hT : ∀ a n, TraceFree (D a n))
    (T : Fin 3 → Fin 3 → Albert) (a i : Fin 3) :
    Continuous fun s : Fin k → ℝ => extEquiv.symm (movedFrame D hD hT T a s i) := by
  have heq : (fun s => extEquiv.symm (movedFrame D hD hT T a s i)) =
      fun s => familyC (D a) s (extEquiv.symm (T a i)) := funext fun s => by
    show extEquiv.symm ((familyAut (D a) (hD a) (hT a) s).equiv (T a i)) = _
    rw [familyAut_apply, LinearEquiv.symm_apply_apply]
  rw [heq]
  let +nondep : NormedAlgebra ℚ (C27 →L[ℝ] C27) := .restrictScalars ℚ ℝ _
  exact (NormedSpace.exp_continuous.comp (spanCoord (D a)).continuous).clm_apply continuous_const

def movedLedgerDeriv {k : ℕ} (D : Fin 3 → Fin k → Albert →ₗ[ℝ] Albert)
    (T : Fin 3 → Fin 3 → Albert) (i j l : Fin 3) : (Fin k → ℝ) →L[ℝ] ℝ :=
  traceC.comp ((prodC (prodC (extEquiv.symm (T 0 i)) (extEquiv.symm (T 1 j)))).comp
      ((spanCoord (D 2)).flip (extEquiv.symm (T 2 l))) +
    (prodC.comp ((prodC (extEquiv.symm (T 0 i))).comp
        ((spanCoord (D 1)).flip (extEquiv.symm (T 1 j))) +
      (prodC.comp ((spanCoord (D 0)).flip (extEquiv.symm (T 0 i)))).flip
        (extEquiv.symm (T 1 j)))).flip (extEquiv.symm (T 2 l)))

def partnerIndex : Fin 20 → Fin 27 :=
  ![3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 11, 12, 13, 14]

def contextIndex : Fin 20 → Fin 3 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]

def rowIndex : Fin 20 → Fin 3 × Fin 3 × Fin 3 :=
  ![(0,0,0), (0,0,1), (0,0,2), (0,1,0), (0,1,1), (0,1,2), (0,2,0), (0,2,1), (1,0,0), (1,0,1),
    (1,0,2), (1,1,0), (1,1,1), (1,1,2), (1,2,0), (1,2,1), (2,0,0), (2,0,1), (2,1,0), (2,1,1)]

def direction (n : Fin 20) : Albert →ₗ[ℝ] Albert :=
  innerDerLinear (extDecode (extUnit 1)) (extDecode (extUnit (partnerIndex n)))

def contextDirection (a : Fin 3) (n : Fin 20) : Albert →ₗ[ℝ] Albert :=
  if a = contextIndex n then direction n else 0

theorem contextDirection_isJordanDerivation (a : Fin 3) (n : Fin 20) :
    IsJordanDerivation (contextDirection a n) := by
  unfold contextDirection; split_ifs
  · exact isJordanDerivation_innerDerLinear _ _
  · exact .zero

theorem contextDirection_traceFree (a : Fin 3) (n : Fin 20) :
    TraceFree (contextDirection a n) := by
  unfold contextDirection; split_ifs
  · exact traceFree_innerDerLinear _ _
  · exact .zero

def atomTangent (T : Fin 3 → Fin 3 → Albert) (n : Fin 20) (a i : Fin 3) : Albert :=
  if a = contextIndex n then direction n (T a i) else 0

def jacobianEntry (T : Fin 3 → Fin 3 → Albert) (r n : Fin 20) : ℝ :=
  trace (jordan (jordan (atomTangent T n 0 (rowIndex r).1) (T 1 (rowIndex r).2.1)) (T 2 (rowIndex r).2.2) +
    jordan (jordan (T 0 (rowIndex r).1) (atomTangent T n 1 (rowIndex r).2.1)) (T 2 (rowIndex r).2.2) +
    jordan (jordan (T 0 (rowIndex r).1) (T 1 (rowIndex r).2.1)) (atomTangent T n 2 (rowIndex r).2.2))

def rowLedger (T : Fin 3 → Fin 3 → Albert) (s : Fin 20 → ℝ) : Fin 20 → ℝ := fun r =>
  ledger (movedFrame contextDirection contextDirection_isJordanDerivation contextDirection_traceFree T 0 s)
    (movedFrame contextDirection contextDirection_isJordanDerivation contextDirection_traceFree T 1 s)
    (movedFrame contextDirection contextDirection_isJordanDerivation contextDirection_traceFree T 2 s)
    (rowIndex r).1 (rowIndex r).2.1 (rowIndex r).2.2

def rowLedgerDeriv (T : Fin 3 → Fin 3 → Albert) : (Fin 20 → ℝ) →L[ℝ] (Fin 20 → ℝ) :=
  ContinuousLinearMap.pi fun r =>
    movedLedgerDeriv contextDirection T (rowIndex r).1 (rowIndex r).2.1 (rowIndex r).2.2

theorem hasStrictFDerivAt_rowLedger (T : Fin 3 → Fin 3 → Albert) :
    HasStrictFDerivAt (rowLedger T) (rowLedgerDeriv T) 0 := by
  have hfC {k : ℕ} (D : Fin k → Albert →ₗ[ℝ] Albert) (v : C27) :
      HasStrictFDerivAt (fun s => familyC D s v) ((spanCoord D).flip v) 0 := by
    have hexp : HasStrictFDerivAt (NormedSpace.exp : (C27 →L[ℝ] C27) → (C27 →L[ℝ] C27))
        (1 : (C27 →L[ℝ] C27) →L[ℝ] (C27 →L[ℝ] C27)) (spanCoord D 0) := by
      rw [map_zero]; exact hasStrictFDerivAt_exp_zero
    have hf : HasStrictFDerivAt (familyC D) (spanCoord D) 0 :=
      (hexp.comp (0 : Fin k → ℝ) (spanCoord D).hasStrictFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun h => by rw [ContinuousLinearMap.comp_apply, one_apply_eq_self])
    exact (hf.clm_apply (hasStrictFDerivAt_const v 0)).congr_fderiv
      (by rw [ContinuousLinearMap.comp_zero, zero_add])
  refine hasStrictFDerivAt_pi'.2 fun r => ?_
  rw [rowLedgerDeriv, ContinuousLinearMap.proj_pi]
  have h0 := hfC (contextDirection 0) (extEquiv.symm (T 0 (rowIndex r).1))
  have h1 := hfC (contextDirection 1) (extEquiv.symm (T 1 (rowIndex r).2.1))
  have h2 := hfC (contextDirection 2) (extEquiv.symm (T 2 (rowIndex r).2.2))
  have hc := traceC.hasStrictFDerivAt.comp (0 : Fin 20 → ℝ)
    ((prodC.hasStrictFDerivAt.comp (0 : Fin 20 → ℝ)
      ((prodC.hasStrictFDerivAt.comp (0 : Fin 20 → ℝ) h0).clm_apply h1)).clm_apply h2)
  have hf0 (a : Fin 3) (v : C27) : familyC (contextDirection a) 0 v = v := by
    rw [familyC, map_zero, NormedSpace.exp_zero, one_apply_eq_self]
  simp only [hf0] at hc
  have hfun : (fun s => rowLedger T s r) = fun s =>
      traceC (prodC (prodC (familyC (contextDirection 0) s (extEquiv.symm (T 0 (rowIndex r).1)))
        (familyC (contextDirection 1) s (extEquiv.symm (T 1 (rowIndex r).2.1))))
        (familyC (contextDirection 2) s (extEquiv.symm (T 2 (rowIndex r).2.2)))) :=
    funext fun s => by
      simp only [rowLedger, ledger, movedFrame, familyAut_apply, traceC_apply, prodC_apply,
        LinearEquiv.apply_symm_apply]
  rw [hfun]; exact hc

theorem rowLedgerDeriv_single (T : Fin 3 → Fin 3 → Albert) (r n : Fin 20) :
    rowLedgerDeriv T (Pi.single n 1) r = jacobianEntry T r n := by
  have hsd (a : Fin 3) (x : Albert) :
      spanDer (contextDirection a) (Pi.single n 1) x = contextDirection a n x := by
    rw [spanDer, LinearMap.sum_apply, Finset.sum_eq_single n]
    · simp
    · intro m _ hm; simp [Pi.single_eq_of_ne hm]
    · intro hn; exact absurd (Finset.mem_univ n) hn
  have hca (a : Fin 3) (i : Fin 3) : contextDirection a n (T a i) = atomTangent T n a i := by
    unfold contextDirection atomTangent; split_ifs <;> rfl
  rw [rowLedgerDeriv, ContinuousLinearMap.pi_apply, movedLedgerDeriv, jacobianEntry, trace_add, trace_add]
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.flip_apply, map_add,
    ← toCoord_spanDer, toCoord_apply, traceC_apply, prodC_apply, LinearEquiv.apply_symm_apply,
    hsd, hca]; ring

end
end Glennie.Compact.FlowFamily
