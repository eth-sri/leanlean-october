module

public import QPBT.Observables.LineMeasurement
public import QPBT.Observables.PointConsistency

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum

noncomputable section

namespace ProjectiveSetting

variable {P : AdmissibleParams} {ε : ℝ}

theorem place_AA'_eq (S : ProjectiveSetting P ε) (O : Op (S.ExpandedLocalSpace Placement.AA'.side)) :
    S.place .AA' O = reindexOp (aaBaBipartition P S.toStrategy.ιA S.toStrategy.ιB)
      (heteroKron O (1 : Op ((S.toStrategy.ιB × PauliRegister P) × (PauliRegister P × PauliRegister P)))) :=
  (reindexOp_aaBaBipartition_left S O).symm

theorem place_BA''_eq (S : ProjectiveSetting P ε) (O : Op (S.ExpandedLocalSpace Placement.BA''.side)) :
    S.place .BA'' O = reindexOp (aaBaBipartition P S.toStrategy.ιA S.toStrategy.ιB)
      (heteroKron (1 : Op (S.toStrategy.ιA × PauliRegister P))
        (heteroKron O (1 : Op (PauliRegister P × PauliRegister P)))) :=
  (reindexOp_aaBaBipartition_right S O).symm

theorem place_AB''_eq (S : ProjectiveSetting P ε) (O : Op (S.ExpandedLocalSpace Placement.AB''.side)) :
    S.place .AB'' O = reindexOp (abBbBipartition P S.toStrategy.ιA S.toStrategy.ιB)
      (heteroKron O (1 : Op ((S.toStrategy.ιB × PauliRegister P) × (PauliRegister P × PauliRegister P)))) :=
  (reindexOp_abBbBipartition_left S O).symm

theorem place_BB'_eq (S : ProjectiveSetting P ε) (O : Op (S.ExpandedLocalSpace Placement.BB'.side)) :
    S.place .BB' O = reindexOp (abBbBipartition P S.toStrategy.ιA S.toStrategy.ιB)
      (heteroKron (1 : Op (S.toStrategy.ιA × PauliRegister P))
        (heteroKron O (1 : Op (PauliRegister P × PauliRegister P)))) :=
  (reindexOp_abBbBipartition_right S O).symm

theorem reindexOp_conjTranspose {ι κ : Type*} (e : ι ≃ κ) (M : Op κ) :
    reindexOp e Mᴴ = (reindexOp e M)ᴴ := by ext i j; rfl

theorem reindexOp_nonneg {ι κ : Type*} [Finite ι] [Finite κ] (e : ι ≃ κ) {M : Op κ} (hM : 0 ≤ M) :
    0 ≤ reindexOp e M := by
  letI := Fintype.ofFinite ι; letI := Fintype.ofFinite κ
  exact Matrix.nonneg_iff_posSemidef.mpr ((Matrix.nonneg_iff_posSemidef.mp hM).submatrix e.symm.symm)

set_option synthInstance.maxSize 400 in
theorem place_mul (S : ProjectiveSetting P ε) (p : Placement) (A B : Op (S.ExpandedLocalSpace p.side)) :
    S.place p (A * B) = S.place p A * S.place p B := by
  classical
  cases p
  · rw [place_AA'_eq, place_AA'_eq, place_AA'_eq, ← WinImplications.reindexOp_mul, heteroKron_mul, mul_one]
  · rw [place_BA''_eq, place_BA''_eq, place_BA''_eq, ← WinImplications.reindexOp_mul, heteroKron_mul, heteroKron_mul, mul_one, mul_one]
  · rw [place_BB'_eq, place_BB'_eq, place_BB'_eq, ← WinImplications.reindexOp_mul, heteroKron_mul, heteroKron_mul, mul_one, mul_one]
  · rw [place_AB''_eq, place_AB''_eq, place_AB''_eq, ← WinImplications.reindexOp_mul, heteroKron_mul, mul_one]

theorem place_one (S : ProjectiveSetting P ε) (p : Placement) :
    S.place p (1 : Op (S.ExpandedLocalSpace p.side)) = 1 := by
  ext i j; cases p <;> · simp only [ProjectiveSetting.place, Matrix.one_apply, Prod.ext_iff]; split_ifs <;> simp_all

theorem place_finsetSum (S : ProjectiveSetting P ε) (p : Placement) {γ : Type*}
    (s : Finset γ) (O : γ → Op (S.ExpandedLocalSpace p.side)) :
    S.place p (∑ x ∈ s, O x) = ∑ x ∈ s, S.place p (O x) :=
  S.place_finset_sum p s O

theorem place_conjTranspose (S : ProjectiveSetting P ε) (p : Placement) (A : Op (S.ExpandedLocalSpace p.side)) :
    S.place p Aᴴ = (S.place p A)ᴴ := by
  cases p
  · rw [place_AA'_eq, place_AA'_eq, ← reindexOp_conjTranspose, WinImplications.heteroKron_conjTranspose, Matrix.conjTranspose_one]
  · rw [place_BA''_eq, place_BA''_eq, ← reindexOp_conjTranspose, WinImplications.heteroKron_conjTranspose, WinImplications.heteroKron_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_one]
  · rw [place_BB'_eq, place_BB'_eq, ← reindexOp_conjTranspose, WinImplications.heteroKron_conjTranspose, WinImplications.heteroKron_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_one]
  · rw [place_AB''_eq, place_AB''_eq, ← reindexOp_conjTranspose, WinImplications.heteroKron_conjTranspose, Matrix.conjTranspose_one]

set_option synthInstance.maxSize 400 in
theorem place_nonneg (S : ProjectiveSetting P ε) (p : Placement) {A : Op (S.ExpandedLocalSpace p.side)} (hA : 0 ≤ A) :
    0 ≤ S.place p A := by
  classical
  cases p
  · rw [place_AA'_eq]; exact reindexOp_nonneg _ (kronecker_nonneg hA Matrix.PosSemidef.one.nonneg)
  · rw [place_BA''_eq]; exact reindexOp_nonneg _ (kronecker_nonneg Matrix.PosSemidef.one.nonneg (kronecker_nonneg hA Matrix.PosSemidef.one.nonneg))
  · rw [place_BB'_eq]; exact reindexOp_nonneg _ (kronecker_nonneg Matrix.PosSemidef.one.nonneg (kronecker_nonneg hA Matrix.PosSemidef.one.nonneg))
  · rw [place_AB''_eq]; exact reindexOp_nonneg _ (kronecker_nonneg hA Matrix.PosSemidef.one.nonneg)

theorem place_le_one (S : ProjectiveSetting P ε) (p : Placement) {A : Op (S.ExpandedLocalSpace p.side)} (hA : A ≤ 1) :
    S.place p A ≤ 1 := by
  have h := S.place_nonneg p (sub_nonneg.mpr hA); rw [place_sub, place_one] at h; exact sub_nonneg.mp h

theorem place_conjTranspose_mul_self_le_one (S : ProjectiveSetting P ε) (p : Placement)
    {E : Op (S.ExpandedLocalSpace p.side)} (hE : IsProj E) :
    (S.place p E)ᴴ * S.place p E ≤ 1 := by
  rw [← place_conjTranspose, ← place_mul, hE.isSelfAdjoint.isHermitian.eq, hE.isIdempotentElem.eq]
  exact S.place_le_one p (sub_nonneg.mp hE.one_sub.nonneg)

set_option synthInstance.maxSize 400 in
theorem place_comm (S : ProjectiveSetting P ε) (p₁ p₂ : Placement) (h : p₁.IsOpposite p₂)
    (A : Op (S.ExpandedLocalSpace p₁.side)) (B : Op (S.ExpandedLocalSpace p₂.side)) :
    S.place p₁ A * S.place p₂ B = S.place p₂ B * S.place p₁ A := by
  classical
  cases p₁ <;> cases p₂ <;> simp only [Placement.IsOpposite] at h
  · rw [place_AA'_eq, place_BA''_eq, ← WinImplications.reindexOp_mul, ← WinImplications.reindexOp_mul]; simp only [heteroKron_mul, one_mul, mul_one]
  · rw [place_AA'_eq, place_BA''_eq, ← WinImplications.reindexOp_mul, ← WinImplications.reindexOp_mul]; simp only [heteroKron_mul, one_mul, mul_one]
  · rw [place_AB''_eq, place_BB'_eq, ← WinImplications.reindexOp_mul, ← WinImplications.reindexOp_mul]; simp only [heteroKron_mul, one_mul, mul_one]
  · rw [place_AB''_eq, place_BB'_eq, ← WinImplications.reindexOp_mul, ← WinImplications.reindexOp_mul]; simp only [heteroKron_mul, one_mul, mul_one]

def placedMeasurement (S : ProjectiveSetting P ε) (p : Placement) {α : Type*} [Fintype α]
    (M : Measurement α (S.ExpandedLocalSpace p.side)) :
    Measurement α (SixReg P S.toStrategy.ιA S.toStrategy.ιB) :=
  Measurement.ofSumEqOne (fun a => S.place p (M.effect a)) (fun a => S.place_nonneg p (M.pos a))
    (by rw [← place_finsetSum, M.sum_eq_one, place_one])

@[simp] theorem placedMeasurement_effect (S : ProjectiveSetting P ε) (p : Placement) {α : Type*} [Fintype α]
    (M : Measurement α (S.ExpandedLocalSpace p.side)) (a : α) :
    (S.placedMeasurement p M).effect a = S.place p (M.effect a) := rfl

theorem placedMeasurement_isProjective (S : ProjectiveSetting P ε) (p : Placement) {α : Type*} [Fintype α]
    (M : Measurement α (S.ExpandedLocalSpace p.side)) (hM : MIPStarRE.QPBT.Measurement.IsProjective M) :
    MIPStarRE.QPBT.Measurement.IsProjective (S.placedMeasurement p M) := fun a =>
  isStarProjection_iff'.2 ⟨by change S.place p (M.effect a) * S.place p (M.effect a) = S.place p (M.effect a)
                              rw [← place_mul, (hM a).isIdempotentElem.eq],
    by change star (S.place p (M.effect a)) = S.place p (M.effect a)
       rw [Matrix.star_eq_conjTranspose, ← place_conjTranspose, (hM a).isSelfAdjoint.isHermitian.eq]⟩

def eprCrossSwap (P : AdmissibleParams) (ιA ιB : Type*) : SixReg P ιA ιB ≃ SixReg P ιA ιB where
  toFun := fun ⟨⟨a, a', a''⟩, b, b', b''⟩ => ((a, (b'', b')), (b, (a'', a')))
  invFun := fun ⟨⟨a, a', a''⟩, b, b', b''⟩ => ((a, (b'', b')), (b, (a'', a')))
  left_inv := by rintro ⟨⟨a, a', a''⟩, b, b', b''⟩; rfl
  right_inv := by rintro ⟨⟨a, a', a''⟩, b, b', b''⟩; rfl

theorem reindexState_eprCrossSwap_psiHat (S : ProjectiveSetting P ε) :
    reindexState (eprCrossSwap P S.toStrategy.ιA S.toStrategy.ιB) S.psiHat = S.psiHat := by
  have hsw (x y : PauliRegister P) :
      (eprState (PauliRegister P)).ofLp (x, y) = (eprState (PauliRegister P)).ofLp (y, x) := by
    change (if x = y then (Real.sqrt (Fintype.card (PauliRegister P) : ℝ) : ℂ)⁻¹ else 0) =
      (if y = x then (Real.sqrt (Fintype.card (PauliRegister P) : ℝ) : ℂ)⁻¹ else 0)
    by_cases h : x = y <;> simp [h, eq_comm]
  ext ⟨⟨a, a', a''⟩, b, b', b''⟩
  change S.toStrategy.ψ.ofLp (a, b) * (eprState (PauliRegister P)).ofLp (b'', b') * (eprState (PauliRegister P)).ofLp (a'', a') =
    S.toStrategy.ψ.ofLp (a, b) * (eprState (PauliRegister P)).ofLp (a', a'') * (eprState (PauliRegister P)).ofLp (b', b'')
  rw [hsw b'' b', hsw a'' a']; ring

theorem norm_place_AB''_eq_norm_place_AA' (S : ProjectiveSetting P ε) (O : Op (S.ExpandedLocalSpace .alice)) :
    ‖applyOperatorToState (S.place .AB'' O) S.psiHat‖ = ‖applyOperatorToState (S.place .AA' O) S.psiHat‖ := by
  conv_lhs => rw [← reindexState_eprCrossSwap_psiHat S]
  rw [WinImplications.norm_applyOperatorToState_reindexState, show reindexOp (eprCrossSwap P _ _) (S.place .AB'' O) = S.place .AA' O by
    ext ⟨⟨a, a', a''⟩, b, b', b''⟩ ⟨⟨c, c', c''⟩, d, d', d''⟩
    simp only [reindexOp, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, place, eprCrossSwap, Equiv.coe_fn_mk, Matrix.one_apply]; ring!]

theorem norm_place_BB'_eq_norm_place_BA'' (S : ProjectiveSetting P ε) (O : Op (S.ExpandedLocalSpace .bob)) :
    ‖applyOperatorToState (S.place .BB' O) S.psiHat‖ = ‖applyOperatorToState (S.place .BA'' O) S.psiHat‖ := by
  conv_lhs => rw [← reindexState_eprCrossSwap_psiHat S]
  rw [WinImplications.norm_applyOperatorToState_reindexState, show reindexOp (eprCrossSwap P _ _) (S.place .BB' O) = S.place .BA'' O by
    ext ⟨⟨a, a', a''⟩, b, b', b''⟩ ⟨⟨c, c', c''⟩, d, d', d''⟩
    simp only [reindexOp, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, place, eprCrossSwap, Equiv.coe_fn_mk, Matrix.one_apply]; ring!]

theorem opFamilyDistSq_place_AB''_eq_AA' {X α : Type*} [Fintype α] (S : ProjectiveSetting P ε)
    (μ : Distribution X) (A B : X → α → Op (S.ExpandedLocalSpace .alice)) :
    opFamilyDistSq μ (fun x a => S.place .AB'' (A x a)) (fun x a => S.place .AB'' (B x a)) S.psiHat =
      opFamilyDistSq μ (fun x a => S.place .AA' (A x a)) (fun x a => S.place .AA' (B x a)) S.psiHat :=
  avgOver_congr _ _ _ fun x => Finset.sum_congr rfl fun a _ => by
    rw [← place_sub, ← place_sub, norm_place_AB''_eq_norm_place_AA']

theorem opFamilyDistSq_place_BB'_eq_BA'' {X α : Type*} [Fintype α] (S : ProjectiveSetting P ε)
    (μ : Distribution X) (A B : X → α → Op (S.ExpandedLocalSpace .bob)) :
    opFamilyDistSq μ (fun x a => S.place .BB' (A x a)) (fun x a => S.place .BB' (B x a)) S.psiHat =
      opFamilyDistSq μ (fun x a => S.place .BA'' (A x a)) (fun x a => S.place .BA'' (B x a)) S.psiHat :=
  avgOver_congr _ _ _ fun x => Finset.sum_congr rfl fun a _ => by
    rw [← place_sub, ← place_sub, norm_place_BB'_eq_norm_place_BA'']

end ProjectiveSetting

end

end MIPStarRE.QPBT
