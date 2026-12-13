module

public import OAI.NumberTheory.DirichletL.Reflection.IdealBridge
public import OAI.NumberTheory.DirichletL.Reflection.Norms
public import OAI.NumberTheory.DirichletL.Reflection.FrozenSplit

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseReflectedPhase
open scoped Classical
open CubicEisenstein CompletedGauss LocalReflectionBrackets InverseMoment
variable {ι : Type*} [Fintype ι] {p : ι → Eis} {N a c : Eis} {mode : Bool}

noncomputable local instance coefficientFinite (P : EisIdeal) [P.IsMaximal] : Fintype <| Eis ⧸ P := Fintype.ofFinite _

section
variable [MaximalSpans p]

section
variable (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)
  (hp : ∀ i, p i ≠ 0) (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (j : ι → ℕ)

def sourceRowPhase (R F : Finset ι) (u : Eisˣ) (m : ℕ) : ℂ :=
  residualWithFrozen hp hg c R F * ramifiedBlock hg (fun _ => 1) R
    (sourcePhaseUnit s.index s.phaseUpperUnit u) (sourcePhaseExponent s.index m) * frozenArgument hg j F (∏ i ∈ R, p i)

def sourceSlotPhase (S F : Finset ι) (u : Eisˣ) (m : ℕ) : ℂ :=
  markedWithFrozen hp hg c S F * ramifiedBlock hg (fun _ => 0) S
    (sourcePhaseUnit s.index s.phaseUpperUnit u) (sourcePhaseExponent s.index m) * frozenArgument hg j F (∏ i ∈ S, p i)

end

variable (D : ControlledStratumArithmetic p N a c mode)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)

section
variable (hp : ∀ i, p i ≠ 0) (hc : c ≠ 0) (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (j : ι → ℕ)
  (F : Finset ι) (u : Eisˣ) (m : ℕ)

def sourceFrozenPhase : ℂ :=
  star D.fixedFactor * frozenCore hp hg c j F * ramifiedBlock hg j F
    (sourcePhaseUnit s.index s.phaseUpperUnit u) (sourcePhaseExponent s.index m)

def sourceColumn (n b : EisIdeal) : ℂ :=
  fixedCuspArrayWithPhase s.index u
    (s.reflectionStaticPhase c hc (Ideal.Quotient.mk _ <| -(D.matrix (fun _ => 1) 1 1)*D.U)
      (s.modelDualNumerator u) u) m n b *
  ∏ i ∈ F, bracket (actualSextic ⟮p i⟯ <| hg i) (j i)
    (Ideal.Quotient.mk _ <| primaryGenerator n*primaryGenerator b^3)

end

theorem mixed_coefficient_hybrid
    (hp : ∀ i, p i ≠ 0) (hc : c ≠ 0) (hg : ∀ i, λ₀ ∉ ⟮p i⟯)
    (hcop : CoprimeSpans p)
    (hprimary : ∀ i, λ₀^2 ∣ p i-1) (R S F : Finset ι)
    (hRS : Disjoint R S) (hF : Disjoint (R ∪ S) F) (hu : R ∪ S ∪ F = Finset.univ)
    (j : ι → ℕ) (hRj : ∀ i ∈ R, j i = 1)
    (hR : CanonicalQuadraticSieve.Admissible <| ∏ i ∈ R, ⟮p i⟯)
    (u : Eisˣ) (m : ℕ) (n b : EisIdeal) (hb : primaryGenerator b ≠ 0) :
    s.amplitude u m n b *
      (star D.fixedFactor * ShortDraftCusp.A4BadPhase c hc (D.matrix (fun _ => 1) 1 1) D.U
        (s.modelDualNumerator u m n b)) *
      (∏ i, mixedActiveBracket hp hg j S D i (s.modelDualNumerator u m n b)) =
    (-1:ℂ)^S.card * sourceRowPhase s hp hg (markedActiveExponent S j) R F u m * sourceSlotPhase s hp hg (markedActiveExponent S j) S F u m *
      sourceFrozenPhase D s hp hg (markedActiveExponent S j) F u m *
      sourceColumn D s hc hg (markedActiveExponent S j) F u m n b *
      (Real.sqrt 𝒩 (∏ i ∈ S, ⟮p i⟯) : ℂ)⁻¹ *
      CanonicalQuadraticSieve.quadraticRow (∏ i ∈ R, ⟮p i⟯) (primaryGenerator <| n*b) *
      inverseCubicKernel (∏ i ∈ S, ⟮p i⟯) n *
      (if IsCoprime (∏ i ∈ S, ⟮p i⟯) b then 1 else 0) *
      (if IsCoprime (∏ i ∈ R, ⟮p i⟯) <| ∏ i ∈ S, ⟮p i⟯ then 1 else 0) := by
  have hrj : ∀ i ∈ R, markedActiveExponent S j i = 1 := by
    intro i hi
    have hn : i ∉ S := Finset.disjoint_left.mp hRS hi
    simp only [markedActiveExponent,hn,ite_false,hRj i hi]
  have hsj : ∀ i ∈ S, markedActiveExponent S j i = 0 := by
    intro i hi
    simp only [markedActiveExponent,hi,ite_true]
  have hmask : IsCoprime (∏ i ∈ R, ⟮p i⟯) <| ∏ i ∈ S, ⟮p i⟯ := by
    apply IsCoprime.prod_left
    intro i hi
    apply IsCoprime.prod_right
    intro k hk
    exact hcop fun h => Finset.disjoint_left.mp hRS hi <| h ▸ hk
  rw [mixed_model_coefficient,modelRowPhase_three_blocks D s hp hg hcop hprimary R S F hRS hF hu
      (markedActiveExponent S j) hrj hsj,
    frozenPhase_split D hp hg (markedActiveExponent S j) R S F hRS hF hu,← Finset.mul_sum,
    full_branch_sum_hybrid (spans p) hg R S F hRS hF hu
      (markedActiveExponent S j) hrj hsj hR n b hb,ite_eq_left hmask,mul_one]
  unfold sourceRowPhase sourceSlotPhase sourceFrozenPhase sourceColumn
  ring

end

noncomputable local instance independentFinite (P : EisIdeal) [P.IsMaximal] : Fintype <| Eis ⧸ P := Fintype.ofFinite _

variable [MaximalSpans p]

omit [Fintype ι] in
theorem ramifiedBlock_norm
    (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (j : ι → ℕ) (S : Finset ι) (u : Eisˣ) (m : ℕ) :
    ‖ramifiedBlock hg j S u m‖ = 1 := by
  unfold ramifiedBlock
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro i hi
  exact unitArgumentFactor_norm _ _ _ <| unit_ramified_quotient_ne_zero _ (hg i) u m

section
variable (D : ControlledStratumArithmetic p N a c mode)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode) (hp : ∀ i, p i ≠ 0)
  (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (hchar : ∀ i, ringChar (Eis ⧸ ⟮p i⟯) ≠ 2)
  (hcop : CoprimeSpans p) (j : ι → ℕ)
include D hchar hcop

theorem sourceRowPhase_norm_le_one (R F : Finset ι) (hd : Disjoint R F) (u : Eisˣ) (m : ℕ) :
    ‖sourceRowPhase s hp hg j R F u m‖ ≤ 1 := by
  rw [sourceRowPhase,norm_mul,norm_mul,residualWithFrozen_norm D hp hg hchar hcop R F hd,
    ramifiedBlock_norm,one_mul,one_mul]
  apply frozenArgument_norm_le_one

theorem sourceSlotPhase_norm_le_one (S F : Finset ι) (hd : Disjoint S F) (u : Eisˣ) (m : ℕ) :
    ‖sourceSlotPhase s hp hg j S F u m‖ ≤ 1 := by
  rw [sourceSlotPhase,norm_mul,norm_mul,markedWithFrozen_norm D hp hg hchar hcop S F hd,
    ramifiedBlock_norm,one_mul,one_mul]
  apply frozenArgument_norm_le_one

end

omit [Fintype ι] in
theorem frozenArgument_congr
    (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (j j' : ι → ℕ) (F : Finset ι)
    (hj : ∀ i ∈ F, j i = j' i) : frozenArgument hg j F = frozenArgument hg j' F := by
  unfold frozenArgument
  apply Finset.prod_congr rfl
  intro i hi
  rw [hj i hi]

omit [Fintype ι] in
theorem frozenCore_congr
    (hp : ∀ i, p i ≠ 0) (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (c : Eis)
    (j j' : ι → ℕ) (F : Finset ι) (hj : ∀ i ∈ F, j i = j' i) :
    frozenCore hp hg c j F = frozenCore hp hg c j' F := by
  unfold frozenCore
  apply Finset.prod_congr rfl
  intro i hi
  rw [hj i hi]

omit [Fintype ι] in
theorem ramifiedBlock_congr
    (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (j j' : ι → ℕ) (F : Finset ι)
    (hj : ∀ i ∈ F, j i = j' i) (u : Eisˣ) (m : ℕ) :
    ramifiedBlock hg j F u m = ramifiedBlock hg j' F u m := by
  unfold ramifiedBlock
  apply Finset.prod_congr rfl
  intro i hi
  rw [hj i hi]

variable (D : ControlledStratumArithmetic p N a c mode)
  (s : FixedCuspShape <| ControlledStratumArithmetic.fixedCusp a c mode)

section
variable (hp : ∀ i, p i ≠ 0) (hc : c ≠ 0) (hg : ∀ i, λ₀ ∉ ⟮p i⟯) (j : ι → ℕ)

theorem marked_phases_eq (R S F : Finset ι) (hd : Disjoint S F) (u : Eisˣ) (m : ℕ) :
    sourceRowPhase s hp hg (markedActiveExponent S j) R F u m = sourceRowPhase s hp hg j R F u m ∧
    sourceSlotPhase s hp hg (markedActiveExponent S j) S F u m = sourceSlotPhase s hp hg j S F u m ∧
    sourceFrozenPhase D s hp hg (markedActiveExponent S j) F u m = sourceFrozenPhase D s hp hg j F u m := by
  have hj : ∀ i ∈ F, markedActiveExponent S j i = j i := by
    intro i hi
    have hn : i ∉ S := fun hs => Finset.disjoint_left.mp hd hs hi
    simp only [markedActiveExponent,hn,ite_false]
  simp only [sourceRowPhase,sourceSlotPhase,sourceFrozenPhase,
    frozenArgument_congr hg _ _ F hj,frozenCore_congr hp hg c _ _ F hj,
    ramifiedBlock_congr hg _ _ F hj]
  simp

theorem marked_sourceColumn_eq (S F : Finset ι) (hd : Disjoint S F)
    (u : Eisˣ) (m : ℕ) (n b : EisIdeal) :
    sourceColumn D s hc hg (markedActiveExponent S j) F u m n b =
      sourceColumn D s hc hg j F u m n b := by
  unfold sourceColumn
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hn : i ∉ S := fun hs => Finset.disjoint_left.mp hd hs hi
  simp only [markedActiveExponent,hn,ite_false]

end

theorem mixed_coefficient_hybrid_original_exponents
    (hp : ∀ i, p i ≠ 0) (hc : c ≠ 0) (hg : ∀ i, λ₀ ∉ ⟮p i⟯)
    (hcop : CoprimeSpans p)
    (hprimary : ∀ i, λ₀^2 ∣ p i-1) (R S F : Finset ι)
    (hRS : Disjoint R S) (hF : Disjoint (R ∪ S) F) (hu : R ∪ S ∪ F = Finset.univ)
    (j : ι → ℕ) (hRj : ∀ i ∈ R, j i = 1)
    (hR : CanonicalQuadraticSieve.Admissible <| ∏ i ∈ R, ⟮p i⟯)
    (u : Eisˣ) (m : ℕ) (n b : EisIdeal) (hb : primaryGenerator b ≠ 0) :
    s.amplitude u m n b *
      (star D.fixedFactor * ShortDraftCusp.A4BadPhase c hc (D.matrix (fun _ => 1) 1 1) D.U
        (s.modelDualNumerator u m n b)) *
      (∏ i, mixedActiveBracket hp hg j S D i (s.modelDualNumerator u m n b)) =
    (-1:ℂ)^S.card * sourceRowPhase s hp hg j R F u m * sourceSlotPhase s hp hg j S F u m *
      sourceFrozenPhase D s hp hg j F u m *
      sourceColumn D s hc hg j F u m n b *
      (Real.sqrt 𝒩 (∏ i ∈ S, ⟮p i⟯) : ℂ)⁻¹ *
      CanonicalQuadraticSieve.quadraticRow (∏ i ∈ R, ⟮p i⟯) (primaryGenerator <| n*b) *
      inverseCubicKernel (∏ i ∈ S, ⟮p i⟯) n *
      (if IsCoprime (∏ i ∈ S, ⟮p i⟯) b then 1 else 0) *
      (if IsCoprime (∏ i ∈ R, ⟮p i⟯) <| ∏ i ∈ S, ⟮p i⟯ then 1 else 0) := by
  have hd := hF.mono_left Finset.subset_union_right
  have he := mixed_coefficient_hybrid D s hp hc hg hcop hprimary R S F hRS hF hu j hRj hR u m n b hb
  obtain ⟨hr,hs,hf⟩ := marked_phases_eq D s hp hg j R S F hd u m
  rw [hr,hs,hf,marked_sourceColumn_eq D s hc hg j S F hd u m n b] at he
  exact he

end OAI.SevenEighths.InverseReflectedPhase
