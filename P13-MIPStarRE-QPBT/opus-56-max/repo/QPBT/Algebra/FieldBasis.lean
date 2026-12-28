module

public import QPBT.Palomar.Definitions
public import MIPStarRE.LDT.Basic.ParametersBase

/-!
# The fixed binary field model

An odd-degree extension of the binary field has a self-dual normal basis.  If `T` is the element of
the group algebra taking a normal basis generator `β` to its trace dual, then `T ^ 2 ^ φ(n) = T`, so
the conjugates of `T ^ 2 ^ (φ(n) - 1) β` are orthonormal for the trace form.

## References

The declarations correspond to blueprint `def:admissible-size`,
`def:dual-self-dual-normal-basis`, `def:subfields-kappa`, `def:subfield-trace`,
and `def:binary-representation`.
Their paper origin is `references/qpbt-paper/04_preliminaries.tex:433-502,653-728`.
-/

@[expose] public section

namespace MIPStarRE.QPBT

noncomputable section
open Module Matrix

/-- `IsAdmissibleSize q` is the predicate `q = 2^k` for an odd exponent.
This is blueprint `def:admissible-size`, with paper origin
`references/qpbt-paper/04_preliminaries.tex:662-667`.
-/
def IsAdmissibleSize (q : ℕ) : Prop := ∃ k : ℕ, Odd k ∧ q = 2 ^ k

open Classical

section
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K]

/-- Some element of an odd-degree binary field has orthonormal conjugates for the trace form. -/
theorem exists_orthonormal_conjugates (h : Odd (Nat.card Gal(K/ZMod 2))) : ∃ α : K, ∀ σ τ : Gal(K/ZMod 2),
      Algebra.traceForm (ZMod 2) K (σ α) (τ α) = if σ = τ then 1 else 0 := by
  let _ : CommGroup Gal(K/ZMod 2) := IsCyclic.commGroup
  let b := IsGalois.normalBasis (ZMod 2) K
  let Φ := MonoidAlgebra.lift (ZMod 2) (Module.End (ZMod 2) K) Gal(K/ZMod 2) (AlgEquiv.toLinearMapHom (ZMod 2) K)
  let B := Algebra.traceForm (ZMod 2) K
  have hB (σ : Gal(K/ZMod 2)) (x y : K) : B (σ x) (σ y) = B x y := by
    simp only [B, Algebra.traceForm_apply, ← map_mul, Algebra.trace_eq_of_algEquiv]
  have hb σ : b σ = σ (b 1) := IsGalois.normalBasis_apply σ
  obtain ⟨a, ha⟩ : ∃ a, Φ a (b 1) = b.traceDual 1 := ⟨∑ σ, .single σ (b.repr (b.traceDual 1) σ), by
    simp [Φ, ← hb, b.sum_repr]⟩
  have hc a (σ : Gal(K/ZMod 2)) x : Φ a (σ x) = σ (Φ a x) := by
    have := congr($((Commute.all a (.single σ 1)).map Φ) x)
    simpa [Φ] using this
  have hd σ τ : B (Φ a (b σ)) (b τ) = if σ = τ then 1 else 0 := by
    rw [hb, hc, ha, ← hB σ⁻¹]
    have : σ⁻¹ (σ (b.traceDual 1)) = b.traceDual 1 := σ.symm_apply_apply _
    rw [this, show σ⁻¹ (b τ) = b (σ⁻¹ * τ) by rw [hb, hb (_ * _)]; rfl]
    simp [B, Algebra.traceForm_apply, b.trace_traceDual_mul, inv_mul_eq_one]
  have hS x y : B x y = B y x := congrArg (Algebra.trace _ _) (mul_comm x y)
  have hs x y : B (Φ a x) y = B x (Φ a y) := by
    have : B.comp (Φ a) .id = B.comp .id (Φ a) := LinearMap.BilinForm.ext_basis b fun σ τ => by
      change B (Φ a (b σ)) (b τ) = B (b σ) (Φ a (b τ))
      rw [hS (b σ), hd, hd]; simp only [eq_comm]
    exact congr($this x y)
  have hm m x y : B (Φ (a ^ m) x) y = B x (Φ (a ^ m) y) := by
    induction m generalizing x with
    | zero => simp
    | succ m ih => rw [pow_succ]; nth_rw 2 [mul_comm]; simp [ih, hs, -map_pow]
  have hp : a ^ 2 ^ Nat.totient (Nat.card Gal(K/ZMod 2)) = a := by
    have := charP_of_injective_algebraMap' (ZMod 2) (A := MonoidAlgebra (ZMod 2) Gal(K/ZMod 2)) 2
    clear ha hd hs hm
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [add_pow_char_pow, hx, hy]
    | single σ r =>
      rw [MonoidAlgebra.single_pow, ZMod.pow_card_pow, (pow_eq_pow_iff_modEq (m := 1)).2 ((Nat.ModEq.pow_totient h.coprime_two_left).of_dvd (orderOf_dvd_natCard σ)), pow_one]
  obtain ⟨m, hm'⟩ : ∃ m, a ^ m * a ^ m = a := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.2 h.pos).ne'
    exact ⟨2 ^ n, by rw [← pow_add, ← two_mul, ← pow_succ', ← Nat.succ_eq_add_one, ← hn, hp]⟩
  refine ⟨Φ (a ^ m) (b 1), fun σ τ => ?_⟩
  change B _ _ = _
  rw [← hc, ← hc, ← hm, ← Module.End.mul_apply, ← map_mul, hm', ← hb, ← hb, hd]

/--
A fixed finite-field model records the carrier and the chosen coding of its
elements by `Fin q`.  The algebra structure and stored basis data make explicit
the paper's once-and-for-all self-dual normal-basis convention; they are
deliberately part of the model rather than quantified afresh by the soundness
theorem.  This is the Lean carrier for blueprint
`def:binary-representation`, paper origin
`references/qpbt-paper/04_preliminaries.tex:653-728`.
-/
/- The finite-field carrier is specialized to `Type 0`, as are the finite
models used by the surrounding Euclidean-space API. -/
structure FixedFieldModel (q : ℕ) extends MIPStarRE.LDT.FieldModel.{0} q where
  /-- Scalar restriction from `ZMod 2` to the chosen field. -/
  algebra : Algebra (ZMod 2) K
  /-- Dimension of the chosen basis over the prime subfield. -/
  basisDim : ℕ
  /-- The chosen basis dimension is odd, as required for a self-dual normal basis
  over the binary field. -/
  basisDimOdd : Odd basisDim
  /-- The admissible field-size relation for the chosen basis dimension. -/
  basisCard : q = 2 ^ basisDim
  /-- The chosen basis of `K` over `ZMod 2`. -/
  basis : Basis (Fin basisDim) (ZMod 2) K
  /-- The inherited coding of `K` is the natural binary encoding of the stored
  basis coordinates.  This field records the source's `downsize` convention
  rather than allowing an unrelated permutation of `Fin q`. -/
  representation_natural : ∀ v,
    (toFieldModel.equiv (basis.equivFun.symm v)).val = ∑ i, if v i = 1 then 2 ^ i.1 else 0
  /-- Self-duality of the chosen basis with respect to the field trace. -/
  selfDual : ∀ i j, Algebra.trace (ZMod 2) K (basis i * basis j) = if i = j then 1 else 0
  /-- Normality of the chosen basis, recorded by a Frobenius generator. -/
  normal : ∃ α : K, ∀ i, basis i = α ^ 2 ^ i.1

/-- Every binary field of odd degree carries a self-dual normal model. -/
theorem exists_model (h : Odd (finrank (ZMod 2) K)) :
    Nonempty (FixedFieldModel (2 ^ finrank (ZMod 2) K)) := by
  obtain ⟨α, hα⟩ := exists_orthonormal_conjugates (K := K) (by rwa [IsGalois.card_aut_eq_finrank])
  let e := Equiv.ofBijective _ (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod 2) K)
  have hl := LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := Algebra.traceForm (ZMod 2) K)
    (v := fun i => e i α) (fun i j hij => (hα ..).trans (by simp [hij])) fun i hi => by simp [hα] at hi
  have : Nonempty (Fin (finrank (ZMod 2) K)) := ⟨⟨0, h.pos⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hl (by simp)
  exact ⟨⟨K, ‹_›, ‹_›, inferInstance, b.equivFun.toEquiv.trans finFunctionFinEquiv⟩, ‹_›, _, h, rfl,
    b, fun v => by
      have h2 (x : Fin 2) i : x.1 * 2 ^ i = if x = 1 then 2 ^ i else 0 := by fin_cases x <;> simp
      exact (congrArg (fun v => (finFunctionFinEquiv v).1) (b.equivFun.apply_symm_apply v)).trans
        ((finFunctionFinEquiv_apply _).trans (Finset.sum_congr rfl fun i _ => h2 _ _)),
    fun i j => by simpa [b] using hα (e i) (e j),
    α, fun i => by simp [b, e, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]⟩
end

/-- The once-and-for-all field model selected for an admissible size.  Every
QPBT parameter record uses this same choice, matching the paper's fixed
self-dual normal-basis identification rather than quantifying over arbitrary
representations.  Blueprint `def:binary-representation`; paper origin
`references/qpbt-paper/04_preliminaries.tex:653-680`.
-/
def fixedFieldModel (q : ℕ) (hq : IsAdmissibleSize q) : FixedFieldModel q :=
  Classical.choice (by
    obtain ⟨k, hk, rfl⟩ := hq
    have := Fintype.ofFinite (GaloisField 2 k)
    have h := GaloisField.finrank 2 hk.pos.ne'
    rw [← h] at hk ⊢
    exact exists_model hk)

instance instFieldK {q : ℕ} (F : FixedFieldModel q) : Field F.K := F.toFieldModel.instField
instance instFintypeK {q : ℕ} (F : FixedFieldModel q) : Fintype F.K := F.toFieldModel.instFintype
instance instDecidableEqK {q : ℕ} (F : FixedFieldModel q) : DecidableEq F.K := F.toFieldModel.instDecidableEq
instance instAlgebraZModOfNatNatK {q : ℕ} (F : FixedFieldModel q) : Algebra (ZMod 2) F.K := F.algebra

/-- The fixed binary representation obtained from the chosen basis coordinates. -/
def binaryRepresentation {q : ℕ} (F : FixedFieldModel q) : F.K ≃ Fin q := F.toFieldModel.equiv

/--
The coordinate map associated with a finite basis.  This is the `κ` of
blueprint `def:subfields-kappa`,
whose paper origin is `references/qpbt-paper/04_preliminaries.tex:433-502`.
-/
abbrev kappa {F K ι : Type*} [CommSemiring F] [Semiring K] [Algebra F K] [Finite ι]
    (b : Basis ι F K) : K ≃ₗ[F] (ι → F) := b.equivFun

/--
The finite-field trace used by the Pauli phases.  This is a thin wrapper around
Mathlib's basis-independent `Algebra.trace`, matching Equation `eq:def-trace`
in blueprint `def:subfield-trace`
(`references/qpbt-paper/04_preliminaries.tex:481-502`).
-/
abbrev binTrace (K : Type*) [CommRing K] [Algebra (ZMod 2) K] : K →ₗ[ZMod 2] ZMod 2 :=
  Algebra.trace (ZMod 2) K

/-- The trace selected by a fixed model; this is the map denoted `tr` in the
paper's blueprint `def:binary-representation`,
paper origin `references/qpbt-paper/04_preliminaries.tex:653-680`. -/
def fixedBinTrace {q : ℕ} (F : FixedFieldModel q) : F.K → ZMod 2 := binTrace F.K

/-- Coordinates in the fixed model's chosen binary basis;
blueprint `def:binary-representation`, paper
`04_preliminaries.tex:669-700`. -/
abbrev FixedFieldModel.binaryCoordinates {q : ℕ} (F : FixedFieldModel q) :
    F.K ≃ₗ[ZMod 2] (Fin F.basisDim → ZMod 2) := kappa F.basis

/-- Coordinates in the self-dual basis turn the trace form into the dot product. -/
theorem binTrace_mul_eq_dotProduct {q : ℕ} (F : FixedFieldModel q) (x y : F.K) :
    binTrace F.K (x * y) = F.binaryCoordinates x ⬝ᵥ F.binaryCoordinates y := by
  conv_lhs => rw [← F.basis.sum_equivFun x, ← F.basis.sum_equivFun y, Finset.sum_mul_sum]
  simp [F.selfDual, dotProduct, mul_comm]

namespace Palomar

/-- A compact parameter record carries the registered admissible-size predicate. -/
theorem LowDegreeParams.is_admissible_size (P : LowDegreeParams) : IsAdmissibleSize P.q := P.hq

/-- The compact admissibility witness has the registered named proposition. -/
theorem PauliParams.is_admissible_size (P : PauliParams) : IsAdmissibleSize P.q := P.hq
end Palomar
end

end MIPStarRE.QPBT
