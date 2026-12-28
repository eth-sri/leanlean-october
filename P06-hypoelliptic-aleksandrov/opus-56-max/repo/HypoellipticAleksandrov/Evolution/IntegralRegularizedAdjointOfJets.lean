module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped MatrixOrder Matrix Topology ContDiff ENNReal ProbabilityTheory

namespace KineticAleksandrovChallenge

theorem differentiableAt_driftField {n : ℕ} {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (x : EvolutionVec n) :
    DifferentiableAt ℝ (driftField B b) x :=
  ((contDiff_driftField hβ hb).differentiable (by simp)) x

/-- The transported component of the bracket `[X_i, X_0]` is `Db(v) β_i`, where `β_i` is the
`i`-th row of `β` (equal to its `i`-th column by symmetry). -/
theorem transportedCoord_lieBracket {n : ℕ} {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (i : Fin n) (x : EvolutionVec n) :
    transportedCoord n
        (VectorField.lieBracket ℝ (diffusionField B i) (driftField B b) x) =
      fderiv ℝ b (diffusedCoord n x) (fun j => sqrtCoeffAt B x i j) := by
  unfold VectorField.lieBracket
  rw [map_sub]
  have h1 : transportedCoord n (fderiv ℝ (driftField B b) x (diffusionField B i x)) =
      fderiv ℝ b (diffusedCoord n x) (sqrtCoeffAt B x i) := by
    rw [coord_fderiv_comp (transportedCoord n) (differentiableAt_driftField hβ hb x)
      (g := fun y => b (diffusedCoord n y)) (fun y => by simp [driftField])]
    have hd : HasFDerivAt (fun y => b (diffusedCoord n y))
        ((fderiv ℝ b (diffusedCoord n x)).comp (diffusedCoord n)) x :=
      (hb.differentiable (by simp) _).hasFDerivAt.comp x (diffusedCoord n).hasFDerivAt
    rw [hd.fderiv]
    simp [diffusionField]
  rw [h1, coord_fderiv_const (transportedCoord n) (differentiableAt_diffusionField hβ i x) 0
      (fun y => by simp [diffusionField]) _, sub_zero]

/-- The time component of the bracket `[X_i, X_0]` vanishes. -/
theorem timeCoord_lieBracket {n : ℕ} {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (i : Fin n) (x : EvolutionVec n) :
    evolutionTimeCoord n (VectorField.lieBracket ℝ (diffusionField B i) (driftField B b) x) = 0 := by
  unfold VectorField.lieBracket
  rw [map_sub]
  have h1 : evolutionTimeCoord n (fderiv ℝ (driftField B b) x (diffusionField B i x)) = 0 :=
    coord_fderiv_const (evolutionTimeCoord n) (differentiableAt_driftField hβ hb x) 1
      (fun y => by rfl) _
  have h2 : evolutionTimeCoord n (fderiv ℝ (diffusionField B i) x (driftField B b x)) = 0 :=
    coord_fderiv_const (evolutionTimeCoord n) (differentiableAt_diffusionField hβ i x) 0
      (fun y => by rfl) _
  linarith

/-- **Proposition 2.1.**  Under the standing hypotheses of the evolution problem
(`B` smooth, symmetric, `lam I ≤ B ≤ Lam I`; `b` smooth with `ξ · Db ξ ≥ m`, `m > 0`), the
generators `X_0, X_1, …, X_d` of `Lop` are smooth on `ℝ^{1+2d}` and generate a Lie algebra
spanning every tangent space. Valid also when `B` depends on `z`. -/
theorem hormander_hypotheses_transportedFields {n : ℕ} {lam Lam m : ℝ} {B : FullKineticCoefficient n}
    {b : Vec n → Vec n} (hlam : 0 < lam) (hB : IsSmoothFullKineticCoefficient B)
    (hell : HasEverywhereLoewnerBounds lam Lam B) (hb : IsSmoothDrift b) (hm : 0 < m)
    (hcoerc : HasUnitDirectionDriftCoercivity m b) (Ω : Set (EvolutionVec n)) :
    (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (transportedFields B b i) Ω) ∧
      LieAlgebraSpansOn Ω (transportedFields B b) := by
  -- **Bracket (Lie-algebra spanning) condition for `Lop`.**  Under the standing hypotheses
  -- (`B` smooth with `lam • 1 ≤ B`, `0 < lam`; `b` smooth with `ξ · Db(v) ξ ≥ m` for unit `ξ`,
  -- `0 < m`), the Lie algebra generated by `X_0, X_1, …, X_d` spans `ℝ^{1+2d}` at every point.
  -- Valid also when `B` depends on `z`.
  have lieAlgebraSpansOn_transportedFields : LieAlgebraSpansOn (Set.univ : Set (EvolutionVec n)) (transportedFields B b) := by
    intro x _
    have hβ := contDiff_sqrtCoeffAt_entry hlam hB hell
    set W := Submodule.span ℝ
      (Set.range (fun w => LieWord.eval (transportedFields B b) w x)) with hW
    have hX : ∀ i, diffusionField B i x ∈ W := fun i =>
      Submodule.subset_span ⟨LieWord.generator i.succ, by rfl⟩
    have hBr : ∀ i, VectorField.lieBracket ℝ (diffusionField B i) (driftField B b) x ∈ W :=
      fun i => Submodule.subset_span
        ⟨LieWord.bracket (LieWord.generator i.succ) (LieWord.generator 0),
          by rfl⟩
    have hv := packPoint_diffused_mem (posDef_sqrtCoeffAt hlam hell x) hX
    have hz : ∀ w, packPoint 0 0 w ∈ W := by
      intro w
      obtain ⟨ξ, hξ⟩ := fderiv_surjective_of_coercive hm hcoerc (diffusedCoord n x) w
      obtain ⟨a, ha⟩ := exists_row_combination (posDef_sqrtCoeffAt hlam hell x) ξ
      set S := ∑ i, a i • VectorField.lieBracket ℝ (diffusionField B i) (driftField B b) x
        with hS
      have hSW : S ∈ W := W.sum_mem fun i _ => W.smul_mem _ (hBr i)
      have e : packPoint 0 0 w = S - packPoint 0 (diffusedCoord n S) 0 := by
        refine ext_coords ?_ ?_ ?_
        · simp only [hS, map_sub, map_sum, map_smul, timeCoord_lieBracket hβ hb,
            timeCoord_packPoint, smul_zero, Finset.sum_const_zero, sub_zero]
        · simp
        · simp only [hS, map_sub, map_sum, map_smul, transportedCoord_lieBracket hβ hb,
            transportedCoord_packPoint]
          rw [← hξ]
          have hξ' : ξ = ∑ i, a i • (sqrtCoeffAt B x i) := by
            funext j
            simp_all
          simp_all
      rw [e]
      exact W.sub_mem hSW (hv _)
    refine eq_top_of_blocks ?_ hv hz
    have e : packPoint 1 0 0 = driftField B b x -
        packPoint 0 (fun k => - driftCorrection B k x) 0 - packPoint 0 0 (b (diffusedCoord n x)) := by
      refine ext_coords ?_ ?_ ?_ <;> simp [driftField]
    rw [e]
    exact W.sub_mem (W.sub_mem (Submodule.subset_span ⟨LieWord.generator 0, by rfl⟩) (hv _)) (hz _)
  exact ⟨fun i => (contDiff_transportedFields (contDiff_sqrtCoeffAt_entry hlam hB hell) hb i).contDiffOn,
      (fun x hx => (lieAlgebraSpansOn_transportedFields) x ((Set.subset_univ Ω) hx))⟩

/-- The formal adjoint `Lop^* ψ + ε Δ_z ψ` of the regularised operator `L_ε = Lop + ε Δ_z`
(companion paper, (A.2)), in packed coordinates. -/
def regularizedAdjoint {n : ℕ} (B : FullKineticCoefficient n) (b : Vec n → Vec n) (ε : ℝ)
    (ψ : EvolutionVec n → ℝ) (x : EvolutionVec n) : ℝ :=
  transportedAdjoint B b ψ x +
    ε * ∑ l, fderiv ℝ (fun y => fderiv ℝ ψ y (basisZ l)) x (basisZ l)

/-- `u` is a distributional solution of `L u = g` on `Ω` for the operator with formal adjoint
`Ladj`: `u` is locally integrable on `Ω` and `∫_Ω u · L^* ψ = ∫_Ω g ψ` for every smooth `ψ` with
compact support in `Ω`. -/
def IsDistributionalSolution {n : ℕ} (Ladj : (EvolutionVec n → ℝ) → EvolutionVec n → ℝ)
    (Ω : Set (EvolutionVec n)) (u g : EvolutionVec n → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧
    ∀ ψ , ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ x in Ω, u x * Ladj ψ x) = ∫ x in Ω, g x * ψ x

/-- `u` is a distributional solution of `Lop u = g` on `Ω`
(`∫_Ω u · Lop^* ψ = ∫_Ω g ψ`). -/
def IsWeakTransportedSolution {n : ℕ} (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (Ω : Set (EvolutionVec n)) (u g : EvolutionVec n → ℝ) : Prop :=
  IsDistributionalSolution (transportedAdjoint B b) Ω u g

theorem contDiff_fderiv_apply {n : ℕ} {f : EvolutionVec n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (w : EvolutionVec n) : ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ f y w) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem differentiableAt_of_contDiff {n : ℕ} {f : EvolutionVec n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : EvolutionVec n) : DifferentiableAt ℝ f x :=
  hf.differentiable (by simp) x

theorem contDiff_divDiffusion {n : ℕ} {B : FullKineticCoefficient n}
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    {φ : EvolutionVec n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => ∑ j, fderiv ℝ (fun z => φ z * sqrtCoeffAt B z i j) y
      (basisV j)) :=
  ContDiff.sum fun j _ => contDiff_fderiv_apply (hφ.mul (hβ i j)) _

theorem basisT_eq_basisVec {n : ℕ} : (basisT : EvolutionVec n) = basisVec 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rw [basisT, basisVec_apply]
    refine Fin.addCases (fun a => ?_) (fun c => ?_) j <;>
      simp only [packPoint_diffused_apply, packPoint_transported_apply] <;> rfl

theorem basisV_eq_basisVec {n : ℕ} (j : Fin n) :
    (basisV j) = basisVec (Fin.succ (Fin.castAdd n j)) := by
  funext i
  rw [basisVec_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · refine Fin.addCases (fun a => ?_) (fun c => ?_) k
    · simp [basisV, Pi.single_apply, Fin.castAdd_inj]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
      · simp only [basisV, packPoint_transported_apply]; rfl
      grind

theorem basisZ_eq_basisVec {n : ℕ} (l : Fin n) :
    (basisZ l) = basisVec (Fin.succ (Fin.natAdd n l)) := by
  funext i
  rw [basisVec_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · refine Fin.addCases (fun a => ?_) (fun c => ?_) k
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
      · simp only [basisZ, packPoint_diffused_apply]; rfl
      grind
    · simp only [basisZ, packPoint_transported_apply, Pi.single_apply, Fin.succ_inj,
        Fin.natAdd_inj]

/-- The divergence of a differentiable field, split over the three coordinate blocks. -/
theorem euclideanDivergence_eq {n : ℕ} {V : EvolutionVec n → EvolutionVec n} {x : EvolutionVec n}
    (hV : DifferentiableAt ℝ V x) :
    euclideanDivergence V x =
      fderiv ℝ (fun y => V y 0) x basisT +
        ∑ j, fderiv ℝ (fun y => V y (Fin.succ (Fin.castAdd n j))) x (basisV j) +
        ∑ l, fderiv ℝ (fun y => V y (Fin.succ (Fin.natAdd n l))) x (basisZ l) := by
  have key : ∀ i w,
      fderiv ℝ V x w i = fderiv ℝ (fun y => V y i) x w := by
    intro i w
    have := fderiv_pi (differentiableAt_pi.1 hV)
    simp_all
  unfold euclideanDivergence
  rw [Fin.sum_univ_succ, Fin.sum_univ_add]
  simp [key, basisT_eq_basisVec, basisV_eq_basisVec, basisZ_eq_basisVec]
  ring

/-- The divergence of a field in the packed form `packPoint s g h`. -/
theorem euclideanDivergence_packPoint {n : ℕ} {s : EvolutionVec n → ℝ} {g h : EvolutionVec n → Vec n}
    {x : EvolutionVec n} (hs : DifferentiableAt ℝ s x)
    (hg : ∀ j, DifferentiableAt ℝ (fun y => g y j) x)
    (hh : ∀ l, DifferentiableAt ℝ (fun y => h y l) x) :
    euclideanDivergence (fun y => packPoint (s y) (g y) (h y)) x =
      fderiv ℝ s x basisT + ∑ j, fderiv ℝ (fun y => g y j) x (basisV j) +
        ∑ l, fderiv ℝ (fun y => h y l) x (basisZ l) := by
  have hV : DifferentiableAt ℝ (fun y => packPoint (s y) (g y) (h y)) x := by
    exact differentiableAt_pi.2 fun i => Fin.cases (by simp_all) (Fin.addCases (fun a => by simp_all) (fun c => by simpa only [packPoint_transported_apply] using hh c)) i
  rw [euclideanDivergence_eq hV]
  simp only [packPoint_zero_apply, packPoint_diffused_apply, packPoint_transported_apply]

theorem fderiv_drift_transported_zero {n : ℕ} {b : Vec n → Vec n} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (x : EvolutionVec n) (l m : Fin n) :
    fderiv ℝ (fun y => b (diffusedCoord n y) l) x (basisZ m) = 0 := by
  have := ((contDiff_pi.1 hb l).differentiable (by simp) _).hasFDerivAt.comp x (diffusedCoord n).hasFDerivAt
  change fderiv ℝ ((fun v => b v l) ∘ (diffusedCoord n)) x (basisZ m) = 0
  rw [this.fderiv]
  simp [basisZ]

/-- The divergence of `w X_i` is `∑_k ∂_{v_k}(w β_ik)`. -/
theorem euclideanDivergence_smul_diffusionField {n : ℕ} {B : FullKineticCoefficient n}
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j)) {w : EvolutionVec n → ℝ}
    {x : EvolutionVec n} (hw : DifferentiableAt ℝ w x) (i : Fin n) :
    euclideanDivergence (fun y => w y • diffusionField B i y) x =
      ∑ k, fderiv ℝ (fun y => w y * sqrtCoeffAt B y i k) x (basisV k) := by
  rw [funext fun y => (by
      rw [diffusionField, ← packPoint_smul]
      aesop : (w y) • diffusionField B i y = packPoint 0 (fun j => (w y) * sqrtCoeffAt B y i j) 0), euclideanDivergence_packPoint
    (g := fun y j => w y * sqrtCoeffAt B y i j) (h := fun _ => (0 : Vec n))
    (differentiableAt_const _) (fun j => hw.mul (differentiableAt_of_contDiff (hβ i j) x))
    (fun l => differentiableAt_const _)]
  simp

/-- The iterated divergence `div(div(φ X_i) X_i)` in explicit form. -/
theorem euclideanDivergence_euclideanDivergence_diffusion {n : ℕ} {B : FullKineticCoefficient n}
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    {φ : EvolutionVec n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i : Fin n) (x : EvolutionVec n) :
    euclideanDivergence (fun y =>
        euclideanDivergence (fun q => φ q • diffusionField B i q) y • diffusionField B i y) x =
      ∑ k, fderiv ℝ (fun y => (∑ j, fderiv ℝ (fun z => φ z * sqrtCoeffAt B z i j) y (basisV j)) *
        sqrtCoeffAt B y i k) x (basisV k) := by
  have hw' := fun y =>
    euclideanDivergence_smul_diffusionField hβ (differentiableAt_of_contDiff hφ y) i
  have hwd : DifferentiableAt ℝ (fun y => euclideanDivergence
      (fun q => φ q • diffusionField B i q) y) x := by
    simp [hw']
    exact differentiableAt_of_contDiff (contDiff_divDiffusion hβ hφ i) x
  rw [euclideanDivergence_smul_diffusionField hβ hwd i]
  grind

/-- Coefficient identity: `∑_j ∂_j(B_kj φ) = φ c_k + ∑_i div(φ X_i) β_ik`. -/
theorem sum_fderiv_coeff_mul {n : ℕ} {B : FullKineticCoefficient n} {lam Lam : ℝ} (hlam : 0 < lam) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    {φ : EvolutionVec n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (k : Fin n) (y : EvolutionVec n) :
    ∑ j, fderiv ℝ (fun w => B (evolutionTimeCoord n w) (diffusedCoord n w) (transportedCoord n w) k j *
        φ w) y (basisV j) =
      φ y * driftCorrection B k y +
        ∑ i, (∑ j, fderiv ℝ (fun z => φ z * sqrtCoeffAt B z i j) y (basisV j)) *
          sqrtCoeffAt B y i k := by
  have hB' : ∀ j, (fun w => B (evolutionTimeCoord n w) (diffusedCoord n w) (transportedCoord n w) k j *
      φ w) = fun w => ∑ i, sqrtCoeffAt B w i k * (φ w * sqrtCoeffAt B w i j) := by
    intro j
    funext w
    -- `∑_i β_ij β_ik = B_jk`: the square-root factorisation (uses symmetry of `β`).
    have sum_sqrtCoeffAt_mul : ∑ i, sqrtCoeffAt B w i k * sqrtCoeffAt B w i j =
          B (evolutionTimeCoord n w) (diffusedCoord n w) (transportedCoord n w) k j := by
      set A := B (evolutionTimeCoord n w) (diffusedCoord n w) (transportedCoord n w) with hA
      have hsymm' := fun i k => by
        have := congrFun (congrFun (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq k) i
        simpa using this
      have := congrFun (congrFun (CFC.sqrt_mul_sqrt_self A (posDef_of_smul_one_le hlam (hell _ _ _).1).posSemidef.nonneg) k) j
      rw [Matrix.mul_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [sqrtCoeffAt]
      rw [hsymm' i k]
    rw [← sum_sqrtCoeffAt_mul, Finset.sum_mul]
    grind
  simp only [hB']
  have hd : ∀ i j, DifferentiableAt ℝ (fun w => sqrtCoeffAt B w i k * (φ w *
      sqrtCoeffAt B w i j)) y := fun i j =>
    (differentiableAt_of_contDiff (hβ i k) y).mul
      ((differentiableAt_of_contDiff hφ y).mul (differentiableAt_of_contDiff (hβ i j) y))
  have hs : ∀ j, fderiv ℝ (fun w => ∑ i, sqrtCoeffAt B w i k * (φ w * sqrtCoeffAt B w i j)) y
      (basisV j) = ∑ i, (sqrtCoeffAt B y i k * fderiv ℝ (fun z => φ z * sqrtCoeffAt B z i j) y
        (basisV j) + fderiv ℝ (fun w => sqrtCoeffAt B w i k) y (basisV j) *
          (φ y * sqrtCoeffAt B y i j)) := by
    intro j
    rw [fderiv_fun_sum fun i _ => hd i j, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_fun_mul
      (d := fun w => φ w * sqrtCoeffAt B w i j) (differentiableAt_of_contDiff (hβ i k) y)
      ((differentiableAt_of_contDiff hφ y).mul (differentiableAt_of_contDiff (hβ i j) y))]
    simp
    ring
  have h1 : ∑ j, ∑ i, fderiv ℝ (fun w => sqrtCoeffAt B w i k) y (basisV j) *
      (φ y * sqrtCoeffAt B y i j) = φ y * driftCorrection B k y := by
    rw [Finset.sum_comm, driftCorrection, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [basisV]; ring
  have h2 : ∑ j, ∑ i, sqrtCoeffAt B y i k * fderiv ℝ (fun z => φ z * sqrtCoeffAt B z i j) y
      (basisV j) = ∑ i, (∑ j, fderiv ℝ (fun z => φ z * sqrtCoeffAt B z i j) y (basisV j)) *
        sqrtCoeffAt B y i k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    ring
  simp [hs, Finset.sum_add_distrib]
  linarith

/-- **Weak-form bridge for `Lop`.**  For a smooth test function `φ`, the carrier
`hormanderAdjointTest` of the field family `transportedFields B b` (with `c = 0`) is the paper's
formal adjoint `Lop^* φ` ((A.2)). -/
theorem hormanderAdjointTest_transportedFields {n : ℕ} {B : FullKineticCoefficient n} {b : Vec n → Vec n} {lam Lam : ℝ} (hlam : 0 < lam)
    (hB : IsSmoothFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hb : IsSmoothDrift b) {φ : EvolutionVec n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (x : EvolutionVec n) :
    hormanderAdjointTest (transportedFields B b) (fun _ => 0) φ x = transportedAdjoint B b φ x := by
  have hβ := contDiff_sqrtCoeffAt_entry hlam hB hell
  have hF := fun k i =>
    (contDiff_divDiffusion hβ hφ i).mul (hβ i k)
  have hRHS : ∀ k, ∑ j, fderiv ℝ (fun y => fderiv ℝ (fun w =>
      B (evolutionTimeCoord n w) (diffusedCoord n w) (transportedCoord n w) k j * φ w) y (basisV j))
        x (basisV k) =
      fderiv ℝ (fun y => φ y * driftCorrection B k y) x (basisV k) +
        ∑ i, fderiv ℝ (fun y => (∑ j, fderiv ℝ (fun z => φ z * sqrtCoeffAt B z i j) y
          (basisV j)) * sqrtCoeffAt B y i k) x (basisV k) := by
    intro k
    rw [← sum_apply, ← fderiv_fun_sum fun j _ => differentiableAt_of_contDiff ((fun i j => contDiff_fderiv_apply ((contDiff_coeffAt_entry hB i j).mul hφ) _) k j) x]
    simp only [sum_fderiv_coeff_mul hlam hell hβ hφ k]
    rw [fderiv_fun_add (differentiableAt_of_contDiff ((fun k =>
    hφ.mul ((contDiff_driftCorrection hβ) k)) k) x)
      (differentiableAt_of_contDiff (ContDiff.sum fun i _ => hF k i) x),
      fderiv_fun_sum fun i _ => differentiableAt_of_contDiff (hF k i) x]
    simp
  unfold hormanderAdjointTest transportedAdjoint
  simp only [transportedFields, Fin.cons_zero, Fin.cons_succ, add_zero]
  have euclideanDivergence_smul_driftField : euclideanDivergence (fun y => φ y • driftField B b y) x =
        fderiv ℝ φ x basisT + ∑ k, fderiv ℝ (fun y => -(φ y * driftCorrection B k y)) x (basisV k)
          + ∑ l, b (diffusedCoord n x) l * fderiv ℝ φ x (basisZ l) := by
    have hbl : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (fun y => b (diffusedCoord n y) l) := fun l =>
      (contDiff_pi.1 hb l).comp (diffusedCoord n).contDiff
    rw [funext fun y => (by
        rw [driftField, ← packPoint_smul]
        simp
        congr 1
        funext k
        simp : (φ y) • driftField B b y =
            packPoint (φ y) (fun k => -((φ y) * driftCorrection B k y))
              (fun l => (φ y) * b (diffusedCoord n y) l)), euclideanDivergence_packPoint
      (g := fun y k => -(φ y * driftCorrection B k y))
      (h := fun y l => φ y * b (diffusedCoord n y) l) (differentiableAt_of_contDiff hφ x)
      (fun k => ((differentiableAt_of_contDiff hφ x).mul
        (differentiableAt_of_contDiff ((contDiff_driftCorrection hβ) k) x)).neg)
      (fun l => (differentiableAt_of_contDiff hφ x).mul (differentiableAt_of_contDiff (hbl l) x))]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [fderiv_fun_mul (differentiableAt_of_contDiff hφ x) (differentiableAt_of_contDiff (hbl l) x)]
    simp [fderiv_drift_transported_zero hb, mul_zero]
  rw [euclideanDivergence_smul_driftField]
  simp only [euclideanDivergence_euclideanDivergence_diffusion hβ hφ, hRHS,
    fderiv_fun_neg, neg_apply, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm ]
  ring

/-- **Weak-form bridge for `Lop`.**  A distributional solution of `Lop u = g` (with `g` smooth on
`Ω`) satisfies the Hörmander weak equation for `transportedFields B b`, `c = 0`. -/
theorem hasWeakHormanderEquation_transportedFields {n : ℕ} {B : FullKineticCoefficient n} {b : Vec n → Vec n} {lam Lam : ℝ} (hlam : 0 < lam)
    (hB : IsSmoothFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hb : IsSmoothDrift b) {Ω : Set (EvolutionVec n)} {u g : EvolutionVec n → ℝ}
    (hu : IsWeakTransportedSolution B b Ω u g) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g Ω) :
    HasWeakHormanderEquation Ω (transportedFields B b) (fun _ => 0) g u := by
  -- For the fields of `Lop`, the Hörmander weak equation with `c = 0` is the distributional
  -- equation `Lop u = g` together with smoothness of `g` on `Ω`.
  have hasWeakHormanderEquation_transportedFields_iff : HasWeakHormanderEquation Ω (transportedFields B b) (fun _ => 0) g u ↔
        IsWeakTransportedSolution B b Ω u g ∧ ContDiffOn ℝ (⊤ : ℕ∞) g Ω := by
    have key : ∀ ψ : EvolutionVec n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
        hormanderAdjointTest (transportedFields B b) (fun _ => 0) ψ = transportedAdjoint B b ψ :=
      fun ψ hψ => funext (hormanderAdjointTest_transportedFields hlam hB hell hb hψ)
    constructor
    · rintro ⟨hu, hg, h⟩
      refine ⟨⟨hu, fun ψ hψ hc hs => ?_⟩, hg⟩
      simp_all
    · rintro ⟨⟨hu, h⟩, hg⟩
      refine ⟨hu, hg, fun ψ hψ hc hs => ?_⟩
      simp_all
  exact (hasWeakHormanderEquation_transportedFields_iff).2 ⟨hu, hg⟩

/-- A directional derivative does not enlarge the support of a smooth test. -/
theorem tsupport_evolution_fderiv_apply {n : ℕ} (φ : EvolutionVec n → ℝ)
    (v : EvolutionVec n) :
    tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := by
  refine (closure_mono ?_).trans (tsupport_fderiv_subset ℝ)
  aesop

/-- The transported adjoint vanishes off the topological support of the test. -/
theorem transportedAdjoint_eq_zero_of_notMem_tsupport {d : ℕ} {B : FullKineticCoefficient d}
    {b : Vec d → Vec d} (ψ : EvolutionVec d → ℝ) {x : EvolutionVec d}
    (hx : x ∉ tsupport ψ) : transportedAdjoint B b ψ x = 0 := by
  have hz : ∀ (φ : EvolutionVec d → ℝ) (v : EvolutionVec d), tsupport φ ⊆ tsupport ψ →
      fderiv ℝ φ x v = 0 := fun φ v hφ =>
    image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y v)
      (fun h => hx (hφ (tsupport_evolution_fderiv_apply φ v h)))
  have h2 : ∀ i j, fderiv ℝ (fun y => fderiv ℝ (fun w =>
      B (evolutionTimeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j * ψ w) y
        (basisV j)) x (basisV i) = 0 := by
    intro i j
    refine hz _ _ ?_
    intro y hy
    exact tsupport_mul_subset_right (tsupport_evolution_fderiv_apply _ (basisV j) hy)
  unfold transportedAdjoint
  simp_all

/-- The transported adjoint of a smooth test is smooth. -/
theorem contDiff_transportedAdjoint {d : ℕ} {B : FullKineticCoefficient d} {b : Vec d → Vec d}
    (hB : IsSmoothFullKineticCoefficient B) (hb : IsSmoothDrift b)
    {ψ : EvolutionVec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (transportedAdjoint B b ψ) := by
  have hG : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun y : EvolutionVec d =>
      fderiv ℝ (fun w : EvolutionVec d =>
        B (evolutionTimeCoord d w) (diffusedCoord d w) (transportedCoord d w) i j * ψ w) y
        (basisV j)) := fun i j => contDiff_fderiv_apply ((fun i j => ((fun i j => (hB i j).comp (evolutionProdCLE d).contDiff) i j).mul hψ) i j) _
  refine (((contDiff_fderiv_apply hψ _).neg).add ?_).sub ?_
  · fun_prop
  · exact ContDiff.sum fun l _ => ((contDiff_pi.1 hb l).comp (diffusedCoord d).contDiff).mul
      (contDiff_fderiv_apply hψ _)

/-- `u` is a distributional solution of `L_ε u = g` on `Ω`
(`∫_Ω u · (Lop^* ψ + ε Δ_z ψ) = ∫_Ω g ψ`). -/
def IsWeakRegularizedSolution {n : ℕ} (B : FullKineticCoefficient n) (b : Vec n → Vec n) (ε : ℝ)
    (Ω : Set (EvolutionVec n)) (u g : EvolutionVec n → ℝ) : Prop :=
  IsDistributionalSolution (regularizedAdjoint B b ε) Ω u g

/-- Multiplication by a compactly supported test is integrable locally. -/
theorem integrable_evolution_mul_test
    {n : ℕ} {U : Set (EvolutionVec n)} {f ψ : EvolutionVec n → ℝ}
    (hf : ContinuousOn f U) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ U) : Integrable (fun z => f z * ψ z) := by
  have hK : IntegrableOn f (tsupport ψ) volume :=
    (hf.mono hsub).integrableOn_compact hc.isCompact
  have hprod := hK.mul_continuousOn hψ.continuousOn hc.isCompact
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hprod
  intro z hz
  exact tsupport_mul_subset_right (subset_closure hz)

/-- Local continuous line derivatives give integration by parts against a compact smooth test. -/
theorem setIntegral_mul_evolution_directional_test
    {n : ℕ} {U : Set (EvolutionVec n)} {f df φ : EvolutionVec n → ℝ}
    (hf : ContinuousOn f U) (hdf : ContinuousOn df U) (v : EvolutionVec n)
    (hd : ∀ z ∈ U, HasLineDerivAt ℝ f (df z) z v)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ U) :
    (∫ z in U, f z * fderiv ℝ φ z v) = -∫ z in U, df z * φ z := by
  have hDsub : tsupport (fun z => fderiv ℝ φ z v) ⊆ tsupport φ := by
    refine (closure_mono ?_).trans (tsupport_fderiv_subset ℝ)
    aesop
  have hglobal := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (integrable_evolution_mul_test hdf hφ.continuous hc hsub)
    (integrable_evolution_mul_test hf ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply (𝕜 := ℝ) v) (hDsub.trans hsub))
    (integrable_evolution_mul_test hf hφ.continuous hc hsub)
    (fun z hz => hd z (hsub hz))
    (fun z _ => (hφ.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt v)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => ?_),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => ?_)]
  · simp_all
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hsub h)), mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hz ((hDsub.trans hsub) h)), mul_zero]

/-- Two compactly supported integrations by parts transfer two spatial derivatives. -/
theorem setIntegral_mul_evolution_second_test
    {n : ℕ} {U : Set (EvolutionVec n)} {f df ddf φ : EvolutionVec n → ℝ}
    (hf : ContinuousOn f U) (hdf : ContinuousOn df U) (hddf : ContinuousOn ddf U)
    (v w : EvolutionVec n)
    (hd : ∀ x ∈ U, HasLineDerivAt ℝ f (df x) x v)
    (hdd : ∀ x ∈ U, HasLineDerivAt ℝ df (ddf x) x w)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ U) :
    (∫ x in U, f x * fderiv ℝ (fun y => fderiv ℝ φ y w) x v) =
      ∫ x in U, ddf x * φ x := by
  rw [setIntegral_mul_evolution_directional_test hf hdf v hd ((hφ.fderiv_right (by simp)).clm_apply (contDiff_const ))
    (hc.fderiv_apply (𝕜 := ℝ) w) ((tsupport_evolution_fderiv_apply φ w).trans hsub),
    setIntegral_mul_evolution_directional_test hdf hddf w hdd hφ hc hsub, neg_neg]

/-- Continuous anisotropic directional jets give the exact transported adjoint identity. -/
theorem integral_transportedAdjoint_of_anisotropic_jets
    {n : ℕ} {U : Set (EvolutionVec n)}
    (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (hB : IsSmoothFullKineticCoefficient B) (hb : IsSmoothDrift b)
    (u T : EvolutionVec n → ℝ) (V Z : Fin n → EvolutionVec n → ℝ)
    (H : Fin n → Fin n → EvolutionVec n → ℝ)
    (hu : ContinuousOn u U) (hT : ContinuousOn T U)
    (hV : ∀ i, ContinuousOn (V i) U) (hZ : ∀ i, ContinuousOn (Z i) U)
    (hH : ∀ i j, ContinuousOn (H i j) U)
    (hdT : ∀ x ∈ U, HasLineDerivAt ℝ u (T x) x basisT)
    (hdV : ∀ i x, x ∈ U → HasLineDerivAt ℝ u (V i x) x (basisV i))
    (hdZ : ∀ i x, x ∈ U → HasLineDerivAt ℝ u (Z i x) x (basisZ i))
    (hdH : ∀ i j x, x ∈ U → HasLineDerivAt ℝ (V i) (H i j x) x (basisV j))
    (ψ : EvolutionVec n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    (∫ x in U, u x * transportedAdjoint B b ψ x) =
      ∫ x in U, (T x +
        (∑ i, ∑ j, B (evolutionTimeCoord n x) (diffusedCoord n x) (transportedCoord n x) i j * H i j x) +
        (∑ i, b (diffusedCoord n x) i * Z i x)) * ψ x := by
  let A i j (x : EvolutionVec n) :=
    B (evolutionTimeCoord n x) (diffusedCoord n x) (transportedCoord n x) i j
  let β i (x : EvolutionVec n) := b (diffusedCoord n x) i
  let D (v : EvolutionVec n) (φ : EvolutionVec n → ℝ) (x : EvolutionVec n) :=
    fderiv ℝ φ x v
  have hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (A i j) := fun i j =>
    (hB i j).comp (evolutionProdCLE n).contDiff
  have hβ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (β i) := fun i =>
    (contDiff_pi.mp hb i).comp (diffusedCoord n).contDiff
  have hD : ∀ v φ, ContDiff ℝ (⊤ : ℕ∞) φ → ContDiff ℝ (⊤ : ℕ∞) (D v φ) :=
    fun v φ hφ => (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hDc : ∀ v φ, HasCompactSupport φ → HasCompactSupport (D v φ) :=
    fun v φ hφ => hφ.fderiv_apply (𝕜 := ℝ) v
  have hDs : ∀ v φ, tsupport (D v φ) ⊆ tsupport φ :=
    fun v φ => tsupport_evolution_fderiv_apply φ v
  have eqT : (∫ x in U, u x * D basisT ψ x) = -∫ x in U, T x * ψ x :=
    setIntegral_mul_evolution_directional_test hu hT basisT hdT hψ hc hs
  have eqH : ∀ i j,
      (∫ x in U, u x * D (basisV i) (D (basisV j) (fun y => A i j y * ψ y)) x) =
        ∫ x in U, (A i j x * H i j x) * ψ x := by
    intro i j
    have h := setIntegral_mul_evolution_second_test hu (hV i) (hH i j)
      (basisV i) (basisV j) (hdV i) (hdH i j) ((hA i j).mul hψ)
      hc.mul_left (tsupport_mul_subset_right.trans hs)
    grind
  have eqZ : ∀ i, (∫ x in U, u x * (β i x * D (basisZ i) ψ x)) =
      -∫ x in U, (β i x * Z i x) * ψ x := by
    intro i
    have he : D (basisZ i) (fun y => β i y * ψ y) =
        fun x => β i x * D (basisZ i) ψ x := by
      funext x
      dsimp only [D]
      rw [fderiv_fun_mul ((hβ i).differentiable (by simp) x)
        (hψ.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [fderiv_drift_transported_zero hb, mul_zero, add_zero]

    have h := setIntegral_mul_evolution_directional_test hu (hZ i) (basisZ i)
      (hdZ i) ((hβ i).mul hψ) hc.mul_left (tsupport_mul_subset_right.trans hs)
    change (∫ z in U, u z * D (basisZ i) (fun y => β i y * ψ y) z) = _ at h
    rw [he] at h
    convert h using 1
    congr 2
    funext x
    ring
  have iT : IntegrableOn (fun x => u x * D basisT ψ x) U volume :=
    (integrable_evolution_mul_test hu (hD basisT ψ hψ).continuous
      (hDc basisT ψ hc) ((hDs basisT ψ).trans hs)).integrableOn
  have iH : ∀ i j, IntegrableOn (fun x =>
      u x * D (basisV i) (D (basisV j) (fun y => A i j y * ψ y)) x) U volume := fun i j => (integrable_evolution_mul_test hu
      (hD _ _ (hD _ _ ((hA i j).mul hψ))).continuous
      (hDc _ _ (hDc _ _ hc.mul_left))
      ((hDs _ _).trans ((hDs _ _).trans (tsupport_mul_subset_right.trans hs)))).integrableOn
  have iZ : ∀ i, IntegrableOn (fun x => u x * (β i x * D (basisZ i) ψ x)) U volume :=
    fun i => (integrable_evolution_mul_test hu
      ((hβ i).continuous.mul (hD _ _ hψ).continuous)
      (hDc _ _ hc).mul_left (tsupport_mul_subset_right.trans ((hDs _ _).trans hs))).integrableOn
  have jT : IntegrableOn (fun x => T x * ψ x) U volume :=
    (integrable_evolution_mul_test hT hψ.continuous hc hs).integrableOn
  have jH : ∀ i j, IntegrableOn (fun x => (A i j x * H i j x) * ψ x) U volume :=
    fun i j => (integrable_evolution_mul_test ((hA i j).continuous.continuousOn.mul (hH i j))
      hψ.continuous hc hs).integrableOn
  have jZ : ∀ i, IntegrableOn (fun x => (β i x * Z i x) * ψ x) U volume :=
    fun i => (integrable_evolution_mul_test ((hβ i).continuous.continuousOn.mul (hZ i))
      hψ.continuous hc hs).integrableOn
  have sumInt {ι : Type} [Fintype ι] (f : ι → EvolutionVec n → ℝ)
      (hf : ∀ i, IntegrableOn (f i) U volume) :
      IntegrableOn (fun x => ∑ i, f i x) U volume :=
    integrable_finsetSum _ (fun i _ => hf i)
  change (∫ x in U, u x * (-D basisT ψ x +
    (∑ i, ∑ j, D (basisV i) (D (basisV j) (fun y => A i j y * ψ y)) x) -
    (∑ i, β i x * D (basisZ i) ψ x))) =
    ∫ x in U, (T x + (∑ i, ∑ j, A i j x * H i j x) +
      (∑ i, β i x * Z i x)) * ψ x
  have hleft : (fun x => u x * (-D basisT ψ x +
      (∑ i, ∑ j, D (basisV i) (D (basisV j) (fun y => A i j y * ψ y)) x) -
      (∑ i, β i x * D (basisZ i) ψ x))) =
      fun x => -(u x * D basisT ψ x) +
        (∑ i, ∑ j, u x * D (basisV i) (D (basisV j) (fun y => A i j y * ψ y)) x) -
        (∑ i, u x * (β i x * D (basisZ i) ψ x)) := by
    funext x
    simp [mul_add, mul_sub, Finset.mul_sum]

  rw [hleft]
  erw [integral_sub (iT.neg.add (sumInt _ (fun i => sumInt _ (iH i)))) (sumInt _ iZ),
    integral_add iT.neg (sumInt _ (fun i => sumInt _ (iH i))), integral_neg]
  erw [integral_finsetSum _ (fun i _ => sumInt _ (iH i))]
  simp_rw [integral_finsetSum _ (fun j _ => iH _ j)]
  erw [integral_finsetSum _ (fun i _ => iZ i)]
  simp_rw [eqT, eqH, eqZ]
  simp
  have hright : (fun x => (T x + (∑ i, ∑ j, A i j x * H i j x) +
      (∑ i, β i x * Z i x)) * ψ x) =
      fun x => T x * ψ x + (∑ i, ∑ j, (A i j x * H i j x) * ψ x) +
        (∑ i, (β i x * Z i x) * ψ x) := by
    funext x
    simp [add_mul, Finset.sum_mul]
  rw [hright]
  erw [integral_add (jT.add (sumInt _ (fun i => sumInt _ (jH i)))) (sumInt _ jZ),
    integral_add jT (sumInt _ (fun i => sumInt _ (jH i)))]
  erw [integral_finsetSum _ (fun i _ => sumInt _ (jH i))]
  simp_rw [integral_finsetSum _ (fun j _ => jH _ j)]
  erw [integral_finsetSum _ (fun i _ => jZ i)]

end KineticAleksandrovChallenge
