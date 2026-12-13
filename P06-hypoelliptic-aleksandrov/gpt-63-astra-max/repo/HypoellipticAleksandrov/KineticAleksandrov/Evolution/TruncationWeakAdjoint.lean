module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.HormanderBridgeOperator
public import HypoellipticAleksandrov.Parabolic.KrylovCylinder

/-!
# Divergence in packed coordinates

The Euclidean divergence `euclideanDivergence` of the Hörmander carriers (a sum over the
`1 + 2d` canonical basis vectors) is rewritten in the packed coordinates `(σ, v, z)` of
`BracketCoord`: for a field `V = packPoint s g h`,
`div V = ∂_σ s + ∑_j ∂_{v_j} g_j + ∑_l ∂_{z_l} h_l`.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

variable {n : ℕ}

theorem basisT_eq_basisVec : (basisT : EvolutionVec n) = PDE.basisVec 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rw [basisT, PDE.basisVec_apply, ite_eq_right_of_eq_false _ _ (eq_false (Fin.succ_ne_zero _))]
    refine Fin.addCases (fun a => ?_) (fun c => ?_) j <;>
      simp only [packPoint_diffused_apply, packPoint_transported_apply] <;> rfl

theorem basisV_eq_basisVec j :
    (basisV j) = PDE.basisVec (Fin.succ (Fin.castAdd n j)) := by
  funext i
  rw [PDE.basisVec_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · refine Fin.addCases (fun a => ?_) (fun c => ?_) k
    · simp [basisV, packPoint_diffused_apply, Pi.single_apply, Fin.succ_inj, Fin.castAdd_inj]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
      · simp only [basisV, packPoint_transported_apply]; rfl
      · grind

theorem basisZ_eq_basisVec l :
    (basisZ l) = PDE.basisVec (Fin.succ (Fin.natAdd n l)) := by
  funext i
  rw [PDE.basisVec_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · rfl
  · refine Fin.addCases (fun a => ?_) (fun c => ?_) k
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
      · simp only [basisZ, packPoint_diffused_apply]; rfl
      · grind
    · simp only [basisZ, packPoint_transported_apply, Pi.single_apply, Fin.succ_inj,
        Fin.natAdd_inj]

/-- The divergence of a differentiable field, split over the three coordinate blocks. -/
theorem euclideanDivergence_eq {V : EvolutionVec n → EvolutionVec n} {x}
    (hV : DifferentiableAt ℝ V x) :
    euclideanDivergence V x =
      fderiv ℝ (fun y => V y 0) x basisT +
        ∑ j, fderiv ℝ (fun y => V y (Fin.succ (Fin.castAdd n j))) x (basisV j) +
        ∑ l, fderiv ℝ (fun y => V y (Fin.succ (Fin.natAdd n l))) x (basisZ l) := by
  have key : ∀ i w,
      fderiv ℝ V x w i = fderiv ℝ (V · i) x w := by
    intro i w
    have := fderiv_pi (differentiableAt_pi.1 hV)
    have h2 : fderiv ℝ V x = fderiv ℝ V x := rfl
    rw [h2, this]
    rfl
  unfold euclideanDivergence
  rw [Fin.sum_univ_succ, Fin.sum_univ_add]
  simp only [key, basisT_eq_basisVec, basisV_eq_basisVec, basisZ_eq_basisVec]
  ring

/-- The divergence of a field in the packed form `packPoint s g h`. -/
theorem euclideanDivergence_packPoint {s} {g h : EvolutionVec n → PDE.Vec n}
    {x} (hs : DifferentiableAt ℝ s x)
    (hg : ∀ j, DifferentiableAt ℝ (fun y => g y j) x)
    (hh : ∀ l, DifferentiableAt ℝ (fun y => h y l) x) :
    euclideanDivergence (fun y => packPoint (s y) (g y) (h y)) x =
      fderiv ℝ s x basisT + ∑ j, fderiv ℝ (fun y => g y j) x (basisV j) +
        ∑ l, fderiv ℝ (fun y => h y l) x (basisZ l) := by
  have hV : DifferentiableAt ℝ (fun y => packPoint (s y) (g y) (h y)) x := by
    refine differentiableAt_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hs
    · refine Fin.addCases (fun a => ?_) (fun c => ?_) j
      · simpa using hg a
      · simpa only [packPoint_transported_apply] using hh c
  rw [euclideanDivergence_eq hV]
  simp only [packPoint_zero_apply, packPoint_diffused_apply, packPoint_transported_apply]

end HypoellipticAleksandrov.KineticAleksandrov.Evolution

/-!
# The formal adjoint of `Lop`, in the paper's form and in Hörmander's form

The companion paper, (A.2), writes the formal adjoint of
`Lop = ∂_σ + ∑ B_ij ∂_{v_i v_j} + b(v) · ∇_z` as
`Lop^* ψ = -∂_σ ψ + ∑_{i,j} ∂_{v_i v_j}(B_ij ψ) - b(v) · ∇_z ψ`.
`transportedAdjoint` is this expression in the packed coordinates `(σ, v, z)` of `BracketCoord`
(`regularizedAdjoint` adds `ε Δ_z ψ`).

The main results `hormanderAdjointTest_transportedFields` and
`hormanderAdjointTest_regularizedFields` identify `hormanderAdjointTest` (the carrier,
`-div(ψ X_0) + ∑ div(div(ψ X_i) X_i) + c ψ`, with `c = 0`) for the field families
`transportedFields B b` and `regularizedFields B b ε` with these expressions, for every smooth
test function `ψ` and at every point.
-/

open scoped MatrixOrder

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

variable {n : ℕ}

/-- The formal adjoint `Lop^* ψ = -∂_σ ψ + ∑_{i,j} ∂_{v_i v_j}(B_ij ψ) - b(v) · ∇_z ψ`
of the transported operator ((A.2)), in packed coordinates. -/
def transportedAdjoint (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
    (ψ : EvolutionVec n → ℝ) (x : EvolutionVec n) : ℝ :=
  -fderiv ℝ ψ x basisT +
    ∑ i, ∑ j, fderiv ℝ (fun y => fderiv ℝ (fun w =>
      B (timeCoord n w) (diffusedCoord n w) (transportedCoord n w) i j * ψ w) y (basisV j))
        x (basisV i) -
    ∑ l, b (diffusedCoord n x) l * fderiv ℝ ψ x (basisZ l)

/-- The formal adjoint `Lop^* ψ + ε Δ_z ψ` of the regularised operator `L_ε = Lop + ε Δ_z`
(companion paper, (A.2)), in packed coordinates. -/
def regularizedAdjoint (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n) (ε : ℝ)
    (ψ : EvolutionVec n → ℝ) (x : EvolutionVec n) : ℝ :=
  transportedAdjoint B b ψ x +
    ε * ∑ l, fderiv ℝ (fun y => fderiv ℝ ψ y (basisZ l)) x (basisZ l)

/-! ### Smoothness helpers -/

section
variable {f : EvolutionVec n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
include hf

theorem contDiff_fderiv_apply
    w : ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ f y w) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem differentiableAt_of_contDiff
    x : DifferentiableAt ℝ f x :=
  hf.differentiable (by simp) x

end

/-! ### Divergence of the squared fields -/

/-- The divergence of `w X_i` is `∑_k ∂_{v_k}(w β_ik)`. -/
theorem euclideanDivergence_smul_diffusionField {B}
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j)) {w : EvolutionVec n → ℝ}
    {x} (hw : DifferentiableAt ℝ w x) i :
    euclideanDivergence (fun y => w y • diffusionField B i y) x =
      ∑ k, fderiv ℝ (fun y => w y * sqrtCoeffAt B y i k) x (basisV k) := by
  rw [funext fun y => show w y • diffusionField B i y = packPoint 0 (w y * sqrtCoeffAt B y i ·) 0 from by
      rw [diffusionField, ← packPoint_smul]
      simp [Pi.smul_def], euclideanDivergence_packPoint (s := fun _ => 0)
    (g := fun y j => w y * sqrtCoeffAt B y i j) (h := fun _ => 0)
    (differentiableAt_const _) (fun j => hw.mul (differentiableAt_of_contDiff (hβ i j) x))
    (fun l => differentiableAt_const _)]
  simp

/-! ### Divergence of the drift field -/

theorem fderiv_drift_transported_zero {b : PDE.Vec n → PDE.Vec n} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    x l m :
    fderiv ℝ (fun y => b (diffusedCoord n y) l) x (basisZ m) = 0 := by
  have := ((contDiff_pi.1 hb l).differentiable (by simp) _).hasFDerivAt.comp x (diffusedCoord n).hasFDerivAt
  change fderiv ℝ ((b · l) ∘ diffusedCoord n) x (basisZ m) = 0
  rw [this.fderiv]
  simp [basisZ]

/-! ### The identity for `Lop` -/

section Identity

variable {B : FullKineticCoefficient n} {b : PDE.Vec n → PDE.Vec n} {lam Lam : ℝ}

section
variable (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j)) {φ : EvolutionVec n → ℝ}
  (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
include hβ hφ

theorem contDiff_divDiffusion i :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => ∑ j, fderiv ℝ (fun z => φ z * sqrtCoeffAt B z i j) y
      (basisV j)) :=
  ContDiff.sum fun j _ => contDiff_fderiv_apply (hφ.mul (hβ i j)) _

/-- The iterated divergence `div(div(φ X_i) X_i)` in explicit form. -/
theorem euclideanDivergence_euclideanDivergence_diffusion i (x : EvolutionVec n) :
    euclideanDivergence (fun y =>
        euclideanDivergence (fun q => φ q • diffusionField B i q) y • diffusionField B i y) x =
      ∑ k, fderiv ℝ (fun y => (∑ j, fderiv ℝ (fun z => φ z * sqrtCoeffAt B z i j) y (basisV j)) *
        sqrtCoeffAt B y i k) x (basisV k) := by
  have hw' := fun y =>
    euclideanDivergence_smul_diffusionField hβ (differentiableAt_of_contDiff hφ y) i
  have hwd : DifferentiableAt ℝ (fun y => euclideanDivergence
      (fun q => φ q • diffusionField B i q) y) x := by
    simp only [hw']
    exact differentiableAt_of_contDiff (contDiff_divDiffusion hβ hφ i) x
  rw [euclideanDivergence_smul_diffusionField hβ hwd i]
  simp [hw']

end

section
variable (hlam : 0 < lam)
include hlam

/-- Coefficient identity: `∑_j ∂_j(B_kj φ) = φ c_k + ∑_i div(φ X_i) β_ik`. -/
theorem sum_fderiv_coeff_mul (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    {φ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) k y :
    ∑ j, fderiv ℝ (fun w => B (timeCoord n w) (diffusedCoord n w) (transportedCoord n w) k j *
        φ w) y (basisV j) =
      φ y * driftCorrection B k y +
        ∑ i, (∑ j, fderiv ℝ (fun z => φ z * sqrtCoeffAt B z i j) y (basisV j)) *
          sqrtCoeffAt B y i k := by
  have hB' : ∀ j, (fun w => B (timeCoord n w) (diffusedCoord n w) (transportedCoord n w) k j *
      φ w) = fun w => ∑ i, sqrtCoeffAt B w i k * (φ w * sqrtCoeffAt B w i j) := by
    intro j
    funext w
    rw [← (show ∑ i, sqrtCoeffAt B w i k * sqrtCoeffAt B w i j = B (timeCoord n w) (diffusedCoord n w) (transportedCoord n w) k j from by
        set A := B (timeCoord n w) (diffusedCoord n w) (transportedCoord n w) with hA
        have hApd : A.PosDef := posDef_of_smul_one_le hlam (hell _ _ _).1
        have hsymm' := fun i k => by
          have := congrFun (congrFun ((CFC.sqrt_nonneg A).isSelfAdjoint.star_eq) k) i
          simpa using this
        have := congrFun (congrFun (CFC.sqrt_mul_sqrt_self A hApd.posSemidef.nonneg) k) j
        rw [Matrix.mul_apply] at this
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [sqrtCoeffAt, ← hA]
        rw [hsymm' i k]), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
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
    rw [fderiv_fun_mul (c := fun w => sqrtCoeffAt B w i k)
      (d := fun w => φ w * sqrtCoeffAt B w i j) (differentiableAt_of_contDiff (hβ i k) y)
      ((differentiableAt_of_contDiff hφ y).mul (differentiableAt_of_contDiff (hβ i j) y))]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have h1 : ∑ j, ∑ i, fderiv ℝ (sqrtCoeffAt B · i k) y (basisV j) *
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
  simp only [hs, Finset.sum_add_distrib]
  rw [h1, h2, add_comm]

/-- **Weak-form bridge for `Lop`.**  For a smooth test function `φ`, the carrier
`hormanderAdjointTest` of the field family `transportedFields B b` (with `c = 0`) is the paper's
formal adjoint `Lop^* φ` ((A.2)). -/
theorem hormanderAdjointTest_transportedFields
    (hB : IsSmoothFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hb : IsSmoothDrift b) {φ : EvolutionVec n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (x : EvolutionVec n) :
    hormanderAdjointTest (transportedFields B b) (fun _ => 0) φ x = transportedAdjoint B b φ x := by
  have hβ := contDiff_sqrtCoeffAt_entry hlam hB hell
  have hF := fun k i =>
    (contDiff_divDiffusion hβ hφ i).mul (hβ i k)
  have hRHS : ∀ k, ∑ j, fderiv ℝ (fun y => fderiv ℝ (fun w =>
      B (timeCoord n w) (diffusedCoord n w) (transportedCoord n w) k j * φ w) y (basisV j))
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
    simp only [add_apply, sum_apply]
  unfold hormanderAdjointTest transportedAdjoint
  simp only [transportedFields, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero]
  have euclideanDivergence_smul_driftField :
    euclideanDivergence (fun y => φ y • driftField B b y) x =
    fderiv ℝ φ x basisT + ∑ k, fderiv ℝ (fun y => -(φ y * driftCorrection B k y)) x (basisV k)
      + ∑ l, b (diffusedCoord n x) l * fderiv ℝ φ x (basisZ l) := by
    have hbl : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (fun y => b (diffusedCoord n y) l) := fun l =>
      (contDiff_pi.1 hb l).comp (diffusedCoord n).contDiff
    rw [(funext fun y => (show (φ y) • driftField B b y = packPoint (φ y) (fun k => -((φ y) * driftCorrection B k y)) (fun l => (φ y) * b (diffusedCoord n y) l) from by
        rw [driftField, ← packPoint_smul]
        simp [mul_one]
        congr 1
        funext k
        simp)), euclideanDivergence_packPoint (s := φ)
      (g := fun y k => -(φ y * driftCorrection B k y))
      (h := fun y l => φ y * b (diffusedCoord n y) l) (differentiableAt_of_contDiff hφ x)
      (fun k => ((differentiableAt_of_contDiff hφ x).mul
        (differentiableAt_of_contDiff ((contDiff_driftCorrection hβ) k) x)).neg)
      (fun l => (differentiableAt_of_contDiff hφ x).mul (differentiableAt_of_contDiff (hbl l) x))]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [fderiv_fun_mul (differentiableAt_of_contDiff hφ x) (differentiableAt_of_contDiff (hbl l) x)]
    simp [add_apply, smul_apply, fderiv_drift_transported_zero hb, smul_eq_mul, mul_zero, zero_add]
  rw [euclideanDivergence_smul_driftField]
  simp only [euclideanDivergence_euclideanDivergence_diffusion hβ hφ, hRHS,
    fderiv_fun_neg, neg_apply, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  ring

end

/-! ### The regularising fields -/

theorem smul_regularizingField ε w l x :
    w • regularizingField ε l x =
      packPoint 0 0 (fun m => w * (Pi.single l (Real.sqrt ε) : PDE.Vec n) m) := by
  rw [regularizingField, ← packPoint_smul]
  simp [Pi.smul_def]

/-- The divergence of `w Y_l` is `√ε ∂_{z_l} w`. -/
theorem euclideanDivergence_smul_regularizingField {w : EvolutionVec n → ℝ} {x}
    (hw : DifferentiableAt ℝ w x) ε l :
    euclideanDivergence (fun y => w y • regularizingField ε l y) x =
      Real.sqrt ε * fderiv ℝ w x (basisZ l) := by
  rw [funext fun y => smul_regularizingField ε (w y) l y, euclideanDivergence_packPoint (s := fun _ => 0)
    (g := fun _ => 0)
    (h := fun y m => w y * (Pi.single l (Real.sqrt ε) : PDE.Vec n) m)
    (differentiableAt_const _) (fun j => differentiableAt_const _)
    (fun m => hw.mul (differentiableAt_const _))]
  simp
  rw [Finset.sum_eq_single l]
  · rw [fderiv_mul_const hw]
    simp
  · intro m _ hm
    simp [hm]
  · simp

section
variable {ε : ℝ} (hε : 0 ≤ ε)
include hε

/-- The iterated divergence `div(div(φ Y_l) Y_l) = ε ∂_{z_l}² φ`. -/
theorem euclideanDivergence_euclideanDivergence_regularizing
    {φ : EvolutionVec n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) l (x : EvolutionVec n) :
    euclideanDivergence (fun y => euclideanDivergence (fun q => φ q • regularizingField ε l q) y •
        regularizingField ε l y) x =
      ε * fderiv ℝ (fun y => fderiv ℝ φ y (basisZ l)) x (basisZ l) := by
  have hw' := fun y =>
    euclideanDivergence_smul_regularizingField (differentiableAt_of_contDiff hφ y) ε l
  have hd : DifferentiableAt ℝ (fderiv ℝ φ · (basisZ l)) x :=
    differentiableAt_of_contDiff (contDiff_fderiv_apply hφ _) x
  have hwd : DifferentiableAt ℝ (fun y => euclideanDivergence
      (fun q => φ q • regularizingField ε l q) y) x := by
    simp [hw']
    exact hd.const_mul _
  rw [euclideanDivergence_smul_regularizingField hwd ε l]
  simp [hw']
  rw [fderiv_const_mul hd, smul_apply, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt hε]

/-- **Weak-form bridge for `L_ε`.**  For `ε ≥ 0` and a smooth test function `φ`, the carrier
`hormanderAdjointTest` of `regularizedFields B b ε` (with `c = 0`) is `Lop^* φ + ε Δ_z φ`. -/
theorem hormanderAdjointTest_regularizedFields (hlam : 0 < lam)
    (hB : IsSmoothFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hb : IsSmoothDrift b) {φ : EvolutionVec n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (x : EvolutionVec n) :
    hormanderAdjointTest (regularizedFields B b ε) (fun _ => 0) φ x =
      regularizedAdjoint B b ε φ x := by
  have h0 := hormanderAdjointTest_transportedFields hlam hB hell hb hφ x
  unfold hormanderAdjointTest at h0 ⊢
  simp only [transportedFields, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero] at h0
  simp only [regularizedFields, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    euclideanDivergence_euclideanDivergence_regularizing hε hφ]
  unfold regularizedAdjoint
  rw [← h0, add_assoc, ← Finset.mul_sum]

end

end Identity

end HypoellipticAleksandrov.KineticAleksandrov.Evolution

/-!
# Weak solutions of `Lop` and `L_ε` and the Hörmander weak equation

The notion of the companion paper, (A.2): a locally integrable `u` is a distributional
solution of `Lop u = g` on an open set `Ω` of `ℝ^{1+2d}` if
`∫_Ω u · Lop^* ψ = ∫_Ω g ψ` for every smooth `ψ` with compact support in `Ω`; for
`L_ε = Lop + ε Δ_z` the adjoint is `Lop^* ψ + ε Δ_z ψ`.  `IsDistributionalSolution` packages this
for any adjoint operator, `IsWeakTransportedSolution` and `IsWeakRegularizedSolution` specialise
it to `transportedAdjoint` and `regularizedAdjoint`.

The theorems `hasWeakHormanderEquation_transportedFields_iff` and
`hasWeakHormanderEquation_regularizedFields_iff` show that, for the field families of the bracket
files with zeroth-order coefficient `c = 0`, the carrier `HasWeakHormanderEquation` is
exactly "distributional solution of `Lop u = g`" (resp. `L_ε u = g`) together with the smoothness
of the right-hand side `g` on `Ω` that the carrier records.
-/

open MeasureTheory Set

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

variable {n : ℕ}

/-- `u` is a distributional solution of `L u = g` on `Ω` for the operator with formal adjoint
`Ladj`: `u` is locally integrable on `Ω` and `∫_Ω u · L^* ψ = ∫_Ω g ψ` for every smooth `ψ` with
compact support in `Ω`. -/
def IsDistributionalSolution (Ladj : (EvolutionVec n → ℝ) → EvolutionVec n → ℝ)
    (Ω : Set (EvolutionVec n)) (u g : EvolutionVec n → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧
    ∀ ψ : EvolutionVec n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ x in Ω, u x * Ladj ψ x) = ∫ x in Ω, g x * ψ x

/-- `u` is a distributional solution of `Lop u = g` on `Ω`
(`∫_Ω u · Lop^* ψ = ∫_Ω g ψ`). -/
def IsWeakTransportedSolution (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
    (Ω : Set (EvolutionVec n)) (u g : EvolutionVec n → ℝ) : Prop :=
  IsDistributionalSolution (transportedAdjoint B b) Ω u g

/-- `u` is a distributional solution of `L_ε u = g` on `Ω`
(`∫_Ω u · (Lop^* ψ + ε Δ_z ψ) = ∫_Ω g ψ`). -/
def IsWeakRegularizedSolution (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n) (ε : ℝ)
    (Ω : Set (EvolutionVec n)) (u g : EvolutionVec n → ℝ) : Prop :=
  IsDistributionalSolution (regularizedAdjoint B b ε) Ω u g

section Iff

variable {B : FullKineticCoefficient n} {b : PDE.Vec n → PDE.Vec n} {lam Lam : ℝ}

/-- **Weak-form bridge for `Lop`.**  A distributional solution of `Lop u = g` (with `g` smooth on
`Ω`) satisfies the Hörmander weak equation for `transportedFields B b`, `c = 0`. -/
theorem hasWeakHormanderEquation_transportedFields
    (hlam : 0 < lam) (hB : IsSmoothFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B) (hb : IsSmoothDrift b) {Ω} {u g}
    (hu : IsWeakTransportedSolution B b Ω u g) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g Ω) :
    HasWeakHormanderEquation Ω (transportedFields B b) (fun _ => 0) g u :=
  (show HasWeakHormanderEquation Ω (transportedFields B b) (fun _ => 0) g u ↔ IsWeakTransportedSolution B b Ω u g ∧ ContDiffOn ℝ (⊤ : ℕ∞) g Ω from by
      have key : ∀ ψ, ContDiff ℝ (⊤ : ℕ∞) ψ →
          hormanderAdjointTest (transportedFields B b) (fun _ => 0) ψ = transportedAdjoint B b ψ :=
        fun ψ hψ => funext (hormanderAdjointTest_transportedFields hlam hB hell hb hψ)
      constructor
      · grind
      · rintro ⟨⟨hu, h⟩, hg⟩
        refine ⟨hu, hg, fun ψ hψ hc hs => ?_⟩
        simpa only [key ψ hψ] using h ψ hψ hc hs).2 ⟨hu, hg⟩

end Iff

end HypoellipticAleksandrov.KineticAleksandrov.Evolution

/-!
# Transferring weak equations and smooth representatives across the coordinate bridge

Let `e = evolutionHomeomorph n : EvolutionVec n ≃ₜ KineticPoint n`, `(σ, v, z) ↦ ⟨σ, v, z⟩`.  A
function `u : KineticPoint n → ℝ` on a set `Ω ⊆ KineticPoint n` is pulled back to the packed
space as `u ∘ e` on `e ⁻¹' Ω`.  Since `e` is measure preserving
(`measurePreserving_evolutionHomeomorph`), local integrability, the integrals of the weak
equation and "equal almost everywhere" transfer verbatim:

* `isDistributionalSolution_comp_iff`: `u ∘ e` is a distributional solution on `e ⁻¹' Ω` iff
  `u` is locally integrable on `Ω` (for the `KineticPoint` volume) and
  `∫_Ω u(z) · L^*ψ(e⁻¹ z) dz = ∫_Ω g(z) ψ(e⁻¹ z) dz` for the smooth compactly supported
  `ψ` on the packed space with support in `e ⁻¹' Ω`;
* `ae_eq_comp_iff` and `contDiffOn_comp_iff`: the conclusion of the Hörmander theorem on the
  packed space (a smooth representative a.e. equal to `u ∘ e`) is the same as a representative
  `f ∘ e.symm` of `u` with `f ∘ e` smooth.
-/

open MeasureTheory Set
open HypoellipticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

variable {n : ℕ}

/-- The measurable embedding underlying the coordinate bridge. -/
theorem measurableEmbedding_evolutionHomeomorph :
    MeasurableEmbedding (evolutionHomeomorph n) :=
  (evolutionMeasurableEquiv n).measurableEmbedding

/-- Change of variables for set integrals along the coordinate bridge. -/
theorem setIntegral_comp_evolutionHomeomorph (F : KineticPoint n → ℝ) Ω :
    (∫ x in evolutionHomeomorph n ⁻¹' Ω, F (evolutionHomeomorph n x)) = ∫ z in Ω, F z :=
  measurePreserving_evolutionHomeomorph.setIntegral_preimage_emb
    measurableEmbedding_evolutionHomeomorph F Ω

/-- Local integrability transfers across the coordinate bridge (in both directions). -/
theorem locallyIntegrableOn_comp_evolutionHomeomorph_iff {f : KineticPoint n → ℝ}
    {Ω} :
    LocallyIntegrableOn (f ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' Ω) volume ↔
      LocallyIntegrableOn f Ω volume := by
  have hI : ∀ t, IntegrableOn (f ∘ evolutionHomeomorph n)
      (evolutionHomeomorph n ⁻¹' t) volume ↔ IntegrableOn f t volume := fun t =>
    (measurePreserving_evolutionHomeomorph (n := n)).integrableOn_comp_preimage (measurableEmbedding_evolutionHomeomorph)
  have hmap := (evolutionHomeomorph n).isOpenEmbedding.map_nhdsWithin_preimage_eq Ω
  constructor
  · intro h z hz
    have hz' : (evolutionHomeomorph n).symm z ∈ evolutionHomeomorph n ⁻¹' Ω := by simpa using hz
    obtain ⟨t, ht, hti⟩ := h _ hz'
    have hpre : evolutionHomeomorph n ⁻¹' ((evolutionHomeomorph n).symm ⁻¹' t) = t := by
      ext x; simp
    refine ⟨(evolutionHomeomorph n).symm ⁻¹' t, ?_, (hI _).1 (by rwa [hpre])⟩
    have := hmap ((evolutionHomeomorph n).symm z)
    rw [Homeomorph.apply_symm_apply] at this
    rw [← this, Filter.mem_map, hpre]
    exact ht
  · intro h x hx
    obtain ⟨t, ht, hti⟩ := h (evolutionHomeomorph n x) hx
    refine ⟨evolutionHomeomorph n ⁻¹' t, ?_, (hI t).2 hti⟩
    rw [← Filter.mem_map, hmap]
    exact ht

/-- Almost-everywhere equality transfers across the coordinate bridge. -/
theorem ae_eq_comp_evolutionHomeomorph_iff {f g : KineticPoint n → ℝ}
    {Ω} :
    (f ∘ evolutionHomeomorph n) =ᵐ[volume.restrict (evolutionHomeomorph n ⁻¹' Ω)]
        (g ∘ evolutionHomeomorph n) ↔ f =ᵐ[volume.restrict Ω] g := by
  rw [← ((measurePreserving_evolutionHomeomorph (n := n)).restrict_preimage_emb
    measurableEmbedding_evolutionHomeomorph Ω).map_eq, Filter.EventuallyEq, Filter.EventuallyEq,
    measurableEmbedding_evolutionHomeomorph.ae_map_iff]
  rfl

/-- Smoothness of `f ∘ e` on `e ⁻¹' Ω` is smoothness of `f` on `Ω` read through the continuous
linear equivalence `evolutionProdCLE n : EvolutionVec n ≃L[ℝ] ℝ × (ℝ^d × ℝ^d)`, i.e. in the
convention of `IsSmoothFullKineticCoefficient`. -/
theorem contDiffOn_comp_evolutionHomeomorph_iff {f : KineticPoint n → ℝ}
    {Ω} :
    ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' Ω) ↔
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => f ⟨q.1, q.2.1, q.2.2⟩)
        (KineticPoint.equivProd n '' Ω) := by
  have h1 : f ∘ evolutionHomeomorph n =
      (fun q => f ⟨q.1, q.2.1, q.2.2⟩) ∘ evolutionProdCLE n :=
    rfl
  have h2 : evolutionHomeomorph n ⁻¹' Ω =
      evolutionProdCLE n ⁻¹' (KineticPoint.equivProd n '' Ω) := by
    aesop
  rw [h1, h2]
  exact (evolutionProdCLE n).contDiffOn_comp_iff

/-! ### Weak equations -/

/-- **Weak equations transfer.**  `u ∘ e` is a distributional solution of `L v = g ∘ e` on
`e ⁻¹' Ω` (packed coordinates, test functions on `ℝ^{1+2d}`) iff `u` is locally integrable on
`Ω` for the `KineticPoint` volume and the weak identity holds with the integrals over `Ω` taken
for the `KineticPoint` volume. -/
theorem isDistributionalSolution_comp_iff
    Ladj Ω
    u g :
    IsDistributionalSolution Ladj (evolutionHomeomorph n ⁻¹' Ω) (u ∘ evolutionHomeomorph n)
        (g ∘ evolutionHomeomorph n) ↔
      LocallyIntegrableOn u Ω volume ∧
        ∀ ψ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ evolutionHomeomorph n ⁻¹' Ω →
          (∫ z in Ω, u z * Ladj ψ ((evolutionHomeomorph n).symm z)) =
            ∫ z in Ω, g z * ψ ((evolutionHomeomorph n).symm z) := by
  unfold IsDistributionalSolution
  rw [locallyIntegrableOn_comp_evolutionHomeomorph_iff]
  refine and_congr_right fun _ => forall_congr' fun ψ => imp_congr_right fun _ =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  have h1 := setIntegral_comp_evolutionHomeomorph
    (fun z => u z * Ladj ψ ((evolutionHomeomorph n).symm z)) Ω
  have h2 := setIntegral_comp_evolutionHomeomorph
    (fun z => g z * ψ ((evolutionHomeomorph n).symm z)) Ω
  simp only [Homeomorph.symm_apply_apply] at h1 h2
  rw [Function.comp_def, Function.comp_def, h1, h2]

/-- The kinetic-side weak equation for `Lop`: `u` is locally integrable on `Ω ⊆ KineticPoint n` and
`∫_Ω u(z) · Lop^*ψ(e⁻¹ z) dz = ∫_Ω g(z) ψ(e⁻¹ z) dz` for every smooth `ψ` on `ℝ^{1+2d}`
with compact support inside `e ⁻¹' Ω`. -/
def IsKineticWeakTransportedSolution (B : FullKineticCoefficient n)
    (b : PDE.Vec n → PDE.Vec n) (Ω : Set (KineticPoint n)) (u g : KineticPoint n → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧
    ∀ ψ : EvolutionVec n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ evolutionHomeomorph n ⁻¹' Ω →
      (∫ z in Ω, u z * transportedAdjoint B b ψ ((evolutionHomeomorph n).symm z)) =
        ∫ z in Ω, g z * ψ ((evolutionHomeomorph n).symm z)

/-- The kinetic-side weak equation for `L_ε = Lop + ε Δ_z`. -/
def IsKineticWeakRegularizedSolution (B : FullKineticCoefficient n)
    (b : PDE.Vec n → PDE.Vec n) (ε : ℝ) (Ω : Set (KineticPoint n)) (u g : KineticPoint n → ℝ) :
    Prop :=
  LocallyIntegrableOn u Ω volume ∧
    ∀ ψ : EvolutionVec n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ evolutionHomeomorph n ⁻¹' Ω →
      (∫ z in Ω, u z * regularizedAdjoint B b ε ψ ((evolutionHomeomorph n).symm z)) =
        ∫ z in Ω, g z * ψ ((evolutionHomeomorph n).symm z)

theorem isWeakTransportedSolution_comp_iff B
    b Ω u g :
    IsWeakTransportedSolution B b (evolutionHomeomorph n ⁻¹' Ω) (u ∘ evolutionHomeomorph n)
        (g ∘ evolutionHomeomorph n) ↔ IsKineticWeakTransportedSolution B b Ω u g :=
  isDistributionalSolution_comp_iff (transportedAdjoint B b) Ω u g

theorem isWeakRegularizedSolution_comp_iff B
    b ε Ω u g :
    IsWeakRegularizedSolution B b ε (evolutionHomeomorph n ⁻¹' Ω) (u ∘ evolutionHomeomorph n)
        (g ∘ evolutionHomeomorph n) ↔ IsKineticWeakRegularizedSolution B b ε Ω u g :=
  isDistributionalSolution_comp_iff (regularizedAdjoint B b ε) Ω u g

/-- **Kinetic weak equation ⇒ Hörmander weak equation (`ε ≥ 0`).**  As above for
`L_ε = Lop + ε Δ_z` and `regularizedFields B b ε`. -/
theorem hasWeakHormanderEquation_comp_regularizedFields {lam Lam ε} (hε : 0 ≤ ε)
    {B} {b} (hlam : 0 < lam)
    (hB : IsSmoothFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hb : IsSmoothDrift b) {Ω} {u g}
    (hu : IsKineticWeakRegularizedSolution B b ε Ω u g)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' Ω)) :
    HasWeakHormanderEquation (evolutionHomeomorph n ⁻¹' Ω) (regularizedFields B b ε)
      (fun _ => 0) (g ∘ evolutionHomeomorph n) (u ∘ evolutionHomeomorph n) :=
  by
    let Ω₀ := ⇑(evolutionHomeomorph n) ⁻¹' Ω
    let u₀ := u ∘ ⇑(evolutionHomeomorph n)
    let g₀ := g ∘ ⇑(evolutionHomeomorph n)
    have hu₀ := (isWeakRegularizedSolution_comp_iff B b ε Ω u g).2 hu
    exact (show HasWeakHormanderEquation Ω₀ (regularizedFields B b ε) (fun _ => 0) g₀ u₀ ↔ IsWeakRegularizedSolution B b ε Ω₀ u₀ g₀ ∧ ContDiffOn ℝ (⊤ : ℕ∞) g₀ Ω₀ from by
      have key : ∀ ψ, ContDiff ℝ (⊤ : ℕ∞) ψ →
          hormanderAdjointTest (regularizedFields B b ε) (fun _ => 0) ψ =
            regularizedAdjoint B b ε ψ :=
        fun ψ hψ => funext (hormanderAdjointTest_regularizedFields hε hlam hB hell hb hψ)
      constructor
      · grind
      · rintro ⟨⟨hu₀, h⟩, hg⟩
        refine ⟨hu₀, hg, fun ψ hψ hc hs => ?_⟩
        simpa only [key ψ hψ] using h ψ hψ hc hs).2 ⟨hu₀, hg⟩

/-- **Conclusion transfer.**  A smooth representative of `u ∘ e` on `e ⁻¹' Ω` (the conclusion of
the Hörmander theorem on the packed space) yields a representative `f ∘ e.symm` of `u` on `Ω`
that is smooth in packed coordinates and equals `u` almost everywhere on `Ω`. -/
theorem exists_kinetic_representative {Ω} {u}
    (h : ∃ f, ContDiffOn ℝ (⊤ : ℕ∞) f (evolutionHomeomorph n ⁻¹' Ω) ∧
      (u ∘ evolutionHomeomorph n) =ᵐ[volume.restrict (evolutionHomeomorph n ⁻¹' Ω)] f) :
    ∃ f : KineticPoint n → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' Ω) ∧
        u =ᵐ[volume.restrict Ω] f := by
  obtain ⟨f, hf, hae⟩ := h
  refine ⟨f ∘ (evolutionHomeomorph n).symm, ?_, ?_⟩
  · simpa [Function.comp_def] using hf
  · rw [← ae_eq_comp_evolutionHomeomorph_iff]
    simpa [Function.comp_def] using hae

end HypoellipticAleksandrov.KineticAleksandrov.Evolution

/-!
# Hörmander hypotheses for the transported operator and its regularisation

Packaging of the bracket check (Proposition 2.1) and of the regularised bracket
check (Proposition 2.1) in the exact shape of the hypotheses of the
Hörmander regularity theorem (`ContDiffOn` of every generator on an open set `Ω` and
`LieAlgebraSpansOn Ω X`), for the field families

* `transportedFields B b : Fin (d + 1) → ℝ^{1+2d} → ℝ^{1+2d}` for `Lop = X_0 + ∑ X_i²`;
* `regularizedFields B b ε : Fin (d + d + 1) → ℝ^{1+2d} → ℝ^{1+2d}` for
  `L_ε = X_0 + ∑ X_i² + ∑ Y_l²`.
-/

open scoped MatrixOrder

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

variable {n : ℕ}

/-- Spanning on a set implies spanning on any subset. -/
theorem lieAlgebraSpansOn_mono {k N} {Ω Ω'} (h : Ω' ⊆ Ω)
    {X : Fin (k + 1) → PDE.Vec N → PDE.Vec N} (hX : LieAlgebraSpansOn Ω X) :
    LieAlgebraSpansOn Ω' X :=
  fun x hx => hX x (h hx)

/-- **Proposition 2.1.**  Under the standing hypotheses of the evolution problem
(`B` smooth, symmetric, `lam I ≤ B ≤ Lam I`; `b` smooth with `ξ · Db ξ ≥ m`, `m > 0`), the
generators `X_0, X_1, …, X_d` of `Lop` are smooth on `ℝ^{1+2d}` and generate a Lie algebra
spanning every tangent space.  Valid also when `B` depends on `z`. -/
theorem hormander_hypotheses_transportedFields {lam Lam m} {B}
    {b} (hlam : 0 < lam) (hB : IsSmoothFullKineticCoefficient B)
    (hell : HasEverywhereLoewnerBounds lam Lam B) (hb : IsSmoothDrift b) (hm : 0 < m)
    (hcoerc : HasUnitDirectionDriftCoercivity m b) (Ω : Set (EvolutionVec n)) :
    (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (transportedFields B b i) Ω) ∧
      LieAlgebraSpansOn Ω (transportedFields B b) :=
  ⟨fun i => (show ContDiff ℝ (⊤ : ℕ∞) (transportedFields B b i) from by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact contDiff_driftField (contDiff_sqrtCoeffAt_entry hlam hB hell) hb
      · exact contDiff_diffusionField (contDiff_sqrtCoeffAt_entry hlam hB hell) j).contDiffOn,
    lieAlgebraSpansOn_mono (Set.subset_univ Ω)
      (lieAlgebraSpansOn_transportedFields hlam hB hell hb hm hcoerc)⟩

end HypoellipticAleksandrov.KineticAleksandrov.Evolution

/-!
# Hörmander regularity for `L_ε` and for the transported operator

Consequences of Hörmander's hypoellipticity theorem (`HormanderHypoellipticityStatement`),
taken as an explicit hypothesis ``.

* `exists_smooth_viscous_kinetic_representative` (Proposition 2.1): for `ε > 0`, a locally
  integrable distributional solution of `L_ε u = 0` on an open set
  `U ⊆ KineticPoint n` has a representative that is smooth in packed coordinates on the preimage
  of `U` and equals `u` almost everywhere on `U`.
* `exists_smooth_kinetic_representative` (Proposition 2.1): the same for
  `ε = 0`, i.e. for the transported operator, using the drift coercivity for the bracket check.
* `eqOn_of_ae_eq_of_continuousOn_kinetic`: a continuous candidate agrees pointwise with such a
  smooth representative (the identification step used after continuity is established).

The conclusion is an almost-everywhere smooth representative, not pointwise smoothness of `u`.
The statements below use only the standing hypotheses that the proofs need
(`0 < lam`, `B` smooth, Loewner bounds, `b` smooth, and for `ε = 0` also `0 < m` with drift
coercivity); the standing hypotheses of the evolution problem therefore specialise to them.
-/

open MeasureTheory Set
open HypoellipticAleksandrov
open scoped MatrixOrder

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

variable {n : ℕ}

/-- **Smooth representative** (Proposition 2.1).  Assuming Hörmander's theorem
``, a locally integrable distributional solution `u` of `L_ε u = 0` (`ε > 0`) on an open
`U ⊆ KineticPoint n` has a representative `v`, smooth in packed coordinates on the preimage of `U`,
with `u = v` almost everywhere on `U`. -/
theorem exists_smooth_viscous_kinetic_representative {lam Lam}
    {B} {b} (hlam : 0 < lam)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B) (hb_smooth : IsSmoothDrift b)
    U (hU : IsOpen U) ε (hε : 0 < ε) u
    (hu : IsKineticWeakRegularizedSolution B b ε U u (fun _ => 0)) :
    ∃ v,
      ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' U) ∧
        u =ᵐ[volume.restrict U] v := by
  obtain ⟨hX, hspan⟩ :
    (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (regularizedFields B b ε i) (evolutionHomeomorph n ⁻¹' U)) ∧
    LieAlgebraSpansOn (evolutionHomeomorph n ⁻¹' U) (regularizedFields B b ε) :=
    ⟨fun i =>
      (show ContDiff ℝ (⊤ : ℕ∞) (regularizedFields B b ε i) from by
          refine Fin.cases ?_ (fun j => ?_) i
          · exact contDiff_driftField (contDiff_sqrtCoeffAt_entry hlam hB_smooth hB_ell) hb_smooth
          · refine Fin.addCases (fun a => ?_) (fun c => ?_) j
            · simpa [regularizedFields] using
                contDiff_diffusionField (contDiff_sqrtCoeffAt_entry hlam hB_smooth hB_ell) a
            · simpa only [regularizedFields, Fin.cons_succ, Fin.append_right] using
                contDiff_regularizingField ε c).contDiffOn,
      lieAlgebraSpansOn_mono (Set.subset_univ (evolutionHomeomorph n ⁻¹' U))
        (by
          intro x _
          set W := Submodule.span ℝ
            (Set.range (LieWord.eval (regularizedFields B b ε) · x)) with hW
          have hgen : ∀ i, regularizedFields B b ε i x ∈ W := fun i =>
            Submodule.subset_span ⟨LieWord.generator i, rfl⟩
          have hv := packPoint_diffused_mem (posDef_sqrtCoeffAt hlam hB_ell x) (fun i => by
            have := hgen (Fin.succ (Fin.castAdd n i))
            simpa [regularizedFields] using this)
          have hz := packPoint_transported_mem_of_regularizing hε (fun l => by
            have := hgen (Fin.succ (Fin.natAdd n l))
            simpa only [regularizedFields, Fin.cons_succ, Fin.append_right] using this)
          refine eq_top_of_blocks ?_ hv hz
          have e : packPoint 1 0 0 = driftField B b x -
              packPoint 0 (- driftCorrection B · x) 0 - packPoint 0 0 (b (diffusedCoord n x)) := by
            refine ext_coords ?_ ?_ ?_ <;> simp [driftField]
          rw [e]
          exact W.sub_mem (W.sub_mem (hgen 0) (hv _)) (hz _))⟩
  exact exists_kinetic_representative
    (exists_smooth_aeRepresentative_of_hormander ((evolutionHomeomorph n).continuous.isOpen_preimage U hU) _ _ _ _ hX hspan
      contDiffOn_const (hasWeakHormanderEquation_comp_regularizedFields hε.le hlam hB_smooth hB_ell
        hb_smooth hu (contDiffOn_const)))

/-- **Smooth representative** (Proposition 2.1, Hörmander part).  Assuming the Hörmander
theorem ``, a locally integrable distributional solution `u` of `Lop u = 0` for the transported
operator on an open `U ⊆ KineticPoint n` has a representative `v`, smooth in packed coordinates
on the preimage of `U`, with `u = v` almost everywhere on `U`.  The bracket check uses `0 < m` and
unit-direction drift coercivity. -/
theorem exists_smooth_kinetic_representative {lam Lam m}
    {B} {b} (hlam : 0 < lam)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B) (hb_smooth : IsSmoothDrift b)
    (hm : 0 < m) (hb_coercive : HasUnitDirectionDriftCoercivity m b)
    U (hU : IsOpen U) u
    (hu : IsKineticWeakTransportedSolution B b U u (fun _ => 0)) :
    ∃ v,
      ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' U) ∧
        u =ᵐ[volume.restrict U] v := by
  obtain ⟨hX, hspan⟩ :=
    hormander_hypotheses_transportedFields hlam hB_smooth hB_ell hb_smooth hm hb_coercive
      (evolutionHomeomorph n ⁻¹' U)
  exact exists_kinetic_representative
    (exists_smooth_aeRepresentative_of_hormander ((evolutionHomeomorph n).continuous.isOpen_preimage U hU) _ _ _ _ hX hspan
      contDiffOn_const (hasWeakHormanderEquation_transportedFields hlam hB_smooth hB_ell hb_smooth
          ((isWeakTransportedSolution_comp_iff B b U u (fun x => 0)).2 hu) (contDiffOn_const)))

/-- Identification of a continuous candidate with a smooth representative: two functions that
are continuous in packed coordinates on the preimage of an open `U` and agree almost everywhere
on `U` agree at every point of `U`. -/
theorem eqOn_of_ae_eq_of_continuousOn_kinetic {U} (hU : IsOpen U)
    {v w : KineticPoint n → ℝ}
    (hv : ContinuousOn (v ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' U))
    (hw : ContinuousOn (w ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' U))
    (hae : v =ᵐ[volume.restrict U] w) : EqOn v w U := by
  intro x hx
  have := (Measure.eqOn_open_of_ae_eq (ae_eq_comp_evolutionHomeomorph_iff.2 hae)
    ((evolutionHomeomorph n).continuous.isOpen_preimage U hU) hv hw) (show (evolutionHomeomorph n).symm x ∈ evolutionHomeomorph n ⁻¹' U by simpa using hx)
  simpa using this

end HypoellipticAleksandrov.KineticAleksandrov.Evolution

namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution

open Set MeasureTheory
open scoped Topology

/-! # Compactly supported directional integration by parts in evolution coordinates -/

section
variable {n : ℕ}

/-- Multiplication by a compactly supported test is integrable locally. -/
theorem integrable_evolution_mul_test {U} {f ψ : EvolutionVec n → ℝ}
    (hf : ContinuousOn f U) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hsub : tsupport ψ ⊆ U) : Integrable (fun z => f z * ψ z) := by
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp
    (((hf.mono hsub).integrableOn_compact hc.isCompact).mul_continuousOn hψ.continuousOn hc.isCompact)
  intro z hz
  exact tsupport_mul_subset_right (subset_closure hz)

/-- Local continuous line derivatives give integration by parts against a compact smooth test. -/
theorem setIntegral_mul_evolution_directional_test {U} {f df φ : EvolutionVec n → ℝ}
    (hf : ContinuousOn f U) (hdf : ContinuousOn df U) v
    (hd : ∀ z ∈ U, HasLineDerivAt ℝ f (df z) z v)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ U) :
    (∫ z in U, f z * fderiv ℝ φ z v) = -∫ z in U, df z * φ z := by
  have hDsub : tsupport (fderiv ℝ φ · v) ⊆ tsupport φ := by
    refine (closure_mono ?_).trans (tsupport_fderiv_subset ℝ)
    intro z hz
    rw [Function.mem_support] at hz ⊢
    intro hzero
    exact hz (by simp [hzero])
  have hglobal := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (integrable_evolution_mul_test hdf hφ.continuous hc hsub)
    (integrable_evolution_mul_test hf ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply (𝕜 := ℝ) v) (hDsub.trans hsub))
    (integrable_evolution_mul_test hf hφ.continuous hc hsub)
    (fun z hz => hd z (hsub hz))
    (fun z _ => (hφ.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt v)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => ?_),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => ?_)]
  · exact hglobal
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hsub h)), mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hz ((hDsub.trans hsub) h)), mul_zero]

/-- A directional derivative does not enlarge the support of a smooth test. -/
theorem tsupport_evolution_fderiv_apply (φ : EvolutionVec n → ℝ)
    v :
    tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := by
  refine (closure_mono ?_).trans (tsupport_fderiv_subset ℝ)
  intro x hx
  rw [Function.mem_support] at hx ⊢
  intro hz
  exact hx (by simp [hz])

/-- Two compactly supported integrations by parts transfer two spatial derivatives. -/
theorem setIntegral_mul_evolution_second_test {U} {f df ddf φ : EvolutionVec n → ℝ}
    (hf : ContinuousOn f U) (hdf : ContinuousOn df U) (hddf : ContinuousOn ddf U)
    v w
    (hd : ∀ x ∈ U, HasLineDerivAt ℝ f (df x) x v)
    (hdd : ∀ x ∈ U, HasLineDerivAt ℝ df (ddf x) x w)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ U) :
    (∫ x in U, f x * fderiv ℝ (fun y => fderiv ℝ φ y w) x v) =
      ∫ x in U, ddf x * φ x := by
  rw [setIntegral_mul_evolution_directional_test hf hdf v hd
    ((hφ.fderiv_right (by simp)).clm_apply (contDiff_const))
    (hc.fderiv_apply (𝕜 := ℝ) w) ((tsupport_evolution_fderiv_apply φ w).trans hsub),
    setIntegral_mul_evolution_directional_test hdf hddf w hdd hφ hc hsub, neg_neg]

end

/-! # Adjoint integration for continuous anisotropic directional jets -/

/-- Integration against the formal adjoint equals integration of the corresponding
continuous anisotropic jet. Every derivative relation is used in integration by parts. -/
theorem integral_regularizedAdjoint_of_jets
    {n} {U}
    B b ε
    (hB : IsSmoothFullKineticCoefficient B) (hb : IsSmoothDrift b)
    u T (V Z : Fin n → EvolutionVec n → ℝ)
    (H : Fin n → Fin n → EvolutionVec n → ℝ) (K : Fin n → EvolutionVec n → ℝ)
    (hu : ContinuousOn u U) (hT : ContinuousOn T U)
    (hV : ∀ i, ContinuousOn (V i) U) (hZ : ∀ i, ContinuousOn (Z i) U)
    (hH : ∀ i j, ContinuousOn (H i j) U) (hK : ∀ i, ContinuousOn (K i) U)
    (hdT : ∀ x ∈ U, HasLineDerivAt ℝ u (T x) x basisT)
    (hdV : ∀ i x, x ∈ U → HasLineDerivAt ℝ u (V i x) x (basisV i))
    (hdZ : ∀ i x, x ∈ U → HasLineDerivAt ℝ u (Z i x) x (basisZ i))
    (hdH : ∀ i j x, x ∈ U → HasLineDerivAt ℝ (V i) (H i j x) x (basisV j))
    (hdK : ∀ i x, x ∈ U → HasLineDerivAt ℝ (Z i) (K i x) x (basisZ i))
    ψ (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    (∫ x in U, u x * regularizedAdjoint B b ε ψ x) =
      ∫ x in U, (T x +
        (∑ i, ∑ j, B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x) i j * H i j x) +
        (∑ i, b (diffusedCoord n x) i * Z i x) + ε * ∑ i, K i x) * ψ x := by
  let A i j (x : EvolutionVec n) :=
    B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x) i j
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
    convert h using 1
    congr 1
    funext x
    ring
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
      change β i x * fderiv ℝ ψ x (basisZ i) +
        ψ x * fderiv ℝ (fun y => b (diffusedCoord n y) i) x (basisZ i) = _
      rw [fderiv_drift_transported_zero hb, mul_zero, add_zero]

    have h := setIntegral_mul_evolution_directional_test hu (hZ i) (basisZ i)
      (hdZ i) ((hβ i).mul hψ) hc.mul_left (tsupport_mul_subset_right.trans hs)
    change (∫ z in U, u z * D (basisZ i) (fun y => β i y * ψ y) z) = _ at h
    rw [he] at h
    convert h using 1
    congr 2
    funext x
    ring
  have eqK : ∀ i, (∫ x in U, u x * D (basisZ i) (D (basisZ i) ψ) x) =
      ∫ x in U, K i x * ψ x := fun i =>
    setIntegral_mul_evolution_second_test hu (hZ i) (hK i) (basisZ i) (basisZ i)
      (hdZ i) (hdK i) hψ hc hs
  have iT : IntegrableOn (fun x => u x * D basisT ψ x) U volume :=
    (integrable_evolution_mul_test hu (hD basisT ψ hψ).continuous
      (hDc basisT ψ hc) ((hDs basisT ψ).trans hs)).integrableOn
  have iH : ∀ i j, IntegrableOn (fun x =>
      u x * D (basisV i) (D (basisV j) (fun y => A i j y * ψ y)) x) U volume := by
    intro i j
    exact (integrable_evolution_mul_test hu
      (hD _ _ (hD _ _ ((hA i j).mul hψ))).continuous
      (hDc _ _ (hDc _ _ hc.mul_left))
      ((hDs _ _).trans ((hDs _ _).trans (tsupport_mul_subset_right.trans hs)))).integrableOn
  have iZ : ∀ i, IntegrableOn (fun x => u x * (β i x * D (basisZ i) ψ x)) U volume :=
    fun i => (integrable_evolution_mul_test hu
      ((hβ i).continuous.mul (hD _ _ hψ).continuous)
      (hDc _ _ hc).mul_left (tsupport_mul_subset_right.trans ((hDs _ _).trans hs))).integrableOn
  have iK : ∀ i, IntegrableOn (fun x => u x * D (basisZ i) (D (basisZ i) ψ) x) U volume :=
    fun i => (integrable_evolution_mul_test hu (hD _ _ (hD _ _ hψ)).continuous
      (hDc _ _ (hDc _ _ hc)) ((hDs _ _).trans ((hDs _ _).trans hs))).integrableOn
  have jT : IntegrableOn (fun x => T x * ψ x) U volume :=
    (integrable_evolution_mul_test hT hψ.continuous hc hs).integrableOn
  have jH : ∀ i j, IntegrableOn (fun x => (A i j x * H i j x) * ψ x) U volume :=
    fun i j => (integrable_evolution_mul_test ((hA i j).continuous.continuousOn.mul (hH i j))
      hψ.continuous hc hs).integrableOn
  have jZ : ∀ i, IntegrableOn (fun x => (β i x * Z i x) * ψ x) U volume :=
    fun i => (integrable_evolution_mul_test ((hβ i).continuous.continuousOn.mul (hZ i))
      hψ.continuous hc hs).integrableOn
  have jK : ∀ i, IntegrableOn (fun x => K i x * ψ x) U volume :=
    fun i => (integrable_evolution_mul_test (hK i) hψ.continuous hc hs).integrableOn
  have sumInt {ι : Type} [Fintype ι] (f : ι → EvolutionVec n → ℝ)
      (hf : ∀ i, IntegrableOn (f i) U volume) :
      IntegrableOn (fun x => ∑ i, f i x) U volume :=
    integrable_finsetSum _ (fun i _ => hf i)
  change (∫ x in U, u x * (-D basisT ψ x +
    (∑ i, ∑ j, D (basisV i) (D (basisV j) (fun y => A i j y * ψ y)) x) -
    (∑ i, β i x * D (basisZ i) ψ x) + ε * ∑ i, D (basisZ i) (D (basisZ i) ψ) x)) =
    ∫ x in U, (T x + (∑ i, ∑ j, A i j x * H i j x) +
      (∑ i, β i x * Z i x) + ε * ∑ i, K i x) * ψ x
  have hleft : (fun x => u x * (-D basisT ψ x +
      (∑ i, ∑ j, D (basisV i) (D (basisV j) (fun y => A i j y * ψ y)) x) -
      (∑ i, β i x * D (basisZ i) ψ x) + ε * ∑ i, D (basisZ i) (D (basisZ i) ψ) x)) =
      fun x => -(u x * D basisT ψ x) +
        (∑ i, ∑ j, u x * D (basisV i) (D (basisV j) (fun y => A i j y * ψ y)) x) -
        (∑ i, u x * (β i x * D (basisZ i) ψ x)) +
        ε * ∑ i, u x * D (basisZ i) (D (basisZ i) ψ) x := by
    funext x
    simp only [mul_add, mul_sub, mul_neg, Finset.mul_sum]
    congr 1
    simp only [mul_left_comm]
  rw [hleft]
  erw [integral_add ((iT.neg.add (sumInt _ (fun i => sumInt _ (iH i)))).sub
    (sumInt _ iZ)) ((sumInt _ iK).const_mul ε),
    integral_sub (iT.neg.add (sumInt _ (fun i => sumInt _ (iH i)))) (sumInt _ iZ),
    integral_add iT.neg (sumInt _ (fun i => sumInt _ (iH i))), integral_neg,
    integral_const_mul]
  erw [integral_finsetSum _ (fun i _ => sumInt _ (iH i))]
  simp_rw [integral_finsetSum _ (fun j _ => iH _ j)]
  erw [integral_finsetSum _ (fun i _ => iZ i),
    integral_finsetSum _ (fun i _ => iK i)]
  simp_rw [eqT, eqH, eqZ, eqK]
  simp only [neg_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hright : (fun x => (T x + (∑ i, ∑ j, A i j x * H i j x) +
      (∑ i, β i x * Z i x) + ε * ∑ i, K i x) * ψ x) =
      fun x => T x * ψ x + (∑ i, ∑ j, (A i j x * H i j x) * ψ x) +
        (∑ i, (β i x * Z i x) * ψ x) + ε * ∑ i, K i x * ψ x := by
    funext x
    simp only [add_mul, Finset.sum_mul, mul_assoc, Finset.mul_sum]
  rw [hright]
  erw [integral_add ((jT.add (sumInt _ (fun i => sumInt _ (jH i)))).add
    (sumInt _ jZ)) ((sumInt _ jK).const_mul ε),
    integral_add (jT.add (sumInt _ (fun i => sumInt _ (jH i)))) (sumInt _ jZ),
    integral_add jT (sumInt _ (fun i => sumInt _ (jH i))), integral_const_mul]
  erw [integral_finsetSum _ (fun i _ => sumInt _ (jH i))]
  simp_rw [integral_finsetSum _ (fun j _ => jH _ j)]
  erw [integral_finsetSum _ (fun i _ => jZ i), integral_finsetSum _ (fun i _ => jK i)]

end HypoellipticAleksandrov.KineticAleksandrov.Evolution
