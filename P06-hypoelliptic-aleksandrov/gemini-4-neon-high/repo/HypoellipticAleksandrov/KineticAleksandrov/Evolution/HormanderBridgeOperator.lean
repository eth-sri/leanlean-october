module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BracketHormander
public import HypoellipticAleksandrov.KineticAleksandrov.Operator
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.HormanderBridgeCoord

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution
open PDE Real

section
variable {n : ℕ}

theorem basisT_eq_basisVec : (basisT : EvolutionVec n) = basisVec 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [basisT, basisVec]
  · rw [basisT, basisVec_apply, ite_eq_right_of_eq_false _ _ (eq_false (Fin.succ_ne_zero _))]
    refine Fin.addCases (fun a => ?_) (fun c => ?_) j <;>
      simp only [packPoint_diffused_apply, packPoint_transported_apply] <;> rfl

theorem basisV_eq_basisVec (j : Fin n) :
    (basisV j : EvolutionVec n) = basisVec (Fin.succ (Fin.castAdd n j)) := by
  funext i
  rw [basisVec_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Fin.succ_ne_zero _).symm)]
    simp [basisV]
  · refine Fin.addCases (fun a => ?_) (fun c => ?_) k
    · simp only [basisV, packPoint_diffused_apply, Pi.single_apply, Fin.succ_inj,
        Fin.castAdd_inj]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
      · simp only [basisV, packPoint_transported_apply]; rfl
      · simp only [Fin.ext_iff, Fin.val_succ, Fin.val_natAdd, Fin.val_castAdd]
        omega

theorem basisZ_eq_basisVec (l : Fin n) :
    (basisZ l : EvolutionVec n) = basisVec (Fin.succ (Fin.natAdd n l)) := by
  funext i
  rw [basisVec_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (Fin.succ_ne_zero _).symm)]
    simp [basisZ]
  · refine Fin.addCases (fun a => ?_) (fun c => ?_) k
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
      · simp only [basisZ, packPoint_diffused_apply]; rfl
      · simp only [Fin.ext_iff, Fin.val_succ, Fin.val_natAdd, Fin.val_castAdd]
        omega
    · simp only [basisZ, packPoint_transported_apply, Pi.single_apply, Fin.succ_inj,
        Fin.natAdd_inj]

/-- The divergence of a differentiable field, split over the three coordinate blocks. -/
theorem euclideanDivergence_eq {V : EvolutionVec n → EvolutionVec n} {x : EvolutionVec n}
    (hV : DifferentiableAt ℝ V x) :
    euclideanDivergence V x =
      fderiv ℝ (fun y => V y 0) x basisT +
        ∑ j, fderiv ℝ (fun y => V y (Fin.succ (Fin.castAdd n j))) x (basisV j) +
        ∑ l, fderiv ℝ (fun y => V y (Fin.succ (Fin.natAdd n l))) x (basisZ l) := by
  have hcomp := differentiableAt_pi.1 hV
  have key : ∀ (i : Fin (EvolutionDim n)) (w : EvolutionVec n),
      fderiv ℝ V x w i = fderiv ℝ (fun y => V y i) x w := by
    intro i w
    have := fderiv_pi (𝕜 := ℝ) (φ := fun i y => V y i) (x := x) hcomp
    have h2 : fderiv ℝ V x = fderiv ℝ (fun y i => V y i) x := rfl
    rw [h2, this]
    rfl
  unfold euclideanDivergence
  rw [Fin.sum_univ_succ, Fin.sum_univ_add]
  simp only [key, basisT_eq_basisVec, basisV_eq_basisVec, basisZ_eq_basisVec]
  ring

/-- The divergence of a field in the packed form `packPoint s g h`. -/
theorem euclideanDivergence_packPoint {s : EvolutionVec n → ℝ} {g h : EvolutionVec n → Vec n}
    {x : EvolutionVec n} (hs : DifferentiableAt ℝ s x)
    (hg : ∀ j, DifferentiableAt ℝ (fun y => g y j) x)
    (hh : ∀ l, DifferentiableAt ℝ (fun y => h y l) x) :
    euclideanDivergence (fun y => packPoint (s y) (g y) (h y)) x =
      fderiv ℝ s x basisT + ∑ j, fderiv ℝ (fun y => g y j) x (basisV j) +
        ∑ l, fderiv ℝ (fun y => h y l) x (basisZ l) := by
  have hV : DifferentiableAt ℝ (fun y => packPoint (s y) (g y) (h y)) x := by
    refine differentiableAt_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [packPoint_zero_apply] using hs
    · refine Fin.addCases (fun a => ?_) (fun c => ?_) j
      · simpa only [packPoint_diffused_apply] using hg a
      · simpa only [packPoint_transported_apply] using hh c
  rw [euclideanDivergence_eq hV]
  simp only [packPoint_zero_apply, packPoint_diffused_apply, packPoint_transported_apply]
end

section
open scoped MatrixOrder
variable {n : ℕ}

/-- The formal adjoint `Lop^* ψ = -∂_σ ψ + ∑_{i,j} ∂_{v_i v_j}(B_ij ψ) - b(v) · ∇_z ψ`
of the transported operator ((A.2)), in packed coordinates. -/
def transportedAdjoint (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (ψ : EvolutionVec n → ℝ) (x : EvolutionVec n) : ℝ :=
  -fderiv ℝ ψ x basisT +
    ∑ i, ∑ j, fderiv ℝ (fun y => fderiv ℝ (fun w =>
      B (timeCoord n w) (diffusedCoord n w) (transportedCoord n w) i j * ψ w) y (basisV j))
        x (basisV i) -
    ∑ l, b (diffusedCoord n x) l * fderiv ℝ ψ x (basisZ l)

/-- The formal adjoint `Lop^* ψ + ε Δ_z ψ` of the regularised operator `L_ε = Lop + ε Δ_z`
(companion paper, (A.2)), in packed coordinates. -/
def regularizedAdjoint (B : FullKineticCoefficient n) (b : Vec n → Vec n) (ε : ℝ)
    (ψ : EvolutionVec n → ℝ) (x : EvolutionVec n) : ℝ :=
  transportedAdjoint B b ψ x +
    ε * ∑ l, fderiv ℝ (fun y => fderiv ℝ ψ y (basisZ l)) x (basisZ l)

/-! ### Smoothness helpers -/

theorem contDiff_fderiv_apply {f : EvolutionVec n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (w : EvolutionVec n) : ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ f y w) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem differentiableAt_of_contDiff {f : EvolutionVec n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : EvolutionVec n) : DifferentiableAt ℝ f x :=
  hf.differentiable (by simp) x

/-! ### Divergence of the squared fields -/

theorem smul_diffusionField {B : FullKineticCoefficient n} (w : ℝ) (i : Fin n)
    (x : EvolutionVec n) :
    w • diffusionField B i x = packPoint 0 (fun j => w * sqrtCoeffAt B x i j) 0 := by
  rw [diffusionField, ← packPoint_smul]
  simp [Pi.smul_def]

/-- The divergence of `w X_i` is `∑_k ∂_{v_k}(w β_ik)`. -/
theorem euclideanDivergence_smul_diffusionField {B : FullKineticCoefficient n}
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j)) {w : EvolutionVec n → ℝ}
    {x : EvolutionVec n} (hw : DifferentiableAt ℝ w x) (i : Fin n) :
    euclideanDivergence (fun y => w y • diffusionField B i y) x =
      ∑ k, fderiv ℝ (fun y => w y * sqrtCoeffAt B y i k) x (basisV k) := by
  have hfun :=
    funext fun y => smul_diffusionField (B := B) (w y) i y
  rw [hfun, euclideanDivergence_packPoint (s := fun _ => (0 : ℝ))
    (g := fun y j => w y * sqrtCoeffAt B y i j) (h := fun _ => (0 : Vec n))
    (differentiableAt_const _) (fun j => hw.mul (differentiableAt_of_contDiff (hβ i j) x))
    (fun l => differentiableAt_const _)]
  simp

/-! ### Divergence of the drift field -/

theorem smul_driftField {B : FullKineticCoefficient n} {b : Vec n → Vec n} (w : ℝ)
    (x : EvolutionVec n) :
    w • driftField B b x =
      packPoint w (fun k => -(w * driftCorrection B k x))
        (fun l => w * b (diffusedCoord n x) l) := by
  rw [driftField, ← packPoint_smul]
  simp
  congr 1
  funext k
  simp

theorem fderiv_drift_transported_zero {b : Vec n → Vec n} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (x : EvolutionVec n) (l m : Fin n) :
    fderiv ℝ (fun y => b (diffusedCoord n y) l) x (basisZ m) = 0 := by
  have hbl : DifferentiableAt ℝ (fun v : Vec n => b v l) (diffusedCoord n x) :=
    (contDiff_pi.1 hb l).differentiable (by simp) _
  have := hbl.hasFDerivAt.comp x (diffusedCoord n).hasFDerivAt
  have h2 :=
    this.fderiv
  change fderiv ℝ ((fun v : Vec n => b v l) ∘ (diffusedCoord n)) x (basisZ m) = 0
  rw [h2]
  simp [basisZ]

theorem euclideanDivergence_smul_driftField {B : FullKineticCoefficient n}
    {b : Vec n → Vec n}
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) {φ : EvolutionVec n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (x : EvolutionVec n) :
    euclideanDivergence (fun y => φ y • driftField B b y) x =
      fderiv ℝ φ x basisT + ∑ k, fderiv ℝ (fun y => -(φ y * driftCorrection B k y)) x (basisV k)
        + ∑ l, b (diffusedCoord n x) l * fderiv ℝ φ x (basisZ l) := by
  have hc := contDiff_driftCorrection hβ
  have hbl : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (fun y => b (diffusedCoord n y) l) := fun l =>
    (contDiff_pi.1 hb l).comp (diffusedCoord n).contDiff
  have hfun :=
    funext fun y => smul_driftField (B := B) (b := b) (φ y) y
  rw [hfun, euclideanDivergence_packPoint (s := φ)
    (g := fun y k => -(φ y * driftCorrection B k y))
    (h := fun y l => φ y * b (diffusedCoord n y) l) (differentiableAt_of_contDiff hφ x)
    (fun k => ((differentiableAt_of_contDiff hφ x).mul
      (differentiableAt_of_contDiff (hc k) x)).neg)
    (fun l => (differentiableAt_of_contDiff hφ x).mul (differentiableAt_of_contDiff (hbl l) x))]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fderiv_fun_mul (differentiableAt_of_contDiff hφ x) (differentiableAt_of_contDiff (hbl l) x)]
  simp only [add_apply, smul_apply,
    fderiv_drift_transported_zero hb, smul_eq_mul, mul_zero, zero_add]

/-! ### The identity for `Lop` -/

section Identity

variable {B : FullKineticCoefficient n} {b : Vec n → Vec n} {lam Lam : ℝ}

theorem contDiff_divDiffusion
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    {φ : EvolutionVec n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => ∑ j, fderiv ℝ (fun z => φ z * sqrtCoeffAt B z i j) y
      (basisV j)) :=
  ContDiff.sum fun j _ => contDiff_fderiv_apply (hφ.mul (hβ i j)) _

/-- The iterated divergence `div(div(φ X_i) X_i)` in explicit form. -/
theorem euclideanDivergence_euclideanDivergence_diffusion
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    {φ : EvolutionVec n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i : Fin n) (x : EvolutionVec n) :
    euclideanDivergence (fun y =>
        euclideanDivergence (fun q => φ q • diffusionField B i q) y • diffusionField B i y) x =
      ∑ k, fderiv ℝ (fun y => (∑ j, fderiv ℝ (fun z => φ z * sqrtCoeffAt B z i j) y (basisV j)) *
        sqrtCoeffAt B y i k) x (basisV k) := by
  have hw' : ∀ y, euclideanDivergence (fun q => φ q • diffusionField B i q) y =
      ∑ j, fderiv ℝ (fun z => φ z * sqrtCoeffAt B z i j) y (basisV j) := fun y =>
    euclideanDivergence_smul_diffusionField hβ (differentiableAt_of_contDiff hφ y) i
  have hwd : DifferentiableAt ℝ (fun y => euclideanDivergence
      (fun q => φ q • diffusionField B i q) y) x := by
    simp only [hw']
    exact differentiableAt_of_contDiff (contDiff_divDiffusion hβ hφ i) x
  rw [euclideanDivergence_smul_diffusionField hβ hwd i]
  simp only [hw']

/-- Coefficient identity: `∑_j ∂_j(B_kj φ) = φ c_k + ∑_i div(φ X_i) β_ik`. -/
theorem sum_fderiv_coeff_mul (hlam : 0 < lam) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    {φ : EvolutionVec n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (k : Fin n) (y : EvolutionVec n) :
    ∑ j, fderiv ℝ (fun w => B (timeCoord n w) (diffusedCoord n w) (transportedCoord n w) k j *
        φ w) y (basisV j) =
      φ y * driftCorrection B k y +
        ∑ i, (∑ j, fderiv ℝ (fun z => φ z * sqrtCoeffAt B z i j) y (basisV j)) *
          sqrtCoeffAt B y i k := by
  have hB' : ∀ j, (fun w => B (timeCoord n w) (diffusedCoord n w) (transportedCoord n w) k j *
      φ w) = fun w => ∑ i, sqrtCoeffAt B w i k * (φ w * sqrtCoeffAt B w i j) := by
    intro j
    funext w
    rw [← sum_sqrtCoeffAt_mul hlam hell w k j, Finset.sum_mul]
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
  have h1 : ∑ j, ∑ i, fderiv ℝ (fun w => sqrtCoeffAt B w i k) y (basisV j) *
      (φ y * sqrtCoeffAt B y i j) = φ y * driftCorrection B k y := by
    rw [Finset.sum_comm, driftCorrection, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [basisV]; ring
  have h2 : ∑ j, ∑ i, sqrtCoeffAt B y i k * fderiv ℝ (fun z => φ z * sqrtCoeffAt B z i j) y
      (basisV j) = ∑ i, (∑ j, fderiv ℝ (fun z => φ z * sqrtCoeffAt B z i j) y (basisV j)) *
        sqrtCoeffAt B y i k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hs, Finset.sum_add_distrib]
  rw [h1, h2, add_comm]

/-- **Weak-form bridge for `Lop`.**  For a smooth test function `φ`, the carrier
`hormanderAdjointTest` of the field family `transportedFields B b` (with `c = 0`) is the paper's
formal adjoint `Lop^* φ` ((A.2)). -/
theorem hormanderAdjointTest_transportedFields (hlam : 0 < lam)
    (hB : IsSmoothFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hb : IsSmoothDrift b) {φ : EvolutionVec n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (x : EvolutionVec n) :
    hormanderAdjointTest (transportedFields B b) (fun _ => 0) φ x = transportedAdjoint B b φ x := by
  have hβ := contDiff_sqrtCoeffAt_entry hlam hB hell
  have hc := contDiff_driftCorrection hβ
  have hF : ∀ k i, ContDiff ℝ (⊤ : ℕ∞) (fun y => (∑ j, fderiv ℝ (fun z => φ z *
      sqrtCoeffAt B z i j) y (basisV j)) * sqrtCoeffAt B y i k) := fun k i =>
    (contDiff_divDiffusion hβ hφ i).mul (hβ i k)
  have hφc : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (fun y => φ y * driftCorrection B k y) := fun k =>
    hφ.mul (hc k)
  have hg : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ (fun w =>
      B (timeCoord n w) (diffusedCoord n w) (transportedCoord n w) i j * φ w) y (basisV j)) :=
    fun i j => contDiff_fderiv_apply ((contDiff_coeffAt_entry hB i j).mul hφ) _
  have hRHS : ∀ k, ∑ j, fderiv ℝ (fun y => fderiv ℝ (fun w =>
      B (timeCoord n w) (diffusedCoord n w) (transportedCoord n w) k j * φ w) y (basisV j))
        x (basisV k) =
      fderiv ℝ (fun y => φ y * driftCorrection B k y) x (basisV k) +
        ∑ i, fderiv ℝ (fun y => (∑ j, fderiv ℝ (fun z => φ z * sqrtCoeffAt B z i j) y
          (basisV j)) * sqrtCoeffAt B y i k) x (basisV k) := by
    intro k
    rw [← sum_apply, ← fderiv_fun_sum fun j _ => differentiableAt_of_contDiff (hg k j) x]
    simp only [sum_fderiv_coeff_mul hlam hell hβ hφ k]
    rw [fderiv_fun_add (differentiableAt_of_contDiff (hφc k) x)
      (differentiableAt_of_contDiff (ContDiff.sum fun i _ => hF k i) x),
      fderiv_fun_sum fun i _ => differentiableAt_of_contDiff (hF k i) x]
    simp
  unfold hormanderAdjointTest transportedAdjoint
  simp only [transportedFields, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero]
  rw [euclideanDivergence_smul_driftField hβ hb hφ x]
  simp only [euclideanDivergence_euclideanDivergence_diffusion hβ hφ, hRHS,
    fderiv_fun_neg, neg_apply, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i k => fderiv ℝ (fun y => (∑ j, fderiv ℝ (fun z => φ z *
    sqrtCoeffAt B z i j) y (basisV j)) * sqrtCoeffAt B y i k) x (basisV k))]
  ring

/-! ### The regularising fields -/

theorem smul_regularizingField (ε w : ℝ) (l : Fin n) (x : EvolutionVec n) :
    w • regularizingField ε l x =
      packPoint 0 0 (fun m => w * (Pi.single l (sqrt ε) : Vec n) m) := by
  rw [regularizingField, ← packPoint_smul]
  simp [Pi.smul_def]

/-- The divergence of `w Y_l` is `√ε ∂_{z_l} w`. -/
theorem euclideanDivergence_smul_regularizingField {w : EvolutionVec n → ℝ} {x : EvolutionVec n}
    (hw : DifferentiableAt ℝ w x) (ε : ℝ) (l : Fin n) :
    euclideanDivergence (fun y => w y • regularizingField ε l y) x =
      sqrt ε * fderiv ℝ w x (basisZ l) := by
  have hfun :=
    funext fun y => smul_regularizingField ε (w y) l y
  rw [hfun, euclideanDivergence_packPoint (s := fun _ => (0 : ℝ))
    (g := fun _ => (0 : Vec n))
    (h := fun y m => w y * (Pi.single l (sqrt ε) : Vec n) m)
    (differentiableAt_const _) (fun j => differentiableAt_const _)
    (fun m => hw.mul (differentiableAt_const _))]
  simp
  rw [Finset.sum_eq_single l]
  · rw [fderiv_mul_const hw]
    simp
  · intro m _ hm
    simp [hm]
  · simp

/-- The iterated divergence `div(div(φ Y_l) Y_l) = ε ∂_{z_l}² φ`. -/
theorem euclideanDivergence_euclideanDivergence_regularizing {ε : ℝ} (hε : 0 ≤ ε)
    {φ : EvolutionVec n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (l : Fin n) (x : EvolutionVec n) :
    euclideanDivergence (fun y => euclideanDivergence (fun q => φ q • regularizingField ε l q) y •
        regularizingField ε l y) x =
      ε * fderiv ℝ (fun y => fderiv ℝ φ y (basisZ l)) x (basisZ l) := by
  have hw' : ∀ y, euclideanDivergence (fun q => φ q • regularizingField ε l q) y =
      sqrt ε * fderiv ℝ φ y (basisZ l) := fun y =>
    euclideanDivergence_smul_regularizingField (differentiableAt_of_contDiff hφ y) ε l
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ φ y (basisZ l)) x :=
    differentiableAt_of_contDiff (contDiff_fderiv_apply hφ _) x
  have hwd : DifferentiableAt ℝ (fun y => euclideanDivergence
      (fun q => φ q • regularizingField ε l q) y) x := by
    simp only [hw']
    exact hd.const_mul _
  rw [euclideanDivergence_smul_regularizingField hwd ε l]
  simp only [hw']
  rw [fderiv_const_mul hd, smul_apply, smul_eq_mul, ← mul_assoc,
    mul_self_sqrt hε]

/-- **Weak-form bridge for `L_ε`.**  For `ε ≥ 0` and a smooth test function `φ`, the carrier
`hormanderAdjointTest` of `regularizedFields B b ε` (with `c = 0`) is `Lop^* φ + ε Δ_z φ`. -/
theorem hormanderAdjointTest_regularizedFields {ε : ℝ} (hε : 0 ≤ ε) (hlam : 0 < lam)
    (hB : IsSmoothFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hb : IsSmoothDrift b) {φ : EvolutionVec n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (x : EvolutionVec n) :
    hormanderAdjointTest (regularizedFields B b ε) (fun _ => 0) φ x =
      regularizedAdjoint B b ε φ x := by
  have hβ := contDiff_sqrtCoeffAt_entry hlam hB hell
  have h0 := hormanderAdjointTest_transportedFields hlam hB hell hb hφ x
  unfold hormanderAdjointTest at h0 ⊢
  simp only [transportedFields, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero] at h0
  simp only [regularizedFields, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    euclideanDivergence_euclideanDivergence_regularizing hε hφ]
  unfold regularizedAdjoint
  rw [← h0, add_assoc, ← Finset.mul_sum]

end Identity
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
variable {n : ℕ}

/-! ### Slices of the packed space -/

variable (n) in
/-- The time step `s ↦ s ∂_σ`. -/
def stepT : ℝ →L[ℝ] EvolutionVec n := (ContinuousLinearMap.id ℝ ℝ).smulRight basisT

variable (n) in
/-- The embedding `w ↦ (0, w, 0)` of the diffused block. -/
def embedDiffused : Vec n →L[ℝ] EvolutionVec n :=
  ((evolutionProdCLE n).symm : ℝ × (Vec n × Vec n) →L[ℝ] EvolutionVec n).comp
    ((ContinuousLinearMap.inr ℝ ℝ (Vec n × Vec n)).comp
      (ContinuousLinearMap.inl ℝ (Vec n) (Vec n)))

variable (n) in
/-- The embedding `w ↦ (0, 0, w)` of the transported block. -/
def embedTransported : Vec n →L[ℝ] EvolutionVec n :=
  ((evolutionProdCLE n).symm : ℝ × (Vec n × Vec n) →L[ℝ] EvolutionVec n).comp
    ((ContinuousLinearMap.inr ℝ ℝ (Vec n × Vec n)).comp
      (ContinuousLinearMap.inr ℝ (Vec n) (Vec n)))

@[simp] theorem stepT_apply (s : ℝ) : stepT n s = packPoint s 0 0 := by
  refine ext_coords ?_ ?_ ?_
  · simp [stepT, basisT]
  · simp only [stepT, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, map_smul,
      basisT, diffusedCoord_packPoint, diffusedCoord_packPoint]
    simp
  · simp only [stepT, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, map_smul,
      basisT, transportedCoord_packPoint]
    simp

@[simp] theorem embedDiffused_apply (w : Vec n) : embedDiffused n w = packPoint 0 w 0 := rfl

@[simp] theorem embedTransported_apply (w : Vec n) :
    embedTransported n w = packPoint 0 0 w := rfl

theorem add_stepT (x : EvolutionVec n) (s : ℝ) :
    x + stepT n s = packPoint (timeCoord n x + s) (diffusedCoord n x) (transportedCoord n x) := by
  rw [stepT_apply]
  refine ext_coords ?_ ?_ ?_ <;> simp

theorem add_embedDiffused (x : EvolutionVec n) (w : Vec n) :
    x + embedDiffused n w =
      packPoint (timeCoord n x) (diffusedCoord n x + w) (transportedCoord n x) := by
  rw [embedDiffused_apply]
  refine ext_coords ?_ ?_ ?_ <;> simp

theorem add_embedTransported (x : EvolutionVec n) (w : Vec n) :
    x + embedTransported n w =
      packPoint (timeCoord n x) (diffusedCoord n x) (transportedCoord n x + w) := by
  rw [embedTransported_apply]
  refine ext_coords ?_ ?_ ?_ <;> simp

/-- Derivative of a function along an affine slice `y ↦ a + ι (y - p)`. -/
theorem fderiv_comp_affine {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : F →L[ℝ] E) (a : E) (p : F) {V : E → ℝ}
    (hV : DifferentiableAt ℝ V a) :
    fderiv ℝ (fun y => V (a + ι (y - p))) p = (fderiv ℝ V a).comp ι := by
  have h : HasFDerivAt (fun y => a + ι (y - p)) ι p := by
    have := (ι.hasFDerivAt).comp p ((hasFDerivAt_id p).sub_const p)
    simpa using this.const_add a
  have hV' : HasFDerivAt V (fderiv ℝ V a) (a + ι (p - p)) := by simpa using hV.hasFDerivAt
  exact (hV'.comp p h).fderiv

/-- Smoothness along an affine slice. -/
theorem contDiffAt_comp_affine {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : F →L[ℝ] E) (a : E) (p : F) {V : E → ℝ}
    (hV : ContDiffAt ℝ 2 V a) : ContDiffAt ℝ 2 (fun y => V (a + ι (y - p))) p := by
  have haff : ContDiff ℝ 2 (fun y : F => a + ι (y - p)) := by fun_prop
  have hV' : ContDiffAt ℝ 2 V ((fun y : F => a + ι (y - p)) p) := by simpa using hV
  exact hV'.comp p haff.contDiffAt

/-- Second derivative along an affine slice. -/
theorem fderiv_fderiv_comp_affine {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : F →L[ℝ] E) (a : E) (p : F) {V : E → ℝ}
    (hV : ContDiffAt ℝ 2 V a) (v w : F) :
    fderiv ℝ (fun y => fderiv ℝ (fun x' => V (a + ι (x' - p))) y w) p v =
      fderiv ℝ (fun z => fderiv ℝ V z (ι w)) a (ι v) := by
  have hev : ∀ᶠ z in nhds a, ContDiffAt ℝ 2 V z := hV.eventually (by simp)
  have haff : Filter.Tendsto (fun y : F => a + ι (y - p)) (nhds p) (nhds a) := by
    have hc : ContinuousAt (fun y : F => a + ι (y - p)) p := by fun_prop
    have := hc.tendsto
    rwa [show a + ι (p - p) = a by simp] at this
  have hev' := haff.eventually hev
  have hslice : ∀ y, (fun x' => V (a + ι (x' - p))) =
      fun x' => V ((a + ι (y - p)) + ι (x' - y)) := by
    intro y
    funext x'
    congr 1
    rw [add_assoc, ← map_add]
    congr 2
    abel
  have heq : (fun y => fderiv ℝ (fun x' => V (a + ι (x' - p))) y w) =ᶠ[nhds p]
      fun y => fderiv ℝ V (a + ι (y - p)) (ι w) := by
    filter_upwards [hev'] with y hy
    rw [hslice y, fderiv_comp_affine ι (a + ι (y - p)) y
      (hy.differentiableAt (by norm_num))]
    rfl
  rw [heq.fderiv_eq]
  have hg : DifferentiableAt ℝ (fun z => fderiv ℝ V z (ι w)) a :=
    ((hV.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have := fderiv_comp_affine ι a p hg
  rw [show (fun y => fderiv ℝ V (a + ι (y - p)) (ι w)) =
      fun y => (fun z => fderiv ℝ V z (ι w)) (a + ι (y - p)) from rfl, this]
  rfl

/-! ### The `kinetic…` derivative surfaces along the bridge -/

section Surfaces

variable {u : KineticPoint n → ℝ} {x : EvolutionVec n}

theorem slice_time (x : EvolutionVec n) (r : ℝ) :
    u ⟨r, diffusedCoord n x, transportedCoord n x⟩ =
      (u ∘ evolutionHomeomorph n) (x + stepT n (r - timeCoord n x)) := by
  rw [add_stepT, Function.comp_apply, evolutionHomeomorph_apply]
  simp

theorem slice_position (x : EvolutionVec n) (y : Vec n) :
    u ⟨timeCoord n x, y, transportedCoord n x⟩ =
      (u ∘ evolutionHomeomorph n) (x + embedDiffused n (y - diffusedCoord n x)) := by
  rw [add_embedDiffused, Function.comp_apply, evolutionHomeomorph_apply]
  simp

theorem slice_velocity (x : EvolutionVec n) (y : Vec n) :
    u ⟨timeCoord n x, diffusedCoord n x, y⟩ =
      (u ∘ evolutionHomeomorph n) (x + embedTransported n (y - transportedCoord n x)) := by
  rw [add_embedTransported, Function.comp_apply, evolutionHomeomorph_apply]
  simp

/-- The kinetic time derivative is `∂_σ` of the packed pullback. -/
theorem kineticTimeDerivative_comp (hU : DifferentiableAt ℝ (u ∘ evolutionHomeomorph n) x) :
    kineticTimeDerivative u (evolutionHomeomorph n x) =
      fderiv ℝ (u ∘ evolutionHomeomorph n) x basisT := by
  unfold kineticTimeDerivative
  simp only [time_evolutionHomeomorph, position_evolutionHomeomorph,
    velocity_evolutionHomeomorph]
  rw [show (fun r => u ⟨r, diffusedCoord n x, transportedCoord n x⟩) =
      fun r => (u ∘ evolutionHomeomorph n) (x + stepT n (r - timeCoord n x)) from
        funext fun r => slice_time x r, ← fderiv_apply_one_eq_deriv,
    fderiv_comp_affine (stepT n) x (timeCoord n x) hU]
  simp [stepT_apply, basisT]

/-- The kinetic position gradient is the `∂_{v_j}` gradient of the packed pullback. -/
theorem kineticPositionGradient_comp (hU : DifferentiableAt ℝ (u ∘ evolutionHomeomorph n) x)
    (j : Fin n) :
    kineticPositionGradient u (evolutionHomeomorph n x) j =
      fderiv ℝ (u ∘ evolutionHomeomorph n) x (basisV j) := by
  unfold kineticPositionGradient
  simp only [time_evolutionHomeomorph, position_evolutionHomeomorph,
    velocity_evolutionHomeomorph, classicalGradient_apply]
  rw [show (fun y => u ⟨timeCoord n x, y, transportedCoord n x⟩) =
      fun y => (u ∘ evolutionHomeomorph n) (x + embedDiffused n (y - diffusedCoord n x)) from
        funext fun y => slice_position x y, fderiv_comp_affine (embedDiffused n) x _ hU]
  simp [basisV, basisVec]

/-- The kinetic velocity gradient is the `∂_{z_l}` gradient of the packed pullback. -/
theorem kineticVelocityGradient_comp (hU : DifferentiableAt ℝ (u ∘ evolutionHomeomorph n) x)
    (l : Fin n) :
    kineticVelocityGradient u (evolutionHomeomorph n x) l =
      fderiv ℝ (u ∘ evolutionHomeomorph n) x (basisZ l) := by
  unfold kineticVelocityGradient
  simp only [time_evolutionHomeomorph, position_evolutionHomeomorph,
    velocity_evolutionHomeomorph, classicalGradient_apply]
  rw [show (fun y => u ⟨timeCoord n x, diffusedCoord n x, y⟩) =
      fun y => (u ∘ evolutionHomeomorph n) (x + embedTransported n (y - transportedCoord n x))
        from funext fun y => slice_velocity x y, fderiv_comp_affine (embedTransported n) x _ hU]
  simp [basisZ, basisVec]

/-- Entries of a gradient-valued function along a slice are derivatives of its entries. -/
theorem fderiv_classicalGradient_apply {f : Vec n → ℝ} {p : Vec n}
    (hf : ContDiffAt ℝ 2 f p) (v : Vec n) (j : Fin n) :
    fderiv ℝ (fun y => classicalGradient f y) p v j =
      fderiv ℝ (fun y => fderiv ℝ f y (basisVec j)) p v := by
  have hd : ∀ j', DifferentiableAt ℝ (fun y => fderiv ℝ f y (basisVec j')) p := fun j' =>
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have := fderiv_pi (𝕜 := ℝ) (φ := fun j' y => fderiv ℝ f y (basisVec j')) (x := p) hd
  have h2 : (fun y => classicalGradient f y) = fun y j' => fderiv ℝ f y (basisVec j') :=
    rfl
  rw [h2, this]
  rfl

/-- The position Hessian of the kinetic pullback is the `∂_{v_i} ∂_{v_j}` Hessian. -/
theorem diffusedHessian_comp (hU : ContDiffAt ℝ 2 (u ∘ evolutionHomeomorph n) x) (i j : Fin n) :
    diffusedHessian u (evolutionHomeomorph n x) i j =
      fderiv ℝ (fun y => fderiv ℝ (u ∘ evolutionHomeomorph n) y (basisV j)) x (basisV i) := by
  have hS : (fun y => u ⟨timeCoord n x, y, transportedCoord n x⟩) =
      fun y => (u ∘ evolutionHomeomorph n) (x + embedDiffused n (y - diffusedCoord n x)) :=
    funext fun y => slice_position x y
  have hSc : ContDiffAt ℝ 2 (fun y => u ⟨timeCoord n x, y, transportedCoord n x⟩)
      (diffusedCoord n x) := by
    rw [hS]
    exact contDiffAt_comp_affine (embedDiffused n) x (diffusedCoord n x) hU
  rw [diffusedHessian_apply]
  simp only [time_evolutionHomeomorph, position_evolutionHomeomorph,
    velocity_evolutionHomeomorph, kineticPositionGradient]
  rw [fderiv_classicalGradient_apply hSc]
  rw [hS]
  have := fderiv_fderiv_comp_affine (embedDiffused n) x (diffusedCoord n x) hU
    (basisVec i) (basisVec j)
  exact this

/-- The velocity Hessian of the kinetic pullback is the `∂_{z_i} ∂_{z_j}` Hessian. -/
theorem kineticVelocityHessian_comp (hU : ContDiffAt ℝ 2 (u ∘ evolutionHomeomorph n) x)
    (i j : Fin n) :
    kineticVelocityHessian u (evolutionHomeomorph n x) i j =
      fderiv ℝ (fun y => fderiv ℝ (u ∘ evolutionHomeomorph n) y (basisZ j)) x (basisZ i) := by
  have hS : (fun y => u ⟨timeCoord n x, diffusedCoord n x, y⟩) =
      fun y => (u ∘ evolutionHomeomorph n) (x + embedTransported n (y - transportedCoord n x)) :=
    funext fun y => slice_velocity x y
  have hSc : ContDiffAt ℝ 2 (fun y => u ⟨timeCoord n x, diffusedCoord n x, y⟩)
      (transportedCoord n x) := by
    rw [hS]
    exact contDiffAt_comp_affine (embedTransported n) x (transportedCoord n x) hU
  unfold kineticVelocityHessian
  simp only [time_evolutionHomeomorph, position_evolutionHomeomorph,
    velocity_evolutionHomeomorph]
  rw [fderiv_classicalGradient_apply hSc, hS]
  exact fderiv_fderiv_comp_affine (embedTransported n) x (transportedCoord n x) hU
    (basisVec i) (basisVec j)

end Surfaces

/-! ### The operators -/

variable {B : FullKineticCoefficient n} {b : Vec n → Vec n}

/-- **Coordinate bridge for `Lop`.**  For `u : KineticPoint n → ℝ` whose packed pullback
`u ∘ evolutionHomeomorph n` is `C²` at `x`, the packed operator `transportedOperator` of the
Hörmander bracket files agrees with the project's `transportedForwardOperator` at the kinetic
point `⟨σ, v, z⟩` of `x`. -/
theorem transportedOperator_comp {u : KineticPoint n → ℝ} {x : EvolutionVec n}
    (hU : ContDiffAt ℝ 2 (u ∘ evolutionHomeomorph n) x) :
    transportedOperator B b (u ∘ evolutionHomeomorph n) x =
      transportedForwardOperator B b u (evolutionHomeomorph n x) := by
  have hd :=
    hU.differentiableAt (by norm_num)
  rw [transportedForwardOperator_apply, kineticTimeDerivative_comp hd, transportedOperator]
  congr 1
  congr 1
  · unfold matrixContraction
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [diffusedHessian_comp hU i j]
    rfl
  · unfold vecDot
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [kineticVelocityGradient_comp hd l]
    rfl

/-- **Coordinate bridge for `L_ε = Lop + ε Δ_z`.** -/
theorem regularizedOperator_comp {u : KineticPoint n → ℝ} {x : EvolutionVec n} (ε : ℝ)
    (hU : ContDiffAt ℝ 2 (u ∘ evolutionHomeomorph n) x) :
    regularizedOperator B b ε (u ∘ evolutionHomeomorph n) x =
      transportedForwardOperator B b u (evolutionHomeomorph n x) +
        ε * ∑ l, kineticVelocityHessian u (evolutionHomeomorph n x) l l := by
  rw [regularizedOperator, transportedOperator_comp hU]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [kineticVelocityHessian_comp hU l l]
end

end HypoellipticAleksandrov.KineticAleksandrov.Evolution
