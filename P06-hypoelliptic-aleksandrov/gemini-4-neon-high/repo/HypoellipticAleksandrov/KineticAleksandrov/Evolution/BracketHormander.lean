module

public import HypoellipticAleksandrov.KineticAleksandrov.EvolutionProblem
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BracketSqrt
public import HypoellipticAleksandrov.KineticAleksandrov.Hormander

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution
open PDE Set Matrix Real
open scoped MatrixOrder

section
variable {n : ℕ}

/-- The matrix `β(x) = B(σ,v,z)^{1/2}` at the point `x = (σ, v, z)` (positive square root
of the coefficient matrix). -/
def sqrtCoeffAt (B : FullKineticCoefficient n) (x : EvolutionVec n) : Mat n :=
  CFC.sqrt (B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x))

/-- The diffusion field `X_i = ∑_j β_ij ∂_{v_j}`. -/
def diffusionField (B : FullKineticCoefficient n) (i : Fin n) (x : EvolutionVec n) :
    EvolutionVec n :=
  packPoint 0 (fun j => sqrtCoeffAt B x i j) 0

/-- The drift correction `c_k = ∑_{i,j} β_ij ∂_{v_j} β_ik`. -/
def driftCorrection (B : FullKineticCoefficient n) (k : Fin n) (x : EvolutionVec n) : ℝ :=
  ∑ i, ∑ j, sqrtCoeffAt B x i j *
    fderiv ℝ (fun y => sqrtCoeffAt B y i k) x (packPoint 0 (Pi.single j 1) 0)

/-- The drift field `X_0 = ∂_σ + b(v) · ∇_z - ∑_k c_k ∂_{v_k}`. -/
def driftField (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (x : EvolutionVec n) : EvolutionVec n :=
  packPoint 1 (fun k => - driftCorrection B k x) (b (diffusedCoord n x))

/-- The constant regularising field `Y_l = √ε ∂_{z_l}` of `L_ε = Lop + ε Δ_z`. -/
def regularizingField (ε : ℝ) (l : Fin n) (_x : EvolutionVec n) : EvolutionVec n :=
  packPoint 0 0 (Pi.single l (sqrt ε))

/-- The Hörmander generators of `Lop = X_0 + ∑ X_i²`: `X 0` is the drift `X_0` and
`X i.succ = X_i`.  (`k = d`, so this is a `Fin (d + 1)`-indexed family.) -/
def transportedFields (B : FullKineticCoefficient n) (b : Vec n → Vec n) :
    Fin (n + 1) → EvolutionVec n → EvolutionVec n :=
  Fin.cons (driftField B b) (diffusionField B)

/-- The Hörmander generators of `L_ε = Lop + ε Δ_z = X_0 + ∑ X_i² + ∑ Y_l²`: `X 0` is the
drift `X_0`, then the `d` fields `X_i`, then the `d` fields `Y_l = √ε ∂_{z_l}`. -/
def regularizedFields (B : FullKineticCoefficient n) (b : Vec n → Vec n) (ε : ℝ) :
    Fin (n + n + 1) → EvolutionVec n → EvolutionVec n :=
  Fin.cons (driftField B b) (Fin.append (diffusionField B) (regularizingField ε))

/-! ## Smoothness -/

theorem contDiff_packPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {f : E → ℝ} {g h : E → Vec n}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) (hh : ContDiff ℝ m h) :
    ContDiff ℝ m (fun x => packPoint (f x) (g x) (h x)) := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [packPoint_zero_apply] using hf
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · simpa only [packPoint_diffused_apply] using contDiff_pi.1 hg a
    · simpa only [packPoint_transported_apply] using contDiff_pi.1 hh b

/-- The coefficient matrix, read in packed coordinates, is entrywise smooth. -/
theorem contDiff_coeffAt_entry {B : FullKineticCoefficient n}
    (hB : IsSmoothFullKineticCoefficient B) (i j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EvolutionVec n =>
        B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x) i j) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : EvolutionVec n =>
      (timeCoord n x, (diffusedCoord n x, transportedCoord n x))) :=
    (timeCoord n).contDiff.prodMk
      ((diffusedCoord n).contDiff.prodMk (transportedCoord n).contDiff)
  exact (hB i j).comp hlin

/-- The positive square root `β` of the coefficient is entrywise smooth in packed
coordinates, under the standing ellipticity hypotheses. -/
theorem contDiff_sqrtCoeffAt_entry {lam Lam : ℝ} {B : FullKineticCoefficient n}
    (hlam : 0 < lam) (hB : IsSmoothFullKineticCoefficient B)
    (hell : HasEverywhereLoewnerBounds lam Lam B) (i j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j) :=
  contDiff_sqrt_entry
    (fun x : EvolutionVec n => B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x))
    (fun i j => contDiff_coeffAt_entry hB i j)
    (fun _ => posDef_of_smul_one_le hlam (hell _ _ _).1) i j

/-- The drift corrections `c_k` are smooth, as soon as `β` is entrywise smooth. -/
theorem contDiff_driftCorrection {B : FullKineticCoefficient n}
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j)) (k : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => driftCorrection B k x) := by
  unfold driftCorrection
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fun y => sqrtCoeffAt B y i k)) :=
    (hβ i k).fderiv_right (by simp)
  exact (hβ i j).mul (h1.clm_apply contDiff_const)

theorem contDiff_diffusionField {B : FullKineticCoefficient n}
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j)) (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (diffusionField B i) :=
  contDiff_packPoint contDiff_const (contDiff_pi.2 fun j => hβ i j) contDiff_const

theorem contDiff_driftField {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    ContDiff ℝ (⊤ : ℕ∞) (driftField B b) :=
  contDiff_packPoint contDiff_const
    (contDiff_pi.2 fun k => (contDiff_driftCorrection hβ k).neg)
    (hb.comp (diffusedCoord n).contDiff)

theorem contDiff_regularizingField (ε : ℝ) (l : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (regularizingField ε l) :=
  contDiff_const

/-- The generators of `Lop` are smooth. -/
theorem contDiff_transportedFields {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (i : Fin (n + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (transportedFields B b i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [transportedFields] using contDiff_driftField hβ hb
  · simpa [transportedFields] using contDiff_diffusionField hβ j

/-- The generators of `L_ε` are smooth. -/
theorem contDiff_regularizedFields {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (ε : ℝ) (i : Fin (n + n + 1)) :
    ContDiff ℝ (⊤ : ℕ∞) (regularizedFields B b ε i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [regularizedFields] using contDiff_driftField hβ hb
  · refine Fin.addCases (fun a => ?_) (fun c => ?_) j
    · simpa only [regularizedFields, Fin.cons_succ, Fin.append_left] using
        contDiff_diffusionField hβ a
    · simpa only [regularizedFields, Fin.cons_succ, Fin.append_right] using
        contDiff_regularizingField ε c
end

section
variable {n : ℕ}

/-- A subspace containing the three coordinate blocks of `ℝ^{1+2d}` is everything. -/
theorem eq_top_of_blocks {W : Submodule ℝ (EvolutionVec n)}
    (ht : packPoint 1 0 0 ∈ W) (hv : ∀ u, packPoint 0 u 0 ∈ W)
    (hz : ∀ w, packPoint 0 0 w ∈ W) : W = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have h : y = packPoint (timeCoord n y) 0 0 + packPoint 0 (diffusedCoord n y) 0 +
      packPoint 0 0 (transportedCoord n y) := by
    conv_lhs => rw [← packPoint_coords y]
    exact packPoint_eq_add _ _ _
  have hs : packPoint (timeCoord n y) 0 0 ∈ W := by
    have := W.smul_mem (timeCoord n y) ht
    have e : (timeCoord n y) • packPoint (1 : ℝ) (0 : Vec n) (0 : Vec n) =
        packPoint (timeCoord n y) 0 0 := by
      rw [← packPoint_smul]
      simp
    rwa [e] at this
  rw [h]
  exact W.add_mem (W.add_mem hs (hv _)) (hz _)

/-- The positive square root `β(x)` of the coefficient matrix is positive definite. -/
theorem posDef_sqrtCoeffAt {lam Lam : ℝ} {B : FullKineticCoefficient n}
    (hlam : 0 < lam) (hell : HasEverywhereLoewnerBounds lam Lam B) (x : EvolutionVec n) :
    (sqrtCoeffAt B x).PosDef :=
  posDef_sqrt (posDef_of_smul_one_le hlam (hell _ _ _).1)

/-- The rows of an invertible (positive-definite) matrix span `ℝ^d`. -/
theorem exists_row_combination {β : Mat n} (hβ : β.PosDef) (u : Vec n) :
    ∃ a : Vec n, ∀ j, ∑ i, a i * β i j = u j := by
  have hu := (isUnit_iff_isUnit_det β).1 hβ.isUnit
  refine ⟨vecMul u β⁻¹, fun j => ?_⟩
  have h : vecMul (vecMul u β⁻¹) β = u := by
    rw [vecMul_vecMul, nonsing_inv_mul β hu, vecMul_one]
  have := congrFun h j
  simpa [vecMul, dotProduct] using this

/-- If all `X_i(x)` lie in `W` and `β(x)` is invertible, the whole velocity block lies in `W`. -/
theorem packPoint_diffused_mem {B : FullKineticCoefficient n} {x : EvolutionVec n}
    (hβ : (sqrtCoeffAt B x).PosDef) {W : Submodule ℝ (EvolutionVec n)}
    (hX : ∀ i, diffusionField B i x ∈ W) (u : Vec n) : packPoint 0 u 0 ∈ W := by
  obtain ⟨a, ha⟩ := exists_row_combination hβ u
  have e : packPoint 0 u 0 = ∑ i, a i • diffusionField B i x := by
    refine ext_coords ?_ ?_ ?_
    · simp [diffusionField, map_sum]
    · simp only [diffusionField, map_sum, map_smul, diffusedCoord_packPoint]
      ext j
      simp [Finset.sum_apply, ha j]
    · simp [diffusionField, map_sum]
  rw [e]
  exact W.sum_mem fun i _ => W.smul_mem _ (hX i)

/-- The `ε > 0` regularising fields fill the transported block. -/
theorem packPoint_transported_mem_of_regularizing {ε : ℝ} (hε : 0 < ε) {x : EvolutionVec n}
    {W : Submodule ℝ (EvolutionVec n)} (hY : ∀ l, regularizingField ε l x ∈ W)
    (w : Vec n) : packPoint 0 0 w ∈ W := by
  have hs := (sqrt_pos.2 hε).ne'
  have e : packPoint 0 0 w = ∑ l, (w l / sqrt ε) • regularizingField ε l x := by
    refine ext_coords ?_ ?_ ?_
    · simp [regularizingField, map_sum]
    · simp [regularizingField, map_sum]
    · simp only [regularizingField, map_sum, map_smul, transportedCoord_packPoint]
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
      field_simp
  rw [e]
  exact W.sum_mem fun l _ => W.smul_mem _ (hY l)

/-- **Bracket (spanning) condition for `L_ε`, `ε > 0`.**  The Lie algebra generated by
`X_0, X_i, Y_l` spans `ℝ^{1+2d}` at every point; in fact the generators themselves span. -/
theorem lieAlgebraSpansOn_regularizedFields {lam Lam ε : ℝ} {B : FullKineticCoefficient n}
    {b : Vec n → Vec n} (hlam : 0 < lam) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hε : 0 < ε) :
    LieAlgebraSpansOn (univ : Set (EvolutionVec n)) (regularizedFields B b ε) := by
  intro x _
  set W := Submodule.span ℝ
    (range (fun w : LieWord (n + n) => LieWord.eval (regularizedFields B b ε) w x)) with hW
  have hgen : ∀ i, regularizedFields B b ε i x ∈ W := fun i =>
    Submodule.subset_span ⟨LieWord.generator i, rfl⟩
  have hX : ∀ i, diffusionField B i x ∈ W := fun i => by
    have := hgen (Fin.succ (Fin.castAdd n i))
    simpa only [regularizedFields, Fin.cons_succ, Fin.append_left] using this
  have hY : ∀ l, regularizingField ε l x ∈ W := fun l => by
    have := hgen (Fin.succ (Fin.natAdd n l))
    simpa only [regularizedFields, Fin.cons_succ, Fin.append_right] using this
  have h0 : driftField B b x ∈ W := by
    simpa only [regularizedFields, Fin.cons_zero] using hgen 0
  have hv := packPoint_diffused_mem (posDef_sqrtCoeffAt hlam hell x) hX
  have hz := packPoint_transported_mem_of_regularizing hε (x := x) hY
  refine eq_top_of_blocks ?_ hv hz
  have e : packPoint 1 0 0 = driftField B b x -
      packPoint 0 (fun k => - driftCorrection B k x) 0 - packPoint 0 0 (b (diffusedCoord n x)) := by
    refine ext_coords ?_ ?_ ?_ <;> simp [driftField]
  rw [e]
  exact W.sub_mem (W.sub_mem h0 (hv _)) (hz _)
end

section
variable {n : ℕ}

/-- A coordinate projection of the derivative of a field is the derivative of the projected
field. -/
theorem coord_fderiv_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : EvolutionVec n →L[ℝ] F) {W : EvolutionVec n → EvolutionVec n} {g : EvolutionVec n → F}
    {x : EvolutionVec n} (hW : DifferentiableAt ℝ W x)
    (h : ∀ y, L (W y) = g y) (w : EvolutionVec n) :
    L (fderiv ℝ W x w) = fderiv ℝ g x w := by
  have h1 := L.hasFDerivAt.comp x hW.hasFDerivAt
  have h2 : (L ∘ W) = g := funext h
  rw [h2] at h1
  rw [h1.fderiv]
  rfl

/-- A coordinate projection of the derivative of a field with constant coordinate vanishes. -/
theorem coord_fderiv_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : EvolutionVec n →L[ℝ] F) {W : EvolutionVec n → EvolutionVec n} {x : EvolutionVec n}
    (hW : DifferentiableAt ℝ W x) (c : F) (h : ∀ y, L (W y) = c) (w : EvolutionVec n) :
    L (fderiv ℝ W x w) = 0 := by
  rw [coord_fderiv_comp L hW (g := fun _ => c) h w]
  simp

/-- A drift with `m ≤ ξ · Db(v) ξ` for unit `ξ`, `m > 0`, has surjective derivative. -/
theorem fderiv_surjective_of_coercive {m : ℝ} {b : Vec n → Vec n} (hm : 0 < m)
    (hcoerc : HasUnitDirectionDriftCoercivity m b) (y : Vec n) :
    Function.Surjective (fderiv ℝ b y) := by
  suffices hinj : Function.Injective (fderiv ℝ b y).toLinearMap from
    LinearMap.injective_iff_surjective.1 hinj
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ξ hξ
  change (fderiv ℝ b y) ξ = 0 at hξ
  by_contra hne
  have hpos :=
    lt_of_le_of_ne (vecNormSq_nonneg ξ) (fun h => hne (vecNormSq_eq_zero h.symm))
  set c := sqrt (vecNormSq ξ) with hc
  have hcpos : 0 < c := sqrt_pos.2 hpos
  have hcsq : c ^ 2 = vecNormSq ξ := sq_sqrt hpos.le
  have hunit : vecEuclideanNorm (c⁻¹ • ξ) = 1 := by
    have : vecNormSq (c⁻¹ • ξ) = 1 := by
      have e : vecNormSq (c⁻¹ • ξ) = (c⁻¹) ^ 2 * vecNormSq ξ := by
        simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [e, ← hcsq]
      field_simp
    simp [vecEuclideanNorm, this]
  have h := hcoerc y (c⁻¹ • ξ) hunit
  have hz : (fderiv ℝ b y) (c⁻¹ • ξ) = 0 := by
    rw [map_smul, hξ, smul_zero]
  rw [hz] at h
  simp [vecDot] at h
  linarith

section Bracket

variable {B : FullKineticCoefficient n} {b : Vec n → Vec n}

private theorem differentiableAt_diffusionField
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j)) (i : Fin n)
    (x : EvolutionVec n) : DifferentiableAt ℝ (diffusionField B i) x :=
  ((contDiff_diffusionField hβ i).differentiable (by simp)) x

private theorem differentiableAt_driftField
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (x : EvolutionVec n) :
    DifferentiableAt ℝ (driftField B b) x :=
  ((contDiff_driftField hβ hb).differentiable (by simp)) x

/-- The transported component of the bracket `[X_i, X_0]` is `Db(v) β_i`, where `β_i` is the
`i`-th row of `β` (equal to its `i`-th column by symmetry). -/
theorem transportedCoord_lieBracket
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (i : Fin n) (x : EvolutionVec n) :
    transportedCoord n
        (VectorField.lieBracket ℝ (diffusionField B i) (driftField B b) x) =
      fderiv ℝ b (diffusedCoord n x) (fun j => sqrtCoeffAt B x i j) := by
  unfold VectorField.lieBracket
  rw [map_sub]
  have h1 : transportedCoord n (fderiv ℝ (driftField B b) x (diffusionField B i x)) =
      fderiv ℝ b (diffusedCoord n x) (fun j => sqrtCoeffAt B x i j) := by
    rw [coord_fderiv_comp (transportedCoord n) (differentiableAt_driftField hβ hb x)
      (g := fun y => b (diffusedCoord n y)) (fun y => by simp [driftField])]
    have hd : HasFDerivAt (fun y => b (diffusedCoord n y))
        ((fderiv ℝ b (diffusedCoord n x)).comp (diffusedCoord n)) x :=
      (hb.differentiable (by simp) _).hasFDerivAt.comp x (diffusedCoord n).hasFDerivAt
    rw [hd.fderiv]
    simp [diffusionField]
  have h2 : transportedCoord n (fderiv ℝ (diffusionField B i) x (driftField B b x)) = 0 :=
    coord_fderiv_const (transportedCoord n) (differentiableAt_diffusionField hβ i x) 0
      (fun y => by simp [diffusionField]) _
  rw [h1, h2, sub_zero]

/-- The time component of the bracket `[X_i, X_0]` vanishes. -/
theorem timeCoord_lieBracket
    (hβ : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => sqrtCoeffAt B x i j))
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (i : Fin n) (x : EvolutionVec n) :
    timeCoord n (VectorField.lieBracket ℝ (diffusionField B i) (driftField B b) x) = 0 := by
  unfold VectorField.lieBracket
  rw [map_sub]
  have h1 : timeCoord n (fderiv ℝ (driftField B b) x (diffusionField B i x)) = 0 :=
    coord_fderiv_const (timeCoord n) (differentiableAt_driftField hβ hb x) 1
      (fun y => by simp [driftField]) _
  have h2 : timeCoord n (fderiv ℝ (diffusionField B i) x (driftField B b x)) = 0 :=
    coord_fderiv_const (timeCoord n) (differentiableAt_diffusionField hβ i x) 0
      (fun y => by simp [diffusionField]) _
  rw [h1, h2, sub_zero]

/-- **Bracket (Lie-algebra spanning) condition for `Lop`.**  Under the standing hypotheses
(`B` smooth with `lam • 1 ≤ B`, `0 < lam`; `b` smooth with `ξ · Db(v) ξ ≥ m` for unit `ξ`,
`0 < m`), the Lie algebra generated by `X_0, X_1, …, X_d` spans `ℝ^{1+2d}` at every point.
Valid also when `B` depends on `z`. -/
theorem lieAlgebraSpansOn_transportedFields {lam Lam m : ℝ} (hlam : 0 < lam)
    (hB : IsSmoothFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hb : IsSmoothDrift b) (hm : 0 < m) (hcoerc : HasUnitDirectionDriftCoercivity m b) :
    LieAlgebraSpansOn (univ : Set (EvolutionVec n)) (transportedFields B b) := by
  intro x _
  have hβ := contDiff_sqrtCoeffAt_entry hlam hB hell
  set W := Submodule.span ℝ
    (range (fun w : LieWord n => LieWord.eval (transportedFields B b) w x)) with hW
  have hX : ∀ i, diffusionField B i x ∈ W := fun i =>
    Submodule.subset_span ⟨LieWord.generator i.succ, by simp [LieWord.eval, transportedFields]⟩
  have h0 : driftField B b x ∈ W :=
    Submodule.subset_span ⟨LieWord.generator 0, by simp [LieWord.eval, transportedFields]⟩
  have hBr : ∀ i, VectorField.lieBracket ℝ (diffusionField B i) (driftField B b) x ∈ W :=
    fun i => Submodule.subset_span
      ⟨LieWord.bracket (LieWord.generator i.succ) (LieWord.generator 0),
        by simp [LieWord.eval, transportedFields]⟩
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
          transportedCoord_packPoint, sub_zero, transportedCoord_packPoint]
        rw [← hξ]
        have hξ' : ξ = ∑ i, a i • (fun j => sqrtCoeffAt B x i j) := by
          funext j
          simp [Finset.sum_apply, ha j]
        rw [hξ', map_sum]
        simp [map_smul]
    rw [e]
    exact W.sub_mem hSW (hv _)
  refine eq_top_of_blocks ?_ hv hz
  have e : packPoint 1 0 0 = driftField B b x -
      packPoint 0 (fun k => - driftCorrection B k x) 0 - packPoint 0 0 (b (diffusedCoord n x)) := by
    refine ext_coords ?_ ?_ ?_ <;> simp [driftField]
  rw [e]
  exact W.sub_mem (W.sub_mem h0 (hv _)) (hz _)

end Bracket
end

section
open scoped Matrix
variable {n : ℕ}

/-- The unit time direction `∂_σ`. -/
def basisT : EvolutionVec n := packPoint 1 0 0

/-- The unit diffused direction `∂_{v_j}`. -/
def basisV (j : Fin n) : EvolutionVec n := packPoint 0 (Pi.single j 1) 0

/-- The unit transported direction `∂_{z_l}`. -/
def basisZ (l : Fin n) : EvolutionVec n := packPoint 0 0 (Pi.single l 1)

section Algebra

variable {B : FullKineticCoefficient n} {b : Vec n → Vec n}

/-- `∑_i β_ij β_ik = B_jk`: the square-root factorisation (uses symmetry of `β`). -/
theorem sum_sqrtCoeffAt_mul {lam Lam : ℝ} (hlam : 0 < lam)
    (hell : HasEverywhereLoewnerBounds lam Lam B) (x : EvolutionVec n) (j k : Fin n) :
    ∑ i, sqrtCoeffAt B x i j * sqrtCoeffAt B x i k =
      B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x) j k := by
  set A := B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x) with hA
  have hApd : A.PosDef := posDef_of_smul_one_le hlam (hell _ _ _).1
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hApd.posSemidef.nonneg
  have hsymm := (CFC.sqrt_nonneg A).isSelfAdjoint.star_eq
  have hsymm' : ∀ i j, CFC.sqrt A i j = CFC.sqrt A j i := fun i j => by
    have := congrFun (congrFun hsymm j) i
    simpa [conjTranspose_apply] using this
  have := congrFun (congrFun hsq j) k
  rw [mul_apply] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sqrtCoeffAt, ← hA]
  rw [hsymm' i j]

/-- The transported operator `Lop = ∂_σ + B(σ,v,z) : D_v² + b(v) · ∇_z` in packed
coordinates (`B_ij ∂_{v_i} ∂_{v_j} u`, with the same index convention as
`transportedForwardOperator`). -/
def transportedOperator (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (u : EvolutionVec n → ℝ) (x : EvolutionVec n) : ℝ :=
  fderiv ℝ u x basisT +
    ∑ i, ∑ j, B (timeCoord n x) (diffusedCoord n x) (transportedCoord n x) i j *
      fderiv ℝ (fun y => fderiv ℝ u y (basisV j)) x (basisV i) +
    ∑ l, b (diffusedCoord n x) l * fderiv ℝ u x (basisZ l)

/-- The regularised operator `L_ε = Lop + ε Δ_z` in packed coordinates. -/
def regularizedOperator (B : FullKineticCoefficient n) (b : Vec n → Vec n) (ε : ℝ)
    (u : EvolutionVec n → ℝ) (x : EvolutionVec n) : ℝ :=
  transportedOperator B b u x +
    ε * ∑ l, fderiv ℝ (fun y => fderiv ℝ u y (basisZ l)) x (basisZ l)

end Algebra
end

section
variable {n : ℕ}

/-- Spanning on a set implies spanning on any subset. -/
theorem lieAlgebraSpansOn_mono {k N : ℕ} {Ω Ω' : Set (Vec N)} (h : Ω' ⊆ Ω)
    {X : Fin (k + 1) → Vec N → Vec N} (hX : LieAlgebraSpansOn Ω X) :
    LieAlgebraSpansOn Ω' X :=
  fun x hx => hX x (h hx)

/-- **Proposition 2.1.**  Under the standing hypotheses of the evolution problem
(`B` smooth, symmetric, `lam I ≤ B ≤ Lam I`; `b` smooth with `ξ · Db ξ ≥ m`, `m > 0`), the
generators `X_0, X_1, …, X_d` of `Lop` are smooth on `ℝ^{1+2d}` and generate a Lie algebra
spanning every tangent space.  Valid also when `B` depends on `z`. -/
theorem hormander_hypotheses_transportedFields {lam Lam m : ℝ} {B : FullKineticCoefficient n}
    {b : Vec n → Vec n} (hlam : 0 < lam) (hB : IsSmoothFullKineticCoefficient B)
    (hell : HasEverywhereLoewnerBounds lam Lam B) (hb : IsSmoothDrift b) (hm : 0 < m)
    (hcoerc : HasUnitDirectionDriftCoercivity m b) (Ω : Set (EvolutionVec n)) :
    (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (transportedFields B b i) Ω) ∧
      LieAlgebraSpansOn Ω (transportedFields B b) :=
  ⟨fun i => (contDiff_transportedFields (contDiff_sqrtCoeffAt_entry hlam hB hell) hb i).contDiffOn,
    lieAlgebraSpansOn_mono (subset_univ Ω)
      (lieAlgebraSpansOn_transportedFields hlam hB hell hb hm hcoerc)⟩

/-- **Proposition 2.1 (bracket part).**  For `ε > 0`, the generators
`X_0, X_i, Y_l` of `L_ε` are smooth and their Lie algebra (indeed the generators themselves)
spans every tangent space of `ℝ^{1+2d}`.  Only `0 < lam`, the lower Loewner bound, `B` smooth
and `b` smooth are used (no drift coercivity is needed for `ε > 0`). -/
theorem hormander_hypotheses_regularizedFields {lam Lam ε : ℝ} {B : FullKineticCoefficient n}
    {b : Vec n → Vec n} (hlam : 0 < lam) (hB : IsSmoothFullKineticCoefficient B)
    (hell : HasEverywhereLoewnerBounds lam Lam B) (hb : IsSmoothDrift b) (hε : 0 < ε)
    (Ω : Set (EvolutionVec n)) :
    (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (regularizedFields B b ε i) Ω) ∧
      LieAlgebraSpansOn Ω (regularizedFields B b ε) :=
  ⟨fun i =>
    (contDiff_regularizedFields (contDiff_sqrtCoeffAt_entry hlam hB hell) hb ε i).contDiffOn,
    lieAlgebraSpansOn_mono (subset_univ Ω)
      (lieAlgebraSpansOn_regularizedFields (b := b) hlam hell hε)⟩
end

end HypoellipticAleksandrov.KineticAleksandrov.Evolution
