module

public import Glennie.Native.AlgebraLaws
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section
namespace AlbertRecognition
noncomputable section

open Glennie

def traceLinear : Albert →ₗ[ℝ] ℝ where
  toFun := Glennie.trace
  map_add' := Glennie.trace_add
  map_smul' r x := by simpa only [RingHom.id_apply, smul_eq_mul] using Glennie.trace_smul r x

def traceFreeSpace : Submodule ℝ Albert := traceLinear.ker
abbrev V := traceFreeSpace

@[simp] theorem trace_V (x : V) : Glennie.trace (x : Albert) = 0 := x.property

def project : Albert →ₗ[ℝ] V where
  toFun x := ⟨Glennie.traceless x, Glennie.trace_traceless x⟩
  map_add' x y := Subtype.ext (by
    change Glennie.traceless (x + y) = Glennie.traceless x + Glennie.traceless y
    simp only [Glennie.traceless, Glennie.trace_add, add_div, add_smul]; module)
  map_smul' r x := Subtype.ext (by
    change Glennie.traceless (r • x) = r • Glennie.traceless x
    simp only [Glennie.traceless, Glennie.trace_smul, smul_sub, smul_smul, mul_div_assoc])

@[simp] theorem project_coe (x : Albert) : (project x : Albert) = Glennie.traceless x := rfl

@[simp] theorem project_V (x : V) : project (x : Albert) = x :=
  Subtype.ext (by simp only [project_coe, Glennie.traceless, trace_V, zero_div, zero_smul, sub_zero])

def gA (x y : V) : ℝ := Glennie.inner (x : Albert) (y : Albert) / 3

theorem gA_comm (x y : V) : gA x y = gA y x := congrArg (· / 3) (Glennie.inner_comm _ _)
theorem gA_add_left (x y z : V) : gA (x + y) z = gA x z + gA y z := by
  change Glennie.inner ((x : Albert) + y) z / 3 = _; rw [Glennie.inner_add_left, add_div]; rfl
theorem gA_add_right (x y z : V) : gA x (y + z) = gA x y + gA x z := by
  change Glennie.inner (x : Albert) ((y : Albert) + z) / 3 = _; rw [Glennie.inner_add_right, add_div]; rfl
theorem gA_smul_left (r : ℝ) (x y : V) : gA (r • x) y = r * gA x y := by
  change Glennie.inner (r • (x : Albert)) y / 3 = _; rw [Glennie.inner_smul_left, mul_div_assoc]; rfl
theorem gA_smul_right (r : ℝ) (x y : V) : gA x (r • y) = r * gA x y := by
  change Glennie.inner (x : Albert) (r • (y : Albert)) / 3 = _; rw [Glennie.inner_smul_right, mul_div_assoc]; rfl

theorem gA_self_eq_zero (x : V) : gA x x = 0 ↔ x = 0 :=
  ⟨fun hx => Subtype.ext ((Glennie.inner_self_eq_zero _).mp (by change _ / 3 = 0 at hx; linarith)),
   by rintro rfl; change Glennie.inner (0 : Albert) 0 / 3 = 0; simp [Glennie.inner, Glennie.trace]⟩

theorem project_pairing (u : Albert) (z : V) : gA (project u) z = Glennie.inner u (z : Albert) / 3 := by
  change Glennie.inner (Glennie.traceless u) z / 3 = _
  rw [Glennie.traceless, Glennie.inner_sub_left, Glennie.inner_smul_left]
  have : Glennie.inner (1 : Albert) z = 0 := by simp only [Glennie.inner, Glennie.jordan_unit_left, trace_V]
  rw [this]; simp

def KA : V →ₗ[ℝ] (V →ₗ[ℝ] V) where
  toFun x :=
    { toFun := fun y => project (Glennie.jordan (x : Albert) y)
      map_add' := fun y z => by change project (Glennie.jordan (x : Albert) ((y : Albert) + z)) = _; rw [Glennie.jordan_add_right, map_add]
      map_smul' := fun r y => by change project (Glennie.jordan (x : Albert) (r • (y : Albert))) = _; rw [Glennie.jordan_smul_right, map_smul]; rfl }
  map_add' x y := LinearMap.ext fun z => by
    change project (Glennie.jordan ((x : Albert) + y) z) = project (Glennie.jordan (x : Albert) z) + project (Glennie.jordan (y : Albert) z)
    rw [Glennie.jordan_add_left, map_add]
  map_smul' r x := LinearMap.ext fun y => by
    change project (Glennie.jordan (r • (x : Albert)) y) = _; rw [Glennie.jordan_smul_left, map_smul]; rfl

@[simp] theorem KA_apply (x y : V) : KA x y = project (Glennie.jordan (x : Albert) y) := rfl
theorem KA_comm (x y : V) : KA x y = KA y x := by simp only [KA_apply, Glennie.jordan_comm]

def CA (x y z : V) : ℝ := gA (KA x y) z
theorem CA_eq_native (x y z : V) : CA x y z = Glennie.inner (Glennie.jordan (x : Albert) y) z / 3 :=
  project_pairing _ _

structure SymmetricCubic where
  form : V →ₗ[ℝ] (V →ₗ[ℝ] (V →ₗ[ℝ] ℝ))
  swap12 : ∀ x y z, form x y z = form y x z
  swap23 : ∀ x y z, form x y z = form x z y

def e : Fin 3 → Albert :=
  ![⟨1, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩]

def h (i : Fin 3) : V :=
  ⟨(1 : Albert) - (3 : ℝ) • e i, by
    change Glennie.trace ((1 : Albert) - (3 : ℝ) • e i) = 0
    have he : Glennie.trace (e i) = 1 := by fin_cases i <;> norm_num [e, Glennie.trace]
    rw [Glennie.trace_sub, Glennie.trace_unit, Glennie.trace_smul, he]; norm_num⟩

@[simp] theorem h_coe (i : Fin 3) : (h i : Albert) = (1 : Albert) - (3 : ℝ) • e i := rfl

theorem h_sum_zero : h 0 + h 1 + h 2 = 0 :=
  Subtype.ext (by apply Albert.ext <;> norm_num [h, e, Glennie.unit])

def X01 : Octonion →ₗ[ℝ] V where
  toFun a := ⟨⟨0, 0, 0, a, 0, 0⟩, by change (0 : ℝ) + 0 + 0 = 0; norm_num⟩
  map_add' _ _ := Subtype.ext (by apply Albert.ext <;> simp)
  map_smul' _ _ := Subtype.ext (by apply Albert.ext <;> simp)

def X02 : Octonion →ₗ[ℝ] V where
  toFun a := ⟨⟨0, 0, 0, 0, a, 0⟩, by change (0 : ℝ) + 0 + 0 = 0; norm_num⟩
  map_add' _ _ := Subtype.ext (by apply Albert.ext <;> simp)
  map_smul' _ _ := Subtype.ext (by apply Albert.ext <;> simp)

def X12 : Octonion →ₗ[ℝ] V where
  toFun a := ⟨⟨0, 0, 0, 0, 0, a⟩, by change (0 : ℝ) + 0 + 0 = 0; norm_num⟩
  map_add' _ _ := Subtype.ext (by apply Albert.ext <;> simp)
  map_smul' _ _ := Subtype.ext (by apply Albert.ext <;> simp)

abbrev Spin := Octonion × Octonion
abbrev FrameCoordinates := ℝ × ℝ × Octonion × Spin

def frameD : V := ⟨⟨0, 1, -1, 0, 0, 0⟩, by change (0 : ℝ) + 1 + -1 = 0; norm_num⟩

def frameSpin : Spin →ₗ[ℝ] V :=
  X01.comp (LinearMap.fst ℝ Octonion Octonion) + X02.comp (LinearMap.snd ℝ Octonion Octonion)

@[simp] theorem frameSpin_apply (u v : Octonion) : frameSpin (u, v) = X01 u + X02 v := rfl

def frameCoordinates : V ≃ₗ[ℝ] FrameCoordinates where
  toFun x := (-(x : Albert).d0 / 2, ((x : Albert).d1 - (x : Albert).d2) / 2,
    (x : Albert).o12, ((x : Albert).o01, (x : Albert).o02))
  invFun c := ⟨⟨-2 * c.1, c.1 + c.2.1, c.1 - c.2.1, c.2.2.2.1, c.2.2.2.2, c.2.2.1⟩,
    by change -2 * c.1 + (c.1 + c.2.1) + (c.1 - c.2.1) = 0; ring⟩
  left_inv x := Subtype.ext (Albert.ext (by dsimp; ring)
    (by have := trace_V x; change (x : Albert).d0 + _ + _ = 0 at this; dsimp; linarith)
    (by have := trace_V x; change (x : Albert).d0 + _ + _ = 0 at this; dsimp; linarith) rfl rfl rfl)
  right_inv := fun ⟨_, _, _, _, _⟩ => Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) rfl)
  map_add' x y := Prod.ext (by change -((x : Albert).d0 + (y : Albert).d0) / 2 = -(x : Albert).d0 / 2 + -(y : Albert).d0 / 2; ring)
    (Prod.ext (by change ((x : Albert).d1 + (y : Albert).d1 - ((x : Albert).d2 + (y : Albert).d2)) / 2 = ((x : Albert).d1 - (x : Albert).d2) / 2 + ((y : Albert).d1 - (y : Albert).d2) / 2; ring) rfl)
  map_smul' r x := Prod.ext (by change -(r * (x : Albert).d0) / 2 = r * (-(x : Albert).d0 / 2); ring)
    (Prod.ext (by change (r * (x : Albert).d1 - r * (x : Albert).d2) / 2 = r * (((x : Albert).d1 - (x : Albert).d2) / 2); ring) rfl)

theorem frame_decompose (x : V) :
    x = (frameCoordinates x).1 • h 0 + (frameCoordinates x).2.1 • frameD +
      X12 (frameCoordinates x).2.2.1 + frameSpin (frameCoordinates x).2.2.2 := by
  have heq (a b : ℝ) (z : Octonion) (s : Spin) :
      frameCoordinates.symm (a, b, z, s) = a • h 0 + b • frameD + X12 z + frameSpin s := by
    rcases s with ⟨u, v⟩
    exact Subtype.ext (by apply Albert.ext <;> simp [frameCoordinates, h, e, frameD, frameSpin, X01, X02, X12] <;> ring)
  exact (frameCoordinates.symm_apply_apply x).symm.trans (heq _ _ _ _)

instance : FiniteDimensional ℝ V := frameCoordinates.symm.finiteDimensional

def metricBilin : LinearMap.BilinForm ℝ V where
  toFun x :=
    { toFun := gA x
      map_add' := gA_add_right x
      map_smul' := fun r y => by simpa only [RingHom.id_apply, smul_eq_mul] using gA_smul_right r x y }
  map_add' x y := LinearMap.ext fun z => gA_add_left x y z
  map_smul' r x := LinearMap.ext fun y => by change gA (r • x) y = r * gA x y; exact gA_smul_left r x y

theorem metric_nondegenerate : metricBilin.Nondegenerate :=
  ⟨fun x hx => (gA_self_eq_zero x).mp (hx x), fun x hx => (gA_self_eq_zero x).mp (hx x)⟩

def metricDual : V ≃ₗ[ℝ] Module.Dual ℝ V := metricBilin.toDual metric_nondegenerate

def KB (B : SymmetricCubic) : V →ₗ[ℝ] (V →ₗ[ℝ] V) where
  toFun x := metricDual.symm.toLinearMap.comp (B.form x)
  map_add' x y := LinearMap.ext fun z => by
    change metricDual.symm (B.form (x + y) z) = metricDual.symm (B.form x z) + metricDual.symm (B.form y z)
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' r x := LinearMap.ext fun y => by
    change metricDual.symm (B.form (r • x) y) = r • metricDual.symm (B.form x y)
    rw [map_smul, LinearMap.smul_apply, map_smul]

theorem KB_pairing (B : SymmetricCubic) (x y z : V) : gA (KB B x y) z = B.form x y z := by
  change metricBilin ((metricBilin.toDual metric_nondegenerate).symm (B.form x y)) z = _
  exact LinearMap.BilinForm.apply_toDual_symm_apply _ _

theorem KB_comm (B : SymmetricCubic) (x y : V) : KB B x y = KB B y x :=
  metricDual.injective (LinearMap.ext fun z => by
    change gA (KB B x y) z = gA (KB B y x) z; rw [KB_pairing, KB_pairing, B.swap12])

theorem KB_selfadjoint (B : SymmetricCubic) (x y z : V) : gA (KB B x y) z = gA y (KB B x z) := by
  rw [gA_comm y, KB_pairing, KB_pairing, B.swap23]

def referenceCubic : SymmetricCubic where
  form :=
    { toFun := fun x => LinearMap.comp metricBilin (KA x)
      map_add' := fun x y => LinearMap.ext fun z => LinearMap.ext fun w => by
        change gA (KA (x + y) z) w = gA (KA x z) w + gA (KA y z) w; rw [map_add, LinearMap.add_apply, gA_add_left]
      map_smul' := fun r x => LinearMap.ext fun y => LinearMap.ext fun z => by
        change gA (KA (r • x) y) z = r * gA (KA x y) z; rw [map_smul, LinearMap.smul_apply, gA_smul_left] }
  swap12 x y z := by change gA (KA x y) z = gA (KA y x) z; rw [KA_comm]
  swap23 x y z := by
    change CA x y z = CA x z y
    rw [CA_eq_native, CA_eq_native, Glennie.inner_jordan_associative, Glennie.inner_jordan_associative,
      Glennie.jordan_comm (y : Albert) z]

theorem KB_referenceCubic : KB referenceCubic = KA :=
  LinearMap.ext fun x => LinearMap.ext fun y => metricDual.injective (LinearMap.ext fun z =>
    KB_pairing referenceCubic x y z)

theorem KB_injective : Function.Injective KB := fun B C h => by
  have hf : B.form = C.form := LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => by
    rw [← KB_pairing B, ← KB_pairing C, h]
  cases B; cases C; cases hf; rfl

def operatorComm (P Q : V →ₗ[ℝ] V) : V →ₗ[ℝ] V := P.comp Q - Q.comp P

def q (B : SymmetricCubic) (x y : V) : V →ₗ[ℝ] V := operatorComm (KB B x) (KB B y)

def A (T : V → V → (V →ₗ[ℝ] V)) (B : SymmetricCubic) (x y z : V) : V →ₗ[ℝ] V :=
  operatorComm (KB B x) (T y z) + operatorComm (KB B y) (T z x) + operatorComm (KB B z) (T x y)

def wedge (x y : V) : V →ₗ[ℝ] V where
  toFun z := gA y z • x - gA x z • y
  map_add' z w := by simp only [gA_add_right, add_smul]; module
  map_smul' r z := by simp only [RingHom.id_apply, gA_smul_right, mul_smul, smul_sub]

def D (x y : V) : V →ₗ[ℝ] V := wedge x y + q referenceCubic x y

def scalarCubic (r : ℝ) (B : SymmetricCubic) : SymmetricCubic where
  form := r • B.form
  swap12 x y z := congrArg (r * ·) (B.swap12 x y z)
  swap23 x y z := congrArg (r * ·) (B.swap23 x y z)

@[simp] theorem scalarCubic_form (r : ℝ) (B : SymmetricCubic) (x y z : V) :
    (scalarCubic r B).form x y z = r * B.form x y z := rfl

theorem KB_scalarCubic (r : ℝ) (B : SymmetricCubic) : KB (scalarCubic r B) = r • KB B :=
  LinearMap.ext fun x => LinearMap.ext fun y => metricDual.injective (LinearMap.ext fun z => by
    change gA (KB (scalarCubic r B) x y) z = gA (r • KB B x y) z
    rw [KB_pairing, scalarCubic_form, gA_smul_left, KB_pairing])

theorem A_q_self (B : SymmetricCubic) : A (q B) B = 0 := by
  funext x y z; apply LinearMap.ext; intro v
  simp only [A, q, operatorComm, Pi.zero_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, map_sub, LinearMap.zero_apply]; abel

theorem q_scalarCubic (r : ℝ) (B : SymmetricCubic) : q (scalarCubic r B) = r ^ 2 • q B := by
  funext x y; apply LinearMap.ext; intro z
  change operatorComm (KB (scalarCubic r B) x) (KB (scalarCubic r B) y) z = _
  rw [KB_scalarCubic]
  change (r • KB B x) ((r • KB B y) z) - (r • KB B y) ((r • KB B x) z) =
    r ^ 2 • (KB B x (KB B y z) - KB B y (KB B x z))
  simp only [LinearMap.smul_apply, map_smul, smul_smul, pow_two]; module

end
end AlbertRecognition
