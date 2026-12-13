/- Fixed compact complex-sector coordinates in the declared gauge.
The hidden columns are (-extract(o12), +extract(o02), -extract(o01)). -/
module
public import Glennie.Hilbert
public import Glennie.Automorphism
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section
namespace Glennie
noncomputable section

set_option maxHeartbeats 2000000

abbrev SectorMatrix := Matrix (Fin 3) (Fin 3) ℂ

def complexPart (x : Octonion) : ℂ := ⟨x.1.re,x.1.imI⟩

/-- The last imaginary coordinate has the sign i(jℓ)=−kℓ. -/
def hiddenColumn (x : Octonion) : Fin 3 → ℂ :=
  ![⟨x.1.imJ,x.1.imK⟩,⟨x.2.re,x.2.imI⟩,⟨x.2.imJ,-x.2.imK⟩]

def hiddenOct (v : Fin 3 → ℂ) : Octonion :=
  (⟨0,0,(v 0).re,(v 0).im⟩,⟨(v 1).re,(v 1).im,(v 2).re,-(v 2).im⟩)

set_option linter.unusedSimpArgs false
local macro "matrix_entries" : tactic => `(tactic| (
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [hiddenColumn,complexPart,smul_eq_mul] <;> ring))

def hiddenMatrix : Albert →ₗ[ℝ] SectorMatrix where
  toFun z := Matrix.of fun i => ![-hiddenColumn z.o12 i, hiddenColumn z.o02 i, -hiddenColumn z.o01 i]
  map_add' _ _ := by matrix_entries
  map_smul' _ _ := by matrix_entries

def sectorComplexMatrix : Albert →ₗ[ℝ] SectorMatrix where
  toFun x := !![(x.d0:ℂ),complexPart x.o01,complexPart x.o02;
    star (complexPart x.o01),(x.d1:ℂ),complexPart x.o12;
    star (complexPart x.o02),star (complexPart x.o12),(x.d2:ℂ)]
  map_add' _ _ := by matrix_entries
  map_smul' _ _ := by matrix_entries

def hiddenAlbert (M : SectorMatrix) : Albert :=
  ⟨0,0,0,-hiddenOct (fun i => M i 2),hiddenOct (fun i => M i 1),
    -hiddenOct (fun i => M i 0)⟩

local notation "C" => sectorComplexMatrix
local notation "Z" => hiddenMatrix
open scoped Matrix

theorem sectorComplexMatrix_isHermitian (x) : (C x).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sectorComplexMatrix,Matrix.conjTranspose_apply]

theorem hiddenMatrix_eq_zero (x : Albert) (h : InComplexSector x) : Z x = 0 := by
  obtain ⟨⟨a,b,c⟩,⟨d,e,f⟩,⟨g,h,k⟩⟩ := h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hiddenMatrix,hiddenColumn,a,b,c,d,e,f,g,h,k,Complex.ext_iff]

def sectorAdjointAdjugate (M : SectorMatrix) := M.adjugate.conjTranspose

def sectorPolarAdjugate (M N : SectorMatrix) :=
  sectorAdjointAdjugate (M+N)-sectorAdjointAdjugate M-sectorAdjointAdjugate N

def sectorProductComplex (H M K N : SectorMatrix) :=
  let G := Mᴴ*N+Nᴴ*M
  (1/2:ℂ) • (H*K+K*H + (G.trace • (1:SectorMatrix)-G))

def sectorProductHidden (H M K N : SectorMatrix) :=
  (1/2:ℂ) • (M*(K.trace • (1 : SectorMatrix)-K)+
    N*(H.trace • (1 : SectorMatrix)-H)+sectorPolarAdjugate M N)

/- Both component identities are coefficient comparisons in the same coordinates. -/
set_option linter.unusedSimpArgs false
local macro "sector_ring" : tactic => `(tactic| (
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [hiddenMatrix,hiddenColumn,sectorComplexMatrix,complexPart,
      sectorProductComplex,sectorProductHidden,sectorPolarAdjugate,sectorAdjointAdjugate,
      jordan_coord,oct_coord,smul_eq_mul,Matrix.adjugate_fin_three,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.trace,Matrix.diag,Fin.sum_univ_three,
      Complex.mul_re,Complex.mul_im] <;> ring))

theorem sectorComplexMatrix_jordan (x y) :
    C (jordan x y) = sectorProductComplex (C x) (Z x) (C y) (Z y) := by sector_ring

theorem hiddenMatrix_jordan (x y) :
    Z (jordan x y) = sectorProductHidden (C x) (Z x) (C y) (Z y) := by sector_ring

/-- Recover the symmetrized hidden Gram matrix from the three visible parts. -/
theorem gram_pair (x y) :
    let A := C x*C y+C y*C x-(2:ℂ) • C (jordan x y)
    (Z x)ᴴ*Z y+(Z y)ᴴ*Z x = A-(A.trace/2) • (1:SectorMatrix) := by
  simp only [sectorComplexMatrix_jordan, sectorProductComplex,smul_smul]
  norm_num [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul]
  module

/-- Raw trace normalization T(1)=3 is preserved by the complex matrix component. -/
theorem trace_sectorComplexMatrix (x : Albert) :
    (sectorComplexMatrix x).trace = (trace x : ℂ) := by
  simp [sectorComplexMatrix,
    Matrix.trace, Matrix.diag, Fin.sum_univ_three, trace]

/-- The full positive compact metric, with the required factor two on hidden
matrix coordinates. No normalized trace is substituted. -/
theorem inner_sector_model (x y : Albert) :
    inner x y = ((sectorComplexMatrix x * sectorComplexMatrix y).trace).re +
      2 * (((hiddenMatrix x).conjTranspose * hiddenMatrix y).trace).re := by
  simp [inner_coordinates, octDot_coordinates, sectorComplexMatrix,
      complexPart,
    hiddenMatrix, hiddenColumn, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
    Complex.mul_re]
  ring

theorem native_sector_ext {x y : Albert} (h : C x = C y) (k : Z x = Z y) : x = y := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero _).mp
  simp [inner_sector_model,map_sub,h,k]
end
end Glennie
