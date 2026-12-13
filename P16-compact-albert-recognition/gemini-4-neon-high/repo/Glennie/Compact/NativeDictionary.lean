module
public import Glennie.SectorModel

@[expose] public section
namespace Glennie.Compact.NativeDictionary
noncomputable section
set_option autoImplicit false

def extDecode0 (a : Fin 26 → ℝ) : Albert :=
  ⟨a 0 + a 1, -a 0 + a 1, -2 * a 1,
    (⟨a 2, a 3, -a 12, -a 13⟩, ⟨-a 18, -a 19, -a 24, a 25⟩),
    (⟨a 4, a 5, a 10, a 11⟩, ⟨a 16, a 17, a 22, -a 23⟩),
    (⟨a 6, a 7, -a 8, -a 9⟩, ⟨-a 14, -a 15, -a 20, a 21⟩)⟩

def extTail (a : Fin 27 → ℝ) : Fin 26 → ℝ := fun i => a i.succ

def extDecode (a : Fin 27 → ℝ) : Albert := a 0 • (1 : Albert) + extDecode0 (extTail a)

def extEncode0 (x : Albert) : Fin 26 → ℝ :=
  ![(x.d0 - x.d1) / 2, (x.d0 + x.d1 - 2 * x.d2) / 6,
    x.o01.1.re, x.o01.1.imI, x.o02.1.re, x.o02.1.imI, x.o12.1.re, x.o12.1.imI,
    -x.o12.1.imJ, -x.o12.1.imK, x.o02.1.imJ, x.o02.1.imK,
    -x.o01.1.imJ, -x.o01.1.imK, -x.o12.2.re, -x.o12.2.imI,
    x.o02.2.re, x.o02.2.imI, -x.o01.2.re, -x.o01.2.imI,
    -x.o12.2.imJ, x.o12.2.imK, x.o02.2.imJ, -x.o02.2.imK,
    -x.o01.2.imJ, x.o01.2.imK]

def extEncode (x : Albert) : Fin 27 → ℝ := Matrix.vecCons (trace x / 3) (extEncode0 x)

def extEquiv : (Fin 27 → ℝ) ≃ₗ[ℝ] Albert where
  toFun := extDecode
  invFun := extEncode
  map_add' a b := by ext <;> simp [extDecode, extDecode0, extTail] <;> ring
  map_smul' r a := by ext <;> simp [extDecode, extDecode0, extTail] <;> ring
  left_inv a := by
    funext m; induction m using Fin.cases with
    | zero => simp [extEncode, trace, extDecode, extDecode0]; ring
    | succ k => fin_cases k <;> simp [extEncode, extEncode0, extDecode, extDecode0, extTail] <;> ring
  right_inv x := by ext <;> simp [extDecode, extDecode0, extTail, extEncode, extEncode0, trace] <;> ring

def extUnit (n : Fin 27) : Fin 27 → ℝ := fun i => if i = n then 1 else 0

end
end Glennie.Compact.NativeDictionary
