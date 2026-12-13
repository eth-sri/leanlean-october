/- Word table definitions for the 27 selected native Jordan words. -/
module
public import Glennie.Native.Statements

@[expose] public section
namespace Glennie.Compact.NativeWordTableR01
noncomputable section
open Glennie
set_option autoImplicit false

inductive Word where
  | unit : Word
  | mark : Fin 3 → Word
  | mul : Word → Word → Word

def eval {E : Type*} (e : E) (a : Fin 3 → E) (j : E → E → E) : Word → E
  | .unit => e
  | .mark i => a i
  | .mul u v => j (eval e a j u) (eval e a j v)

def marks : Fin 3 → Albert := ![witnessX, witnessY, witnessZ]
def nativeEval : Word → Albert := eval 1 marks jordan

def words : Fin 27 → Word :=
  let x := Word.mark 0; let y := Word.mark 1; let z := Word.mark 2
  let xx := .mul x x; let xy := .mul x y; let xz := .mul x z
  let yy := .mul y y; let yz := .mul y z; let zz := .mul z z
  ![.unit, x, y, z, xx, xy, xz, yy, yz, zz,
    .mul x xy, .mul x xz, .mul x yy, .mul x yz, .mul x zz,
    .mul y xz, .mul y yz, .mul y zz,
    .mul xx yy, .mul xx yz, .mul xx zz, .mul xy yz, .mul xy zz, .mul yy zz,
    .mul x (.mul y xz), .mul x (.mul y yz), .mul x (.mul y zz)]

def nativeWords (i : Fin 27) : Albert := nativeEval (words i)

theorem nativeWords_unit : nativeWords 0 = 1 := rfl
theorem nativeWords_markX : nativeWords 1 = witnessX := rfl
theorem nativeWords_markY : nativeWords 2 = witnessY := rfl
theorem nativeWords_markZ : nativeWords 3 = witnessZ := rfl

end
end Glennie.Compact.NativeWordTableR01
