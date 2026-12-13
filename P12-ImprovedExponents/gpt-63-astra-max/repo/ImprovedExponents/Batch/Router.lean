module
public import ImprovedExponents.Batch.Board
public import ImprovedExponents.Batch.Marks

@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch
open Light Light.Sec3 Power

def offset (b : Bool) := if b then 2 else 15

def router (u : ℕ) := Stmt.ite (v 5 =' 1)
  (.call (2+u) [v 0,v 1,v 2,v 3,v 4] 0) (.call (15+u) [v 0,v 1,v 2,v 3,v 4] 0)

structure Banks (P : Program) : Prop where
  lib : ∀ b, Library P (fixed.s b) capacity (offset b)
  make : P[Sub.make]? = some (router 11)
  ask : P[Sub.ask]? = some (router 12)

variable {lim : Limits} {P : Program} {μ : Memory} {p u n k f x y d T : ℕ} {b : Bool}

theorem dispatch (hp : P[p]? = some (router u)) (hd : d < lim.depth) (hw : 1 ≤ lim.word)
    {R : ℤ → Memory → Prop} (h : Meets lim P (offset b+u) (d+1) [n,k,f,x,y] μ T R) :
    Meets lim P p d [n,k,f,x,y,bit b] μ (T+20) R := by
  refine .of_body hp ?_
  cases b <;> refine Ends.iteLast ?_ ?_ <;> intro e
  · simp [bit] at e
  · exact Ends.callTo h fun r ν ht => ht
  · exact Ends.callTo h fun r ν ht => ht
  · simp [bit] at e

namespace Grid
variable {a : Grid} {fr i j r : ℕ} (w : Banks P) (C : a.Safe fr lim)
include w C

theorem make (hd : d+2*a.z.k+6 ≤ lim.depth) (hj : j < a.z.H a.x.n) (hr : r < a.z.S)
    (hx : Power.ArrayAt (a.left j r) μ (a.x0 fr) a.x.n a.z.dim)
    (hy : Power.ArrayAt (a.right j) μ (a.y0 fr) a.x.n a.z.dim) :
    Meets lim P Sub.make d [a.x.n,a.z.k,a.ptr fr j r,a.x0 fr,a.y0 fr,bit a.z.mode]
      μ (a.z.build a.x.n) fun _ ν =>
        a.Ready fr ν j r ∧ SameOutside μ ν (a.ptr fr j r) (stride a.x.n) := by
  obtain ⟨hl,hs⟩ := C.limit (Nat.mul_add_lt_mul hj hr)
  change a.base fr ≤ a.ptr fr j r at hl
  have h := C.ok (f := a.ptr fr j r) hs
  have hw := C.space_le
  have := C.tail
  have := C.pos
  have hx' := C.xy
  have hy' := C.yx
  have t := Panel.pre (w.lib a.z.mode) h (d := d+1) (by change d+1+2*a.z.k+5 ≤ _;omega)
    (fun _ _ _ _ => a.abs_mark ..) (fun _ _ _ _ => a.abs_mark ..) hx hy (by change a.x0 fr+a.x.n*a.z.dim ≤ a.ptr fr j r;omega) (by change a.y0 fr+a.x.n*a.z.dim ≤ a.ptr fr j r;omega)
  refine (dispatch w.make (by omega) (by omega) t).mono le_rfl ?_
  rintro _ ν ⟨ht,e⟩
  have := C.length (a.ptr fr j r)
  have : (a.panel (a.ptr fr j r)).base = a.ptr fr j r := rfl
  exact ⟨ht,fun i hi => e i (by omega)⟩

theorem read (hd : d+2*a.z.k+2 ≤ lim.depth) (hi : i < a.x.n*a.x.n) (hj : j < a.z.H a.x.n)
    (hb : a.Ready fr μ j (a.res i)) :
    Meets lim P Sub.ask d [a.x.n,a.z.k,a.ptr fr j (a.res i),a.row i,a.col i,bit a.z.mode]
      μ (a.z.probe a.x.n) (Reads (a.part i j (test a.p)) μ) := by
  have h := C.ok (C.limit (Nat.mul_add_lt_mul hj (C.toValid.res_lt i))).2
  have ha : a.row i < a.x.n := Nat.div_lt_of_lt_mul' hi
  have hc : a.col i < a.x.n := Nat.mod_lt i C.pos
  have := C.cap
  have t := Panel.ask (w.lib a.z.mode) h (d := d+1) (by change d+1+2*a.z.k+1 ≤ _;omega) hb ha hc
  erw [C.toValid.product i j] at t
  exact dispatch w.ask (by omega) (by omega) t
end Grid
end ImprovedExponents.Batch
