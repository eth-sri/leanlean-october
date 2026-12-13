module
public import ImprovedExponents.Batch.Matrices
public import ImprovedExponents.Batch.Router

@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch.Grid
open ThreeSumApsp Light Light.Sec3

namespace Build
numbered_from 0 N Dim S Ac Bc W Pm Free X0 Y0 K Mode Base Stride H J R Tmp

def args : List Expr := [N, Dim, S, Ac, Bc, W, Pm, Free, X0, Y0, K, Mode, Base, Stride, H]

def indexBody : Stmt :=
  .call Sub.mats [N, Dim, S, Ac, Bc, J *' W, R, Pm, Free, X0, Y0] Tmp ;;
  .call Sub.make [N,K,Base +' (J *' S +' R) *' Stride,X0,Y0,Mode] Tmp

end Build

-- Use a separate register for the irrelevant return value of `index`.
open Build in
def buildBody := Stmt.for Tmp (H *' S) (
  .call Sub.index (args ++ [v J,v R]) (Tmp+1) ;; nextPair J R S)

def setup (a : Grid) (fr : ℕ) : List ℤ :=
  [a.x.n, a.z.dim, a.z.S, a.x.ac, a.x.bc, a.z.W, a.p, a.work fr, a.x0 fr, a.y0 fr,
    a.z.k, bit a.z.mode, a.base fr, stride a.x.n, a.z.H a.x.n]

def indexTime (a : Grid) := a.matsTime + a.z.build a.x.n + 80
def buildTime (a : Grid) := a.z.H a.x.n*a.z.S * (a.indexTime+64) + 10

structure Builder (P : Program) : Prop extends Writers P where
  row : P[Sub.row]? = some rowBody
  mats : P[Sub.mats]? = some matsBody
  core : Banks P
  index : P[Sub.index]? = some Build.indexBody
  all : P[Sub.build]? = some buildBody

variable {μ : Memory} {lim : Limits} {P : Program} {a : Grid} {d fr : ℕ}
  (w : Builder P) (C : a.Safe fr lim) (hp : a.x.Pre μ fr)
include w C hp

theorem index_meets (hd : d+2*a.z.k+7 ≤ lim.depth) {j r : ℕ} (hj : j < a.z.H a.x.n)
    (hr : r < a.z.S) (h : C.Board μ (j*a.z.S+r)) :
    Meets lim P Sub.index d (a.setup fr ++ [(j:ℤ),r]) μ a.indexTime fun _ ν =>
      Kept μ ν fr ∧ C.Board ν (j*a.z.S+r+1) := by
  refine .of_body w.index ?_
  have hw := C.space_le
  have hs : a.start j ≤ a.x.n := (Nat.le_div_iff_mul_le a.z.w_pos).mp (Nat.le_of_lt_succ hj)
  unfold start at hs
  have hid := Nat.mul_add_lt_mul hj hr
  have idx := C.limit hid
  have := C.count_le
  have hslot : a.slot fr (j*a.z.S+r) = a.base fr + (j*a.z.S+r)*stride a.x.n := rfl
  have mul : ((j:ℤ)*a.z.S+r)*stride a.x.n = ↑((j*a.z.S+r)*stride a.x.n) := by push_cast; rfl
  have hfr : fr ≤ a.x0 fr := Nat.le_add_right ..
  have hab : a.x0 fr ≤ a.base fr := by unfold base y0; omega
  have := C.tail
  have := C.cap
  unfold setup indexTime
  light_call (mats_meets w.toWriters C hp hr hj w.row w.mats (by omega)) using addresses,start
    with _ ν hmat
  have hX : Power.ArrayAt (a.left j r) ν (a.x0 fr) a.x.n a.z.dim := by
    intro i hi k hk
    simpa [dx,add_assoc] using (hmat.done i k hi hk (.inl hi)).1
  have hY : Power.ArrayAt (a.right j) ν (a.y0 fr) a.x.n a.z.dim := by
    intro i hi k hk
    simpa [dy,add_assoc] using (hmat.done i k hi hk (.inl hi)).2
  light_call (make w.core C (by omega) hj hr hX hY) using ptr,slot with _ ν' ⟨ready,hs⟩
  unfold ptr at hs
  have keep (u) (hu : u < a.slot fr (j*a.z.S+r)) (hb : u < a.x0 fr ∨ a.base fr ≤ u) :
      ν' u = μ u := (hs u (.inl hu)).trans (hmat.keep _ (by omega) hb)
  exact ⟨fun u hu => keep _ (by omega) (.inl (by omega)),
    (h.keep fun _ hb hu => keep _ hu (.inr hb)).next hr ready⟩

theorem build_meets (hd : d+2*a.z.k+8 ≤ lim.depth) :
    Meets lim P Sub.build d (a.setup fr) μ a.buildTime fun _ ν =>
      Kept μ ν fr ∧ C.Board ν (a.z.H a.x.n*a.z.S) := by
  have hw := C.space_le
  have hfull := C.full
  unfold budget at hfull
  have hcount := C.count_le
  have := C.sn
  refine .of_body w.all ?_
  refine Ends.for (fun k σ => ∃ v ν, σ = ⟨frame (a.setup fr ++
    [(↑(k/a.z.S:ℕ):ℤ),(k%a.z.S:ℕ),k,v]),ν⟩ ∧ Kept μ ν fr ∧ C.Board ν k)
    (a.z.H a.x.n*a.z.S) (a.indexTime+50) ?init ?round ?done ?bound
    (hT := by simp [buildTime]; ring_nf; omega)
  case init =>
    refine ⟨0,μ,?_,SameOn.refl,Safe.Board.start⟩
    simp only [update_frame_setLocal, Nat.zero_div]
    congr 1
    exact (frame_append_zeros (a.setup fr ++ [(0:ℤ),0,0]) 1).symm
  case bound => rintro _ _ _ _ ⟨_,_,rfl,_⟩; light_side [setup]
  case round =>
    rintro k _ hk - ⟨v,ν,rfl,keep,h⟩
    have hr := Nat.mod_lt k a.z.s_pos
    have hj := Nat.div_lt_of_lt_mul' hk
    have he : k/a.z.S*a.z.S + k%a.z.S = k := by rw [mul_comm, Nat.div_add_mod]
    have h1 : C.Board ν (k/a.z.S*a.z.S + k%a.z.S) := he.symm ▸ h
    have hit := index_meets w C (hp.keep keep) (by omega : d+1+2*a.z.k+7 ≤ lim.depth) hj hr h1
    rw [he] at hit
    unfold setup
    light_call hit using Build.args, setup with val ν' ⟨keep', h'⟩
    refine Ends.nextPair (t := k) (n := a.z.S) ?_ a.z.s_pos (by omega) (by omega)
      (by simp) (by simp) (by simp) (hT := by light_time [Build.args])
    exact ⟨by simp, val, ν', by simp [update_frame_setLocal], keep.trans keep', h'⟩
  case done => rintro _ _ ⟨_,_,rfl,h⟩; exact h
end ImprovedExponents.Batch.Grid
