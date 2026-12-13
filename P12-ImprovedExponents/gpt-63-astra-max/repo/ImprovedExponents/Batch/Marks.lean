module
public import ImprovedExponents.Batch.Space
public import ThreeSumApsp.Lang.Lib.NextPair

@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch
open ThreeSumApsp Light

namespace Sub
numbered_from 28 emod make ask mark cell row mats index group build scan edge pass phase select prepare host
  copy all decision
end Sub

variable {μ : Memory} {lim : Limits} {d : ℕ} {P : Program} {a : Grid} {fr : ℕ}

def duration (x : TriInst) := 50 * bits x.n x.U

theorem residue (hE : P[Sub.emod]? = some emodBody) (C : a.Safe fr lim) {v : ℤ}
    (hv : |v| ≤ (a.x.n+a.x.U : ℕ)) :
    Meets lim P Sub.emod d [v,a.p,a.work fr] μ (duration a.x) fun r μ' =>
      r = v % a.p ∧ Kept μ μ' (a.work fr) := by
  refine (emod_meets hE C.emod hv).mono_time ?_
  have := abs_le.mp hv
  have h := emodRounds_le (M := a.p) (show v.natAbs ≤ a.x.n+a.x.U by omega)
  have := Nat.log_mono_right (b := 2) (show a.x.n+a.x.U+1 ≤ 3*(a.x.U+a.x.n)+1 by omega)
  unfold duration bits emodTime
  omega

-- Compare a residue with the column of an indicator matrix.
def markBody :=
  .call Sub.emod [v 0,v 1,v 2] 0 ;;
  .ite (v 0 =' v 3) (0 ≔ 1) (0 ≔ 0)

theorem mark_spec (hM : P[Sub.mark]? = some markBody) (hE : P[Sub.emod]? = some emodBody)
    (C : a.Safe fr lim) (hd : d < lim.depth) {v : ℤ} (hv : |v| ≤ (a.x.n+a.x.U : ℕ))
    {c : ℕ} (hc : c < a.x.n) (k : ℕ) :
    Meets lim P Sub.mark d [v,a.p,a.work fr,(k%a.z.S : ℕ)] μ (duration a.x+20) fun r μ' =>
      r = a.mark c k v ∧ Kept μ μ' (a.work fr) := by
  have := C.toStd.const_le
  refine .of_body hM ?_
  light_call (residue hE C hv) with _ μ' ⟨rfl, hk⟩
  have he := Int.natCast_toNat_emod C.lo v
  light_if h h : (v % a.p).toNat = k%a.z.S
  · light_set 1
    simpa [Grid.mark, hc, h]
  · light_set 0
    simpa [Grid.mark, hc, h]

namespace Grid
namespace Cell
numbered_from 0 N Ac Bc I C R Resid Pm Free X0 Y0 Lx Ly
end Cell
open Cell in
def cellBody : Stmt :=
  .ite (C <' N)
    (.call Sub.mark [R +' M (Ac +' (I *' N +' C)), Pm, Free, Resid] Lx ;;
     .call Sub.mark [0 -' M (Bc +' (I *' N +' C)), Pm, Free, Resid] Ly ;;
     .store X0 Lx ;; .store Y0 Ly)
    (.store X0 0 ;; .store Y0 0)

variable (a fr) in
def dx (i k : ℕ) := a.x0 fr + i * a.z.dim + k
variable (a fr) in
def dy (i k : ℕ) := a.y0 fr + i * a.z.dim + k

theorem Safe.order (C : a.Safe fr lim) {i k : ℕ} (hi : i < a.x.n) (hk : k < a.z.dim) :
    a.x0 fr ≤ a.dx fr i k ∧ a.dx fr i k < a.y0 fr ∧ a.y0 fr ≤ a.dy fr i k ∧
    a.dy fr i k < a.base fr := by
  have := Nat.mul_add_lt_mul hi hk
  have := C.xy
  have := C.yx
  unfold dx dy
  omega

structure Writers (P : Program) : Prop where
  emod : P[Sub.emod]? = some emodBody
  mark : P[Sub.mark]? = some markBody
  cell : P[Sub.cell]? = some cellBody

theorem cell_spec (w : Writers P) (C : a.Safe fr lim) (hd : d + 2 ≤ lim.depth)
    (hp : a.x.Pre μ fr) (j : ℕ) {i k r : ℕ} (hi : i < a.x.n) (hk : k < a.z.dim)
    (hr : r < a.z.S) :
    Meets lim P Sub.cell d [a.x.n,a.x.ac,a.x.bc,i,a.pos j k,r,(k%a.z.S:ℕ),a.p,a.work fr,
        a.dx fr i k,a.dy fr i k] μ (2*duration a.x+100) fun _ μ' =>
      ∃ ν, Kept μ ν (a.work fr) ∧ μ' = Function.update
        (Function.update ν (a.dx fr i k) (a.left j r i k)) (a.dy fr i k) (a.right j i k) := by
  refine .of_body w.cell ?_
  obtain ⟨_, hx, _, hy⟩ := C.order hi hk
  have hb : a.base fr ≤ a.work fr := Nat.le_add_right ..
  have hf : fr ≤ a.base fr := by unfold base y0 x0; omega
  light_facts C C.toStd hp
  light_if hc hc : a.pos j k < a.x.n
  · let t := i * a.x.n + a.pos j k
    have ht : t < a.x.n * a.x.n := Nat.mul_add_lt_mul hi hc
    have hX := abs_le.mp (AbsLe.abs_getD_le (by positivity) hp.leAC t)
    have hY := abs_le.mp (AbsLe.abs_getD_le (by positivity) hp.leBC t)
    have hxv : |(r:ℤ) + a.x.AC.getD t 0| ≤ (a.x.n+a.x.U : ℕ) := abs_le.mpr (by omega)
    have hyv : |-a.x.BC.getD t 0| ≤ (a.x.n+a.x.U : ℕ) := abs_le.mpr (by omega)
    simp at hX hY
    have readX : μ ((a.x.ac:ℤ) + (i * (a.x.n:ℤ) + a.pos j k)).toNat = a.x.AC.getD t 0 := hp.segAC.getD (i := t) (by omega) 0
    light_call (mark_spec w.mark w.emod C (by omega) hxv hc k) using readX with _ μ₁ ⟨rfl, h₁⟩
    have readY : μ₁ ((a.x.bc:ℤ) + (i * (a.x.n:ℤ) + a.pos j k)).toNat = a.x.BC.getD t 0 :=
      (h₁ (a.x.bc+t) (by omega)).trans (hp.segBC.getD (by omega) 0)
    light_call (mark_spec w.mark w.emod C (by omega) hyv hc k) using readY with _ μ₂ ⟨rfl, h₂⟩
    light_store (a.dx fr i k) (a.left j r i k) using left, t
    light_store (a.dy fr i k) (a.right j i k) using right, t
    exact ⟨μ₂, by light_keep, rfl⟩
  · light_store (a.dx fr i k) 0
    light_store (a.dy fr i k) 0
    exact ⟨μ, fun _ _ => rfl, by simp [left, right, mark, hc]⟩
end Grid
end ImprovedExponents.Batch
