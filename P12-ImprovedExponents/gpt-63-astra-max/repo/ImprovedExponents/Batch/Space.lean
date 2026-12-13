module
public import ImprovedExponents.Batch.Grid
public import ThreeSumApsp.Lang.Lib.Emod

/-! The scratch space is a polynomial: fixed powers of the tree radix cost
only O(log n) bits. We can use the same slot length in both passes. -/
@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch
open ThreeSumApsp Light Power

def stride (n : ℕ) := 4*(n+1)^2*V capacity (stage n)

def budget (n U : ℕ) := 5000 + radix*(n+1) + 30*(n+U) + n^3 + 4*(n*n) +
  (n+1)*(n+1)*stride n + (V capacity (stage n))^2*capacity

def need (n U : ℕ) : Need := ⟨0, budget n U, 2*n+50⟩

theorem stride_pos (n) : 0 < stride n := by
  have hc : 0 < capacity := by have := cap_gt;omega
  unfold stride V;positivity

theorem poly : PolyNeed need := by
  let A := 6000+radix+4*capacity+capacity^3
  refine ⟨A, 2*capacity+4, fun n U => ?_⟩
  suffices h : budget n U ≤ polyBound A (2*capacity+4) [n,U] from
    ⟨Nat.zero_le _, h, le_trans (by unfold budget; change 2*n + 50 ≤ _; omega) h⟩
  simp only [polyBound,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  let v := (n+1)*(U+1)
  have hn : n+1 ≤ v := Nat.le_mul_of_pos_right _ (by omega)
  have hu : U+1 ≤ v := Nat.le_mul_of_pos_left _ (by omega)
  have hp : 0 < v := by omega
  have hs : 2^stage n ≤ v := by
    rcases eq_or_ne n 0 with he|he
    · subst n;simp [stage];omega
    exact ((Nat.pow_le_pow_left radix_gt _).trans (Nat.pow_log_le_self radix he)).trans (by omega)
  have hv : V capacity (stage n) ≤ capacity*v^capacity := by
    rw [V,pow_succ']
    apply Nat.mul_le_mul_left
    refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ?_
    rw [← pow_mul,mul_comm,pow_mul];gcongr
  let t := v^(2*capacity+4)
  have hh : v ≤ t := Nat.le_self_pow (by omega) _
  have h2 : n*n ≤ t := by unfold t;rw [← sq];exact (Nat.pow_le_pow_left (show n ≤ v by omega) _).trans (Nat.pow_le_pow_right hp (by omega))
  have h3 : n^3 ≤ t := by unfold t;exact (Nat.pow_le_pow_left (show n ≤ v by omega) _).trans (Nat.pow_le_pow_right hp (by omega))
  have h4 : (n+1)*(n+1)*stride n ≤ 4*capacity*t := by
    calc _ ≤ v*v*(4*v^2*(capacity*v^capacity)) := by unfold stride;gcongr
         _ = 4*capacity*v^(capacity+4) := by rw [pow_add];ring
         _ ≤ _ := by unfold t;gcongr;omega
  have h5 : (V capacity (stage n))^2*capacity ≤ capacity^3*t := by
    calc _ ≤ (capacity*v^capacity)^2*capacity := by gcongr
         _ = capacity^3*v^(2*capacity) := by rw [mul_comm 2,pow_mul];ring
         _ ≤ _ := by unfold t;gcongr;omega
  refine le_trans (b := A*t) ?_ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  have := Nat.mul_le_mul_left radix (hn.trans hh)
  change v ≤ t at hh
  unfold A budget;ring_nf at this h2 h4 h5 ⊢;omega

structure Room (lim : Limits) (x : TriInst) (fr : ℕ) : Prop extends Std lim where
  pos : 1 ≤ x.n
  full : fr + budget x.n x.U ≤ lim.space

namespace Grid
variable (a : Grid) (fr : ℕ)

def x0 := fr + a.x.n*a.x.n
def y0 := a.x0 fr + a.x.n*a.x.n
def base := a.y0 fr + a.x.n*a.x.n
def slot (k : ℕ) := a.base fr + k * stride a.x.n
def ptr (j r : ℕ) := a.slot fr (j*a.z.S+r)
def work := a.slot fr ((a.x.n+1)*a.x.n)
def panel (f : ℕ) := a.z.panel a.x.n f

structure Safe (lim : Limits) : Prop extends Valid a, Room lim a.x fr where
  sn : a.z.S ≤ a.x.n
  wn : a.z.W ≤ a.x.n
  dn : a.z.dim ≤ a.x.n
  hn : a.z.H a.x.n ≤ a.x.n+1
  xy : a.x0 fr + a.x.n * a.z.dim ≤ a.y0 fr
  yx : a.y0 fr + a.x.n * a.z.dim ≤ a.base fr
  tail : a.work fr + (Nat.log 2 (a.x.n+a.x.U+1) + 2) ≤ lim.space
  cap : (4*(a.x.n+a.x.U) + 4*a.p + 16 : ℕ) ≤ lim.word

namespace Safe
variable {a fr} {lim : Limits}

theorem mk' (h : a.Valid) (r : Room lim a.x fr) : a.Safe fr lim := by
  obtain ⟨hd,hs,hw,_⟩ := h.fit.dims
  have hr := r.full
  unfold budget at hr
  refine ⟨h, r, hs, hw, hd, Nat.succ_le_succ (Nat.div_le_self ..), ?_, ?_, ?_, ?_⟩
  · unfold y0; gcongr
  · unfold base; gcongr
  · have := Nat.log_le_self 2 (a.x.n+a.x.U+1)
    unfold work slot base y0 x0
    rw [Nat.mul_succ (a.x.n+1),add_mul] at hr
    omega
  · have := r.space_le; have := h.hi; omega

variable (C : a.Safe fr lim)
include C

theorem emod : Emod.Pre lim a.p (a.x.n+a.x.U) (a.work fr) :=
  ⟨C.lo, C.space_le, by have := C.cap; omega, C.tail⟩

theorem slots : a.z.H a.x.n*a.z.S ≤ (a.x.n+1)*a.x.n := Nat.mul_le_mul C.hn C.sn

theorem limit {k} (hk : k < a.z.H a.x.n*a.z.S) :
    a.base fr ≤ a.slot fr k ∧ a.slot fr k + stride a.x.n ≤ a.work fr := by
  have := Nat.mul_add_le_mul (hk.trans_le C.slots) (le_refl (stride a.x.n))
  unfold work slot
  omega

theorem length (f) : (a.panel f).stop ≤ f + stride a.x.n := by
  have hb : (a.panel f).bands ≤ a.x.n+1 := Nat.succ_le_succ (Nat.div_le_self ..)
  have he : (a.panel f).w = V capacity (stage a.x.n) := by rw [← C.fit.1];rfl
  simp only [Panel.stop,Panel.tiles,Panel.right,he,add_assoc,← add_mul,stride]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  nlinarith

theorem ok {f} (hf : f + stride a.x.n ≤ a.work fr) : (a.panel f).Ok lim := by
  have he := C.space_le
  have hh := C.full
  have := C.tail
  refine ⟨fixed.big _,⟨he,by decide,?_⟩,(C.length f).trans (by omega)⟩
  unfold budget at hh
  change (V capacity a.z.k:ℤ)^2 * (1:ℕ)^2 * capacity ≤ _
  rw [C.fit.1]
  simpa using show (↑((V capacity (stage a.x.n))^2*capacity):ℤ) ≤ lim.word by omega
end Safe
end Grid
end ImprovedExponents.Batch
