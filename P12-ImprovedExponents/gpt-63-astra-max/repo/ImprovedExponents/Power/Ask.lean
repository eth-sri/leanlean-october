module
public import ImprovedExponents.Power.Pre

@[expose] public section
namespace ImprovedExponents.Power.Panel
open Light Batch ThreeSumApsp

variable {m : Panel} {P : Program} {lim : Limits} {o d i j g l u v : ℕ} {μ : Memory} {X Y : Data}
  (code : Library P m.s m.c o) (h : m.Ok lim)
include code h

theorem locate (hg : g < m.bands) (hi : g*m.a+u < m.n) (hu : u < m.a) :
    Meets lim P Sub.bound d [(g*m.a+u:ℕ),m.a,1,m.a] μ (g*20+20) (Reads g μ) := by
  have := h.limits
  have := h.small
  unfold Reads
  simpa using bound_meets (k := g) (d := d) (μ := μ) (n := g*m.a+u) (b := 1) code.bound
    (fun i => (i+1)*m.a) m.a (by simp [add_mul])
    (fun i hi => le_trans (Nat.mul_le_mul_right _ hi) (Nat.le_add_right ..))
    (by rw [add_mul,one_mul];omega) (by omega) (by omega) (by rw [mul_one];omega)

omit code in
theorem decomp (hi : i < m.n) : ∃ g u, g < m.bands ∧ u < m.a ∧ i = g*m.a+u := by
  have : m.n < m.bands*m.a := by have := h.limits;omega
  exact ⟨_,_,Nat.div_lt_of_lt_mul' (hi.trans this),Nat.mod_lt i h.small.1,(Nat.div_add_mod' i _).symm⟩

set_option maxHeartbeats 500000 in
theorem ask (hd : d+2*m.k+1 ≤ lim.depth) (hr : m.Done X Y μ) (hi : i < m.n) (hj : j < m.n) :
    Meets lim P (o+12) d (m.args0 i j) μ m.askT (Reads (dot m.b X Y i j) μ) := by
  obtain ⟨g,u,hg,hu,rfl⟩ := decomp h hi
  obtain ⟨l,v,hl,hv,rfl⟩ := decomp h hj
  have hb := hr.tile _ (Nat.mul_add_lt_mul hg hl)
  simp [Tile,Nat.mul_add_div_of_lt hl,Nat.mod_eq_of_lt hl] at hb
  have hq := lookup_correct code.toReader m.k (d := d+1) (h.view hr.toBoth hg hl)
    (by rw [Int.toNat_natCast];exact hb) (by omega) hu hv
  have hd : dot (m.s.d^m.k) (m.part X g) (m.part Y l) u v = dot m.b X Y (g*m.a+u) (l*m.a+v) := by
    simp [dot,part,hi,hj,b]
  rw [hd,Int.toNat_natCast] at hq
  have := h.limits
  have := h.small
  have := h.big.size
  have := h.target_le
  have := h.slots hg hl
  have := Nat.mul_add_lt_mul hg hl
  have ht : (m.s.t:ℤ)*m.k = m.target := by simp [target]
  have ht' : ((g:ℤ)*m.bands+l)*m.w = ↑((g*m.bands+l)*m.w:ℕ) := by simp
  refine .of_body code.ask ?_
  unfold Main.ask askT overhead
  light_piece (widths code h (by omega) _ _) with _ rfl
  unfold args1
  light_call (locate code h hg hi hu) with _ _ ⟨rfl,rfl⟩
  light_call (locate code h hl hj hv) with _ _ ⟨rfl,rfl⟩
  have e : (m.s.a:ℤ)^m.k = ↑m.a := by simp [a]
  light_call hq using query,Args.cell,e,target with _ _ ⟨rfl,rfl⟩
  simp [Reads]
end ImprovedExponents.Power.Panel
