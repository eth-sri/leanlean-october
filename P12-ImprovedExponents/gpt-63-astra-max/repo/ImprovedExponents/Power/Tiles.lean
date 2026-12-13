module
public import ImprovedExponents.Power.Bands

@[expose] public section
namespace ImprovedExponents.Power
open Light ThreeSumApsp Batch

namespace Table
numbered_from 0 K T W U P Q Z L I J G

def body (o : ℕ) := Stmt.for L (U *' U) (
  .call (o+6) [K,T,P +' I *' W,Q +' J *' W,Z +' L *' W] G ;; nextPair I J U)
end Table

namespace Panel
variable (m : Panel)

def table : List ℤ := [m.k,m.target,m.w,m.bands,m.base,m.right,m.tiles]
def tileT := m.bands*m.bands*(dpT m.s m.k m.target+100)+10

variable {m} {P : Program} {lim : Limits} {o d i j : ℕ} {μ : Memory} {X Y : Data}
  (h : m.Ok lim)
include h

theorem Ok.slots (hi : i < m.bands) (hj : j < m.bands) :
    m.base+i*m.w ≤ m.right ∧ m.right+j*m.w ≤ m.tiles ∧
    m.tiles+(i*m.bands+j)*m.w ≤ lim.space := by
  have := h.limits
  have := Ok.band_end hi m.base
  have := Ok.band_end hj m.right
  have := Nat.mul_add_le_mul (Nat.mul_add_lt_mul hi hj) (le_refl m.w)
  omega

set_option maxHeartbeats 500000 in
theorem tables (code : Cache P m.s m.c o) (e : P[o+10]? = some (Table.body o))
    (ha : m.Both X Y μ) (hd : d+2*m.k+2 ≤ lim.depth) :
    Meets lim P (o+10) d m.table μ m.tileT fun _ ν => m.Done X Y ν ∧
      SameOutside μ ν m.tiles (m.bands*m.bands*m.w) := by
  have := h.limits
  have hm := h.small.2.2.2.1
  refine .of_body e ?_
  refine Ends.for (fun l σ => ∃ v ν, σ = ⟨frame (m.table ++
      [(l:ℤ),(l/m.bands:ℕ),(l%m.bands:ℕ),v]),ν⟩ ∧ Row m.tiles m.w (m.Tile X Y) μ l ν)
    (m.bands*m.bands) (dpT m.s m.k m.target+80) ?_ ?_ ?_ ?_ (hT := by light_time [tileT])
  · refine ⟨0,μ,?_,Row.start⟩
    simp only [Nat.zero_div,Nat.zero_mod,Nat.cast_zero,update_frame_setLocal]
    congr 1
    exact (frame_append_zeros (m.table ++ [(0:ℤ)]) 3).symm
  · rintro l _ hl - ⟨v,ν,rfl,hr⟩
    have hi := Nat.div_lt_of_lt_mul' hl
    have hj := Nat.mod_lt l hm
    have he := h.slots hi hj
    have hv := h.view (h.keepBoth ha (fun i _ _ => hr.same i (by omega))) hi hj
    rw [Nat.div_add_mod'] at he hv
    have he' := show ((l:ℤ) / m.bands)*m.w = ↑(l/m.bands*m.w:ℕ) by simp
    have hj' := show ((l:ℤ) % m.bands)*m.w = ↑(l%m.bands*m.w:ℕ) by simp
    have t := cache code hv (d := d+1) (by omega)
    rw [Int.toNat_natCast] at t
    unfold table
    light_call t with y ν' ⟨hg,hν⟩
    refine Ends.nextPair (t := l) (n := m.bands) ?_ hm (by omega) (by omega) (by simp) (by simp) (by simp)
    exact ⟨by simp,y,ν',by simp [table,update_frame_setLocal],
      hr.push hν hg fun _ _ hc e => h.big.keepReady hc e⟩
  · rintro _ - ⟨_,_,rfl,hr⟩
    exact ⟨⟨h.keepBoth ha (fun i _ _ => hr.same i (by omega)),hr.done⟩,hr.same⟩
  · rintro _ _ _ _ ⟨_,_,rfl,_⟩;light_side [table]
end Panel
end ImprovedExponents.Power
