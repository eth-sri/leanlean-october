module
public import ImprovedExponents.Power.Volume

@[expose] public section
namespace ImprovedExponents.Power

def factor (s : Code) (N : ℕ) := 5000*(N+1)+8*tax s

namespace Panel.Range
variable {m : Panel} {N S q : ℕ} (h : m.Range N S q)
include h

theorem ask_le : m.askT ≤ factor m.s N*(m.k+1)^2*q^m.k := by
  have hx := h.xp
  have ht := h.get_bound m.k m.target
  rw [target,pow_mul,mul_pow,mul_div_cancel_right₀ _ (by positivity)] at ht
  have hg : getT m.s m.k m.target ≤ 40 + poly m.s m.k * q^m.k := by exact_mod_cast ht
  have ⟨_,_,_,hs,_,_,hp⟩ := h.volume
  have ha := Nat.le_mul_of_pos_right ((m.k+1)^2) hp
  unfold factor askT overhead
  unfold poly at hg
  ring_nf at hg ha hs ⊢;omega

theorem pre_le : m.preT * S^m.k ≤ factor m.s N*(m.k+1)^2*m.n^2*q^m.k := by
  obtain ⟨_,ha,hb,hc,hs,hn,hq⟩ := h.volume
  have hd := Nat.mul_le_mul ha h.data_size
  have he : m.bands*S^m.k ≤ 2*(m.n^2*q^m.k) := by
    have := Nat.mul_le_mul hb hs
    have := Nat.le_mul_of_pos_right (m.n^2) hq
    ring_nf at *;omega
  have hf := Nat.mul_le_mul hc (Nat.mul_le_mul hb hs)
  have hg : S^m.k ≤ m.n^2*q^m.k := hs.trans ((Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_right _ hq))
  have hx := h.encoded
  have hy := h.cached
  have hi := Nat.mul_le_mul_left (m.k+1) hg
  unfold preT overhead bandT tabTime tileT factor
  unfold poly at hx hy
  ring_nf at hx hy hi hf he hd hg ⊢;omega
end Panel.Range
end ImprovedExponents.Power
