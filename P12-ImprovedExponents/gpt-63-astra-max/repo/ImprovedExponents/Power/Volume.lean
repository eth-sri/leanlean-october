module
public import ImprovedExponents.Power.Ask

/-! Charge encodings once per band, answers once per pair of bands, and allow
linear search through the bands in the query bound. -/
@[expose] public section
namespace ImprovedExponents.Power.Panel
open Light

structure Range (m : Panel) (N S q : ℕ) extends Fit m.s N S q where
  bot : N^m.k ≤ m.n
  top : m.n < N^(m.k+1)
  mod : S ≤ N

namespace Range
variable {m : Panel} {N S q : ℕ} (h : m.Range N S q)
include h

theorem volume : m.a ≤ m.n ∧ m.bands*m.a ≤ 2*m.n ∧ m.bands ≤ 2*m.n ∧
    m.bands ≤ 2*N*q^m.k ∧ S^m.k ≤ m.n ∧ 0 < m.n ∧ 0 < q^m.k := by
  have ha : m.a ≤ m.n := (Nat.pow_le_pow_left h.small _).trans h.bot
  have he : m.bands*m.a ≤ 2*m.n := by
    rw [bands,Nat.succ_mul];have := Nat.div_mul_le_self m.n m.a;omega
  have hb : 0 < m.a := Nat.pow_pos h.apos
  refine ⟨ha,he,(Nat.le_mul_of_pos_right _ hb).trans he,?_,
    (Nat.pow_le_pow_left h.mod _).trans h.bot,hb.trans_le ha,Nat.pow_pos h.qpos⟩
  apply le_of_mul_le_mul_right _ hb
  have hu := h.top.le.trans (show N^(m.k+1) ≤ N*(m.s.a*q)^m.k by
    rw [pow_succ'];gcongr;exact h.large)
  rw [mul_pow] at hu
  unfold a at *;linarith

theorem data_size : m.b*S^m.k ≤ m.n*q^m.k := by
  have hb : m.s.d*S ≤ N*q := by
    apply le_of_mul_le_mul_left _ h.apos
    have := (mul_le_mul_of_nonneg_right h.input (Nat.cast_nonneg S)).trans h.enc
    rw [mul_assoc,mul_assoc] at this
    exact_mod_cast this
  have := Nat.pow_le_pow_left hb m.k
  rw [mul_pow,mul_pow] at this
  exact this.trans (Nat.mul_le_mul_right _ h.bot)

theorem encoded : m.bands * encT m.s m.k * S^m.k ≤ (40+poly m.s m.k)*(2*m.n^2*q^m.k) := by
  have hn := h.volume.2.1
  have he := h.toFit.E_ge
  have hv : (m.bands:ℝ) * h.E^m.k * S^m.k ≤ 2*m.n^2*(q:ℝ)^m.k := by
    rw [mul_assoc,← mul_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.enc m.k) (Nat.cast_nonneg _)).trans ?_
    have ht := Nat.mul_le_mul_right (q^m.k) (Nat.mul_le_mul hn h.bot)
    rw [mul_pow,mul_pow]
    exact_mod_cast show m.bands*(m.s.a^m.k*N^m.k*q^m.k) ≤ 2*m.n^2*q^m.k by unfold a at ht;linarith
  have ht := h.enc_bound m.k
  have hh := le_mul_of_one_le_right (show (0:ℝ) ≤ 40 by norm_num) (one_le_pow₀ he (n := m.k))
  have hx : (encT m.s m.k:ℝ) ≤ (40+poly m.s m.k)*h.E^m.k := by linarith
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg m.bands))
    (pow_nonneg (Nat.cast_nonneg (α := ℝ) S) m.k)
  have hz := mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ 40+poly m.s m.k)
  exact_mod_cast show (m.bands:ℝ)*encT m.s m.k * S^m.k ≤ (40+poly m.s m.k)*(2*m.n^2*q^m.k) by linarith only [hw,hz]

theorem cached : m.bands*m.bands*dpT m.s m.k m.target*S^m.k ≤
    m.bands*m.bands*40*S^m.k+poly m.s m.k*(4*m.n^2*q^m.k) := by
  have hy : 0 < h.y := lt_of_lt_of_le zero_lt_one h.yb
  have hb : 0 ≤ h.B := (pow_nonneg hy.le _).trans h.cutoff
  have hs : (m.bands:ℝ)^2 * (h.B^m.k/h.y^m.target) * S^m.k ≤ 4*m.n^2*(q:ℝ)^m.k := by
    have hn : (m.bands:ℝ)*m.s.a^m.k ≤ 2*m.n := by exact_mod_cast h.volume.2.1
    rw [← mul_div_assoc,div_mul_eq_mul_div,mul_assoc,← mul_pow,target,pow_mul]
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h.tile m.k) (sq_nonneg _)) (by positivity)) ?_
    rw [mul_pow,mul_pow,← pow_mul,mul_comm 2,pow_mul]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn 2) (by positivity : (0:ℝ) ≤ q^m.k)]
  have hx := h.cache_bound m.k m.target
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (sq_nonneg (m.bands:ℝ)))
    (pow_nonneg (Nat.cast_nonneg (α := ℝ) S) m.k)
  have hz := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (poly m.s m.k))
  exact_mod_cast show (m.bands:ℝ)*m.bands*dpT m.s m.k m.target*S^m.k ≤
      m.bands*m.bands*40*(S:ℝ)^m.k+poly m.s m.k*(4*m.n^2*q^m.k) by linarith only [hw,hz]
end Range
end ImprovedExponents.Power.Panel
