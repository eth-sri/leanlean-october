module
public import ImprovedExponents.Power.Growth

/-! Split both inputs into bands of width `a^k`. The layout is an array of
left band trees, an array of right band trees and a square array of caches. -/
@[expose] public section
namespace ImprovedExponents.Power
open Light ThreeSumApsp

structure Panel where
  s : Code
  c : ℕ
  k : ℕ
  n : ℕ
  base : ℕ

namespace Panel
variable (m : Panel)

def a := m.s.a^m.k
def b := m.s.d^m.k
def w := V m.c m.k
def bands := m.n/m.a+1
def right := m.base + m.bands*m.w
def tiles := m.right + m.bands*m.w
def stop := m.tiles + m.bands*m.bands*m.w
def target := m.s.t*m.k

def part (X : Data) (i : ℕ) : Data := fun j k =>
  if i*m.a+j < m.n then X (i*m.a+j) k else 0

def Input (X : Data) := ∀ i < m.n, ∀ j < m.b, |X i j| ≤ 1

def Pack (x : ℕ) (b : Bool) (X : Data) (i : ℕ) :=
  Packed m.s m.c b m.k (m.part X i) (x+i*m.w)

def Index (x : ℕ) (b : Bool) (X : Data) (μ : Memory) :=
  ∀ i < m.bands, m.Pack x b X i μ

def Tile (X Y : Data) (l : ℕ) := Ready m.s m.c m.k m.target
  (m.part X (l/m.bands)) (m.part Y (l%m.bands)) (m.tiles+l*m.w)

structure Both (X Y : Data) (μ : Memory) : Prop where
  x : m.Input X
  y : m.Input Y
  left : m.Index m.base false X μ
  right : m.Index m.right true Y μ

structure Done (X Y : Data) (μ : Memory) : Prop extends m.Both X Y μ where
  tile : ∀ l < m.bands*m.bands, m.Tile X Y l μ

structure Ok (lim : Limits) : Prop where
  big : Big m.s m.c
  size : Space lim m.c m.k 1
  stop : m.stop ≤ lim.space

variable {m} {lim : Limits} {X Y : Data} {μ ν : Memory} {p i j l : ℕ} {b : Bool}
  (h : m.Ok lim)

namespace Ok
include h

theorem small : 0 < m.a ∧ 0 < m.b ∧ 0 < m.w ∧ 0 < m.bands ∧ m.a ≤ m.w ∧ m.b ≤ m.w ∧
    m.a*m.b ≤ m.w ∧ m.k+1 ≤ m.w ∧ m.c ≤ m.w := by
  obtain ⟨_,hx,hy,hk,hh⟩ := h.big.fit m.k
  have hb : 0 < m.b := Nat.pow_pos h.big.dpos
  have ha : 0 < m.a := Nat.pow_pos h.big.apos
  exact ⟨ha,hb,lt_of_lt_of_le (Nat.succ_pos _) hk,Nat.succ_pos _, (Nat.le_mul_of_pos_right _ hb).trans hx,hy,hx,hk,hh⟩

theorem limits : m.base + m.bands*m.w = m.right ∧ m.right + m.bands*m.w = m.tiles ∧
    m.tiles + m.bands*m.bands*m.w ≤ lim.space ∧ m.n < m.bands*m.a ∧
    m.n+m.a ≤ m.tiles ∧ m.bands ≤ m.bands*m.w ∧ m.bands*m.bands ≤ m.bands*m.bands*m.w ∧
    m.w ≤ m.bands*m.w ∧ (lim.space:ℤ) ≤ lim.word := by
  have hs := h.small
  have hn : m.n < m.bands*m.a := (Nat.div_lt_iff_lt_mul hs.1).mp (Nat.lt_succ_self _)
  have hw : m.bands*m.a ≤ m.bands*m.w := by gcongr;omega
  have he := Nat.le_mul_of_pos_left m.w hs.2.2.2.1
  exact ⟨rfl,rfl,h.stop,hn,by unfold tiles right;omega, Nat.le_mul_of_pos_right _ hs.2.2.1,
    Nat.le_mul_of_pos_right _ hs.2.2.1,he,h.size.sp⟩

theorem target_le : m.target + m.s.m*m.k ≤ m.w := by
  have hb := h.big.size
  have he := (h.big.base).1
  rw [target,← Nat.add_mul]
  unfold w V;rw [pow_succ']
  gcongr
  · omega
  · exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left he _)

omit h in
theorem band_end (hi : i < m.bands) (p : ℕ) : p+i*m.w + m.w ≤ p+m.bands*m.w := by
  rw [add_assoc];gcongr;exact Nat.mul_add_le_mul hi le_rfl

theorem keepIndex (hx : m.Index p b X μ) (e : onBlock μ ν p (m.bands*m.w)) :
    m.Index p b X ν := fun i hi => h.big.keepPacked (hx i hi) fun t hl hr =>
  e _ (by omega) (hr.trans_le (band_end hi _))

theorem keepBoth (hr : m.Both X Y μ) (e : onBlock μ ν m.base (2*(m.bands*m.w))) : m.Both X Y ν := by
  have := h.limits
  exact ⟨hr.x,hr.y,h.keepIndex hr.left (fun i hl he => e i hl (by omega)),
    h.keepIndex hr.right (fun i hl he => e i (by omega) (by omega))⟩

theorem keepDone (hr : m.Done X Y μ) (e : ∀ i, m.base ≤ i → i < m.stop → ν i = μ i) :
    m.Done X Y ν := by
  have := h.limits
  unfold Panel.stop at e
  refine ⟨h.keepBoth hr.toBoth (fun i hl he => e i hl (by omega)),fun l hl =>
    h.big.keepReady (hr.tile l hl) fun i hi he => e i (by omega) ?_⟩
  have := Nat.mul_add_le_mul hl (le_refl m.w)
  change i < m.tiles+l*m.w+m.w at he
  omega

omit h in
theorem partBound (hx : m.Input X) (i : ℕ) : Bounded m.s m.k 1 (m.part X i) := by
  intro j _ k hk;rw [part];split
  · exact hx _ (by assumption) k hk
  simp

theorem view (hb : m.Both X Y μ) (hi : i < m.bands) (hj : j < m.bands) :
    View lim m.s m.c m.k 1 (m.base+i*m.w) (m.right+j*m.w) (m.tiles+(i*m.bands+j)*m.w)
      m.target (m.part X i) (m.part Y j) μ := by
  have := h.limits
  have := h.target_le
  have := Nat.mul_add_le_mul (Nat.mul_add_lt_mul hi hj) (le_refl m.w)
  exact ⟨h.big,h.size,by change _ + m.w ≤ _;omega,
    by rw [abs_of_nonneg (by positivity),← Nat.cast_mul];omega,
    (band_end hi _).trans (by omega),(band_end hj _).trans (by omega),
    partBound hb.x i,partBound hb.y j,hb.left i hi,hb.right j hj⟩
end Ok
end Panel
end ImprovedExponents.Power
