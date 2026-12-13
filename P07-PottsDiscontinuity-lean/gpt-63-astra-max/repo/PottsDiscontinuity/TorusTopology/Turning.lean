module

public import PottsDiscontinuity.TorusTopology.LoopMidpoints

@[expose] public section

namespace PottsDiscontinuity.TorusTopology

open Finset SimpleGraph FK Torus SixVertex TorusLoops
open scoped Classical

/-- The principal signed change of cardinal direction, in quarter turns;
for the antipodal case the principal value is +2. -/
def latticeQuarterTurn (p r : Port) : ℤ :=
  if r = p then 0 else if r = ccwPort p then 1 else if r = cwPort p then -1 else 2

/-! ## A discrete chord proof of the turning theorem

Follow the chord between two vertices of the path, counting crossings of the cut
between south and east. `H` records motion of the tip and `V` motion of the base.
The crossing count around a parameter square vanishes for disjoint edges. -/

private abbrev Pt := ℤ × ℤ

private def side (a x : Pt) : ℤ := if a.1 < x.1 then 1 else 0
private def H (a x y : Pt) := if x.2 < a.2 then side a y - side a x else 0
private def V (x a b : Pt) := if x.2 < a.2 then side b x - side a x else 0
private def corner (a b c : Pt) := H a b c + V c a b

private def dir (a b : Pt) : Port :=
  if a.1 < b.1 then .east else if a.2 < b.2 then .north else if b.1 < a.1 then .west else .south

private def angle : Port → ℤ
  | .east => 0 | .north => 1 | .west => 2 | .south => 3

private theorem cell {a b x y : Pt}
    (h : FK.squareLattice.Adj a b) (k : FK.squareLattice.Adj x y)
    (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) :
    V y a b - V x a b = H b x y - H a x y := by
  rw [FK.squareLattice_adj_iff] at h k
  simp [Ne, Prod.ext_iff] at hax hay hbx hby
  grind [V, H, side]

private theorem diag {a b c : Pt} (h : FK.squareLattice.Adj a b)
    (k : FK.squareLattice.Adj b c) (hne : a ≠ c) :
    latticeQuarterTurn (dir a b) (dir b c) =
      angle (dir b c) - angle (dir a b) + 4 * corner a b c := by
  rw [FK.squareLattice_adj_iff] at h k
  simp [Ne, Prod.ext_iff] at hne
  unfold dir
  split_ifs <;> first | omega | (simp [latticeQuarterTurn, angle, cwPort, ccwPort]; grind [corner, H, V, side])

private theorem Vend {x y : Pt} (h : FK.squareLattice.Adj x y) : V y x y = 0 := by
  rw [FK.squareLattice_adj_iff] at h
  grind [V, side]

-- Sum the cell identity over the triangle of pairs of vertices of a path.
private theorem triangle (p : ℕ → Pt) (n : ℕ)
    (had : ∀ i ≤ n, FK.squareLattice.Adj (p i) (p (i+1)))
    (hne : ∀ i j, i < j → j ≤ n+1 → p i ≠ p j) :
    ∑ i ∈ range n, corner (p i) (p (i+1)) (p (i+2)) =
      (∑ i ∈ range (n+1), H (p 0) (p i) (p (i+1))) +
      ∑ i ∈ range (n+1), V (p (n+1)) (p i) (p (i+1)) := by
  induction n with
  | zero => simp [H, Vend (had 0 le_rfl)]
  | succ n ih =>
    specialize ih (fun i h => had i (by omega)) (fun i j h h' => hne i j h (by omega))
    let f i := H (p i) (p (n+1)) (p (n+2))
    have e : ∑ i ∈ range n, (V (p (n+2)) (p i) (p (i+1)) -
        V (p (n+1)) (p i) (p (i+1))) = f n - f 0 := by
      rw [← sum_range_sub]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      exact cell (had i (by omega)) (had _ le_rfl)
        (hne _ _ (by omega) (by omega)) (hne _ _ (by omega) (by omega))
        (hne _ _ (by omega) (by omega)) (hne _ _ (by omega) (by omega))
    rw [sum_sub_distrib] at e
    dsimp [f] at e
    simp [sum_range_succ, Vend (had _ le_rfl), Vend (had n (by omega)), corner] at ih ⊢
    linarith

private def height (x : Pt) : ℤ := x.1 + 2*x.2

-- Take the first vertex u to have least height. Then its two neighbours are
-- east and north, and none of the other vertices can meet the cut below u.
private theorem boundary {u a b x : Pt} (ha : FK.squareLattice.Adj u a)
    (hb : FK.squareLattice.Adj b u) (he : a ≠ b)
    (ma : height u ≤ height a) (mb : height u ≤ height b) (mx : height u ≤ height x) :
    corner u a x = 0 ∧ side a u = 0 ∧
    (H a b u + corner b u a = 1 ∨ H a b u + corner b u a = -1) := by
  rw [FK.squareLattice_adj_iff] at ha hb
  simp [Ne, Prod.ext_iff] at he
  grind [height, corner, H, V, side]

private theorem minH {u a x y : Pt} (ha : FK.squareLattice.Adj u a)
    (h : FK.squareLattice.Adj x y) (hx : x ≠ u) (hy : y ≠ u)
    (ma : height u ≤ height a) (mx : height u ≤ height x) (my : height u ≤ height y) :
    H a x y = 0 := by
  rw [FK.squareLattice_adj_iff] at ha h
  simp [Ne, Prod.ext_iff] at hx hy
  grind [height, H, side]

private theorem minV {u x y : Pt} (h : FK.squareLattice.Adj x y)
    (mx : height u ≤ height x) (my : height u ≤ height y) :
    V u x y = side y u - side x u := by
  rw [FK.squareLattice_adj_iff] at h
  grind [height, V, side]

private theorem count (p : ℕ → Pt) (n : ℕ) (hn : 0 < n)
    (had : ∀ i ≤ n, FK.squareLattice.Adj (p i) (p (i+1)))
    (hne : ∀ i j, i < j → j ≤ n+1 → p i ≠ p j)
    (h : FK.squareLattice.Adj (p (n+1)) (p 0))
    (hm : ∀ i, height (p (n+1)) ≤ height (p i)) :
    let c := corner (p (n+1)) (p 0) (p 1) +
      (∑ i ∈ range n, corner (p i) (p (i+1)) (p (i+2))) + corner (p n) (p (n+1)) (p 0)
    c = 1 ∨ c = -1 := by
  obtain ⟨h0,h1,h2⟩ := boundary h (had n le_rfl) (hne _ _ hn (by omega)) (hm _) (hm _) (hm 1)
  have hu : ∑ i ∈ range n, H (p 0) (p i) (p (i+1)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    exact minH h (had _ hi.le) (hne _ _ (by omega) le_rfl) (hne _ _ (by omega) le_rfl)
      (hm _) (hm _) (hm _)
  have hv : ∑ i ∈ range (n+1), V (p (n+1)) (p i) (p (i+1)) = 0 := by
    rw [sum_congr rfl
      (fun i hi => minV (had i (by rw [mem_range] at hi; omega)) (hm _) (hm _)),
      sum_range_sub (fun i => side (p i) (p (n+1))), h1]
    simp [side]
  simpa [triangle p n had hne, h0, hv, sum_range_succ, hu] using h2

lemma periodic_translation_decompose (f : ℕ → ℤ × ℤ) (L : ℕ) (D : ℤ × ℤ)
    (h : ∀ n, f (n+L) = f n+D) (n : ℕ) :
    f n = f (n%L) + (n/L) • D := by
  have hh (a k : ℕ) : f (a+k*L) = f a + k • D := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,h,ih,add_nsmul]
      simp [one_nsmul]
      abel
  conv_lhs => rw [← Nat.mod_add_div n L]
  rw [Nat.mul_comm,hh]

lemma sum_periodic_shift (t : ℕ → ℤ) (L : ℕ) (ht : ∀ n, t (n+L)=t n) (n : ℕ) :
    ∑ k ∈ range L, t (n+k) = ∑ k ∈ range L, t k := by
  have h₁ := Finset.sum_range_add t n L
  have h₂ := Finset.sum_range_add t L n
  have hh : ∑ k ∈ range n, t (L+k) = ∑ k ∈ range n, t k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.add_comm,ht]
  rw [hh,Nat.add_comm] at h₂
  omega

private def cut (p : ℕ → Pt) (i : ℕ) := corner (p i) (p (i+1)) (p (i+2))

private theorem turnSum (p : ℕ → Pt) (L : ℕ) (D : Pt)
    (had : ∀ i, FK.squareLattice.Adj (p i) (p (i+1))) (hper : ∀ i, p (i+L) = p i + D)
    (hne : ∀ i, p i ≠ p (i+2)) :
    ∑ i ∈ range L, latticeQuarterTurn (dir (p i) (p (i+1))) (dir (p (i+1)) (p (i+2))) =
      4 * ∑ i ∈ range L, cut p i := by
  let f i := angle (dir (p i) (p (i+1)))
  have ht : f L = f 0 := by
    have h := hper 0
    rw [zero_add] at h
    simp [f, h, show L+1 = 1+L by omega, hper, dir, Prod.fst_add, Prod.snd_add,
      add_lt_add_iff_right]
  simp_rw [fun i => diag (had i) (had (i+1)) (hne i)]
  rw [sum_add_distrib, sum_range_sub f, ht, sub_self, zero_add, mul_sum]
  rfl

private lemma shorter {p : ℕ → Pt} {L : ℕ} (hi : ∀ i j, p i = p j → i%L = j%L)
    {i j : ℕ} (h : i < j) (hl : j < i+L) : p i ≠ p j := by
  intro he
  have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h.le).mp (hi i j he))
  omega

private theorem closed (p : ℕ → Pt) (L : ℕ) (hL : 3 ≤ L)
    (had : ∀ i, FK.squareLattice.Adj (p i) (p (i+1))) (hper : ∀ i, p (i+L) = p i)
    (hi : ∀ i j, p i = p j → i%L = j%L) :
    ∑ i ∈ range L, cut p i = 1 ∨ ∑ i ∈ range L, cut p i = -1 := by
  obtain ⟨n,hn,rfl⟩ : ∃ n > 0, L = n+2 := ⟨L-2, by omega, by omega⟩
  obtain ⟨k,hk,hm⟩ := exists_min_image (range (n+2)) (height ∘ p) (by simp)
  let f i := p (k+i)
  have h (i) : f (i+(n+2)) = f i := by unfold f; rw [← add_assoc, hper]
  have h0 : f (n+2) = f 0 := by simpa using h 0
  have h1 : f (n+3) = f 1 := by simpa [show 1+(n+2) = n+3 by omega] using h 1
  have hs : ∑ i ∈ range (n+2), cut f i = ∑ i ∈ range (n+2), cut p i := by
    apply sum_periodic_shift (cut p) (n+2) _ k
    intro i
    simp [cut, show i+(n+2)+1=i+1+(n+2) by omega, show i+(n+2)+2=i+2+(n+2) by omega, hper]
  have m (i) : height (f 0) ≤ height (f i) := by
    have e := periodic_translation_decompose p (n+2) 0 (by simp [hper]) (k+i)
    simpa [f, show p ((k+i)%(n+2)) = p (k+i) by simpa using e.symm] using
      hm ((k+i)%(n+2)) (mem_range.mpr (Nat.mod_lt _ (by omega)))
  have hd (i) : FK.squareLattice.Adj (f i) (f (i+1)) := had _
  have hh := count (fun i => f (i+1)) n hn (fun i _ => hd _)
    (fun i j a b => shorter hi (by omega) (by omega))
    (by rw [h0]; exact hd _)
    (fun i => by rw [h0]; exact m _)
  rw [← hs, sum_range_succ', sum_range_succ]
  dsimp [cut] at hh ⊢
  simp [h0, h1, zero_add] at hh ⊢
  simpa [add_assoc, add_left_comm, add_comm] using hh

-- On an injective periodic lift we slide the chord from length one to a
-- full period. Its endpoints then differ by a fixed vector; that chord
-- contributes zero at every step.
private theorem sliding (p : ℕ → Pt) (L : ℕ) (D : Pt) (hL : 0 < L)
    (had : ∀ i, FK.squareLattice.Adj (p i) (p (i+1))) (hper : ∀ i, p (i+L) = p i + D)
    (hi : Function.Injective p) : ∑ i ∈ range L, cut p i = 0 := by
  let g k i := H (p i) (p (i+k)) (p (i+k+1))
  let c k i := g k i + V (p (i+k+1)) (p i) (p (i+1))
  have he (k : ℕ) (hk : 0 < k) :
      ∑ i ∈ range L, c k i = ∑ i ∈ range L, cut p i := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have e (i) : c (k+1) i - c k i = g k (i+1) - g k i := by
        have h := cell (had i) (had (i+k+1))
          (hi.ne (by omega)) (hi.ne (by omega)) (hi.ne (by omega)) (hi.ne (by omega))
        simp [c, g, show i+1+k=i+k+1 by omega, show i+(k+1)=i+k+1 by omega]
        omega
      have h : g k L = g k 0 := by
        have h0 := hper 0
        rw [zero_add] at h0
        simp [g, zero_add, h0, show k+L+1 = k+1+L by omega, show L+k=k+L by omega,
          hper, H, side, Prod.fst_add, Prod.snd_add, add_lt_add_iff_right]
      have z := sum_congr (rfl : range L = range L) (fun i _ => e i)
      rw [sum_sub_distrib, sum_range_sub, h, sub_self, ih] at z
      exact sub_eq_zero.mp z
  rw [← he L hL]
  apply sum_eq_zero
  intro i hi
  have h := had i
  rw [FK.squareLattice_adj_iff] at h
  simp [c, g, show i+L+1 = i+1+L by omega, hper, H, V, side, Prod.fst_add, Prod.snd_add]
  grind

private theorem classification (p : ℕ → Pt) (L : ℕ) (D : Pt) (r : ℤ) (hL : 0 < L)
    (had : ∀ i, FK.squareLattice.Adj (p i) (p (i+1))) (hper : ∀ i, p (i+L) = p i + D)
    (hi : ∀ i j, p i = p j → i%L = j%L)
    (hr : ∑ i ∈ range L, latticeQuarterTurn (dir (p i) (p (i+1))) (dir (p (i+1)) (p (i+2))) = 4*r) :
    (D ≠ 0 → r = 0) ∧ (D = 0 → 3 ≤ L → r = 1 ∨ r = -1) := by
  constructor
  · intro hd
    have hinj : Function.Injective p := by
      intro x y he
      have hm := hi x y he
      rw [periodic_translation_decompose _ L D hper x, periodic_translation_decompose _ L D hper y,
        hm] at he
      have he' : ((x/L : ℕ) : ℤ) • D = (y/L) • D := by
        simpa only [natCast_zsmul] using add_left_cancel he
      have hv := (smul_left_inj hd).mp he'
      have hx := Nat.mod_add_div x L
      rw [hm, Int.ofNat_inj.mp hv] at hx
      exact hx.symm.trans (Nat.mod_add_div y L)
    rw [turnSum p L D had hper (fun i => hinj.ne (by omega)), sliding p L D hL had hper hinj] at hr
    omega
  · intro hd h3
    rw [turnSum p L D had hper (fun i => shorter hi (by omega) (by omega))] at hr
    have := closed p L h3 had (by simpa [hd] using hper) hi
    omega

noncomputable section

variable {N M : ℕ}

/-! The actual midpoint lift is periodic up to its geometric deck displacement.
Nonzero winding gives a nonzero deck displacement. -/

lemma loopOrbit_add_period (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) (n : ℕ) :
    (directedStep ω s h)^[n + loopPeriod ω s h d] d =
      (directedStep ω s h)^[n] d :=
  Function.iterate_add_minimalPeriod_eq

/-- The two integer seam displacements of the chosen loop. -/
def loopDeckDisplacement (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) (i : Fin N) (j : Fin M) : ℤ × ℤ :=
  (N * loopSum ω s h (horizontalCross i) (directedLoopOf ω s h d),
   M * loopVertical ω s h j (directedLoopOf ω s h d))

/-- The original-coordinate lift repeats with exactly its homological translation. -/
theorem loopLiftPosition_add_period (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) (i : Fin N) (j : Fin M) (n : ℕ) :
    loopLiftPosition ω s h d (n + loopPeriod ω s h d) =
      loopLiftPosition ω s h d n + loopDeckDisplacement ω s h d i j := by
  have hsum (f : Dart N M → ℤ) :
      ∑ k ∈ range (n + loopPeriod ω s h d), f ((directedStep ω s h)^[k] d).val =
      (∑ k ∈ range (loopPeriod ω s h d), f ((directedStep ω s h)^[k] d).val) +
      ∑ k ∈ range n, f ((directedStep ω s h)^[k] d).val := by
    rw [Nat.add_comm,Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.add_comm,loopOrbit_add_period]
  have hx := loop_horizontal_displacement ω s h i (directedLoopOf ω s h d)
  have hy := loop_vertical_displacement ω s h j (directedLoopOf ω s h d)
  rw [loopSum_eq_sum_period] at hx hy
  ext <;> simp only [loopLiftPosition,hsum,loopDeckDisplacement,Prod.fst_add,Prod.snd_add]
  · omega
  · omega

lemma rotatedMidpoint_translate (z v : ℤ × ℤ) (p : Port) :
    rotatedMidpoint (z+v) p = rotatedMidpoint z p + (v.1+v.2,v.2-v.1) := by
  cases p <;> ext <;> simp [rotatedMidpoint] <;> ring

/-- The square-lattice midpoint polygon is periodic with the corresponding
rotated deck displacement, on the same actual ordered orbit. -/
theorem loopMidpointPosition_add_period (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) (i : Fin N) (j : Fin M) (n : ℕ) :
    loopMidpointPosition ω s h d (n + loopPeriod ω s h d) =
      loopMidpointPosition ω s h d n +
        ((loopDeckDisplacement ω s h d i j).1 + (loopDeckDisplacement ω s h d i j).2,
         (loopDeckDisplacement ω s h d i j).2 - (loopDeckDisplacement ω s h d i j).1) := by
  simp [loopMidpointPosition,loopOrbit_add_period,
    loopLiftPosition_add_period ω s h d i j,rotatedMidpoint_translate]

/-- Nonzero winding is precisely nonzero translation of the midpoint lift. -/
theorem rotated_loopDeckDisplacement_ne_zero_iff
    (ω : ArrowConfig N M) (s : Smoothing N M) (h : CompatibleConfig ω s)
    (d : DirectedDart ω) (i : Fin N) (j : Fin M) :
    ((loopDeckDisplacement ω s h d i j).1 + (loopDeckDisplacement ω s h d i j).2,
     (loopDeckDisplacement ω s h d i j).2 - (loopDeckDisplacement ω s h d i j).1) ≠ (0,0) ↔
      loopVertical ω s h j (directedLoopOf ω s h d) ≠ 0 ∨
      loopSum ω s h (horizontalCross i) (directedLoopOf ω s h d) ≠ 0 := by
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast (Fin.pos j).ne'
  have hrot (a b : ℤ) : (a+b,b-a) = (0,0) ↔ a=0 ∧ b=0 := by
    simp [Prod.mk.injEq]
    omega
  simp only [ne_eq,hrot]
  simp only [loopDeckDisplacement,mul_eq_zero,hN0,hM0,false_or,not_and_or]
  exact or_comm
lemma squareLattice_adj_portVector (z : ℤ × ℤ) (p : Port) :
    squareLattice.Adj z (z + portVector p) := by
  rw [squareLattice_adj_iff]
  cases p <;> simp [portVector]

lemma loopMidpointPosition_adj (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) (n : ℕ) :
    squareLattice.Adj (loopMidpointPosition ω s h d n)
      (loopMidpointPosition ω s h d (n+1)) := by
  obtain ⟨p,hp⟩ := loopMidpointPosition_step ω s h d n
  rw [hp]
  exact squareLattice_adj_portVector _ _

private lemma lift_ne_start_one (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) :
    loopLiftPosition ω s h d 1 ≠ loopLiftPosition ω s h d 0 := by
  rw [show 1 = 0+1 from rfl,loopLiftPosition_succ]
  rcases d with ⟨⟨⟨i,j⟩,p⟩,hd⟩
  cases p <;> simp [horizontalIncrement,verticalIncrement,Prod.ext_iff]

private lemma lift_ne_start_two (ω : ArrowConfig N M) (s : Smoothing N M)
    (h : CompatibleConfig ω s) (d : DirectedDart ω) :
    loopLiftPosition ω s h d 2 ≠ loopLiftPosition ω s h d 0 := by
  rw [show 2 = (0+1)+1 from rfl,loopLiftPosition_succ,loopLiftPosition_succ]
  simp [Function.iterate_zero_apply,Function.iterate_one,directedStep_val]
  rcases d with ⟨⟨⟨i,j⟩,p⟩,hd⟩
  cases p <;>
    simp only [stepPerm_apply,strandReverse,edgeReverse,horizontalIncrement,verticalIncrement]
  all_goals
    cases hb : s _ <;>
      simp [pairedPort,Prod.ext_iff]

lemma three_le_loopPeriod_of_zero_winding
    (ω : ArrowConfig N M) (s : Smoothing N M) (h : CompatibleConfig ω s)
    (d : DirectedDart ω) (i : Fin N) (j : Fin M)
    (hv : loopVertical ω s h j (directedLoopOf ω s h d) = 0)
    (hh : loopSum ω s h (horizontalCross i) (directedLoopOf ω s h d) = 0) :
    3 ≤ loopPeriod ω s h d := by
  have hp := loopPeriod_pos ω s h d
  have hz := (loopLiftPosition_period_eq_start_iff ω s h d i j).mpr ⟨hv,hh⟩
  by_contra hn
  have he : loopPeriod ω s h d = 1 ∨ loopPeriod ω s h d = 2 := by omega
  rcases he with he | he <;> rw [he] at hz
  · exact (lift_ne_start_one ω s h d) hz
  · exact (lift_ne_start_two ω s h d) hz

private lemma midpointTurn_table (p : Port) (b c : Bool) :
    2 * latticeQuarterTurn (midpointStepPort b p)
        (midpointStepPort c (pairedPort b (oppositePort p))) =
      strandTurn b (pairedPort b (oppositePort p)) +
        strandTurn c (pairedPort c (oppositePort (pairedPort b (oppositePort p)))) := by
  cases p <;> cases b <;> cases c <;> decide

/-- Direction of the actual unit lattice edge from this midpoint to the next. -/
def midpointDirection (s : Smoothing N M) (d : Dart N M) : Port :=
  midpointStepPort (s (stepPerm s d).1) d.2

/-- The actual signed turn at the next midpoint of the lifted polygon. -/
def midpointQuarterTurn (s : Smoothing N M) (d : Dart N M) : ℤ :=
  latticeQuarterTurn (midpointDirection s d) (midpointDirection s (stepPerm s d))

lemma stepPerm_port (s : Smoothing N M) (d : Dart N M) :
    (stepPerm s d).2 = pairedPort (s (stepPerm s d).1) (oppositePort d.2) := by
  rcases d with ⟨v,p⟩
  cases p <;> rfl

/-- The direction used in the turn formula is the geometric direction of the
actual lifted midpoint edge. -/
theorem loopMidpointPosition_succ_direction
    (ω : ArrowConfig N M) (s : Smoothing N M) (h : CompatibleConfig ω s)
    (d : DirectedDart ω) (n : ℕ) :
    loopMidpointPosition ω s h d (n+1) = loopMidpointPosition ω s h d n +
      portVector (midpointDirection s ((directedStep ω s h)^[n] d).val) := by
  let e := (directedStep ω s h)^[n] d
  unfold loopMidpointPosition
  rw [loopLiftPosition_succ]
  have hv : (horizontalIncrement e.val,verticalIncrement e.val) = portVector e.val.2 := by
    rcases e with ⟨⟨v,p⟩,he⟩
    cases p <;> rfl
  rw [hv, Function.iterate_succ_apply',directedStep_val,
    stepPerm_port]
  exact rotatedMidpoint_step _ _ _

/-- Midpoint turning is the average of the two adjacent original strand turns. -/
lemma two_mul_midpointQuarterTurn (s : Smoothing N M) (d : Dart N M) :
    2 * midpointQuarterTurn s d =
      strandTurn (s (stepPerm s d).1) (stepPerm s d).2 +
      strandTurn (s (stepPerm s (stepPerm s d)).1) (stepPerm s (stepPerm s d)).2 := by
  unfold midpointQuarterTurn midpointDirection
  rw [stepPerm_port s (stepPerm s d),stepPerm_port]
  exact midpointTurn_table d.2 (s (stepPerm s d).1) _

/-- Summing the transported turns over the genuine cycle gives the exact
quarter-turn sum `Torus.loopTurn`, including its sign. -/
theorem loopSum_midpointQuarterTurn_eq_loopTurn
    (ω : ArrowConfig N M) (s : Smoothing N M) (h : CompatibleConfig ω s)
    (q : DirectedLoop ω s h) :
    loopSum ω s h (midpointQuarterTurn s) q = loopTurn ω s h q := by
  have he : 2 * loopSum ω s h (midpointQuarterTurn s) q =
      loopSum ω s h (fun d => strandTurn (s (stepPerm s d).1) (stepPerm s d).2) q +
      loopSum ω s h (fun d => strandTurn (s (stepPerm s (stepPerm s d)).1)
        (stepPerm s (stepPerm s d)).2) q := by
    unfold loopSum
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun d _ => two_mul_midpointQuarterTurn s d.val)
  rw [loopSum_step ω s h
    (fun d => strandTurn (s (stepPerm s d).1) (stepPerm s d).2) q,loopSum_step ω s h (fun d => strandTurn (s d.1) d.2) q] at he
  change _ = loopTurn ω s h q + loopTurn ω s h q at he
  omega

/-- The ordered polygon's total turn is exactly four times the requested
rotation number on the original quotient carrier. -/
theorem sum_period_midpointQuarterTurn_eq_four_mul_rotationNumber
    (ω : ArrowConfig N M) (s : Smoothing N M) (h : CompatibleConfig ω s)
    (d : DirectedDart ω) :
    ∑ k ∈ range (loopPeriod ω s h d), midpointQuarterTurn s
      ((directedStep ω s h)^[k] d).val =
      4 * loopRotationNumber ω s h (directedLoopOf ω s h d) := by
  rw [← loopSum_eq_sum_period,loopSum_midpointQuarterTurn_eq_loopTurn]
  exact loopTurn_eq_four_mul_rotationNumber ω s h _

/-- Equality of geometric midpoints identifies both the original lifted vertex
and its oriented port. The reverse-oriented edge is excluded by the arrow field. -/
lemma loopMidpointPosition_eq_implies_lift_port_eq
    (ω : ArrowConfig N M) (s : Smoothing N M) (h : CompatibleConfig ω s)
    (d : DirectedDart ω) (a b : ℕ)
    (he : loopMidpointPosition ω s h d a = loopMidpointPosition ω s h d b) :
    loopLiftPosition ω s h d a = loopLiftPosition ω s h d b ∧
      ((directedStep ω s h)^[a] d).val.2 = ((directedStep ω s h)^[b] d).val.2 := by
  rcases (rotatedMidpoint_eq_iff _ _ _ _).mp he with hh | ⟨hz,hp⟩
  · exact hh
  · let e := (directedStep ω s h)^[a] d
    let f := (directedStep ω s h)^[b] d
    have hpz := loopLiftPosition_projection ω s h d a
    have hinc : (horizontalIncrement e.val,verticalIncrement e.val) = portVector e.val.2 := by
      rcases e with ⟨⟨v,p⟩,he⟩
      cases p <;> rfl
    have heq : f.val = edgeReverse e.val := by
      apply Prod.ext (by
        rw [← loopLiftPosition_projection,hz,← hinc]
        exact loopLiftPosition_step_projection (Fin.pos d.val.1.1) (Fin.pos d.val.1.2)
          s e.val (loopLiftPosition ω s h d a) (congrArg Prod.fst hpz) (congrArg Prod.snd hpz))
      change f.val.2 = oppositePort e.val.2 at hp
      rw [hp]
      rcases e with ⟨⟨v,p⟩,he⟩
      cases p <;> rfl
    have hout := f.property
    rw [heq,dartOut_edgeReverse,e.property] at hout
    cases hout

/-- The rotation number of a smoothed directed torus loop distinguishes
its two possible lifting behaviours. -/
theorem turning (ω : ArrowConfig N M) (s : Smoothing N M) (h : CompatibleConfig ω s)
    (i : Fin N) (j : Fin M) (q : DirectedLoop ω s h) :
    ((loopVertical ω s h j q ≠ 0 ∨ loopSum ω s h (horizontalCross i) q ≠ 0) →
      loopRotationNumber ω s h q = 0) ∧
    (loopVertical ω s h j q = 0 → loopSum ω s h (horizontalCross i) q = 0 →
      loopRotationNumber ω s h q = 1 ∨ loopRotationNumber ω s h q = -1) := by
  obtain ⟨d,rfl⟩ := Quotient.exists_rep q
  let p := loopMidpointPosition ω s h d
  let L := loopPeriod ω s h d
  have hL := loopPeriod_pos ω s h d
  have hi (a b : ℕ) (he : p a = p b) : a%L = b%L := by
    obtain ⟨hz,hp⟩ := loopMidpointPosition_eq_implies_lift_port_eq ω s h d a b he
    apply (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (Nat.mod_lt a hL) (Nat.mod_lt b hL)).mp
    rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_mod_minimalPeriod_eq]
    apply Subtype.ext
    apply Prod.ext _ hp
    rw [← loopLiftPosition_projection, ← loopLiftPosition_projection, hz]
  have hdir (k) : dir (p k) (p (k+1)) =
      midpointDirection s ((directedStep ω s h)^[k] d).val := by
    unfold p
    rw [loopMidpointPosition_succ_direction]
    cases midpointDirection s _ <;> simp [dir, portVector]
  have hr : ∑ k ∈ range L, latticeQuarterTurn (dir (p k) (p (k+1))) (dir (p (k+1)) (p (k+2))) =
      4 * loopRotationNumber ω s h (directedLoopOf ω s h d) := by
    rw [← sum_period_midpointQuarterTurn_eq_four_mul_rotationNumber]
    refine sum_congr rfl fun k _ => ?_
    rw [hdir, hdir, Function.iterate_succ_apply', directedStep_val]
    rfl
  obtain ⟨hw,hc⟩ := classification p L _ _ hL (loopMidpointPosition_adj ω s h d)
    (loopMidpointPosition_add_period ω s h d i j) hi hr
  have e := rotated_loopDeckDisplacement_ne_zero_iff ω s h d i j
  refine ⟨fun h => hw (e.mpr h), fun hv hh => hc ?_ (three_le_loopPeriod_of_zero_winding ω s h d i j hv hh)⟩
  exact not_ne_iff.mp fun hn => (e.mp hn).elim (· hv) (· hh)

end

end PottsDiscontinuity.TorusTopology
