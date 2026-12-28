module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Lemma41Pro

/-!
# WP-J, part 24: the leaves of the merge tree

The leaves are the pieces of the greedy cover, in shape `(start, 2^g, γ'_g)` (`leafShp`): they are
consecutive, start at `a`, have total length `b - a` and there are at least two of them when
`2^(λ-1) < b - a` (`leafShp_consec`, `leafShp_first`, `leafShp_sum`, `two_le_cover`).
`leaves_levelAt`: the records written by the cover loop, their level array and the whole host
form a level of nodes (`LevelAt`), from the grade table.
-/

namespace Chazelle.Core.L41

open Chazelle

@[expose] public section

variable {k lam b x a A h : ℕ}

/-- The shapes of the leaves. -/
noncomputable def leafShp (lam b a : ℕ) : List Shp :=
  (cover lam b a).map fun q => (q.2, 2 ^ q.1, gradeGran q.1)

theorem nd_map_of_lt {l : List (ℕ × ℕ)} {f : ℕ × ℕ → Shp} (hk : k < l.length) :
    nd (l.map f) k = f (l.getD k (0, 0)) := by
  grind [nd]

theorem cover_getD_zero (h : x < b) : ((cover lam b x).getD 0 (0, 0)).2 = x := by
  grind [cover]

theorem cover_getD_succ (x : ℕ) : ∀ k, k + 1 < (cover lam b x).length →
    ((cover lam b x).getD (k + 1) (0, 0)).2 =
      ((cover lam b x).getD k (0, 0)).2 + 2 ^ ((cover lam b x).getD k (0, 0)).1 := by
  induction x using cover_ind (b := b) with
  | h x ih =>
    intro k hk
    by_cases hx : x < b
    · rw [cover_of_lt hx] at hk ⊢
      rcases k with _ | k
      all_goals grind [cover]
    grind [cover]

theorem leafShp_length (lam b a : ℕ) : (leafShp lam b a).length = (cover lam b a).length := by
  simp [leafShp]

theorem leafShp_consec (lam b a : ℕ) : Consec (leafShp lam b a) := by
  grind [Consec, nd_map_of_lt, leafShp, cover_getD_succ]

theorem leafShp_first (h : a < b) : (nd (leafShp lam b a) 0).1 = a := by
  grind [cover_getD_zero, leafShp, nd]

theorem leafShp_sum (lam b a : ℕ) :
    ((leafShp lam b a).map fun x => x.2.1).sum = b - a := by
  rw [← cover_sum (lam := lam) a, leafShp, List.map_map]; rfl

/-- **At least two leaves.** -/
theorem two_le_cover (_hl : 1 ≤ lam) (h : 2 ^ (lam - 1) < b - a) :
    2 ≤ (cover lam b a).length := by
  by_contra hc
  have hsum := cover_sum (lam := lam) (b := b) a
  rw [auto cover_of_lt] at hsum hc
  simp only [List.length_cons] at hc
  have h0 : (cover lam b (a + 2 ^ nextG lam b a)).length = 0 := by omega
  rw [List.length_eq_zero_iff] at h0
  rw [h0] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (nextG_le lam b a)
  omega

/-- The leaves' granularities are at most `γ'_{λ-1}` and at least `1`. -/
theorem leafShp_gran : ∀ k, k < (leafShp lam b a).length →
    (nd (leafShp lam b a) k).2.2 ≤ gradeGran (lam - 1) ∧ 1 ≤ (nd (leafShp lam b a) k).2.2 := by
  intro k hk
  rw [leafShp_length] at hk
  unfold leafShp
  rw [nd_map_of_lt hk]
  refine ⟨gradeGran_mono (mem_cover (b := b) a ((cover lam b a).getD k (0, 0)) (by grind)).1, ?_⟩
  grind

/-- **The leaves form a level.** -/
theorem leaves_levelAt {O : OracleIface} {P : Polygon} {m0 m5 m6 m8 : ℕ → ℕ}
 (hR : Robust A m0 fun m' => GradeRaw O P m' h A) (hn : 2 ≤ P.n)
    (hlΛ : lam ≤ m0 h) (hl : 1 ≤ lam) (hbn : b + 1 ≤ P.n)
    (h5 : sameBelow A m5 m0) (hhost : HostAt m5 A (Host.whole P.n))
    (h6rec : ∀ k, k < (cover lam b a).length →
      RecAt m6 m5 (A + 7) A (m0 (h + 2)) ((cover lam b a).getD k (0, 0)) k)
    (h65 : sameBelow (A + 7) m6 m5)
    (h8ent : ∀ k, k < (cover lam b a).length →
      m8 (A + 7 + 6 * (cover lam b a).length + 2 * k) = A + 7 + 6 * k ∧
      m8 (A + 7 + 6 * (cover lam b a).length + 2 * k + 1) = m6 (A + 7 + 6 * k + 5))
    (h86 : sameBelow (A + 7 + 6 * (cover lam b a).length) m8 m6) :
    LevelAt P m8 (A + 7 + 8 * (cover lam b a).length) (A + 7 + 6 * (cover lam b a).length) A
      (leafShp lam b a) := by
  set j := (cover lam b a).length with hj
  have_hQn
  obtain ⟨-, -, h2, -, -, -, -, -, -, hent⟩ := auto tab_lt
  intro k hk
  rw [leafShp_length] at hk
  unfold leafShp
  rw [nd_map_of_lt hk]
  have hmem0 : (cover lam b a).getD k (0, 0) ∈ cover lam b a := by
    grind
  set q := (cover lam b a).getD k (0, 0) with hq
  have hmem := mem_cover a q hmem0
  obtain ⟨hg, hdvd, hax⟩ := hmem
  set g := q.1 with hgdef
  set x := q.2 with hxdef
  obtain ⟨i, hi⟩ := hdvd
  have hic : i < gradeCount P.n g := by
    unfold gradeCount
    have : i * 2 ^ g ≤ P.n - 2 := by
      grind
    have := (Nat.le_div_iff_mul_le (by positivity)).mpr this
    omega
  obtain ⟨H, C, N, hd, hwf, hCP, -, -, hCs, hCm, hN, hc, -⟩ := auto hR.holds.2.2.2 g i
  obtain ⟨hT, hO, -⟩ := auto hent g i
  have hCs' : C.s = x := by grind
  have hCm' : C.m = 2 ^ g := by
    rw [hCm]; apply min_eq_left; rw [mul_comm]; omega
  set R := m0 (m0 (h + 2) + g) with hRdef
  set B := m0 (R + 3 * i) with hBdef
  have hB5 := hwf.1
  obtain ⟨r0, rj, r5⟩ := h6rec k hk
  rw [← hq, show x / 2 ^ g = i by rw [hi, Nat.mul_div_cancel_left _ (by positivity)]] at rj r5
  have hwords : ∀ t, 1 ≤ t → t ≤ 4 → m8 (A + 7 + 6 * k + t) = m0 (B + t) := fun t t1 t4 => by
    rwd [h86, rj t t1 t4, h5 _ hT, show m5 (R + 3 * i) = B by grind, h5]
  refine ⟨C, hCs', hCm', ?_⟩
  rw [(h8ent k hk).1, show m8 (A + 7 + 6 * j + 2 * k + 1) = m0 (R + 3 * i + 1) by
      grind]
  obtain ⟨-, -, d1, d2, d3, d4⟩ := hd
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hCP, by grind, by omega, by omega, by omega, N,
    (hN.transport (by grind)).mono (by omega), hc⟩
  · rw [show m8 (A + 7 + 6 * k) = A by grind]
    exact auto hostAt_agree (A := A + 7) hhost rfl
  · rw [hCP]; have := auto poly_whole P.sheared; grind
  · grind
  · grind
  · grind
  · rw [auto hwords 4]; omega
