module

public import Mathlib
public import PottsDiscontinuity.Bethe.DiscreteCore
public import PottsDiscontinuity.Bethe.KMap
public import PottsDiscontinuity.Bethe.Prop21Positivity

@[expose] public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology BigOperators

namespace PottsDiscontinuity.Bethe

-- Definitions (2.3), (2.5), (2.13)

noncomputable def densityNorm (Δ : ℝ) (_hΔ : Δ < -1) (f : ℝ → ℝ)
    (_hbounded : BddAbove (range fun α : Icc (-Real.pi) Real.pi => |Xi (lamOf Δ) α * f (kMap (lamOf Δ) α)|)) : ℝ :=
  sSup (range fun α : Icc (-Real.pi) Real.pi => |Xi (lamOf Δ) α * f (kMap (lamOf Δ) α)|)

noncomputable def rootPartitionPoint (n : ℕ) (p : Fin n → ℝ) (hn : 0 < n) (j : Fin (n + 2)) : ℝ :=
  if h0 : j.val = 0 then p ⟨n - 1, by omega⟩ - 2 * Real.pi
  else if hn₁ : j.val = n + 1 then p ⟨0, by omega⟩ + 2 * Real.pi
  else p ⟨j.val - 1, by omega⟩

def rootGapMultiplicity (N n : ℕ) (_hsize : 2 * n ≤ N) (j : Fin (n + 1)) : ℝ :=
  if j.val = 0 ∨ j.val = n then ((N + 1 - 2 * n : ℕ) : ℝ) else 1

noncomputable def rootStepDensity (N n : ℕ) (p : Fin n → ℝ) (_hp : p ∈ S_n n) (hn : 0 < n) (_hsize : 2 * n ≤ N) (x : ℝ) : ℝ :=
  ∑ j : Fin (n + 1),
    if rootPartitionPoint n p hn j.castSucc ≤ x ∧ x < rootPartitionPoint n p hn j.succ then
      rootGapMultiplicity N n _hsize j / ((N : ℝ) * (rootPartitionPoint n p hn j.succ - rootPartitionPoint n p hn j.castSucc))
    else 0

noncomputable def offsetDisplacement (N r : ℕ) (hN : 4 ∣ N) (hr : r ≤ N / 2)
    (p : Fin (N / 2) → ℝ) (ptilde : Fin (N / 2 - r) → ℝ) (j : Fin (N / 2 - r)) : ℝ :=
  if r % 2 = 0 then (N : ℝ) * (ptilde j - p ⟨j.val + r / 2, by omega⟩)
  else (N : ℝ) * (ptilde j - (p ⟨j.val + (r - 1) / 2, by omega⟩ + p ⟨j.val + (r + 1) / 2, by omega⟩) / 2)

noncomputable def offsetFunction (N r : ℕ) (hN : 4 ∣ N) (hr : r ≤ N / 2)
    (p : Fin (N / 2) → ℝ) (ptilde : Fin (N / 2 - r) → ℝ) (hn : 0 < N / 2 - r) (x : ℝ) : ℝ :=
  let n := N / 2 - r
  let eps := offsetDisplacement N r hN hr p ptilde
  if x < ptilde ⟨0, hn⟩ then eps ⟨0, hn⟩
  else if ptilde ⟨n - 1, by omega⟩ ≤ x then eps ⟨n - 1, by omega⟩
  else ∑ j : Fin n, if hnext : j.val + 1 < n then if ptilde j ≤ x ∧ x < ptilde ⟨j.val + 1, hnext⟩ then eps j else 0 else 0

lemma half_pos_of_half_sub_pos {ι : Type*} (N : ι → ℕ) (r : ℕ) (hn : ∀ i, 0 < N i / 2 - r) (i : ι) : 0 < N i / 2 := by
  have := hn i; omega
lemma two_mul_half_le {ι : Type*} (N : ι → ℕ) (i : ι) : 2 * (N i / 2) ≤ N i := by omega
lemma two_mul_half_sub_le {ι : Type*} (N : ι → ℕ) (r : ℕ) (i : ι) : 2 * (N i / 2 - r) ≤ N i := by omega

-- Weighted density norm estimates

lemma densityNorm_nonneg {Δ : ℝ} (hΔ : Δ < -1) (f : ℝ → ℝ)
    (hb : BddAbove (range fun α : Icc (-Real.pi) Real.pi => |Xi (lamOf Δ) α * f (kMap (lamOf Δ) α)|)) :
    0 ≤ densityNorm Δ hΔ f hb :=
  (abs_nonneg _).trans (le_csSup hb ⟨⟨0, by constructor <;> linarith [Real.pi_pos]⟩, rfl⟩)

lemma density_weight_lower_pos {Δ : ℝ} (hΔ : Δ < -1) : 0 < Real.sinh (lamOf Δ) / (Real.cosh (lamOf Δ) + 1) :=
  div_pos (Real.sinh_pos_iff.2 (lamOf_pos hΔ)) (by positivity)

lemma abs_le_densityNorm_div {Δ : ℝ} (hΔ : Δ < -1) (f : ℝ → ℝ)
    (hb : BddAbove (range fun α : Icc (-Real.pi) Real.pi => |Xi (lamOf Δ) α * f (kMap (lamOf Δ) α)|))
    {x : ℝ} (hx : x ∈ Icc (-Real.pi) Real.pi) :
    |f x| ≤ densityNorm Δ hΔ f hb / (Real.sinh (lamOf Δ) / (Real.cosh (lamOf Δ) + 1)) := by
  have h : |Xi (lamOf Δ) (kInv (lamOf Δ) x) * f (kMap (lamOf Δ) (kInv (lamOf Δ) x))| ≤ densityNorm Δ hΔ f hb :=
    le_csSup hb ⟨⟨kInv (lamOf Δ) x, kInv_mem_Icc (lamOf_pos hΔ) hx⟩, rfl⟩
  rw [kMap_kInv (lamOf_pos hΔ), abs_mul, abs_of_pos (Xi_pos (lamOf_pos hΔ) _)] at h
  exact (le_div_iff₀ (density_weight_lower_pos hΔ)).2
    ((mul_le_mul_of_nonneg_left (Xi_bounds (lamOf_pos hΔ) _).1 (abs_nonneg _)).trans (by simpa only [mul_comm] using h))

lemma tendsto_densityNorm_div {ι : Type*} {l : Filter ι} {Δ : ℝ} (hΔ : Δ < -1) (f : ι → ℝ → ℝ)
    (hb : ∀ i, BddAbove (range fun α : Icc (-Real.pi) Real.pi => |Xi (lamOf Δ) α * f i (kMap (lamOf Δ) α)|))
    (hlim : Tendsto (fun i => densityNorm Δ hΔ (f i) (hb i)) l (𝓝 0)) :
    Tendsto (fun i => densityNorm Δ hΔ (f i) (hb i) / (Real.sinh (lamOf Δ) / (Real.cosh (lamOf Δ) + 1))) l (𝓝 0) := by
  simpa using hlim.div_const (Real.sinh (lamOf Δ) / (Real.cosh (lamOf Δ) + 1))

-- Cyclic root partition and gap estimates

lemma rootPartitionPoint_zero {n : ℕ} (p : Fin n → ℝ) (hn : 0 < n) :
    rootPartitionPoint n p hn ⟨0, by omega⟩ = p ⟨n - 1, by omega⟩ - 2 * Real.pi := by simp [rootPartitionPoint]

lemma rootPartitionPoint_end {n : ℕ} (p : Fin n → ℝ) (hn : 0 < n) :
    rootPartitionPoint n p hn ⟨n + 1, by omega⟩ = p ⟨0, hn⟩ + 2 * Real.pi := by simp [rootPartitionPoint]

lemma rootPartitionPoint_root {n : ℕ} (p : Fin n → ℝ) (hn : 0 < n) (j : Fin n) :
    rootPartitionPoint n p hn ⟨j.val + 1, by omega⟩ = p j := by
  simp only [rootPartitionPoint, dite_eq_right (by omega : j.val + 1 ≠ 0), dite_eq_right (by omega : j.val + 1 ≠ n + 1)]; congr 1

lemma rootPartitionPoint_strictMono {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ S_n n) (hn : 0 < n) :
    StrictMono (rootPartitionPoint n p hn) := fun i j hij => by
  have hv : i.val < j.val := hij
  by_cases hi0 : i.val = 0
  · simp only [rootPartitionPoint, dite_eq_left hi0, dite_eq_right (by omega : j.val ≠ 0)]
    split_ifs with hjend
    · linarith [(hp.1 ⟨n - 1, by omega⟩).2, (hp.1 ⟨0, hn⟩).1, Real.pi_pos]
    · linarith [(hp.1 ⟨n - 1, by omega⟩).2, (hp.1 ⟨j.val - 1, by omega⟩).1]
  · simp only [rootPartitionPoint, dite_eq_right hi0, dite_eq_right (by omega : i.val ≠ n + 1), dite_eq_right (by omega : j.val ≠ 0)]
    split_ifs with hjend
    · linarith [(hp.1 ⟨0, hn⟩).1, (hp.1 ⟨i.val - 1, by omega⟩).2]
    · exact hp.2.1 (by change i.val - 1 < j.val - 1; omega)

lemma rootPartition_gap_pos {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ S_n n) (hn : 0 < n) (j : Fin (n + 1)) :
    0 < rootPartitionPoint n p hn j.succ - rootPartitionPoint n p hn j.castSucc :=
  sub_pos.2 (rootPartitionPoint_strictMono hp hn (by change j.val < j.val + 1; omega))

lemma rootStepDensity_on_cell {N n : ℕ} {p : Fin n → ℝ} (hp : p ∈ S_n n) (hn : 0 < n) (hs : 2 * n ≤ N)
    (j : Fin (n + 1)) {x : ℝ} (hx : rootPartitionPoint n p hn j.castSucc ≤ x ∧ x < rootPartitionPoint n p hn j.succ) :
    rootStepDensity N n p hp hn hs x = rootGapMultiplicity N n hs j /
      ((N : ℝ) * (rootPartitionPoint n p hn j.succ - rootPartitionPoint n p hn j.castSucc)) := by
  have hm := (rootPartitionPoint_strictMono hp hn).monotone
  unfold rootStepDensity; rw [Finset.sum_eq_single j]
  · exact ite_eq_left hx
  · intro k _ hkj; refine ite_eq_right fun hk => ?_
    rcases lt_or_gt_of_ne hkj with h | h
    · linarith [hm (show k.succ ≤ j.castSucc by change k.val + 1 ≤ j.val; exact h), hx.1, hk.2]
    · linarith [hm (show j.succ ≤ k.castSucc by change j.val + 1 ≤ k.val; exact h), hx.2, hk.1]
  · simp

lemma rootPartition_cell_meets_Icc {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ S_n n) (hn : 0 < n) (j : Fin (n + 1)) :
    ∃ x ∈ Icc (-Real.pi) Real.pi, rootPartitionPoint n p hn j.castSucc ≤ x ∧ x < rootPartitionPoint n p hn j.succ := by
  have hm := (rootPartitionPoint_strictMono hp hn).monotone
  have hlo : -Real.pi < rootPartitionPoint n p hn j.succ := by
    have hfirst : rootPartitionPoint n p hn ⟨1, by omega⟩ = p ⟨0, hn⟩ := rootPartitionPoint_root p hn ⟨0, hn⟩
    have h1 := hm (show (⟨1, by omega⟩ : Fin (n + 2)) ≤ j.succ by change 1 ≤ j.val + 1; omega)
    rw [hfirst] at h1; exact (hp.1 ⟨0, hn⟩).1.trans_le h1
  have hhi : rootPartitionPoint n p hn j.castSucc < Real.pi := by
    have hlast : rootPartitionPoint n p hn ⟨n, by omega⟩ = p ⟨n - 1, by omega⟩ := by
      convert rootPartitionPoint_root p hn ⟨n - 1, by omega⟩ using 1; congr 1; exact Fin.ext (by dsimp; omega)
    exact (hm (show j.castSucc ≤ (⟨n, by omega⟩ : Fin (n + 2)) by change j.val ≤ n; omega)).trans_lt (hlast.symm ▸ (hp.1 ⟨n - 1, by omega⟩).2)
  exact ⟨max (-Real.pi) (rootPartitionPoint n p hn j.castSucc),
    ⟨le_max_left _ _, max_le (by linarith [Real.pi_pos]) hhi.le⟩, le_max_right _ _, max_lt hlo (sub_pos.1 (rootPartition_gap_pos hp hn j))⟩

lemma rootPartition_gap_le_of_density_lower {N n : ℕ} {p : Fin n → ℝ} (hp : p ∈ S_n n) (hn : 0 < n) (hs : 2 * n ≤ N)
    {m : ℝ} (hm : 0 < m) (hlower : ∀ x ∈ Icc (-Real.pi) Real.pi, m / 2 ≤ rootStepDensity N n p hp hn hs x) (j : Fin (n + 1)) :
    rootPartitionPoint n p hn j.succ - rootPartitionPoint n p hn j.castSucc ≤ 2 * rootGapMultiplicity N n hs j / (m * (N : ℝ)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hgap := rootPartition_gap_pos hp hn j
  obtain ⟨x, hx, hcell⟩ := rootPartition_cell_meets_Icc hp hn j
  have hb := hlower x hx; rw [rootStepDensity_on_cell hp hn hs j hcell] at hb
  have hb' := (le_div_iff₀ (mul_pos hN hgap)).1 hb
  exact (le_div_iff₀ (mul_pos hm hN)).2 (by nlinarith only [hb'])

lemma rootGapMultiplicity_le_offset {N n r : ℕ} (hs : 2 * n ≤ N) (hcount : N = 2 * (n + r)) (j : Fin (n + 1)) :
    rootGapMultiplicity N n hs j ≤ (2 * r + 1 : ℝ) := by
  unfold rootGapMultiplicity; split_ifs
  · rw [show N + 1 - 2 * n = 2 * r + 1 by omega]; push_cast; rfl
  · linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

lemma eventually_rootPartition_gap_le {ι : Type*} {l : Filter ι} {Δ : ℝ} (hΔ : Δ < -1) (r : ℕ)
    (N n : ι → ℕ) (p : ∀ i, Fin (n i) → ℝ) (hp : ∀ i, p i ∈ S_n (n i)) (hn : ∀ i, 0 < n i)
    (hs : ∀ i, 2 * n i ≤ N i) (hcount : ∀ i, N i = 2 * (n i + r))
    (hb : ∀ i, BddAbove (range fun α : Icc (-Real.pi) Real.pi =>
      |Xi (lamOf Δ) α * (rootStepDensity (N i) (n i) (p i) (hp i) (hn i) (hs i) (kMap (lamOf Δ) α) - rho Δ (kMap (lamOf Δ) α))|))
    (hlim : Tendsto (fun i => densityNorm Δ hΔ (fun x => rootStepDensity (N i) (n i) (p i) (hp i) (hn i) (hs i) x - rho Δ x) (hb i)) l (𝓝 0)) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ i in l, ∀ j : Fin (n i + 1),
      rootPartitionPoint (n i) (p i) (hn i) j.succ - rootPartitionPoint (n i) (p i) (hn i) j.castSucc ≤ 2 * (2 * r + 1 : ℝ) / (m * (N i : ℝ)) := by
  obtain ⟨m, hm, hmrho⟩ := rho_uniform_lower_bound hΔ
  refine ⟨m, hm, ?_⟩
  filter_upwards [(tendsto_densityNorm_div hΔ _ hb hlim).eventually (gt_mem_nhds (half_pos hm))] with i hi j
  have hlower : ∀ x ∈ Icc (-Real.pi) Real.pi, m / 2 ≤ rootStepDensity (N i) (n i) (p i) (hp i) (hn i) (hs i) x := fun x hx => by
    linarith [(abs_le.1 (abs_le_densityNorm_div hΔ (fun y => rootStepDensity (N i) (n i) (p i) (hp i) (hn i) (hs i) y - rho Δ y) (hb i) hx)).1, hmrho Δ le_rfl x hx]
  exact (rootPartition_gap_le_of_density_lower (hp i) (hn i) (hs i) hm hlower j).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (rootGapMultiplicity_le_offset (hs i) (hcount i) j) (by norm_num)) (by positivity))

-- Interior quadrature, Theorem 2.6, and endpoint distance

lemma sum_fin_adjacent_sub (k : ℕ) (f : Fin (k + 1) → ℝ) :
    (∑ j : Fin k, (f j.succ - f j.castSucc)) = f (Fin.last k) - f 0 := by
  have h0 := Fin.sum_univ_succ f; have h1 := Fin.sum_univ_castSucc f; rw [Finset.sum_sub_distrib]; linarith

lemma sum_fin_integrals_adjacent (k : ℕ) (p : Fin (k + 1) → ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    (∑ j : Fin k, ∫ x in p j.castSucc..p j.succ, F x) = ∫ x in p 0..p (Fin.last k), F x := by
  let P : ℝ → ℝ := fun y => ∫ x in p 0..y, F x
  have heq (j : Fin k) : (∫ x in p j.castSucc..p j.succ, F x) = P (p j.succ) - P (p j.castSucc) :=
    (intervalIntegral.integral_interval_sub_left (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)).symm
  simp_rw [heq]; rw [sum_fin_adjacent_sub k (fun j => P (p j))]; simp [P]

lemma rootStepDensity_interior {N k : ℕ} {p : Fin (k + 1) → ℝ} (hp : p ∈ S_n (k + 1)) (hs : 2 * (k + 1) ≤ N)
    (j : Fin k) {x : ℝ} (hx : p j.castSucc ≤ x ∧ x < p j.succ) :
    rootStepDensity N (k + 1) p hp (by omega) hs x = 1 / ((N : ℝ) * (p j.succ - p j.castSucc)) := by
  let cell : Fin (k + 2) := ⟨j.val + 1, by omega⟩
  have ha : rootPartitionPoint (k + 1) p (by omega) cell.castSucc = p j.castSucc := by
    convert rootPartitionPoint_root p (by omega) j.castSucc using 1; congr 1
  have hb : rootPartitionPoint (k + 1) p (by omega) cell.succ = p j.succ := by
    convert rootPartitionPoint_root p (by omega) j.succ using 1; congr 1
  have hm : rootGapMultiplicity N (k + 1) hs cell = 1 := by
    simp only [rootGapMultiplicity, cell, ite_eq_right (by omega : ¬ (j.val + 1 = 0 ∨ j.val + 1 = k + 1))]
  rw [rootStepDensity_on_cell hp (by omega) hs cell (by rwa [ha, hb]), ha, hb, hm]

lemma root_mesh_consequences {k : ℕ} {p : Fin (k + 1) → ℝ} (hp : p ∈ S_n (k + 1)) {d : ℝ}
    (hmesh : ∀ j : Fin (k + 2), rootPartitionPoint (k + 1) p (by omega) j.succ -
      rootPartitionPoint (k + 1) p (by omega) j.castSucc ≤ d) :
    p 0 + Real.pi ≤ d ∧ Real.pi - p (Fin.last k) ≤ d ∧ ∀ j : Fin k, p j.succ - p j.castSucc ≤ d := by
  have hfirst := hmesh 0; have hlast := hmesh (Fin.last (k + 1))
  have h0 : rootPartitionPoint (k + 1) p (by omega) (0 : Fin (k + 2)).succ = p 0 := by convert rootPartitionPoint_root p (by omega) (0 : Fin (k + 1)) using 1; congr 1
  have hend : rootPartitionPoint (k + 1) p (by omega) (Fin.last (k + 1)).castSucc = p (Fin.last k) := by convert rootPartitionPoint_root p (by omega) (Fin.last k) using 1; congr 1
  have hzero : rootPartitionPoint (k + 1) p (by omega) (0 : Fin (k + 2)).castSucc = p (Fin.last k) - 2 * Real.pi := by convert rootPartitionPoint_zero p (by omega) using 1 <;> congr 1
  have hfinal : rootPartitionPoint (k + 1) p (by omega) (Fin.last (k + 1)).succ = p 0 + 2 * Real.pi := by convert rootPartitionPoint_end p (by omega) using 1 <;> congr 1
  rw [h0, hzero] at hfirst; rw [hend, hfinal] at hlast
  refine ⟨by linarith [(hp.1 (Fin.last k)).2], by linarith [(hp.1 0).1], fun j => ?_⟩
  let cell : Fin (k + 2) := ⟨j.val + 1, by omega⟩
  have ha : rootPartitionPoint (k + 1) p (by omega) cell.castSucc = p j.castSucc := by convert rootPartitionPoint_root p (by omega) j.castSucc using 1; congr 1
  have hb : rootPartitionPoint (k + 1) p (by omega) cell.succ = p j.succ := by convert rootPartitionPoint_root p (by omega) j.succ using 1; congr 1
  simpa only [ha, hb] using hmesh cell

lemma mem_S_n_cast {n m : ℕ} (h : n = m) {p : Fin m → ℝ} (hp : p ∈ S_n m) : (fun j : Fin n => p (Fin.cast h j)) ∈ S_n n := by subst m; exact hp

lemma rootStepDensity_cast {N n m : ℕ} (h : n = m) (p : Fin m → ℝ) (hp : p ∈ S_n m) (hn : 0 < n) (hm : 0 < m) (hs : 2 * n ≤ N) (ht : 2 * m ≤ N) :
    rootStepDensity N n (fun j => p (Fin.cast h j)) (mem_S_n_cast h hp) hn hs = rootStepDensity N m p hp hm ht := by subst m; rfl

private lemma rootPartition_mesh_cast {n m : ℕ} (h : n = m) (hn : 0 < n) (hm : 0 < m) (p : Fin m → ℝ) {d : ℝ}
    (hmesh : ∀ j : Fin (m + 1), rootPartitionPoint m p hm j.succ - rootPartitionPoint m p hm j.castSucc ≤ d) :
    ∀ j : Fin (n + 1), rootPartitionPoint n (fun i => p (Fin.cast h i)) hn j.succ -
      rootPartitionPoint n (fun i => p (Fin.cast h i)) hn j.castSucc ≤ d := by subst m; exact hmesh

lemma theorem26_sums_of_pos {ι : Type*} {l : Filter ι} {Δ : ℝ} (hΔ : Δ < -1)
    (r : ℕ) (N n : ι → ℕ) (p : ∀ i, Fin (n i) → ℝ) (hp : ∀ i, p i ∈ S_n (n i))
    (hn : ∀ i, 0 < n i) (hs : ∀ i, 2 * n i ≤ N i) (hcount : ∀ i, N i = 2 * (n i + r))
    (hNlim : Tendsto (fun i => (N i : ℝ)) l atTop)
    (hb : ∀ i, BddAbove (range fun α : Icc (-Real.pi) Real.pi =>
      |Xi (lamOf Δ) α * (rootStepDensity (N i) (n i) (p i) (hp i) (hn i) (hs i) (kMap (lamOf Δ) α) - rho Δ (kMap (lamOf Δ) α))|))
    (hlim : Tendsto (fun i => densityNorm Δ hΔ (fun x => rootStepDensity (N i) (n i) (p i) (hp i) (hn i) (hs i) x - rho Δ x) (hb i)) l (𝓝 0))
    (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun i => (∑ j, g (p i j)) / (N i : ℝ)) l (𝓝 (∫ x in (-Real.pi)..Real.pi, g x * rho Δ x)) := by
  let E := fun i => densityNorm Δ hΔ (fun x => rootStepDensity (N i) (n i) (p i) (hp i) (hn i) (hs i) x - rho Δ x) (hb i) /
    (Real.sinh (lamOf Δ) / (Real.cosh (lamOf Δ) + 1))
  have hE : Tendsto E l (𝓝 0) := tendsto_densityNorm_div hΔ _ hb hlim
  obtain ⟨m, hm, hmesh⟩ := eventually_rootPartition_gap_le hΔ r N n p hp hn hs hcount hb hlim
  let d := fun i => 2 * (2 * r + 1 : ℝ) / (m * (N i : ℝ))
  have hinv : Tendsto (fun i => (N i : ℝ)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hNlim
  have hd : Tendsto d l (𝓝 0) := by simpa only [mul_zero, d, div_mul_eq_div_mul_one_div, one_div] using hinv.const_mul (2 * (2 * r + 1 : ℝ) / m)
  obtain ⟨G₀, hG₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_rho hΔ).continuousOn
  let G := max G₀ 1; let M := max M₀ 1
  have hGp : 0 < G := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hgB : ∀ x ∈ Icc (-Real.pi) Real.pi, |g x| ≤ G := fun x hx => (show |g x| ≤ G₀ by simpa only [Real.norm_eq_abs] using hG₀ x hx).trans (le_max_left _ _)
  have hρB : ∀ x ∈ Icc (-Real.pi) Real.pi, |rho Δ x| ≤ M := fun x hx => (show |rho Δ x| ≤ M₀ by simpa only [Real.norm_eq_abs] using hM₀ x hx).trans (le_max_left _ _)
  let B := fun i => 2 * Real.pi * G * E i + 2 * G * M * d i + G * (N i : ℝ)⁻¹
  have hB : Tendsto B l (𝓝 0) := by simpa only [mul_zero, add_zero] using ((hE.const_mul (2 * Real.pi * G)).add (hd.const_mul (2 * G * M))).add (hinv.const_mul G)
  have hF : Continuous (fun x => g x * rho Δ x) := hg.mul (continuous_rho hΔ)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let w := ε / (4 * Real.pi * M)
  have hwp : 0 < w := by dsimp [w]; positivity
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff_le.1 ((isCompact_Icc (a := -Real.pi) (b := Real.pi)).uniformContinuousOn_of_continuous hg.continuousOn) w hwp
  filter_upwards [hmesh, hd.eventually (gt_mem_nhds hδ), hB.eventually (gt_mem_nhds (half_pos hε))] with i hmi hdi hBi
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hn i).ne'
  let q : Fin (k + 1) → ℝ := fun j => p i (Fin.cast hk.symm j)
  have hq : q ∈ S_n (k + 1) := mem_S_n_cast hk.symm (hp i)
  have hqs : 2 * (k + 1) ≤ N i := by have := hs i; omega
  have hqmesh : ∀ j : Fin (k + 2), rootPartitionPoint (k + 1) q (by omega) j.succ - rootPartitionPoint (k + 1) q (by omega) j.castSucc ≤ d i :=
    rootPartition_mesh_cast hk.symm (by omega) (hn i) (p i) hmi
  obtain ⟨hleft, hright, hint⟩ := root_mesh_consequences hq hqmesh
  have hNp : (0 : ℝ) < N i := by exact_mod_cast (show 0 < N i by have := hs i; have := hn i; omega)
  have hρc := rootStepDensity_cast hk.symm (p i) (hp i) (by omega) (hn i) hqs (hs i)
  have hcell (j : Fin k) : |(∫ x in q j.castSucc..q j.succ, g x * rho Δ x) - g (q j.castSucc) / (N i : ℝ)| ≤ (w * M + G * E i) * (q j.succ - q j.castSucc) := by
    have hgap : 0 < q j.succ - q j.castSucc := sub_pos.2 (hq.2.1 (by change j.val < j.val + 1; omega))
    let c := 1 / ((N i : ℝ) * (q j.succ - q j.castSucc))
    have hrw : (∫ x in q j.castSucc..q j.succ, (g x * rho Δ x - g (q j.castSucc) * c)) =
        (∫ x in q j.castSucc..q j.succ, g x * rho Δ x) - g (q j.castSucc) / (N i : ℝ) := by
      rw [integral_sub (hF.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      congr 1; dsimp [c]; field_simp [hgap.ne', hNp.ne']
    rw [← hrw, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_).trans_eq (by rw [abs_of_pos hgap])
    filter_upwards [volume.ae_ne (q j.succ)] with x hne hx
    rw [uIoc_of_le (sub_pos.1 hgap).le] at hx
    have hxi : x ∈ Icc (q j.castSucc) (q j.succ) := ⟨hx.1.le, hx.2⟩
    have hxpi : x ∈ Icc (-Real.pi) Real.pi := ⟨(hq.1 j.castSucc).1.le.trans hxi.1, hxi.2.trans (hq.1 j.succ).2.le⟩
    have he : |rho Δ x - c| ≤ E i := by
      dsimp only [c]; rw [abs_sub_comm, ← rootStepDensity_interior hq hqs j ⟨hxi.1, lt_of_le_of_ne hxi.2 hne⟩, congrFun hρc x]
      exact abs_le_densityNorm_div hΔ (fun y => rootStepDensity (N i) (n i) (p i) (hp i) (hn i) (hs i) y - rho Δ y) (hb i) hxpi
    have hgw : |g x - g (q j.castSucc)| ≤ w := by
      simpa only [Real.dist_eq] using hmod x hxpi (q j.castSucc) (Ioo_subset_Icc_self (hq.1 _)) (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxi.1)]; exact ((sub_le_sub_right hxi.2 _).trans (hint j)).trans hdi.le)
    rw [Real.norm_eq_abs, show g x * rho Δ x - g (q j.castSucc) * c = (g x - g (q j.castSucc)) * rho Δ x + g (q j.castSucc) * (rho Δ x - c) by ring]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hgw (hρB x hxpi) (abs_nonneg _) hwp.le) (mul_le_mul (hgB _ (Ioo_subset_Icc_self (hq.1 _))) he (abs_nonneg _) hGp.le))
  have hEnn : 0 ≤ E i := div_nonneg (densityNorm_nonneg hΔ _ (hb i)) (density_weight_lower_pos hΔ).le
  have hmid : |(∫ x in q 0..q (Fin.last k), g x * rho Δ x) - (∑ j : Fin k, g (q j.castSucc)) / (N i : ℝ)| ≤ 2 * Real.pi * (w * M + G * E i) := by
    rw [Finset.sum_div, ← sum_fin_integrals_adjacent k q hF, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hcell j).trans ?_)
    rw [← Finset.mul_sum, sum_fin_adjacent_sub]
    have hC0 : 0 ≤ w * M + G * E i := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left (show q (Fin.last k) - q 0 ≤ 2 * Real.pi by linarith [(hq.1 0).1, (hq.1 (Fin.last k)).2]) hC0]
  have hFbd : ∀ x ∈ Icc (-Real.pi) Real.pi, |g x * rho Δ x| ≤ G * M := fun x hx => by rw [abs_mul]; exact mul_le_mul (hgB x hx) (hρB x hx) (abs_nonneg _) hGp.le
  have htL : |∫ x in (-Real.pi)..q 0, g x * rho Δ x| ≤ G * M * d i := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := G * M) (a := -Real.pi) (b := q 0) (f := fun x => g x * rho Δ x) fun x hx => by
      rw [uIoc_of_le (hq.1 0).1.le] at hx; simpa only [Real.norm_eq_abs] using hFbd x ⟨hx.1.le, hx.2.trans (hq.1 0).2.le⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ q 0 - -Real.pi by linarith [(hq.1 0).1])] at this
    exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have htR : |∫ x in q (Fin.last k)..Real.pi, g x * rho Δ x| ≤ G * M * d i := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := G * M) (a := q (Fin.last k)) (b := Real.pi) (f := fun x => g x * rho Δ x) fun x hx => by
      rw [uIoc_of_le (hq.1 (Fin.last k)).2.le] at hx; simpa only [Real.norm_eq_abs] using hFbd x ⟨(hq.1 (Fin.last k)).1.le.trans hx.1.le, hx.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Real.pi - q (Fin.last k) by linarith [(hq.1 (Fin.last k)).2])] at this
    exact this.trans (mul_le_mul_of_nonneg_left hright (by positivity))
  have hlast : |g (q (Fin.last k)) / (N i : ℝ)| ≤ G / (N i : ℝ) := by
    rw [abs_div, abs_of_pos hNp]; exact div_le_div_of_nonneg_right (hgB _ (Ioo_subset_Icc_self (hq.1 _))) hNp.le
  have hsum : (∑ j, g (p i j)) = ∑ j, g (q j) := (Equiv.sum_comp (finCongr hk.symm) (fun j => g (p i j))).symm
  rw [Real.dist_eq, abs_sub_comm, hsum, Fin.sum_univ_castSucc, add_div]
  have hsp : (∫ x in (-Real.pi)..Real.pi, g x * rho Δ x) =
      (∫ x in (-Real.pi)..q 0, g x * rho Δ x) + (∫ x in q 0..q (Fin.last k), g x * rho Δ x) + (∫ x in q (Fin.last k)..Real.pi, g x * rho Δ x) := by
    rw [integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _),
      integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
  rw [hsp, show ∀ a b c s t : ℝ, a + b + c - (s + t) = a + (b - s) + c - t by intros; ring]
  have htri : ∀ a b c t : ℝ, |a + b + c - t| ≤ |a| + |b| + |c| + |t| := fun a b c t => by
    linarith only [abs_sub (a + b + c) t, abs_add_le (a + b) c, abs_add_le a b]
  have hwid : 2 * Real.pi * (w * M) = ε / 2 := by dsimp [w]; field_simp [hMp.ne', Real.pi_ne_zero]; ring
  have hid : G * M * d i + 2 * Real.pi * (w * M + G * E i) + G * M * d i + G / (N i : ℝ) = ε / 2 + B i := by
    rw [mul_add, hwid]; dsimp [B]; rw [div_eq_mul_inv]; ring
  exact (htri _ _ _ _).trans_lt (by linarith only [htL, hmid, htR, hlast, hid, hBi])

lemma root_distance_from_boundary {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ S_n n) (hn : 0 < n) {d : ℝ}
    (hmesh : ∀ j : Fin (n + 1), rootPartitionPoint n p hn j.succ - rootPartitionPoint n p hn j.castSucc ≤ d) (j : Fin n) :
    p j + Real.pi ≤ ((j.val : ℝ) + 1) * d ∧ Real.pi - p j ≤ ((n - j.val : ℕ) : ℝ) * d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨hfirst, hlast, hgap⟩ := root_mesh_consequences hp hmesh
  have hmono : Monotone (fun i : Fin (k + 1) => (i.val : ℝ) * d - p i) :=
    Fin.monotone_iff_le_succ.2 fun i => by have := hgap i; simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; linarith
  have hL := hmono (Fin.zero_le j); have hR := hmono (Fin.le_last j)
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_sub, Fin.val_last] at hL hR
  exact ⟨by nlinarith only [hL, hfirst], by rw [Nat.cast_sub (show j.val ≤ k + 1 by omega), Nat.cast_add, Nat.cast_one]; nlinarith only [hR, hlast]⟩

end PottsDiscontinuity.Bethe
