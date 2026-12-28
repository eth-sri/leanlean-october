module

public import Chazelle.Auto
public import Chazelle.Core.ClusterStageD1

/-!
# WP-I, part 54: the placement of the items (combinatorics)

The items `v < μ` with `bo v < μ` (the block of `v`; `bo v = μ` for the light ones) are placed
block after block, and inside a block by increasing key `key v` (injective). The final position
of `v` is `plPos v = start (bo v) + rk v`, where `start b = cntLt bo μ b` and the rank `rk v` is
the number of items of the block of `v` of smaller key. After `j` steps of the scan by key, the
block `b` holds `cB j b` items.
-/

namespace Chazelle.Core.Cluster

@[expose] public section

variable {b b' v w i j n a1 a2 a3 : ℕ} {m m0 : ℕ → ℕ}

/-- The items of the block `b` of key `< j`. -/
noncomputable def cB (μ : ℕ) (bo key : ℕ → ℕ) (j b : ℕ) : ℕ :=
  ((Finset.range μ).filter fun w => bo w = b ∧ key w < j).card

/-- The rank of `v` in its block. -/
noncomputable def rk (μ : ℕ) (bo key : ℕ → ℕ) (v : ℕ) : ℕ :=
  ((Finset.range μ).filter fun w => bo w = bo v ∧ key w < key v).card

/-- The final position of an item. -/
noncomputable def plPos (μ : ℕ) (bo key : ℕ → ℕ) (v : ℕ) : ℕ := cntLt bo μ (bo v) + rk μ bo key v

section
variable (f : ℕ → ℕ)

theorem cntLt_succ (n b : ℕ) : cntLt f n (b + 1) = cntLt f n b + cntBelow f n b := by
  rw [← sum_cntBelow, ← sum_cntBelow, Finset.sum_range_succ]

theorem cntLt_mono (n : ℕ) (h : b ≤ b') : cntLt f n b ≤ cntLt f n b' := by
  apply Finset.card_le_card; grind

end

variable {μ : ℕ} {bo key : ℕ → ℕ}

theorem rk_lt (hv : v < μ) : rk μ bo key v < cntBelow bo μ (bo v) := by
  apply Finset.card_lt_card
  rw [auto Finset.ssubset_iff_of_subset]
  exact ⟨v, by grind, by simp⟩

theorem rk_lt_rk (hw : w < μ) (hb : bo w = bo v) (hk : key w < key v) :
    rk μ bo key w < rk μ bo key v := by
  apply Finset.card_lt_card
  rw [auto Finset.ssubset_iff_of_subset]
  exact ⟨w, by grind, by simp⟩

theorem rk_eq_cB : rk μ bo key v = cB μ bo key (key v) (bo v) := rfl

theorem plPos_ge (v : ℕ) : cntLt bo μ (bo v) ≤ plPos μ bo key v := Nat.le_add_right _ _

theorem plPos_lt (hv : v < μ) : plPos μ bo key v < cntLt bo μ (bo v + 1) := by
  have := rk_lt (bo := bo) (key := key) hv; unfold plPos; rw [cntLt_succ]; omega

/-- **The positions are distinct.** -/
theorem plPos_inj (hinj : ∀ v w, v < μ → w < μ → key v = key w → v = w) (hv : v < μ)
    (hw : w < μ) (h : plPos μ bo key v = plPos μ bo key w) : v = w := by
  rcases lt_trichotomy (bo v) (bo w) with hb | hb | hb
  · have h1 := plPos_lt (bo := bo) (key := key) hv; have h2 := plPos_ge (μ := μ) (bo := bo) (key := key) w
    have h3 := cntLt_mono bo μ (show bo v + 1 ≤ bo w by omega); omega
  · rcases lt_trichotomy (key v) (key w) with hk | hk | hk
    · have := rk_lt_rk hv hb hk; unfold plPos at h; grind
    · grind
    · have := rk_lt_rk hw hb.symm hk; unfold plPos at h; grind
  · have h1 := plPos_lt (bo := bo) (key := key) hw; have h2 := plPos_ge (μ := μ) (bo := bo) (key := key) v
    have h3 := cntLt_mono bo μ (show bo w + 1 ≤ bo v by omega); omega

/-- **The positions are in key order** inside a block. -/
theorem key_le_of_plPos (hw : w < μ) (hb : bo w = bo v)
    (h : plPos μ bo key v ≤ plPos μ bo key w) : key v ≤ key w := by
  by_contra hk
  have := auto rk_lt_rk (key := key); unfold plPos at h; grind

section
variable (hinj : ∀ v w, v < μ → w < μ → key v = key w → v = w)
include hinj

/-- **The block `b` fills its segment.** -/
theorem exists_plPos
    (h1 : cntLt bo μ b ≤ i) (h2 : i < cntLt bo μ (b + 1)) :
    ∃ v, v < μ ∧ bo v = b ∧ plPos μ bo key v = i := by
  set T := (Finset.range μ).filter (fun v => bo v = b) with hT
  have heq := Finset.eq_of_subset_of_card_le (show T.image (plPos μ bo key) ⊆ Finset.Ico (cntLt bo μ b) (cntLt bo μ (b + 1)) by
      grind [plPos_lt, plPos]) (by rw [show (T.image (plPos μ bo key)).card = cntBelow bo μ b by
                                                          rw [Finset.card_image_of_injOn fun v hv w hw h => by
                                                            grind [plPos_inj]]
                                                          rfl, Nat.card_Ico, cntLt_succ]; omega)
  have hi : i ∈ Finset.Ico (cntLt bo μ b) (cntLt bo μ (b + 1)) := by grind
  grind

/-- One step of the scan: the item of key `j`. -/
theorem cB_succ_of
    (hv : v < μ) (hk : key v = j) :
    cB μ bo key (j + 1) b = cB μ bo key j b + if bo v = b then 1 else 0 := by
  unfold cB
  split_ifs with hb
  · rw [← auto Finset.card_insert_of_notMem (a := v)]
    apply congrArg Finset.card; grind
  · refine (congrArg Finset.card ?_).trans (Nat.add_zero _).symm; grind

end

/-- One step of the scan without an item of block `b`. -/
theorem cB_succ_none (h : ∀ w, w < μ → key w = j → bo w ≠ b) :
    cB μ bo key (j + 1) b = cB μ bo key j b := by
  apply congrArg Finset.card; grind

theorem cB_full (h : ∀ w, w < μ → key w < n) : cB μ bo key n b = cntBelow bo μ b := by
  apply congrArg Finset.card; grind

theorem plPos_lt_μ (hv : v < μ) (_hb : bo v < μ) : plPos μ bo key v < μ := by
  have := plPos_lt (bo := bo) (key := key) hv; grind [cntLt]

/-- **The invariant of the placement scan** (counters at `a1`, items at `a2`, positions at
`a3`; `m0` the memory before the scan). -/
structure PlInv (μ : ℕ) (bo key : ℕ → ℕ) (a1 a2 a3 : ℕ) (m0 : ℕ → ℕ) (j : ℕ) (m : ℕ → ℕ) :
    Prop where
  cnt : ∀ b, b < μ → m (a1 + b) = cntLt bo μ b + cB μ bo key j b
  pos : ∀ v, v < μ → m (a3 + v) = if bo v < μ ∧ key v < j then plPos μ bo key v else m0 (a3 + v)
  act : ∀ v, v < μ → bo v < μ → key v < j → m (a2 + plPos μ bo key v) = v

theorem PlInv.zero (h : ∀ b, b < μ → m (a1 + b) = cntLt bo μ b) :
    PlInv μ bo key a1 a2 a3 m 0 m :=
  ⟨fun b hb => by rw [h b hb]; simp [cB], by grind, by omega⟩

/-- **A placing step.** -/
theorem PlInv.step (hinj : ∀ v w, v < μ → w < μ → key v = key w → v = w)
    (h12 : a1 + μ ≤ a2) (h23 : a2 + μ ≤ a3)
    (hI : PlInv μ bo key a1 a2 a3 m0 j m) (hv : v < μ) (hk : key v = j) (hb : bo v < μ) :
    PlInv μ bo key a1 a2 a3 m0 (j + 1) (upd (upd (upd m (a2 + plPos μ bo key v) v) (a3 + v)
      (plPos μ bo key v)) (a1 + bo v) (plPos μ bo key v + 1)) := by
  have hq := plPos_lt_μ (key := key) hv hb
  have hqe : plPos μ bo key v = cntLt bo μ (bo v) + cB μ bo key j (bo v) := by
    unfold plPos; rw [rk_eq_cB, hk]
  refine ⟨fun b hb' => ?_, fun w hw => ?_, fun w hw hbw hkw => ?_⟩
  · rw [cB_succ_of hinj hv hk]
    grind [cnt]
  · rwd [Machine.upd_other]
    by_cases hwv : w = v
    · grind
    · rwd [Machine.upd_other, Machine.upd_other, hI.pos w hw]
      grind
  · have hqw := plPos_lt_μ (key := key) hw hbw
    rwd [Machine.upd_other, Machine.upd_other]
    by_cases hwv : w = v
    · grind
    · have hne : plPos μ bo key w ≠ plPos μ bo key v := fun h => hwv (auto plPos_inj)
      grind [act]

/-- **A step without placement.** -/
theorem PlInv.skip {a1 a2 a3 : ℕ} {m0 m : ℕ → ℕ} {j : ℕ}
    (hI : PlInv μ bo key a1 a2 a3 m0 j m) (hn : ∀ w, w < μ → key w = j → ¬ bo w < μ) :
    PlInv μ bo key a1 a2 a3 m0 (j + 1) m := by
  refine ⟨fun b hb => ?_, fun w hw => ?_, fun w hw hbw hkw => ?_⟩
  · grind [cnt, cB_succ_none]
  · rw [hI.pos w hw]
    grind
  grind [act]

/-- The end of the scan. -/
theorem PlInv.full
    (hI : PlInv μ bo key a1 a2 a3 m0 n m) (h : ∀ w, w < μ → key w < n) (hb : b < μ) :
    m (a1 + b) = cntLt bo μ (b + 1) := by
  rw [hI.cnt b hb, cB_full h, cntLt_succ]
