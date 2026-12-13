/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Amélie Loher
-/
module

public import GaussianFields.WhiteNoise.HaarBasis.Basic

public section

open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace Topology symmDiff

namespace GaussianFields

@[expose]
def nonnegativeDyadicBoxFamily (d : Nat) : Set (Set (Vec d)) :=
  Set.range fun p : ℕ × (Fin d → ℤ) => dyadicBox (p.1 : ℤ) p.2

theorem mem_dyadicInterval_floor (n : ℕ) (x : ℝ) :
    x ∈ dyadicInterval (n : ℤ) ⌊dyadicPower (n : ℤ) * x⌋ := by
  rw [mem_dyadicInterval_iff]
  exact ⟨by linarith [Int.floor_le (dyadicPower (n : ℤ) * x)],
    by linarith [Int.lt_floor_add_one (dyadicPower (n : ℤ) * x)]⟩

private theorem disjoint_dyadicBox_same_scale {d : Nat} {j : ℤ}
    {cell₁ cell₂ : Fin d → ℤ} (hcell : cell₁ ≠ cell₂) :
    Disjoint (dyadicBox j cell₁) (dyadicBox j cell₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have ⟨r, hr⟩ : ∃ r : Fin d, cell₁ r ≠ cell₂ r := by
    by_contra h; exact hcell (funext fun r => by_contra fun hr => h ⟨r, hr⟩)
  exact not_both_mem_Ico_sub_int (z := dyadicPower j * x r) hr
    ⟨(mem_dyadicInterval_iff j (cell₁ r) (x r)).1 (hx₁ r trivial),
     (mem_dyadicInterval_iff j (cell₂ r) (x r)).1 (hx₂ r trivial)⟩

@[expose]
def dyadicChildCellFinset {d : Nat} (cell : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d → Bool)).image (haarChildCell cell)

@[expose]
def dyadicBoxFinsetUnion {d : Nat} (j : ℤ) (s : Finset (Fin d → ℤ)) : Set (Vec d) :=
  ⋃ cell ∈ s, dyadicBox j cell

@[expose]
def nonnegativeDyadicBoxAlgebra (d : Nat) : Set (Set (Vec d)) :=
  generateSetAlgebra (nonnegativeDyadicBoxFamily d)

theorem isSetAlgebra_nonnegativeDyadicBoxAlgebra (d : Nat) :
    IsSetAlgebra (nonnegativeDyadicBoxAlgebra d) := isSetAlgebra_generateSetAlgebra

theorem nonnegativeDyadicBoxFamily_subset_algebra (d : Nat) :
    nonnegativeDyadicBoxFamily d ⊆ nonnegativeDyadicBoxAlgebra d := self_subset_generateSetAlgebra

theorem measurableSpace_eq_generateFrom_nonnegativeDyadicBoxAlgebra (d : Nat) :
    (inferInstance : MeasurableSpace (Vec d)) =
      MeasurableSpace.generateFrom (nonnegativeDyadicBoxAlgebra d) := by
  rw [nonnegativeDyadicBoxAlgebra, generateFrom_generateSetAlgebra_eq]
  refine (le_antisymm (MeasurableSpace.generateFrom_le fun s hs => by rcases hs with ⟨p, rfl⟩; exact measurableSet_dyadicBox _ _) ?_).symm
  rw [MeasurableSpace.pi]
  refine iSup_le fun r => ?_
  have hmeas : @Measurable (Vec d) ℝ (MeasurableSpace.generateFrom (nonnegativeDyadicBoxFamily d)) (borel ℝ) (fun x => x r) := by
    rw [borel_eq_generateFrom_Iio]
    refine @measurable_generateFrom (Vec d) ℝ (MeasurableSpace.generateFrom (nonnegativeDyadicBoxFamily d))
      (Set.range (Set.Iio : ℝ → Set ℝ)) (fun x => x r) fun t ⟨a, ha⟩ => by
      rw [← ha]
      have heq : {x : Vec d | x r < a} = ⋃ p : ℕ × (Fin d → ℤ), ⋃ _ : (((p.2 r : ℝ) + 1) / dyadicPower (p.1 : ℤ) < a), dyadicBox (p.1 : ℤ) p.2 := by
        ext x; constructor
        · intro hx
          obtain ⟨n, hn⟩ := eventually_atTop.1
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).eventually (Iio_mem_nhds (sub_pos.2 hx)))
          have hinv : (dyadicPower (n : ℤ))⁻¹ < a - x r := by simpa [dyadicPower, zpow_natCast, one_div, inv_pow] using hn n le_rfl
          let cell : Fin d → ℤ := fun s => ⌊dyadicPower (n : ℤ) * x s⌋
          refine Set.mem_iUnion.2 ⟨(n, cell), Set.mem_iUnion.2 ⟨?_, fun s _ => mem_dyadicInterval_floor n (x s)⟩⟩
          have hp : 0 < dyadicPower (n : ℤ) := dyadicPower_pos _
          have hle : (((cell r : ℤ) : ℝ) + 1) / dyadicPower (n : ℤ) ≤ x r + (dyadicPower (n : ℤ))⁻¹ :=
            (div_le_div_of_nonneg_right (show ((cell r : ℤ) : ℝ) + 1 ≤ dyadicPower (n : ℤ) * x r + 1 by
              linarith [Int.floor_le (dyadicPower (n : ℤ) * x r)]) hp.le).trans_eq (by field_simp [hp.ne'])
          linarith
        · intro hx
          rcases Set.mem_iUnion.1 hx with ⟨p, hp⟩
          rcases Set.mem_iUnion.1 hp with ⟨hup, hbox⟩
          exact (hbox r trivial).2.trans hup
      change MeasurableSet[MeasurableSpace.generateFrom (nonnegativeDyadicBoxFamily d)] {x : Vec d | x r < a}
      rw [heq]
      exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => MeasurableSpace.measurableSet_generateFrom ⟨p, rfl⟩
  exact hmeas.comap_le

theorem dyadicBoxFinsetUnion_empty {d : Nat} (j : ℤ) :
    dyadicBoxFinsetUnion (d := d) j ∅ = ∅ := by simp [dyadicBoxFinsetUnion]

theorem dyadicBoxFinsetUnion_singleton {d : Nat} (j : ℤ) (cell : Fin d → ℤ) :
    dyadicBoxFinsetUnion j {cell} = dyadicBox j cell := by ext x; simp [dyadicBoxFinsetUnion]

theorem dyadicBoxFinsetUnion_union {d : Nat} (j : ℤ) (s t : Finset (Fin d → ℤ)) :
    dyadicBoxFinsetUnion j (s ∪ t) = dyadicBoxFinsetUnion j s ∪ dyadicBoxFinsetUnion j t := by
  ext x; simp [dyadicBoxFinsetUnion, or_and_right, exists_or]

theorem dyadicBoxFinsetUnion_inter {d : Nat} (j : ℤ) (s t : Finset (Fin d → ℤ)) :
    dyadicBoxFinsetUnion j (s ∩ t) = dyadicBoxFinsetUnion j s ∩ dyadicBoxFinsetUnion j t := by
  classical
  ext x; simp only [dyadicBoxFinsetUnion, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_inter]
  refine ⟨fun ⟨c, ⟨hs, ht⟩, hx⟩ => ⟨⟨c, hs, hx⟩, ⟨c, ht, hx⟩⟩, fun ⟨⟨c₁, h₁, hx₁⟩, ⟨c₂, h₂, hx₂⟩⟩ => ?_⟩
  have heq : c₁ = c₂ := by_contra fun hne => Set.disjoint_left.1 (disjoint_dyadicBox_same_scale hne) hx₁ hx₂
  exact ⟨c₁, ⟨h₁, heq ▸ h₂⟩, hx₁⟩

theorem dyadicBoxFinsetUnion_diff {d : Nat} (j : ℤ) (s t : Finset (Fin d → ℤ)) :
    dyadicBoxFinsetUnion j (s \ t) = dyadicBoxFinsetUnion j s \ dyadicBoxFinsetUnion j t := by
  classical
  ext x; simp only [dyadicBoxFinsetUnion, Set.mem_iUnion, Set.mem_sdiff, Finset.mem_sdiff]
  refine ⟨fun ⟨c, ⟨hs, ht⟩, hx⟩ => ⟨⟨c, hs, hx⟩, fun ⟨c', hc', hx'⟩ => ?_⟩,
    fun ⟨⟨c, hs, hx⟩, hnt⟩ => ⟨c, ⟨hs, fun hct => hnt ⟨c, hct, hx⟩⟩, hx⟩⟩
  by_cases heq : c = c'
  · exact ht (heq ▸ hc')
  · exact Set.disjoint_left.1 (disjoint_dyadicBox_same_scale heq) hx hx'

@[expose]
def dyadicDescendantCellFinset {d : Nat} : ℕ → (Fin d → ℤ) → Finset (Fin d → ℤ)
  | 0, cell => {cell}
  | n + 1, cell => (dyadicDescendantCellFinset n cell).biUnion dyadicChildCellFinset

theorem dyadicBoxFinsetUnion_refine_nat {d : Nat} {n N : ℕ} (hnN : n ≤ N) (s : Finset (Fin d → ℤ)) :
    dyadicBoxFinsetUnion (n : ℤ) s = dyadicBoxFinsetUnion (N : ℤ) (s.biUnion (dyadicDescendantCellFinset (N - n))) := by
  classical
  have h1d : ∀ (j k : ℤ), dyadicInterval j k = dyadicInterval (j + 1) (2 * k) ∪ dyadicInterval (j + 1) (2 * k + 1) := fun j k => by
    ext x
    let y : ℝ := dyadicPower j * x - (k : ℝ)
    have hl : dyadicPower (j + 1) * x - ((2 * k : ℤ) : ℝ) = 2 * y := by simp [y, dyadicPower_add_one]; ring
    have hr : dyadicPower (j + 1) * x - ((2 * k + 1 : ℤ) : ℝ) = 2 * y - 1 := by simp [y, dyadicPower_add_one]; ring
    simp only [Set.mem_union, mem_dyadicInterval_iff, hl, hr, Set.mem_Ico]
    constructor
    · intro ⟨h0, h1⟩; by_cases hy : y < 1 / 2
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    · rintro (⟨_, _⟩ | ⟨_, _⟩) <;> constructor <;> linarith
  have honce : ∀ (j : ℤ) (t : Finset (Fin d → ℤ)), dyadicBoxFinsetUnion j t = dyadicBoxFinsetUnion (j + 1) (t.biUnion dyadicChildCellFinset) := fun j t => by
    have hbox : ∀ cell : Fin d → ℤ, dyadicBox j cell = dyadicBoxFinsetUnion (j + 1) (dyadicChildCellFinset cell) := fun cell => by
      ext x; simp only [dyadicBoxFinsetUnion, dyadicChildCellFinset, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hx
        let side : Fin d → Bool := fun r => if x r ∈ dyadicInterval (j + 1) (2 * cell r) then false else true
        refine ⟨haarChildCell cell side, ⟨side, rfl⟩, fun r _ => ?_⟩
        have hsp : x r ∈ dyadicInterval (j + 1) (2 * cell r) ∪ dyadicInterval (j + 1) (2 * cell r + 1) := h1d j (cell r) ▸ hx r trivial
        by_cases hl : x r ∈ dyadicInterval (j + 1) (2 * cell r)
        · simp [side, haarChildCell, hl]
        · simpa [side, haarChildCell, hl] using hsp.resolve_left hl
      · rintro ⟨_, ⟨side, rfl⟩, hx⟩ r _
        change x r ∈ dyadicInterval j (cell r); rw [h1d]
        by_cases hs : side r
        · right; simpa [haarChildCell, hs] using hx r trivial
        · left; simpa [haarChildCell, hs] using hx r trivial
    ext x; simp only [dyadicBoxFinsetUnion, Set.mem_iUnion, Finset.mem_biUnion]
    constructor
    · rintro ⟨c, hc, hxc⟩
      rw [hbox c] at hxc; rcases Set.mem_iUnion₂.1 hxc with ⟨ch, hch, hxch⟩
      exact ⟨ch, ⟨c, hc, hch⟩, hxch⟩
    · rintro ⟨ch, ⟨c, hc, hch⟩, hxch⟩
      exact ⟨c, hc, by rw [hbox c]; exact Set.mem_iUnion₂.2 ⟨ch, hch, hxch⟩⟩
  have hsteps : ∀ (k : ℕ) (j : ℤ), dyadicBoxFinsetUnion j s = dyadicBoxFinsetUnion (j + k) (s.biUnion (dyadicDescendantCellFinset k)) := fun k => by
    induction k with
    | zero => intro j; ext x; simp [dyadicBoxFinsetUnion, dyadicDescendantCellFinset]
    | succ k ih =>
      intro j; rw [ih j, honce (j + k)]; congr 1
      · omega
      · ext c; simp only [Finset.mem_biUnion, dyadicDescendantCellFinset]
        exact ⟨fun ⟨cp, ⟨p, hp, hd⟩, hc⟩ => ⟨p, hp, cp, hd, hc⟩, fun ⟨p, hp, cp, hd, hc⟩ => ⟨cp, ⟨p, hp, hd⟩, hc⟩⟩
  simpa [show (n : ℤ) + ((N - n : ℕ) : ℤ) = (N : ℤ) by omega] using hsteps (N - n) (n : ℤ)

theorem measurableSet_dyadicBoxFinsetUnion {d : Nat} (j : ℤ) (s : Finset (Fin d → ℤ)) :
    MeasurableSet (dyadicBoxFinsetUnion j s) :=
  MeasurableSet.biUnion s.countable_toSet fun cell _ => measurableSet_dyadicBox j cell

@[expose]
def nonnegativeDyadicBoxFinsetUnionFamily (d : Nat) : Set (Set (Vec d)) :=
  Set.range fun p : ℕ × Finset (Fin d → ℤ) => dyadicBoxFinsetUnion (d := d) (p.1 : ℤ) p.2

theorem measurableSet_of_mem_nonnegativeDyadicBoxFinsetUnionFamily {d : Nat}
    {s : Set (Vec d)} (hs : s ∈ nonnegativeDyadicBoxFinsetUnionFamily d) :
    MeasurableSet s := by
  rcases hs with ⟨p, rfl⟩; exact measurableSet_dyadicBoxFinsetUnion (p.1 : ℤ) p.2

theorem indicatorConstLp_mem_haarBasisSubmodule_of_mem_nonnegativeDyadicBoxFinsetUnionFamily
    {d : Nat} {s : Set (Vec d)} (hs : s ∈ nonnegativeDyadicBoxFinsetUnionFamily d)
    (hsm : MeasurableSet s) (hμs : (volume : Measure (Vec d)) s ≠ ∞) :
    indicatorConstLp 2 hsm hμs (1 : ℝ) ∈ haarBasisSubmodule d := by
  classical
  rcases hs with ⟨⟨n, t⟩, rfl⟩
  have hvol : ∀ u : Finset (Fin d → ℤ), (volume : Measure (Vec d)) (dyadicBoxFinsetUnion (n : ℤ) u) ≠ ∞ := fun u =>
    (measure_biUnion_lt_top (μ := (volume : Measure (Vec d))) (Finset.finite_toSet u)
      fun c _ => lt_top_iff_ne_top.2 (volume_dyadicBox_ne_top (n : ℤ) c)).ne
  suffices ∀ u : Finset (Fin d → ℤ), indicatorConstLp 2 (measurableSet_dyadicBoxFinsetUnion (n : ℤ) u) (hvol u) (1 : ℝ) ∈ haarBasisSubmodule d from
    by simpa using this t
  intro u; induction u using Finset.induction with
  | empty => simp [dyadicBoxFinsetUnion_empty]
  | insert cell u hcell ih =>
    have hbox : indicatorConstLp 2 (measurableSet_dyadicBox (n : ℤ) cell) (volume_dyadicBox_ne_top (n : ℤ) cell) (1 : ℝ) ∈ haarBasisSubmodule d := by
      let c : ℝ := ∏ _r : Fin d, haarScaleFactor (n : ℤ)
      have hc : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => (haarScaleFactor_pos _).ne'
      have hsmul := Submodule.smul_mem (haarBasisSubmodule d) c⁻¹
        (haarPacketLp_father_mem_haarBasisSubmodule_of_nonnegative (d := d) (show (0 : ℤ) ≤ (n : ℤ) by exact_mod_cast Nat.zero_le n) cell)
      have heq : haarPacketLp { scale := (n : ℤ), cell := cell, signature := fun _ => false } =
          c • indicatorConstLp 2 (measurableSet_dyadicBox (n : ℤ) cell) (volume_dyadicBox_ne_top (n : ℤ) cell) (1 : ℝ) :=
        Lp.ext <| by
          filter_upwards [(memLp_haarPacket _).coeFn_toLp,
            Lp.coeFn_smul c (indicatorConstLp 2 (measurableSet_dyadicBox (n : ℤ) cell) (volume_dyadicBox_ne_top (n : ℤ) cell) (1 : ℝ)),
            indicatorConstLp_coeFn (p := 2) (hs := measurableSet_dyadicBox (n : ℤ) cell)
              (hμs := volume_dyadicBox_ne_top (n : ℤ) cell) (c := (1 : ℝ))] with x hp hs hi
          change ((memLp_haarPacket _).toLp _) x = _
          rw [hp, hs]; change haarPacket _ x = c * (indicatorConstLp _ _ _ _) x; rw [hi]
          exact haarPacket_father_eq_indicator_dyadicBox (n : ℤ) cell x
      rw [heq, smul_smul, inv_mul_cancel₀ hc, one_smul] at hsmul; exact hsmul
    have hdisj : Disjoint (dyadicBox (n : ℤ) cell) (dyadicBoxFinsetUnion (n : ℤ) u) :=
      Set.disjoint_left.2 fun x hx hxu => by
        rcases Set.mem_iUnion₂.1 hxu with ⟨c', hc', hx'⟩
        exact Set.disjoint_left.1 (disjoint_dyadicBox_same_scale fun (h : cell = c') => hcell (h ▸ hc')) hx hx'
    have hEq : indicatorConstLp 2 (measurableSet_dyadicBoxFinsetUnion (n : ℤ) (insert cell u)) (hvol (insert cell u)) (1 : ℝ) =
        indicatorConstLp 2 (measurableSet_dyadicBox (n : ℤ) cell) (volume_dyadicBox_ne_top (n : ℤ) cell) (1 : ℝ) +
        indicatorConstLp 2 (measurableSet_dyadicBoxFinsetUnion (n : ℤ) u) (hvol u) (1 : ℝ) :=
      Lp.ext <| by
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_dyadicBoxFinsetUnion (n : ℤ) (insert cell u)) (hμs := hvol (insert cell u)) (c := (1 : ℝ)),
          Lp.coeFn_add (indicatorConstLp 2 (measurableSet_dyadicBox (n : ℤ) cell) (volume_dyadicBox_ne_top (n : ℤ) cell) (1 : ℝ))
            (indicatorConstLp 2 (measurableSet_dyadicBoxFinsetUnion (n : ℤ) u) (hvol u) (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (hs := measurableSet_dyadicBox (n : ℤ) cell) (hμs := volume_dyadicBox_ne_top (n : ℤ) cell) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (p := 2) (hs := measurableSet_dyadicBoxFinsetUnion (n : ℤ) u) (hμs := hvol u) (c := (1 : ℝ))]
          with x hL hA hB hU
        rw [hL, hA]; change Set.indicator (dyadicBoxFinsetUnion _ (insert cell u)) (fun _ => (1 : ℝ)) x = _ + _
        rw [hB, hU, show dyadicBoxFinsetUnion (n : ℤ) (insert cell u) = dyadicBox (n : ℤ) cell ∪ dyadicBoxFinsetUnion (n : ℤ) u from
          Set.ext fun y => by simp [dyadicBoxFinsetUnion, Finset.mem_insert]]
        exact congrFun (Set.indicator_union_of_disjoint hdisj (fun _ : Vec d => (1 : ℝ))) x
    rw [hEq]; exact Submodule.add_mem _ hbox ih

end GaussianFields

end
