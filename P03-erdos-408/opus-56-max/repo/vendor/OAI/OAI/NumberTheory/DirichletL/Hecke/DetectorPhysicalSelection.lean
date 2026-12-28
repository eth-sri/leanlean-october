module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorPhysicalBins
public import OAI.NumberTheory.DirichletL.Hecke.DetectorRelativePrime

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorPhysicalSelection

open HeckeFamily HeckePrimeAmplitudeBins

variable (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)

def physical {Row Slot : Type*} (row : Row→O) (W : Slot→ℝ→ℂ)
    (b w : Slot→ℝ) (z : Slot→ℂ) (U) (u) (s)  :=
  HeckePrimeRow.canonicalPrimeAmplitude M H (row u) (W s) (b s) (U^ w s) (z s)

section
variable {Slot : Type*} (slots : Finset Slot) (w g : Slot→ℝ)

def weightedMean  :=
  (∑ s∈slots,w s*g s)/ ∑ s∈slots,w s

theorem weightedMean_bounds
    (δ) (hw : ∀ s∈slots,0≤w s) (hL : 0<∑ s∈slots,w s)
    (hg : ∀ s∈slots,0≤g s ∧ g s≤δ/2) :
    0≤weightedMean slots w g ∧ weightedMean slots w g≤δ/2 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun s hs => mul_nonneg (hw s hs) (hg s hs).1)) hL.le
  · apply (div_le_iff₀ hL).mpr
    calc
      _ ≤ _ := Finset.sum_le_sum (fun s hs =>
        mul_le_mul_of_nonneg_left (hg s hs).2 (hw s hs))
      _ = _ := by rw [←Finset.sum_mul]; ring

end

omit [NeZero M] in
theorem select_physical_product {Row Slot } (rows : Finset Row) (hne : rows.Nonempty)
    (slots) (row) (W) (b w g)
    (zs) (U δ mesh binWidth z)
    (hU : 1<U) (hδ : 0≤δ) (hmesh : 0≤mesh) (hbin : 0<binWidth)
    (hw : ∀ s∈slots,0<w s) (hwm : ∀ s∈slots,w s≤mesh)
    (hL : 0<∑ s∈slots,w s) (hz : 0≤z) (hzL : z≤∑ s∈slots,w s)
    (hbins : ∀ u∈rows,∀ s∈slots,
      amplitude (U^ w s) (δ/2) binWidth (physical M H row W b w zs U u s)=g s) :
    ∃ selected : Finset Slot, selected⊆slots ∧ (∀ s∈selected,0<g s) ∧
      ∑ s∈selected,w s ≤z ∧
      ∀ u∈rows, U^(2*weightedMean slots w g*z-δ*mesh)≤
        ‖∏ s∈selected,physical M H row W b w zs U u s‖^2 := by
  obtain ⟨u0,hu0⟩ := hne
  have hg (s : Slot) (hs : s∈slots) : 0≤g s ∧ g s≤δ/2 := by
    rw [←hbins u0 hu0 s hs]
    exact amplitude_bounds _ _ _ _ (by positivity)
  obtain ⟨hq,hqδ⟩ := weightedMean_bounds slots w g δ (fun s hs => (hw s hs).le) hL hg
  obtain ⟨selected,hsub,hpositive,hlen,hspike⟩ := show ∃ T : Finset Slot, T⊆slots ∧ (∀ i∈T,0<g i) ∧ ∑ i∈T,w i ≤z ∧ ∀ Q : Slot→ℂ, (∀ i∈slots,amplitude (U^ w i) (δ/2) binWidth (Q i)=g i) → U^(2* weightedMean slots w g *z-δ*mesh)≤‖∏ i∈T,Q i‖^2 by
      have hmean : weightedMean slots w g * ∑ i∈slots,w i ≤∑ i∈slots,w i*g i := (by
            unfold weightedMean
            rw [div_mul_cancel₀ _ hL.ne'])
      obtain ⟨T,hTs,hTp,hTw,hTb⟩ := show ∃ T : Finset Slot, T⊆slots ∧ (∀ i∈T, 0<g i) ∧ ∑ i∈T, w i ≤z ∧ ∀ Q : Slot→ℂ, (∀ i∈slots, 0<g i → U^(2*w i*g i)≤‖Q i‖^2) → U^(2* weightedMean slots w g *z-δ*mesh)≤‖∏ i∈T, Q i‖^2 by
          have hw := (fun i hi => (hw i hi).le)
          obtain ⟨T,hTs,hTpos,hTz,hgain⟩ := show ∃ T : Finset Slot, T⊆slots ∧ (∀ i∈T, 0<g i) ∧ ∑ i∈T, w i ≤z ∧ weightedMean slots w g *z- δ / 2 *mesh≤∑ i∈T, w i*g i by
              have hG : 0≤ δ / 2 := (by positivity)
              classical
              obtain ⟨T,hTs,hTz,hTgain⟩ := OAI.SevenEighths.HeckeDetectorSlotSelection.whole_slots slots w _ (δ / 2) mesh hG hmesh
                hw hwm (fun i hi => le_max_right _ _) (fun i hi => max_le ((fun i hi => (hg i hi).2) i hi) hG)
                (weightedMean slots w g) z hq hqδ hz hzL (by
                      convert hmean using 1
                      apply Finset.sum_congr rfl
                      grind)
              let P := T.filter (fun i => 0<g i)
              have hPT : P⊆T := Finset.filter_subset _ _
              refine ⟨P,hPT.trans hTs,fun i hi => (Finset.mem_filter.mp hi).2, (Finset.sum_le_sum_of_subset_of_nonneg hPT (fun i hi _ => hw i (hTs hi))).trans hTz,?_⟩
              · have he : ∑ i∈T, w i*max (g i) 0 =∑ i∈P, w i*g i := by
                  calc
                    _ = _ := by
                      symm
                      apply Finset.sum_subset hPT
                      grind
                    _ = _ := Finset.sum_congr rfl (fun i hi => by
                      grind)
                linarith
          refine ⟨T,hTs,hTpos,hTz,?_⟩
          intro Q hQ
          have hUp : 0<U := by linarith
          calc
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hU.le (by
              have he : ∑ i∈T, 2*w i*g i =2* ∑ i∈T, w i*g i := by
                rw [Finset.mul_sum]
                ring
              linarith)
            _ = _ := Real.rpow_sum_of_pos hUp _ _
            _ ≤ _ := Finset.prod_le_prod₀ (fun i hi => Real.rpow_nonneg hUp.le _)
              (fun i hi => hQ i (hTs hi) (hTpos i hi))
            _ = _ := by rw [norm_prod,Finset.prod_pow]
      grind [squared_spike]
  grind
