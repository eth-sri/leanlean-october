module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorRowCountCrossing

public section

namespace OAI

open scoped Classical

namespace SevenEighths.HeckeDetectorSlotSelection

theorem whole_slots {α } (s) (w g : α→ℝ) (G mesh)
    (hG : 0≤G) (hmesh : 0≤mesh)
    (hw : ∀ i∈s, 0≤w i) (hwm : ∀ i∈s, w i≤mesh)
    (hg : ∀ i∈s, 0≤g i) (hgG : ∀ i∈s, g i≤G)
    (q z) (hq : 0≤q) (hqG : q≤G) (hz : 0≤z)
    (hzs : z≤∑ i∈s, w i) (hmean : q* ∑ i∈s, w i ≤∑ i∈s, w i*g i) :
    ∃ T : Finset α, T⊆s ∧ ∑ i∈T, w i ≤z ∧ q*z-G*mesh≤∑ i∈T, w i*g i := by
  classical
  induction s using Finset.strongInductionOn generalizing q z with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a,ha,hmax⟩ := s.exists_max_image g hs
      by_cases hza : z≤w a
      · refine ⟨∅,Finset.empty_subset _,by simpa using hz,?_⟩
        have hzmesh : z≤mesh := by grind
        have hprod := mul_le_mul hqG hzmesh hz hG
        grind
      let s' := s.erase a
      have hsub : s'⊆s := Finset.erase_subset a s
      have hsum : ∑ i∈s, w i=w a+∑ i∈s', w i := by
        simpa [s',add_comm] using (Finset.sum_erase_add s w ha).symm
      have hgain : ∑ i∈s, w i*g i=w a*g a+∑ i∈s', w i*g i := by
        simpa [s',add_comm] using (Finset.sum_erase_add s (fun i => w i*g i) ha).symm
      let W := ∑ i∈s', w i
      let A := ∑ i∈s', w i*g i
      have hW : 0<W := by linarith
      have hAg : A≤W*g a := by
        calc
          _ ≤ ∑ i∈s', w i*g a := Finset.sum_le_sum (fun i hi =>
            mul_le_mul_of_nonneg_left (hmax i (hsub hi)) (hw i (hsub hi)))
          _ = _ := by rw [Finset.sum_mul]
      let q' := A/W
      have hq'a : q'≤g a := (div_le_iff₀ hW).mpr (by linarith)
      have hq'G : q'≤G := by grind
      have he := div_mul_cancel₀ A hW.ne'
      obtain ⟨T,hTs,hTz,hTgain⟩ := ih s' (Finset.erase_ssubset ha)
        (fun i hi => hw i (hsub hi)) (fun i hi => hwm i (hsub hi))
        (fun i hi => hg i (hsub hi)) (fun i hi => hgG i (hsub hi))
        q' _ (div_nonneg (Finset.sum_nonneg (fun i hi => mul_nonneg (hw i (hsub hi)) (hg i (hsub hi)))) hW.le) hq'G (sub_nonneg.mpr (lt_of_not_ge hza).le) (by linarith) he.le
      refine ⟨insert a T,Finset.insert_subset_iff.mpr ⟨ha,hTs.trans hsub⟩,?_,?_⟩
      · grind
      · rw [Finset.sum_insert (fun h => (Finset.mem_erase.mp (hTs h)).1 rfl)]
        have hprefix : q*z≤w a*g a+q'*(z-w a) := by
          rw [hsum,hgain] at hmean
          change q*(w a+W)≤w a*g a+A at hmean
          rw [←he] at hmean
          by_cases hqq : q≤q'
          · nlinarith [mul_le_mul_of_nonneg_right hqq hz, mul_le_mul_of_nonneg_left hq'a (hw a ha)]
          · have h1 := mul_le_mul_of_nonneg_left hzs (show 0≤q-q' by linarith)
            rw [hsum] at h1
            linarith
        linarith
    · have he : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      refine ⟨∅,Finset.empty_subset _,by simpa using hz,?_⟩
      nlinarith
