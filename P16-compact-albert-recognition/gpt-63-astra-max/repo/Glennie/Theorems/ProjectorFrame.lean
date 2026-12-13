/- Spectral projectors and ordered diagonalization for spectrum {1,0,-1}. -/
module
public import Glennie.Diagonalization
public import Glennie.Compact.Slice

@[expose] public section
noncomputable section
namespace Glennie.SubmissionR03
set_option maxHeartbeats 1200000

private def Ordered (a b c : ℝ) :=
  ∃ g : CompactAutomorphism, g.equiv (diagonalAlbert a b c) = flatXN

private theorem swap01 {a b c} (h : Ordered b a c) : Ordered a b c := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g.comp realSwap01Automorphism,?_⟩
  change g.equiv (Glennie.swap01 _) = _
  simp [Glennie.swap01,diagonalAlbert,octConj]; exact hg

private theorem swap02 {a b c} (h : Ordered c b a) : Ordered a b c := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g.comp realSwap02Automorphism,?_⟩
  change g.equiv (Glennie.swap02 _) = _
  simp [Glennie.swap02,diagonalAlbert,octConj]; exact hg

theorem order (x : Albert) (hx : trace x = 0) (hn : inner x x = 2)
    (hc : inner x (jordan x x) = 0) : ∃ g : CompactAutomorphism, g.equiv x = flatXN := by
  obtain ⟨d,hd⟩ := native_diagonalization x
  have s := (d.map_trace x).trans hx
  have t := (d.inner_map x x).trans hn
  have u : inner (d.equiv x) (jordan (d.equiv x) (d.equiv x)) = 0 := by
    simpa only [inner,← d.map_jordan,d.map_trace] using hc
  rw [← diagonalAlbert_eq _ hd] at s t u
  generalize ha : (d.equiv x).d0 = a, hb : (d.equiv x).d1 = b,
    hc : (d.equiv x).d2 = c at s t u
  norm_num [diagonalAlbert,inner,trace,jordan_coord,oct_coord] at s t u
  have w : Ordered 1 0 (-1) := ⟨.refl,rfl⟩
  have ho : Ordered a b c := by
    have ha : a^2 = 1 ↔ _ := sq_eq_one_iff
    have hb : b^2 = 1 ↔ _ := sq_eq_one_iff
    grind [swap01,swap02]
  obtain ⟨g,hg⟩ := ho
  refine ⟨g.comp d,?_⟩
  rw [CompactAutomorphism.comp_apply,← diagonalAlbert_eq _ hd,ha,hb,hc,hg]

theorem projectorFrame_encoder (x) : encoder (projectorFrame x) = x := by
  simp [projectorFrame,encoder]; module

namespace Slice

theorem first_frame : Frame P := by
  constructor <;> norm_num [Fin.forall_fin_succ,P,projectorFrame,flatXN,trace,
    jordan_coord,oct_coord,Albert.ext_iff]

theorem projectorFrame_is_frame (x) (ht : trace x = 0) (hn : inner x x = 2)
    (hd : inner x (jordan x x) = 0) : Frame (projectorFrame x) := by
  obtain ⟨g,hg⟩ := order _ ht hn hd
  have e : projectorFrame x = fun i => g.symm.equiv (P i) := by
    funext i
    apply g.equiv.injective
    fin_cases i <;> simp [projectorFrame,P,g.map_jordan,g.map_unit,hg]
  rw [e]; exact g.symm.map_frame _ first_frame

end Slice
end Glennie.SubmissionR03
