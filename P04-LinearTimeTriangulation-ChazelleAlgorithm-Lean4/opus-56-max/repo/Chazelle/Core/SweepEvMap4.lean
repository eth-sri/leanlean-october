module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvMap2

/-!
# The sweep (WP-D), stages 2–3: the walk edges of `M₁` and `M` along the `C₁` part

At a valid `b₁`-offset `d` with a positive parameter, the walk edge of `C₁` at `(b₁ + d) % n₁`
and the walk edge of `C` at `mEdge d` are the same segment (`edge_corr`); hence a height code has
the same parameter in both models (`param_corr`).
-/

namespace Chazelle.Core

@[expose] public section

open Set WalkEmbed

namespace Sweep

section EdgeCorr

variable {d : ℕ} {t : ℝ}

variable {J : Merge.Junction}

section
variable (hP : J.P.Simple) (hv : MValid J d t) (htp : 0 < t)
include hP hv htp

/-- **The walk edges agree** at a valid offset with a positive parameter. -/
theorem edge_corr (s : ℝ) :
    J.whole.model.W.sidePt (mEdge J d) s =
      J.left.model.W.sidePt ((b₁ J + d) % J.left.model.W.n) s := by
  have hn := cm_n J.whole
  have_hm
  have_hm1_2
  obtain ⟨hdE, hgap, hsplit, -⟩ := hv
  have ht0 := htp.ne'
  have viaGen : ∀ d' : ℕ, d' < lL1 J + lL2 J →
      (b₁ J + d) % J.left.model.W.n =
        (6 + J.left.tpos J.m₁ + dq (lL1 J) J.lδ d') % J.left.model.W.n →
      lOff J + d' = Lst J + ψ J d →
      J.whole.model.W.sidePt (mEdge J d) s =
        J.left.model.W.sidePt ((b₁ J + d) % J.left.model.W.n) s := by
    intro d' hd' he hoff
    rw [show mEdge J d = (6 + J.whole.tpos (J.m₁ + 2 * J.m₂) + d') % J.whole.model.W.n by
        rw [mEdge_def, left_edge_eq, hoff], he]
    exact (corr_left0 J hP (empty_subset _) finite_empty).sidePt_eq hd' s
  have viaBox : ∀ d'' : ℕ, (hv' : ¬ VNotTop J) → d'' < 7 →
      (b₁ J + d) % J.left.model.W.n = (2 * J.left.m + 6 + d'') % J.left.model.W.n →
      gW J + (Lst J + ψ J d) = 2 * J.whole.m + 6 + d'' →
      J.whole.model.W.sidePt (mEdge J d) s =
        J.left.model.W.sidePt ((b₁ J + d) % J.left.model.W.n) s := by
    intro d'' hv' hd'' he hidx
    rw [show mEdge J d = (2 * J.whole.m + 6 + d'') % J.whole.model.W.n by
        rw [mEdge_def, hidx], he]
    exact (box_agree J hv').sidePt_eq hd'' s
  by_cases hVNT : VNotTop J
  · have_hlOff
    have hL := lL1_add_lL2 J
    rw [show E₁ J = llen J + J.lδ by unfold E₁; omega] at hdE
    rw [hb] at viaGen ⊢
    by_cases hdl : d < lL1 J
    · have_hψ
      refine viaGen d (by omega) ?_ (by omega)
      grind
    · by_cases hδ : J.lδ = 0
      · have := lL2_of_lδ hδ; omega
      · have hδ' : 0 < J.lδ := by omega
        obtain ⟨h7, hl1⟩ := left_G hδ'
        rw [h7] at hgap hsplit hdE
        have hψ : ψ J d = d - 7 := by
          unfold ψ; grind
        refine viaGen (d - 7) (by omega) ?_ (by omega)
        unfold dq; rw [auto ite_eq_right, h7, show d - 7 + 7 = d by grind]
  · obtain ⟨hτ0, hδ0⟩ := nvt_left J hP hVNT
    have_hψ
    by_cases hbox : Lst J < lOff J
    · obtain ⟨-, hlo⟩ := caseB_facts J hbox
      have_hb
      rw_E₁
      rw [hb] at viaGen ⊢
      by_cases hd7 : d < 7
      · have := auto viaBox d hVNT hd7 _ (by rw [hψ]; unfold gW; omega)
        grind
      · refine viaGen (d - 7) (by omega) ?_ (by omega)
        unfold dq; rwd [ite_eq_left, hτ0, cm_n J.left, show 2 * J.left.m + 6 + d = (6 + 0 + (d - 7)) + (2 * J.left.m + 7) by omega,
          Nat.add_mod_right]
    · obtain ⟨hτs⟩ := caseC_facts J hVNT hbox
      have_hb_2
      rw_E₁
      rw [hb, hτ0] at viaGen ⊢
      by_cases hd2 : d < 2 * J.m₁
      · refine viaGen d (by omega) ?_ (by omega)
        grind
      · have := auto viaBox (d - 2 * J.m₁) hVNT _ _ (by rw [hψ]; unfold gW; omega)
        grind

/-- **A height code has the same parameter** in `M` at `mEdge d` and in `M₁` at `(b₁ + d) % n₁`
(valid offset, positive parameter). -/
theorem param_corr
    (Q : Polygon) (h : ℕ) :
    J.whole.model.param Q ⟨mEdge J d, h⟩ =
      J.left.model.param Q ⟨(b₁ J + d) % J.left.model.W.n, h⟩ := by
  have e0 := edge_corr hP hv htp 0
  have e1 := edge_corr hP hv htp 1
  simp only [Chazelle.Chain.sidePt_zero] at e0
  have hwa : J.whole.model.wa (mEdge J d) =
      J.left.model.wa ((b₁ J + d) % J.left.model.W.n) := e0
  have hwb : J.whole.model.wb (mEdge J d) =
      J.left.model.wb ((b₁ J + d) % J.left.model.W.n) := by
    unfold Model.wb
    rw [Nat.mod_add_mod]
    unfold Polygon.sidePt at e1
    grind
  unfold Model.param
  grind
