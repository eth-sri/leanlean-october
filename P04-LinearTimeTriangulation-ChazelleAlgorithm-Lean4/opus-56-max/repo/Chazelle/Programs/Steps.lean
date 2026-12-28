module

public import Chazelle.Auto
public import Chazelle.Programs.Tactics
public import Chazelle.Auto
public import Mathlib.Tactic
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shared proof steps

Set-up steps that many files repeat: standard facts about the sheared polygon, frames of register
blocks, case splits.  The names they introduce and use are those of the surrounding proof.
-/

public section

open Set Filter Topology Metric Real

set_option hygiene false

macro "obtain_hHc" : tactic => `(tactic| (
    obtain ⟨-, hHc, hoff⟩ := Chazelle.Chain.sideSector hav hvdm (S := ∅) hr
      (fun _ _ h => h.elim)
    have hHsec : ∀ x ∈ ball v r ∩ {x | sideLeftOf a v (v + ((-τ, 0) : Point)) x},
        sideCcw ((-τ, 0) : Point) (x - v) (a - v) := by
      intro x hx
      have : sideLeftOf a v (v + ((-τ, 0) : Point)) x := hx.2
      rwa [sideLeftOf_iff, add_sub_cancel_left] at this
    have hHfree : ball v r ∩ {x | sideLeftOf a v (v + ((-τ, 0) : Point)) x} ⊆
        freeIn M.D F := by
      intro x hx
      have hxs : sideLeft M.W p 0 x :=
        (hsecv x).2 (Chazelle.Chain.sideCcw_sub_right hB0 hdm0 hA0 hdm (hHsec x hx))
      refine hchord x hx.1 hxs ?_
      intro hxF
      obtain ⟨s', hs'0, hxs'⟩ := hray x hx.1 hxs hxF
      have h5 := hHsec x hx
      rw [hxs'] at h5
      refine Chazelle.Chain.sideCcw_not_ray_left hdm0 ?_ ?_ h5
      · unfold sideCross; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      · unfold sideDot; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        nlinarith [mul_nonneg hs'0 (mul_self_nonneg τ)]
    have hs₁H : rayPt v τ s₁ ∈ ball v r ∩ {x | sideLeftOf a v (v + ((-τ, 0) : Point)) x} := by
      refine ⟨hs₁B', ?_⟩
      show sideLeftOf a v (v + ((-τ, 0) : Point)) (rayPt v τ s₁)
      rw [sideLeftOf_iff, add_sub_cancel_left, rayPt_sub, sideCcw_smul hs₁pos']
      exact ccw_half_right h))

macro "obtain_hHc_2" : tactic => `(tactic| (
    obtain ⟨-, hHc, hoff⟩ := Chazelle.Chain.sideSector hvdm hbv (S := ∅) hr
      (fun _ _ h => h.elim)
    have hHsec : ∀ x ∈ ball v r ∩ {x | sideLeftOf (v + ((-τ, 0) : Point)) v b x},
        sideCcw (b - v) (x - v) ((-τ, 0) : Point) := by
      intro x hx
      have : sideLeftOf (v + ((-τ, 0) : Point)) v b x := hx.2
      rwa [sideLeftOf_iff, add_sub_cancel_left] at this
    have hHfree : ball v r ∩ {x | sideLeftOf (v + ((-τ, 0) : Point)) v b x} ⊆
        freeIn M.D F := by
      intro x hx
      have hxs : sideLeft M.W p 0 x :=
        (hsecv x).2 (Chazelle.Chain.sideCcw_sub_left hB0 hdm (hHsec x hx))
      refine hchord x hx.1 hxs ?_
      intro hxF
      obtain ⟨s', hs'0, hxs'⟩ := hray x hx.1 hxs hxF
      have h5 := hHsec x hx
      rw [hxs'] at h5
      refine Chazelle.Chain.sideCcw_not_ray_right hdm0 ?_ ?_ h5
      · unfold sideCross; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      · unfold sideDot; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        nlinarith [mul_nonneg hs'0 (mul_self_nonneg τ)]
    have hs₁H : rayPt v τ s₁ ∈ ball v r ∩ {x | sideLeftOf (v + ((-τ, 0) : Point)) v b x} := by
      refine ⟨hs₁B', ?_⟩
      show sideLeftOf (v + ((-τ, 0) : Point)) v b (rayPt v τ s₁)
      rw [sideLeftOf_iff, add_sub_cancel_left, rayPt_sub, sideCcw_smul hs₁pos']
      exact ccw_half_left h))

macro "have_hQn" : tactic => `(tactic| (
    have hQn : P.sheared.n = P.n := shear_n _ _))

macro "obtain_v6SE" : tactic => `(tactic| (
    obtain ⟨v6SE, v6SH, v6EE, v6EH⟩ := faceRead_val c₅.nmem c₅.nreg hK₅.2.1
    have hsj := hseqv _ hj1
    have hothers : agreesOn r c₆ c, bandOf r ∉ oracleBands → (r < sw 1102 ∨ sw 1203 < r) := by
      intro r hr hrr
      have n1 := fun q h1 (h2 : q ≤ sw 1203) => out_ne hrr h1 h2
      rw [(show ∀ r, (r < sw 1102 ∨ sw 1203 < r) → c₆.nreg r = c₅.nreg r by
          intro r hr; rw [hc6]; exact auto regB_out) r hrr,
        c5r r (n1 _ (by unfold lX sw; norm_num) (by unfold lX sw; norm_num))
          (n1 _ (by unfold lY sw; norm_num) (by unfold lY sw; norm_num))
          (n1 _ (by unfold lR0 sw; norm_num) (by unfold lR0 sw; norm_num))
          (n1 _ (by unfold lR1 sw; norm_num) (by unfold lR1 sw; norm_num))
          (n1 _ (by unfold lR2 sw; norm_num) (by unfold lR2 sw; norm_num)),
        k4' r (n1 _ (by unfold lJP sw; norm_num) (by unfold lJP sw; norm_num))
          (n1 _ (by unfold lJN sw; norm_num) (by unfold lJN sw; norm_num)),
        c3r r (n1 _ (by unfold lX sw; norm_num) (by unfold lX sw; norm_num))
          (n1 _ (by unfold lA sw; norm_num) (by unfold lA sw; norm_num))
          (n1 _ (by unfold lSB sw; norm_num) (by unfold lSB sw; norm_num))
          (n1 _ (by unfold lAB sw; norm_num) (by unfold lAB sw; norm_num)),
        c2r r (n1 _ (by grind) (by grind))]
      exact keep1 r hr (n1 _ (by unfold lJ sw; norm_num) (by unfold lJ sw; norm_num))
    have hR : agreesOn q c₆ c₅, (q = lR0 ∨ q = lR1 ∨ q = lR2) := by
      rintro q (rfl | rfl | rfl) <;> apply (show ∀ q, q ≠ lX → q ≠ lY → q ≠ fSE → q ≠ fSH → q ≠ fEE → q ≠ fEH →
        c₆.nreg q = c₅.nreg q by
                                         intro q h1 h2 h3 h4 h5 h6; rw [hc6]; exact auto faceRead_other) <;>
        simp [lR0, lR1, lR2, lX, lY, fSE, fSH, fEE, fEH, sw]))

macro "have_hdp" : tactic => `(tactic| (
    have hdp : sideCcw (b - v) ((τ, 0) : Point) (a - v) := by
      have := (hsecv _).1 (hsec 1 one_pos)
      rwa [hwv, rayPt_sub, one_smul] at this
    have hdm : sideCcw (b - v) ((-τ, 0) : Point) (a - v) := by
      have := (hsecv _).1 hx₂
      rwa [hwv, rayPt_sub, sideCcw_smul hs₂0] at this
    have hBdm : ¬ (sideCross (b - v) ((-τ, 0) : Point) = 0 ∧
        0 < sideDot (b - v) ((-τ, 0) : Point)) := by
      rintro ⟨h1, h2⟩
      simp only [sideCross, sideDot, Prod.fst_sub, Prod.snd_sub] at h1 h2
      have hb2 : b.2 = v.2 := by
        grind
      set k := -(τ * (b.1 - v.1)) with hk
      have hk0 : 0 < k := by grind
      set s := min d k / 2 with hs
      have hmin : 0 < min d k := lt_min hd hk0
      have hs0 : 0 < s := by grind
      have hsd : s < d := by linarith [min_le_left d k]
      have hsk : s ≤ k := by linarith [min_le_right d k]
      have hmem : rayPt v (-τ) s ∈ M.D := by grind
      apply hM.trace p hp (s / k) (div_nonneg hs0.le hk0.le) ((div_le_one hk0).2 hsk)
      have e : M.W.sidePt p (s / k) = rayPt v (-τ) s := by
        unfold Polygon.sidePt
        apply point_ext
        · simp only [lerp_fst, rayPt_fst]
          grind
        grind
      grind
    have hdich : 0 < sideCross (b - v) ((τ, 0) : Point) ∨ 0 < sideCross ((τ, 0) : Point) (a - v) := by
      rcases hdp with ⟨-, h2, -⟩ | ⟨-, h2⟩ | ⟨-, -, h3⟩ | ⟨h1, h2, h3⟩
      · grind
      · omega
      · grind
      · rcases lt_trichotomy (sideCross (b - v) ((τ, 0) : Point)) 0 with h4 | h4 | h4
        · exact Or.inr (auto cross_dir_aux)
        all_goals grind [sideCross, sideDot]))

macro "set_c₃" : tactic => `(tactic| (
    set c₃ := { c₂ with nreg := upd c₂.nreg 50120 (c₂.nreg 50201 - c₂.nreg 50081) }
      with hc₃
    obtain ⟨c₄, k₄, e₄, hk₄, f₄, hE₄, sa, ia, la, va, -⟩ := tvLoad_exec c₃ (hE₂.frame (exec_frameB e₃ (B := fun r => r == 50120)
        (by decide)) e₃.wb_right (by decide)) (i := e - 6)
      (by rw [hc₃]; simp only [upd_same]; rw [q01, hE₂.r81]) (by omega)
      (dst := 50133) (by norm_num)
    have w₄ := e₄.wb_right
    obtain ⟨c₅, k₅, e₅, hk₅, q⟩ : runsEq P W (block [.constN 50160 0,
        .subN 50161 50202 50032]) c₄ 2 c₅, (c₅.nreg 50160 = 0 ∧
          c₅.nreg 50161 = hc - 1 ∧ keeps c₅ c₄ [50160, 50161]) := by
      exec_block
      · omega
      · refine ⟨rfl, by config_simp, ?_, by grind⟩
        config_simp
        rwd [f₄.1, f₄.1, hc₃]
        simp only
        rwd [upd_other, upd_other, q02, hE₂.r32]))

macro "obtain_c₄" : tactic => `(tactic| (
    obtain ⟨c₄, k₄, e₄, hk₄, f₄, E₄, sp₁, hsp₁, in₁⟩ := auto hostPt_exec c₃ ⟨e₃.wb_right, by rwd [r₃, E₂.h60],
          by rwd [r₃, E₂.h61], by rwd [r₃, E₂.h67],
          by rwd [r₃, E₂.h68], by rwd [r₃, E₂.h69],
          by rw [(auto exec_frameB e₃ (B := Bl [50087, 50091])).2.2.1, E₂.mem,
            f₁.2.2.1]⟩
    obtain ⟨c₅, k₅, e₅, hk₅, a₅, q91', r₅⟩ : runsEq P W (block [.copyN 50040 50046, .copyN 50041 50047, .copyN 50042 50048, .copyN 50091 50079]) c₄ 4 c₅,
      c₅.SymPtIn 50040 sp₁ ∧ c₅.nreg 50091 = sideE m (j + 1) ∧
        keeps c₅ c₄ [50040, 50041, 50042, 50091] := by
      have hw₄ := e₄.wb_right
      exec_block
      refine ⟨rfl, symPtIn_copy in₁ (by config_simp) (by config_simp) (by config_simp), ?_,
        fun r h1 h2 h3 h4 => by simp [h1, h2, h3, h4]⟩
      grind
    obtain ⟨c₆, k₆, e₆, hk₆, f₆, -, sp₂, hsp₂, in₂⟩ := auto hostPt_exec c₅ ⟨e₅.wb_right, by rwd [r₅, E₄.h60],
          by rwd [r₅, E₄.h61],
          by rwd [r₅, E₄.h67],
          by rwd [r₅, E₄.h68],
          by rwd [r₅, E₄.h69],
          by rw [(auto exec_frameB e₅ (B := Bl [50040, 50041, 50042, 50091])).2.2.1,
            E₄.mem]⟩ hH hwf
      _ haW hNW _ _ q91' hs
    obtain ⟨c₇, k₇, e₇, hk₇, a₇, b₇⟩ : runsEq P W (block [.copyN 50043 50046, .copyN 50044 50047, .copyN 50045 50048]) c₆ 3 c₇,
      c₇.SymPtIn 50040 sp₁ ∧ c₇.SymPtIn 50043 sp₂ := by
      have hw₆ := e₆.wb_right
      exec_block
      exact ⟨rfl, symPtIn_copy (symPtIn_copy a₅ (auto f₆.1) (auto f₆.1)
          (auto f₆.1)) (by config_simp) (by config_simp) (by config_simp),
        symPtIn_copy in₂ (by config_simp) (by config_simp) (by config_simp)⟩))

macro "have_hclle" : tactic => `(tactic| (
    have hclle : ∀ y : ℝ, (∀ p ∈ U, p.2 < y) → ∀ p ∈ closure U, p.2 ≤ y := fun y hy =>
      fun p hp => closure_minimal (fun x hx => (hy x hx).le)
        (isClosed_le continuous_snd continuous_const) hp
    have hclge : ∀ y : ℝ, (∀ p ∈ U, y < p.2) → ∀ p ∈ closure U, y ≤ p.2 := fun y hy =>
      fun p hp => closure_minimal (fun x hx => (hy x hx).le)
        (isClosed_le continuous_const continuous_snd) hp
    set E₁ := {c | c ∈ G ∧ ∃ z ∈ c, z ∈ D ∧ z ∈ closure U ∧ (z.2 = y₂ ∨ (q.2 < z.2 ∧ z.2 < y₂))}
      with hE₁
    set E₂ := {c | c ∈ G ∧ ∃ z ∈ c, z ∈ D ∧ z ∈ closure U ∧ (z.2 = y₁ ∨ (y₁ < z.2 ∧ z.2 < q.2))}
      with hE₂))

macro "have_e₃" : tactic => `(tactic| (
    have e₃ := Exec.addN (P := P) e₂.wb_right 50120 50120 50032
      (by rw [auto f₂.1, q20, hE₂.r32]; omega)
    set c₃ := { c₂ with nreg := upd c₂.nreg 50120 (c₂.nreg 50120 + c₂.nreg 50032) }
      with hc₃
    obtain ⟨c₄, k₄, e₄, hk₄, f₄, hE₄, s₂, i₂, l₂, v₂, x₂⟩ := auto tvLoad_exec c₃ (hE₂.step e₃ (by decide)) (i := i + 1)
      (by rw [hc₃]; simp [f₂.1 _ (by decide : Btv 50130 50120 = false) ▸ q20, hE₂.r32])
      _ (dst := 50136)
    obtain ⟨c₅, k₅, e₅, hk₅, v₅, r₅⟩ := auto edgeIdxS_exec c₄ e₄.wb_right _
      hE₄.r32 (symPtIn_keep (symPtIn_of_eq i₁ fun j h1 h2 => by
        rw [hc₃]; simp [show j ≠ 50120 by omega]) f₄
        (by intro j h1 h2; interval_cases j <;> decide)) i₂ l₁ l₂))

macro "obtain_y1" : tactic => `(tactic| (
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩ := d.lay))

macro "exact_k" : tactic => `(tactic| (
    exact ⟨⟨(k _ (by norm_num) (by norm_num)).trans R.chain.h21,
        (k _ (by norm_num) (by norm_num)).trans R.chain.h22,
        (k _ (by norm_num) (by norm_num)).trans R.chain.h23,
        (k _ (by norm_num) (by norm_num)).trans R.chain.h26,
        (k _ (by norm_num) (by norm_num)).trans R.chain.h28,
        (k _ (by norm_num) (by norm_num)).trans R.chain.h29, h91, h93, h96⟩,
      (k _ (by norm_num) (by norm_num)).trans R.h00, (k _ (by norm_num) (by norm_num)).trans R.h01,
      (k _ (by norm_num) (by norm_num)).trans R.h02, (k _ (by norm_num) (by norm_num)).trans R.h03,
      (k _ (by norm_num) (by norm_num)).trans R.h04, (k _ (by norm_num) (by norm_num)).trans R.h09,
      (k _ (by norm_num) (by norm_num)).trans R.h13, (k _ (by norm_num) (by norm_num)).trans R.h20,
      (k _ (by norm_num) (by norm_num)).trans R.h27, (k _ (by norm_num) (by norm_num)).trans R.h31,
      (k _ (by norm_num) (by norm_num)).trans R.h32, (k _ (by norm_num) (by norm_num)).trans R.h33,
      (k _ (by norm_num) (by norm_num)).trans R.h34, (k _ (by norm_num) (by norm_num)).trans R.h35,
      (k _ (by norm_num) (by norm_num)).trans R.h36, h90, h92⟩))

macro "filter_upwards_eventually_offset_l" : tactic => `(tactic| (
    filter_upwards [hM.eventually_offset_left hp ht (lt_min hr₁ hr₂)] with δ hδ
    apply (show H ⊆ U by
        rw [Chazelle.Chain.regionsIn_eq_component hU ((show L ⊆ U by
            rw [Chazelle.Chain.regionsIn_eq_component hU hzU]
            exact (isPreconnected_Ico.image _ (by fun_prop : Continuous fun s' : ℝ => ((z.1 + s', z.2) : Point)).continuousOn).subset_connectedComponentIn ⟨0, (by grind), by grind⟩ (by
                rintro _ ⟨s', hs', rfl⟩
                exact ⟨hseg s' hs', hzc _ rfl⟩)) hwL)]
        exact (((convex_ball _ _).inter (convex_det_pos _ _ 1)).isPreconnected).subset_connectedComponentIn (by
            refine ⟨?_, ?_⟩
            · rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
              simp only [hqdef, sub_self, abs_zero]
              rw [max_lt_iff, show z.1 + (s - ε) - (z.1 + s) = -ε by ring, abs_neg, abs_of_pos hε0]
              grind
            · simp only [mem_ofPred_eq, one_mul]
              rw [show det u v ((z.1 + (s - ε), z.2) : Point) = det u v q + ε * (v.2 - u.2) by
                  grind, show det u v q = 0 by
                  grind [Polygon.sidePt]]
              nlinarith) (by
            rintro x ⟨hx1, hx2⟩
            refine ⟨?_, hb₁ (ball_subset_ball (min_le_left _ _) hx1)⟩
            by_contra hxD
            refine hcl x ?_ hxD ?_
            · rw [hq]; exact ball_subset_ball (min_le_right _ _) hx1
            · rw [sideLeft_edge hne ht]; grind))
    refine ⟨by grind, ?_⟩
    simp only [mem_ofPred_eq, one_mul]))

macro "have_hwv" : tactic => `(tactic| (
    have hwv : M.W.sidePt p 0 = M.W.vtx p := Chazelle.Chain.sidePt_zero _ _
    set v := M.W.vtx p with hv
    set a := M.W.vtx ((p + M.W.n - 1) % M.W.n) with ha
    set b := M.W.vtx ((p + 1) % M.W.n) with hb))

macro "obtain_c₀" : tactic => `(tactic| (
    obtain ⟨c₀, hc₀, z₀, hz₀, hz₀D, hz₀U, h0, hq0⟩ := hA
    have hz₀T := hmid z₀ hz₀D (hcl hz₀U) h0 (hq0.trans hqT.2.1)
    have hsub1 : E₂ ⊆ {c₀} := by
      rintro c ⟨hc, z, hz, hzD, hzU, hzc⟩
      have hz0 := hclge _ (habove c₀ hc₀.1 z₀ hz₀ hz₀T hq0) z hzU
      have hmz : y₁ < z.2 ∧ z.2 < q.2 := by
        grind
      have hzT := hmid z hzD (hcl hzU) hmz.1 (hmz.2.trans hqT.2.1)
      exact eq_of_common (hG c hc) (hG c₀ hc₀.1) (hslice c hc z hz hzT z₀ hz₀T (le_antisymm hz0 (hclge _ (habove c hc z hz hzT hmz.2) z₀ hz₀U))) hz₀ hz₀D))

macro "obtain_c₀_2" : tactic => `(tactic| (
    obtain ⟨c₀, hc₀, z₀, hz₀, hz₀D, hz₀U, hq0, h0⟩ := hA
    have hz₀T := hmid z₀ hz₀D (hcl hz₀U) (hqT.1.trans hq0) h0
    have hsub1 : E₁ ⊆ {c₀} := by
      rintro c ⟨hc, z, hz, hzD, hzU, hzc⟩
      have hz0 := hclle _ (hbelow c₀ hc₀.1 z₀ hz₀ hz₀T hq0) z hzU
      have hmz : q.2 < z.2 ∧ z.2 < y₂ := by
        grind
      have hzT := hmid z hzD (hcl hzU) (hqT.1.trans hmz.1) hmz.2
      exact eq_of_common (hG c hc) (hG c₀ hc₀.1) (hslice c hc z hz hzT z₀ hz₀T (le_antisymm (hclle _ (hbelow c hc z hz hzT hmz.1) z₀ hz₀U) hz0)) hz₀ hz₀D))

macro "have_hup" : tactic => `(tactic| (
    have hup : Tendsto (fun ε : ℝ => ((z.1, z.2 + ε) : Point)) (𝓝[>] 0) (𝓝 z) :=
      ((by fun_prop : Continuous fun ε : ℝ => ((z.1, z.2 + ε) : Point)).tendsto' 0 z
        (by simp)).mono_left nhdsWithin_le_nhds
    have hdn : Tendsto (fun ε : ℝ => ((z.1, z.2 - ε) : Point)) (𝓝[>] 0) (𝓝 z) :=
      ((by fun_prop : Continuous fun ε : ℝ => ((z.1, z.2 - ε) : Point)).tendsto' 0 z
        (by simp)).mono_left nhdsWithin_le_nhds))

macro "have_hslice" : tactic => `(tactic| (
    have hslice : ∀ c ∈ G, ∀ z ∈ c, z ∈ T → ∀ w ∈ T, w.2 = z.2 → w ∈ c := by
      intro c hc z hz hzT w hwT hwz
      obtain ⟨y, a, b, hh, rfl⟩ := hG c hc
      refine mem_of_joined hh hz (hTD hzT) (hwz.trans hz.1) fun s h1 h2 => hTD ?_
      apply (Geometry.segment_subset_of_convex (convex_tr _ _ _ _) hzT hwT)
      rw [Visibility.segment_horizontal_eq_hseg hwz.symm]
      exact ⟨hz.1.symm, h1, h2⟩
    have hno : ∀ c ∈ G, ∀ z ∈ c, z ∈ T → ∀ p ∈ U, p.2 ≠ z.2 := fun c hc z hz hzT p hp he =>
      ((connectedComponentIn_subset _ _) hp).2 ⟨c, hc, hslice c hc z hz hzT p (hUT hp) he⟩
    have hUc := (isPreconnected_connectedComponentIn : IsPreconnected U)
    have hbelow : ∀ c ∈ G, ∀ z ∈ c, z ∈ T → q.2 < z.2 → ∀ p ∈ U, p.2 < z.2 := by
      intro c hc z hz hzT hqz
      have := hUc.subset_left_of_subset_union (isOpen_lt continuous_snd continuous_const)
        (isOpen_lt continuous_const continuous_snd)
        (auto Set.disjoint_left.2)
        (fun p hp => (lt_or_gt_of_ne (hno c hc z hz hzT p hp)).elim Or.inl Or.inr)
        ⟨q, mem_connectedComponentIn hqf, hqz⟩
      exact fun p hp => this hp))

macro "have_gR" : tactic => `(tactic| (
    have gR' : agreesOn r c₃ c, R ≤ r → r < R + 100 := fun r h1 h2 => by
      have := auto gR (r - R)
      rwa [show R + (r - R) = r by omega] at this
    obtain ⟨c₄, k₄, e₄, hk₄, pc₄, r₄, m₄, rr₄, rm₄, o₄⟩ := auto selB_exec (P := P) c₃ e₃.wb_right hW
      (L := L) (hx := R + 10 + 2 * ℓ) (hy := R + 11 + 2 * ℓ) (z := R + 30) (N := L + 10)
      (S := L + 4) (Cn := L + 8) (hpA := R + 30 + ℓ) (hpB := R + 9) (c1 := R + 120)
      (c2 := R + 140) (c3 := R + 160) (c4 := R + 180) (c5 := R + 200) (c6 := R + 220)
      (by intro e o ho; cases e <;> simp only [End.regs] <;> omega) _ _
      _ _ t1.1 t2.1 t3.1 t4.1 t5.1 t6.1
    refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, by simp only [cmpList, List.length_cons, List.length_nil] at hk₁; omega,
      ?_, ?_⟩))

macro "simp_nreg_mk" : tactic => `(tactic| (
    simp only [Config.nreg_mk, upd]; split_ifs <;> first | rfl | omega))

macro "have_harcv" : tactic => `(tactic| (
    have harcv : ∀ a, a < N₂.arcs.length →
        c.nmem (c.nmem (c.nreg (sw 4) + 4) + 5 * a) = (N₂.arc a).reg ∧
        c.nmem (c.nmem (c.nreg (sw 4) + 4) + 5 * a + 1) = (N₂.arc a).s.edge ∧
        c.nmem (c.nmem (c.nreg (sw 4) + 4) + 5 * a + 2) = (N₂.arc a).s.hgt ∧
        c.nmem (c.nmem (c.nreg (sw 4) + 4) + 5 * a + 3) = (N₂.arc a).e.edge ∧
        c.nmem (c.nmem (c.nreg (sw 4) + 4) + 5 * a + 4) = (N₂.arc a).e.hgt :=
      hNA.2.2.2.2.2.2.1
    have hTBW : c.nreg TBR ≤ W := by omega
    have hb1 : ∀ v, v < N₂.arcs.length → c.nmem (c.nreg (sw 4) + 6) + v ≤ W ∧
        c.nmem (c.nreg (sw 4) + 4) + 5 * c.nmem (c.nmem (c.nreg (sw 4) + 6) + v) + 4 ≤ W := by
      intro v hv
      grind
    refine IRS.seq (IRS.block nbrRegsL hI₄ (nbrRegsL_ok _ _ (by
        intro p hp
        rw [c4SB, c4AB, hm4]
        rcases hp with h | h | h <;> grind
        all_goals grind))) ?_))

macro "have_hgn" : tactic => `(tactic| (
    have hgn : ((6 + J.whole.tpos J.m₁ : ℕ) : ℝ) < J.whole.model.W.n := by
      exact_mod_cast hC.hg))

macro "refine_q" : tactic => `(tactic| (
    refine ⟨?_, fun q hq => by rw [e']; simp [regB, regI, upd, hq]⟩
    rw [e']; simp only [regB, regI, upd, ite_true]))

macro "rintro_c" : tactic => `(tactic| (
    rintro c' ⟨c₁, c₂, hm, e1, e2, hpost, f1, hk, hA, hm'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e1 f1))

macro "rw_nreg" : tactic => `(tactic| (
    rw [show decide (c₃.nreg (R + 30 + ℓ) < c₃.nreg (R + 9)) = true by
        grind] at pc₄
    rw [auto ite_yes]
    unfold cut1
    rw [cutK_eq_selT (M.key Q a) (M.key Q b) (M.key Q ⟨x, 0⟩) (M.key Q ⟨y, 0⟩) a b ⟨x, 0⟩
      ⟨y, 0⟩ (c1 := decide (c₃.nreg (R + 120) = 1)) (c2 := decide (c₃.nreg (R + 140) = 1))
      (c3 := decide (c₃.nreg (R + 160) = 1)) (c4 := decide (c₃.nreg (R + 180) = 1))
      (c5 := decide (c₃.nreg (R + 200) = 1)) (c6 := decide (c₃.nreg (R + 220) = 1))
      (by rw [decide_eq_true_iff]; exact t1.2) (by rw [decide_eq_true_iff]; exact t2.2)
      (by rw [decide_eq_true_iff]; exact t3.2) (by rw [decide_eq_true_iff]; exact t4.2)
      (by rw [decide_eq_true_iff]; exact t5.2) (by rw [decide_eq_true_iff]; exact t6.2)]))

macro "refine_script" : tactic => `(tactic| (
    refine ⟨?_, ?_, ?_⟩))

macro "obtain_c₁" : tactic => `(tactic| (
    obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.subN 50120 50201 50081,
        .addN 50143 50053 50053]) c 2 c₁, (c₁.nreg 50120 = e - 6 ∧
          c₁.nreg 50143 = 2 * C.m ∧ keeps c₁ c [50120, 50143]) := by
      have hw := hE.wb
      exec_block
      · config_simp; rw [hE.r53]; omega
      · refine ⟨rfl, by config_simp; rw [h01, hE.r81], by config_simp; rw [hE.r53]; ring,
          by grind⟩
    obtain ⟨q20, q43, r₁⟩ := q))

macro "rcases_seg_cases" : tactic => `(tactic| (
    rcases seg_cases hs hp with ⟨h1, k, hk, rfl⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1, -⟩ | ⟨rfl, h1, -⟩ <;>
      rcases seg_cases hs' hp' with ⟨h2, j, hj, rfl⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2, -⟩ | ⟨rfl, h2, -⟩
    ·
      have hmem : p ∈ C.P.edge (C.edgeIdx k) ∩ C.P.edge (C.edgeIdx j) := by
        refine ⟨?_, ?_⟩
        · have := hp; rw [seg_ord, ← C.chainEdge_eq] at this; exact this
        · have := hp'; rw [seg_ord, ← C.chainEdge_eq] at this; exact this
      rw [hP.2.2 _ _ (C.edgeIdx_lt k) (C.edgeIdx_lt j) (fun h => (show k ≠ j by grind) (auto C.edgeIdx_inj))] at hmem
      obtain ⟨h | h, -⟩ := hmem
      · grind [Chain.vertex, ord, IsVert]
      · rw [h, ← C.vertex_succ_eq]; grind [IsVert, ord]
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    all_goals grind))

macro "have_hAl" : tactic => `(tactic| (
    have hAl : ALLOC = 9999 := rfl))

macro "induction_hn" : tactic => `(tactic| (
    induction hn : Φ c using Nat.strong_induction_on generalizing c with
    | _ n ih =>
      by_cases ht : c.nreg a < c.nreg b
      · obtain ⟨c₁, k₁, hb, hI₁, hΦ⟩ := hbody c hc ht
        obtain ⟨c', k₂, hl, hI', ht', hk₂⟩ := auto ih (Φ c₁) _ hI₁ rfl
        exact ⟨c', k₁ + 2 + k₂, auto .whileLtN_true, hI', ht', by grind⟩
      · exact ⟨c, 2, .whileLtN_false ht (hI c hc), hc, ht, by grind⟩))

macro "induction_hn_2" : tactic => `(tactic| (
    induction hn : μ c using Nat.strong_induction_on generalizing c with
    | _ n ih =>
      by_cases ht : c.nreg a < c.nreg b
      · have hμ := hpos c hc ht
        obtain ⟨c₁, k₁, e₁, hk₁, hI₁, hrf₁, hc₁, hμ₁⟩ := hbody c hI hc ht (by
          have : Kb ≤ (Kb + 2) * μ c := by nlinarith
          omega)
        have hA₁ := hrf₁.2.2.2.2.2.2
        obtain ⟨c', k₂, e₂, hk₂, hI', hrf₂, hq⟩ := auto ih (μ c₁) _ hI₁ hc₁ (by
            have : (Kb + 2) * (μ c₁ + 1) ≤ (Kb + 2) * μ c := Nat.mul_le_mul_left _ hμ₁
            grind) rfl
        refine ⟨c', k₁ + 2 + k₂, auto .whileLtN_true, ?_, hI',
          auto (hrf₁.trans hrf₂).mono, hq⟩
        have : (Kb + 2) * (μ c₁ + 1) ≤ (Kb + 2) * n := auto Nat.mul_le_mul_left
        grind
      · exact ⟨c, 2, .whileLtN_false ht hI.hw, by omega, hI, RF.refl c 2, hc, ht⟩))

macro "obtain_c₆" : tactic => `(tactic| (
    obtain ⟨c₆, k₆, e₆, hk₆, f₆, b₆, t₆⟩ := kbit_exec (op := 1) (dst := 50170) hE.hG hE.hW c₅ e₅.wb_right
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) la lh la ia₅ ih ia₅
    have ih₆ := symPtIn_keep ih f₆ (by grind)
    obtain ⟨c₇, k₇, e₇, hk₇, f₇, b₇, t₇⟩ := kbit_exec (op := 1) (dst := 50171) hE.hG hE.hW c₆
      e₆.wb_right (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lh la lh
      ih₆ (symPtIn_keep ia₅ f₆ (by grind)) ih₆
    have hE₇ := ((hE₄.keep e₅.wb_right (auto exec_frameB e₅ (B := fun r => r == 50160 ||
          r == 50161)).2.2.1 (fun r hr => r₅ r (by intro h; subst h; revert hr; decide)
            (by intro h; subst h; revert hr; decide))).frame f₆ e₆.wb_right (by decide)).frame f₇ e₇.wb_right (by decide)))

macro "have_hm5" : tactic => `(tactic| (
    have hm5 : c₅.nmem = c.nmem := by grind
    have c5SB : c₅.nreg lSB = c.nmem (c.nreg (sw 4) + 6) := by
      rw [c5r _ (by unfold lSB lX sw; norm_num) (by unfold lSB lY sw; norm_num)
        (by unfold lSB lR0 sw; norm_num) (by unfold lSB lR1 sw; norm_num)
        (by unfold lSB lR2 sw; norm_num), c4SB]
    have c5AB : c₅.nreg lAB = c.nmem (c.nreg (sw 4) + 4) := by
      rw [c5r _ (by unfold lAB lX sw; norm_num) (by unfold lAB lY sw; norm_num)
        (by unfold lAB lR0 sw; norm_num) (by unfold lAB lR1 sw; norm_num)
        (by unfold lAB lR2 sw; norm_num), c4AB]
    have c5J : c₅.nreg lJ = j := by
      rw [c5r _ (by unfold lJ lX sw; norm_num) (by unfold lJ lY sw; norm_num)
        (by unfold lJ lR0 sw; norm_num) (by unfold lJ lR1 sw; norm_num)
        (by unfold lJ lR2 sw; norm_num), c4J]))

macro "have_reg4" : tactic => `(tactic| (
    have reg4 : ∀ i, (i < 20 ∨ (29 ≤ i ∧ i < 36) ∨ i = 37) → c₄.nreg (R + i) = cc.nreg (R + i) :=
      fun i hi => by
        rw [k4 _ (by omega) (by omega), k3 i (by omega) (nw i (by omega)), k2 _ (by omega)]
    refine ⟨c₄, _, ex, ⟨e₄.wb_right, fun i hi => by rw [reg4 i (by omega), hin i hi],
      by rw [reg4 30 (by omega), c30], by rw [reg4 31 (by omega), c31],
      by rw [reg4 32 (by omega), c32], by rw [reg4 33 (by omega), c33],
      by rw [reg4 37 (by omega), c37], by omega,
      by omega, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by omega, by omega, F04⟩))

macro "have_ht" : tactic => `(tactic| (
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by grind
    have hHc : IsPreconnected (ball (M.W.sidePt p t) r ∩
        {x : Point | 0 < 1 * det (M.W.vtx p) (M.W.vtx ((p + 1) % M.W.n)) x}) :=
      ((convex_ball _ r).inter (Chazelle.Jordan.convex_det_pos _ _ 1)).isPreconnected
    have hHfree : ball (M.W.sidePt p t) r ∩
        {x : Point | 0 < 1 * det (M.W.vtx p) (M.W.vtx ((p + 1) % M.W.n)) x} ⊆
        freeIn M.D F := fun x hx =>
      hfreeS x hx.1 ((sideLeft_edge hne ht' x).2 (by grind))
    have hs₁H : rayPt (M.W.sidePt p t) τ s₁ ∈ ball (M.W.sidePt p t) r ∩
        {x : Point | 0 < 1 * det (M.W.vtx p) (M.W.vtx ((p + 1) % M.W.n)) x} :=
      ⟨hs₁B, by simpa using (sideLeft_edge hne ht' _).1 (hsec s₁ hs₁pos')⟩))

macro "have_b70" : tactic => `(tactic| (
    have b70 : BitIs c₇ 50170 ((SymPt.eval P.sheared sa).2 < ((SymPt.vtx (hc - 1)).eval P.sheared).2) :=
      BitIs.keep ⟨b₆, t₆⟩ f₇ (by decide)
    have b71 : BitIs c₇ 50171 (((SymPt.vtx (hc - 1)).eval P.sheared).2 < (SymPt.eval P.sheared sa).2) :=
      ⟨b₇, t₇⟩
    rw [va, show e - 6 + 6 = e by omega] at b70 b71
    have hwa : M.wa x.edge = M.W.vtx e := rfl))

macro "refine_j" : tactic => `(tactic| (
    refine ⟨j, hj1, hl1, hl2, by rw [hR _ (Or.inl rfl), show c₅.nreg lR0 = (N₂.arc (sj N₂ (predP N₂.arcs.length j))).reg by
                                     rw [hc5]; show regB c₄.nmem nbrRegsL c₄.nreg lR0 = _
                                     rw [v50, c4SB, c4AB, v4P, hm4, hseqv _ hjP]; grind],
      by rwd [hR, show c₅.nreg lR1 = (N₂.arc (sj N₂ j)).reg by
             rw [hc5]; show regB c₄.nmem nbrRegsL c₄.nreg lR1 = _
             rw [v51, c4SB, c4AB, c4J, hm4, hseqv _ hj1]; grind], by rwd [hR, show c₅.nreg lR2 = (N₂.arc (sj N₂ (succP N₂.arcs.length j))).reg by
                                            rw [hc5]; show regB c₄.nmem nbrRegsL c₄.nreg lR2 = _
                                            rw [v52, c4SB, c4AB, v4N, hm4, hseqv _ hjN]; grind],
      ?_, ?_, ?_, ?_, by grind,
      auto hothers _ _ (auto Or.inl), hothers⟩))

macro "have_e₁" : tactic => `(tactic| (
    have e₁ := Exec.copyN (P := P) hE.wb 50002 50201
    set c₁ := { c with nreg := upd c.nreg 50002 (c.nreg 50201) } with hc₁
    obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, d₂⟩ := auto dirAt_exec c₁ (auto hE.frame (exec_frameB e₁ (B := fun r => r == 50002)
        (by decide)) e₁.wb_right) (e := e)
    have g₂ : agreesOn r c₂ c₀, 50200 ≤ r → r < 50210 := by grind))

macro "have_hg0" : tactic => `(tactic| (
    have hg0 : 0 ≤ ((6 + J.whole.tpos J.m₁ : ℕ) : ℝ) := Nat.cast_nonneg _))

macro "obtain_s" : tactic => `(tactic| (
    obtain ⟨s, hs, hseg, p, hp, t, ht, hq, hup⟩ := auto hM.reach z (((Chazelle.Chain.regionsIn_subset hU) hzU).1)
    set q : Point := (z.1 + s, z.2) with hqdef
    set L := (fun s' : ℝ => ((z.1 + s', z.2) : Point)) '' Ico 0 s with hL
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.1 (hsys.isClosed_sUnion subset_rfl).isOpen_compl q (hzc q rfl)))

macro "have_hC" : tactic => `(tactic| (
    have hC := corr_right0 J hP hS₂.2.1 hS₂.1))

macro "obtain_h1" : tactic => `(tactic| (
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
      h39, h40, h41, h42, h43, h44⟩ := h))

macro "have_hori" : tactic => `(tactic| (
    have hori' : 0 < -θ * ρ * ((W.sidePt A 0).1 - (W.sidePt pb' tb').1) := by
      rw [show -θ * ρ * ((W.sidePt A 0).1 - (W.sidePt pb' tb').1) =
          θ * ρ * ((W.sidePt pb' tb').1 - (W.sidePt A 0).1) by ring]
      exact pos_of_mul_pos_right (by
          rw [show (θ * ρ * ((W.sidePt A 0).1 - (W.sidePt pb tb).1)) *
            (θ * ρ * ((W.sidePt pb' tb').1 - (W.sidePt A 0).1)) =
            (θ * ρ * (θ * ρ)) * (-(((W.sidePt pb tb).1 - (W.sidePt A 0).1) *
              ((W.sidePt pb' tb').1 - (W.sidePt A 0).1))) by ring, hθρ, one_mul]
          linarith) hori.le))

macro "have_hA1" : tactic => `(tactic| (
    have hA1 : c₁.nreg ALLOC = c.nreg ALLOC := by grind))

macro "have_hR₁R" : tactic => `(tactic| (
    have hR₁R : R₁ ⊆ R := fun p hp => by
      have : p ∈ R₁ ∪ R₂ := Or.inl hp
      grind
    have hR₂R : R₂ ⊆ R := fun p hp => by
      have : p ∈ R₁ ∪ R₂ := Or.inr hp
      grind))

macro "have_hn" : tactic => `(tactic| (
    have hn : P.sheared.n = P.n := shear_n _ _))

macro "have_hε0" : tactic => `(tactic| (
    have hε0 : 0 < ε := by rw [hε]; have := lt_min (lt_min hr₁ hr₂) hs; linarith
    have hεr : ε < min r₁ r₂ := by rw [hε]; have := min_le_left (min r₁ r₂) s; linarith
    have hεs : ε < s := by grind
    have hwL : ((z.1 + (s - ε), z.2) : Point) ∈ L := ⟨s - ε, by grind, rfl⟩))

macro "rw_selPos" : tactic => `(tactic| (
    rw [show selPos c₃ L (R + 10 + 2 * ℓ) (R + 11 + 2 * ℓ) (R + 30) =
        fun tl => tl.map fun e => (End.val a b ⟨x, 0⟩ ⟨y, 0⟩ e.1, End.val a b ⟨x, 0⟩ ⟨y, 0⟩ e.2) by
        funext tl
        unfold selPos
        congr 1
        funext e
        have ev : ∀ u : End, c₃.posR (End.regs L (R + 10 + 2 * ℓ) (R + 11 + 2 * ℓ) (R + 30) u) =
            End.val a b ⟨x, 0⟩ ⟨y, 0⟩ u := by
          intro u
          cases u <;> simp only [End.regs, End.val, Config.posR, ha_def, hb_def, WPos.mk.injEq]
          · exact ⟨auto gR', auto gR'⟩
          · exact ⟨auto gR', auto gR'⟩
          all_goals grind
        grind] at pc₄))

macro "have_hchord" : tactic => `(tactic| (
    have hchord : ∀ x ∈ ball v r, sideLeft M.W p 0 x → x ∉ ⋃₀ F →
        x ∈ freeIn M.D F := by
      intro x hx hxl hxF
      exact ⟨by grind, hxF⟩
    have hray : ∀ x ∈ ball v r, sideLeft M.W p 0 x → x ∈ ⋃₀ F →
        ∃ s' : ℝ, 0 ≤ s' ∧ x - v = s' • ((-τ, 0) : Point) := by
      rintro x hx hxl ⟨c', hc', hxc'⟩
      have hA'' := (hsf x (by rwa [hwv]) hxl).2 c' hc' hxc'
      obtain ⟨d', -, hpts, -⟩ := attached_opposite hM (hF hc') hA'' hτ (havoid c' hc')
      obtain ⟨s', hs'0, -, hxs'⟩ := hpts x hxc'
      refine ⟨s', hs'0, ?_⟩
      rw [hxs', hwv, rayPt_sub]))

macro "obtain_hy" : tactic => `(tactic| (
    obtain ⟨hy, ha, hb⟩ := hxc
    simp only [rayPt_fst, rayPt_snd] at hy ha hb
    have hall : ∀ t, 0 < t → t ≤ t₀ → rayPt z σ t ∈ Visibility.hseg y a b := by
      intro t ht htt
      refine ⟨by grind, ?_, ?_⟩ <;> simp only [rayPt_fst]
      · rcases hσ with rfl | rfl
        · by_contra hlt
          push Not at hlt
          apply h.left_not
          simpa [rayPt, hy] using (hdom (a - z.1) (by linarith) (by linarith [ht₀.2]))
        grind
      · rcases hσ with rfl | rfl
        · linarith
        · by_contra hlt
          push Not at hlt
          apply h.right_not
          simpa [rayPt, hy] using (hdom (z.1 - b) (by linarith) (by linarith [ht₀.2]))
    obtain ⟨t, htU, ht⟩ := (hini.and (Ioo_mem_nhdsGT ht₀.1)).exists))

macro "have_h1" : tactic => `(tactic| (
    have h1 : ∀ᶠ s in 𝓝[>] 0, lerp a v (1 - s) ∈ ball v r :=
      (tendsto_lerp_one_sub a v).eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
    have h2 : ∀ᶠ s in 𝓝[>] 0, lerp v b s ∈ ball v r :=
      (tendsto_lerp_zero v b).eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
    filter_upwards [h1, h2] with s hs1 hs2))

macro "obtain_i" : tactic => `(tactic| (
    obtain ⟨i, rfl⟩ : ∃ i, p = i + 6 := ⟨p - 6, by omega⟩))

macro "have_hdm0" : tactic => `(tactic| (
    have hdm0 : ((-τ, 0) : Point) ≠ 0 := by
      intro h; have := congrArg Prod.fst h; simp only [Prod.fst_zero] at this
      grind
    have hvdm : v + ((-τ, 0) : Point) ≠ v := by
      grind))

macro "have_hQ" : tactic => `(tactic| (
    have hQ : P.sheared.Simple := (shearInvariance P.epsOf P).1 hG.1))

macro "rintro_c_2" : tactic => `(tactic| (
    rintro c' rfl
    refine ⟨?_, fun r hr => ?_, rfl⟩))

macro "have_hHU" : tactic => `(tactic| (
    have hHU := auto subset_region
    have hf : ∀ᶠ s in 𝓝[>] (0 : ℝ), M.Faces p s U := by
      filter_upwards [hoff] with s hs
      filter_upwards [hs] with δ hδ
      have := hHU hδ.2
      rwa [one_mul] at this))

macro "have_hm" : tactic => `(tactic| (
    have hm : J.whole.m = J.m₁ + J.m₂ := rfl))

macro "refine_script_2" : tactic => `(tactic| (
    refine ⟨?_, ?_, ?_, ?_⟩))

macro "rw_hz" : tactic => `(tactic| (
    rw [hz] at bax bxa bay byb bxb bxy byx
    have vtx : ∀ (u v), NormPos M Q P.n u → NormPos M Q P.n v → (u.hgt = 0 ∨ v.hgt = 0) →
        (LexLt u.edge (ibv u.hgt) v.edge (ibv v.hgt) ↔ M.key Q u < M.key Q v) :=
      fun u v hu hv h0 => auto lexLt_iff_key
    have kxa : BitIs c₁ (R + 102) (M.key Q ⟨x, 0⟩ < M.key Q a) :=
      ⟨bxa.1, bxa.2.trans (vtx _ _ hX ha (Or.inl rfl))⟩
    have kyb : BitIs c₁ (R + 104) (M.key Q ⟨y, 0⟩ < M.key Q b) :=
      ⟨byb.1, byb.2.trans (vtx _ _ hY hb (Or.inl rfl))⟩))

macro "simp_disch" : tactic => `(tactic| (
    simp (disch := omega) only [Machine.upd_other]))

macro "set_P" : tactic => `(tactic| (
    set P' := (P + J.whole.model.W.n - 1) % J.whole.model.W.n with hP'def
    have hPm : (6 + J.whole.tpos J.m₁ + (d - 1)) % J.whole.model.W.n = P' := by
      rw [hP'def, hPdef, mod_pred_mod hC.n_pos _ hd1]
    have hPm₂ : (6 + J.right.tpos 0 + dq J.rL1 J.rδ (d - 1)) % J.right.model.W.n =
        ((6 + J.right.tpos 0 + (dq J.rL1 J.rδ (d - 1) + 1)) % J.right.model.W.n +
          J.right.model.W.n - 1) % J.right.model.W.n := by
      rwd [mod_pred_mod]
      rfl
    obtain ⟨s⟩ := ((eventually_not_cut_before hC.hM hC.hF hC.hfin
      (((P' : ℕ)) + 1)).and
      (Ioo_mem_nhdsGT (show 0 < min (min δ δ₂) 1 from
        lt_min (lt_min hδ hδ₂) one_pos))).exists))

macro "have_hW" : tactic => `(tactic| (
    have hW := hS.hW
    unfold hostWords at hW))

macro "set_v" : tactic => `(tactic| (
    set v := P.vtx 0 with hv
    set w := P.vtx 1 with hw
    have huv : u ≠ v := by grind
    obtain ⟨s, hsW, hs01⟩ := (show ∀ᶠ s in 𝓝[>] 0, lerp u v (1 - s) ∈ ball v r ∩ {x | 0 < σ * det v w x} ∧
        s ∈ Ioo 0 1 by
        filter_upwards [(tendsto_lerp_one_sub u v).eventually (isOpen_ball.mem_nhds (mem_ball_self hr)),
          Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs hs01
        refine ⟨⟨hs, ?_⟩, hs01⟩
        show 0 < σ * det v w (lerp u v (1 - s))
        rw [Geometry.det_lerp, Geometry.det_self_outer, det_cyclic]
        nlinarith [mul_pos hs01.1 hpos]).exists))

macro "have_hC₁f" : tactic => `(tactic| (
    have hC₁f : C₁.Finite := by
      refine Set.Finite.union ?_ ((finite_singleton _).insert _)
      refine (hV.image fun v => v.2).subset ?_
      rintro y ⟨v, hv, rfl, -⟩
      grind
    obtain ⟨y₁, hy₁C, hmax⟩ := Set.exists_max_image C₁ id hC₁f ⟨sL.1.2, by grind⟩
    have hall₁ : ∀ y ∈ C₁, y < q.2 := by
      rintro y (⟨v, -, rfl, h, -⟩ | h)
      · omega
      · grind
    refine ⟨sL, sR, y₁, y₂, ⟨hsL, hsR, by grind, by grind,
      by grind, hall₁ _ hy₁C, hall₂ _ hy₂C,
      (by grind), by grind,
      by grind, by grind, ?_, ?_, ?_⟩⟩))

macro "have_hn_2" : tactic => `(tactic| (
    have hn : C.model.W.n = 2 * C.m + 7 := C.sideWalk_n _))

macro "refine_ite" : tactic => `(tactic| (
    refine IRS.ite (fun h => ?_) (fun h => ?_)))

macro "have_hsys" : tactic => `(tactic| (
    have hsys := hM.sys F hF hfin
    obtain ⟨z₀, hz₀⟩ := Chazelle.Chain.regionsIn_nonempty hU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hsys.regionsIn_open subset_rfl hU) z₀ hz₀
    set B := {y | ∃ i < M.W.n, (M.W.vtx i).2 = y} ∪ {y | ∃ c ∈ F, ∃ x ∈ c, x.2 = y}
      with hB))

macro "obtain_c" : tactic => `(tactic| (
    obtain ⟨c', k, ex, hk, h1, h2, h3, h4, h5, h6⟩ := ex
    refine IRS.ofExec hI ex (by omega) (by grind) h4 (fun a ha => ?_) h5 h6
      (by grind) (by grind)
      (by grind)
    rw [h3]
    have h0 : c₀.nreg 9999 ≤ c.nreg 9999 := hI.hA))

macro "have_hhl2" : tactic => `(tactic| (
    have hhl2 : holeList c₂ R = hl := by
      simp only [hhl, holeList]
      rw [k2 _ (by omega), hin 9 (by omega)]
      refine List.map_congr_left (fun i hi => ?_)
      simp only [List.mem_range] at hi
      simp only [holeAt, Prod.mk.injEq, WPos.mk.injEq, and_true]
      refine ⟨?_, ?_⟩
      · rw [k2 _ (by omega), show R + 10 + 2 * i = R + (10 + 2 * i) by omega, hin _ (by omega)]
      · rw [k2 _ (by omega), show R + 11 + 2 * i = R + (11 + 2 * i) by omega, hin _ (by omega)]))

macro "have_e₁_2" : tactic => `(tactic| (
    have e₁ := Exec.subN (P := P) hE.wb 50120 50201 50081
    obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, sp, isp, lsp, vsp, -⟩ := auto tvLoad_exec _ (hE.step e₁ (by decide)) (i := e - 6)
      (by simp [h01, hE.r81]) _ (dst := 50211)))

macro "have_hsecv" : tactic => `(tactic| (
    have hsecv : ∀ x, sideLeft M.W p 0 x ↔ sideCcw (b - v) (x - v) (a - v) :=
      fun x => sideLeft_zero _ _ _))

macro "obtain_c₂" : tactic => `(tactic| (
    obtain ⟨c₂, k₂, e₂, hk₂, f₂, n63, E₂⟩ := auto cnt_exec (P := P) (n := P.n) c₁ e₁.wb_right
      _ ((g₁ _ (by decide)).trans h60) haW
    have g₂ := fun r hr => f₂.1 r hr
    obtain ⟨c₃, k₃, e₃, hk₃, q87, q91, r₃⟩ : runsEq P W (block [.copyN 50087 50063, .copyN 50091 50078]) c₂ 2 c₃,
      c₃.nreg 50087 = N ∧ c₃.nreg 50091 = sideE m j ∧
        keeps c₃ c₂ [50087, 50091] := by
      have hw₂ := e₂.wb_right
      exec_block
      grind
    have s₃ : c₃.nreg 50052 = s := by
      rwd [r₃, g₂, g₁, h52]))

macro "obtain_c_2" : tactic => `(tactic| (
    obtain ⟨c', k, ex, hk, hI, hrf, hq⟩ := h))

macro "obtain_c₁_2" : tactic => `(tactic| (
    obtain ⟨c₁, k₁, e₁, hk₁, hI₁, hrf₁, hq₁⟩ := h₁
    obtain ⟨c', k₂, e₂, hk₂, hI', hrf₂, hq⟩ := h₂ c₁ hI₁ (by have := hrf₁.2.2.2.2.2.2; omega) hq₁
    exact ⟨c', k₁ + k₂, .seq e₁ e₂, by omega, hI', hrf₁.trans hrf₂, hq⟩))

macro "obtain_z" : tactic => `(tactic| (
    obtain ⟨z, hz, hzD, hzU, hzy⟩ := (show ∀ c ∈ E₁, ∃ z ∈ c, z ∈ D ∧ z ∈ closure U ∧ z.2 = y₂ by
        rintro c hc
        obtain ⟨hcG, z, hz, hzD, hzU, hzc⟩ := hc
        rcases hzc with e | e
        · grind
        · exact absurd e.2 (not_lt.2 (hA c ⟨hcG, z, hz, hzD, hzU, Or.inr e⟩ z hz hzD hzU e.1))) c hc
    obtain ⟨-, -, h3, h4⟩ := hcl hzU
    rw [hzy] at h3 h4
    exact ⟨hG c hc.1, z, hz, hzD, hzy, h3, h4⟩))

macro "obtain_z_2" : tactic => `(tactic| (
    obtain ⟨z, hz, hzD, hzU, hzy⟩ := (show ∀ c ∈ E₂, ∃ z ∈ c, z ∈ D ∧ z ∈ closure U ∧ z.2 = y₁ by
        rintro c hc
        obtain ⟨hcG, z, hz, hzD, hzU, hzc⟩ := hc
        rcases hzc with e | e
        · grind
        · exact absurd e.2 (not_lt.2 (hA c ⟨hcG, z, hz, hzD, hzU, Or.inr e⟩ z hz hzD hzU e.1))) c hc
    obtain ⟨-, -, h3, h4⟩ := hcl hzU
    rw [hzy] at h3 h4
    exact ⟨hG c hc.1, z, hz, hzD, hzy, h3, h4⟩))

macro "have_hs" : tactic => `(tactic| (
    have hs := nextG_spec (lam := lam) hx
    rw [← hg] at hs
    have hgh : g < h := by
      by_contra hc
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.mp hc)
      grind
    have := auto ih g hgh (x + 2 ^ g) _ (Nat.dvd_add hs.1 dvd_rfl) (by
        by_contra hc
        have hgh1 : g + 1 < h := by
          by_contra hc2
          have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.mp hc2)
          omega
        have := auto le_nextG (lam := lam) _ (show GradeOK b x (g + 1) by
            refine ⟨(Nat.pow_dvd_pow 2 (by omega)).trans hd, ?_⟩
            omega)
        omega)))

macro "obtain_X" : tactic => `(tactic| (
    obtain ⟨X, hX, a, b, harc, hin⟩ := hM.arc_around hF hfin hne hncut
    have hfX : ∀ᶠ s in 𝓝[>] (0 : ℝ), M.Faces p (t + s * (1 - t)) X := by
      have h1 := (Loc.tendsto_mul_const_nhdsGT (show 0 < 1 - t by linarith [ht.2])).eventually
        (cyc_open hin)
      filter_upwards [h1, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s h1 hs1
      have hs0 : 0 < s := hs1.1
      refine harc.2.2.2.2.2.2 p _ hp (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2, hs1.2]) ?_
      grind))

macro "have_hball" : tactic => `(tactic| (
    have hball : ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p t) τ s ∈ ball (M.W.sidePt p t) r := by
      filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hr] with s hs hs'
      rw [mem_ball, dist_rayPt _ hτ (le_of_lt hs)]
      grind
    obtain ⟨s₁, ⟨hs₁U, hs₁B⟩, hs₁pos⟩ := ((happ.and hball).and self_mem_nhdsWithin).exists
    have hs₁pos' : 0 < s₁ := hs₁pos
    have havoid : ∀ c ∈ F, ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p t) τ s ∉ c := by
      intro c hc
      filter_upwards [happ] with s hs hsc
      exact auto (hUfree hs).2))

macro "refine_spec_seq" : tactic => `(tactic| (
    refine spec_seq (spec_instr (Exec.constN hw 60020 0 (Nat.zero_le _)) fun hw1 => ?_)
    set c1 := { c with nreg := upd c.nreg 60020 0 } with hc1))

macro "have_hpar0" : tactic => `(tactic| (
    have hpar0 : C.model.param P.sheared x = 0 := by
      grind
    have hposv : C.model.pos P.sheared x = C.model.pos P.sheared ⟨x.edge, 0⟩ := by
      grind
    have hW : C.model.W = C.sideWalk C.sideBeta := rfl
    have he6 : 6 ≤ x.edge ∧ x.edge ≤ 2 * C.m + 6 := by
      rcases hcl with h | ⟨h6⟩ | ⟨hend, -⟩
      · exfalso
        rw [hposv, pos_eq_sidePt'] at hy
        simp only [show C.model.param P.sheared ⟨x.edge, 0⟩ = 0 from rfl,
          Chazelle.Chain.sidePt_zero, hW] at hy
        rcases h with h | h <;> rw [h] at hy
        · rw [C.sideWalk_vtx_one] at hy; grind
        · rw [C.sideWalk_vtx_three] at hy; grind
      all_goals omega))

macro "set_s₂" : tactic => `(tactic| (
    set s₂ := min (d / 2) (r₃ / 2) with hs₂
    have hs₂0 : 0 < s₂ := lt_min (by linarith) (by linarith)
    have hs₂d : s₂ < d := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hs₂r : s₂ < r₃ := lt_of_le_of_lt (min_le_right _ _) (by linarith)))

macro "obtain_kx0" : tactic => `(tactic| (
    obtain ⟨kx0, kx1⟩ := Corr.key_mem hp₀ ht₀.1.le ht₀.2
    have hLZ : ((J.rL1 + J.rL2 : ℕ)) ≤
        off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) := by
      grind [sideInArc, off]
    refine ⟨hLZ, ?_⟩
    rcases (show off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pz + tz) ≤
        off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p₀ + t₀) by
        by_contra hc
        push Not at hc
        exact hsa (auto (sideInArc_iff_off (Nat.cast_nonneg _) hgn kP0 kP1 kZ0 kZ1 kx0 kx1 (by linarith)).2)).lt_or_eq with hq | hq))

macro "obtain_c_3" : tactic => `(tactic| (
    obtain ⟨c', k, ex, hk, a, b⟩ := H
    exact ⟨c', k, ex, hk, auto exec_frameB, a, b⟩))

macro "set_ε" : tactic => `(tactic| (
    set ε := min (T / 2) ((|w.1| - C.radius) / 2) with hε
    have hε0 : 0 < ε := (by grind)
    have hεT : ε < T := by grind
    have h1 := (C.dom_subset_box (hdom (T - ε) (by linarith) (by linarith))).1))

macro "first_rfl" : tactic => `(tactic| (
    first
    | rfl
    | (simp only [upd]; split_ifs with hh
       · subst hh; simp_all
       · rfl)))

macro "exact_c" : tactic => `(tactic| (
    exact ⟨c', _, e₁ ;; e₂ ;; .ifLtN_false t1 (.ifLtN_false t2 (.ifLtN_false t3
      (e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; .ifLtN_true (by rw [hE₇.r32]; omega)
        (.ifLtN_true (by rw [hE₇.r32]; omega) ex)))), by omega, b⟩))

macro "rcases_e" : tactic => `(tactic| (
    rcases (show e + 1 < Q.n ∨ e + 1 = Q.n by omega) with h3 | h3))

macro "obtain_u" : tactic => `(tactic| (
    obtain ⟨u, hu, hu4, rfl⟩ : ∃ u, u < c.nreg kN ∧ u < 4 ∧ l = c.nreg (kL + u) := by
      rcases hl with h | h | h | h
      · exact ⟨0, h.1, by norm_num, by grind⟩
      · exact ⟨1, h.1, by norm_num, h.2⟩
      · exact ⟨2, h.1, by norm_num, h.2⟩
      · exact ⟨3, h.1, by norm_num, h.2⟩
    refine Or.inl (Or.inl ⟨u, by omega, ?_⟩)
    rw [ekL u hu4]
    exact hreg _ (L.labR u hu) hlV))

macro "intro_s" : tactic => `(tactic| (
    intro s hs s' hs' hne p hp hp'
    have hslit : ∀ {p : Point}, p ∈ C.set → p ∈ C.slit → IsVert (segs C) p := by
      intro p h1 h2
      rw [C.mem_slit_iff] at h2
      have hle := C.snd_le_top_of_mem_set h1
      grind [IsVert, slitSeg, segs]
    have hsetL : ∀ {p : Point}, p ∈ C.set → p.1 = -C.radius → False := by
      intro p h1 h2
      have := abs_fst_lt_of_set h1
      grind
    have hsetR : ∀ {p : Point}, p ∈ C.set → p.1 = C.radius → False := by
      intro p h1 h2
      have := abs_fst_lt_of_set h1
      grind))

macro "have_hlb" : tactic => `(tactic| (
    have hlb : 0 ≤ a ∧ a < n := hA.hl ▸ hb _ hA.hil
    have hrb : 0 ≤ b ∧ b < n := hA.hr ▸ hb _ (Nat.mod_lt _ (by have := hA.hdN; omega))
    have hxb : 0 ≤ (p : ℝ) + t ∧ (p : ℝ) + t < n := by
      refine ⟨by grind, ?_⟩
      have : ((p + 1 : ℕ) : ℝ) ≤ (M.W.n : ℝ) := by exact_mod_cast hp
      grind
    have hu0 : ukey M S X i_l 0 = a := by rw [ukey_zero hA.hil, hA.hl]))

macro "obtain_hh1" : tactic => `(tactic| (
    obtain ⟨hh1, hh2⟩ := env.half (d.nreg 150083) (by omega)
    obtain ⟨d₁, k₁, e₁, hk₁, o75, o86, r₁, m₁⟩ : runsEq P W (block [.addN 150075 150035 150083,
        .loadN 150086 150075, .addN 150075 150086 150086]) d 3 d₁,
      d₁.nreg 150075 = d.nreg 150083 / 2 + d.nreg 150083 / 2 ∧
        d₁.nreg 150086 = d.nreg 150083 / 2 ∧
        keeps d₁ d [150075, 150086] ∧ d₁.nmem = d.nmem := by
      exec_block
      all_goals grind
    have w₁ := e₁.wb_right
    have fr₁ : FrameB Scr d d₁ := exec_frameB e₁ (by decide)))

macro "have_hsi" : tactic => `(tactic| (
    have hsi : (i + 1) % nk M S R < nk M S R := Nat.mod_lt _ (by omega)
    have hb1 := hostKeys_bounds (hk_mem hM hF hfin hi)
    have hb2 := hostKeys_bounds (hk_mem hM hF hfin hsi)
    obtain ⟨q, hq, s, hs0, hs1, hzq, -⟩ := arcEdge_of_noVertex M.W hb1.1 hb1.2 hb2.1 hb2.2
      (by
        intro k hk hkin
        exact hk_gap hM hF hfin hi
          (Or.inr ⟨k, hk, rfl, a', b', harc, hsub k (Nat.cast_nonneg k) (by exact_mod_cast hk) hkin⟩)
          hkin) z hz))

macro "refine_ifF" : tactic => `(tactic| (
    refine (FRS.ifF a (FRS.block hB _ hI₁ (by
        simp only [okB, okI, FScr, FOut]; norm_num))).mono (by simp) (fun c' h' => ?_)))

macro "have_c4AB" : tactic => `(tactic| (
    have c4AB : c₄.nreg lAB = c.nmem (c.nreg (sw 4) + 4) := by
      rwd [k4', show c₃.nreg lAB = c.nmem (c.nreg (sw 4) + 4) by
          rw [hc3]; grind]
    have c4J : c₄.nreg lJ = j := by
      rwd [k4', c3J]
    have hm4 : c₄.nmem = c.nmem := by grind
    have hseqv : ∀ p, p < N₂.arcs.length → c.nmem (c.nmem (c.nreg (sw 4) + 6) + p) = sj N₂ p :=
      fun p hp => hNA.2.2.2.2.2.2.2.2.1 p (by rw [NFLoc.seq_length hNF]; omega)))

macro "obtain_k" : tactic => `(tactic| (
    obtain ⟨k, hk⟩ := hs.1
    have hodd : k % 2 = 1 := by
      by_contra hc
      apply hnd
      refine ⟨k / 2, ?_⟩
      rw [hk, pow_succ]
      have : k = 2 * (k / 2) := by omega
      grind
    have := auto ih (x + 2 ^ g) (step_lt hx) (g + 1) _ (by
        refine ⟨(k + 1) / 2, ?_⟩
        rw [hk, pow_succ]
        have : k + 1 = 2 * ((k + 1) / 2) := by omega
        grind)))

macro "have_hC₂f" : tactic => `(tactic| (
    have hC₂f : C₂.Finite := by
      refine Set.Finite.union ?_ ((finite_singleton _).insert _)
      refine (hV.image fun v => v.2).subset ?_
      rintro y ⟨v, hv, rfl, -⟩
      grind
    obtain ⟨y₂, hy₂C, hmin⟩ := Set.exists_min_image C₂ id hC₂f ⟨sL.2.2, by grind⟩
    have hall₂ : ∀ y ∈ C₂, q.2 < y := by
      grind
    set C₁ := {y | ∃ v, IsVert S v ∧ v.2 = y ∧ y < q.2 ∧ xAt sL y ≤ v.1 ∧ v.1 ≤ xAt sR y} ∪
      {sL.1.2, sR.1.2} with hC₁))

macro "have_hF" : tactic => `(tactic| (
    have hF := hFam.2.1
    have hfin := hFam.1))

macro "intro_x" : tactic => `(tactic| (
    intro x hx hxl
    obtain ⟨hxD, hxc⟩ := hsf x hx hxl
    refine ⟨hxD, ?_⟩
    rintro ⟨c, hcF, hxc'⟩))

macro "have_hw0" : tactic => `(tactic| (
    have hw0 : det (M.W.vtx p) (M.W.vtx ((p + 1) % M.W.n)) (M.W.sidePt p t) = 0 :=
      Geometry.det_lerp_self _ _ _
    unfold det at h1 h2 hw0
    simp only [rayPt_fst, rayPt_snd] at h1 h2
    rcases hτ with rfl | rfl <;> nlinarith))

macro "refine_regB_other" : tactic => `(tactic| (
    refine regB_other _ _ _ (fun i hi => ?_)))

macro "rw_ALLOC" : tactic => `(tactic| (
    rw [show ALLOC = 9999 from rfl] at hA ⊢))

macro "have_q32" : tactic => `(tactic| (
    have q32 : c₅.nreg 50032 = 1 := by
      rwd [r₅, hE₄.r32]
    obtain ⟨hEi, hx⟩ := auto tour_abs hE.hG hE.hP hreg hNn hlt x₁ x₂ l₁ l₂ v₁ v₂
      (hc := hc)
    have hc1 : 1 ≤ hc := by
      grind [Model.param]
    obtain ⟨c₆, k₆, e₆, hk₆, q⟩ : runsEq P W outE c₅ 4 c₆,
      (c₆.nreg 50210 = 1 ∧ c₆.SymPtIn 50211 (.onEdge (hostEdgeIdx P.n s₁ s₂) (hc - 1))) := by
      unfold outE
      have hw₅ := e₅.wb_right
      exec_block
      all_goals grind [Config.SymPtIn]))

macro "have_hlOff" : tactic => `(tactic| (
    have hlOff : lOff J = Lst J := by rw [lOff_of_vnt J hVNT, Lst_rlen]
    have hlen : Lst J + llen J = J.whole.model.W.n := by
      rw [Lst_rlen]; exact rlen_add_llen J hVNT
    have hb : b₁ J = 6 + J.left.tpos J.m₁ := by unfold b₁; grind))

macro "refine_seq" : tactic => `(tactic| (
    refine IRS.seq (K₂ := 31012)
      ((IRS.block [.addN (sw 722) lE K1] hI (by grind [okB, okI])).mono le_rfl (fun _ h => h)) ?_
    rintro c₁ hI₁ hA₁ hA₁' hc₁
    have q22 : c₁.nreg (sw 722) = e + 1 := by
      rw [hc₁]; simp only [regB, regI, upd_same]; omega
    have q1 : agreesOn r c₁ c, r ≠ sw 722 := fun r hr => by
      rw [hc₁]; simp only [regB, regI]; grind))

macro "set_I" : tactic => `(tactic| (
    set I := Q.interiorModel
    set N := nk I S R
    have hM : WalkAx I := walkAx_interiorModel hQ))

macro "simp_upd" : tactic => `(tactic| (
    simp only [upd]; split_ifs <;> first | rfl | omega))

macro "obtain_hHc_3" : tactic => `(tactic| (
    obtain ⟨-, hHc, hoff⟩ := auto Chazelle.Chain.sideSector hav hbv (S := ∅) hr
    have hHfree : ball v r ∩ {x | sideLeftOf a v b x} ⊆ freeIn M.D F := fun x hx =>
      auto hfreeS x _ ((sideLeft_zero _ _ _).2 hx.2)
    have hs₁H : rayPt v τ s₁ ∈ ball v r ∩ {x | sideLeftOf a v b x} := by
      refine ⟨by grind, ?_⟩
      have := hsec s₁ hs₁pos'
      rw [hwv] at this
      exact (sideLeft_zero _ _ _).1 this))

macro "have_hQ_2" : tactic => `(tactic| (
    have hQ : P.sheared.n = P.n := qn'))

macro "have_hv" : tactic => `(tactic| (
    have hv := (hvtx hh).2
    have hsi : C.sideIdx C.sideBeta (x.edge - 6) = k := by rw [C.sideIdx_eq]
    rw [hsi] at hv
    rw [hv]))

macro "obtain_s_2" : tactic => `(tactic| (
    obtain ⟨s, hs, hin, hout⟩ := exists_first_exit hD'o (show ((-q.1, q.2) : Point) ∈ D' by grind) (R := R)
      (fun x hx => by
        have := (abs_lt.1 (box_of_dom hx).1).1
        grind)
    refine ⟨q.1 - s, by linarith, by simpa [hD', sub_eq_add_neg, add_comm] using hout,
      fun x h1 h2 => ?_⟩
    have := hin (q.1 - x) ⟨by linarith, by linarith⟩
    simp only [hD', mem_ofPred_eq] at this))

macro "set_u" : tactic => `(tactic| (
    set u := P.vtx i with hu
    set v := P.vtx ((i + 1) % P.n) with hv))

macro "classical_hinj" : tactic => `(tactic| (
    classical
    obtain ⟨-, hinj, -⟩ := hN
    rw [show N.F C.model Q = (fun i => (N.chord i).toSet C.model Q) ''
        Set.Iio N.chords.length by
        ext c; constructor
        · rintro ⟨r, hr, rfl⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
          refine ⟨i, hi, ?_⟩
          grind [NF.chord]
        grind [NF.chord, NF.F], Set.InjOn.ncard_image (s := Set.Iio N.chords.length) (fun a ha b hb h => auto hinj a b),
      ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]))

macro "exact_c_2" : tactic => `(tactic| (
    exact ⟨c', _, e₁ ;; e₂ ;; .ifLtN_false t1 (.ifLtN_false t2 (.ifLtN_false t3
      (e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; .ifLtN_true (by rw [hE₇.r32]; omega)
        (.ifLtN_false hlt2 ex)))), by omega, b⟩))

macro "have_c7" : tactic => `(tactic| (
    have c7 : c₁.nreg (RS + 7) = c₀.nreg (sw 5) := by
      rw [hc1]; show regB _ _ _ 241307 = _; rw [p7]; exact hI.hin _ (by grind)
    have c8 : c₁.nreg (RS + 8) = c₀.nreg (sw 10) := by
      rw [hc1]; show regB _ _ _ 241308 = _; rw [p8]; exact hI.hin _ (by grind)
    have c9 : c₁.nreg (RS + 9) = 0 := by rw [hc1]; grind))

macro "set_z" : tactic => `(tactic| (
    set z : Point := (z₀.1, y) with hz
    have hzU : z ∈ U := by
      apply hball
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      grind
    have hzc : ∀ x : Point, x.2 = y → x ∉ ⋃₀ F := by
      grind))

macro "have_hscale" : tactic => `(tactic| (
    have hscale : Tendsto (fun s : ℝ => s * (1 - t)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx => ?_⟩
      · have : Tendsto (fun δ : ℝ => δ * (1 - t)) (𝓝 0) (𝓝 (0 * (1 - t))) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · exact mul_pos hx (by linarith)))

macro "have_hlen" : tactic => `(tactic| (
    have hlen := NFLoc.preLen_mono Q.n H (show r + 1 ≤ H.length by omega)
    rw [NFLoc.preLen_length] at hlen
    rw [hrun] at hsucc
    simp only [NFLoc.itemCnt] at hsucc))

macro "have_n2" : tactic => `(tactic| (
    have n2 := normP_none_of_le_one hA (aftArc_lt C Q N (κT C)) (befArc_lt C Q N (2 * C.m + 6))
    have n3 := normP_none_of_le_one hA (inArcIdx_lt C Q N 6) (inArcIdx_lt C Q N (κT C))
    have n4 := normP_none_of_le_one hA (inArcIdx_lt C Q N (κT C))
      (inArcIdx_lt C Q N (2 * C.m + 6))
    have n5 := normP_none_of_le_one hA (inArcIdx_lt C Q N 6) (inArcIdx_lt C Q N (2 * C.m + 6))))

macro "rw_n" : tactic => `(tactic| (
    rw [show (P.n - 1 + 1) % P.n = 0 by rw [auto Nat.sub_add_cancel, Nat.mod_self], ← hu, ← hv]
    filter_upwards [eventually_offset_mem σ (isOpen_ball.inter (isOpen_det_pos v w σ)) hsW, self_mem_nhdsWithin] with δ hδ hδ0
    refine (hsec _ hδ.1 ?_ hδ.2).1
    rw [det_offset, show σ * (σ * δ * sqLen u v) = (σ * σ) * (δ * sqLen u v) by ring, show σ * σ = 1 by grind, one_mul]))

macro "show_offK" : tactic => `(tactic| (
    show P.offK J (c.nmem (c.nreg sB + 5 * i)) (c.nmem (c.nreg sB + 5 * i + 1)) = _
    rw [e0, e1]))

macro "have_d" : tactic => `(tactic| (
    have : d + 1 ≤ ((J.rL1 + J.rL2 : ℕ) : ℝ) := by exact_mod_cast hd))

macro "have_c3r" : tactic => `(tactic| (
    have c3r : keeps c₃ c₂ [lX, lA, lSB, lAB] := by
      intro r h1 h2 h3 h4; rw [hc3]; exact auto nbrHead_other
    have c3J : c₃.nreg lJ = j := by
      rwd [c3r,
        c2r]
    refine IRS.seq (nbrJ_irs hI₃ (E.hK.fix hI₃) (by
        rw [hc3]; show regB c₂.nmem nbrHead c₂.nreg lA = _
        rw [v3A, c2NF, hm2]; exact hNA.2.1) c3J hj1) ?_
    rintro c₄ hI₄ - - ⟨v4P, v4N, k4', hm4'⟩))

macro "obtain_c₁_3" : tactic => `(tactic| (
    obtain ⟨c₁, k₁, e₁, hk₁, v₁, f₁⟩ := leafSet_exec (P := P) hR c hw
    simp only [setList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at v₁
    obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s13⟩ := v₁
    have k1 : agreesOn r c₁ c, ¬ (140000 ≤ r ∧ r < 140014) := fun r hr =>
      f₁.1 r (by simp [setList]; omega)))

macro "obtain_d" : tactic => `(tactic| (
    obtain ⟨d', k, e, hk, v1, v2⟩ : runsEq P W (block [.addN 60016 30003 60020,
        .copyN 60017 60020]) d 2 d',
      d'.nreg 60016 = A₀ + i ∧ d'.nreg 60017 = i := by
      exec_block
      all_goals grind))

macro "have_hlow" : tactic => `(tactic| (
    have hlow : sameBelow (c₀.nreg ALLOC) c₁.nmem c₀.nmem := hI₁.hm
    have hX1 : X.holds P c₁.nmem (c₁.nreg (RS + 8)) (c₁.nreg ALLOC) := by
      rw [c8]
      exact X.mono _ _ _ _ _ hI₁.hA (X.local_ _ _ _ _ _ (by grind) hX)
    have hcap1 : c₁.nreg (RS + 7) ≤ X.cap P c₁.nmem (c₁.nreg (RS + 8)) := by
      rw [c7, c8, hXl P c₀.nmem c₁.nmem _ _ (by omega) hX]; omega))

macro "refine_script_3" : tactic => `(tactic| (
    refine ⟨?_, ?_, ?_, ?_, ?_⟩))

macro "have_f₄" : tactic => `(tactic| (
    have f₄ : FrameB (fun r => decide (L + 4 ≤ r ∧ r < L + 14)) c₃ c₄ :=
      ⟨fun r hr => auto r₄ r,
       by grind, m₄, rm₄, o₄⟩
    exact (frameB_mono f₁ (fun r hr => by grind)).trans ((frameB_mono f₂ (fun r hr => by grind)).trans ((frameB_mono f₃ (fun r hr => by grind)).trans (frameB_mono f₄ ((by grind)))))))

macro "exact_div_pos" : tactic => `(tactic| (
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩))

macro "exact_div_pos_of_neg_of_neg" : tactic => `(tactic| (
    exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
      (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩))

macro "have_hne" : tactic => `(tactic| (
    have hne := hM.nd p hp
    set u := M.W.vtx p
    set v := M.W.vtx ((p + 1) % M.W.n)
    set H := ball q (min r₁ r₂) ∩ {x | 0 < 1 * det u v x} with hH))

macro "obtain_a" : tactic => `(tactic| (
    obtain ⟨a, b, hab, -, -, -, ⟨⟨pa, ta, hA, hAa⟩, -⟩, ⟨⟨pb, tb, hB, hBb⟩, -⟩⟩ := hM.ends c (hF hc)))

macro "obtain_hWs" : tactic => `(tactic| (
    obtain ⟨hWs, hWb, hWf, hWo⟩ := FactsInterior.interiorWalk_spec hQ))

macro "obtain_σ" : tactic => `(tactic| (
    obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        0 < σ * det (P.vtx (P.n - 1)) (P.vtx 0) (P.vtx 1) := by
      grind))

macro "have_hN" : tactic => `(tactic| (
    have hN' : NFWithin c.nmem (c.nreg 81134) (c₀.nreg ALLOC) N :=
      Robust.transport hN (hI.hm)))

macro "rw_hW" : tactic => `(tactic| (
    rw [hW] at he
    rcases C.sideWalk_pos_cases C.sideBeta he hx.1 with hbox | ⟨i, hi, hie, hit⟩
    · exact absurd hz (C.sideWalk_box_pt C.sideBeta hbox hx.1 hx.2.1).1
    refine ⟨by omega, fun h0 => ⟨by omega, ?_⟩, fun hh => ⟨?_, ?_, hx.2.1⟩⟩
    · have hp0 : C.model.param Q x = 0 := by
        grind [Model.param]
      rw [hpos, hp0, Chazelle.Chain.sidePt_zero, hie, C.sideWalk_vtx_tour _ hi]
      grind [Chain.sideTour]
    all_goals grind))

macro "set_M" : tactic => `(tactic| (
    set M := J.whole.model with hMdef
    set M' := C'.model with hM'def
    have hM : WalkAx M := walkAx_chainModel hP))

macro "have_h1_2" : tactic => `(tactic| (
    have h1 : hk I S R j ∈ DownDrv.attachKeys I c := ⟨pa, ta, hAa, ea⟩
    have h2 : hk I S R ((j + 1) % N) ∈ DownDrv.attachKeys I c := ⟨pb, tb, hAb, eb⟩
    have hcases : hk I S R i = hk I S R j ∨ hk I S R i = hk I S R ((j + 1) % N) := by
      grind
    rcases hcases with e | e))

macro "have_hC_2" : tactic => `(tactic| (
    have hC := auto corr_right0 J
    obtain ⟨δ, hδ, h1⟩ := hW
    obtain ⟨δ₂, hδ₂, h2⟩ := hW₂
    obtain ⟨s, hnc, hs⟩ := ((eventually_not_cut_after hC.hM hC.hF hC.hfin
      ((((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n : ℕ)) + t)).and
      (Ioo_mem_nhdsGT (show 0 < min (min δ δ₂) (1 - t) from
        lt_min (lt_min hδ hδ₂) (by linarith)))).exists))

macro "filter_upwards_eventually_before_e" : tactic => `(tactic| (
    filter_upwards [eventually_before_end hVne, Ioo_mem_nhdsGT one_pos] with s h1 h2
    rw [show (p + M.W.n - 1) % M.W.n = p - 1 by
        rwd [show p + M.W.n - 1 = p - 1 + M.W.n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt]]
    refine harcV.2.2.2.2.2.2 _ _ (by omega) (by grind) (by grind) ?_
    have hc : ((p - 1 : ℕ) : ℝ) = p - 1 := by rwd [Nat.cast_sub]; simp))

macro "obtain_c₂_2" : tactic => `(tactic| (
    obtain ⟨c₂, k₂, e₂, hk₂, v46', r₂, m₂⟩ := cmpUpd_exec c₁ e₁.wb_right S₁
      (by rw [v46]; exact hI.vbn) hcand.1))

macro "calc_ncard" : tactic => `(tactic| (
    calc F.ncard * (γ + 1) ≤ 2 * (F.ncard * γ) := by nlinarith
      _ ≤ 2 * (2 * (D + 2) * (5 * M.W.n)) := Nat.mul_le_mul_left _ (auto hW.lemma23_walk)
      _ ≤ 2 * (2 * (D + 2) * (5 * (7 * (M.size + 1)))) := by gcongr
      _ = 140 * (D + 2) * (M.size + 1) := by ring))

macro "have_keep2" : tactic => `(tactic| (
    have keep2 : agreesOn r c₂ c₁, 240000 ≤ r → r < 250000 → ¬ (RS ≤ r ∧ r < RS + 300) :=
      fun r h1 h2 h3 => k2 r (not_oracle_sw h1 h2) (by grind) h3))

macro "obtain_h" : tactic => `(tactic| (
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩))

macro "filter_upwards_hoff" : tactic => `(tactic| (
    filter_upwards [hoff] with s hs
    filter_upwards [hs] with δ hδ))

macro "have_b3" : tactic => `(tactic| (
    have b3 := hab _ hj
    have fx : ∀ c', FInv E.W c₀ c' → c'.nreg 81015 = 5 ∧ c'.nreg 81016 = 7 ∧ c'.nreg 81014 = 3 ∧
        c'.nreg 81012 = 1 := fun c' h =>
      ⟨by rw [auto h.hin, hE.k5], by rw [auto h.hin, hE.k7],
        by rw [auto h.hin, hE.k3], by rw [auto h.hin, hE.k1]⟩
    obtain ⟨k5, k7, k3, k1⟩ := fx c hI))

macro "have_habove" : tactic => `(tactic| (
    have habove : ∀ c ∈ G, ∀ z ∈ c, z ∈ T → z.2 < q.2 → ∀ p ∈ U, z.2 < p.2 := by
      intro c hc z hz hzT hqz
      have := hUc.subset_left_of_subset_union (isOpen_lt continuous_const continuous_snd)
        (isOpen_lt continuous_snd continuous_const)
        (auto Set.disjoint_left.2)
        (fun p hp => (lt_or_gt_of_ne (hno c hc z hz hzT p hp)).elim Or.inr Or.inl)
        ⟨q, mem_connectedComponentIn hqf, hqz⟩
      exact fun p hp => this hp))

macro "have_s4" : tactic => `(tactic| (
    have s4 := kp2 (44 + 10 * ℓ) (by omega) (by unfold WrLev rL; omega)
    have s5 := kp2 (45 + 10 * ℓ) (by omega) (by unfold WrLev rL; omega)
    have s6 := kp2 (46 + 10 * ℓ) (by omega) (by unfold WrLev rL; omega)
    have s7 := kp2 (47 + 10 * ℓ) (by omega) (by unfold WrLev rL; omega)))

macro "rcases_hσ" : tactic => `(tactic| (
    rcases hσ with rfl | rfl
    all_goals grind))

macro "refine_spec_ifLtN_false" : tactic => `(tactic| (
    refine spec_ifLtN_false (by grind) ?_
    exec_block))

macro "have_e2m" : tactic => `(tactic| (
    have e2m : C.sideIdx C.sideBeta (2 * C.m) = C.sideIdx C.sideBeta 0 := by
      rw [C.sideIdx_eq, C.sideIdx_eq, Nat.add_mod_right, Nat.add_zero]
    have h6 : (C.sideWalk C.sideBeta).vtx (0 + 6) = C.top := C.sideWalk_vtx_six _
    rw [C.sideWalk_vtx_tour _ (Nat.zero_le _), Chain.sideTour] at h6
    have ztop : C.model.W.vtx (2 * C.m + 6) = C.vertex k := by
      rw [hW, C.sideWalk_vtx_tour _ le_rfl, Chain.sideTour, e2m, h6, ht]; rfl))

macro "have_hA₁" : tactic => `(tactic| (
    have hA₁ : c₁.nreg ALLOC = c.nreg ALLOC := by grind))

macro "rw_e" : tactic => `(tactic| (
    rw [e']; simp only [regB, regI, upd, ite_true]))

macro "have_s" : tactic => `(tactic| (
    have s : ∀ j, 700 ≤ j → j < 10000 → IScr (240000 + j) := by grind))

macro "rcases_t" : tactic => `(tactic| (
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl))

macro "show_offset" : tactic => `(tactic| (
    show Jordan.offset (M.W.vtx (p - 1)) (M.W.vtx ((p - 1 + 1) % M.W.n)) (1 - s) δ ∈ U
    rw [Nat.sub_add_cancel hp1, Nat.mod_eq_of_lt hp, ← prev_mod hp hp1]))

macro "simp_mem_cons" : tactic => `(tactic| (
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e1
    obtain ⟨g0, g1⟩ := e1))

macro "have_hRA" : tactic => `(tactic| (
    have hRA : R ⊆ A := connectedComponentIn_subset _ _
    obtain ⟨r₀, hr₀, hb₀⟩ := Metric.isOpen_iff.1 hRopen z₀ (hcR hz₀)
    let pt : ℝ → Point := fun τ => (z₀.1, z₀.2 + τ * (r₀ / 2))
    have hpt : ∀ τ, (τ = 1 ∨ τ = -1) → pt τ ∈ halfDisk z₀ r₀ τ := fun τ hτ =>
      vert_mem_halfDisk hτ (half_pos hr₀) (by linarith)))

macro "obtain_c₁_4" : tactic => `(tactic| (
    obtain ⟨c₁, e₁, v₁, o₁⟩ := out_instr (P := P) (Exec.subN hw dst mr sr)
    obtain ⟨c₂, e₂, v₂, o₂⟩ := out_instr (P := P) (Exec.addN e₁.wb_right dst dst jr
      (by grind [Out]))
    refine ⟨c₂, _, by omega, .ifLtN_true h (e₁ ;; e₂), ?_, (o₁.trans o₂).mono (by simp)⟩
    grind [Out]))

macro "have_hmem" : tactic => `(tactic| (
    have hmem : ∀ i, lo ≤ i → i < hi →
        m (S.bACT + i) ∈ items (fun i => m (S.bACT + i)) (lo, hi) :=
      fun i i1 i2 => mem_items.mpr (by grind)
    have hactμ : ∀ i, lo ≤ i → i < hi → m (S.bACT + i) < μ :=
      fun i i1 i2 => hD.sinv.lt _ hlv _ (hmem i i1 i2)))

macro "rw_r32" : tactic => `(tactic| (
    rw [hE₇.r32] at hlt
    have n70 : ¬ (M.W.vtx e).2 < (P.sheared.vtx (x.hgt - 1)).2 := fun h => by
      have := b70.2.2 h; omega
    by_cases hlt2 : c₇.nreg 50171 < c₇.nreg 50032))

macro "obtain_c₁_5" : tactic => `(tactic| (
    obtain ⟨c₁, k₁, e₁, hk₁, i30, i31, i32, i33, i34, i20, i28, i36, i37, i35, f₁⟩ :=
      shInit_exec (P := P) (R := R) c hw (by omega) (by omega)
    have k1 : agreesOn r c₁ c, (r < R + 20 ∨ R + 40 ≤ r) := fun r hr =>
      f₁.1 r (by grind)))

macro "have_c2NF" : tactic => `(tactic| (
    have c2NF : c₂.nreg lNF = c.nreg (sw 4) := by
      rw [hc2]; simp only [regB, regI, upd, ite_true]; omega
    have c2r : keeps c₂ c₁ [lNF] := by
      intro r hr; rw [hc2]; simp only [regB, regI, upd, ite_eq_right hr]
    have hK₂ := E.hK.fix hI₂
    refine IRS.seq (IRS.block nbrHead hI₂ (auto nbrHead_ok _ _ hK₂.2.1 hK₂.2.2.2.1 hK₂.2.2.1)) ?_))

macro "have_hU" : tactic => `(tactic| (
    have hU := g.U_ge
    have hE := g.END_eq))

macro "have_hjN" : tactic => `(tactic| (
    have hjN : j = N := by omega
    subst hjN
    obtain ⟨hw, h1⟩ := hI j c hc))

macro "have_hmn" : tactic => `(tactic| (
    have hmn : C.m < P.n := by
      have := C.m_lt; rw [hv.CQ, show P.sheared.n = P.n from shear_n _ _] at this; omega))

macro "have_hne_of" : tactic => `(tactic| (
    have hne_of : ¬ (c.nreg L = c.nreg (L + 2) ∧ 0 < c.nreg (L + 1) ∧ 0 < c.nreg (L + 3)) →
        BitIs c (R + 100) (M.key P.sheared (c.posR (L, L + 1)) <
          M.key P.sheared (c.posR (L + 2, L + 3))) := fun hne => by
      have := lexLt_iff_key ha hb hne
      grind [Config.posR]))

macro "have_ht_2" : tactic => `(tactic| (
    have ht : tau Q u L h1 h2 < 2 * L := tau_lt))

macro "have_za" : tactic => `(tactic| (
    have za : C.model.W.vtx (candIdx C.m S k + 6) = C.vertex k := by
      rw [hW, C.sideWalk_vtx_tour _ cv.1.1, Chain.sideTour, cv.1.2]
    have zb : C.model.W.vtx (candIdx C.m S (2 * C.m - k) + 6) = C.vertex k := by
      rw [hW, C.sideWalk_vtx_tour _ cv.2.1, Chain.sideTour, cv.2.2]
    simp only [ShotList.holeList, List.mem_map, List.mem_range] at hg
    obtain ⟨q, hq, rfl⟩ := hg))

macro "obtain_c₃" : tactic => `(tactic| (
    obtain ⟨c₃, e₃, v₃, f₃⟩ := copies_run (P := P) (copy2List R ℓ) c₂ w₂ (by
      simp only [copy2List, List.mem_cons, List.not_mem_nil, or_false]
      rintro p (rfl | rfl | rfl | rfl) q (rfl | rfl | rfl | rfl) <;> simp)
      (by simp [copy2List])
    simp only [copy2List, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at v₃))

macro "rintro_c_3" : tactic => `(tactic| (
    rintro c' rfl
    refine ⟨by simp [regI, upd], fun q hq => by simp [regI, upd, hq], rfl⟩))

macro "have_hI₁" : tactic => `(tactic| (
    have hI₁ : RecInv c.nmem L B A₀ (A₀ + 8 * K) c₁ c₁ :=
      { i_le := by omega, rK := r2, r0 := r3, r1 := r4, a21 := by omega,
        a22 := by omega, a23 := by omega, a24 := by omega,
        fr := by omega, rr := rfl, rm := rfl, out := rfl,
        mem := (by grind [recMem]) }))

macro "have_hv_2" : tactic => `(tactic| (
    have hv : c.nreg (R + 6) ≠ 1 := fun h' => hs (by rw [r30, r35]; have := hσb.2.2 h'; omega)
    have ord := ray_lt_iff (p := z) (t := t) (t' := tb) hσ1
    rw [ite_no _ _ (by grind [dirOf])] at ord
    by_cases hb : c₂.nreg (R + 30) < c₂.nreg (R + 247)))

macro "obtain_U" : tactic => `(tactic| (
    obtain ⟨U', -, -, r, hU', -, -, harcU, -⟩ := auto hM.attach_face
    obtain ⟨-, -, hkr⟩ := WalkAx.arc_cuts ⟨c, hc⟩ harcU
    obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ :=
      ((hf.and (WalkAx.eventually_after_start hkr)).and (Ioo_mem_nhdsGT one_pos)).exists
    have hUU := WalkAx.faces_unique hU' hU (auto harcU.2.2.2.2.2.2 p s hA.1 hs3.1 hs3.2) hs1))

macro "obtain_hR" : tactic => `(tactic| (
    obtain ⟨hR, hk⟩ := h
    refine ⟨hR, ?_⟩
    rcases hk with ⟨k, hx⟩ | ⟨k, hx⟩ | ⟨k, hx, s, hs, hl, he⟩))

macro "refine_frameN" : tactic => `(tactic| (
    refine PF.frameN (B := fun r => decide (r = 9999) || decide (60001 ≤ r ∧ r ≤ 60020) ||
      decide (30003 ≤ r ∧ r ≤ 30004) || decide (115000 ≤ r ∧ r ≤ 115005))
      ⟨fun r hr => ?_, fun r hr => ?_, fun a ha => ?_, fun a ha => ?_, ?_⟩ (fun r hr => ?_) ?_))

macro "filter_upwards_eventually_all_fini" : tactic => `(tactic| (
    filter_upwards [((Filter.eventually_all_finite (hM.finite_cuts hF hfin) (l := 𝓝[>] 0)
        (p := fun y s => x + s ≠ y)).2 fun y _ => by
          rcases le_or_gt y x with hy | hy
          · filter_upwards [self_mem_nhdsWithin] with s hs
            grind
          · filter_upwards [Ioo_mem_nhdsGT (show 0 < y - x by linarith)] with s hs
            grind)] with s hs hcut
    grind))

macro "filter_upwards_eventually_all_fini_2" : tactic => `(tactic| (
    filter_upwards [((Filter.eventually_all_finite (hM.finite_cuts hF hfin) (l := 𝓝[>] 0)
        (p := fun y s => x - s ≠ y)).2 fun y _ => by
          rcases le_or_gt x y with hy | hy
          · filter_upwards [self_mem_nhdsWithin] with s hs
            grind
          · filter_upwards [Ioo_mem_nhdsGT (show 0 < x - y by linarith)] with s hs
            grind)] with s hs hcut
    grind))

macro "exact_c_3" : tactic => `(tactic| (
    exact ⟨c', _, e₁ ;; e₂ ;; .ifLtN_false t1 (.ifLtN_false t2 (.ifLtN_false t3
      (e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; .ifLtN_false hlt ex))), by omega, b⟩))

macro "have_h12" : tactic => `(tactic| (
    have h12 : D.y₁ < D.y₂ := D.isTrap.bot_lt.trans D.isTrap.lt_top))

macro "have_hm1" : tactic => `(tactic| (
    have hm1 : c₁.nmem = c.nmem := by grind))

macro "have_hε0_2" : tactic => `(tactic| (
    have hε0 : 0 < ε := by grind))

macro "obtain_hw" : tactic => `(tactic| (
    obtain ⟨hw, h1, h2, -⟩ := id hI
    rw [h1, h2] at ht
    obtain ⟨e', k, ex, hI', RF', hk⟩ := key j e ht hI))

macro "obtain_hw_2" : tactic => `(tactic| (
    obtain ⟨hw⟩ := hI j c hc
    obtain ⟨c₁, k₁, e₁, hI₁, hk₁⟩ := auto hbody j c
    obtain ⟨c', k₂, e₂, hI', hk₂⟩ := auto ih))

macro "refine_chord" : tactic => `(tactic| (
    refine ⟨N.chord k, ?_, rfl⟩
    unfold NF.chord
    rw [NFLoc.getD_of_lt _ hk]))

macro "have_hholes" : tactic => `(tactic| (
    have := hholes j' (by omega)
    rw [k2 _ (by omega), k2 _ (by omega),
      show R + 10 + 2 * j' = R + (10 + 2 * j') by omega, hin _ (by omega),
      show R + 11 + 2 * j' = R + (11 + 2 * j') by omega, hin _ (by omega)]))

macro "have_d28" : tactic => `(tactic| (
    have d28 : c₃.nreg (R + 28) = j := by rw [k3 28 (by omega) (nw 28 (by omega)), k2 _ (by omega)]
    have d36 : c₃.nreg (R + 36) = AB + 4 * j := by
      rw [k3 36 (by omega) (nw 36 (by omega)), k2 _ (by omega), hptr]))

macro "obtain_hri" : tactic => `(tactic| (
    obtain ⟨-, hri', -⟩ := hI (j + 1) c' h'
    refine ⟨c', k, e, by grind, ?_⟩
    rw [hri, hri']
    have : (B + 2) * (n - j) = (B + 2) * (n - (j + 1)) + (B + 2) := by
      rw [← Nat.mul_succ]; grind))

macro "have_hv_3" : tactic => `(tactic| (
    have hv : C.model.pos P.sheared ⟨e, hc⟩ = C.model.W.vtx (e - 6 + 6) := by
      rw [pos_eq_sidePt, hpar, Chazelle.Chain.sidePt_zero, show e - 6 + 6 = e by omega]))

macro "have_hAL" : tactic => `(tactic| (
    have hAL : ALLOC = 9999 := rfl))

macro "have_hLt" : tactic => `(tactic| (
    have hLt := hostWF_pts hwf (by have := hG.1.1; omega)
    obtain ⟨c₁, k₁, e₁, hk₁, k78, k79, f₁⟩ := auto chIdx_exec (P := P) c
    set j := ((if b = 1 then T else 2 * m - T) + i) % (2 * m) with hj
    have hjm : j < 2 * m := auto Nat.mod_lt))

macro "have_hM" : tactic => `(tactic| (
    have hM : WalkAx M := walkAx_interiorModel hQ))

macro "have_hWn" : tactic => `(tactic| (
    have hWn := S.hW
    unfold hostWords at hWn))

macro "have_hgap" : tactic => `(tactic| (
    have hgap : ChordGap I S R j := ⟨c, hc, pa, pb, ta, tb, hAa, hAb, ea, eb, hne'⟩
    obtain ⟨k₁⟩ := DownDrv.attachKeys_sub hM (hF hc)
    have hsj : (j + 1) % N < N := Nat.mod_lt _ (by omega)
    have hkne := hk_succ_ne hM hF hfin (by omega : 2 ≤ N) hj))

macro "rcases_h" : tactic => `(tactic| (
    rcases h with h | h | h))

macro "simp_regB" : tactic => `(tactic| (
    simp only [regB, regI]
    grind))

macro "have_hE" : tactic => `(tactic| (
    have hE : 0 < E.length := by rw [B.hperm.length_eq, List.length_range]; have := B.hK; omega))

macro "have_hbv" : tactic => `(tactic| (
    have hbv : b ≠ v := by grind
    have hav : a ≠ v := by
      have := hM.nd _ (Nat.mod_lt (p + M.W.n - 1) hn0)
      rwa [prev_succ_mod hp] at this))

macro "have_hb₁" : tactic => `(tactic| (
    have hb₁ : b₁ < E := by
      by_contra hge
      set Z := E + b₁ + m p₂ + t + 1 with hZ
      have := auto h (Function.update (Function.update m b₁ Z) (Z + m p₂ + t) (v + 1))
      grind
    by_contra hge
    have := auto h (Function.update m (m b₁ + m p₂ + t) (v + 1))
    grind))

macro "have_hpos" : tactic => `(tactic| (
    have hpos : C.model.pos Q x = (C.sideWalk C.sideBeta).sidePt x.edge
        (C.model.param Q x) := rfl))

macro "intro_h0" : tactic => `(tactic| (
    intro h0 H C hC
    have hD := hwf.1
    have h0' : m D = 0 := by grind
    rcases hMD with ⟨-, H₀, C₀, hC₀, -⟩ | ⟨h1, -⟩))

macro "have_hL" : tactic => `(tactic| (
    have := hL.hFIRST; have := hL.hLEV; have := hL.hPV; have := hL.hFP; have := hL.hATT
    have := hL.hSO; have := hL.hSF; have := hL.hFPAR; have := hL.hFSZ; have := hL.hFPRE
    have := hL.hLBOT; have := hL.hLTOP; have := hL.hHALF; have := hL.hPOW; have := hL.hUPT
    have := hL.hUP; have := hL.hμU; have := hL.hNU; have := hL.hLU; have := hL.hVERT))

macro "have_hVfree" : tactic => `(tactic| (
    have hVfree : V ⊆ freeIn M.D T :=
      (Chazelle.Chain.regionsIn_subset hV).trans (Chazelle.Chain.freeIn_anti M.D hTF)
    set VT := connectedComponentIn (freeIn M.D T) v with hVT
    have hVVT : V ⊆ VT :=
      (Chazelle.Chain.regionsIn_isPreconnected hV).subset_connectedComponentIn hv hVfree
    have hTcut : ∀ k, M.IsCut T k → M.IsCut F k := fun k ⟨c, hc, h⟩ => ⟨c, hc.1, h⟩))

macro "have_hnσ" : tactic => `(tactic| (
    have hnσ : -σ = 1 ∨ -σ = -1 := by grind))

macro "have_k1" : tactic => `(tactic| (
    have k1 : c.nreg 81012 = 1 := by rw [auto hI.hin, hE.k1]))

macro "refine_r" : tactic => `(tactic| (
    refine ⟨r, hr, fun y hy h1 h2 => ?_⟩
    have := hsec y.swap (by rw [hTdef, transpose_vtx, swap_mem_ball_swap_iff]; omega)
      (by rw [hTn, hTdef, transpose_vtx, transpose_vtx, det_swap_swap_swap]; linarith)
      (by rw [hTdef, transpose_vtx, transpose_vtx, det_swap_swap_swap]; linarith)
    rw [Set.mem_sdiff, mem_transpose_filled_iff, Chazelle.Visibility.mem_transpose_boundary_iff,
      Prod.swap_swap] at this
    grind))

macro "rintro_p" : tactic => `(tactic| (
    rintro ⟨p, t, hp, h0, h1, ⟨X, hX1, hX2, j, hj⟩, rfl⟩))

macro "rw_h0" : tactic => `(tactic| (
    rw [h0, show (0 + M.W.n - 1) % M.W.n = M.W.n - 1 by
        rw [auto Nat.mod_eq_of_lt]; omega]
    refine harcV.2.2.2.2.2.2 _ _ (by omega) (by linarith) (by linarith) ?_
    rw [show ((M.W.n - 1 : ℕ) : ℝ) = M.W.n - 1 by rwd [Nat.cast_sub]; simp, h0]
    grind [sideInArc]))

macro "have_e" : tactic => `(tactic| (
    have e : rayPt ((b, y) : Point) (-1) t = ((b - t, y) : Point) := by
      simp [rayPt, sub_eq_add_neg]))

macro "have_hPb" : tactic => `(tactic| (
    have hPb : hostPt M.W (hk M S R ((i + 1) % nk M S R)) = M.W.sidePt p' t' := by
      rw [hb, hostPt_eq M.W hB.2.1 hB.2.2.1]))

macro "have_keep1" : tactic => `(tactic| (
    have keep1 : agreesOn r c₁ c, bandOf r ∉ oracleBands → r ≠ lJ := by grind
    have e4 : c₁.nreg (sw 4) = c.nreg (sw 4) :=
      auto keep1 _ (not_oracle_sw (by grind) (by grind))
    refine IRS.seq (IRS.block [.copyN lNF (sw 4)] hI₁
      ⟨auto iscr_sw, trivial⟩) ?_
    rintro c₂ hI₂ - - hc2))

macro "set_s" : tactic => `(tactic| (
    set s := min r r' / 2 with hs
    refine ⟨(w'.1, w.2 + τ * s), ?_, ?_⟩
    · rw [mem_halfDisk_iff]
      simp only [add_sub_cancel_left]
      have habs : |τ * s| < r := by
        grind
      refine ⟨by grind, ?_⟩
      have : τ * (τ * s) = s := by grind
      grind
    grind [vert_mem_halfDisk]))

macro "simp_rd" : tactic => `(tactic| (
    simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd] at p3 p2l p2b p2 p4l p4b
    simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd] at pperm psort p5l pNW))

macro "have_he1" : tactic => `(tactic| (
    have he1 : s.e₁ < P.n := by rw [← hQ]; exact q.he₁
    obtain ⟨c₁, k₁, e₁, hk₁, a30, a31, a32, F₁⟩ := normI_exec c hw hS he1 (by rw [← hQ]; exact q.he₂) (by rw [← hQ]; exact q.hs.2.2) (by rw [← hQ]; exact q.he.2.2) q.hs.1))

macro "obtain_pb" : tactic => `(tactic| (
    obtain ⟨pb, tb, hB, hBne⟩ := hM.other_attach (hFs he) heA
    obtain ⟨pb', tb', hB', hBne'⟩ := hM.other_attach (hFs hf') hA'
    obtain ⟨-, hy, -⟩ := hM.attach_seg (hFs he) heA hB (Ne.symm hBne)
    obtain ⟨-, hy', -⟩ := hM.attach_seg (hFs hf') hA' hB' (Ne.symm hBne')))

macro "rw_b" : tactic => `(tactic| (
    rw [show b = ((p + 1 : ℕ)) + 0 by grind, hostPt_eq W le_rfl one_pos, Chazelle.Chain.sidePt_zero,
      show ((p + 1 : ℕ) : ℝ) + 0 - p = 1 by grind, sidePt_one,
      Nat.mod_eq_of_lt (by
        have : ((p + 1 : ℕ) : ℝ) < W.n := by grind
        exact_mod_cast this)]))

macro "have_hW1" : tactic => `(tactic| (
    have hW1 : 1 ≤ W := by omega))

macro "have_hvq" : tactic => `(tactic| (
    have hvq : W.sidePt ((g + d) % W.n) t = J.whole.vertex J.m₁ := hpt.trans hv
    obtain ⟨hfree, hAt⟩ := sideAttach_shoot hP (Nat.mod_lt _ hn) ht ht1 hσ
      (by rw [hvq]; exact J.whole.vertex_snd_le_top (by grind [Merge.Junction.whole])) (by
        rw [auto hA.sideLeft_eq, hpt]; omega)
    rw [hvq] at hfree hAt))

macro "have_m1" : tactic => `(tactic| (
    have m1 : c₁.nmem = c.nmem := by grind))

macro "obtain_s_3" : tactic => `(tactic| (
    obtain ⟨s, hs0, hs1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hx))

macro "obtain_t0" : tactic => `(tactic| (
    obtain ⟨t0, t1, t2, t3, tS0, tS1, tS1lt, tpow, thalf, tent⟩ := tab_lt hR (by omega) hΛ
    obtain ⟨S, hS⟩ : ∃ S, c.nmem (h + 1) = S := by grind
    obtain ⟨T, hT⟩ : ∃ T, c.nmem (h + 2) = T := by grind))

macro "have_hW_2" : tactic => `(tactic| (
    have hW : P.n + 3 ≤ W := by have := E.hW; grind))

macro "have_hW_3" : tactic => `(tactic| (
    have hW := walkAx_of_goodModel hM
    obtain ⟨hfin, hAdm, -⟩ := hF))

macro "have_hm1_2" : tactic => `(tactic| (
    have hm1 : J.left.m = J.m₁ := rfl))

macro "have_v1" : tactic => `(tactic| (
    have v1 : C.model.W.vtx 1 = (-C.radius, C.radius) := rfl
    have v3 : C.model.W.vtx 3 = (C.radius, -C.radius) := rfl
    grind [Model.InnerPt, Polygon.n, Polygon.vtx]))

macro "obtain_c₄_2" : tactic => `(tactic| (
    obtain ⟨c₄, k₄, e₄, hk₄, s28, s36, f₄⟩ := stepArc_exec (P := P) (R := R) c₃ e₃.wb_right d31 d37
      (by omega) (by omega)
    have k4 : agreesOn r c₄ c₃, r ≠ R + 28 → r ≠ R + 36 := fun r h1 h2 =>
      f₄.1 r (by grind)))

macro "obtain_i_l" : tactic => `(tactic| (
    obtain ⟨i_l, d, hA⟩ := arc_keys hM hF hfin hne hX harc
    set N := nk M S X
    set n : ℝ := (M.W.n : ℝ)
    have hb : ∀ i, i < N → 0 ≤ hk M S X i ∧ hk M S X i < n := fun i hi =>
      hostKeys_bounds (hk_mem hM hF hfin hi)))

macro "rcases_param_eq_zero_iff" : tactic => `(tactic| (
    rcases (param_eq_zero_iff _ _ _).1 h.symm with h' | h' | h'))

macro "refine_spec_ifLtN_true" : tactic => `(tactic| (
    refine spec_ifLtN_true (by omega) ?_
    exec_block))

macro "rw_r32_2" : tactic => `(tactic| (
    rw [hE₇.r32] at hlt2
    have n71 : ¬ (P.sheared.vtx (x.hgt - 1)).2 < (M.W.vtx e).2 := fun h => by
      have := b71.2.2 h; omega))

macro "rw_vtx" : tactic => `(tactic| (
    rw [show ((SymPt.vtx (hc - 1)).eval P.sheared) = P.sheared.vtx (x.hgt - 1) from rfl] at b70 b71
    by_cases hlt : c₇.nreg 50170 < c₇.nreg 50032))

macro "by_contra_hle" : tactic => `(tactic| (
    by_contra hle
    have hsub : ∀ z ∈ r.toSet M Q, z.1 = (M.pos Q r.lpos).1 := by
      rintro z ⟨-, hz1, hz2⟩
      linarith
    have ha : a ∈ r.toSet M Q := by rw [hcab]; exact Geometry.left_mem_segment _ _
    have hb : b ∈ r.toSet M Q := by rw [hcab]; exact Geometry.right_mem_segment _ _))

macro "have_hgn_2" : tactic => `(tactic| (
    have hgn : gW J < J.whole.model.W.n := by
      unfold gW; rw [cm_n]; have := tpos_lt J.whole J.m₁; omega))

macro "obtain_i_2" : tactic => `(tactic| (
    obtain ⟨i, rfl⟩ : ∃ i, q = i + 6 := ⟨q - 6, by omega⟩))

macro "obtain_j" : tactic => `(tactic| (
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩))

macro "exact_c_4" : tactic => `(tactic| (
    exact ⟨c', _, e₁ ;; e₂ ;; .ifLtN_false t1 (.ifLtN_false t2 (.ifLtN_true
      (by rw [hE₂.r32]; omega) ex)), by omega, b⟩))

macro "have_p70" : tactic => `(tactic| (
    have p70 : (M.W.vtx e).2 < (P.sheared.vtx (x.hgt - 1)).2 := b70.2.1 (by
      have := b70.1; rw [hE₇.r32] at hlt; omega)))

macro "have_p71" : tactic => `(tactic| (
    have p71 : (P.sheared.vtx (x.hgt - 1)).2 < (M.W.vtx e).2 := b71.2.1 (by
      have := b71.1; rw [hE₇.r32] at hlt2; omega)))

macro "intro_p" : tactic => `(tactic| (
    intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq] at hp hq ⊢
    simp only [Geometry.add_snd, Geometry.smul_snd]
    rw [show τ * (a * p.2 + b * q.2 - w.2) = a * (τ * (p.2 - w.2)) + b * (τ * (q.2 - w.2)) by
        grind]))

macro "refine_b" : tactic => `(tactic| (
    refine ⟨fun b n h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))

macro "have_ex" : tactic => `(tactic| (
    have ex : Exec P W vtxH c cT _ :=
      e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈ ;; e₉ ;;
        e₁₀ ;; e₁₁ ;; e₁₂ ;; e₁₃ ;; eT
    refine ⟨cT, _, by omega, ex, t09, ?_, ?_, ?_, ?_, t1415, (o113.trans oT).mono ?_⟩))

macro "have_gL0" : tactic => `(tactic| (
    have gL0 : c₁.nreg L = c.nreg L := by grind
    have gL1 : c₁.nreg (L + 1) = c.nreg (L + 1) := by grind
    have gL2 : c₁.nreg (L + 2) = c.nreg (L + 2) := by grind
    have gL3 : c₁.nreg (L + 3) = c.nreg (L + 3) := by grind))

macro "have_hina" : tactic => `(tactic| (
    have hina : ∀ x, min a q.1 < x → x < max a q.1 → ((x, q.2) : Point) ∈ dom R S := by
      grind
    have hinb : ∀ x, min b q.1 < x → x < max b q.1 → ((x, q.2) : Point) ∈ dom R S := by
      grind))

macro "have_robust_addr2" : tactic => `(tactic| (
    have := robust_addr2 (o := 5 * r + 4)
      (fun m' hm' => by
        have := ((h m' hm').2.2.2.2.2.2.2.1 r hr).2.2.1
        omega)
    omega))

macro "have_S₁" : tactic => `(tactic| (
    have S₁ : SEnv P W O s c₁ := hS.keep (by grind)
      (by grind) (by grind)))

macro "have_b0" : tactic => `(tactic| (
    have b0 := g.base_eq 0; have b1 := g.base_eq 1; have b2 := g.base_eq 2; have b3 := g.base_eq 3))

macro "have_hpw" : tactic => `(tactic| (
    have hpw := hI.pw
    have hlo := hI.lo
    have hhi := hI.hi
    have hp1 : 1 ≤ 2 ^ c.nreg 170052 := Nat.one_le_two_pow))

macro "intro_h" : tactic => `(tactic| (
    intro h
    have := congrArg (fun M : Model => M.counted 0) h
    simp [Chain.model, Polygon.interiorModel] at this))

macro "obtain_h45" : tactic => `(tactic| (
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h45, -⟩ := hA.hst))

macro "obtain_hkb" : tactic => `(tactic| (
    obtain ⟨-, -, hkb⟩ := WalkAx.arc_cuts ⟨c, hc⟩ harc
    obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ :=
      ((hoff.and (WalkAx.eventually_after_start hkb)).and (Ioo_mem_nhdsGT one_pos)).exists
    obtain ⟨δ, hδU, hδ⟩ := ((auto harc.2.2.2.2.2.2 p s hp hs3.1 hs3.2).and hs1).exists))

macro "obtain_y" : tactic => `(tactic| (
    obtain ⟨y, ⟨hy1, hy2⟩, hy3, hy4⟩ := (e1.and (nhdsWithin_le_nhds hev)).exists))

macro "rcases_q" : tactic => `(tactic| (
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl))

macro "have_hpr" : tactic => `(tactic| (
    have hpr : ∀ i, i < A → (cmpPr P x d AB A c.nmem (c.nmem (SB + i)) = true ↔
        KeyPred M P.sheared x (N.arc (N.seq.getD i 0)).s) := fun i hi => by
      rw [hseq i hi]
      exact cmpPr_eq hN x hx hst (seq_lt hNF hi)))

macro "have_hv1" : tactic => `(tactic| (
    have hv1 : ∀ v, v < R → fv d.nmem A R 1 v = ord v := by grind
    have hv3 : ∀ v, v < R → fv d.nmem A R 3 v = prg v := by grind
    have hv4 : ∀ v, v < R → fv d.nmem A R 4 v = pch v := by grind))

macro "obtain_c₂_3" : tactic => `(tactic| (
    obtain ⟨c₂, k₂, e₂, hk₂, pc₂, f₂⟩ := loadArc_exec (P := P) (R := R) cc hwc c31 (by
      omega)
    have k2 : agreesOn r c₂ cc, ¬ (R + 38 ≤ r ∧ r < R + 44) := fun r hr =>
      f₂.1 r (by grind)))

macro "obtain_c₂_4" : tactic => `(tactic| (
    obtain ⟨c₂, k₂, e₂, hk₂, q56, q57, r₂⟩ : runsEq P W (block [.subN 50056 50002 50081, .subN 50057 50056 50053]) c₁ 2 c₂,
      c₂.nreg 50056 = e - 6 ∧ c₂.nreg 50057 = e - 6 - C.m ∧
        keeps c₂ c₁ [50056, 50057] := by
      exec_block
      grind))

macro "obtain_hp1" : tactic => `(tactic| (
    obtain ⟨hp1, hp2, hpx⟩ := (mem_seg_iff hsu).1 hps
    obtain ⟨y', hy'1, hy'2, hb1, hb2, hcases⟩ := exists_clamp (q := q.2) hp1 hp2
    have hy'in1 : y₁ < y' := lt_of_lt_of_le (lt_min h1 h.bot_lt) hb1
    have hy'in2 : y' < y₂ := lt_of_le_of_lt hb2 (max_lt h2 h.lt_top)))

macro "rw_heq" : tactic => `(tactic| (
    rw [heq] at hue'
    obtain ⟨s, hs0, hs1, hs⟩ := Geometry.mem_segment_iff_lerp.1 hue'
    rcases hs0.lt_or_eq with hs0 | hs0
    · rcases hs1.lt_or_eq with hs1 | hs1
      · grind
      · rw [hs1, Geometry.lerp_one] at hs
        exact ⟨a, (by grind), by grind, by
          rw [heq, hs, Geometry.segment_comm]⟩
    grind))

macro "set_s_2" : tactic => `(tactic| (
    set s := min (T / 2) (r / 2) with hs
    have hs0 : 0 < s := lt_min (by linarith) (by linarith)
    have hsT : s < T := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hsr : s < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)))

macro "exact_c_5" : tactic => `(tactic| (
    exact ⟨c', _, e₁ ;; e₂ ;; .ifLtN_false t1 (.ifLtN_true
      (by rw [q02, hE₂.r32]; omega) ex), by omega, b⟩))

macro "have_g9" : tactic => `(tactic| (
    have g9 : d₂.nreg 150009 = γ := by grind
    rw [h9, g9] at hx₂
    have hlog : Nat.log 2 γ ≤ t := by
      rcases Nat.eq_zero_or_pos γ with h0' | hpos
      · rw [h0']; simp
      · have := auto Nat.log_lt_of_lt_pow (b := 2) (x := t + 1) (y := γ)
        omega))

macro "have_hA0" : tactic => `(tactic| (
    have hA0 := hI.hA
    have hAW := hI.hw.1 ALLOC))

macro "have_hW_4" : tactic => `(tactic| (
    have hW : C.model.W = C.sideWalk C.sideBeta := rfl))

macro "have_hsubR" : tactic => `(tactic| (
    have hsubR : ∀ p ∈ A', p ∈ R → connectedComponentIn A' p ⊆ R := by
      intro p hp hpR
      rw [hR, connectedComponentIn_eq hpR]
      exact connectedComponentIn_mono p hA'A
    have hRτR : ∀ τ, (τ = 1 ∨ τ = -1) → connectedComponentIn A' (pt τ) ⊆ R := by grind [halfDisk_subset_ball]))

macro "obtain_a0" : tactic => `(tactic| (
    obtain ⟨a0⟩ := Corr.key_mem hA.1 hA.2.1 hA.2.2.1
    obtain ⟨b0⟩ := Corr.key_mem hB.1 hB.2.1 hB.2.2.1
    obtain ⟨x0⟩ := Corr.key_mem hpx htx.1.le htx.2
    have hoy : off n g (((g + d) % n : ℕ) + t) = d + t := off_key hC.hg (by have := hC.hL; omega)
      ht.1.le ht.2))

macro "refine_r_2" : tactic => `(tactic| (
    refine ⟨fun r hr hra => ?_, fun r hr => ?_, fun a ha => ?_, fun a ha => ?_, ?_, ?_, ?_⟩))

macro "rintro_x" : tactic => `(tactic| (
    rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    refine ⟨_, ⟨i, hi, rfl⟩, ?_⟩))

macro "rw_mod_eq_of_lt" : tactic => `(tactic| (
    rw [Nat.mod_eq_of_lt h1] at this; omega))

macro "rw_e₁" : tactic => `(tactic| (
    rw [e₁]; simp [regB, regI, upd, h1, h2]))

macro "simp_regB_2" : tactic => `(tactic| (
    simp only [regB, regI]; grind))

macro "have_h3" : tactic => `(tactic| (
    have h3 : (E.Bf + 2) * (E.R - r) = (E.Bf + 2) * (E.R - (r + 1)) + (E.Bf + 2) := by
      rw [show E.R - r = (E.R - (r + 1)) + 1 by omega, Nat.mul_add, Nat.mul_one]
    omega))

macro "have_hlv" : tactic => `(tactic| (
    have hlv : Lv ((lo, hi) :: rest) fin (lo, hi) := Or.inl List.mem_cons_self))

macro "intro_s_2" : tactic => `(tactic| (
    intro s hs
    rw [show lerp ((a, y) : Point) (b, y) s = ((a + s * (b - a), y) : Point) by
        grind]
    exact h.open_mem _ (by nlinarith [h.lt, hs.1]) (by nlinarith [h.lt, hs.2])))

macro "rintro_h1" : tactic => `(tactic| (
    rintro ⟨h1, h2, h3⟩))

macro "rw_mem_ball" : tactic => `(tactic| (
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]))

macro "set_W" : tactic => `(tactic| (
    set W' := C'.model.W with hW'
    have hn : 0 < W.n := by rw [hW, WalkEmbed.cm_n]; omega
    have hn' : 0 < W'.n := by rw [hW', WalkEmbed.cm_n]; omega
    have hdt' : t = 0 → 1 ≤ d := fun h => by
      rw [h, add_zero] at hdt; exact_mod_cast hdt))

macro "have_hdir" : tactic => `(tactic| (
    have hdir : dirCode M e = 0 := by grind
    have hhor : (M.wa x.edge).2 = (M.wb x.edge).2 := by
      unfold dirCode at hdir
      grind))

macro "have_hv_4" : tactic => `(tactic| (
    have hv := hσb.2.1 (by have := hσb.1; omega)
    have ord := ray_lt_iff (p := z) (t := t) (t' := tb) hσ1
    rw [ite_yes _ _ (by grind [dirOf])] at ord
    by_cases hb : c₂.nreg (R + 30) < c₂.nreg (R + 246)))

macro "rintro_c_4" : tactic => `(tactic| (
    rintro c ⟨hc, z, ⟨hz, hzD⟩, hzU⟩
    obtain ⟨h1, h2, -⟩ := hcl hzU
    rcases h2.lt_or_eq with h2 | h2))

macro "exec_block_disch" : tactic => `(tactic| (
    exec_block
    all_goals try (simp (disch := omega) only [Machine.upd_same,
      Machine.upd_other, hB', h23]; omega)
    all_goals try omega
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, rfl, rfl, rfl, rfl⟩))

macro "obtain_hl" : tactic => `(tactic| (
    obtain ⟨hl, hHW, hEb, hs⟩ := hwf.2 H C hC
    refine ⟨hd, fun H' C' hC' => ?_⟩
    have c0 : m' d = m bw := by simpa using auto hc 0
    have hHH := NFLoc.hostAt_unique (by rw [← c0]; exact hC'.1) (hostAt_agree hC.1 hEb he)))

macro "have_A₁" : tactic => `(tactic| (
    have A₁ : c₁.nreg ALLOC = c.nreg ALLOC := by grind))

macro "have_hi" : tactic => `(tactic| (
    have hi := hI'.i_le
    rw [hI'.rK] at htest
    refine ⟨d', k, e, hw', hI', by omega, ?_, ?_⟩
    all_goals omega))

macro "have_hp0" : tactic => `(tactic| (
    have hp0 : p = 0 := by
      have : (p : ℝ) ≤ 0 := by linarith
      exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le p)))

macro "have_hrw" : tactic => `(tactic| (
    have hrw := auto hrow (g - 1)
    obtain ⟨hNL, -⟩ := auto hE (g - 1) (2 * i)
    simp only [rowE, hR hg1, show ∀ x, x + 3 * (2 * i) = x + 6 * i by omega] at hNL))

macro "have_hwv_2" : tactic => `(tactic| (
    have hwv : M.W.sidePt p 0 = M.W.vtx p := Chazelle.Chain.sidePt_zero _ _))

macro "have_r35" : tactic => `(tactic| (
    have r35 : c₂.nreg (R + 35) = c.nreg (R + 35) := by
      grind
    have r30 : c₂.nreg (R + 30) = 0 := by
      grind
    have w₂ := e₂.wb_right
    have hσ1 : σ = 1 ∨ σ = -1 := by rw [hσ]; unfold dirOf; split_ifs <;> simp))

macro "obtain_b1" : tactic => `(tactic| (
    obtain ⟨b1, b2⟩ := B
    obtain ⟨a1, a2⟩ := A))

macro "obtain_h0" : tactic => `(tactic| (
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hC
    have c0 := auto hc 0
    have c4 := auto hc 4
    refine ⟨?_, h1, by rwa [auto hc 1], by rwa [auto hc 2], by rwa [auto hc 3],
      by grind⟩))

macro "obtain_i_3" : tactic => `(tactic| (
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr))

macro "obtain_s_4" : tactic => `(tactic| (
    obtain ⟨s, hs0, hs1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hz))

macro "refine_ifT" : tactic => `(tactic| (
    refine (FRS.ifT a (FRS.skip (K := 0) hI₁ ⟨?_, f₁⟩)).mono (by omega) (fun _ h => h)))

macro "refine_spec_ifLtN_true_2" : tactic => `(tactic| (
    refine spec_ifLtN_true (by grind) ?_
    refine spec_skip ‹_› ?_))

macro "rintro_d" : tactic => `(tactic| (
    rintro ⟨d, t, h0, h1, h2, h3, rfl⟩))

macro "rw_q23" : tactic => `(tactic| (
    rw [q23, show c₂.nreg lH = 0 by
        grind, hpe] at hse
    obtain ⟨hkl, hkh⟩ := symHgt hs hsl
    rw [hse] at hkh
    set k := if c₃.nreg (sw 724) = 0 then c₃.nreg (sw 724 + 1) else c₃.nreg (sw 724 + 2) with hkd))

macro "set_M_2" : tactic => `(tactic| (
    set M := C.model with hM
    set x : WPos := ⟨e, hc⟩ with hx
    have hn : M.W.n = 2 * C.m + 7 := C.sideWalk_n _))

macro "simp_envRegs" : tactic => `(tactic| (
    simp only [envRegs, List.mem_cons, List.not_mem_nil, or_false] at hr))

macro "simp_rd_2" : tactic => `(tactic| (
    simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd]))

macro "have_hσ" : tactic => `(tactic| (
    have hσ' : -σ = 1 ∨ -σ = -1 := by grind
    have hposT : 0 < (-σ) * det (T.vtx (T.n - 1)) (T.vtx 0) (T.vtx 1) := by
      rw [hTn, hTdef, transpose_vtx, transpose_vtx, transpose_vtx, det_swap_swap_swap]
      linarith))

macro "obtain_reg" : tactic => `(tactic| (
    obtain ⟨-, -, -, reg, hRC, hCS, hAO, hRO, -⟩ := hNF'
    have hregs : C.model.NFRegs Q N reg := ⟨hRC, hCS, hAO, hRO⟩
    have hGM : C.model.GoodModel := auto Or.inl
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩))

macro "obtain_reg_2" : tactic => `(tactic| (
    obtain ⟨reg, -, hA, -⟩ := NFLoc.isNF_arcs h.isNF
    obtain ⟨-, harc⟩ := hA.1 j hj
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hprop⟩ := id h.isNF
    obtain ⟨hs, he⟩ := hprop j hj))

macro "have_e_2" : tactic => `(tactic| (
    have e : rayPt ((a, y) : Point) 1 t = ((a + t, y) : Point) := by grind))

macro "have_t3" : tactic => `(tactic| (
    have t3 : ¬ c₂.nreg 10502 < c₂.nreg 50032 := by rw [hE₂.r32]; omega
    have e₃ := Exec.subN (P := P) e₂.wb_right 50120 50201 50081))

macro "set_k" : tactic => `(tactic| (
    set k := Chazelle.Chain.sideE C.m j with hkdef
    have hk : k ≤ C.m := Chazelle.Chain.sideE_le hj.le
    have ha := candIdx_le (m := C.m) (j := k) hSle (by omega)
    have hb := candIdx_le (m := C.m) (j := 2 * C.m - k) hSle (by omega)))

macro "have_hc1" : tactic => `(tactic| (
    have hc1' : y₁ < c := by grind
    have hc2' : c < y₂ := (by grind)))

macro "have_nk" : tactic => `(tactic| (
    have nk : ∀ q, 81000 ≤ q → q < 82000 → ¬ KeyW q := by grind))

macro "by_cases_hA" : tactic => `(tactic| (
    by_cases hA : ∃ c₀ ∈ E₁, ∃ z₀ ∈ c₀, z₀ ∈ D ∧ z₀ ∈ closure U ∧ q.2 < z₀.2 ∧ z₀.2 < y₂))

macro "by_cases_hA_2" : tactic => `(tactic| (
    by_cases hA : ∃ c₀ ∈ E₂, ∃ z₀ ∈ c₀, z₀ ∈ D ∧ z₀ ∈ closure U ∧ y₁ < z₀.2 ∧ z₀.2 < q.2))

macro "by_cases_ht" : tactic => `(tactic| (
    by_cases ht : c.nreg a < c.nreg b))

macro "exact_c_6" : tactic => `(tactic| (
    exact ⟨c', _, e₁ ;; e₂ ;; .ifLtN_true (by rw [q01, hE₂.r81]; omega) ex,
      by omega, b⟩))

macro "have_e1" : tactic => `(tactic| (
    have e1 : f 240611 = 1 := hk1))

macro "have_h51" : tactic => `(tactic| (
    have h51 : c.nmem (s.m₀ (s.h + 3) + c.nreg 170051) = c.nreg 170051 / 2 := by
      rw [hS.mem _ (hlow.2.2 _ hqr)]; exact (hS.grade.holds).2.2.1 _ hqr
    have hg : c.nreg 170052 < c.nreg 170053 := by rw [hpw]; exact Nat.lt_two_pow_self))

macro "have_hAH" : tactic => `(tactic| (
    have hAH : A₀ ≤ H := by omega
    have hHk : H ≤ A₀ + k₁ := by grind
    obtain ⟨hM₁, hwf₁⟩ := desc_agree hwf hM hlow₁
    have hI : BuildNF.Input M P.sheared L E :=
      ⟨walkAx_of_goodModel hgood, hok, hperm,
        BuildNF.sorted_of_codeLe (walkAx_of_goodModel hgood) hok hperm hsort⟩))

macro "have_hmn_2" : tactic => `(tactic| (
    have hmn := T.hm
    have hm1 := C.one_le))

macro "intro_j" : tactic => `(tactic| (
    intro j hj hjk
    refine (IRS.instr1 hI₃ (i := .addN lH j K1) ⟨by grind, by omega⟩).mono le_rfl ?_
    rintro c' rfl
    refine ⟨k, ?_, hkl, hkh, fun r hr1 hr2 hr3 hr4 => ?_, ?_, fun a ha => ?_⟩))

macro "obtain_q" : tactic => `(tactic| (
    obtain ⟨q, hqU, hdq⟩ := Metric.mem_closure_iff.1 hwc r hr
    have hqb : q ∈ ball w r := by rw [mem_ball, dist_comm]; omega
    refine ⟨w, hw, r, hr, if w.2 < q.2 then 1 else -1, ?_, hb, ?_⟩))

macro "obtain_q60" : tactic => `(tactic| (
    obtain ⟨q60, q61, r₅⟩ := q
    have ih : c₅.SymPtIn 50160 (.vtx (hc - 1)) := ⟨q60, q61⟩))

macro "refine_ifF_2" : tactic => `(tactic| (
    refine (FRS.ifF a1 ?_).mono le_rfl (fun _ h => h)))

macro "refine_ifT_2" : tactic => `(tactic| (
    refine (FRS.ifT a1 ?_).mono le_rfl (fun _ h => h)))

macro "rw_e₁_2" : tactic => `(tactic| (
    rw [e₁]; simp [regB, regI, upd, h]))

macro "rw_ite_eq_right" : tactic => `(tactic| (
    rw [ite_eq_right (by omega)]))

macro "set_P_2" : tactic => `(tactic| (
    set P := (6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n with hPdef))

macro "have_h3_2" : tactic => `(tactic| (
    have h3 : 3 ≤ N := three_le_nk hQ hFam hne hR))

macro "have_hX" : tactic => `(tactic| (
    have hX := normPos_vtx M Q P.n x
    have hY := normPos_vtx M Q P.n y
    obtain ⟨c₁, k₁, e₁, hk₁, b₁, f₁⟩ := auto kltSeq_exec (P := P) _ (R + 30) (cmpList R ℓ) c hw
      hz (cmpList_ok hℓ)))

macro "have_hc4" : tactic => `(tactic| (
    have hc4 : ∀ i, i < n → c₄.nmem (Z1 + i) = c.nmem (Z1 + i) ∧ c₄.nmem (Z2 + i) = c.nmem (Z2 + i) :=
      fun i hi => ⟨by grind, by grind⟩
    rcases eq_or_lt_of_le htt with h | h))

macro "have_ho₂" : tactic => `(tactic| (
    have ho₂ : c₂.OriginIn (R + 3) o := originIn_copy hoc (k2 _ (by omega)) (k2 _ (by omega))
      (k2 _ (by omega))
    have g6 : c₂.nreg (R + 6) = c.nreg (R + 6) := by grind))

macro "have_hxlo" : tactic => `(tactic| (
    have hxlo := hI.xlo
    have hhiy := hI.hiy
    have hyn := hI.yn))

macro "have_i01" : tactic => `(tactic| (
    have i01 := auto hinp 50201
    have i02 := auto hinp 50202))

macro "obtain_hp" : tactic => `(tactic| (
    obtain ⟨hp, ht0, ht1, hpt⟩ := harr
    have hsec' : sideLeft C.model.W p t (rayPt (C.model.W.sidePt p t) σ 1) := by
      grind
    have hy : (P.sheared.vtx h).2 = (C.model.W.sidePt p t).2 := by grind
    have epar := auto param_of_arrival P.sheared))

macro "rintro_c₁" : tactic => `(tactic| (
    rintro c₁ hI₁ - - ⟨v1, o1, m1⟩))

macro "rw_trans" : tactic => `(tactic| (
    rw [(o₂.trans (((((((((((o₃.trans o₄).trans o₅).trans o₆).trans o₇).trans o₈).trans o₉).trans
      o₁₀).trans o₁₁).trans o₁₂).trans o₁₃))).1 _ (by simp), v₁]))

macro "rw_unwrapK_self" : tactic => `(tactic| (
    rw [unwrapK_self] at hxu
    set xx := unwrapK n a ((p : ℝ) + t) with hxx
    have hxa : ukey M S X i_l 0 < xx := by grind
    have hxd : xx < ukey M S X i_l d := by rw [hA.hud]; grind))

macro "simp_disch_2" : tactic => `(tactic| (
    simp (disch := omega) only [Machine.upd_same, Machine.upd_other]))

macro "by_contra_h" : tactic => `(tactic| (
    by_contra h
    obtain ⟨s, hs, hs'⟩ :=
      (hev.and (Ioo_mem_nhdsGT (show 0 < l - z.1 by linarith))).exists))

macro "by_contra_h_2" : tactic => `(tactic| (
    by_contra h
    obtain ⟨s, hs, hs'⟩ :=
      (hev.and (Ioo_mem_nhdsGT (show 0 < z.1 - r by linarith))).exists))

macro "have_e_3" : tactic => `(tactic| (
    have e' : ∀ q, c'.nreg q = regB c₁.nmem [.subN 81071 81071 81017] c₁.nreg q :=
      fun q => by rw [h']
    refine ⟨?_, fun q hq => by rw [e']; simp [regB, regI, upd, hq]; grind⟩))

macro "have_hQ_3" : tactic => `(tactic| (
    have hQ : P.sheared.n = P.n := shear_n _ _))

macro "have_hab" : tactic => `(tactic| (
    have hab : ((a, y) : Point) ≠ (b, y) := fun e => h.lt.ne (congrArg Prod.fst e)))

macro "have_hsimp" : tactic => `(tactic| (
    have hsimp : C.P.Simple := by rw [hCQ]; exact (shearInvariance P.epsOf P).1 hG.1))

macro "have_hsimp_2" : tactic => `(tactic| (
    have hsimp : Cα.P.Simple := by rw [hP.hQ]; exact (shearInvariance E.P.epsOf E.P).1 hE.hG.1))

macro "have_hv_5" : tactic => `(tactic| (
    have hv : J.whole.vertex (J.m₁ + J.right.topIdx) = J.right.top := by
      rw [Merge.Junction.whole_vertex_add]; rfl))

macro "have_hwm" : tactic => `(tactic| (
    have hwm : J.whole.m = J.m₁ + J.m₂ := rfl))

macro "have_hwrap" : tactic => `(tactic| (
    have hwrap := arc_chain X.hQ X.hFam hg hgc harc hA.hil hA.hd0 hA.hdN hA.hr
      (fun j hj0 hjd => (hA.inner j hj0 hjd).2) hA.gaps))

macro "obtain_cL" : tactic => `(tactic| (
    obtain ⟨cL, cR, hcL, hcR, hne, -, hsides⟩ := two_components hP))

macro "obtain_μ" : tactic => `(tactic| (
    obtain ⟨μ, hμ⟩ : ∃ μ, c.nreg 218005 = μ := (by grind)))

macro "rintro_t" : tactic => `(tactic| (
    rintro ⟨t, ht0, ht1, rfl⟩))

macro "rw_div_lt_one" : tactic => `(tactic| (
    rw [div_lt_one (by linarith)]; linarith))

macro "rw_hnW" : tactic => `(tactic| (
    rw [hnW] at hs1 he1
    have S : SEnv O P C H (m₀ (MD + 1)) h γ m₀ A₀ W :=
      ⟨hD.2.1, hD.1, hHA, hHwf, hlen, hsC, hX, hcap, hAW, hHW, by omega, hG⟩))

macro "rw_E₁" : tactic => `(tactic| (
    rw [show E₁ J = 2 * J.m₁ + 7 by unfold E₁; omega] at hdE))

macro "set_n" : tactic => `(tactic| (
    set n := 2 * C.m + 7 with hn))

macro "simp_sw" : tactic => `(tactic| (
    simp only [sw, Nat.reduceAdd] at *
    exec_block))

macro "have_hLR" : tactic => `(tactic| (
    have hLR : ∀ {d : ℕ} {t : ℝ}, d < L → t < 1 → d + t < L := fun {d t} hd ht => by
      have : (d : ℝ) + 1 ≤ L := by exact_mod_cast hd
      linarith))

macro "have_hjP" : tactic => `(tactic| (
    have hjP := OracleQ.predP_lt hj1
    have hjN := OracleQ.succP_lt hj1
    have c4SB : c₄.nreg lSB = c.nmem (c.nreg (sw 4) + 6) := by
      rwd [k4', show c₃.nreg lSB = c.nmem (c.nreg (sw 4) + 6) by
          rw [hc3]; grind]))

macro "refine_d₄" : tactic => `(tactic| (
    refine ⟨d₄, _, by omega, .ifLtN_false g1 (.ifLtN_false g2 (f₁ ;; f₂ ;; f₃ ;; f₄)),
      ?_, fun _ => ⟨?_, ?_⟩, (((p₁.trans p₂).trans p₃).trans p₄).mono (by simp)⟩))

macro "set_a" : tactic => `(tactic| (
    set a := c.posR (L, L + 1) with ha_def
    set b := c.posR (L + 2, L + 3) with hb_def
    set x := c.nreg (R + 10 + 2 * ℓ)
    set y := c.nreg (R + 11 + 2 * ℓ)))

macro "set_ps" : tactic => `(tactic| (
    set ps := (List.range sl.q).map (rdPc m sl.L) with hps
    have hlen : ps.length = sl.q := by grind
    have hne : ps ≠ [] := by
      grind
    have hget : ∀ i hi, ps[i]'hi = rdPc m sl.L i := by grind))

macro "simp_mem_iUnion" : tactic => `(tactic| (
    simp only [mem_iUnion] at hw
    obtain ⟨ab, hab, hwab⟩ := hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hab
    obtain ⟨p', t', hp', ht0', ht1', hk', hpt'⟩ := (ShotList.arcSet_iff M _ _ _).1 hwab))

macro "exact_c_7" : tactic => `(tactic| (
    exact ⟨c', k, ex, hk, q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2, exec_frameB ex (by decide)⟩))

macro "exact_c₂" : tactic => `(tactic| (
    exact ⟨c₂, _, e₁ ;; .ifLtN_false hf (e₂ ;; .ifLtN_false hs (.ifLtN_false hb
      (.skip w₂))), by omega, keep (by
        by_contra hcon
        exact hb (by rw [r30]; have := auto b47.2.2; omega)), f₂'⟩))

macro "exact_c₂_2" : tactic => `(tactic| (
    exact ⟨c₂, _, e₁ ;; .ifLtN_false hf (e₂ ;; .ifLtN_true hs (.ifLtN_false hb
      (.skip w₂))), by omega, keep (by
        by_contra hcon
        exact hb (by rw [r30]; have := auto b46.2.2; omega)), f₂'⟩))

macro "have_hσ_2" : tactic => `(tactic| (
    have hσ : σ = 1 ∨ σ = -1 := by grind))

macro "obtain_hpf" : tactic => `(tactic| (
    obtain ⟨hpf, hoF⟩ := hC.decomp hfF.1 hfF.2.1 hfF.2.2.1
    set d' := dOf W.n g pf with hd'def
    have hd' : d' < L := by
      have : d' < ((L : ℕ) : ℝ) := by linarith [hfF.2.1]
      exact_mod_cast this
    have hin1 := hin.1))

macro "rintro_c₅" : tactic => `(tactic| (
    rintro c₅ hI₅ - - hc5
    obtain ⟨v50, v51, v52⟩ := nbrRegsL_val c₄.nmem c₄.nreg
    have c5r : keeps c₅ c₄ [lX, lY, lR0, lR1, lR2] := by
      intro r h1 h2 h3 h4 h5; rw [hc5]; exact auto nbrRegsL_other))

macro "exact_c_8" : tactic => `(tactic| (
    exact ⟨c', _, by omega, .ifLtN_false h e, by grind, o⟩))

macro "have_e₁_3" : tactic => `(tactic| (
    have e₁ := Exec.constN (P := P) hw (R + 20) 1 hW
    set c₁ := { c with nreg := upd c.nreg (R + 20) 1 } with hc₁
    have r₁ : agreesOn r c₁ c, r ≠ R + 20 := by grind))

macro "have_hUR" : tactic => `(tactic| (
    have hUR : connectedComponentIn A u ≠ R := by
      intro h; exact huR (h ▸ mem_connectedComponentIn huA)
    obtain ⟨u', hu', heq⟩ := auto hother
    have hu'' : u ∈ connectedComponentIn A' u' := heq ▸ mem_connectedComponentIn huA
    rw [connectedComponentIn_eq hu''] at heq))

macro "obtain_c_4" : tactic => `(tactic| (
    obtain ⟨c', k, e, hk, h1, h3⟩ := auto fin 1))

macro "obtain_c_5" : tactic => `(tactic| (
    obtain ⟨c', k, ex, hk, hI, hfr, hq⟩ := h))

macro "obtain_k0" : tactic => `(tactic| (
    obtain ⟨k0, k1, k6, k4, k5, k2, k3⟩ := hK))

macro "set_A₀" : tactic => `(tactic| (
    set A₀ := c.nreg ALLOC with hA₀
    have hA : c.nreg 9999 = A₀ := rfl
    have hX : 1 ≤ K * (Nat.clog 2 K + 1) + 1 := by omega
    have hKX : K ≤ K * (Nat.clog 2 K + 1) := by grind))

macro "set_z_2" : tactic => `(tactic| (
    set z := o.eval M Q
    set σ := dirOf (c.nreg (R + 6))))

macro "unfold_eHole" : tactic => `(tactic| (
    unfold eHole
    rw [htt, hn, w12, w13, Nat.mod_eq_of_lt (by omega)]))

macro "apply_ext_getElem" : tactic => `(tactic| (
    apply List.ext_getElem (by simp)
    intro t h1 h2
    simp only [List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_range] at h1))

macro "filter_upwards_self_mem_nhdsWithin" : tactic => `(tactic| (
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hT] with s hs hsT))

macro "have_hL_2" : tactic => `(tactic| (
    have := hL.hSO; have := hL.hSF; have := hL.hFPAR; have := hL.hFSZ
    refine ⟨hCp.wSO, hCp.wSF, hCp.wFP, hCp.wPR, hCp.wSZ, fun x hx => ?_, fun x hx => ?_,
      fun g hg => ?_, fun g hg => ?_⟩))

macro "have_hex" : tactic => `(tactic| (
    have hex : ∃ j, xx < ukey M S X i_l (j + 1) := ⟨d - 1, by
      grind⟩
    classical
    set j := Nat.find hex
    have hj1 : xx < ukey M S X i_l (j + 1) := Nat.find_spec hex))

macro "have_hs₁B" : tactic => `(tactic| (
    have hs₁B' : rayPt v τ s₁ ∈ ball v r := by grind
    have hs₁U' : rayPt v τ s₁ ∈ U := by grind))

macro "have_hσ2" : tactic => `(tactic| (
    have hσ2 : σ * σ = 1 := by grind))

macro "have_t2" : tactic => `(tactic| (
    have t2 : ¬ c₂.nreg 50202 < c₂.nreg 50032 := by rw [q02, hE₂.r32]; omega
    by_cases hd0 : c₂.nreg 10502 < 1))

macro "rcases_h_2" : tactic => `(tactic| (
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega))

macro "refine_spec_seq_2" : tactic => `(tactic| (
    refine spec_seq ⟨c₁, k₁, e₁, ?_⟩))

macro "rintro_x_2" : tactic => `(tactic| (
    rintro x ⟨p, t, hp, ht0, ht1, ⟨j, hj, hc⟩, hno, rfl⟩
    simp only [sofJ, Set.mem_iUnion, Finset.mem_range]
    exact ⟨j, hj, mem_pcSet_leaves M Q holes_ok _ hp ht0 ht1 hc hno⟩))

macro "rw_hx" : tactic => `(tactic| (
    rw [← hx, hk] at hr
    simp only [ite_true] at hr
    refine ⟨d₆, _, .ifLtN_true hp e₆', by omega, by omega, r₆, fun a => ?_,
      by omega, by omega, rr₆, rm₆, o₆⟩))

macro "set_ps_2" : tactic => `(tactic| (
    set ps := levPieces M Q (c.nreg (R + 30 + ℓ) < c.nreg (R + 9)) q.1 q.2
      (c.nreg (R + 10 + 2 * ℓ)) (c.nreg (R + 11 + 2 * ℓ)) with hps))

macro "filter_upwards_Ioo_mem_nhdsGT" : tactic => `(tactic| (
    filter_upwards [Ioo_mem_nhdsGT hT] with s hs))

macro "have_e2" : tactic => `(tactic| (
    have e2 : (6 + J.right.model.W.n - 1) % J.right.model.W.n = 5 := by
      rw [hn₂, show 6 + (2 * J.right.m + 7) - 1 = 5 + (2 * J.right.m + 7) by omega,
        Nat.add_mod_right]
      exact auto Nat.mod_eq_of_lt))

macro "have_h1_3" : tactic => `(tactic| (
    have h1' : p < p' + 1 := by exact_mod_cast (show (p : ℝ) < p' + 1 by linarith)
    have h2' : p' < p + 1 := by exact_mod_cast (show (p' : ℝ) < p + 1 by linarith)))

macro "have_hM_2" : tactic => `(tactic| (
    have hM := hC.hM
    have hFs := hC.hF))

macro "obtain_r" : tactic => `(tactic| (
    obtain ⟨r, hr, -, hbefore⟩ := auto sub_sector (walkAx_of_goodModel hGM) hFam.2.1 hFam.1
    obtain ⟨⟨hS1, hHc, hoff⟩, hrayH⟩ := hbefore hcross
    obtain ⟨-, -, hak⟩ := WalkAx.arc_cuts ⟨c, hc⟩ harc))

macro "obtain_y_2" : tactic => `(tactic| (
    obtain ⟨y, a, b, h, rfl⟩ := hc
    obtain ⟨y', a', b', h', rfl⟩ := hc'
    rcases Chazelle.Chain.hchordIn_inter h h' hz hz' with ⟨rfl, rfl, rfl⟩ | ⟨h1 | h1, -⟩))

macro "rcases_x" : tactic => `(tactic| (
    rcases x with d | d | d))

macro "refine_spec_ifLtN_false_2" : tactic => `(tactic| (
    refine spec_ifLtN_false (by omega) ?_
    exec_block))

macro "refine_spec_ifLtN_true_3" : tactic => `(tactic| (
    refine spec_ifLtN_true (by grind) ?_
    exec_block))

macro "filter_upwards_Ioo_mem_nhdsGT_2" : tactic => `(tactic| (
    filter_upwards [Ioo_mem_nhdsGT (show 0 < r - l by linarith)] with s hs))

macro "have_C" : tactic => `(tactic| (
    have := C.dom_subset_box (hdom (T / 2) (by linarith) (by linarith))
    simpa [rayPt] using this.2))

macro "have_hhi" : tactic => `(tactic| (
    have := hhi hw
    unfold ShotList.hiSet at this
    simp only [Set.mem_iUnion] at this
    obtain ⟨j, -, hj⟩ := this))

macro "have_hE₁" : tactic => `(tactic| (
    have hE₁ := hE.keep e₁.wb_right
      (auto exec_frameB e₁ (B := fun r => r == 50120 || r == 50143)).2.2.1
      (fun r hr => r₁ r (ne_of_mem_of_not_mem hr (by decide)) (ne_of_mem_of_not_mem hr (by decide)))))

macro "have_hG2" : tactic => `(tactic| (
    have hG2 := hG.frame (fun r hr => auto hf2.1 r)))

macro "have_hKR" : tactic => `(tactic| (
    have hKR : K < R := by have := h.hR; omega))

macro "have_he" : tactic => `(tactic| (
    have he' : e = 2 * C.m + 6 := by omega))

macro "have_hn_3" : tactic => `(tactic| (
    have hn : 0 < P.n := by have := hd.2.1; omega))

macro "have_hn_4" : tactic => `(tactic| (
    have hn : C.P.n = P.n := by rw [hC]; exact shear_n _ _))

macro "have_holes_ok" : tactic => `(tactic| (
    have holes_ok : HolesOK (M.key Q) hl := by
      refine holesOK_of M Q (fun g hg => ?_)
      simp only [hhl, holeList, List.mem_map, List.mem_range] at hg
      obtain ⟨j, hj, rfl⟩ := hg
      grind [holeAt]))

macro "have_htopR" : tactic => `(tactic| (
    have htopR := C.top_snd_lt_radius
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := C.sidePt_box β t
    rcases C.sideWalk_pos_cases β hp ht with (hp5 | ⟨rfl, htp⟩) | ⟨i, hi, rfl, hit⟩))

macro "have_hy1" : tactic => `(tactic| (
    have hy1 : c₁.nreg gS < 6 → c₁.nreg gS ≠ 0 → c₁.nreg gS ≠ 2 → c₁.nreg gS ≠ 4 →
        |(C.model.pos P.sheared ⟨c₁.nreg gS, c₁.nreg gS1⟩).2| < C.radius := by
      rw [v1s, v1s1]; omega))

macro "have_k1_2" : tactic => `(tactic| (
    have k1 : c.nreg 240611 = 1 := hK.2.1))

macro "have_t1" : tactic => `(tactic| (
    have t1 : ¬ c₂.nreg 50201 < c₂.nreg 50081 := by rw [q01, hE₂.r81]; omega
    by_cases hh0 : hc < 1))

macro "obtain_A₀" : tactic => `(tactic| (
    obtain ⟨A₀, hA₀⟩ : ∃ x, c.nreg ALLOC = x := by grind))

macro "obtain_R" : tactic => `(tactic| (
    obtain ⟨R, hR, hcR, R₁, R₂, hne, hunion, hR₁, hR₂, heq⟩ := auto hF.regionsIn_insert))

macro "obtain_hA" : tactic => `(tactic| (
    obtain ⟨hA, hB⟩ := hr
    have h1 := hA.2.2.2.1
    obtain ⟨a, b, hab, hcab, hy, -⟩ := hM.ends _ hadm
    rw [show M.W.sidePt r.lp (M.param Q r.lpos) = M.pos Q r.lpos from rfl] at h1))

macro "obtain_v" : tactic => `(tactic| (
    obtain ⟨v, hv⟩ := Chazelle.Chain.regionsIn_nonempty hV))

macro "refine_2" : tactic => `(tactic| (
    refine harc.2.2.2.2.2.2 (p - 1) (1 - s) (by omega) (by linarith) (by linarith) ?_))

macro "refine_h1" : tactic => `(tactic| (
    refine ⟨by omega, by grind, fun h1 => ?_⟩))

macro "rintro_c_5" : tactic => `(tactic| (
    rintro c ⟨x, hx, rfl⟩))

macro "rw_mod_eq_of_lt_2" : tactic => `(tactic| (
    rw [Nat.mod_eq_of_lt h'] at h; omega))

macro "rw_a87" : tactic => `(tactic| (
    rw [a87, a88] at hx₂
    have hglog : g ≤ Nat.log 2 L + 1 := by
      rcases ag1 with h | h
      · omega
      · rcases Nat.eq_zero_or_pos L with hL | hL
        · grind
        · have := Nat.le_log_of_pow_le (by norm_num) h; omega))

macro "rwa_n" : tactic => `(tactic| (
    rwa [show P.sheared.n = P.n from shear_n _ _] at this))

macro "set_T" : tactic => `(tactic| (
    set T := {c | c ∈ F ∧ TouchesIn M.D c U} with hT))

macro "set_a_2" : tactic => `(tactic| (
    set a := M.W.vtx ((p + M.W.n - 1) % M.W.n) with ha))

macro "set_s_3" : tactic => `(tactic| (
    set s := min (r / 2) (T / 2) with hsdef
    have hs : 0 < s := by grind
    have hsr : s ≤ r / 2 := min_le_left _ _
    have hsT : s ≤ T / 2 := min_le_right _ _))

macro "show_sideWalk" : tactic => `(tactic| (
    show (C.sideWalk C.sideBeta).vtx (i + 6) = _))

macro "unfold_shoot" : tactic => `(tactic| (
    unfold Chain.shoot
    rw [← hT, rayPt_back]
    have hT' : T ≠ 0 := hT0.ne'
    rw [show rayPt a σ (T - s) = lerp a (rayPt a σ T) ((T - s) / T) by
        grind]))

macro "have_e₃_2" : tactic => `(tactic| (
    have e₃ := Exec.subN (P := P) e₂.wb_right 50089 50058 50059
    set c₃ := { c₂ with nreg := upd c₂.nreg 50089 (c₂.nreg 50058 - c₂.nreg 50059) }
      with hc₃
    have t89 : c₃.nreg 50089 = 2 * m - S := by
      grind))

macro "have_hj0" : tactic => `(tactic| (
    have hj0 : ukey M S X i_l j ≤ xx := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · grind
      · have := Nat.find_min hex (show j - 1 < j by omega)
        push Not at this
        rwa [Nat.sub_add_cancel h0] at this))

macro "have_hsa" : tactic => `(tactic| (
    have hsa := (side_arc hC.hM hC.hF hh hPa hZa hne hρ hG hS hori hp₀ ht₀ hfG₀).1 rfl
    obtain ⟨kP0⟩ := Corr.key_mem hPa.1 hPa.2.1 hPa.2.2.1
    obtain ⟨kZ0⟩ := Corr.key_mem hZa.1 hZa.2.1 hZa.2.2.1
    obtain ⟨kx0⟩ := Corr.key_mem hp₀ ht₀.1.le ht₀.2))

macro "obtain_c₄_3" : tactic => `(tactic| (
    obtain ⟨c₄, k₄, hk₄, e₄, w9, w10, w11, w12, w13, wtop, o₄⟩ := vtxH_exec (P := P)
      e₃.wb_right r97 r98 r100 r101 r96 r90 r103 r102 (by omega) r23 hSle hj hWm))

macro "refine_i" : tactic => `(tactic| (
    refine ⟨?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun j hj => ?_, fun r hr => ?_, fun j hj => ?_,
      fun k hk => ?_, fun r hr => ?_⟩))

macro "refine_c" : tactic => `(tactic| (
    refine ⟨c', k1 + k, e1 ;; e, by omega, hw',
      hf1.trans (hf'.mono (by grind) (by omega)),
      fun j hj x hx => by rw [htab j hj x hx, hm1]⟩))

macro "have_g" : tactic => `(tactic| (
    have g := hf'.1
    refine ⟨e', k, ex, ⟨ex.wb_right, h1', by grind, by grind,
      by grind, by grind, hf.trans hf', fun a => ?_⟩,
      by omega⟩
    rw [hm', Machine.upd_apply]))

macro "have_g9_2" : tactic => `(tactic| (
    have g9 : c.nreg 150009 = γ := by grind
    rw [h9, g9] at hlt
    have htc : t < T := by rw [← hT]; exact (Nat.lt_clog_iff_pow_lt (by norm_num)).2 hlt
    have hmul := by omega))

macro "have_nb" : tactic => `(tactic| (
    have nb : ∀ j, j < 10000 → bandOf (sw j) ∉ oracleBands := fun j hj => nob_sw hj))

macro "intro_r" : tactic => `(tactic| (
    intro r hr; simp only [holeL, chainHL, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr ⊢; omega))

macro "obtain_h_2" : tactic => `(tactic| (
    obtain ⟨h', rfl⟩ : ∃ h', hc = h' + 1 := ⟨hc - 1, by omega⟩))

macro "obtain_hl_2" : tactic => `(tactic| (
    obtain ⟨hl, hlax, hSR, hAR, h5, h6, h7, h8⟩ := h
    refine ⟨by omega, hlax, fun i hi => ?_, fun i hi => ?_, h5, h6, h7, h8⟩))

macro "obtain_htab" : tactic => `(tactic| (
    obtain ⟨htab, hbig, hTB⟩ := E.tab hI
    obtain ⟨b7⟩ := NFLoc.nfWithin_bounds hNT hNF (arcs_pos E.hP hNF)
    obtain ⟨-, -, b3, -⟩ := Restore.nf_bounds hNT
    have hAW : c.nreg ALLOC ≤ W := hI.hw.1 _))

macro "obtain_i_4" : tactic => `(tactic| (
    obtain ⟨i, rfl⟩ : ∃ i, w = i + 6 := ⟨w - 6, by omega⟩))

macro "obtain_u_2" : tactic => `(tactic| (
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩))

macro "obtain_z_3" : tactic => `(tactic| (
    obtain ⟨z, rest', rfl⟩ : ∃ z rest', rest = z :: rest' := by
      cases rest with
      | nil => simp only [Chain] at hchain; omega
      | cons z rest' => grind
    obtain ⟨he⟩ := hchain))

macro "rintro_p_2" : tactic => `(tactic| (
    rintro p ⟨h1, h2, h3, h4⟩
    have hlo := (abs_le.1 (hS.inbox sL h.hL _ (lo_mem_seg sL)).2).1
    have hhi := (abs_le.1 (hS.inbox sL h.hL _ (hi_mem_seg sL)).2).2))

macro "rw_hS" : tactic => `(tactic| (
    rw [hS, ← hNlen, ← i1] at hsp₁
    rw [hS, ← hNlen, ← i2] at hsp₂))

macro "unfold_marksF" : tactic => `(tactic| (
    unfold marksF
    rw [markStep_other hup (by rw [hSF.att, hSF.vert]; omega) hx,
      markStep_other hup (by rw [hSF.opp, hSF.vert]; omega) hx,
      markStep_other hup (by rw [hSF.vert]; omega) hx]))

macro "exec_block_r17" : tactic => `(tactic| (
    exec_block
    all_goals first
      | (config_simp; rw [hS.r17]; omega)
      | (config_simp; rw [hS.r17, h50]; omega)
      | (config_simp; rw [hS.r11]; omega)
      | (config_simp; omega)
      | skip))

macro "grind_rpos" : tactic => `(tactic| (
    grind [CRec.rpos, recOf, CRec.lpos, CRec.Attached]))

macro "have_hA₁_2" : tactic => `(tactic| (
    have hA₁ : c₁.nreg ALLOC = c.nreg ALLOC := f₁ _ (by decide) (by decide)
    have r0 := rk 0 (by norm_num)
    have r1 := rk 1 (by norm_num)
    have r2 := rk 2 (by norm_num)))

macro "have_hGM₂" : tactic => `(tactic| (
    have hGM₂ : J.right.model.GoodModel := Or.inl ⟨J.right, hP, rfl⟩
    obtain ⟨hL1, -, hL2, -, hlt⟩ := caseG_consts J hδ
    have hτ' := tpos_lt J.right 0
    have hd : J.rL1 < J.rL1 + J.rL2 := by omega))

macro "have_hK₅" : tactic => `(tactic| (
    have hK₅ := E.hK.fix hI₅
    have hb6 := hb1 _ hj1
    refine (IRS.block faceRead hI₅ (auto faceRead_ok _ _ hK₅.2.1 _
      (by rw [c5SB, c5J, c5AB, hm5]; omega))).mono le_rfl ?_
    rintro c₆ hc6))

macro "have_hQn_2" : tactic => `(tactic| (
    have hQn : E.P.sheared.n = E.P.n := shear_n _ _))

macro "have_hbp" : tactic => `(tactic| (
    have hbp : b ≤ p + 1 := by
      by_contra h
      have hk : p + 1 < W.n := by
        have : ((p + 1 : ℕ) : ℝ) < W.n := by grind
        exact_mod_cast this
      grind [sideInArc]))

macro "have_hn_5" : tactic => `(tactic| (
    have hn : 0 < n := by omega
    have hn' : 0 < n' := by omega
    have hgR : (g : ℝ) < n := by exact_mod_cast hg
    have hg'R : (g' : ℝ) < n' := by exact_mod_cast hg'))

macro "have_hpn" : tactic => `(tactic| (
    have hpn : (p : ℝ) + 1 ≤ M.W.n := by exact_mod_cast hp))

macro "have_hz" : tactic => `(tactic| (
    have hz' : z < S.cnt + 2 := hz))

macro "have_hε0_3" : tactic => `(tactic| (
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)))

macro "have_k5" : tactic => `(tactic| (
    have k5 : c.nreg 81015 = 5 := by rw [auto hI.hin, hE.k5]))

macro "obtain_d21" : tactic => `(tactic| (
    obtain ⟨-, -, -, -, -, -, -, -, d21, w21, -, -, -, -, -, -, -, -, -, d31, w31⟩ := hA.hst))

macro "obtain_H" : tactic => `(tactic| (
    obtain ⟨H, C', hC, hM', hwf⟩ := hI.chain hE hM))

macro "obtain_S" : tactic => `(tactic| (
    obtain ⟨S, hS, hpS⟩ := hp
    obtain ⟨i, σ, hi, -, -, rfl⟩ := hS
    refine ⟨i, hi, ?_⟩
    obtain ⟨t, -, -, rfl⟩ := hpS))

macro "obtain_g" : tactic => `(tactic| (
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hp := Nat.two_pow_pos g'
    have hA := env.aW
    obtain ⟨hp1, hp2⟩ := env.pow g' (by omega)))

macro "obtain_r_2" : tactic => `(tactic| (
    obtain ⟨r, hr, hsf⟩ := sector_free hM hF hfin hp le_rfl one_pos))

macro "obtain_r30" : tactic => `(tactic| (
    obtain ⟨r30, r31, r32, r33, r34, r35⟩ := hR))

macro "obtain_z_4" : tactic => `(tactic| (
    obtain ⟨z, -, rfl⟩ := hC))

macro "rcases_h_3" : tactic => `(tactic| (
    rcases h with h | h | h | h))

macro "refine_spec_name" : tactic => `(tactic| (
    refine spec_name fun c₁ hc₁ => ?_
    have hw₁ : WordsBounded W c₁ := by grind))

macro "refine_1" : tactic => `(tactic| (
    refine ⟨best₂.1, fun hf => ?_, fun hf => noHit_union (best₂.2.2 hf) (hnoh hne)⟩
    obtain ⟨t, ht, rest⟩ := best₂.2.1 hf
    exact ⟨t, firstHit_union_left ht (hnoh hne), rest⟩))

macro "rw_hpp" : tactic => `(tactic| (
    rw [← hpp, ← htt] at hA'
    obtain ⟨d, hd, -, hcD, hcmem⟩ := attached_opposite hM (hF hcF) hA' hτ (havoid c hcF)
    obtain ⟨r₃, hr₃, hcl⟩ := hA'.2.2.2.2))

macro "set_z_3" : tactic => `(tactic| (
    set z' : Point := (z.1, z.2 + η)
    have hz'R : z' ∈ R := hball (by
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [z', Real.dist_eq, sub_self, abs_zero, add_sub_cancel_left, abs_of_pos hη0]
      grind)))

macro "simp_disch_3" : tactic => `(tactic| (
    simp (disch := omega) only [Machine.upd_same, Machine.upd_other, hA', ALLOC]))

macro "apply_τ" : tactic => `(tactic| (
    apply (fun τ hτ => (isPreconnected_halfDisk _ _ _).subset_connectedComponentIn (hpt τ hτ) (hhalf τ)) (-1) (Or.inr rfl)
    have := vert_mem_halfDisk (Or.inr rfl) hε0 hε2 (w := z₀)))

macro "have_b34" : tactic => `(tactic| (
    have b34 : c₁.nreg 170034 = sh₀ := by grind
    have b35 : c₁.nreg 170035 = ee := by grind
    have b36 : c₁.nreg 170036 = eh := by grind
    have hτ : tau P.sheared u L h1 h2 < 2 * L := tau_lt))

macro "have_h1_4" : tactic => `(tactic| (
    have h1 : (1 : ℝ) ≤ J.rL1 := by exact_mod_cast (by omega)
    have h2 : ((J.rL1 : ℕ)) + 1 ≤ ((J.rL1 + J.rL2 : ℕ) : ℝ) := by exact_mod_cast hd))

macro "have_hF_2" : tactic => `(tactic| (
    have hF := hM.sys F (insert_subset he hS) (hfin.insert e)
    have hSF : S ⊆ F := subset_insert e S
    have heF : e ∈ F := mem_insert e S
    obtain ⟨R₁, R₂, hs⟩ := auto Merge.exists_split))

macro "have_hHU_2" : tactic => `(tactic| (
    have hHU := subset_region hU hHc hHfree hs₁H hs₁U
    have hf : M.Faces p t U := by
      filter_upwards [hM.eventually_offset_left hp ht' hr] with δ hδ
      exact hHU ⟨hδ.1, by simpa using (sideLeft_edge hne ht' _).1 hδ.2⟩))

macro "have_hkc_le" : tactic => `(tactic| (
    have hkc_le := tK_le C.sideBeta C.one_le p (T := C.topIdx)))

macro "have_hl0" : tactic => `(tactic| (
    have hl0 := harcV.1
    have hln := harcV.2.1
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < min 1 (M.W.n - l) from
      lt_min one_pos (by linarith))] with s hs hs'
    have hs0 : 0 < s := hs))

macro "have_hm2" : tactic => `(tactic| (
    have hm2 : ∀ x, ¬ (S.bDF ≤ x ∧ x < S.bDF + S.μ) → ¬ (S.bTMP + lo ≤ x ∧ x < S.bTMP + hi) →
        m2 x = m x := by
      grind [copyF]))

macro "have_hpt" : tactic => `(tactic| (
    have hpt' : C.model.W.sidePt p t = z := hpt
    have hl' : sideLeft C.model.W p t (rayPt z σ T) := hl
    refine ⟨p, t, hp, ht0, ht1, hpt', ?_⟩
    rw [neg_neg]))

macro "have_hy12" : tactic => `(tactic| (
    have hy12 : D.y₁ ≤ D.y₂ := (D.isTrap.bot_lt.trans D.isTrap.lt_top).le))

macro "intro_cc" : tactic => `(tactic| (
    intro cc ⟨hwc, hin, c30, c31, c32, c33, c37, hjK, hptr, hmem, hAl, hrm, hctx, hoc, hbest⟩ hlt
    set j := cc.nreg (R + 28) with hj))

macro "intro_i" : tactic => `(tactic| (
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases (show i < ps.length ∨ i = ps.length by omega) with hlt | rfl
    · rw [List.getElem_append_left hlt]
      obtain ⟨a0⟩ := hold i hlt
      grind
    grind))

macro "intro_w" : tactic => `(tactic| (
    intro w hw hk
    have : (w.edge : ℝ) < C.model.W.n := by
      have := hw.1
      unfold Model.key at hk
      linarith))

macro "obtain_z_5" : tactic => `(tactic| (
    obtain ⟨-, z, hz, hz'⟩ := hsub ⟨hf', Bp, hB.2.2.2.1, hori'⟩
    obtain ⟨hseg', -⟩ := hM.attach_seg (hFs hf') hA' hB (Ne.symm hBne)
    rw [hseg'] at hz))

macro "obtain_a_2" : tactic => `(tactic| (
    obtain ⟨a, b, -, hcab, -, hopen, -⟩ := hM.ends c (hF hc)))

macro "obtain_hFam" : tactic => `(tactic| (
    obtain ⟨hFam, -, -, reg, -, -, harcs, -, -, -, hpp⟩ := hNF
    obtain ⟨hcs, hce, -⟩ := WalkAx.arc_cuts hne ((harcs.1 j hj).2)))

macro "rcases_hr" : tactic => `(tactic| (
    rcases hr with rfl | rfl | rfl | rfl | rfl))

macro "refine_rfl" : tactic => `(tactic| (
    refine ⟨rfl, ?_, fun r hr => ?_⟩))

macro "rintro_c₂" : tactic => `(tactic| (
    rintro c₂ hI₂ - - ⟨v2, o2, m2⟩))

macro "set_k_2" : tactic => `(tactic| (
    set k := m (Hh + 1 + 3 * i) with hk
    set a := m (Hh + 2 + 3 * i) with hak
    set b := m (Hh + 3 + 3 * i) with hbk))

macro "simp_or_eq_true" : tactic => `(tactic| (
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hr
    rcases hr with ((h | h) | h) | h))

macro "subst_hHH" : tactic => `(tactic| (
    subst hHH
    refine ⟨hl, hHW, by omega, ?_⟩
    have e1 : C'.s = C.s := by rwd [← hC'.2.2.1, ← hC.2.2.1, hc]
    have e2 : C'.P = C.P := by rw [hC'.2.1, hC.2.1]))

macro "apply_eq_iff_not_separates" : tactic => `(tactic| (
    apply ((hC.hM.eq_iff_not_separates hC.hF hC.hfin hG hG hpx (Nat.mod_lt _ hn) htx ht hcx
        hc hfx hf).1 rfl e he)
    refine ⟨pa, pb, ta, tb, hA, hB, hAB, ?_⟩))

macro "have_hL_3" : tactic => `(tactic| (
    have hL'len : L'.length = n := by grind [SortL.seg]
    have hmemL : ∀ t, t < n → L'.getD t 0 < n := fun t ht => by
      have : L'.getD t 0 ∈ L' := by grind
      grind))

macro "obtain_d20" : tactic => `(tactic| (
    obtain ⟨-, -, -, -, -, -, d20, w20, -, -, -, -, -, -, -, -, -, d30, w30, -⟩ := hA.hst))

macro "obtain_H₀" : tactic => `(tactic| (
    obtain ⟨H₀, C₀, -, -, -, -, hM₀⟩ := hOk
    obtain ⟨h0, H, C, hD, hMC⟩ := modelDesc_chain hMD hM₀
    subst hMC
    obtain ⟨hMD6, hwf6⟩ := hMDWF))

macro "obtain_u_3" : tactic => `(tactic| (
    obtain ⟨u, hu, hlV⟩ := L.gap V hg
    have hu2 : u < 2 := by have := L.gapN; omega
    refine Or.inl (Or.inr ⟨u, by omega, ?_⟩)
    rw [egR u hu2]))

macro "refine_c₂" : tactic => `(tactic| (
    refine ⟨c₂, _, by omega, e₁ ;; .ifLtN_true (by grind) e₂,
      ?_, (o₁.trans o₂).mono (by simp)⟩
    rwd [v₂, g, g, h102, h104, Nat.mod_eq_of_lt]))

macro "replace_hX" : tactic => `(tactic| (
    replace hX : Robust A₀ m₀ (fun m' => GradeRaw O P m' h A₀) := hX
    replace hcap : γ ≤ 2 ^ (m₀ h - 1) := hcap
    replace hMDWF : ModelDescWF P A₀ m₀ MD := hMDWF))

macro "rintro_c₁_2" : tactic => `(tactic| (
    rintro c₁ hI₁ hA₁ hA₁' ⟨q1E, q1H, q1, hA₁'', qm1⟩
    rw [hxw] at q1H
    set h₁ := nhgt C.model P.sheared x with hh₁
    obtain ⟨hpp₁, hpar₁, hpos₁, hnorm₁⟩ := nhgt_facts hpp))

macro "rw_hn₂" : tactic => `(tactic| (
    rw [hn₂, show 2 * J.right.m + 6 + (2 * J.right.m + 7) - 1 = (2 * J.right.m + 5) +
      (2 * J.right.m + 7) by omega, Nat.add_mod_right]
    exact auto Nat.mod_eq_of_lt))

macro "apply_hr" : tactic => `(tactic| (
    apply hr
    rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      (try (subst h; decide))
    grind))

macro "by_contra_ht0" : tactic => `(tactic| (
    by_contra ht0
    have ht0' : t ∈ Ioo 0 1 := ⟨by grind, ht1⟩
    have h1 := (sideLeft_edge hne ht0' _).1 (hsec 1 one_pos)
    have h2 := (sideLeft_edge hne ht0' _).1 hx₂))

macro "exact_symPtIn_copy" : tactic => `(tactic| (
    exact symPtIn_copy hin (h3 (dst, 50046) (by simp)) (h3 (dst + 1, 50047) (by simp))
      (h3 (dst + 2, 50048) (by simp))))

macro "exact_c_9" : tactic => `(tactic| (
    exact ⟨c', k + 1, .ifLtN_true ht ex, by omega, hI, auto hrf.mono, hq⟩))

macro "exact_c_10" : tactic => `(tactic| (
    exact ⟨c', k + 2, .ifLtN_false ht ex, by omega, hI, auto hrf.mono, hq⟩))

macro "exact_c_11" : tactic => `(tactic| (
    exact ⟨c, 2, auto .whileLtN_false _ hI.wb, by omega, by omega, hI, by omega⟩))

macro "filter_upwards_Ioo_mem_nhdsGT_3" : tactic => `(tactic| (
    filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 by norm_num)] with s hs))

macro "filter_upwards_self_mem_nhdsWithin_2" : tactic => `(tactic| (
    filter_upwards [self_mem_nhdsWithin] with ε hε
    grind))

macro "have_hB0" : tactic => `(tactic| (
    have hB0 : b - v ≠ 0 := sub_ne_zero.2 hbv
    have hA0 : a - v ≠ 0 := sub_ne_zero.2 hav))

macro "have_hGR" : tactic => `(tactic| (
    have hGR : ∀ {c1 : Config} {Am : ℕ → Prop}, PFr StBRG Am c c1 → GR g c1 := fun hf =>
      hG.frame (fun r hr => hf.1 r (by grind))))

macro "have_hm_2" : tactic => `(tactic| (
    have hm := Y.hm
    have h3 := Y.three))

macro "have_hsa_2" : tactic => `(tactic| (
    have hsa := (side_arc hC.hM hC.hF hh hPa hZa hne hρ hG hS hori hp₀ ht₀ hfG₀).2 rfl
    obtain ⟨kP0, kP1⟩ := Corr.key_mem hPa.1 hPa.2.1 hPa.2.2.1
    obtain ⟨kZ0, kZ1⟩ := Corr.key_mem hZa.1 hZa.2.1 hZa.2.2.1))

macro "intro_h_2" : tactic => `(tactic| (
    intro h
    have := congrArg Prod.fst h
    simp only [rayPt_fst] at this
    rcases hτ with rfl | rfl <;> linarith))

macro "obtain_hEb" : tactic => `(tactic| (
    obtain ⟨-, -, hEb, -⟩ := hwf.2 H C hC))

macro "obtain_a0_2" : tactic => `(tactic| (
    obtain ⟨a0, a1⟩ := Corr.key_mem hA.1 hA.2.1 hA.2.2.1
    obtain ⟨b0, b1⟩ := Corr.key_mem hB.1 hB.2.1 hB.2.2.1))

macro "obtain_c_6" : tactic => `(tactic| (
    obtain ⟨c', k, ex, hk, hpost, hfr⟩ := hs P W c hI.hw hpre hroom))

macro "obtain_c₄_4" : tactic => `(tactic| (
    obtain ⟨c₄, k₄, hk₄, e₄, w9, w10, w11, w12, w13, o₄⟩ := edgeH_exec (P := P)
      e₃.wb_right r100 v106 r102 r103 r23 r05 hj hSle (by omega) hWm))

macro "rcases_hM" : tactic => `(tactic| (
    rcases hM with ⟨h0, H, C, hC, rfl⟩ | ⟨h1, hbit, rfl⟩))

macro "rcases_1" : tactic => `(tactic| (
    rcases harc.2.2.2.2.1 with ⟨⟨c, hc, -⟩, -⟩ | ⟨-, h1⟩
    all_goals grind))

macro "rcases_lt_or_eq" : tactic => `(tactic| (
    rcases hqa.lt_or_eq with h1 | h1
    · rcases hqb.lt_or_eq with h2 | h2
      · exact absurd (by rw [show q = (q.1, y) from Prod.ext rfl hq2]; exact hH.open_mem q.1 h1 h2)
          hqd
      grind
    grind))

macro "rcases_hτ" : tactic => `(tactic| (
    rcases hτ with rfl | rfl
    all_goals grind))

macro "refine_inr" : tactic => `(tactic| (
    refine Or.inr (Or.inr ⟨h0.trans k, hx, s, ?_, hl, he⟩)
    exact auto NFLoc.symPtIn_copy))

macro "refine_spec_ifLtN_false_3" : tactic => `(tactic| (
    refine spec_ifLtN_false (by omega) (spec_instr (Exec.copyN e₄.wb_right _ _)
      fun _ => ⟨by omega, ?_, fun r hr => by simp [hr]⟩)
    config_simp; rw [j4, ite_eq_right hc]))

macro "refine_spec_ifLtN_true_4" : tactic => `(tactic| (
    refine spec_ifLtN_true (by omega) (spec_instr (auto Exec.constN)
      fun _ => ⟨by omega, ?_⟩)))

macro "refine_q_2" : tactic => `(tactic| (
    refine ⟨by omega, fun q hq => ?_, ?_, ?_⟩))

macro "refine_d" : tactic => `(tactic| (
    refine ⟨d', k, e, by grind, ?_, ?_⟩))

macro "rw_c1" : tactic => `(tactic| (
    rw [c1', c2', hhl, hm1] at hlo
    rw [c1', c2', hm1] at hhi))

macro "rw_counted_iff_box" : tactic => `(tactic| (
    rw [counted_iff_box _ (auto Nat.mod_lt)] at hc
    rw [counted_iff_box _ (auto Nat.mod_lt)]
    rw [mod_succ_mod] at hc ⊢
    rw [hA d hd.le, hA (d + 1) hd] at hc))

macro "rw_e₁_3" : tactic => `(tactic| (
    rw [e₁]; simp [regB, regI, upd, hq]))

macro "rw_hd" : tactic => `(tactic| (
    rw [hd']; simp [regB, regI, upd, hr]))

macro "rw_ite_eq_right_2" : tactic => `(tactic| (
    rw [ite_eq_right (by norm_num : ¬ (0 = 1))]))

macro "rwd_r₂" : tactic => `(tactic| (
    rwd [r₂, n₁]; config_simp))

macro "set_S₂" : tactic => `(tactic| (
    set S₂ := N₂.F J.right.model P.sheared with hS₂d))

macro "set_W_2" : tactic => `(tactic| (
    set W := J.whole.model.W with hWdef
    set g := 6 + J.whole.tpos J.m₁ with hgdef))

macro "set_n_2" : tactic => `(tactic| (
    set n := M.W.n with hndef
    set a := M.key Q s with hadef
    set b := M.key Q e with hbdef))

macro "set_p" : tactic => `(tactic| (
    set p := ⌊a⌋₊ with hpdef
    have hp : p ≤ a := Nat.floor_le ha0
    have hp1 : a < p + 1 := Nat.lt_floor_add_one a
    have hpn : p < W.n := by
      exact_mod_cast (lt_of_le_of_lt hp han)))

macro "set_w" : tactic => `(tactic| (
    set w := M.W.sidePt p t with hw))

macro "simp_mem_cons_2" : tactic => `(tactic| (
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v₁))

macro "simp_rd_3" : tactic => `(tactic| (
    simp only [rd, bandReg, bDownDrv, Nat.reduceMul, Nat.reduceAdd] at hD6 hDa hK hLb hLa hEb hEa hNW))

macro "apply_τ_2" : tactic => `(tactic| (
    apply (fun τ hτ => (isPreconnected_halfDisk _ _ _).subset_connectedComponentIn (hpt τ hτ) (hhalf τ)) 1 (Or.inl rfl)
    have := vert_mem_halfDisk (Or.inl rfl) hε0 hε2 (w := z₀)))

macro "have_I₁" : tactic => `(tactic| (
    have I₁ : TopI P W O s x y G c₁ := (by grind [TopI.keep])
    have e50 : c₁.nreg 170050 = c.nreg 170050 := by grind
    have e51 : c₁.nreg 170051 = c.nreg 170051 := by grind))

macro "have_hA" : tactic => `(tactic| (
    have hA := agree_N hT hsl hsl'
    rwd [ite_eq_right, ite_eq_right (show ¬ s < ℓ by omega),
      ite_eq_right (show ¬ s < ℓ by omega), ite_eq_left hsl', ite_eq_left hsl', ite_eq_left hsl']))

macro "have_hL_4" : tactic => `(tactic| (
    have hL : L.length = ({j | j ∈ L}).ncard := by
      rw [show ({j | j ∈ L}) = ↑L.toFinset by ext; simp, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup hnd]))

macro "have_hk3" : tactic => `(tactic| (
    have hk3' : k₃ ≤ (K + 42) * (Nat.log 2 L + 1) + 2 :=
      le_trans hk₃ (by rw [a82]; have := Nat.mul_le_mul_left (K + 42) hglog; omega)))

macro "have_htop" : tactic => `(tactic| (
    have htop := C.top_snd_lt_radius
    have htop2 := (abs_lt.1 C.top_mem_box.2).1
    refine ⟨?_, ?_, ?_, Or.inr (by simp [sideL]), Or.inr (by simp [sideR]), ?_, ?_⟩))

macro "have_k3" : tactic => `(tactic| (
    have k3 : agreesOn r c₃ c₂, ¬ (rL R ℓ + 10 ≤ r ∧ r < rL R ℓ + 14) :=
      fun r hr => f₃.1 r (by simp [copy2List]; omega)))

macro "have_nw" : tactic => `(tactic| (
    have nw : ∀ i, (i < 20 ∨ (28 ≤ i ∧ i < 44)) → ¬ WrLev R 0 (R + i) := fun i hi => by
      unfold WrLev rL; omega))

macro "obtain_c₁_6" : tactic => `(tactic| (
    obtain ⟨c₁, e₁, v₁, o₁⟩ := out_instr (P := P) (Exec.subN hw dst jr sr)
    refine ⟨c₁, _, by omega, .ifLtN_false h e₁, ?_, o₁⟩
    grind))

macro "refine_seq_2" : tactic => `(tactic| (
    refine RS.seq (RS.const hI₁ (by grind) (by omega))
      fun c₂ hI₂ hA₂ h₂ => ?_
    refine RS.seq (RS.const hI₂ (by grind) (by omega))
      fun c₃ hI₃ hA₃ h₃ => ?_))

macro "set_A" : tactic => `(tactic| (
    set A := N.arcs.length with hAdef
    set AB := c.nmem (B + 4) with hABdef
    set SB := c.nmem (B + 6) with hSBdef
    set x : WPos := ⟨c.nreg 50002, c.nreg 50003⟩ with hxdef))

macro "set_Bp" : tactic => `(tactic| (
    set Bp := W.sidePt pb tb with hBpdef
    obtain ⟨-, hyf', -⟩ := hM.attach_seg (hFs hf') hA' hB (Ne.symm hBne)
    have hopp := auto tie_opposite hM hFs hf hf' hne hfF hA' hfA.2.2.2.1 hB.2.2.2.1))

macro "exact_c_12" : tactic => `(tactic| (
    exact ⟨c', k1 + k, e1 ;; e, by omega, hw', hf', hm'⟩))

macro "filter_upwards_self_mem_nhdsWithin_3" : tactic => `(tactic| (
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < r - l by linarith)]
      with ε hε hε'
    grind))

macro "filter_upwards_self_mem_nhdsWithin_4" : tactic => `(tactic| (
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hr] with s hs hsr))

macro "have_hA_2" : tactic => `(tactic| (
    have hA := hw.1 ALLOC
    have hal := hS.alloc))

macro "have_hU_2" : tactic => `(tactic| (
    have hU := g.U_ge; have hE := g.END_eq))

macro "have_hWn_2" : tactic => `(tactic| (
    have hWn : P.n + 3 ≤ W := by grind))

macro "have_hi_2" : tactic => `(tactic| (
    have hi : c / 2 < L.length := by omega))

macro "have_hn_6" : tactic => `(tactic| (
    have hn := cm_n J.whole
    have hτ := tpos_lt J.whole J.m₁))

macro "have_hp" : tactic => `(tactic| (
    have hp := Nat.two_pow_pos g
    have hgL : 2 ^ g ≤ L := by omega
    have hgt : g ≤ tg := pow_le_of_le hgL hLtg
    have hgl : g ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by norm_num) hgL))

macro "have_hs0" : tactic => `(tactic| (
    have hs0 : 0 < s := by grind))

macro "have_hsub" : tactic => `(tactic| (
    have hsub : ∀ Q ∈ regionsIn M.D F, Q ⊆ M.D \ e := fun Q hQ z hz =>
      ⟨(regionsIn_subset hQ hz).1, fun hze => auto (regionsIn_subset hQ hz).2⟩))

macro "have_h₁" : tactic => `(tactic| (
    have h₁ : ZEnv P W lo C N V c₁ := h.stable (by grind)
      (by grind)))

macro "have_mem" : tactic => `(tactic| (
    have mem := b₁
    simp only [cmpList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at mem
    obtain ⟨bab, bax, bxa, bay, byb, bxb, bxy, byx⟩ := mem))

macro "obtain_V" : tactic => `(tactic| (
    obtain ⟨-, V', l, r, -, hV', -, -, harcV, -⟩ := auto hM.attach_face
    obtain ⟨-, -, hlk⟩ := WalkAx.arc_cuts ⟨c, hc⟩ harcV))

macro "obtain_c_7" : tactic => `(tactic| (
    obtain ⟨c', e, v, o⟩ := out_instr (P := P) (Exec.copyN hw dst a)
    exact ⟨c', _, by omega, .ifLtN_true h e, by grind, o⟩))

macro "obtain_c₂_5" : tactic => `(tactic| (
    obtain ⟨c₂, k₂, e₂, hk₂, b33, b34, b35, b36, b37, Fs⟩ := setOne_exec (P := P) c₁ e₁.wb_right
    have hlog := log_le_clog_succ hL1 (hwL ▸ hwt)))

macro "obtain_hbmem" : tactic => `(tactic| (
    obtain ⟨hbmem, hbmax⟩ := D.isTrap.botVtx_spec hP D.free
    change D.bot ∈ P.sideVtxSet D.i D.j D.y₁ at hbmem
    change ∀ k ∈ P.sideVtxSet D.i D.j D.y₁, (P.vtx k).1 ≤ (P.vtx D.bot).1 at hbmax))

macro "obtain_u_4" : tactic => `(tactic| (
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h))

macro "refine_seq_3" : tactic => `(tactic| (
    refine RS.seq (RS.const hI (by grind) (by omega))
      fun c₁ hI₁ hA₁ h₁ => ?_))

macro "refine_c₁" : tactic => `(tactic| (
    refine ⟨c₁, _, e₁ ;; .ifLtN_false g (.skip w₁), by omega, ?_, F01.mono le_rfl
      (by grind) (by omega)⟩
    simp only [List.flatMap_nil, pcSet_nil, Set.union_empty]
    omega))

macro "rw_hwm" : tactic => `(tactic| (
    rw [hwm] at hτlt
    have hrel := tpos_rel J
    rw [hwm] at hrel
    rcases cover_arith h1 h2 hτlt hrel (show i < 2 * (J.m₁ + J.m₂) by omega) with hin | hin))

macro "rw_upd_other" : tactic => `(tactic| (
    rw [upd_other _ _ _ (by grind)]))

macro "set_C" : tactic => `(tactic| (
    set C := ch P.sheared u L h1 h2 with hCd))

macro "set_C₂" : tactic => `(tactic| (
    set C₂ := {y | ∃ v, IsVert S v ∧ v.2 = y ∧ q.2 < y ∧ xAt sL y ≤ v.1 ∧ v.1 ≤ xAt sR y} ∪
      {sL.2.2, sR.2.2} with hC₂))

macro "simp_mem_cons_3" : tactic => `(tactic| (
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi))

macro "simp_mem_cons_4" : tactic => `(tactic| (
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq))

macro "simp_mem_cons_5" : tactic => `(tactic| (
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr))

macro "simp_holeList" : tactic => `(tactic| (
    simp only [ShotList.holeList, List.mem_map, List.mem_range] at hg
    obtain ⟨q, hq, rfl⟩ := hg))

macro "simp_arcAt" : tactic => `(tactic| (
    simp only [arcAt, Prod.mk.injEq, WPos.mk.injEq]
    refine ⟨⟨hmem _ (by omega), hmem _ (by omega)⟩, hmem _ (by omega), hmem _ (by omega)⟩))

macro "all_goals_h00" : tactic => `(tactic| (
    all_goals first | (config_simp; rw [h00, h03]; omega) | skip
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, by grind⟩
    all_goals grind
    all_goals grind))

macro "by_cases_heU" : tactic => `(tactic| (
    by_cases heU : e.edge ≤ 5 ∨ e.edge = 2 * C.m + 6))

macro "have_hex_2" : tactic => `(tactic| (
    have hex : ∃ t', t' < M ∧ G (s t') = G (s t) := by grind
    unfold fpN
    rw [dite_eq_left hex]
    obtain ⟨a, b⟩ := Nat.find_spec hex))

macro "have_ho" : tactic => `(tactic| (
    have ho : Out c c₄ holeL := (o₁₃.trans o₄).mono (fun r hr => by
      simp only [holeL, chainHL, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hr ⊢; omega)))

macro "have_hr" : tactic => `(tactic| (
    have hr' : r < E.N.nRegions := by rw [hE.nRegions]; omega))

macro "have_hψ" : tactic => `(tactic| (
    have hψ : ψ J d = d := by unfold ψ; grind))

macro "have_pa" : tactic => `(tactic| (
    have pa : c₁.posR (L, L + 1) = a := by
      grind [Config.posR]
    have pb : c₁.posR (L + 2, L + 3) = b := by
      grind [Config.posR]))

macro "have_r1" : tactic => `(tactic| (
    have r1 := auto g (s + 1)
    have r2 := auto g (s + 2)
    have r3 := auto g (s + 3)
    have r4 := auto g (s + 4)))

macro "intro_s_3" : tactic => `(tactic| (
    intro s hs
    rw [show lerp w (rayPt w (-σ) (T / 2)) s = rayPt z σ (T - s * (T / 2)) by
        grind]))

macro "intro_x_2" : tactic => `(tactic| (
    intro x hx
    simp only [sofJ, hiSet, Set.mem_iUnion, Finset.mem_range] at hx ⊢
    obtain ⟨j, hj, hx⟩ := hx
    exact ⟨j, hj, pcSet_leaves_sub M Q holes_ok _ hx⟩))

macro "obtain_r1" : tactic => `(tactic| (
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, fr₁, rr₁, m₁, rm₁, out₁⟩ := v₁))

macro "obtain_s_5" : tactic => `(tactic| (
    obtain ⟨s, hs0, -, rfl⟩ := hseg z hz))

macro "rcases_ha" : tactic => `(tactic| (
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))

macro "rcases_hbtw" : tactic => `(tactic| (
    rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩))

macro "rcases_hi" : tactic => `(tactic| (
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> simp only [dstI] <;> omega))

macro "refine_ncard_lt_ncard" : tactic => `(tactic| (
    refine Set.ncard_lt_ncard ?_ (hF.1.subset fun h hh => hh.1)
    refine ⟨fun h ⟨hh, z, hz, hz'⟩ => ⟨hh, z, hz, ?_⟩, fun hsub => ?_⟩))

macro "refine_e₁" : tactic => `(tactic| (
    refine ⟨_, _, e₁, ?_⟩
    have w₁ := e₁.wb_right))

macro "set_AS" : tactic => `(tactic| (
    set AS := c₀.nreg (sw 200) with hASd
    set S := c₀.nreg (sw 201) with hSd
    set AL := c₀.nreg (sw 300) with hALd
    set E := c₀.nreg (sw 301) with hEd))

macro "subst_ht0" : tactic => `(tactic| (
    subst ht0'
    have hd1 : 1 ≤ d := by
      have : (0 : ℝ) < d := by linarith
      exact_mod_cast this
    have h1 := faced_before_zero (Nat.mod_lt _ hn) harc (WalkAx.arc_cuts hne harc).2.2))

macro "have_hA_3" : tactic => `(tactic| (
    have hA := agree_Sh hT (FuseMath.radius_of_P J rfl).symm (show ℓ < 2 * C.m by omega).le (by omega) hss hsl
    rw [ite_eq_left hsl, ite_eq_left hsl, ite_eq_left hsl]))

macro "have_hIc" : tactic => `(tactic| (
    have hIc : IsPreconnected (rayPt z σ '' Ioo 0 T) :=
      isPreconnected_Ioo.image _ (Chazelle.Visibility.continuous_rayPt z σ).continuousOn
    obtain ⟨t₁, ht₁U, ht₁⟩ := (hini.and (Ioo_mem_nhdsGT hT)).exists))

macro "have_he1_2" : tactic => `(tactic| (
    have he1 : e1 = lo + cntS s0 lo hi := rfl
    have he2 : e2 = e1 + cntS s1 lo hi := rfl
    have he3 : e3 = e2 + cntS s2 lo hi := rfl))

macro "have_ia₅" : tactic => `(tactic| (
    have ia₅ := symPtIn_of_eq ia fun j h1 h2 => r₅ j (by omega) (by omega)))

macro "obtain_hri_2" : tactic => `(tactic| (
    obtain ⟨-, hri, hrn⟩ := hI j c h
    rw [hri, hrn] at htest
    obtain ⟨c', k, e, hk, h'⟩ := hbody j c htest h))

macro "obtain_U_2" : tactic => `(tactic| (
    obtain ⟨U, hU, b, hab⟩ := (arcCover M Q (N.F M Q) hGM hN.1).2 _ hc
    obtain ⟨j, hj, hjs, -⟩ := auto NFLoc.listed_of_isArc))

macro "obtain_n1" : tactic => `(tactic| (
    obtain ⟨n1, n2, e1, e2, i1, i2⟩ := hpc
    obtain ⟨hwt, hon⟩ := hleaf (c.pieceR (R + 70)) (by simp [levLeaves])))

macro "refine_ifF_3" : tactic => `(tactic| (
    refine (FRS.ifF a (FRS.block hB _ hI₃ (by
        simp only [okB, okI, FScr, FOut]; norm_num))).mono (by simp) (fun c' h' => ?_)))

macro "refine_k" : tactic => `(tactic| (
    refine ⟨k, ?_, hk1, hkl, hkh, by grind, by grind,
      ⟨by grind, by grind, by grind⟩,
      by grind, le_trans hA₁'' hk3, by grind⟩))

macro "rw_getD" : tactic => `(tactic| (
    rw [show L.getD i (0, 0, 0) = L[i] by
        grind]))

macro "rw_sideE_up" : tactic => `(tactic| (
    rw [sideE_up C hJ, ← Nat.add_assoc, Nat.add_mod, hu, Nat.mod_eq_of_lt (show d < C.P.n by grind [Polygon.n, Host.poly]), Nat.mod_eq_of_lt (by grind [Polygon.n, Host.poly])]))

macro "set_A_2" : tactic => `(tactic| (
    set A := freeIn D S with hA
    set A' := freeIn D (insert c S) with hA'))

macro "set_g" : tactic => `(tactic| (
    set g := nextG lam b x with hg
    have hs := nextG_spec (lam := lam) hx
    rw [← hg] at hs
    have hgl : g ≤ lam - 1 := nextG_le _ _ _))

macro "exact_d₆" : tactic => `(tactic| (
    exact ⟨d₆, k₁ + ((0 + 2) + k₆), e₁ ;; .ifLtN_false (by
        grind) (.skip w₁) ;; e₆, hU, by omega,
      by omega⟩))

macro "exec_block_rfl" : tactic => `(tactic| (
    exec_block
    refine ⟨rfl, ‹_›, rfl, ?_, ?_, ?_, ?_, ?_, ⟨fun r hr => ?_, rfl, rfl, rfl, by grind⟩⟩))

macro "have_hS" : tactic => `(tactic| (
    have hS : sOf C.m C.topIdx (c.nmem (B + 4)) = C.sideS C.sideBeta := sOf_sideS hs4
    rw [hS] at v102
    have hSle := C.sideS_lt C.sideBeta
    set S := C.sideS C.sideBeta with hSdef))

macro "have_hf0" : tactic => `(tactic| (
    have hf0 : 0 ≤ κ - ⌊κ⌋₊ := by have := Nat.floor_le hb.1; linarith
    have hf1 : κ - ⌊κ⌋₊ < 1 := by have := Nat.lt_floor_add_one κ; linarith))

macro "have_hg" : tactic => `(tactic| (
    have hg : g < W.n := by grind
    have hg' : g' < W'.n := by grind
    set s := 2 * C.m - τ with hs_def
    set s' := 2 * C'.m - τ' with hs'_def))

macro "have_hout" : tactic => `(tactic| (
    have hout : ∀ x, WalkEnd M.W c x → x ∉ M.D := by
      rintro x ⟨⟨p', t', hA'', rfl⟩, -⟩
      exact hM.trace p' hA''.1 t' hA''.2.1 hA''.2.2.1.le))

macro "have_l1" : tactic => `(tactic| (
    have l1 : Nat.log 2 L + 1 - c₁.nreg 150082 ≤ Nat.log 2 L + 1 := by omega
    rw [show K + 40 + 2 = K + 42 by ring] at hk₂ hk₃))

macro "have_mc" : tactic => `(tactic| (
    have mc : ∀ (d : Config), IInv W c₀ d → sameBelow B d.nmem c.nmem :=
      fun d hd a ha => (hd.hm a ha).trans (hI.hm a ha).symm))

macro "obtain_c₃_2" : tactic => `(tactic| (
    obtain ⟨c₃, k₃, e₃, hk₃, p₃, r₃, m₃⟩ := parR_exec c₂ e₂.wb_right I₂.env
      (by have := I₂.hiy; have := I₂.yn; grind [TopI.pw, TopI.hi])))

macro "obtain_hL" : tactic => `(tactic| (
    obtain ⟨hL⟩ := J.end_mem_fusion hP (empty_subset _) hS₂ (Or.inr hc)
    obtain ⟨y, a, b, hH, -, rfl, hl⟩ := Merge.augChords_spec (hS₂ hc)))

macro "obtain_y_3" : tactic => `(tactic| (
    obtain ⟨y, hyI⟩ := ((Ioo_infinite (lt_add_of_pos_right z₀.2 hr)).sdiff (show B.Finite by
        refine Set.Finite.union ?_ (finite_chord_heights hsys)
        exact (finite_Iio _).image _)).nonempty))

macro "rcases_hi_2" : tactic => `(tactic| (
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> simp only [dstI] <;> omega))

macro "refine_spec_seq_3" : tactic => `(tactic| (
    refine spec_seq ⟨c2, 2, e2, spec_seq ⟨c3, 2, e3, ?_⟩⟩
    by_cases hrem : fv c.nmem A R 11 (fv c.nmem A R 4 r) = 1))

macro "refine_c₃" : tactic => `(tactic| (
    refine ⟨c₃, _, by omega, e₁ ;; .ifLtN_false (by grind)
      (e₂ ;; e₃), ?_, ((o₁.trans o₂).trans o₃).mono (by simp)⟩))

macro "refine_hKR" : tactic => `(tactic| (
    refine ⟨hKR, fun e' he' => ?_, fun u hu => ?_, fun u hu => ?_, fun x hx htx => ?_,
      fun t ht htt ha hs2 => ?_⟩))

macro "set_E" : tactic => `(tactic| (
    set E := envOf M P N reg γ D (c.nmem MD) (c.nmem (MD + 3)) with hEd
    set d := dmOf N.nChords N.arcs.length N.nRegions D (c.nreg ALLOC) with hd))

macro "apply_map_congr_left" : tactic => `(tactic| (
    apply List.map_congr_left
    intro t ht
    obtain ⟨h1, h2, h3, -⟩ := hT'.1 t ht))

macro "by_contra_h_3" : tactic => `(tactic| (
    by_contra h; push Not at h
    rcases h.lt_or_eq with h | h))

macro "have_hL_5" : tactic => `(tactic| (
    have := hL.hACT; have := hL.hPOS; have := hL.hTMP; have := hL.hDF; have := hL.hμU))

macro "have_hdeg" : tactic => `(tactic| (
    have := hdeg (reg r) (hRC.1 r hr)
    omega))

macro "have_c2" : tactic => `(tactic| (
    have c2' : c₁.nreg (RS + 2) = K := by rw [hc1]; grind))

macro "have_e_4" : tactic => `(tactic| (
    have e : det u v ((z.1 + (s - ε), z.2) : Point) = det u v q + ε * (v.2 - u.2) := by
      grind))

macro "have_hA_4" : tactic => `(tactic| (
    have hA' : c.nreg 9999 = A := hA
    exec_block
    all_goals try omega
    all_goals try (simp (disch := omega) only [Machine.upd_same,
      Machine.upd_other, hA', hbw, ALLOC]; omega)))

macro "have_hGM" : tactic => `(tactic| (
    have hGM : J.whole.model.GoodModel := Or.inl ⟨J.whole, hP, rfl⟩))

macro "have_hL_6" : tactic => `(tactic| (
    have hL : L ≤ P.n := by have := hd.2.1; omega))

macro "have_hl" : tactic => `(tactic| (
    have hl : (stopsOf J P.sheared N₂ rs).length = rs.length := by simp [stopsOf]))

macro "have_hq₁" : tactic => `(tactic| (
    have hq₁ : QConst P V c₁ := auto hq.congr))

macro "have_o14" : tactic => `(tactic| (
    have o14 := o13.trans o₄
    have c1le := candIdx_le (j := k) hS (by omega)
    have c2le := candIdx_le (j := 2 * m - k) hS (by omega)))

macro "intro_j_2" : tactic => `(tactic| (
    intro j e hj ⟨hw, h1, h2, h3, h4, hf, _⟩))

macro "intro_r_2" : tactic => `(tactic| (
    intro r hr; simp only [regB, regI]; grind))

macro "intro_s_4" : tactic => `(tactic| (
    intro s hs p hp
    rcases seg_cases hs hp with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h, h'⟩ | ⟨-, h, h'⟩))

macro "intro_x_3" : tactic => `(tactic| (
    intro x hx
    rcases List.mem_append.1 hx with hx | hx))

macro "obtain_hEb_2" : tactic => `(tactic| (
    obtain ⟨-, -, hEb, -⟩ := (hwf.2 h0').2 H₀ C₀ hC₀))

macro "obtain_H_2" : tactic => `(tactic| (
    obtain ⟨H, hC, -⟩ := hctx.2.2.2.1))

macro "obtain_P" : tactic => `(tactic| (
    obtain ⟨P, hs⟩ := h.split hE hc))

macro "obtain_X_2" : tactic => `(tactic| (
    obtain ⟨X, hX, l, r, harc, hin⟩ := auto WalkEmbed.exists_arc_around hGM hFam _ hcut
    have hXU := WalkAx.faces_unique hX hU (harc.2.2.2.2.2.2 p t hp ht.1 ht.2 hin) hf))

macro "obtain__" : tactic => `(tactic| (
    obtain ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ := a
    obtain ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ := b
    simp_all))

macro "obtain_c_8" : tactic => `(tactic| (
    obtain ⟨c', k, e, h1, h2, h3⟩ := h
    exact ⟨c', k, e, h1, h2, h3, exec_frameB e (by decide)⟩))

macro "obtain_hR_2" : tactic => `(tactic| (
    obtain ⟨hR, hl⟩ := region_facts (B.rc hr) B.hli))

macro "obtain_hRC" : tactic => `(tactic| (
    obtain ⟨hRC, -, hArcs, -⟩ := regOf_spec hN))

macro "obtain_hc" : tactic => `(tactic| (
    obtain ⟨hc, ha⟩ := query_chord (J := J) (Q := P.sheared) hj))

macro "obtain_hcab" : tactic => `(tactic| (
    obtain ⟨hcab, -, hopen, -⟩ := hM.attach_seg (hF hc) hA hB hAB))

macro "obtain_reg_3" : tactic => `(tactic| (
    obtain ⟨reg, hR, hA, -⟩ := NFLoc.isNF_arcs hN))

macro "obtain_x" : tactic => `(tactic| (
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, hi, -⟩ := mem_F_iff.1 hx))

macro "obtain_y_4" : tactic => `(tactic| (
    obtain ⟨y, l, r, hH, -, rfl, -⟩ := Merge.augChords_spec he))

macro "rcases_regionsIn_eq_or_disjoint" : tactic => `(tactic| (
    rcases Chazelle.Chain.regionsIn_eq_or_disjoint hX hR with h | h
    all_goals grind))

macro "rcases_hσ_2" : tactic => `(tactic| (
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl))

macro "refine_ifF_4" : tactic => `(tactic| (
    refine RS.ifF (by omega) (RS.ifT (by omega) (leaf_skip hI ?_))
    grind))

macro "refine_wb_right" : tactic => `(tactic| (
    refine ⟨e₁.wb_right, by grind, i30, i31, i32, i33, i37, by omega,
      by omega, by grind, by omega, ?_, ?_, ?_, ?_⟩))

macro "refine_r_3" : tactic => `(tactic| (
    refine ⟨r, hr, fun x hx hxD => ?_⟩))

macro "rw_auto" : tactic => `(tactic| (
    rw [auto Nat.mod_eq_sub_mod,
      auto Nat.mod_eq_of_lt] at h))

macro "rw_auto_2" : tactic => `(tactic| (
    rw [auto Nat.mod_eq_sub_mod, auto Nat.mod_eq_of_lt]; omega))

macro "rw_p" : tactic => `(tactic| (
    rw [show p + 1 = n by omega, Nat.mod_self]))

macro "set_Q" : tactic => `(tactic| (
    set Q := P.subPoly l with hQdef
    have hQ : Q.Simple := hl.simple))

macro "simp_disch_4" : tactic => `(tactic| (
    simp (disch := omega) only [upd_other]))

macro "unfold_sideCross" : tactic => `(tactic| (
    unfold sideCross
    simp only [Prod.fst_sub, Prod.snd_sub]
    grind))

macro "by_cases_h1" : tactic => `(tactic| (
    by_cases h1 : c.nreg a < c.nreg b))

macro "have_hk1" : tactic => `(tactic| (
    have hk1 : sideE m j ≤ m := auto Chain.sideE_le
    have hk2 : sideE m (j + 1) ≤ m := auto Chain.sideE_le
    have g₁ := fun r hr =>
      f₁.1 r hr))

macro "have_hm2_2" : tactic => `(tactic| (
    have hm2 : J.right.m = J.m₂ := rfl))

macro "have_hn3" : tactic => `(tactic| (
    have hn3 : 3 ≤ P.n := hG.1.1))

macro "obtain_d₄" : tactic => `(tactic| (
    obtain ⟨d₄, k₄, e₄, hk₄, hI₄, kp, mem₄⟩ := hE.run _ pc d₃ e₃.wb_right (hE.stable _ _ _ hI fr₃) hpcR hpv
    have w₄ := e₄.wb_right))

macro "obtain_hnc" : tactic => `(tactic| (
    obtain ⟨hnc, htw⟩ := h.word))

macro "rcases_hd" : tactic => `(tactic| (
    rcases hd with ⟨h0, H, C, hC, rfl⟩ | ⟨h1⟩
    · obtain ⟨w1⟩ := auto ShotList.modelDesc_keep
      grind [ModelDescAt]
    grind [ModelDescAt, ModelDescWF]))

macro "rcases_hi_3" : tactic => `(tactic| (
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [dstI] <;> omega))

macro "replace_hMD" : tactic => `(tactic| (
    replace hMD : ModelDescAt m₀ MD P.sheared M := hMD
    replace hsP : M.ProperPos P.sheared P.n s := hsP
    replace heP : M.ProperPos P.sheared P.n e := heP
    replace hs1 : s.edge < M.W.n := hs1))

macro "rintro_r" : tactic => `(tactic| (
    rintro ⟨r, hr, rfl⟩))

macro "rw_dist_eq" : tactic => `(tactic| (
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]))

macro "simp_wa" : tactic => `(tactic| (
    simp only [Model.wa, Model.wb, Chain.model]
    rwd [C.sideWalk_n, Nat.mod_eq_of_lt, show i + 6 + 1 = (i + 1) + 6 by ring,
      C.sideWalk_vtx_tour, C.sideWalk_vtx_tour]))

macro "exact_d₆_2" : tactic => `(tactic| (
    exact ⟨d₆, k₁ + ((k₅ + 1) + k₆), e₁ ;; .ifLtN_true (by
        grind) e₅ ;; e₆, hU, by omega,
      by omega⟩))

macro "exact_p" : tactic => `(tactic| (
    exact ⟨p + n, by grind, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hp]⟩))

macro "exact_ε₀" : tactic => `(tactic| (
    exact ⟨ε₀, mem_Ioi.1 hε₀, fun ε h1 h2 => hsub (by grind)⟩))

macro "have_d_2" : tactic => `(tactic| (
    have : d < ((J.rL1 + J.rL2 : ℕ) : ℝ) := by linarith))

macro "have_hsub_2" : tactic => `(tactic| (
    have := hsub ⟨show 0 < s by linarith, show s < δ₁ by linarith⟩))

macro "have_a" : tactic => `(tactic| (
    have a : (6 : ℝ) ≤ p := by exact_mod_cast h1
    have b : (p : ℝ) + 1 ≤ 2 * C.m + 6 := by exact_mod_cast h2
    grind))

macro "have_hA_5" : tactic => `(tactic| (
    have hA := DrvD.arcs_length (M := Q.interiorModel) (Q := Q) (E := E) B.hK
    have hjA' : j < (Q.interiorModel.gapStarts Q L E).length := by omega))

macro "have_hcnt" : tactic => `(tactic| (
    have hcnt := machineCnt_eq hH ht
    have hpre := preLen_succ P.n H ht
    have hle := preLen_mono P.n H (show i + 1 ≤ H.length by omega)
    rw [preLen_length] at hle))

macro "have_hm_3" : tactic => `(tactic| (
    have hm' : m < (evs M Q L E).length := by grind [evs]
    rw [BuildSort.kap_eq hm']
    simp only [evs, List.getElem_map]
    unfold kE evOf wposOf))

macro "have_hsS" : tactic => `(tactic| (
    have hsS : V.sS ≤ 2 * C.m := by rw [hv.sS]; exact C.sideS_lt C.sideBeta))

macro "have_hττ" : tactic => `(tactic| (
    have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num))

macro "intro_x_4" : tactic => `(tactic| (
    intro x hx
    have hup : ∀ x, x < S.μ → upT x < S.μ := fun x hx => by
      rw [hμ] at hx ⊢; exact hSF.upT_lt x hx))

macro "intro_z" : tactic => `(tactic| (
    intro z hzD hzC hz1 hz2
    obtain ⟨h1, h2, h3, h4⟩ := hzC))

macro "obtain_hJ" : tactic => `(tactic| (
    obtain ⟨-, -, -, -, hJ, hJWF, -⟩ := hA.hst))

macro "obtain_θ" : tactic => `(tactic| (
    obtain ⟨θ, hθ, hori⟩ := exists_sign hρ (sub_ne_zero.2 (Ne.symm h1))))

macro "rcases_kind" : tactic => `(tactic| (
    rcases hE.kind with ⟨-, C, hM⟩ | ⟨-, hM, -⟩))

macro "rcases_kind_2" : tactic => `(tactic| (
    rcases hE.kind with ⟨h0, C, hM⟩ | ⟨h1, hMi, hbit⟩))

macro "rcases_hGM" : tactic => `(tactic| (
    rcases hGM with ⟨C, -, rfl⟩ | ⟨Q, -, rfl⟩))

macro "refine_spec_ifLtN_false_4" : tactic => `(tactic| (
    refine spec_ifLtN_false (by omega) (spec_instr (Exec.subN e₃.wb_right _ _ _)
      fun _ => ⟨by omega, ?_, fun r hr => by simp [hr]⟩)))

macro "refine_spec_ifLtN_true_5" : tactic => `(tactic| (
    refine spec_ifLtN_true (by omega) (spec_instr (Exec.subN e₄.wb_right _ _ _)
      fun _ => ⟨by omega, ?_, fun r hr => by simp [hr]⟩)))

macro "rw_d₃" : tactic => `(tactic| (
    rw [d₃, show e = (e - 6) + 6 by omega, auto chain_dirCode_tour C]
    obtain ⟨i1, i2⟩ := sideIdx_pair C (e - 6)))

macro "subst_htf0" : tactic => `(tactic| (
    subst htf0
    obtain ⟨pb, tb, hB, hBne⟩ := hM.other_attach (hFs hf') hA'
    set Pf := W.sidePt ((g + d') % W.n) 0 with hPfdef))

macro "unfold_poly" : tactic => `(tactic| (
    unfold Host.poly Host.whole Host.pts HostItem.pts
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, zero_add]
    congr 1
    have hn : (⟨l⟩ : Polygon).n = l.length := rfl))

macro "have_robust_addr2_2" : tactic => `(tactic| (
    have := robust_addr2 (o := 5 * i + 4)
      (fun m' hm' => by
        have := ((h m' hm').2.2.2.2.2.1 i hi).2.2.2.2
        omega)
    omega))

macro "have_robust_addr2_3" : tactic => `(tactic| (
    have := robust_addr2 (o := 5 * j + 4)
      (fun m' hm' => by
        have := ((h m' hm').2.2.2.2.2.2.1 j hj).2.2.2.2
        omega)
    omega))

macro "have_R" : tactic => `(tactic| (
    have R' : ∀ r, BRb r = false → c'.rreg r = c.rreg r := fun r hr =>
      (exec_frameM2 x wrM2_zeroCase r hr).trans (by grind)
    grind))

macro "have_R₄" : tactic => `(tactic| (
    have R₄ : agreesOn r c₄ c₃, r ≠ 30004 → (r < 115000 ∨ 115005 < r) := fun r a b => by
      rw [n₄]; grind))

macro "have_S₁_2" : tactic => `(tactic| (
    have S₁ : SEnv P W O s c₁ := auto hS.keep))

macro "have_e₁_4" : tactic => `(tactic| (
    have e₁ := Exec.subN (P := P) hE.wb 50120 50201 50081
    set c₁ := { c with nreg := upd c.nreg 50120 (c.nreg 50201 - c.nreg 50081) } with hc₁))

macro "have_h3_3" : tactic => `(tactic| (
    have h3 := min_le_left δ δ₁
    have h4 := min_le_right δ δ₁))

macro "have_hC_3" : tactic => `(tactic| (
    have hC := auto corr_right0 J
    obtain ⟨δ, hδ, -, h1b⟩ := hW
    obtain ⟨δ₂, hδ₂, -, h2b⟩ := hW₂
    have hn₂ := hC.n₂_pos))

macro "have_hC_4" : tactic => `(tactic| (
    have hC := h.canon
    have hVm : V.m = C.m := by
      obtain ⟨-, -, -, hd2, -⟩ := h.desc; rw [← h.dm, hd2]))

macro "have_hc1_2" : tactic => `(tactic| (
    have hc1 : 1 ≤ hc := by
      grind [Model.param]))

macro "have_hfr" : tactic => `(tactic| (
    have hfr : agreesOn r c₂ c, r ≠ 170046 → (r < 170060 ∨ 170067 ≤ r) → (r < 10000 ∨ 10500 ≤ r) := by grind))

macro "have_hm_4" : tactic => `(tactic| (
    have hm : sameBelow (c₀.nreg ALLOC) c.nmem c₀.nmem := hI.hm))

macro "have_hse" : tactic => `(tactic| (
    have hse : e.edge < s.edge := by
      have : (e.edge : ℝ) < s.edge + 1 := by linarith
      have : e.edge < s.edge + 1 := by exact_mod_cast this
      omega))

macro "have_hx" : tactic => `(tactic| (
    have hx := findCopy_lt (P := P) (σ := σ) hS d.1 d.2
    have hy := findCopy_lt (P := P) (σ := σ) hS d.2 d.1))

macro "have_hτ" : tactic => `(tactic| (
    have hτ' := tpos_lt J.whole (J.m₁ + 2 * J.m₂)))

macro "intro_d" : tactic => `(tactic| (
    intro d hd
    obtain rfl : d = 0 := by omega))

macro "intro_reg" : tactic => `(tactic| (
    intro reg ai bi aj bj dX regα T hD hJa hJr))

macro "obtain_reg_4" : tactic => `(tactic| (
    obtain ⟨-, -, -, reg, h1, h2, h3, h4, -⟩ := hE.hNF
    exact ⟨reg, h1, h2, h3, h4⟩))

macro "obtain_h1_2" : tactic => `(tactic| (
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h))

macro "obtain_k_2" : tactic => `(tactic| (
    obtain ⟨k, σ, -, -, -, rfl, hh⟩ := C.chords_spec hc
    exact ⟨_, _, _, by grind, C.chordSet_eq_hseg k σ⟩))

macro "obtain_s_6" : tactic => `(tactic| (
    obtain ⟨s, hs⟩ : ∃ s, c.nreg 218001 = s := by grind
    obtain ⟨m, hm⟩ : ∃ m, c.nreg 218002 = m := by grind))

macro "rcases_kind_3" : tactic => `(tactic| (
    rcases hE.kind with ⟨C, -, hM⟩ | hM))

macro "rcases_hi_4" : tactic => `(tactic| (
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [dstI] <;> omega))

macro "rcases_hr_2" : tactic => `(tactic| (
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl))

macro "rcases_hs" : tactic => `(tactic| (
    rcases hs with ⟨k, hk, rfl⟩ | hs))

macro "refine_ifT_3" : tactic => `(tactic| (
    refine (FRS.ifT a (FRS.skip (K := 0) hI₃ ⟨?_, (by omega)⟩)).mono (by omega)
      (fun _ h => h)))

macro "refine_copy1_irs" : tactic => `(tactic| (
    refine (copy1_irs hI₁ (by grind)).mono le_rfl ?_))

macro "refine_union" : tactic => `(tactic| (
    refine Set.Finite.union (((Set.finite_Iio C.m).image
      fun k => ord (C.vertex k) (C.vertex (k + 1))).subset ?_) (Set.toFinite _)
    grind))

macro "refine_c_2" : tactic => `(tactic| (
    refine ⟨c', _, e₀ ;; e, by omega, I'.env, I'.vbG, I'.vbn, fun v h1 h2 => I'.cov v ?_, f', y', m'⟩))

macro "rw_hn" : tactic => `(tactic| (
    rw [hn, show 2 * C.m + 6 = 2 * C.m + 6 from rfl, vHole_six (by omega), t14, t15,
      Nat.mod_self] at *
    omega))

macro "set_C_2" : tactic => `(tactic| (
    set C := J.whole with hC
    set W := C.model.W with hW))

macro "set_W_3" : tactic => `(tactic| (
    set W := J.whole.model.W with hWdef
    set W₂ := J.right.model.W with hW₂def))

macro "simp_disch_5" : tactic => `(tactic| (
    simp (disch := omega) only [Machine.upd_same, Machine.upd_other, hB', h23, hm, ht, show c.nmem (B + 3 + 1) = bit by omega]))

macro "simp_upd_2" : tactic => `(tactic| (
    simp only [upd]
    split_ifs <;> first | rfl | omega))

macro "subst_he" : tactic => `(tactic| (
    subst he'
    obtain ⟨-, -, -, -, -, -, e6⟩ := C.sidePt_box C.sideBeta
      (C.model.param P.sheared ⟨2 * C.m + 6, hc⟩)))

macro "cases_hb" : tactic => `(tactic| (
    cases hb : J.whole.sideBeta <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h))

macro "exact_d" : tactic => `(tactic| (
    exact ⟨d', k, e, by omega, hw', hf, hm'⟩))

macro "exact_2" : tactic => `(tactic| (
    exact ⟨sL.2, ⟨sL, hsL, Or.inr rfl⟩, rfl, fun hle => ⟨by rw [xAt_hi hup],
      by grind [xAt]⟩⟩))

macro "exact_2_2" : tactic => `(tactic| (
    exact ⟨sR.2, ⟨sR, hsR, Or.inr rfl⟩, rfl, fun hle => ⟨by grind [xAt],
      by rw [xAt_hi hupR]⟩⟩))

macro "have_bandSet" : tactic => `(tactic| (
    have bandSet : ∀ {d d' : Config}, FrameB Bset d d' → agreesOn r d' d, (r < 170033 ∨ 170038 ≤ r) := by grind))

macro "have_hA_6" : tactic => `(tactic| (
    have hA : c.nreg 9999 = A₀ := rfl))

macro "have_hAW" : tactic => `(tactic| (
    have hAW : V.A + 1 ≤ W := by
      have a := hL.SB_le; have b := hL.TB_le; have c' := hL.A_lt
      rcases Nat.eq_zero_or_pos V.L with h0 | h0
      all_goals grind))

macro "have_hR0" : tactic => `(tactic| (
    have hR0 : 0 < R := by omega))

macro "have_hb" : tactic => `(tactic| (
    have hb : b₁ J = 2 * J.left.m + 6 := by unfold b₁; grind))

macro "have_hm3" : tactic => `(tactic| (
    have hm3 : c₃.nmem = c₂.nmem := by grind))

macro "have_hn_7" : tactic => `(tactic| (
    have hn : (C.sideWalk C.sideBeta).n = 2 * C.m + 7 := C.sideWalk_n _))

macro "have_hn0" : tactic => `(tactic| (
    have hn0 : 0 < M.W.n := by omega))

macro "have_hvD" : tactic => `(tactic| (
    have hvD : v ∉ dom R S := fun hm => hm.2 (vert_mem_obs hv)))

macro "have_hε0_4" : tactic => `(tactic| (
    have hε0 : 0 < ε := by
      grind))

macro "have_hσ_3" : tactic => `(tactic| (
    have hσ : σ = 1 ∨ σ = -1 := by grind [dirOf]))

macro "have_hσ_4" : tactic => `(tactic| (
    have hσ' : σ = 1 ∨ σ = -1 := by grind [dirOf]))

macro "have_m1_2" : tactic => `(tactic| (
    have m1 : c1.nmem = c.nmem := by grind
    have hw1 := e1.wb_right
    have hR1 := auto hR.of_same
    have r40 : c1.nreg 60040 = r := by rw [hc1]; config_simp))

macro "have_x₀" : tactic => `(tactic| (
    have x₀ := Exec.constN (P := P) hw 43250 0 (Nat.zero_le _)
    set c₀ : Config := { c with nreg := upd c.nreg 43250 0 } with hc₀))

macro "obtain_A" : tactic => `(tactic| (
    obtain ⟨A, hA⟩ : ∃ x, c.nreg ALLOC = x := by grind))

macro "obtain_j_2" : tactic => `(tactic| (
    obtain ⟨j, hjdef⟩ : ∃ j, d.nreg 60020 = j := by grind))

macro "obtain_u_5" : tactic => `(tactic| (
    obtain ⟨u, hu⟩ := Chazelle.Chain.regionsIn_nonempty hU))

macro "obtain_σ_2" : tactic => `(tactic| (
    obtain ⟨σ, hσ, hfree, rfl⟩ := hsh
    exact Or.inr (Or.inl ⟨σ, hσ, (Merge.freeAt_vertex _ _ _).2 hfree, rfl⟩)))

macro "rcases_s" : tactic => `(tactic| (
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl))

macro "rcases_xpClass_cases" : tactic => `(tactic| (
    rcases xpClass_cases w with h0 | h1 | h2))

macro "refine_ite_2" : tactic => `(tactic| (
    refine (IRS.ite (K := 1) (fun hlt => ?_) (fun hlt => ?_)).mono (by omega) (fun _ h => h)))

macro "refine_ite_3" : tactic => `(tactic| (
    refine (IRS.ite (K := 31013) (fun hlt => ?_) (fun hlt => ?_)).mono (by omega) (fun _ h => h)))

macro "refine_inl" : tactic => `(tactic| (
    refine ⟨1, Or.inl rfl, ?_⟩))

macro "refine_hlt" : tactic => `(tactic| (
    refine ⟨hlt, ⟨by grind, by grind, Nat.zero_le _⟩, ?_⟩))

macro "replace_hin2" : tactic => `(tactic| (
    replace hin2 : e.hgt = 0 ∨ M.InnerPt (M.pos P.sheared e) := hin2
    replace hwt : M.arcWt (M.key P.sheared s) (M.key P.sheared e) ≤ γ := hwt))

macro "rintro_V" : tactic => `(tactic| (
    rintro V ⟨d, hd, t, ht, hc, hf, -⟩
    have hC := auto corr_right0 J
    have hn := hC.n_pos
    set n := J.whole.model.W.n with hndef))

macro "rw_length_range" : tactic => `(tactic| (
    rw [List.length_range] at hseg s₂ hk₅
    rw [show ALLOC = 9999 from rfl, g9] at s₁
    have e₆ := Exec.copyN (P := P) e₅.wb_right 60007 30005))

macro "rw_e₁_4" : tactic => `(tactic| (
    rw [e₁]; simp [regB, regI, upd, a, b]))

macro "rw_heq_2" : tactic => `(tactic| (
    rw [heq]
    refine ⟨hfin.sdiff.union (toFinite _), ?_⟩
    rw [auto ncard_union_eq _ hfin.sdiff (toFinite _), ncard_pair hne,
      ← ncard_sdiff_singleton_add_one hR hfin]))

macro "rw_nreg_2" : tactic => `(tactic| (
    rw [show decide (c₃.nreg (R + 30 + ℓ) < c₃.nreg (R + 9)) = false by
        grind] at pc₄
    rwa [auto ite_no]))

macro "set_L" : tactic => `(tactic| (
    set L := ball (M.W.sidePt p t) r₁ ∩
      {x | sideLeftOf (M.W.sidePrev p t) (M.W.sidePt p t) (M.W.sideNext p) x} with hL))

macro "set_M_3" : tactic => `(tactic| (
    set M := C.model
    have hnW : M.W.n = 2 * C.m + 7 := chainModel_n C))

macro "set_o" : tactic => `(tactic| (
    set o := off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) with hodef))

macro "set_v_2" : tactic => `(tactic| (
    set v := P.vtx k with hv
    set a := P.vtx (prevIdx P k) with ha
    set b := P.vtx ((k + 1) % P.n) with hb))

macro "simp_holeL" : tactic => `(tactic| (
    simp only [holeL, chainHL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr))

macro "exact_1" : tactic => `(tactic| (
    exact ⟨sL.1, ⟨sL, hsL, Or.inl rfl⟩, rfl, fun hle => ⟨by rw [xAt_lo],
      by grind [xAt]⟩⟩))

macro "exact_1_2" : tactic => `(tactic| (
    exact ⟨sR.1, ⟨sR, hsR, Or.inl rfl⟩, rfl, fun hle => ⟨by grind [xAt],
      by rw [xAt_lo]⟩⟩))

macro "have_epl" : tactic => `(tactic| (
    have epl : M.W.sidePt cr.lp (M.param Q cr.lpos) = M.pos Q cr.lpos := rfl
    have epr : M.W.sidePt cr.rp (M.param Q cr.rpos) = M.pos Q cr.rpos := rfl))

macro "have_hdK" : tactic => `(tactic| (
    have hdK : d.K = K := rfl
    have hdA : d.A = A := rfl
    have hdR : d.R = R := rfl
    have hdD : d.D = D := rfl))

macro "have_hhi_2" : tactic => `(tactic| (
    have hhi : hi ≤ μ := hD.rng _ hlv
    have hlh : lo ≤ hi := hD.sinv.wf _ hlv
    have hbig : S.s < hi - lo := hD.sinv.big _ List.mem_cons_self))

macro "have_hleaves" : tactic => `(tactic| (
    have hleaves : levLeaves M Q c R (f + 1) ℓ q = ps.flatMap (levLeaves M Q c R f (ℓ + 1)) := rfl))

macro "have_hmem_2" : tactic => `(tactic| (
    have hmem : ∀ j ∈ L, j < N.arcs.length ∧ (N.arc j).reg = r := fun j hj => (hA.2.2.2 r hr j).1 hj))

macro "have_hqT" : tactic => `(tactic| (
    have hqT := hUT (mem_connectedComponentIn hqf)
    have hcl : closure U ⊆ ctr sL sR y₁ y₂ :=
      (closure_mono hUT).trans (closure_tr_subset _ _ _ _)))

macro "have_k7" : tactic => `(tactic| (
    have k7 : c.nreg 81016 = 7 := by rw [auto hI.hin, hE.k7]
    have k2 : c.nreg 81013 = 2 := by rw [auto hI.hin, hE.k2]))

macro "have_o0" : tactic => `(tactic| (
    have o0 := slfOff_congr (P := P) (J := J) r01 r02
    have o1 := slfOff_congr (P := P) (J := J) r11 r12))

macro "have_o₂" : tactic => `(tactic| (
    have o₂ : c₂.nreg (R + 31) = 1 := by
      rw [kp2 31 (by omega) (by unfold WrLev rL; omega), o₁]))

macro "intro_q" : tactic => `(tactic| (
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with h | ((((h | h) | h) | h) | h)))

macro "obtain_h40" : tactic => `(tactic| (
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h40, -⟩ := hA.hst))

macro "obtain_hex" : tactic => `(tactic| (
    obtain ⟨-, hex, -⟩ := hT.2.2 reg₀ hreg₀
    obtain ⟨T, -, -, -, hfe, hfp, -⟩ := hex b10 b11))

macro "rintro_c_6" : tactic => `(tactic| (
    rintro c' rfl
    rw [q22, qN] at hlt
    refine ⟨e, ?_, h6, by omega, rfl, fun r hr => ?_, rfl⟩))

macro "rw_frame" : tactic => `(tactic| (
    rw [(hR.frame hf').rR] at htest
    have hjR : c'.nreg 60020 = R := by omega
    rw [show c1.nreg 60020 = 0 by grind] at hk))

macro "set_s₂_2" : tactic => `(tactic| (
    set s₂ := min (d / 2) (r₃ / 2) with hs₂
    have hs₂0 : 0 < s₂ := lt_min (by linarith) (by linarith)))

macro "unfold_vHole" : tactic => `(tactic| (
    unfold vHole prevV
    rw [show c + 6 + n - 1 = (c + 5) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))

macro "by_cases_hin" : tactic => `(tactic| (
    by_cases hin : 0 < off W.n g (pf + tf) ∧ off W.n g (pf + tf) < ((L : ℕ))
    swap))

macro "exact_inr" : tactic => `(tactic| (
    exact Or.inr ⟨hc, z, hz, hzD, hzU, Or.inl h1.symm⟩))

macro "exact_absurd" : tactic => `(tactic| (
    exact absurd hgran.1 (hW.not_semigranular_zero hAdm hfin hne hp₀ hc₀)))

macro "have_R₃" : tactic => `(tactic| (
    have R₃ : keeps c₃ c₂ [60016, 60017, 60020] := by grind))

macro "have_hA_7" : tactic => `(tactic| (
    have hA : c'.nreg ALLOC = c.nreg ALLOC := by grind))

macro "have_hA₁_3" : tactic => `(tactic| (
    have hA₁' : c₁.nreg ALLOC = c.nreg ALLOC := by grind))

macro "have_hA₂" : tactic => `(tactic| (
    have hA₂ : c₂.nreg ALLOC = c.nreg ALLOC := by
      grind))

macro "have_hC_5" : tactic => `(tactic| (
    have hC := corr_left0 J hP (empty_subset _) finite_empty))

macro "have_hElen" : tactic => `(tactic| (
    have hElen : E.length = 2 * K := by rw [hperm.length_eq, List.length_range]))

macro "have_hS₂a" : tactic => `(tactic| (
    have hS₂a := hS₂.2.1
    have hS₂f := hS₂.1
    have hC := corr_right0 J hP hS₂a hS₂f))

macro "have_hb_2" : tactic => `(tactic| (
    have hb : b₁ J = 6 + J.left.tpos J.m₁ := by unfold b₁; grind))

macro "have_hch" : tactic => `(tactic| (
    have hch : ∀ d ∈ pieces Q F₀, ∃ c ∈ F₀, d ⊆ c := fun d hd => hd.2
    choose! f hf hfd using hch))

macro "have_hj0_2" : tactic => `(tactic| (
    have hj0 : j = 0 := by omega
    subst hj0))

macro "have_hpn_2" : tactic => `(tactic| (
    have hpn : n ≤ p := by
      by_contra hpn; push Not at hpn
      have : (p : ℝ) + 1 ≤ n := by exact_mod_cast hpn
      linarith))

macro "have_hsr" : tactic => `(tactic| (
    have hsr : sk M Q N r = ek M Q N p := by
      show M.key Q (N.arc (N.seq.getD r 0)).s = _
      grind))

macro "have_ht_3" : tactic => `(tactic| (
    have ht : k = C.topIdx := by
      by_contra hne; rw [w9, ite_eq_right hne] at hq'; omega
    obtain ⟨t14, t15⟩ := wtop ht))

macro "have_hvD_2" : tactic => `(tactic| (
    have hvD : J.shared ∉ J.whole.dom := fun hd =>
      J.whole.not_mem_set_of_mem_dom hd (J.left_set_subset J.shared_mem_left)))

macro "have_k1₁" : tactic => `(tactic| (
    have k1₁ : c₁.nreg 81012 = 1 := by rw [auto hI₁.hin, hE.k1]))

macro "have_n17" : tactic => `(tactic| (
    have n17 : c.nreg 81017 = E.M.W.n := by rw [auto hI.hin, hE.wn]))

macro "intro_p_2" : tactic => `(tactic| (
    intro p t hp ht hnc ho hbr
    by_cases hEx : EvEncl J S₂ (J.oW (p + t))
    · exact Or.inl hEx
    right
    intro G hG hf))

macro "intro_v" : tactic => `(tactic| (
    intro v hv1 hv2
    rw [v59]
    split_ifs with hg0))

macro "obtain_reg_5" : tactic => `(tactic| (
    obtain ⟨-, -, -, reg, -, -, -, -, -, hh, -⟩ := hE.hNF
    have := hh _ hil))

macro "obtain_Up" : tactic => `(tactic| (
    obtain ⟨Up, Dn, hUp, hDn, -, hside, -⟩ := chordSides_of_system (hM.sys F hF hfin) hc
    rcases hρ with rfl | rfl))

macro "obtain_a0_3" : tactic => `(tactic| (
    obtain ⟨a0, ab, b1⟩ := pc0_ab hx hy hxn hyn hwt d))

macro "obtain_c_9" : tactic => `(tactic| (
    obtain ⟨c', k, e, h1, h2, h3⟩ := hh))

macro "obtain_c_10" : tactic => `(tactic| (
    obtain ⟨c, hcF, p', t', hA', hk⟩ := hcut))

macro "obtain_c2" : tactic => `(tactic| (
    obtain ⟨c2, k2, e2, hk2, s2, hm2⟩ := hmid))

macro "obtain_c₁_7" : tactic => `(tactic| (
    obtain ⟨c₁, k₁, e₁, hk₁, f₁, hd₁⟩ := locDir_ok P W c hw hD
    have d₁ := hd₁ M hM
    have w₁ := e₁.wb_right))

macro "obtain_hna" : tactic => `(tactic| (
    obtain ⟨hna, -, -, hlist, -⟩ := hm.nf.2.2.2.2.2.2.2.1 _ hrR))

macro "obtain_i_5" : tactic => `(tactic| (
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx))

macro "obtain_i_6" : tactic => `(tactic| (
    obtain ⟨i, σ, hi, hσ, hdir, rfl⟩ := hc))

macro "obtain_k_3" : tactic => `(tactic| (
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr))

macro "obtain_p" : tactic => `(tactic| (
    obtain ⟨p, hpn, hp1, hp2, hv0, hv1, -⟩ := piece (g := g) (h3 := h3) X hA hjd))

macro "obtain_s_7" : tactic => `(tactic| (
    obtain ⟨s, hs, hps⟩ := mem_iUnion₂.1 hp))

macro "obtain_x0" : tactic => `(tactic| (
    obtain ⟨x0, x1⟩ := Corr.key_mem hp ht.1.le ht.2))

macro "obtain_δ" : tactic => `(tactic| (
    obtain ⟨δ, hδ, h⟩ := sideInArc_nhds hin))

macro "refine_spec_ifLtN_true_6" : tactic => `(tactic| (
    refine spec_ifLtN_true (by omega) ?_
    refine spec_seq ?_
    exec_block))

macro "refine_spec_seq_4" : tactic => `(tactic| (
    refine spec_seq ⟨c2, 2, e2, ?_⟩))

macro "refine_spec_seq_5" : tactic => `(tactic| (
    refine spec_seq ⟨c₂, k₂, ex₂, ?_⟩))

macro "refine_script_4" : tactic => `(tactic| (
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))

macro "rw_mem_map" : tactic => `(tactic| (
    rw [List.mem_map] at ht
    obtain ⟨t', ht', rfl⟩ := ht))

macro "rw_e_2" : tactic => `(tactic| (
    rw [e', regB_other _ _ _ (fun i hi => ?_)]))

macro "rw_h150" : tactic => `(tactic| (
    rw [h150, h151, h152] at hfill
    rw [h151] at hk2))

macro "rw_segment_horizontal_eq_hseg" : tactic => `(tactic| (
    rw [segment_horizontal_eq_hseg (a := ((a, y) : Point)) (b := ((b, y) : Point)) rfl]))

macro "rw_1" : tactic => `(tactic| (
    rw [show w.1 = (rayPt z σ (T - ε)).1 + σ * ε by grind]
    refine (abs_add_le _ _).trans ?_))

macro "set_A_3" : tactic => `(tactic| (
    set A := N.arcs.length with hAd
    set R := N.nRegions with hRd
    set d := dmOf K A R D b0 with hd
    have hdb : d.b0 = b0 := rfl))

macro "set_u_2" : tactic => `(tactic| (
    set u := P.vtx (P.n - 1) with hu))

macro "simp_add_snd" : tactic => `(tactic| (
    simp only [Geometry.add_snd, Geometry.smul_snd, Geometry.add_fst, Geometry.smul_fst]))

macro "unfold_nArc" : tactic => `(tactic| (
    unfold nArc
    rw [(Restore.normOf_facts hps).2.2.2.1, (Restore.normOf_facts hpe).2.2.2.1]))

macro "unfold_sideInArc" : tactic => `(tactic| (
    unfold sideInArc at h ⊢
    split_ifs at h ⊢ with hab))

macro "exact_2_3" : tactic => `(tactic| (
    exact Finset.two_lt_card.2 ⟨x, by simpa using hx, y, by simpa using hy, z, by simpa using hz,
      hxy, hxz, hyz⟩))

macro "exact_Dn" : tactic => `(tactic| (
    exact ⟨Dn, hDn, fun z hz hzD => (hside z hz hzD).mono fun δ h => by
      simpa [sub_eq_add_neg] using h.2⟩))

macro "have_show" : tactic => `(tactic| (
    have := (show Continuous (fun δ : ℝ => ((z.1, z.2 + ρ * δ) : Point)) by fun_prop).tendsto 0))

macro "have_c31" : tactic => `(tactic| (
    have c31 : c₁.nreg (R + 31) = 1 := by grind
    by_cases hf : c₁.nreg (R + 20) < c₁.nreg (R + 31)))

macro "have_ex_2" : tactic => `(tactic| (
    have ex : Exec P W edgeH c c₈ _ :=
      e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈
    grind [Out]))

macro "have_hO1" : tactic => `(tactic| (
    have hO1 : c₁.OriginIn (bandReg bShoot 5) o := by
      refine originIn_copy ho ?_ ?_ ?_ <;> simp only [bandReg, bShoot] <;> norm_num
      all_goals omega))

macro "have_k07" : tactic => `(tactic| (
    have k07 : d₁.nreg 219007 = p := by grind
    have k16 : d₁.nreg 219016 = ptr := by grind
    have k04 : d₁.nreg 219004 = k := by grind))

macro "have_keepc" : tactic => `(tactic| (
    have keepc : agreesOn r c₂ c, 240000 ≤ r → r < 250000 → (r < RS ∨ RS + 299 < r) :=
      by grind))

macro "intro_c" : tactic => `(tactic| (
    intro c hc w hw e
    obtain ⟨h, hh, a, b, rfl⟩ := hFam.2.2 c hc
    exact hvQ h hh (e.symm.trans hw.1)))

macro "intro_j_3" : tactic => `(tactic| (
    intro j hj hmem
    rw [ea, ev, eb] at hmem
    rw [hQn] at hj ⊢
    rw [vtx_rotate P i hj] at hmem))

macro "intro_x_5" : tactic => `(tactic| (
    intro x hx y hy a b ha hb hab
    obtain ⟨hx1, hx2, hx3⟩ := hx
    obtain ⟨hy1, hy2, hy3⟩ := hy))

macro "obtain_K₁" : tactic => `(tactic| (
    obtain ⟨K₁, K₂, hK, ⟨c₁, rfl⟩, ⟨c₂, rfl⟩, hsec₁, hsec₂⟩ := hM.split he hA hB hAB))

macro "obtain_hc1" : tactic => `(tactic| (
    obtain ⟨hc1⟩ := hc
    obtain ⟨i, rfl⟩ : ∃ i, p = 6 + i := ⟨p - 6, by omega⟩))

macro "obtain_hzy" : tactic => `(tactic| (
    obtain ⟨hzy, hza, hzb⟩ := hz
    refine ⟨lt_of_le_of_ne hza fun e => h.left_not ?_, lt_of_le_of_ne hzb fun e => h.right_not ?_⟩
    all_goals grind))

macro "rcases_he" : tactic => `(tactic| (
    rcases he with ((⟨c', hc', hfree, rfl⟩ | ⟨c', hc', hfree, rfl⟩) | hsh) | htop))

macro "rintro_h1_2" : tactic => `(tactic| (
    rintro (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h3⟩ | ⟨-, h2, -⟩)))

macro "rw_hp1" : tactic => `(tactic| (
    rw [← hp1' p₁ (by rw [hcase, ht]; rfl), rL_succ]
    simp only [Config.pieceR, Config.posR, Prod.mk.injEq, WPos.mk.injEq]))

macro "set_A_4" : tactic => `(tactic| (
    set A := M.arcSet (M.key Q (c.pieceR (R + 70)).1) (M.key Q (c.pieceR (R + 70)).2)))

macro "set_Fg" : tactic => `(tactic| (
    set Fg := F (c₀.nreg (sw 5)) with hFg
    set D := c₀.nreg (sw 6) with hDd
    set T := c₀.nreg TLR with hTd))

macro "set_a₁" : tactic => `(tactic| (
    set a₁ := c.nmem (c.nreg (sw 3) + 1) with ha₁
    set a₂ := c.nmem (c.nreg (sw 4) + 1) with ha₂))

macro "set_r" : tactic => `(tactic| (
    set r := p + 1
    have hpr := starts_lt hN hGM hne (show p < r by omega) hr
    have hcr := (auto arc_facts).1))

macro "by_cases_h" : tactic => `(tactic| (
    by_cases h : c.nreg a < c.nreg b))

macro "by_cases_h2" : tactic => `(tactic| (
    by_cases h2 : c.nreg b < c.nreg a))

macro "by_contra_hc" : tactic => `(tactic| (
    by_contra hc
    simp only [BphaseB, decide_eq_true_eq, not_or, not_and, not_lt] at hc
    have : Bpass r = false := Bpass_false (by omega)))

macro "by_contra_hlt" : tactic => `(tactic| (
    by_contra hlt
    rw [not_le] at hlt))

macro "exact_absurd_2" : tactic => `(tactic| (
    exact absurd ⟨h, hh, pz, tz, hZa, (off_inj (Nat.cast_nonneg _) hgn kZ0 kZ1 kx0 kx1 hq).symm⟩ hnc₀))

macro "exact_1_3" : tactic => `(tactic| (
    exact ⟨by have := hA.2.1; positivity, by linarith [hA.2.2.1]⟩))

macro "exact_c_13" : tactic => `(tactic| (
    exact ⟨c', _, e₁ ;; .ifLtN_false hf (e₂ ;; .ifLtN_false hs (.ifLtN_true hb ex)),
      by omega, hbest', fr⟩))

macro "exact_c_14" : tactic => `(tactic| (
    exact ⟨c', _, e₁ ;; .ifLtN_false hf (e₂ ;; .ifLtN_true hs (.ifLtN_true hb ex)),
      by omega, hbest', fr⟩))

macro "exec_block_script" : tactic => `(tactic| (
    exec_block
    all_goals try (config_simp; omega)))

macro "exec_block_rfl_2" : tactic => `(tactic| (
    exec_block
    exact ⟨rfl, by grind, by exact hq₂.hz,
      by grind⟩))

macro "grind_wa" : tactic => `(tactic| (
    grind [Model.wa, Polygon.sidePt, Model.wb]))

macro "have_x" : tactic => `(tactic| (
    have : (x.edge : ℝ) + 1 ≤ y.edge := by exact_mod_cast h))

macro "have_h" : tactic => `(tactic| (
    have := ((h m' hm').2.2.2.2.2.2.2.1 r hr).2.2.2.2 t ht))

macro "have_hM_3" : tactic => `(tactic| (
    have := hM.nd _ (auto Nat.mod_lt (p + M.W.n - 1))))

macro "have_h1_5" : tactic => `(tactic| (
    have h1 := J.one_le_m₁
    have h2 := J.one_le_m₂))

macro "have_h3_4" : tactic => `(tactic| (
    have h3 : 3 ≤ nk M S R := three_le_nk hQ hFam hne hR))

macro "have_hIn" : tactic => `(tactic| (
    have hIn : Q.interiorWalk.n = Q.n := Trans.iw_n))

macro "have_hM_4" : tactic => `(tactic| (
    have hM : WalkAx I := walkAx_interiorModel hQ))

macro "have_hlm" : tactic => `(tactic| (
    have hlm : J.left.m = J.m₁ := rfl))

macro "have_hm2_3" : tactic => `(tactic| (
    have hm2 : c₂.nreg 120016 = C.m := by rwd [R₂, hq.m, hv.m]
    by_cases hlt : tj C (w - 6) < C.m))

macro "have_hp_2" : tactic => `(tactic| (
    have hp' : p = 2 * C.m + 6 := by omega
    subst hp'))

macro "have_hrm" : tactic => `(tactic| (
    have hrm : J.right.m = J.m₂ := rfl))

macro "have_k0" : tactic => `(tactic| (
    have k0 := (E.hK.fix hI).1))

macro "have_q02" : tactic => `(tactic| (
    have q02 : c₅.nreg 50202 = hc := by
      rwd [r₅, f₄.1, hc₃]
      simp only
      rwd [upd_other, f₂.1, r₁, h02]))

macro "intro_r_3" : tactic => `(tactic| (
    intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [chainHL, List.mem_cons, List.not_mem_nil, or_false]; omega))

macro "obtain___2" : tactic => `(tactic| (
    obtain ⟨_, _, _, _, _⟩ := a
    obtain ⟨_, _, _, _, _⟩ := b
    simp_all))

macro "obtain_hfm" : tactic => `(tactic| (
    obtain ⟨hfm, hfn, hfr⟩ := hfix
    have hK := hA.hK.fix hI
    have om : ∀ r, IFix r → OutL r := by grind))

macro "obtain_r₂" : tactic => `(tactic| (
    obtain ⟨r₂, hr₂, hcl⟩ := hM.clean p hp t ht.1.le ht.2))

macro "rcases_not_mem_dom_iff" : tactic => `(tactic| (
    rcases (Merge.not_mem_dom_iff C (by grind)).1 hwD with h | h))

macro "rcases_k" : tactic => `(tactic| (
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl))

macro "rcases_lt_or_gt_of_ne" : tactic => `(tactic| (
    rcases lt_or_gt_of_ne (hno c hc z hz (hmid z hzD (hcl hzU) h1 h2) q (mem_connectedComponentIn hqf)) with h3 | h3))

macro "refine_ifF_5" : tactic => `(tactic| (
    refine (FRS.ifF a2 ?_).mono le_rfl (fun _ h => h)))

macro "refine_spec_ifLtR_true" : tactic => `(tactic| (
    refine spec_ifLtR_true (by grind) ?_
    exec_block))

macro "refine_spec_instr" : tactic => `(tactic| (
    refine spec_instr (auto Exec.constN ‹WordsBounded _ _›) fun _ => ?_))

macro "refine_spec_seq_6" : tactic => `(tactic| (
    refine spec_seq ⟨c1, 2, e1, spec_seq ⟨c2, 2, e2, spec_seq ⟨c3, 2, e3, ?_⟩⟩⟩))

macro "refine_auto" : tactic => `(tactic| (
    refine ⟨_, _, auto .ifLtN_true _ (Exec.copyN e₂.wb_right _ _),
      by omega, ?_, by grind⟩
    all_goals grind [tci]))

macro "refine_i_2" : tactic => `(tactic| (
    refine ⟨i, hi, ?_⟩))

macro "refine_k_2" : tactic => `(tactic| (
    refine ⟨k, hk, ?_⟩))

macro "refine_rfl_2" : tactic => `(tactic| (
    refine ⟨rfl, ?_, ?_, by grind, rfl⟩ <;> config_simp))

macro "refine_rfl_3" : tactic => `(tactic| (
    refine ⟨rfl, ?_, ?_⟩))

macro "right_inl" : tactic => `(tactic| (
    right; left; exact ⟨by nlinarith, Or.inl (by nlinarith)⟩))

macro "rw_auto_3" : tactic => `(tactic| (
    rw [auto Nat.mod_eq_sub_mod, auto Nat.mod_eq_of_lt]))

macro "rw_e_3" : tactic => `(tactic| (
    rw [e']; simp [regB, regI, upd, h]))

macro "rw_e_4" : tactic => `(tactic| (
    rw [e']; simp [regB, regI, upd, hq]))

macro "rw_e₃" : tactic => `(tactic| (
    rw [e₃]; simp [regB, regI, upd, h]))

macro "rw_hc6" : tactic => `(tactic| (
    rw [hc6]; show regB c₅.nmem faceRead c₅.nreg fEE = _
    rw [v6EE, c5AB, c5SB, c5J, hm5, hsj]; grind))

macro "rw_hc6_2" : tactic => `(tactic| (
    rw [hc6]; show regB c₅.nmem faceRead c₅.nreg fEH = _
    rw [v6EH, c5AB, c5SB, c5J, hm5, hsj]; grind))

macro "rw_hc6_3" : tactic => `(tactic| (
    rw [hc6]; show regB c₅.nmem faceRead c₅.nreg fSE = _
    rw [v6SE, c5AB, c5SB, c5J, hm5, hsj]; grind))

macro "rw_hc6_4" : tactic => `(tactic| (
    rw [hc6]; show regB c₅.nmem faceRead c₅.nreg fSH = _
    rw [v6SH, c5AB, c5SB, c5J, hm5, hsj]; grind))

macro "set_b" : tactic => `(tactic| (
    set b := W.vtx ((p + 1) % W.n) with hb))

macro "set_f" : tactic => `(tactic| (
    set f : ℕ → ℝ × ℝ := fun j => (M.key Q (N.arc j).s, M.key Q (N.arc j).e)))

macro "simp_upd_3" : tactic => `(tactic| (
    simp only [upd]
    rwd [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right]))

