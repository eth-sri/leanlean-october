import AnalyticESC.Example

noncomputable section
namespace Challenge
open Set Metric MeasureTheory Filter Topology

theorem audit_example_sesc : ∃ ε > 0, (∀ i, InClass ε (exampleMaps i)) ∧ SESC exampleMaps :=
  ⟨_, by norm_num, fun i => exS.cls [i] (by simp), ex_sesc⟩

variable {N : ℕ}

theorem od {P : (Fin N → ℂ → ℂ) → Prop} (h : ∀ {f e c K m}, Sys f e c K m → Sep f → (2 ≤ N → ¬ Fix f) → P f) :
    ∃ U : Set (Fin N → ℂ → ℂ), (∀ f ∈ U, InUnionClass f ∧ P f) ∧
      (∀ f ∈ U, ∃ r > 0, ∀ g, InUnionClass g → d2 f g < r → g ∈ U) ∧
      ∀ f, InUnionClass f → ∀ r > 0, ∃ g ∈ U, d2 f g < r := by
  refine ⟨{f | InUnionClass f ∧ Sep f ∧ (2 ≤ N → ¬ Fix f)}, fun f ⟨hf, h1, h2⟩ => ⟨hf, ?_⟩, fun f ⟨⟨e, he, hf⟩, h1, h2⟩ => ?_, fun f ⟨e, he, hf⟩ r hr => ?_⟩
  · obtain ⟨e, he, hf⟩ := hf
    obtain ⟨c, K, m, S⟩ := exSys he hf
    grind
  · obtain ⟨c, K, m, S⟩ := exSys he hf
    obtain ⟨r, h0, hr⟩ := S.op h1 h2
    grind
  · obtain ⟨c, K, m, S⟩ := exSys he hf
    exact S.de hr

theorem audit_sesc_open_dense : ∃ U : Set (Fin N → ℂ → ℂ), (∀ f ∈ U, InUnionClass f ∧ SESC f) ∧
      (∀ f ∈ U, ∃ r > 0, ∀ g, InUnionClass g → d2 f g < r → g ∈ U) ∧
      ∀ f, InUnionClass f → ∀ r > 0, ∃ g ∈ U, d2 f g < r :=
  od fun S h _ => S.sesc h

variable (hM : RapaportMeasureStatement) (hS : RapaportSetStatement)

include hM hS in
theorem audit_dim_open_dense (hN : 2 ≤ N) : ∃ U : Set (Fin N → ℂ → ℂ), (∀ f ∈ U, InUnionClass f ∧ DimEquality f) ∧
      (∀ f ∈ U, ∃ r > 0, ∀ g, InUnionClass g → d2 f g < r → g ∈ U) ∧
      ∀ f, InUnionClass f → ∀ r > 0, ∃ g ∈ U, d2 f g < r :=
  od fun S h h' => let ⟨a, ha, h1⟩ := S.sesc h; S.dimEq hM hS ⟨0, by omega⟩ (h' hN) ⟨a, ha, .of_forall h1⟩

variable {ε : ℝ} (hε : 0 < ε) (f : Fin N → ℂ → ℂ) (hf : ∀ i, InClass ε (f i))

include hε hf

include hM hS in
theorem audit_dim_of_esc (hN : 0 < N) (hnd : ¬ ∃ x, attractor f = {x}) (hesc : ESC f) : DimEquality f := by
  obtain ⟨c, K, m, S⟩ := exSys hε hf
  exact S.dimEq hM hS ⟨0, hN⟩ (mt (S.att ⟨0, hN⟩) hnd) hesc

theorem audit_conj_similarity (i : Fin N) : ∃ g, IsAnalyticCoord g ∧ (∀ x ∈ I, deriv g x ≠ 0) ∧
      ∃ lam t : ℝ, lam ≠ 0 ∧ |lam| < 1 ∧ ∀ x ∈ I, g (f i x).re = lam * g x + t := by
  obtain ⟨c, K, m, S⟩ := exSys hε fun _ : Fin 1 => hf i
  obtain ⟨g, hg, h0, lam, t, h⟩ := S.lin (fun _ => 0) fun v x _ => by rw [Subsingleton.elim v]
  tauto

variable (hd : NonzeroDerivatives f)

theorem audit_sesc_of_dualProj
    (hfin : ∀ n, ∀ i j : Fin n → Fin N, i ≠ j → 0 < ⨆ x : I, ‖dualProjFin f hd (List.ofFn i) x - dualProjFin f hd (List.ofFn j) x‖)
    (hinf : ∀ i j : ℕ → Fin N, i ≠ j → 0 < ⨆ x : I, ‖dualProjInf f hd i x - dualProjInf f hd j x‖) : SESC f := by
  obtain ⟨c, K, m, S⟩ := exSys hε hf
  exact S.sesc' hinf

theorem audit_example_criterion (hN : 2 ≤ N) {α : ℝ} (hα : 0 < α) (hc : 1 - cmax ε f ≠ 0)
    (hsep : ∀ i j : Fin N, i ≠ j → ∃ x : I, α ≤ ‖nonlin (f i) x (hd i [] x) - nonlin (f j) x (hd j [] x)‖) :
    0 < beta f hd ∧ (divide (2 * beta f hd * cmax ε f) (1 - cmax ε f) hc < α →
      (∀ n, ∀ i j : Fin n → Fin N, i ≠ j → 0 < ⨆ x : I, ‖dualProjFin f hd (List.ofFn i) x - dualProjFin f hd (List.ofFn j) x‖) ∧
      (∀ i j : ℕ → Fin N, i ≠ j → 0 < ⨆ x : I, ‖dualProjInf f hd i x - dualProjInf f hd j x‖) ∧ SESC f) := by
  obtain ⟨c, K, m, S⟩ := exSys hε hf
  have hm i (z : closure (nbhd ε)) := (hf i).6 z z.2
  have b i x (hx : x ∈ I) : ‖deriv (f i) x‖ ≤ cmax ε f ∧ ‖Q (f i) x‖ ≤ beta f hd :=
    ⟨le_ciSup_of_le (finite_range _).bddAbove i (le_ciSup_of_le ⟨1, forall_mem_range.2 fun z => (hm i z).le⟩ ⟨x, subset_closure (S.nb hx)⟩ le_rfl),
      le_ciSup_of_le ⟨_ , forall_mem_range.2 fun x => Real.iSup_le (fun i => (S.b i x (S.nb x.2)).2.2) (mul_nonneg (sub_pos.2 S.c1).le S.K0)⟩
        ⟨x, hx⟩ (le_ciSup_of_le (finite_range _).bddAbove i le_rfl)⟩
  obtain ⟨x, hx⟩ := hsep ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  have b0 : 0 < beta f hd := by linarith [hx.trans (norm_sub_le_of_le (b _ x x.2).2 (b _ x x.2).2)]
  refine ⟨b0, fun h => ?_⟩
  have B0 := div_nonneg b0.le (sub_pos.2 (lt_of_le_of_ne (Real.iSup_le (fun i => Real.iSup_le (fun z => (hm i z).le) zero_le_one)
    zero_le_one) (sub_ne_zero.1 hc).symm)).le
  have b i x hx := And.intro (b i x hx).1 ((b i x hx).2.trans_eq (mul_div_cancel₀ _ hc).symm)
  have sp i j hij : ∃ x ∈ I, 2 * (cmax ε f * (beta f hd / (1 - cmax ε f))) < ‖Q (f i) x - Q (f j) x‖ :=
    let ⟨x, hx⟩ := hsep i j hij; ⟨x, x.2, lt_of_lt_of_le (by convert h
                                                             rw [divide]
                                                             ring) hx⟩
  have h1 v w hvw := S.critH (v := v) (w := w) b B0 sp hvw
  refine ⟨fun n i j hij => ?_, h1, S.sesc' h1⟩
  simp_rw [S.fin]
  simpa [C] using S.crit b sp (g := 0) (g' := 0) analyticOnNhd_const analyticOnNhd_const fun _ _ => by simpa fun _ _ => by simpa (by simp) (List.reverse_injective.ne (List.ofFn_injective.ne hij))

variable (hnd : ¬ ∃ x, attractor f = {x})

include hnd

theorem audit_conj_iff : ConjSelfSimilar (fun i (x : ℝ) => (f i x).re) ↔
      ∀ i j : ℕ → Fin N, ∀ x : I, dualProjInf f hd i x = dualProjInf f hd j x := by
  obtain ⟨c, K, m, S⟩ := exSys hε hf
  refine ⟨fun ⟨g, hg, lam, t, h⟩ v w x => S.cnj hg h v w x.2, fun h => ?_⟩
  obtain h' | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin N)
  exact ⟨id, ⟨analyticOnNhd_id, injOn_id _⟩, 0, 0, h'.elim⟩
  · obtain ⟨g, hg, -, h⟩ := S.lin (fun _ => i) fun v x hx => h v _ ⟨x, hx⟩
    exact ⟨g, hg, h⟩

theorem audit_subconj_iff : (∃ (m : ℕ) (i j : Fin m → Fin N), i ≠ j ∧
      ConjSelfSimilar ![fun x : ℝ => (comp f (List.ofFn i) x).re, fun x : ℝ => (comp f (List.ofFn j) x).re]) ↔
      ∃ (m : ℕ) (hm : 0 < m) (i j : Fin m → Fin N), i ≠ j ∧
        ∀ x : I, dualProjInf f hd (periodic hm i) x = dualProjInf f hd (periodic hm j) x := by
  obtain ⟨c, K, m, S⟩ := exSys hε hf
  constructor
  · rintro ⟨n, i, j, hij, h⟩
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => hij (by subst h
                                                           exact Subsingleton.elim _ _)
    refine ⟨n, hn, i ∘ Fin.rev, j ∘ Fin.rev, Fin.rev_surjective.injective_comp_right.ne hij, (S.sub hn _ _).1 ?_⟩
    rwa [rv, rv, Function.comp_assoc, Function.comp_assoc, Fin.rev_involutive.comp_self]
  · rintro ⟨n, hn, i, j, hij, h⟩
    refine ⟨n, i ∘ Fin.rev, j ∘ Fin.rev, Fin.rev_surjective.injective_comp_right.ne hij, ?_⟩
    rw [← rv, ← rv]
    exact (S.sub hn i j).2 h
