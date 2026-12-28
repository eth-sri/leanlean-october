module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseDegPos
public import Chazelle.Core.FuseMath

/-!
# The degree of the revised fusion, part 3: pieces and the one-region-per-piece argument

Let `J` be a junction, `C = J.whole`, `S' = J.fusion S₁ S₂ ∪ glueChords J`, and let a *piece* be a
stretch of the walk `W` of `C` agreeing with the walk `W'` of a side chain `C'` (`PieceAt`).

* `chord_transfer`: a chord of `Sᵢ` attached at a position of a piece gives a chord of `S'`
  attached at the same offset and contained in it (the fused chord at its endpoint, or a shared
  chord).
* `one_piece`: **the positions of one region `R` of `S'` inside a piece all face one region of
  `Sᵢ`** — a chord of `Sᵢ` separating two of them would give a chord of `S'` separating them.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft TouchesIn)
open Chazelle.Visibility (rayPt)
open Chazelle.Geometry (lerp)
open WalkEmbed FuseMath

namespace FuseDeg

variable {C' : Chain} {Si S' : Set (Set Point)} {g g' L d d₁ d₂ d₀ D : ℕ} {t t₁ t₂ x y t₀ : ℝ}
  {c f R U₁ U₂ U : Set Point} {M : Model} {Q : Polygon}

variable (J : Merge.Junction)

/-- **A piece**: the walk of `C` from vertex `g` and the walk of the side chain `C'` from vertex
`g'` agree along `L` edges, and counted edges of the first are counted edges of the second. -/
def PieceAt (C' : Chain) (g g' L : ℕ) : Prop :=
  g < J.whole.model.W.n ∧ g' < C'.model.W.n ∧ L < J.whole.model.W.n ∧
    L ≤ C'.model.W.n ∧ Agree J.whole.model.W C'.model.W g g' L ∧
    ∀ d, d < L → J.whole.model.counted ((g + d) % J.whole.model.W.n) →
      C'.model.counted ((g' + d) % C'.model.W.n)

/-- **Chord transfer along an agreement**: a chord of `Sᵢ` attached at an offset of an agreeing
stretch gives a chord of `S'` attached at the same offset of the walk of `C` and contained in
it. -/
theorem chord_transfer (hP : J.P.Simple) (hP' : C'.P.Simple)
 (hsub : Si ⊆ C'.augChords)
    (hend : ∀ c ∈ Si, (Merge.lend c ≠ J.shared → ∃ e ∈ S', Merge.lend c ∈ e ∧ e ⊆ c) ∧
      (Merge.rend c ≠ J.shared → ∃ e ∈ S', Merge.rend c ∈ e ∧ e ⊆ c))
    (hends : ∀ c ∈ Si, Merge.lend c ∉ J.whole.dom ∧ Merge.rend c ∉ J.whole.dom)
    (hshared : J.sharedChords ⊆ S')
 (hA : Agree J.whole.model.W C'.model.W g g' L)
 (hd : d < L) (ht : 0 ≤ t) (ht1 : t < 1) (hdt : 0 < d + t)
 (hcS : c ∈ Si)
    (hc : C'.model.W.SideAttach c ((g' + d) % C'.model.W.n) t) :
    ∃ f ∈ S', J.whole.model.W.SideAttach f ((g + d) % J.whole.model.W.n) t ∧
      f ⊆ c := by
  set W := J.whole.model.W with hW
  set_W
  set p' := (g' + d) % W'.n
  set q := W'.sidePt p' t
  have hq : q ∈ c := hc.2.2.2.1
  have hqd : q ∉ C'.dom := (walkAx_chainModel hP').trace _ hc.1 t ht ht1.le
  obtain ⟨y, a, b, hH, hy, hceq, hl, hr⟩ := Merge.augChords_spec (hsub hcS)
  have hqe : q = (a, y) ∨ q = (b, y) := by
    have hq' := hq
    rw [hceq] at hq'
    obtain ⟨hq2, hqa, hqb⟩ := hq'
    rcases_lt_or_eq
  have hpt : W.sidePt ((g + d) % W.n) t = q := hA.sidePt_eq hd t
  by_cases hv : q = J.shared
  · obtain ⟨r, hr0, hsec⟩ := hc.2.2.2.2
    have hab := hH.lt
    obtain ⟨σ, hσ, hdir, hsubc⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        sideLeft W' p' t (rayPt q σ 1) ∧ J.whole.shoot q σ ⊆ c := by
      set ε := min (r / 2) ((b - a) / 2) with hε
      have_hε0_3
      rcases hqe with hqa | hqb
      · refine ⟨1, Or.inl rfl, (sideLeft_rayPt hε0).1 (hsec _ ?_ ?_ ?_), ?_⟩
        · grind [Visibility.hseg]
        · grind
        · rw [dist_rayPt _ (Or.inl rfl) hε0.le]; grind
        · rw [hqa, hceq]
          exact auto Merge.shoot_subset_pos J.whole
      · refine ⟨-1, Or.inr rfl, (sideLeft_rayPt hε0).1 (hsec _ ?_ ?_ ?_), ?_⟩
        · grind [Visibility.hseg]
        · grind
        · rw [dist_rayPt _ (Or.inr rfl) hε0.le]; grind
        · rw [hqb, hceq]
          exact auto Merge.shoot_subset_neg J.whole
    have_hvq
    refine ⟨_, hshared ⟨σ, hσ, hfree, rfl⟩, hAt, ?_⟩
    show J.whole.shoot (J.whole.vertex J.m₁) σ ⊆ c
    grind
  · obtain ⟨hL, hR⟩ := hend _ hcS
    rcases hqe with hqa | hqb
    · obtain ⟨e, he, hqe, hec⟩ := auto hL
      rw [hl, ← hqa] at hqe
      exact ⟨e, he, auto hA.sideAttach_subset, hec⟩
    · obtain ⟨e, he, hqe, hec⟩ := auto hR
      rw [hr, ← hqb] at hqe
      exact ⟨e, he, auto hA.sideAttach_subset, hec⟩


section
variable (hM : WalkAx M)
include hM

/-- The endpoints of an admissible chord are its only points off the domain. -/
theorem seg_end (hc : c ∈ M.Adm) :
    ∃ u w, c = Chazelle.segment u w ∧ ∀ z ∈ c, z ∉ M.D → z = u ∨ z = w := by
  obtain ⟨u, w, -, hcuw, -, hopc, -⟩ := hM.ends c hc
  refine ⟨u, w, hcuw, fun z hz hzD => ?_⟩
  rw [hcuw] at hz
  obtain_s_4
  rcases hs0.lt_or_eq with h0 | h0
  · grind
  · left; rw [← h0, Geometry.lerp_zero]

/-- An admissible chord contained in another and containing both of its endpoints is equal to
it. -/
theorem eq_of_ends (hf : f ∈ M.Adm)
    (hfc : f ⊆ c) {u w : Point} (hcuw : c = Chazelle.segment u w) (hu : u ∈ f) (hw : w ∈ f) :
    f = c := by
  obtain ⟨a, b, -, hfab, -⟩ := hM.ends f hf
  refine le_antisymm hfc ?_
  rw [hcuw]
  exact Geometry.segment_subset_of_convex (hfab ▸ Geometry.segment_convex a b) hu hw

end

section
variable (hP : J.P.Simple) (hP' : C'.P.Simple)
include hP hP'

/-- **The core of `one_piece`**: no chord of `Sᵢ` separates the side positions of two non-cut
positions of a piece faced by one region of `S'`. -/
theorem one_piece_core
    (hSi : C'.model.ChordFamily Q Si)
    (hS'A : S' ⊆ J.whole.model.Adm) (hS' : S'.Finite)
    (hend : ∀ c ∈ Si, (Merge.lend c ≠ J.shared → ∃ e ∈ S', Merge.lend c ∈ e ∧ e ⊆ c) ∧
      (Merge.rend c ≠ J.shared → ∃ e ∈ S', Merge.rend c ∈ e ∧ e ⊆ c))
    (hends : ∀ c ∈ Si, Merge.lend c ∉ J.whole.dom ∧ Merge.rend c ∉ J.whole.dom)
    (hshared : J.sharedChords ⊆ S')
 (hpc : PieceAt J C' g g' L)
    (hR : R ∈ J.whole.model.regions S')
 (hd₁ : d₁ < L) (hd₂ : d₂ < L) (ht₁ : t₁ ∈ Ioo 0 1)
    (ht₂ : t₂ ∈ Ioo 0 1) (hlt : d₁ + t₁ < d₂ + t₂)
    (hc₁ : ¬ J.whole.model.IsCut S' (((g + d₁) % J.whole.model.W.n : ℕ) + t₁))
    (hc₂ : ¬ J.whole.model.IsCut S' (((g + d₂) % J.whole.model.W.n : ℕ) + t₂))
    (hf₁ : J.whole.model.Faces ((g + d₁) % J.whole.model.W.n) t₁ R)
    (hf₂ : J.whole.model.Faces ((g + d₂) % J.whole.model.W.n) t₂ R)
 (hc : c ∈ Si)
    (hsep : C'.model.Separates c (((g' + d₁) % C'.model.W.n : ℕ) + t₁)
      (((g' + d₂) % C'.model.W.n : ℕ) + t₂)) : False := by
  obtain ⟨hg, hg', hLn, hLn', hA, -⟩ := hpc
  set_M
  have hM' : WalkAx M' := walkAx_chainModel hP'
  set n := M.W.n with hn_def
  set n' := M'.W.n with hn'_def
  have_hn_5
  have hkey : ∀ {N p : ℕ}, p < N → ∀ {t : ℝ}, 0 ≤ t → t < 1 →
      0 ≤ p + t ∧ p + t < N := by
    intro N p hp t ht ht1
    have : (p : ℝ) + 1 ≤ N := by exact_mod_cast hp
    grind
  have_hLR
  have hdL : ∀ {d : ℕ} {t : ℝ}, 0 ≤ t → d + t < d₂ + t₂ → d < L := fun {d t} ht h => by
    have h' := hLR hd₂ ht₂.2
    have : (d : ℝ) < L := by linarith
    exact_mod_cast this
  set k₁ := ((g + d₁) % n : ℕ) + t₁ with hk₁
  set k₂ := ((g + d₂) % n : ℕ) + t₂ with hk₂
  set k₁' := ((g' + d₁) % n' : ℕ) + t₁ with hk₁'
  set k₂' := ((g' + d₂) % n' : ℕ) + t₂ with hk₂'
  have ho₁ : off n g k₁ = d₁ + t₁ := auto off_key hg _ ht₁.1.le ht₁.2
  have ho₂ : off n g k₂ = d₂ + t₂ := auto off_key hg _ ht₂.1.le ht₂.2
  have ho₁' : off n' g' k₁' = d₁ + t₁ := auto off_key hg' _ ht₁.1.le ht₁.2
  have ho₂' : off n' g' k₂' = d₂ + t₂ := auto off_key hg' _ ht₂.1.le ht₂.2
  have hK₁ := hkey (Nat.mod_lt (g + d₁) hn) ht₁.1.le ht₁.2
  have hK₂ := hkey (Nat.mod_lt (g + d₂) hn) ht₂.1.le ht₂.2
  have hK₁' := hkey (Nat.mod_lt (g' + d₁) hn') ht₁.1.le ht₁.2
  have hK₂' := hkey (Nat.mod_lt (g' + d₂) hn') ht₂.1.le ht₂.2
  -- the side positions are not cuts of `Sᵢ`
  have hnc : ∀ {d : ℕ} {t : ℝ}, d < L → t ∈ Ioo 0 1 →
      ¬ M.IsCut S' (((g + d) % n : ℕ) + t) → ¬ M'.IsCut Si (((g' + d) % n' : ℕ) + t) := by
    rintro d t hd ht hnc ⟨c₀, hc₀, p₀, t₀, hA₀, hk₀⟩
    obtain ⟨hp, htt⟩ := Chazelle.Chain.sideKey_inj ht.1.le ht.2 hA₀.2.1 hA₀.2.2.1 hk₀
    rw [← hp, ← htt] at hA₀
    obtain ⟨f, hf, hAf, -⟩ := chord_transfer J hP hP' hSi.2.1 hend hends hshared hA hd ht.1.le
      ht.2 (by have := ht.1; positivity) hc₀ hA₀
    exact hnc ⟨f, hf, _, t, hAf, rfl⟩
  have hnc₁ := hnc hd₁ ht₁ hc₁
  have hnc₂ := hnc hd₂ ht₂ hc₂
  -- the case of a chord of `Sᵢ` with an end strictly between the two positions
  have inside : ∀ {pa pb : ℕ} {ta tb : ℝ}, M'.W.SideAttach c pa ta → M'.W.SideAttach c pb tb →
      M'.W.sidePt pa ta ≠ M'.W.sidePt pb tb →
      (sideInArc (pa + ta) (pb + tb) k₁' ↔ ¬ sideInArc (pa + ta) (pb + tb) k₂') →
      (d₁ : ℝ) + t₁ < off n' g' (pa + ta) → off n' g' (pa + ta) < d₂ + t₂ → False := by
    intro pa pb ta tb hA' hB' hne hiff h1 h2
    set dA := dOf n' g' pa with hdA
    have hpa : (g' + dA) % n' = pa := add_dOf hg' hA'.1
    have hoA : off n' g' (pa + ta) = dA + ta := off_key' hg' hA'.1 hA'.2.1 hA'.2.2.1
    rw [hoA] at h1 h2
    have hdAL := hdL hA'.2.1 h2
    have hA'' : M'.W.SideAttach c ((g' + dA) % n') ta := by grind
    have hdA0 : 0 < dA + ta := by linarith [ht₁.1, (Nat.cast_nonneg d₁ : (0 : ℝ) ≤ d₁)]
    obtain ⟨f, hf, hAf, hfc⟩ := auto chord_transfer J hP hP' hSi.2.1 hend hends hshared hA hdAL
      hA'.2.1 hA'.2.2.1
    obtain ⟨pf, tf, hBf, hBfne⟩ := hM.other_attach (hS'A hf) hAf
    have hoA_W : off n g (((g + dA) % n : ℕ) + ta) = dA + ta :=
      auto off_key hg _ hA'.2.1 hA'.2.2.1
    have hKA := hkey (Nat.mod_lt (g + dA) hn) hA'.2.1 hA'.2.2.1
    have hKF := hkey hBf.1 hBf.2.1 hBf.2.2.1
    have hofk := off_key' hg hBf.1 hBf.2.1 hBf.2.2.1
    -- the other end of `f` is outside the interval of the two positions
    have hof : off n g (pf + tf) < d₁ + t₁ ∨ d₂ + t₂ < off n g (pf + tf) := by
      by_contra hno
      push Not at hno
      obtain ⟨hlo, hhi⟩ := hno
      have hf1 : pf + tf ≠ k₁ := fun h => hc₁ ⟨f, hf, pf, tf, hBf, h.symm⟩
      have hf2 : pf + tf ≠ k₂ := fun h => hc₂ ⟨f, hf, pf, tf, hBf, h.symm⟩
      have hlo' : d₁ + t₁ < off n g (pf + tf) := lt_of_le_of_ne hlo fun h =>
        hf1 (auto off_inj (Nat.cast_nonneg g) hgR hKF.1 hKF.2 hK₁.1 hK₁.2)
      have hhi' : off n g (pf + tf) < d₂ + t₂ := lt_of_le_of_ne hhi fun h =>
        hf2 (auto off_inj (Nat.cast_nonneg g) hgR hKF.1 hKF.2 hK₂.1 hK₂.2)
      set dF := dOf n g pf with hdF
      have hpf : (g + dF) % n = pf := add_dOf hg hBf.1
      rw [hofk] at hlo' hhi'
      have hdFL := hdL hBf.2.1 hhi'
      have hBf' : M.W.SideAttach f ((g + dF) % n) tf := by grind
      have hdF1 : tf = 0 → 1 ≤ dF := by
        intro h0
        have : (0 : ℝ) < dF := by linarith [ht₁.1, (Nat.cast_nonneg d₁ : (0 : ℝ) ≤ d₁)]
        exact_mod_cast this
      have hBi : M'.W.SideAttach f ((g' + dF) % n') tf :=
        (hA.sideAttach_iff hn hn' hdFL hdF1 f).1 hBf'
      have hptF : M.W.sidePt ((g + dF) % n) tf = M'.W.sidePt ((g' + dF) % n') tf :=
        hA.sidePt_eq hdFL tf
      have hptA : M.W.sidePt ((g + dA) % n) ta = M'.W.sidePt ((g' + dA) % n') ta :=
        hA.sidePt_eq hdAL ta
      obtain ⟨u, w, hcuw, hends2⟩ := seg_end hM' (hSi.2.1 hc)
      have hzA := hends2 _ hA'.2.2.2.1 (hM'.trace pa hA'.1 ta hA'.2.1 hA'.2.2.1.le)
      have hzB := hends2 _ hB'.2.2.2.1 (hM'.trace pb hB'.1 tb hB'.2.1 hB'.2.2.1.le)
      have hzF := hends2 _ (hfc hBi.2.2.2.1)
        (hM'.trace _ hBi.1 tf hBi.2.1 hBi.2.2.1.le)
      have hAF : M'.W.sidePt pa ta ≠ M'.W.sidePt ((g' + dF) % n') tf := by
        grind
      have hBF : M'.W.sidePt pb tb = M'.W.sidePt ((g' + dF) % n') tf := by
        rcases hzA with h | h <;> grind <;> grind
        all_goals grind
      -- `f` contains both ends of `c`, so `f = c`
      have hAf' : M'.W.sidePt pa ta ∈ f := by
        rw [← hpa, ← hptA]; exact hAf.2.2.2.1
      have hFf := hBi.2.2.2.1
      have hfeq : f = c := by
        rcases hzA with h | h <;> rcases hzF with h'' | h''
        · grind
        · exact eq_of_ends hM (hS'A hf) hfc hcuw (h ▸ hAf') (h'' ▸ hFf)
        · exact eq_of_ends hM (hS'A hf) hfc hcuw (h'' ▸ hFf) (h ▸ hAf')
        grind
      rw [hfeq] at hBi
      obtain ⟨hpb, htb⟩ := hM'.attach_unique (hSi.2.1 hc) hB' hBi hBF
      have hoB : off n' g' (pb + tb) = dF + tf := by
        rw [hpb, htb]; exact auto off_key hg' _ hBi.2.1 hBi.2.2.1
      have hKA' := hkey hA'.1 hA'.2.1 hA'.2.2.1
      have hKB' := hkey hB'.1 hB'.2.1 hB'.2.2.1
      have hsame := auto off_same_side_in (Nat.cast_nonneg g') hg'R hKA'.1 hKA'.2 hKB'.1 hKB'.2
        hK₁'.1 hK₁'.2 hK₂'.1 hK₂'.2 (Chazelle.Core.WalkAx.key_ne_of_pt_ne hA' hB' hne)
      grind
    -- so `f` separates the two positions in the walk of `C`
    exact ((hM.eq_iff_not_separates hS'A hS' hR hR (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) ht₁ ht₂
      hc₁ hc₂ hf₁ hf₂).1 rfl) f hf (by
        refine ⟨(g + dA) % n, pf, ta, tf, hAf, hBf, Ne.symm hBfne, ?_⟩
        exact auto off_sep (Nat.cast_nonneg g) hgR hKA.1 hKA.2 hKF.1 hKF.2 hK₁.1 hK₁.2 hK₂.1 hK₂.2)
  obtain ⟨pa, pb, ta, tb, hA', hB', hne, hiff⟩ := hsep
  have hKA' := hkey hA'.1 hA'.2.1 hA'.2.2.1
  have hKB' := hkey hB'.1 hB'.2.1 hB'.2.2.1
  have hAB := Chazelle.Core.WalkAx.key_ne_of_pt_ne hA' hB' hne
  have hA1 : pa + ta ≠ k₁' := fun h => hnc₁ ⟨c, hc, pa, ta, hA', h.symm⟩
  have hA2 : pa + ta ≠ k₂' := fun h => hnc₂ ⟨c, hc, pa, ta, hA', h.symm⟩
  have hB1 : pb + tb ≠ k₁' := fun h => hnc₁ ⟨c, hc, pb, tb, hB', h.symm⟩
  have hB2 : pb + tb ≠ k₂' := fun h => hnc₂ ⟨c, hc, pb, tb, hB', h.symm⟩
  have hoffne : ∀ {x y : ℝ}, 0 ≤ x → x < n' → 0 ≤ y → y < n' → x ≠ y →
      off n' g' x ≠ off n' g' y := fun hx hxn hy hyn hxy h =>
    hxy (auto off_inj (Nat.cast_nonneg g'))
  by_cases hin : d₁ + t₁ < off n' g' (pa + ta) ∧ off n' g' (pa + ta) < d₂ + t₂
  · exact inside hA' hB' hne hiff hin.1 hin.2
  by_cases hin' : d₁ + t₁ < off n' g' (pb + tb) ∧ off n' g' (pb + tb) < d₂ + t₂
  · refine inside hB' hA' (Ne.symm hne) ?_ hin'.1 hin'.2
    rw [sideInArc_compl (Ne.symm hAB) (Ne.symm hB1) (Ne.symm hA1),
      sideInArc_compl (Ne.symm hAB) (Ne.symm hB2) (Ne.symm hA2)]
    grind
  have hA1' := hoffne hKA'.1 hKA'.2 hK₁'.1 hK₁'.2 hA1
  have hA2' := hoffne hKA'.1 hKA'.2 hK₂'.1 hK₂'.2 hA2
  have hB1' := hoffne hKB'.1 hKB'.2 hK₁'.1 hK₁'.2 hB1
  have hB2' := hoffne hKB'.1 hKB'.2 hK₂'.1 hK₂'.2 hB2
  rw [ho₁'] at hA1' hB1'
  rw [ho₂'] at hA2' hB2'
  have hsame := auto off_same_side (Nat.cast_nonneg g') hg'R hKA'.1 hKA'.2 hKB'.1 hKB'.2
    hK₁'.1 hK₁'.2 hK₂'.1 hK₂'.2 hAB _
    (by
      rw [ho₁', ho₂']
      by_contra h; push Not at h
      exact hin ⟨by grind, lt_of_le_of_ne h.2 hA2'⟩)
    (by
      rw [ho₁', ho₂']
      by_contra h; push Not at h
      exact hin' ⟨by grind, lt_of_le_of_ne h.2 hB2'⟩)
  grind


/-- A non-cut position of a piece has a non-cut side position. -/
theorem side_not_cut
    (hsub : Si ⊆ C'.augChords)
    (hend : ∀ c ∈ Si, (Merge.lend c ≠ J.shared → ∃ e ∈ S', Merge.lend c ∈ e ∧ e ⊆ c) ∧
      (Merge.rend c ≠ J.shared → ∃ e ∈ S', Merge.rend c ∈ e ∧ e ⊆ c))
    (hends : ∀ c ∈ Si, Merge.lend c ∉ J.whole.dom ∧ Merge.rend c ∉ J.whole.dom)
    (hshared : J.sharedChords ⊆ S')
 (hA : Agree J.whole.model.W C'.model.W g g' L)
 (hd : d < L) (ht : t ∈ Ioo 0 1)
    (hnc : ¬ J.whole.model.IsCut S' (((g + d) % J.whole.model.W.n : ℕ) + t)) :
    ¬ C'.model.IsCut Si (((g' + d) % C'.model.W.n : ℕ) + t) := by
  rintro ⟨c₀, hc₀, p₀, t₀, hA₀, hk₀⟩
  obtain ⟨hp, htt⟩ := Chazelle.Chain.sideKey_inj ht.1.le ht.2 hA₀.2.1 hA₀.2.2.1 hk₀
  rw [← hp, ← htt] at hA₀
  obtain ⟨f, hf, hAf, -⟩ := auto chord_transfer J hP hP' hsub hend hends hshared hA hd ht.1.le
    ht.2
  exact hnc ⟨f, hf, _, t, hAf, rfl⟩

end

theorem separates_symm (h : M.Separates c x y) :
    M.Separates c y x := by
  grind [Model.Separates]

/-- **One region of `Sᵢ` per piece**: two non-cut positions of a piece faced by one region of
`S'` have side positions facing one region of `Sᵢ`. -/
theorem one_piece (hP : J.P.Simple) (hP' : C'.P.Simple)
 (hSi : C'.model.ChordFamily Q Si)
    (hS'A : S' ⊆ J.whole.model.Adm) (hS' : S'.Finite)
    (hend : ∀ c ∈ Si, (Merge.lend c ≠ J.shared → ∃ e ∈ S', Merge.lend c ∈ e ∧ e ⊆ c) ∧
      (Merge.rend c ≠ J.shared → ∃ e ∈ S', Merge.rend c ∈ e ∧ e ⊆ c))
    (hends : ∀ c ∈ Si, Merge.lend c ∉ J.whole.dom ∧ Merge.rend c ∉ J.whole.dom)
    (hshared : J.sharedChords ⊆ S')
 (hpc : PieceAt J C' g g' L)
    (hR : R ∈ J.whole.model.regions S')
 (hd₁ : d₁ < L) (hd₂ : d₂ < L) (ht₁ : t₁ ∈ Ioo 0 1)
    (ht₂ : t₂ ∈ Ioo 0 1)
    (hc₁ : ¬ J.whole.model.IsCut S' (((g + d₁) % J.whole.model.W.n : ℕ) + t₁))
    (hc₂ : ¬ J.whole.model.IsCut S' (((g + d₂) % J.whole.model.W.n : ℕ) + t₂))
    (hf₁ : J.whole.model.Faces ((g + d₁) % J.whole.model.W.n) t₁ R)
    (hf₂ : J.whole.model.Faces ((g + d₂) % J.whole.model.W.n) t₂ R)
 (hU₁ : U₁ ∈ C'.model.regions Si)
    (hU₂ : U₂ ∈ C'.model.regions Si)
    (hg₁ : C'.model.Faces ((g' + d₁) % C'.model.W.n) t₁ U₁)
    (hg₂ : C'.model.Faces ((g' + d₂) % C'.model.W.n) t₂ U₂) : U₁ = U₂ := by
  refine ((walkAx_chainModel hP').eq_iff_not_separates hSi.2.1 hSi.1 hU₁ hU₂ (Nat.mod_lt _ (by rw [WalkEmbed.cm_n]; omega))
    (Nat.mod_lt _ (by rw [WalkEmbed.cm_n]; omega)) ht₁ ht₂ (side_not_cut J hP hP' hSi.2.1 hend hends hshared hpc.2.2.2.2.1 hd₁ ht₁ hc₁) (side_not_cut J hP hP' hSi.2.1 hend hends hshared hpc.2.2.2.2.1 hd₂ ht₂ hc₂) hg₁ hg₂).2 fun c hc hsep => ?_
  rcases lt_trichotomy (d₁ + t₁) (d₂ + t₂) with h | h | h
  · exact one_piece_core J hP hP' hSi hS'A hS' hend hends hshared hpc hR hd₁ hd₂ ht₁ ht₂ h
      hc₁ hc₂ hf₁ hf₂ hc hsep
  · obtain ⟨rfl, rfl⟩ := Chazelle.Chain.sideKey_inj ht₁.1.le ht₁.2 ht₂.1.le ht₂.2 h
    grind [Model.Separates]
  · exact one_piece_core J hP hP' hSi hS'A hS' hend hends hshared hpc hR hd₂ hd₁ ht₂ ht₁ h
      hc₂ hc₁ hf₂ hf₁ hc (separates_symm hsep)


/-- The data of one side of the junction used by the piece arguments. -/
structure SideOK (C' : Chain) (Q : Polygon) (Si S' : Set (Set Point)) : Prop where
  simple : C'.P.Simple
  fam : C'.model.ChordFamily Q Si
  endm : ∀ c ∈ Si, (Merge.lend c ≠ J.shared → ∃ e ∈ S', Merge.lend c ∈ e ∧ e ⊆ c) ∧
    (Merge.rend c ≠ J.shared → ∃ e ∈ S', Merge.rend c ∈ e ∧ e ⊆ c)
  ends : ∀ c ∈ Si, Merge.lend c ∉ J.whole.dom ∧ Merge.rend c ∉ J.whole.dom
  shared : J.sharedChords ⊆ S'
  adm : S' ⊆ J.whole.model.Adm
  fin : S'.Finite

section
variable (hP : J.P.Simple) (hS : SideOK J C' Q Si S') (hpc : PieceAt J C' g g' L)
  (hR : R ∈ J.whole.model.regions S') (hd₀ : d₀ < L) (ht₀ : t₀ ∈ Ioo 0 1)
  (hnc₀ : ¬ J.whole.model.IsCut S' (((g + d₀) % J.whole.model.W.n : ℕ) + t₀))
  (hf₀ : J.whole.model.Faces ((g + d₀) % J.whole.model.W.n) t₀ R) (hU : U ∈ C'.model.regions Si)
  (hg₀ : C'.model.Faces ((g' + d₀) % C'.model.W.n) t₀ U) (hd : d < L)
include hP hS hpc hR hd₀ ht₀ hnc₀ hf₀ hU hg₀ hd

/-- A faced non-cut position of a piece has its side position facing the region `U` of `Sᵢ`
faced at one reference position. -/
theorem faces_ref
    (ht : t ∈ Ioo 0 1)
    (hnc : ¬ J.whole.model.IsCut S' (((g + d) % J.whole.model.W.n : ℕ) + t))
    (hf : J.whole.model.Faces ((g + d) % J.whole.model.W.n) t R) :
    C'.model.Faces ((g' + d) % C'.model.W.n) t U := by
  obtain ⟨U₁, hU₁, hg₁⟩ := (walkAx_chainModel hS.simple).exists_faces_of_not_cut hS.fam.2.1
    hS.fam.1 (Nat.mod_lt _ (by rw [WalkEmbed.cm_n]; omega)) ht (side_not_cut J hP hS.simple hS.fam.2.1 hS.endm hS.ends hS.shared hpc.2.2.2.2.1 hd ht
      hnc)
  rw [one_piece J hP hS.simple hS.fam hS.adm hS.fin hS.endm hS.ends hS.shared hpc hR hd hd₀ ht ht₀
    hnc hnc₀ hf hf₀ hU₁ hU hg₁ hg₀] at hg₁
  omega

/-- **The positions of type (I)**: at a position of a piece next to which `R` is faced and at
whose side position a chord of `Sᵢ` is attached, some exit chord of the region `U` of `Sᵢ` faced
by `R`'s positions in the piece is attached. -/
theorem piece_I
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hdt : 0 < d + t)
    (hne : S'.Nonempty)
    (hadj : Adj J.whole.model S' R ((g + d) % J.whole.model.W.n) t)
 (hc : c ∈ Si)
    (hcA : C'.model.W.SideAttach c ((g' + d) % C'.model.W.n) t) :
    ∃ c' ∈ exits C'.model Si U,
      C'.model.W.SideAttach c' ((g' + d) % C'.model.W.n) t := by
  set_M
  have hM' : WalkAx M' := walkAx_chainModel hS.simple
  have hn : 0 < M.W.n := by rw [hMdef, WalkEmbed.cm_n]; omega
  set p := (g + d) % M.W.n with hp
  set p' := (g' + d) % M'.W.n with hp'
  have hfaced : ∀ {d₁ : ℕ} {t₁ : ℝ}, d₁ < L → t₁ ∈ Ioo 0 1 →
      ¬ M.IsCut S' (((g + d₁) % M.W.n : ℕ) + t₁) → M.Faces ((g + d₁) % M.W.n) t₁ R →
      M'.Faces ((g' + d₁) % M'.W.n) t₁ U :=
    (faces_ref J hP hS hpc hR hd₀ ht₀ hnc₀ hf₀ hU hg₀)
  rcases hadj with ⟨r, harc⟩ | ⟨l, harc⟩
  · obtain ⟨r', harc'⟩ := arc_start_of_faced hM' hS.fam.2.1 hS.fam.1 hc hcA hU (by
        filter_upwards [(faced_after (Nat.mod_lt _ hn) ht0 ht1 harc (WalkAx.arc_cuts hne harc).2.2), eventually_not_cut_after hM hS.adm hS.fin (p + t),
          self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < 1 - t by linarith)]
          with s hs1 hs2 hs3 hs4
        grind)
    obtain ⟨c', hc', p₁, t₁, hA₁, hk⟩ :=
      hM'.exists_exit_at_start hS.fam.2.1 hS.fam.1 ⟨c, hc⟩ hU harc'
    obtain ⟨hp₁⟩ := Chazelle.Chain.sideKey_inj ht0 ht1 hA₁.2.1 hA₁.2.2.1 hk
    grind [exits]
  · rcases ht0.lt_or_eq with ht0' | ht0'
    · obtain ⟨l', harc'⟩ := arc_end_of_faced hM' hS.fam.2.1 hS.fam.1 hc hcA ht0' hU (by
          filter_upwards [(faced_before (Nat.mod_lt _ hn) ht0' ht1 harc (WalkAx.arc_cuts hne harc).2.2), eventually_not_cut_before hM hS.adm hS.fin (p + t),
            self_mem_nhdsWithin, Ioo_mem_nhdsGT ht0'] with s hs1 hs2 hs3 hs4
          grind)
      obtain ⟨c', hc', p₁, t₁, hA₁, hk⟩ :=
        hM'.exists_exit_at_end hS.fam.2.1 hS.fam.1 ⟨c, hc⟩ hU harc'
      obtain ⟨hp₁⟩ := Chazelle.Chain.sideKey_inj ht0 ht1 hA₁.2.1 hA₁.2.2.1 hk
      grind [exits]
    · subst_ht0
      have hpm' : (p' + M'.W.n - 1) % M'.W.n = (g' + (d - 1)) % M'.W.n :=
        mod_pred_mod (by rw [hM'def, WalkEmbed.cm_n]; omega) g' hd1
      rw [mod_pred_mod hn g hd1] at h1
      obtain ⟨l', harc'⟩ := arc_end_of_faced_zero hM' hS.fam.2.1 hS.fam.1 hc hcA hU (by
          rw [hpm']
          filter_upwards [h1, eventually_not_cut_before hM hS.adm hS.fin
            ((((g + (d - 1)) % M.W.n : ℕ)) + 1), self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos]
            with s hs1 hs2 hs3 hs4
          grind)
      obtain ⟨c', hc', p₁, t₁, hA₁, hk⟩ :=
        hM'.exists_exit_at_end hS.fam.2.1 hS.fam.1 ⟨c, hc⟩ hU harc'
      obtain ⟨hp₁⟩ := Chazelle.Chain.sideKey_inj le_rfl one_pos hA₁.2.1 hA₁.2.2.1 hk
      grind [exits]

end


/-- The chords of `S'` of type (I) in a piece: attached at an offset in `(0, L)` next to which `R`
is faced, where a chord of `Sᵢ` is attached at the side position. -/
def TypeI (C' : Chain) (Si S' : Set (Set Point)) (R : Set Point) (g g' L : ℕ) :
    Set (Set Point) :=
  {f | f ∈ S' ∧ ∃ d t, d < L ∧ 0 ≤ t ∧ t < 1 ∧ 0 < (d : ℝ) + t ∧
    J.whole.model.W.SideAttach f ((g + d) % J.whole.model.W.n) t ∧
    Adj J.whole.model S' R ((g + d) % J.whole.model.W.n) t ∧
    ∃ c ∈ Si, C'.model.W.SideAttach c ((g' + d) % C'.model.W.n) t}

/-- **At most `4 D` chords of type (I) per piece**: their side positions carry exit chords of the
one region of `Sᵢ` faced there (`piece_I`), which has at most `D` exit chords, each attached at
at most two keys. -/
theorem typeI_ncard_le (hP : J.P.Simple)
    (hS : SideOK J C' Q Si S') (hpc : PieceAt J C' g g' L)
    (hR : R ∈ J.whole.model.regions S')
    (hdeg : C'.model.DegLe Si D) : (TypeI J C' Si S' R g g' L).ncard ≤ 4 * D := by
  have hpc' := hpc
  obtain ⟨hg, hg', hLn, hLn', hA, -⟩ := hpc
  set_M
  have hM' : WalkAx M' := walkAx_chainModel hS.simple
  rcases (TypeI J C' Si S' R g g' L).eq_empty_or_nonempty with h0 | ⟨f₀, hf₀, d₀', t₀', hd₀',
    ht₀', ht₀'1, hdt₀', -, hadj₀, -⟩
  · rw [h0, Set.ncard_empty]; omega
  obtain ⟨d₀, t₀, hd₀, ht₀, hc₀, hf₀'⟩ : ∃ (d₀ : ℕ) (t₀ : ℝ), d₀ < L ∧ t₀ ∈ Ioo 0 1 ∧
      ¬ M.IsCut S' (((g + d₀) % M.W.n : ℕ) + t₀) ∧ M.Faces ((g + d₀) % M.W.n) t₀ R := by
    rcases auto adj_near hM hS.adm hS.fin ⟨f₀, hf₀⟩ with h | h
    · obtain ⟨d, t, hd, ht, -, -, h3⟩ := h _ (lt_add_one _)
      grind
    grind
  obtain ⟨U, hU, hg₀⟩ := hM'.exists_faces_of_not_cut hS.fam.2.1 hS.fam.1 (auto Nat.mod_lt) ht₀
    (side_not_cut J hP hS.simple hS.fam.2.1 hS.endm hS.ends hS.shared hA hd₀ ht₀ hc₀)
  -- the side keys
  set K' := {k | ∃ (d : ℕ) (t : ℝ), d < L ∧ 0 ≤ t ∧ t < 1 ∧ 0 < d + t ∧
    Adj M S' R ((g + d) % M.W.n) t ∧
    (∃ c ∈ Si, M'.W.SideAttach c ((g' + d) % M'.W.n) t) ∧ k = ((g' + d) % M'.W.n : ℕ) + t}
    with hK'
  have hcutsfin := hM'.finite_cuts hS.fam.2.1 hS.fam.1
  have hUnion : (⋃ c ∈ exits M' Si U, attKeys M' c) ⊆ {x | M'.IsCut Si x} := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    grind [attKeys, Model.IsCut, exits]
  have hK'sub : K' ⊆ ⋃ c ∈ exits M' Si U, attKeys M' c := by
    rintro k ⟨d, t, hd, ht, ht1, hdt, hadj, ⟨c, hc, hcA⟩, rfl⟩
    obtain ⟨c'⟩ := auto piece_I J hP hS hpc' hR hd₀ ht₀ hc₀ hf₀' hU hg₀ hd ht ht1 hdt ⟨f₀, hf₀⟩
    simp only [Set.mem_iUnion]
    grind [attKeys]
  have hexits : (exits M' Si U).ncard ≤ D := hdeg U hU
  have hK'le : K'.ncard ≤ 2 * D := by
    refine (Set.ncard_le_ncard hK'sub (hcutsfin.subset hUnion)).trans ?_
    refine (ncard_attKeys_union_le hM' (fun c hc => hS.fam.2.1 hc.1)
      (hS.fam.1.subset fun c hc => hc.1)).trans ?_
    omega
  -- the chords at one side key
  calc (TypeI J C' Si S' R g g' L).ncard
      ≤ (⋃ k ∈ K', {f | f ∈ S' ∧ ∃ (d : ℕ) (t : ℝ), d < L ∧ 0 ≤ t ∧ t < 1 ∧
          k = ((g' + d) % M'.W.n : ℕ) + t ∧ M.W.SideAttach f ((g + d) % M.W.n) t}).ncard :=
        Set.ncard_le_ncard (by
      rintro f ⟨hf, d, t, hd, ht, ht1, hdt, hAf, hadj, hc⟩
      simp only [Set.mem_iUnion]
      exact ⟨_, ⟨d, t, hd, ht, ht1, hdt, hadj, hc, rfl⟩, hf, d, t, hd, ht, ht1, rfl, hAf⟩) (hS.fin.subset (by
          intro f hf; simp only [Set.mem_iUnion] at hf; grind))
    _ ≤ 2 * K'.ncard := ncard_biUnion_le_mul (hcutsfin.subset (hK'sub.trans hUnion)) _ fun k _ => (show ∀ k : ℝ, {f | f ∈ S' ∧ ∃ (d : ℕ) (t : ℝ), d < L ∧ 0 ≤ t ∧ t < 1 ∧
      k = ((g' + d) % M'.W.n : ℕ) + t ∧ M.W.SideAttach f ((g + d) % M.W.n) t}.ncard ≤ 2 by
      intro k
      by_cases h : ∃ (d : ℕ) (t : ℝ), d < L ∧ 0 ≤ t ∧ t < 1 ∧ k = ((g' + d) % M'.W.n : ℕ) + t
      · obtain ⟨d₁, t₁, hd₁, ht₁, ht₁1, hk₁⟩ := h
        refine le_trans (Set.ncard_le_ncard ?_ (hS.fin.subset fun f hf => hf.1))
          (ncard_at_le hM hS.adm hS.fin ((g + d₁) % M.W.n) t₁)
        rintro f ⟨hf, d, t, hd, ht, ht1, hk, hAf⟩
        obtain ⟨hp, rfl⟩ := Chazelle.Chain.sideKey_inj ht ht1 ht₁ ht₁1 (hk.symm.trans hk₁)
        have := auto add_mod_inj _ _ hp
        grind
      · rw [show {f | f ∈ S' ∧ ∃ (d : ℕ) (t : ℝ), d < L ∧ 0 ≤ t ∧ t < 1 ∧
          k = ((g' + d) % M'.W.n : ℕ) + t ∧ M.W.SideAttach f ((g + d) % M.W.n) t} = ∅ by
            ext f
            grind, Set.ncard_empty]; omega) k
    _ ≤ 4 * D := by omega
