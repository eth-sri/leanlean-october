module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseExitEdge
public import Chazelle.Core.DownPhaseHostDom

/-!
# WP-M (X, part 16): the frontier of a region, and the kept chords

For a region `R` of a nonempty interior submap `S` of a simple polygon `Q`, with host polygon
`H = hostPoly Q S R` (simple, H1):
* every edge of `H` is an arc piece on the walk or a chord of `S` (`hostEdge_cases`), so
  `H.filled ⊆ Q.filled` (`hostFilled_sub`, Jordan) and the interior of `H` lies in the interior of
  `Q` (`intHost_sub`);
* `R` lies in the interior of `H` (`region_sub_intHost`): a horizontal ray from `R` exits at an arc
  piece, next to which the domain lies in `R`;
* **the frontier of `R` lies on `∂H`** (`frontier_sub_hostBd`): a frontier point inside `Q` lies
  on an exit chord, which is an edge of `H` (`exit_chordGap`).

For a chord gap `g` and the host chain `C = hostChain Q S R g`, a horizontal chord of `C.dom`
meeting `R` has its open part in `R` and its endpoints off the interior of `Q` (`kept_chord`):
its open part misses `∂H` (it misses the chain, and it cannot run along the gap chord), so it
stays in `R`; an endpoint inside `Q` would lie on a chord of `S` running along the open part.
Hence the kept chords are admissible in the interior model, and meet its domain only in `R`
(`kept_adm`).
-/

namespace Chazelle.Core.DownHost

@[expose] public section

open Set Metric
open Chazelle.Chain (sideInArc TouchesIn freeIn regionsIn IsHChordIn)
open Chazelle.Geometry (lerp lerp_mem_segment)

variable {z w z₀ : Point} {i N j s : ℕ} {U c : Set Point}

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point}

/-- The boundary of the host polygon is the union of the host edges. -/
theorem mem_hostPoly_boundary :
    z ∈ (Q.hostPoly S R).boundary ↔ ∃ i, i < nk Q.interiorModel S R ∧
      z ∈ Chazelle.segment (hostPt Q.interiorModel.W (hk Q.interiorModel S R i))
        (hostPt Q.interiorModel.W
          (hk Q.interiorModel S R ((i + 1) % nk Q.interiorModel S R))) := by
  have hn := hostPoly_n (Q := Q) (S := S) (R := R)
  constructor
  · rintro ⟨i, hi, hz⟩
    rw [hn] at hi
    unfold Polygon.edge at hz
    rw [hn, hostPoly_vtx hi, hostPoly_vtx (auto Nat.mod_lt)] at hz
    grind
  · rintro ⟨i, hi, hz⟩
    refine ⟨i, by omega, ?_⟩
    unfold Polygon.edge
    rw [hn, hostPoly_vtx hi, hostPoly_vtx (auto Nat.mod_lt)]
    omega

section
variable (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S) (hne : S.Nonempty)
  (hR : R ∈ Q.interiorModel.regions S)
include hQ hFam hne hR

/-- **A host edge** consists of walk points and of points of chords of `S` in the domain. -/
theorem hostEdge_cases
    (hi : i < nk Q.interiorModel S R)
    (hz : z ∈ Chazelle.segment (hostPt Q.interiorModel.W (hk Q.interiorModel S R i))
      (hostPt Q.interiorModel.W
        (hk Q.interiorModel S R ((i + 1) % nk Q.interiorModel S R)))) :
    (∃ p, p < Q.interiorModel.W.n ∧ ∃ t, 0 ≤ t ∧ t < 1 ∧
      z = Q.interiorModel.W.sidePt p t) ∨ (z ∈ Q.interiorModel.D ∧ ∃ c ∈ S, z ∈ c) := by
  set M := Q.interiorModel
  have_hM
  have_hF
  have_h3_4
  rcases gap_cases hM hF hfin hne hR (by omega) hi with ⟨a', b', harc, hsub⟩ | ⟨c, hc, p, p', t, t', hA,
    hB, ha, hb, hAB⟩
  · left
    have_hsi
    grind
  · have_hPb
    obtain_hcab
    rw [show hostPt M.W (hk M S R i) = M.W.sidePt p t by
        rw [ha, hostPt_eq M.W hA.2.1 hA.2.2.1], hPb] at hz
    obtain ⟨s, hs0, hs1, rfl⟩ := Chazelle.Geometry.mem_segment_iff_lerp.1 hz
    rcases hs0.lt_or_eq with h0 | h0
    · rcases hs1.lt_or_eq with h1 | h1
      · grind
      · left
        subst h1
        rw [Chazelle.Geometry.lerp_one]
        exact ⟨p', hB.1, t', hB.2.1, hB.2.2.1, rfl⟩
    · left
      subst h0
      rw [Chazelle.Geometry.lerp_zero]
      exact ⟨p, hA.1, t, hA.2.1, hA.2.2.1, rfl⟩

/-- The boundary of the host polygon lies in the filled polygon `Q`. -/
theorem hostBd_sub_filled :
    (Q.hostPoly S R).boundary ⊆ Q.filled := by
  intro z hz
  obtain ⟨i, hi, hz⟩ := mem_hostPoly_boundary.1 hz
  obtain ⟨-, hWb, -⟩ := FactsInterior.interiorWalk_spec hQ
  rcases auto hostEdge_cases with ⟨p, hp, t, ht0, ht1, rfl⟩ | ⟨hzD, -⟩
  · apply Chazelle.Jordan.boundary_subset_filled
    rw [← hWb]
    exact sidePt_mem_boundary hp ht0 ht1.le
  · exact hzD.1

/-- **The filled host polygon lies in the filled polygon `Q`** (Jordan: the exterior of `Q` is
connected, misses `∂H` and contains far points). -/
theorem hostFilled_sub :
    (Q.hostPoly S R).filled ⊆ Q.filled := by
  intro x hx
  by_contra hxQ
  set w : Point := (max (Q.hostPoly S R).coordBound Q.coordBound + 1, 0) with hw
  have hwQ : w ∉ Q.filled := Chazelle.Jordan.far_not_mem_filled Q (by grind)
  exact FactsInterior.subset_exterior (auto hostPts_simple) (Chazelle.Jordan.filled_compl_connected hQ) (fun y hy hyb =>
      hy (hostBd_sub_filled hQ hFam hne hR hyb)) hwQ (Chazelle.Jordan.far_not_mem_filled (Q.hostPoly S R) (by grind))
    hxQ hx

/-- **The interior of the host polygon lies in the interior of `Q`.** -/
theorem intHost_sub :
    (Q.hostPoly S R).filled \ (Q.hostPoly S R).boundary ⊆ Q.filled \ Q.boundary := by
  have hH : (Q.hostPoly S R).Simple := auto hostPts_simple
  rw [← Chazelle.Jordan.interior_filled hH, ← Chazelle.Jordan.interior_filled hQ]
  exact interior_mono (auto hostFilled_sub)

end

/-- An open nonempty set has a point off finitely many heights. -/
theorem exists_mem_off_heights (hU : IsOpen U) (hne : U.Nonempty)
    (V : Finset ℝ) : ∃ z ∈ U, z.2 ∉ V := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨η, ⟨hη0, hηρ⟩, hηV⟩ : ∃ η ∈ Ioo 0 ρ, η ∉ (V.image (· - z.2) : Set ℝ) :=
    ((Set.Ioo_infinite hρ).sdiff (Finset.finite_toSet _)).nonempty
  refine ⟨(z.1, z.2 + η), hball ?_, fun h => hηV ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Real.dist_eq, sub_self, abs_zero, add_sub_cancel_left, abs_of_pos hη0]
    grind
  · rw [Finset.coe_image]
    exact ⟨z.2 + η, h, by simp⟩

section
variable (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S) (hne : S.Nonempty)
  (hR : R ∈ Q.interiorModel.regions S)
include hQ hFam hne hR

/-- **The region lies in the interior of its host polygon.** -/
theorem region_sub_intHost :
    R ⊆ (Q.hostPoly S R).filled \ (Q.hostPoly S R).boundary := by
  set M := Q.interiorModel
  have hH : (Q.hostPoly S R).Simple := auto hostPts_simple
  obtain ⟨z, hzR, hzV⟩ := exists_mem_off_heights (((walkAx_interiorModel hQ).sys S hFam.2.1 hFam.1).regionsIn_open subset_rfl hR) (Chazelle.Chain.regionsIn_nonempty hR)
    ((Finset.range Q.n).image fun i => (Q.vtx i).2)
  obtain ⟨s, -, i, i', hi, -, rfl, lam, hlam, he, r, hr, hnear⟩ :=
    auto ray_hit hQ hFam hne hR hzR _ (Or.inl rfl)
  have hqb : ((z.1 + 1 * s, z.2) : Point) ∈ (Q.hostPoly S R).boundary :=
    mem_hostPoly_boundary.2 ⟨i, hi, by grind [segment]⟩
  obtain ⟨u, hu, hdu⟩ := Metric.mem_closure_iff.1
    (Chazelle.Jordan.boundary_subset_closure_interior hH hqb) r hr
  exact FactsInterior.subset_interior hH (Chazelle.Chain.regionsIn_isPreconnected hR) (fun z hz hzb => by
      obtain ⟨i, hi, hzi⟩ := mem_hostPoly_boundary.1 hzb
      exact hostEdge_not_mem hQ hFam hne hR hi hzi hz) (hnear u (by rw [mem_ball, dist_comm]; omega) (intHost_sub hQ hFam hne hR hu)) hu.1

/-- **The frontier of the region lies on the boundary of its host polygon.** -/
theorem frontier_sub_hostBd
    (hw : w ∈ closure R) (hwR : w ∉ R) : w ∈ (Q.hostPoly S R).boundary := by
  set M := Q.interiorModel
  have_hM
  by_contra hwb
  have hwf :=
    closure_minimal (fun x hx => (region_sub_intHost hQ hFam hne hR hx).1)
      (Chazelle.Jordan.isClosed_filled _) hw
  have hwD : w ∈ M.D := intHost_sub hQ hFam hne hR (by grind)
  by_cases hwc : ∃ c ∈ S, w ∈ c
  · obtain ⟨c, hc, hwc⟩ := hwc
    obtain ⟨i, hi, p, p', t, t', hA, hB, e1, e2, -, hcs⟩ :=
      exit_chordGap hM hFam.2.1 hFam.1 hR (auto le_trans _ (auto three_le_nk)) hc ⟨w, by grind, hw⟩
    apply hwb
    refine mem_hostPoly_boundary.2 ⟨i, hi, ?_⟩
    rw [e1, e2, hostPt_eq M.W hA.2.1 hA.2.2.1, hostPt_eq M.W hB.2.1 hB.2.2.1, ← hcs]
    omega
  · push Not at hwc
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((hM.sys S hFam.2.1 hFam.1).isOpen_freeIn subset_rfl) w ⟨hwD, by grind⟩
    obtain ⟨u, hu, hdu⟩ := Metric.mem_closure_iff.1 hw ε hε
    exact hwR ((Chazelle.Chain.subset_regionsIn_of_inter hR (convex_ball w ε).isPreconnected
        hball ⟨u, by rw [mem_ball, dist_comm]; omega, hu⟩) (mem_ball_self hε))

end

/-- Mod arithmetic: `i + 1 ≡ j + 1` forces `i = j` below the modulus. -/
theorem succ_mod_inj (hi : i < N) (hj : j < N) (h : (i + 1) % N = (j + 1) % N) :
    i = j := by
  rcases Nat.lt_or_ge (i + 1) N with h1 | h1 <;> rcases Nat.lt_or_ge (j + 1) N with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, show j + 1 = N by omega, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt h2, show i + 1 = N by omega, Nat.mod_self] at h; omega
  omega

/-- Mod arithmetic of the chain index of a host key. -/
theorem kIdx_facts (hs : s < N) (hi : i < N) :
    (s + (i + N - s) % N) % N = i ∧ (s + ((i + N - s) % N + 1)) % N = (i + 1) % N := by
  constructor
  · have := chain_idx (j := 0) hs hi
    rwa [add_zero, add_zero, Nat.mod_eq_of_lt hi] at this
  · rw [← add_assoc]; exact chain_idx hs hi

variable {g : ℕ} {h3 : 3 ≤ nk Q.interiorModel S R}

/-- **Host edges other than the gap are chain edges.** -/
theorem hostEdge_mem_set (hi : i < nk Q.interiorModel S R) (hg : g < nk Q.interiorModel S R)
    (hig : i ≠ g)
    (hz : z ∈ Chazelle.segment (hostPt Q.interiorModel.W (hk Q.interiorModel S R i))
      (hostPt Q.interiorModel.W
        (hk Q.interiorModel S R ((i + 1) % nk Q.interiorModel S R)))) :
    z ∈ (hostChain Q S R g h3).set := by
  have hsN : (g + 1) % nk Q.interiorModel S R < nk Q.interiorModel S R := auto Nat.mod_lt
  obtain ⟨e0, e1⟩ := kIdx_facts hsN hi
  have hkN : (i + nk Q.interiorModel S R - (g + 1) % nk Q.interiorModel S R) %
      nk Q.interiorModel S R < nk Q.interiorModel S R := auto Nat.mod_lt
  refine ⟨(i + nk Q.interiorModel S R - (g + 1) % nk Q.interiorModel S R) %
      nk Q.interiorModel S R, ?_, ?_⟩
  · show _ < nk Q.interiorModel S R - 1
    by_contra hk1
    rw [show (i + nk Q.interiorModel S R - (g + 1) % nk Q.interiorModel S R) %
        nk Q.interiorModel S R = nk Q.interiorModel S R - 1 by omega, show (g + 1) % nk Q.interiorModel S R + (nk Q.interiorModel S R - 1 + 1) =
      (g + 1) % nk Q.interiorModel S R + nk Q.interiorModel S R by omega,
      Nat.add_mod_right, Nat.mod_mod] at e1
    grind [succ_mod_inj]
  · rw [Chain.chainEdge_eq, hostChain_vertex, hostChain_vertex, e0, e1]
    omega

section
variable (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S) (hne : S.Nonempty)
  (hR : R ∈ Q.interiorModel.regions S) (hg : g < nk Q.interiorModel S R)
  (hgc : ChordGap Q.interiorModel S R g)
include hQ hFam hne hR hg hgc

/-- **A kept chord**: a horizontal chord of the host chain's domain meeting `R` has its open part
in `R` and its endpoints off the interior of `Q`. -/
theorem kept_chord
    {y a b : ℝ} (hc : IsHChordIn (hostChain Q S R g h3).dom y a b)
    (hz₀ : z₀ ∈ Visibility.hseg y a b) (hz₀R : z₀ ∈ R) :
    (∀ x, a < x → x < b → ((x, y)) ∈ R) ∧ ((a, y)) ∉ Q.interiorModel.D ∧
      ((b, y)) ∉ Q.interiorModel.D := by
  set M := Q.interiorModel
  have_hM
  have_hF
  have hsys := hM.sys S hF hfin
  have hRo : IsOpen R := hsys.regionsIn_open subset_rfl hR
  have hRdom : R ⊆ (hostChain Q S R g h3).dom := region_sub_dom hQ hFam hne hR
  have hRfree : ∀ c ∈ S, ∀ z ∈ R, z ∉ c := fun c hc z hz hzc =>
    (Chazelle.Chain.regionsIn_subset hR hz).2 (by grind)
  -- `z₀` lies in the open part
  obtain ⟨hz0y, hz0a, hz0b⟩ := hz₀
  have hz0a' : a < z₀.1 := by
    rcases hz0a.lt_or_eq with h | h
    · omega
    · exfalso; apply hc.left_not
      grind
  have hz0b' : z₀.1 < b := by
    rcases hz0b.lt_or_eq with h | h
    · omega
    · exfalso; apply hc.right_not
      grind
  set O := (fun x : ℝ => ((x, y) : Point)) '' Ioo a b with hOdef
  have hOpre : IsPreconnected O :=
    isPreconnected_Ioo.image _ (by fun_prop : Continuous fun x : ℝ => ((x, y) : Point)).continuousOn
  have hz0O : z₀ ∈ O := by grind
  -- the gap chord: its points off the domain are chain vertices
  obtain ⟨cg, hcg, p, p', t, t', hA, hB, ha, hb, hAB⟩ := hgc
  obtain ⟨hcab, -, hopen, -, -⟩ := hM.attach_seg (hF hcg) hA hB hAB
  have hAset : M.W.sidePt p t ∈ (hostChain Q S R g h3).set := by
    obtain ⟨k, hk, e⟩ := host_vertex (g := g) (h3 := h3) hg
    rw [← hostPt_eq M.W hA.2.1 hA.2.2.1, ← ha, ← e]
    exact (hostChain Q S R g h3).vertex_mem_set hk
  have hBset : M.W.sidePt p' t' ∈ (hostChain Q S R g h3).set := by
    obtain ⟨k, hk, e⟩ := host_vertex (g := g) (h3 := h3)
      (Nat.mod_lt (g + 1) (by omega))
    rw [← hostPt_eq M.W hB.2.1 hB.2.2.1, ← hb, ← e]
    exact (hostChain Q S R g h3).vertex_mem_set hk
  have hend : ∀ e ∈ cg, e ∉ M.D → e ∈ (hostChain Q S R g h3).set := by
    intro e he heD
    rw [hcab] at he
    obtain ⟨s, hs0, hs1, rfl⟩ := Chazelle.Geometry.mem_segment_iff_lerp.1 he
    grind
  obtain ⟨yg, ag, bg, hchg, hcgeq⟩ := hF hcg
  -- the open part misses `∂H`
  have hOH : ∀ x, a < x → x < b → ((x, y) : Point) ∉ (Q.hostPoly S R).boundary := by
    intro x hxa hxb hxH
    have hxD : ((x, y) : Point) ∈ (hostChain Q S R g h3).dom := hc.open_mem x hxa hxb
    obtain ⟨i, hi, hxi⟩ := mem_hostPoly_boundary.1 hxH
    by_cases hig : i = g
    · rw [hig, ha, hb, hostPt_eq M.W hA.2.1 hA.2.2.1, hostPt_eq M.W hB.2.1 hB.2.2.1,
        ← hcab, hcgeq] at hxi
      obtain ⟨hyy, hxa', hxb'⟩ := hxi
      simp only at hyy hxa' hxb'
      subst hyy
      have hag : ((ag, y) : Point) ∈ (hostChain Q S R g h3).set :=
        hend _ (by grind [Visibility.hseg]) hchg.left_not
      have hbg : ((bg, y) : Point) ∈ (hostChain Q S R g h3).set :=
        hend _ (by grind [Visibility.hseg]) hchg.right_not
      have hag' : ag ≤ a := by
        by_contra h; push Not at h
        exact (hostChain Q S R g h3).not_mem_set_of_mem_dom (hc.open_mem ag h (by linarith)) hag
      have hbg' : b ≤ bg := by
        by_contra h; push Not at h
        exact (hostChain Q S R g h3).not_mem_set_of_mem_dom (hc.open_mem bg (by linarith) h) hbg
      grind [Visibility.hseg]
    · exact (hostChain Q S R g h3).not_mem_set_of_mem_dom hxD (hostEdge_mem_set hi hg hig hxi)
  -- the open part lies in `R`
  have hcover : O ⊆ R ∪ (closure R)ᶜ := by
    grind [frontier_sub_hostBd]
  have hOR : O ⊆ R := IsPreconnected.subset_left_of_subset_union hRo
    isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.2 subset_closure) hcover
    ⟨z₀, hz0O, hz₀R⟩ hOpre
  have hOR' : ∀ x, a < x → x < b → ((x, y) : Point) ∈ R := fun x hxa hxb =>
    hOR (by grind)
  have hab := hc.lt
  -- an endpoint in the domain would lie on a chord of `S` running along the open part
  have hendpt : ∀ e : ℝ, (e = a ∨ e = b) → ((e, y) : Point) ∉ M.D := by
    intro e heab heD
    have hecl : ((e, y) : Point) ∈ closure R := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      set m := min (ε / 2) ((b - a) / 2) with hm
      have hm0 : 0 < m := lt_min (by linarith) (by linarith)
      have hmε : m < ε := by have := min_le_left (ε / 2) ((b - a) / 2); linarith
      have hmb : m < b - a := by have := min_le_right (ε / 2) ((b - a) / 2); linarith
      rcases heab with rfl | rfl
      · refine ⟨(e + m, y), by grind, ?_⟩
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
          show e - (e + m) = -m by ring, abs_neg, abs_of_pos hm0]
        grind
      · refine ⟨(e - m, y), by grind, ?_⟩
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
          show e - (e - m) = m by ring, abs_of_pos hm0]
        grind
    have heR : ((e, y) : Point) ∉ R := by
      rcases heab with rfl | rfl
      · exact fun h => hc.left_not (hRdom h)
      · exact fun h => hc.right_not (hRdom h)
    obtain ⟨i, hi, hei⟩ := mem_hostPoly_boundary.1 (frontier_sub_hostBd hQ hFam hne hR hecl heR)
    rcases hostEdge_cases hQ hFam hne hR hi hei with ⟨q, hq, t, ht0, ht1, he⟩ | ⟨-, c', hc', hec'⟩
    · exact hM.trace q hq t ht0 ht1.le (he ▸ heD)
    · obtain ⟨y', a', b', hch', rfl⟩ := hF hc'
      obtain ⟨hyy, ha'e, heb'⟩ := hec'
      simp only at hyy ha'e heb'
      subst hyy
      have ha'lt : a' < e := lt_of_le_of_ne ha'e fun h => hch'.left_not (by rw [h]; exact heD)
      have heb'lt : e < b' := lt_of_le_of_ne heb' fun h => hch'.right_not (by rw [← h]; exact heD)
      grind [Visibility.hseg]
  grind

/-- **Kept chords are admissible in the interior model**, and meet its domain only in `R`. -/
theorem kept_adm
    (hc : c ∈ (hostChain Q S R g h3).model.Adm) (hcR : (c ∩ R).Nonempty) :
    c ∈ Q.interiorModel.Adm ∧ c ∩ Q.interiorModel.D ⊆ R := by
  obtain ⟨y, a, b, hch, -, rfl⟩ := hc
  obtain ⟨z₀, hz₀, hz₀R⟩ := hcR
  obtain ⟨hin, hla, hlb⟩ := auto kept_chord
  refine ⟨⟨y, a, b, ⟨hch.lt, hla, hlb, fun x hxa hxb =>
    (Chazelle.Chain.regionsIn_subset hR (hin x hxa hxb)).1⟩, rfl⟩, ?_⟩
  grind [Visibility.hseg]
