module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseRegionBelow
public import Chazelle.Core.FactsChain

/-!
# WP-M (X, part 9): a region lies in the box of its host points

For a region `R` of a nonempty interior submap `S` of a simple polygon `Q`, a horizontal ray
from a point of `R` at a non-vertex height, going right or left, leaves `R` at a point of a piece
of an arc of `R`.  That point is a convex combination of two host points (`ray_hit`).  Hence
every point of `R` lies within any bound of the coordinates of its host points (`region_abs_le`).
-/

namespace Chazelle.Core.DownHost

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc freeIn regionsIn)
open Chazelle.Geometry (lerp)
open ArcT (wrapK)
open Chazelle.Jordan (filled_subset_square isClosed_filled exists_openEdge_of_mem_boundary)

variable {z : Point} {B σ : ℝ}

/-- **The first exit along a horizontal ray** to the right (`σ = 1`) or to the left (`σ = -1`)
from a point of a bounded open set. -/
theorem exists_first_exit_dir {D : Set Point} (hD : IsOpen D) (hz : z ∈ D)
    (hB : ∀ x ∈ D, |x.1| < B) (hσ : σ = 1 ∨ σ = -1) :
    ∃ s > 0, (∀ s' ∈ Ico 0 s, ((z.1 + σ * s', z.2)) ∈ D) ∧
      ((z.1 + σ * s, z.2)) ∉ D := by
  rcases hσ with rfl | rfl
  · obtain ⟨s⟩ := auto exists_first_exit hD hz (R := B)
    grind
  · set f : Point → Point := fun p => (-p.1, p.2)
    set D' := f ⁻¹' D
    have hD' : IsOpen D' := hD.preimage (by fun_prop)
    obtain ⟨s⟩ := auto exists_first_exit hD' (show ((-z.1, z.2) : Point) ∈ D' by grind) (R := B)
    grind

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point}

section
variable (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S) (hne : S.Nonempty)
  (hR : R ∈ Q.interiorModel.regions S)
include hQ hFam hne hR

/-- **A horizontal ray leaves the region on an arc piece.** -/
theorem ray_hit
    (hzR : z ∈ R)
    (hvQ : ∀ i, i < Q.n → z.2 ≠ (Q.vtx i).2) (hσ : σ = 1 ∨ σ = -1) :
    ∃ s > 0, ∃ i i', i < nk Q.interiorModel S R ∧ i' < nk Q.interiorModel S R ∧
      i' = (i + 1) % nk Q.interiorModel S R ∧
      ∃ lam ∈ Icc 0 1, ((z.1 + σ * s, z.2)) =
        lerp (hostPt Q.interiorModel.W (hk Q.interiorModel S R i))
          (hostPt Q.interiorModel.W (hk Q.interiorModel S R i')) lam ∧
      ∃ r > 0, ∀ x ∈ ball ((z.1 + σ * s, z.2)) r, x ∈ Q.interiorModel.D →
        x ∈ R := by
  set M := Q.interiorModel with hMdef
  have_hM
  have_hF
  obtain ⟨-, hWb, -⟩ := FactsInterior.interiorWalk_spec hQ
  have hch : ∀ c ∈ S, ∀ w ∈ c, w.2 ≠ z.2 := by
    intro_c
  -- the exit point
  obtain ⟨s, hs, hseg, hq⟩ := exists_first_exit_dir hM.isOpen (Chazelle.Chain.regionsIn_subset hR hzR).1 (B := Q.coordBound + 1)
    (fun x hx => by
      have := (filled_subset_square Q hx.1).1; linarith) hσ
  set q : Point := (z.1 + σ * s, z.2) with hqdef
  have_hσ2
  have hWn : M.W.n = Q.n := by
    show Q.interiorWalk.n = Q.n
    unfold Polygon.interiorWalk; split_ifs
    · rfl
    · exact FactsInterior.rev_n Q
  obtain ⟨p, hp, t, ht, hqe⟩ := exists_openEdge_of_mem_boundary M.W (by
      show q ∈ Q.interiorWalk.boundary
      rw [hWb]; by_contra hb; exact hq ⟨by
                                  by_contra hnf
                                  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isClosed_filled Q).isOpen_compl _ hnf
                                  set ε := min r s / 2 with hε
                                  have_hε0_2
                                  have hεr : ε < r := by grind
                                  have hεs : ε < s := by grind
                                  apply hball (show ((z.1 + σ * (s - ε), z.2) : Point) ∈ ball q r by
                                    rw_mem_ball
                                    simp only [hqdef, sub_self, abs_zero]
                                    rw [show z.1 + σ * (s - ε) - (z.1 + σ * s) = -(σ * ε) by ring, abs_neg, abs_mul]
                                    grind)
                                  exact (auto hseg (s - ε)).1, hb⟩) (by
      grind [Polygon.n, Polygon.interiorModel, Polygon.vtx, Polygon.interiorWalk])
  have hpt : M.W.sidePt p t = q := hqe.symm
  -- the segment lies in `R`
  have hsegR : ∀ s' ∈ Ico 0 s, ((z.1 + σ * s', z.2) : Point) ∈ R := by
    have hT : IsPreconnected ((fun s' : ℝ => ((z.1 + σ * s', z.2) : Point)) '' Ico 0 s) :=
      isPreconnected_Ico.image _ (by fun_prop)
    have hsub := Chazelle.Chain.subset_regionsIn_of_inter hR hT (by grind [freeIn])
      ⟨z, ⟨0, by grind, by simp⟩, hzR⟩
    grind
  -- not a cut
  have hncut : ¬ M.IsCut S (p + t) := by
    rintro ⟨c, hc, q', u, hA, e⟩
    obtain ⟨rfl, rfl⟩ := Chazelle.Chain.sideKey_inj hA.2.1 hA.2.2.1 ht.1.le ht.2 e.symm
    exact auto hch c hc _ hA.2.2.2.1
  obtain ⟨X, hX, a, b, harc, hin⟩ := auto hM.arc_around
  obtain ⟨r0, hr0, hnear0⟩ := Loc.near_sub_region hQ hF hfin hp ht.1.le ht.2 hncut hX (by
      have h1 := (Loc.tendsto_mul_const_nhdsGT (show 0 < 1 - t by linarith [ht.2])).eventually
        (cyc_open hin)
      filter_upwards [h1, Ioo_mem_nhdsGT (show 0 < 1 by norm_num)] with s h1 hs1
      have hs0 : 0 < s := hs1.1
      refine harc.2.2.2.2.2.2 p _ hp (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2, hs1.2]) ?_
      grind)
  have hXR : X = R := by
    set ε := min s r0 / 2 with hε
    have_hε0_2
    have hεs : ε < s := by grind
    have hεr : ε < r0 := by grind
    have hX' := hnear0 _ (by
        rw [hpt, mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [hqdef, sub_self, abs_zero]
        rw [show z.1 + σ * (s - ε) - (z.1 + σ * s) = -(σ * ε) by ring, abs_neg, abs_mul, show |σ| = 1 by grind, one_mul, abs_of_pos hε0]
        grind) (Chazelle.Chain.regionsIn_subset hR (hsegR (s - ε) ⟨by linarith, by linarith⟩)).1
    rcases_regionsIn_eq_or_disjoint
  subst hXR
  -- the arc piece
  obtain ⟨i_l, d, hA⟩ := auto arc_keys
  set N := nk M S X
  set n := (M.W.n : ℝ)
  have hb : ∀ i, i < N → 0 ≤ hk M S X i ∧ hk M S X i < n := fun i hi =>
    hostKeys_bounds (auto hk_mem)
  have hxb : 0 ≤ p + t ∧ p + t < n := by
    refine ⟨by grind, ?_⟩
    have : ((p + 1 : ℕ)) ≤ (M.W.n : ℝ) := by exact_mod_cast hp
    grind
  have hu0 : ukey M S X i_l 0 = a := by rw [ukey_zero hA.hil, hA.hl]
  have hxu := (cyc_unwrap (hA.hl ▸ hb _ hA.hil) (hA.hl ▸ hb _ hA.hil) (hA.hr ▸ hb _ (Nat.mod_lt _ (by have := hA.hdN; omega))) hxb (by
      rw [unwrapK_self, ← hA.hud, ← hu0]
      exact ukey_mono hM hF hfin hA.hil hA.hd0 hA.hdN)).1 hin
  rw [unwrapK_self] at hxu
  set xx := unwrapK n a (p + t) with hxx
  have hxd : xx < ukey M S X i_l d := by rw [hA.hud]; grind
  have hd0 := hA.hd0
  have hdN := hA.hdN
  have_hex
  have hjd : j < d := by
    by_contra h; have := Nat.find_min' hex (show xx < ukey M S X i_l (d - 1 + 1) by
      rwa [Nat.sub_add_cancel hd0])
    omega
  have_hj0
  have hjj : ukey M S X i_l j < ukey M S X i_l (j + 1) :=
    by grind
  obtain ⟨q', -, -, -, hq'⟩ := auto arc_piece
  have e2 := hq' _ le_rfl hjj.le
  have e3 := hq' _ hjj.le le_rfl
  rw [auto wrapK_ukey hM hF hfin hA.hil] at e2 e3
  refine ⟨s, hs, (i_l + j) % N, (i_l + (j + 1)) % N, auto Nat.mod_lt,
    auto Nat.mod_lt, by grind,
    (xx - ukey M S X i_l j) / (ukey M S X i_l (j + 1) - ukey M S X i_l j),
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_,
    r0, hr0, fun x hx hxD => auto hnear0 x⟩
  calc q = hostPt M.W (wrapK n xx) := (show hostPt M.W (wrapK n xx) = q by
      rw [wrapK_unwrapK hxb, hostPt_eq M.W ht.1.le ht.2, hpt]).symm
    _ = _ := (hq' xx hj0 hj1.le)
    _ = _ := by
      grind

/-- **A region lies within the coordinate bound of its host points.** -/
theorem region_abs_le
    (hB : ∀ i, i < nk Q.interiorModel S R →
      |(hostPt Q.interiorModel.W (hk Q.interiorModel S R i)).1| ≤ B ∧
      |(hostPt Q.interiorModel.W (hk Q.interiorModel S R i)).2| ≤ B) :
    ∀ z ∈ R, |z.1| < B + 1 ∧ |z.2| < B + 1 := by
  set M := Q.interiorModel
  have_hM
  intro z hzR
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 ((hM.sys S hFam.2.1 hFam.1).regionsIn_open subset_rfl hR) z hzR
  set V := (Finset.range Q.n).image fun i => (Q.vtx i).2
  obtain ⟨η, ⟨hη0, hηρ⟩, hηV⟩ : ∃ η ∈ Ioo 0 (min ρ 1),
      η ∉ (V.image (· - z.2) : Set ℝ) :=
    ((Set.Ioo_infinite (lt_min hρ one_pos)).sdiff (Finset.finite_toSet _)).nonempty
  have hηρ' : η < ρ := by grind
  have hη1 : η < 1 := by grind
  set_z_3
  have hvQ : ∀ i, i < Q.n → z'.2 ≠ (Q.vtx i).2 := by
    intro i hi e
    apply hηV
    rw [Finset.coe_image]
    exact ⟨(Q.vtx i).2, by grind, by
      grind⟩
  -- the coordinates of a convex combination of host points
  have hcomb : ∀ i i', i < nk M S R → i' < nk M S R → ∀ lam ∈ Icc 0 1,
      |(lerp (hostPt M.W (hk M S R i)) (hostPt M.W (hk M S R i')) lam).1| ≤ B ∧
      |(lerp (hostPt M.W (hk M S R i)) (hostPt M.W (hk M S R i')) lam).2| ≤ B := by
    intro i i' hi hi' lam hlam
    obtain ⟨a1⟩ := hB i hi
    obtain ⟨b1⟩ := hB i' hi'
    have key : ∀ u v : ℝ, |u| ≤ B → |v| ≤ B → |u + lam * (v - u)| ≤ B := by
      intro u v hu hv
      rw [abs_le] at *
      constructor <;> nlinarith [hlam.1, hlam.2, hu.1, hu.2, hv.1, hv.2]
    grind
  obtain ⟨s, hs, i, i', hi, hi', -, lam, hlam, he, -⟩ :=
    ray_hit hQ hFam hne hR hz'R hvQ (Or.inl rfl)
  obtain ⟨s₂, hs₂, j, j', hj, hj', -, lam₂, hlam₂, he₂, -⟩ :=
    ray_hit hQ hFam hne hR hz'R hvQ (Or.inr rfl)
  have c1 := hcomb i i' hi hi' lam hlam
  have c2 := hcomb j j' hj hj' lam₂ hlam₂
  rw [← he] at c1
  rw [← he₂] at c2
  simp only [z'] at c1 c2
  simp only [abs_le] at c1 c2
  refine ⟨auto abs_lt.2,
    abs_lt.2 ⟨by grind, by grind⟩⟩
