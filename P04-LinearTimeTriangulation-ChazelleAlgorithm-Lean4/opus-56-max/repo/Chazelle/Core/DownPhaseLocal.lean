module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseArcBrk
public import Chazelle.Core.DownPhaseBoxAttach
public import Chazelle.Core.FactsInterior
public import Chazelle.Core.GranRemove

/-!
# WP-M (X, part 3): localization in the interior model

For a submap `F` of the interior model of a simple polygon `Q`:

* **near a non-cut position the domain is in the faced region** (`near_sub_region`): if `(p, t)`
  is not a cut of `F` and the positions just after it face `U`, then the domain points near its
  point lie in `U`;
* **localization** (`regions_local`, `touches_local`, `exits_local`): adding chords whose
  domain parts lie in one region `R` of `S` changes only the regions inside `R`, and the other
  regions keep their exits.
-/

namespace Chazelle.Core.Loc

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft sideLeftOf SideClean ChordSystem freeIn regionsIn TouchesIn IsHChordIn)
open Chazelle.Jordan (offset)
open Chazelle.Visibility (hseg)

variable {c t : ℝ}

/-- Scaling keeps the right-neighbourhood filter of `0`. -/
theorem tendsto_mul_const_nhdsGT (hc : 0 < c) :
    Tendsto (fun δ => δ * c) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx => ?_⟩
  · have : Tendsto (fun δ : ℝ => δ * c) (𝓝 0) (𝓝 (0 * c)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  · exact mul_pos hx hc

variable {Q : Polygon}

/-- **Near a non-cut position, the domain is in the region faced just after it.** -/
theorem near_sub_region (hQ : Q.Simple) {F : Set (Set Point)}
    (hF : F ⊆ Q.interiorModel.Adm) (hfin : F.Finite) {p : ℕ}
    (hp : p < Q.interiorModel.W.n) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hcut : ¬ Q.interiorModel.IsCut F (p + t)) {U : Set Point}
    (hU : U ∈ Q.interiorModel.regions F)
    (hfU : ∀ᶠ s in 𝓝[>] 0, Q.interiorModel.Faces p (t + s * (1 - t)) U) :
    ∃ r > 0, ∀ x ∈ ball (Q.interiorModel.W.sidePt p t) r, x ∈ Q.interiorModel.D → x ∈ U := by
  set M := Q.interiorModel with hMdef
  set W := M.W
  set z := W.sidePt p t with hz
  obtain_hWs
  have_hM
  obtain ⟨rL, hrL, hleft⟩ := auto FactsInterior.interior_left
  obtain ⟨rC, hrC, hclean⟩ := auto FactsInterior.clean
  -- the point is on no chord of `F`
  have hzF : ∀ c ∈ F, z ∉ c := by
    intro c hc hzc
    obtain ⟨y, a, b, hh, rfl⟩ := hF hc
    have hzD : z ∉ M.D := hM.trace p hp t ht0 ht1.le
    have hab := hh.lt
    have hzy := hzc.1
    refine hcut ⟨hseg y a b, hc, p, t, ⟨hp, ht0, ht1, hzc, min (b - a) rL,
      by grind, fun x hx hxz hdist => ?_⟩, rfl⟩
    have hd1 : |x.1 - z.1| < b - a := by
      have h2 : dist x.1 z.1 ≤ dist x z := by rw [Prod.dist_eq]; grind
      rw [Real.dist_eq] at h2; grind
    have hxy := hx.1
    -- `z` is an end of the chord
    have hzend : z.1 = a ∨ z.1 = b := by
      by_contra hne
      push Not at hne
      apply hzD
      have := hh.open_mem z.1 (lt_of_le_of_ne hzc.2.1 (Ne.symm hne.1))
        (lt_of_le_of_ne hzc.2.2 hne.2)
      rw [← hzy] at this
      exact this
    have hx1 : x.1 ≠ z.1 := by grind
    refine hleft x (lt_of_lt_of_le hdist (min_le_right _ _)) ?_
    rw [hWb, hWf]; exact (by
                       have hxo : a < x.1 ∧ x.1 < b := by
                         rcases hzend with he | he <;> rw [abs_lt] at hd1 <;> refine ⟨?_, ?_⟩
                         · exact auto lt_of_le_of_ne hx.2.1
                         · linarith
                         · linarith
                         · exact auto lt_of_le_of_ne hx.2.2
                       have := hh.open_mem x.1 hxo.1 hxo.2
                       rw [← hxy] at this; exact this)
  -- a ball avoiding all chords
  have hev : ∀ᶠ x in 𝓝 z, ∀ c ∈ F, x ∉ c := by
    refine (hfin.eventually_all).2 fun c hc => ?_
    obtain ⟨y, a, b, -, rfl⟩ := hF hc
    exact (Chazelle.Chain.isClosed_hseg y a b).isOpen_compl.mem_nhds (hzF _ hc)
  obtain ⟨rF, hrF, hballF⟩ := Metric.eventually_nhds_iff.1 hev
  set r := min rF (min rL rC)
  have hr : 0 < r := by grind
  have hnd := hM.nd p hp
  have hsec := Chazelle.Chain.sideSector (S := (freeIn M.D F)ᶜ) (show W.sidePrev p t ≠ z by
      unfold Polygon.sidePrev
      split_ifs with ht
      · subst ht
        rw [hz, Chazelle.Chain.sidePt_zero]
        have hq := hM.nd ((p + W.n - 1) % W.n) (auto Nat.mod_lt)
        rw [BoxT.prev_succ hp] at hq
        omega
      grind [Polygon.sidePt]) (show W.sideNext p ≠ z by
      unfold Polygon.sideNext
      rw [hz]
      exact (Chazelle.Jordan.lerp_ne_right hnd ht1).symm) hr (by
    intro x hx hxS hxl
    apply hxS
    refine ⟨?_, fun ⟨c, hc, hxc⟩ => hballF (lt_of_lt_of_le hx (min_le_left _ _)) c hc hxc⟩
    by_contra hxD
    exact hclean x (lt_of_lt_of_le hx (show r ≤ rC by grind)) (by rwa [hWb, hWf]) hxl)
  obtain ⟨hsub, hpre, hoff⟩ := hsec
  set L := ball z r ∩ {x | sideLeftOf (W.sidePrev p t) z (W.sideNext p) x}
  refine ⟨r, hr, fun x hx hxD => (auto Chazelle.Chain.subset_regionsIn_of_inter hU hpre _ (by
        obtain ⟨s, hs1, hs2⟩ := (hoff.and hfU).exists
        have h2 : ∀ᶠ δ in 𝓝[>] 0,
            offset (M.wa p) (M.wb p) (t + s * (1 - t)) (δ * (1 - t)) ∈ U :=
          (tendsto_mul_const_nhdsGT (by grind)).eventually hs2
        obtain ⟨δ, hδ1, hδ2⟩ := (hs1.and h2).exists
        refine ⟨_, hδ1.2, ?_⟩
        rw [one_mul]
        have e : offset z (W.sideNext p) s δ =
            offset (M.wa p) (M.wb p) (t + s * (1 - t)) (δ * (1 - t)) := by
          rw [hz]; exact Chazelle.Chain.offset_lerp_left _ _ _ _ _
        grind)) ⟨hx, ?_⟩⟩
  exact hleft x (lt_of_lt_of_le hx (show r ≤ rL by grind)) (by rwa [hWb, hWf])

/-! ## Adding chords inside one region -/

section Local

variable {D : Set Point} {S F : Set (Set Point)} {R : Set Point}
