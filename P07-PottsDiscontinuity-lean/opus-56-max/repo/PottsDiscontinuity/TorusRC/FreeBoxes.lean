module

public import PottsDiscontinuity.TorusRC.Clusters
public import PottsDiscontinuity.TorusRC.LiftedBoxes
public import PottsDiscontinuity.TorusRC.MeasureBridge
public import PottsDiscontinuity.CorrLength.ConnectionEvents
public import PottsDiscontinuity.FK.Events
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PottsDiscontinuity.CorrLength.RotatedLattice
public import PottsDiscontinuity.TorusRC.FiniteConnectionTransport
public import PottsDiscontinuity.TorusRC.FiniteEventMeasure
public import PottsDiscontinuity.TorusRC.SectorRatio

/-! # Free boxes inside the square torus -/

@[expose] public section

open Finset

namespace PottsDiscontinuity.FK

variable {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) (f : V ↪ W) (hGH : G.map f ≤ H)

theorem weight_embedded (θ : Parameters) (C : Configuration G) :
    weight H θ (.free ∅) (embeddedConfigurationEmbedding G H f hGH C) = weight G θ (.free ∅) C *
      ((1 - edgeParameter θ) ^ (Nat.card H.edgeSet - Nat.card G.edgeSet) * θ.val ^ Nat.card {w : W // w ∉ Set.range f}) := by
  have : Fintype G.edgeSet := Fintype.ofFinite _
  have : Fintype H.edgeSet := Fintype.ofFinite _
  have h₁ : C.card ≤ Nat.card G.edgeSet := (card_le_univ C).trans_eq Nat.card_eq_fintype_card.symm
  have h₂ : Nat.card G.edgeSet ≤ Nat.card H.edgeSet := Nat.card_le_card_of_injective _ (embeddedEdgeEmbedding G H f hGH).injective
  have h₃ : componentCount H (.free ∅) (embeddedConfigurationEmbedding G H f hGH C) =
      componentCount G (.free ∅) C + Nat.card {w : W // w ∉ Set.range f} := by
    rw [← componentCount_isolatedExtension G f ∅ ∅, componentCount, componentCount, componentSetoid_free, componentSetoid_free]
    exact congrArg (fun K : SimpleGraph W => Nat.card (Quotient K.reachableSetoid)) (openGraph_subgraphConfigurationEmbedding hGH _)
  rw [weight, weight, h₃, embeddedConfigurationEmbedding_eq_map, card_map,
    show Nat.card H.edgeSet - C.card = (Nat.card G.edgeSet - C.card) + (Nat.card H.edgeSet - Nat.card G.edgeSet) by omega, pow_add, pow_add]
  ring

end PottsDiscontinuity.FK

namespace PottsDiscontinuity.TorusRC
open Torus CorrLength TorusTopology FK

variable {N : ℕ} (hN : Even N) (hNp : 0 < N) (q : Set.Ici (1 : ℝ)) {m : ℕ}

theorem proj_injOn (hm : 4 * m < N) {x y : LatticeVertex} (hx : x ∈ latticeBox (0, 0) m) (hy : y ∈ latticeBox (0, 0) m)
    (h : proj hN hNp (squareToRotatedVertex x) = proj hN hNp (squareToRotatedVertex y)) : x = y := by
  rw [mem_latticeBox] at hx hy
  dsimp only at hx hy
  obtain ⟨h₁, h₂⟩ := (proj_congr hN hNp).1 h
  have h₃ := Int.eq_zero_of_abs_lt_dvd h₁.dvd (by simp only [squareToRotatedVertex, abs_lt]; omega)
  have h₄ := Int.eq_zero_of_abs_lt_dvd h₂.dvd (by simp only [squareToRotatedVertex, abs_lt]; omega)
  simp only [squareToRotatedVertex] at h₃ h₄
  exact Prod.ext (by omega) (by omega)

/-- The embedding of a box of the square lattice in the torus. -/
def boxEmbedding (hm : 4 * m < N) : BoxVertex (0, 0) m ↪ FaceVertex N N true :=
  ⟨fun x => proj hN hNp (squareToRotatedVertex x.val), fun x y h => Subtype.ext (proj_injOn hN hNp hm x.2 y.2 h)⟩

theorem rotated_adj {x y : LatticeVertex} (h : squareLattice.Adj x y) :
    rotatedLattice.Adj (squareToRotatedVertex x) (squareToRotatedVertex y) := by
  rwa [rotatedLattice_adj_iff_square, rotatedToSquare_squareToRotated, rotatedToSquare_squareToRotated]

theorem box_map_le (hm : 4 * m < N) : (boxGraph (0, 0) m).map (boxEmbedding hN hNp hm) ≤ fullDiamondGraph hN hN := by
  intro a b h
  obtain ⟨x, y, h', rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 h
  exact adj_proj hN hNp (rotated_adj h') rfl

/-- The cells of the torus covered by a box. -/
def boxCells (hN4 : 4 ≤ N) (hm : 4 * m < N) : Set (Fin N × Fin N) :=
  {e | torusIndexedEdgeEmbedding hN hN hN4 hN4 e ∈ Set.range (embeddedEdgeEmbedding _ _ _ (box_map_le hN hNp hm))}

/-- Extension of a box configuration to the torus by closed edges. -/
noncomputable def boxExtension (hN4 : 4 ≤ N) (hm : 4 * m < N) : Configuration (boxGraph (0, 0) m) ↪ RCConfig N N :=
  (embeddedConfigurationEmbedding _ _ _ (box_map_le hN hNp hm)).trans (torusRCConfigurationEquiv hN hN hN4 hN4).symm.toEmbedding

theorem boxExtension_apply (hN4 : 4 ≤ N) (hm : 4 * m < N) (C : Configuration (boxGraph (0, 0) m)) (e : Fin N × Fin N) :
    boxExtension hN hNp hN4 hm C e = true ↔
      ∃ d ∈ C, embeddedEdgeEmbedding _ _ _ (box_map_le hN hNp hm) d = torusIndexedEdgeEmbedding hN hN hN4 hN4 e := by
  rw [← mem_torusRCConfigurationEquiv hN hN hN4 hN4]
  simp [boxExtension, embeddedConfigurationEmbedding_eq_map]

/-- Conditionally on the edges outside a box being closed, the torus law is the free law of the box. -/
theorem free_box_le (hN4 : 4 ≤ N) (hm : 4 * m < N) (E : Set (Configuration (boxGraph (0, 0) m))) (F : Set (RCConfig N N))
    (hEF : ∀ C ∈ E, boxExtension hN hNp hN4 hm C ∈ F) :
    (measure (boxGraph (0, 0) m) (torusRCFKParameters q) (.free ∅)).real E *
        torusRCProbability hN hN q {A | ∀ e ∉ boxCells hN hNp hN4 hm, A e = false} ≤
      torusRCProbability hN hN q (F ∩ {A | ∀ e ∉ boxCells hN hNp hN4 hm, A e = false}) := by
  classical
  have : Fintype (boxGraph (0, 0) m).edgeSet := Fintype.ofFinite _
  let Φ := boxExtension hN hNp hN4 hm
  let w := weight (boxGraph (0, 0) m) (torusRCFKParameters q) (.free ∅)
  obtain ⟨K, hw⟩ : ∃ K : ℝ, ∀ C, torusRCWeight hN hN q (Φ C) = w C * K := ⟨_, fun C => by
    rw [torusRCWeight_eq_fk_weight hN hN hN4 hN4]
    exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans (weight_embedded _ _ _ (box_map_le hN hNp hm) _ C)⟩
  have hΦ C e (he : Φ C e = true) : e ∈ boxCells hN hNp hN4 hm := by
    obtain ⟨d, -, h⟩ := (boxExtension_apply hN hNp hN4 hm C e).1 he
    exact ⟨d, h⟩
  have h₁ : torusRCProbability hN hN q {A | ∀ e ∉ boxCells hN hNp hN4 hm, A e = false} * torusRCPartition hN hN q ≤ ∑ C, w C * K := by
    rw [torusRCProbability_mul_partition, sum_congr rfl fun C _ => (hw C).symm, ← sum_map univ Φ (torusRCWeight hN hN q)]
    simp only [Set.indicator_apply, ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun A hA => ?_) fun A _ _ => (torusRCWeight_pos hN hN q A).le
    refine mem_map.2 ⟨univ.filter fun d => embeddedEdgeEmbedding _ _ _ (box_map_le hN hNp hm) d ∈ torusRCConfigurationEquiv hN hN hN4 hN4 A,
      mem_univ _, funext fun e => Bool.eq_iff_iff.2 ((boxExtension_apply hN hNp hN4 hm _ e).trans ⟨?_, fun he => ?_⟩)⟩
    · rintro ⟨d, hd, h⟩
      exact (mem_torusRCConfigurationEquiv ..).1 (h ▸ (mem_filter.1 hd).2)
    · obtain ⟨d, hd⟩ := by_contra fun h => Bool.false_ne_true (((mem_filter.1 hA).2 e h).symm.trans he)
      exact ⟨d, mem_filter.2 ⟨mem_univ _, hd ▸ (mem_torusRCConfigurationEquiv ..).2 he⟩, hd⟩
  have h₂ : ∑ C, E.indicator w C * K ≤
      torusRCProbability hN hN q (F ∩ {A | ∀ e ∉ boxCells hN hNp hN4 hm, A e = false}) * torusRCPartition hN hN q := by
    rw [torusRCProbability_mul_partition]
    simp only [Set.indicator_apply, ite_mul, zero_mul, ← hw, ← sum_filter]
    rw [← sum_map _ Φ (torusRCWeight hN hN q)]
    refine sum_le_sum_of_subset_of_nonneg (fun A hA => ?_) fun A _ _ => (torusRCWeight_pos hN hN q A).le
    obtain ⟨C, hC, rfl⟩ := mem_map.1 hA
    exact mem_filter.2 ⟨mem_univ _, hEF C (mem_filter.1 hC).2, fun e he => Bool.eq_false_iff.2 fun h => he (hΦ C e h)⟩
  have h₃ : (measure (boxGraph (0, 0) m) (torusRCFKParameters q) (.free ∅)).real E * ∑ C, w C = ∑ C, E.indicator w C := by
    have hG : partitionFunction (boxGraph (0, 0) m) (torusRCFKParameters q) (.free ∅) = ∑ C, w C := by
      unfold partitionFunction FiniteProbability.partition; congr!
    have hG' := hG ▸ partitionFunction_pos (boxGraph (0, 0) m) (torusRCFKParameters q) (.free ∅)
    rw [MeasureTheory.measureReal_def, measure_apply, ENNReal.toReal_sum fun C _ => ?_, sum_mul]
    · refine sum_congr (by ext; simp) fun C _ => ?_
      by_cases h : C ∈ E
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, law_apply, ENNReal.toReal_ofReal (configurationProbability_pos _ _ _ C).le]
        rw [configurationProbability, hG]
        exact div_mul_cancel₀ _ hG'.ne'
      · simp [h]
    · by_cases h : C ∈ E <;> simp [h, PMF.apply_ne_top]
  have hZ := torusRCPartition_pos hN hN q
  refine le_of_mul_le_mul_right (le_trans ?_ h₂) hZ
  rw [← sum_mul, ← h₃, mul_assoc, mul_assoc, sum_mul]
  exact mul_le_mul_of_nonneg_left h₁ MeasureTheory.measureReal_nonneg

theorem boxCells_column (hN4 : 4 ≤ N) (hm : 4 * m < N) {e : Fin N × Fin N} (he : e ∈ boxCells hN hNp hN4 hm) :
    ∃ z : ℤ × ℤ, -(2 * m) < z.1 ∧ z.1 ≤ 2 * m ∧ cellAt hNp z = e := by
  obtain ⟨⟨d, hd⟩, h⟩ := he
  induction d with | _ x y
  have h₁ := rotated_adj (show squareLattice.Adj x.val y.val from hd)
  refine ⟨(max (x.val.1 - x.val.2) (y.val.1 - y.val.2), max (x.val.1 + x.val.2) (y.val.1 + y.val.2)), ?_, ?_,
    (torusIndexedEdgeEmbedding hN hN hN4 hN4).injective (Eq.trans (Subtype.ext ?_) h)⟩
  · have := (abs_eq (zero_le_one' ℤ)).1 h₁.1
    have := x.2; have := y.2
    simp only [mem_latticeBox, squareToRotatedVertex] at *
    omega
  · have := x.2; have := y.2
    simp only [mem_latticeBox] at *
    omega
  · exact (liftedFaceEndpoints_eq hN hN hNp hNp _ _ h₁).symm

theorem region_congr {A A' : RCConfig N N} {S : Set (ℤ × ℤ)} (h : ∀ u v : ℤ × ℤ, u ∈ S → v ∈ S → |u.1 - v.1| = 1 →
    A (cellAt hNp (max u.1 v.1, max u.2 v.2)) = A' (cellAt hNp (max u.1 v.1, max u.2 v.2))) : region hNp A S = region hNp A' S := by
  ext u v
  refine and_congr_right fun h₁ => ?_
  constructor <;> rintro ⟨h₂, h₃, h₄⟩ <;> refine ⟨?_, h₃, h₄⟩
  · exact (h _ _ h₃ h₄ h₁.1).symm.trans h₂
  · exact (h _ _ h₃ h₄ h₁.1).trans h₂

theorem boxExtension_conn (hN4 : 4 ≤ N) (hm : 4 * m < N) {C : Configuration (boxGraph (0, 0) m)} {x y : BoxVertex (0, 0) m}
    (h : ActualConnected _ C x y) {u v : ℤ × ℤ} (hu : (x.val.1 - x.val.2, x.val.1 + x.val.2) = u)
    (hv : (y.val.1 - y.val.2, y.val.1 + y.val.2) = v) : conn hNp (boxExtension hN hNp hN4 hm C) Set.univ u v := by
  subst hu hv
  let f : openGraph (boxGraph (0, 0) m) C →g region hNp (boxExtension hN hNp hN4 hm C) Set.univ :=
    ⟨fun x => squareToRotatedVertex x.val, fun {a b} h => ?_⟩
  · exact ⟨trivial, (squareToRotatedVertex x.val).2, (squareToRotatedVertex y.val).2, h.map f⟩
  obtain ⟨d, hd, h'⟩ := (openGraph_adj _ _ _ _).1 h
  have h₁ := rotated_adj (show squareLattice.Adj a.val b.val from openGraph_le (boxGraph (0, 0) m) C h)
  refine ⟨h₁, (boxExtension_apply hN hNp hN4 hm C _).2 ⟨d, hd, Subtype.ext ?_⟩, trivial, trivial⟩
  rw [embeddedEdgeEmbedding_coe, h']
  exact liftedFaceEndpoints_eq hN hN hNp hNp _ _ h₁

theorem loops_probability_ge (hN4 : 4 ≤ N) {n k r : ℕ} {W c : ℤ} (hn : Odd n) (hnm : n ≤ m) (hk : N = 2 * n * k) (hNW : (N : ℤ) = r * W)
    (hW : Even W) (hc : Even c) (h₁ : n + 1 + 2 * m ≤ c) (h₂ : c + 2 * m ≤ W) (hm : 4 * m < N) :
    ((1 / ((1 + q.val ^ 2) * (n + 1) ^ 2)) ^ 2 * (measure (boxGraph (0, 0) m) (torusRCFKParameters q) (.free ∅)).real
        (connectivityEvent _ ⟨(0, 0), by simp [mem_latticeBox]⟩ ⟨(n, n), by simp [mem_latticeBox]; omega⟩)) ^ (r * k) ≤
      q.val ^ 2 * torusRCProbability hN hN q {A | ∃ T : Finset (Loop hN hN (rcSmoothing A)), T.card = r ∧
        ∀ l ∈ T, loopVertical _ _ (checkerArrows_compatible hN hN (rcSmoothing A)) ⟨0, hNp⟩ l = 1} := by
  set b := (measure (boxGraph (0, 0) m) (torusRCFKParameters q) (.free ∅)).real _
  have hq : 0 < q.val ^ 2 := pow_pos (zero_lt_one.trans_le q.2) _
  have hb : 0 ≤ b := MeasureTheory.measureReal_nonneg
  have hn0 := hn.pos
  obtain ⟨i, -, -, -, hX⟩ := exists_strip_chains hN hNp q hn hk r (fun s => s * W) fun s => hW.mul_left _
  let B : Set (RCConfig N N) := {A | ∀ s < r, Blocked hNp A (s * W) (n + 1)}
  have hB : ((1 / ((1 + q.val ^ 2) * (n + 1) ^ 2)) ^ 2) ^ (r * k) ≤ q.val ^ 2 * torusRCProbability hN hN q B := by
    have h := torusRCProbability_translatedDual_lower hN hN q B
    rw [div_le_iff₀' hq] at h
    exact hX.trans ((torusRCProbability_mono hN hN q fun A (hA : ∀ s < r, conn hNp A _ _ _) s hs => blocked_dual hN (hA s hs)).trans h)
  let T (p : ℕ × ℕ) : TorusSymm N := .shift (p.1 * W + c) (2 * (n * p.2)) ((hW.mul_left _).add hc) (even_two_mul _)
  let τ (p : ℕ × ℕ) (e : Fin N × Fin N) : Fin N × Fin N := cellAt hNp ((T p).cell (e.1.val, e.2.val))
  have hτ p : Function.Bijective (τ p) := (T p).cell_bijective hNp
  have h₃ := probability_mul_prod_le hN q (range r ×ˢ range k) (fun p => τ p '' boxCells hN hNp hN4 hm)
    (fun p => {A | conn hNp A Set.univ (p.1 * W + c, 2 * (n * p.2)) (p.1 * W + c, 2 * (n * (p.2 + 1)))})
    (fun p => isUpperSet_conn _ _ _) (fun _ => b) (fun _ => hb) (fun p => ?_) B fun p hp A hA A' _ hAA' s hs y y' h => ?_
  · rw [prod_const, card_product, card_range, card_range] at h₃
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right hB (pow_nonneg hb _)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₃.trans (torusRCProbability_mono hN hN q fun A hA => ?_)) hq.le
    refine exists_loops hN (w := n + 1) (by omega) (by omega) (by omega) hNW hW hc hA.1 fun s hs => ?_
    have := conn_chain (hNp := hNp) (S := Set.univ) (fun l : ℕ => (s * W + c, 2 * ((n : ℤ) * l))) k trivial
      (by simpa using (hW.mul_left _).add hc) fun l hl => by
        simpa using hA.2 (s, l) (mem_product.2 ⟨mem_range.2 hs, mem_range.2 hl⟩)
    have hN' : (N : ℤ) = 2 * (n * k) := by exact_mod_cast hk.trans (mul_assoc ..)
    simpa [hN'] using this
  · have h₄ := free_box_le hN hNp q hN4 hm (connectivityEvent _ ⟨(0, 0), by simp [mem_latticeBox]⟩ ⟨(n, n), by simp [mem_latticeBox]; omega⟩)
      {A | conn hNp A Set.univ (0, 0) (0, 2 * n)} fun C hC => ?_
    · rw [← (T p).torusRCProbability_act hN hNp q {A | ∀ e ∉ boxCells hN hNp hN4 hm, A e = false},
        ← (T p).torusRCProbability_act hN hNp q (_ ∩ _)] at h₄
      refine le_trans (mul_le_mul_of_nonneg_left (torusRCProbability_mono hN hN q ?_) hb)
        (h₄.trans (torusRCProbability_mono hN hN q ?_))
      · exact fun A hA e he => hA (τ p e) fun ⟨e', he', h⟩ => he ((hτ p).1 h ▸ he')
      · refine fun A hA => ⟨(T p).conn_act hA.1 (fun _ _ => trivial) (by simp [T, TorusSymm.shift]) (by
          simp only [T, TorusSymm.shift, Prod.mk.injEq]; constructor <;> ring), fun e he => ?_⟩
        obtain ⟨e', rfl⟩ := (hτ p).2 e
        exact hA.2 e' fun h => he ⟨e', h, rfl⟩
    · exact boxExtension_conn hN hNp hN4 hm hC (by simp) (by simp; ring)
  · refine hA s hs y y' ?_
    unfold conn at h ⊢
    rwa [region_congr hNp fun u v hu hv huv => (hAA' _ ?_).symm]
    rintro ⟨e, he, h'⟩
    obtain ⟨z, hz₁, hz₂, rfl⟩ := boxCells_column hN hNp hN4 hm he
    have h₅ := ((cellAt_congr hNp).1 (((cellAt_congr hNp).2 ((T p).cell_mod _ z ?_ ?_)).symm.trans h')).1
    rotate_left
    · simp only [cellAt, periodicCoordinate_val]; exact Int.mod_modEq _ _
    · simp only [cellAt, periodicCoordinate_val]; exact Int.mod_modEq _ _
    have h₆ : W ∣ max u.1 v.1 - s * W - (z.1 + c) := by
      have := (Dvd.intro_left _ hNW.symm : W ∣ N).trans h₅.dvd
      simp only [T, TorusSymm.shift] at this
      convert (this.add (Dvd.intro_left (p.1 : ℤ) rfl)).sub (Dvd.intro_left (s : ℤ) rfl) using 1
      ring
    have h₇ := hu.1; have h₈ := hv.1; have h₉ := (abs_eq (zero_le_one' ℤ)).1 huv
    simp only [Set.mem_Icc] at h₇ h₈
    have := Int.eq_zero_of_abs_lt_dvd h₆ (by rw [abs_lt]; omega)
    omega

end PottsDiscontinuity.TorusRC
