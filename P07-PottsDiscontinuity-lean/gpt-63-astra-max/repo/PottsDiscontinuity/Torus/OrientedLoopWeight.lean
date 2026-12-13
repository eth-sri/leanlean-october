module

public import PottsDiscontinuity.TorusLoops.FiniteEnergy
public import PottsDiscontinuity.TorusLoops.WindingClusterCount
public import PottsDiscontinuity.TorusTopology.Turning

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.Torus

open TorusLoops SixVertex Finset Classical

section

variable {N M : ℕ}

/-!
# Winding nets and the torus Euler relation

A net is a single actual open cluster carrying two conserved rational one-cycles
with independent lifted winding classes. The full cellular homology calculation
identifies those classes with the two displacement coordinates. The cellular
intersection criterion and cluster localization prove the net/handle equivalence.
-/

/-- The determinant of the two lifted displacement classes. -/
def diamondWindingDeterminant (A : RCConfig N M) (f g : OpenDiamondEdge A → ℚ) : ℚ :=
  diamondHorizontalDisplacement A f * diamondVerticalDisplacement A g -
    diamondVerticalDisplacement A f * diamondHorizontalDisplacement A g

/-- One actual cluster carries two independent torus winding classes.
Rational conserved one-cycles are the cellular homology model; the support premise
requires both classes to be carried by the same connected cluster. -/
def HasWindingNet (hN : Even N) (hM : Even M) (A : RCConfig N M) : Prop :=
  ∃ c : (diamondOpenGraph hN hM true A).ConnectedComponent,
    ∃ f g : diamondCycleSpace hN hM A,
      SupportedOnDiamondCluster hN hM A c f ∧ SupportedOnDiamondCluster hN hM A c g ∧
        diamondWindingDeterminant A f.val g.val ≠ 0

theorem ribbonIntersection_eq_zero_iff_windingDeterminant_zero (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (A : RCConfig N M) (f g : diamondCycleSpace hN hM A) :
    ribbonIntersection hN hM A f g = 0 ↔ diamondWindingDeterminant A f.val g.val = 0 := by
  have hn : (N * M : ℚ) ≠ 0 := by positivity
  simp [diamondWindingDeterminant, ←
    ribbonIntersection_mul_area_subgraph hN hM hNp hMp A f g, mul_eq_zero, hn, false_or]

theorem ribbonHandleCount_one_iff_net_of_pos (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (A : RCConfig N M) :
    ribbonHandleCount hN hM A = 1 ↔ HasWindingNet hN hM A := by
  constructor
  · intro hh
    obtain ⟨f, g, hfg⟩ := (ribbonHandleCount_one_iff_intersection_nonzero hN hM A).mp hh
    obtain ⟨c, hc⟩ := exists_cluster_intersection_nonzero hN hM A f g hfg
    refine ⟨c, diamondClusterCycle hN hM A c f, diamondClusterCycle hN hM A c g,
      diamondClusterCycle_supported hN hM A c f, diamondClusterCycle_supported hN hM A c g, ?_⟩
    exact fun he => hc ((ribbonIntersection_eq_zero_iff_windingDeterminant_zero
      hN hM hNp hMp A _ _).mpr he)
  · rintro ⟨c, f, g, _, _, hfg⟩
    apply (ribbonHandleCount_one_iff_intersection_nonzero hN hM A).mpr
    exact ⟨f, g, fun he => hfg ((ribbonIntersection_eq_zero_iff_windingDeterminant_zero
      hN hM hNp hMp A f g).mp he)⟩

/-- The genus-one component criterion is exactly the winding-defined net condition. -/
theorem ribbonHandleCount_one_iff_net (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    ribbonHandleCount hN hM A = 1 ↔ HasWindingNet hN hM A := by
  by_cases hn : N = 0
  · subst N
    have ha : A = closedRCConfig 0 M := by funext v; exact Fin.elim0 v.1
    have hh : ribbonHandleCount hN hM A = 0 := by rw [ha, ribbonHandleCount_closed]
    have he : ¬HasWindingNet hN hM A := by rintro ⟨c, _⟩; exact isEmptyElim c
    simp_all
  · by_cases hm : M = 0
    · subst M
      have he : ¬HasWindingNet hN hM A := by rintro ⟨c, _⟩; exact isEmptyElim c
      tauto
    · exact ribbonHandleCount_one_iff_net_of_pos hN hM (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hm) A

/-- The paper's net indicator, defined through the actual cluster winding condition. -/
def rcNetIndicator (hN : Even N) (hM : Even M) (A : RCConfig N M) : ℕ := 
  if HasWindingNet hN hM A then 1 else 0

theorem ribbonHandleCount_eq_netIndicator (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    ribbonHandleCount hN hM A = rcNetIndicator hN hM A := by
  by_cases hn : HasWindingNet hN hM A
  · simp [(ribbonHandleCount_one_iff_net hN hM A).mpr, rcNetIndicator, hn, ite_true]
  · have hh : ribbonHandleCount hN hM A ≠ 1 := fun h => hn ((ribbonHandleCount_one_iff_net hN hM A).mp h)
    have hb := ribbonHandleCount_le_one hN hM A
    have hz : ribbonHandleCount hN hM A = 0 := by omega
    simp [hz, rcNetIndicator, hn]

/-- The torus Euler/net identity, using actual cluster, boundary-loop and open-edge counts. -/
theorem euler_netIndicator (hN : Even N) (hM : Even M) (A : RCConfig N M) :
    2 * clusterCount hN hM true A + openCount A =
      rcLoopCount hN hM A + N * M / 2 + 2 * rcNetIndicator hN hM A := by
  simp [ribbonHandleCount_eq_netIndicator, euler_ribbonHandleCount]

/-!
# The torus random-cluster loop weight identity

The proved Euler/net relation converts the critical RC weight into the loop weight
of Lemma 3.9, with the exact real-power normalization from the paper.
-/

/-- The exact factor C = q^(NM/4) (1 + sqrt q)^(-NM). -/
def torusNormalization (q : Set.Ici (1 : ℝ)) (N M : ℕ) : ℝ :=
  q.val ^ ((N * M : ℝ) / 4) * (1 + Real.sqrt q.val) ^ (-(N * M : ℝ))

theorem torusNormalization_pos (q : Set.Ici 1) (N M : ℕ) :
    0 < torusNormalization q N M := by
  unfold torusNormalization
  apply mul_pos <;> apply Real.rpow_pos_of_pos
  · grind
  · positivity

theorem torusNormalization_eq_sqrt_pow (hN : Even N) (q : Set.Ici 1) :
    torusNormalization q N M =
      Real.sqrt q.val ^ (N * M / 2) / (1 + Real.sqrt q.val) ^ (N * M) := by
  have ht := Nat.mul_div_cancel' (hN.mul_right M).two_dvd
  have hv : (N * M / 2 : ℕ) = (N * M : ℝ) / 2 := by
    have he : (2 : ℝ) * (N * M / 2 : ℕ) = N * M := by exact_mod_cast ht
    linarith
  have hs : Real.sqrt q.val ^ (N * M / 2) = q.val ^ ((N * M : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_trans (by norm_num) q.property)]
    grind
  rw [torusNormalization, ← hs, Real.rpow_neg (by positivity), ← Nat.cast_mul, Real.rpow_natCast]
  rfl

/-- Lemma 3.9 on the actual indexed torus graph and the winding-defined net indicator. -/
theorem torusRCWeight_eq_loopWeight (hN : Even N) (hM : Even M) (q : Set.Ici 1)
    (A : RCConfig N M) :
    torusRCWeight hN hM q A = torusNormalization q N M *
      Real.sqrt q.val ^ (rcLoopCount hN hM A + 2 * rcNetIndicator hN hM A) := by
  let t := Real.sqrt q.val
  let d := 1 + t
  have hp : (rcCriticalParameter q).val = t / d := rfl
  have hc : 1 - (rcCriticalParameter q).val = 1 / d := by
    grind
  have hk : q.val ^ clusterCount hN hM true A = t ^ (2 * clusterCount hN hM true A) := by
    calc
      _ = (t ^ 2) ^ clusterCount hN hM true A :=
        congrArg (fun x : ℝ => x ^ clusterCount hN hM true A) (Real.sq_sqrt
          (le_trans (by norm_num) q.property)).symm
      _ = _ := (pow_mul _ _ _).symm
  have he := euler_netIndicator hN hM A
  have hn : openCount A + 2 * clusterCount hN hM true A =
      N * M / 2 + (rcLoopCount hN hM A + 2 * rcNetIndicator hN hM A) := by omega
  calc
    _ =
        (t ^ openCount A * t ^ (2 * clusterCount hN hM true A)) /
          (d ^ openCount A * d ^ closedCount A) := by
      rw [torusRCWeight, hc, hp, hk, div_pow, div_pow, one_pow]
      ring
    _ = t ^ (openCount A + 2 * clusterCount hN hM true A) /
        d ^ (openCount A + closedCount A) := by rw [pow_add, pow_add]
    _ = (t ^ (N * M / 2) / d ^ (N * M)) *
        t ^ (rcLoopCount hN hM A + 2 * rcNetIndicator hN hM A) := by
      rw [hn, openCount_add_closedCount, pow_add]
      ring
    _ = _ := by rw [torusNormalization_eq_sqrt_pow hN]

/-! # The corrected RC summand with the homological `ell₀` statistic -/

/-- The RC summand in Corollary 3.13, with `ell₀` taken to be the homological loop count
`windingLoopCount` (loops with nonzero vertical or horizontal seam winding). -/
def torusCorrectedRCWeight
    (hN : Even N) (hM : Even M) (i : Fin N) (j : Fin M)
    (q : Set.Ici (1 : ℝ)) (A : RCConfig N M) : ℝ :=
  torusRCWeight hN hM q A *
    (2 / Real.sqrt q.val) ^ windingLoopCount hN hM i j A /
      q.val ^ rcNetIndicator hN hM A

/-- The homological loop count is a subset cardinality of the full loop carrier. -/
theorem windingLoopCount_le_rcLoopCount
    (hN : Even N) (hM : Even M) (i : Fin N) (j : Fin M) (A : RCConfig N M) :
    windingLoopCount hN hM i j A ≤ rcLoopCount hN hM A := by
  unfold windingLoopCount
  calc
    _ ≤
        Finset.univ.card :=
      Finset.card_le_card (Finset.filter_subset _ _)

/-- Lemma 3.9 rewrites the corrected RC summand as one factor per
homologically contractible or winding loop, with `ell₀` taken to be the homological
count `windingLoopCount`. -/
theorem torusCorrectedRCWeight_eq_loopFactors
    (hN : Even N) (hM : Even M) (i : Fin N) (j : Fin M)
    (q : Set.Ici 1) (A : RCConfig N M) :
    torusCorrectedRCWeight hN hM i j q A =
      torusNormalization q N M *
        2 ^ windingLoopCount hN hM i j A *
          Real.sqrt q.val ^
            (rcLoopCount hN hM A - windingLoopCount hN hM i j A) := by
  let t := Real.sqrt q.val
  let ell := rcLoopCount hN hM A
  let ell₀ := windingLoopCount hN hM i j A
  let s := rcNetIndicator hN hM A
  have hq : 0 ≤ q.val := le_trans (by norm_num) q.property
  have ht : 0 < t := Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) q.property)
  have ht2 : t ^ 2 = q.val := Real.sq_sqrt hq
  have hell : ell₀ ≤ ell := windingLoopCount_le_rcLoopCount ..
  have hqpow : q.val ^ s = t ^ (2 * s) := by
    simp [ht2, pow_mul]
  have hratio : (2 / t) ^ ell₀ = 2 ^ ell₀ / t ^ ell₀ := by
    rw [div_pow]
  have hsplit : ell + 2 * s = (ell - ell₀) + (ell₀ + 2 * s) := by omega
  unfold torusCorrectedRCWeight
  rw [torusRCWeight_eq_loopWeight, hratio, hqpow, hsplit, pow_add, pow_add]; field_simp [ne_of_gt, pow_ne_zero]; ring

end

section

variable {N M : ℕ}
variable (ω₀ : ArrowConfig N M) (s : Smoothing N M) (h₀ : CompatibleConfig ω₀ s)

/-!
# All loop orientations, with no existence choices

Choosing one Boolean per canonical cyclic loop reconstructs an arrow field compatible
with the given smoothing. The construction and its inverse are proved explicitly.
Thus there really are exactly two independent orientations per smoothed loop.
-/

/-- Orient each edge according to the Boolean attached to its canonical loop. -/
def orientArrows (F : DirectedLoop ω₀ s h₀ → Bool) : ArrowConfig N M where
  horiz v := if ω₀.horiz v then F (loopOfDart ω₀ s h₀ (v, .east))
    else !F (loopOfDart ω₀ s h₀ (v, .east))
  vert v := if ω₀.vert v then F (loopOfDart ω₀ s h₀ (v, .north))
    else !F (loopOfDart ω₀ s h₀ (v, .north))

/-- The reconstructed orientation, evaluated on any edge slot. -/
theorem dartOut_orientArrows (F : DirectedLoop ω₀ s h₀ → Bool) (d : Dart N M) :
    dartOut (orientArrows ω₀ s h₀ F) d =
      if dartOut ω₀ d then F (loopOfDart ω₀ s h₀ d) else !F (loopOfDart ω₀ s h₀ d) := by
  have hb : ∀ a b : Bool, Bool.not (if a then b else !b) = if !a then b else !b := by decide
  rcases d with ⟨⟨i, j⟩, p⟩
  cases p with
  | east => rfl
  | north => rfl
  | west =>
    exact hb ..
  | south =>
    exact hb ..

/-- Independent loop reversals preserve every local in-to-out strand pairing. -/
theorem orientArrows_compatible (F : DirectedLoop ω₀ s h₀ → Bool) :
    CompatibleConfig (orientArrows ω₀ s h₀ F) s := by
  have hlocal : ∀ b l r d u : Bool,
      (∀ p : Port, localOut l r d u (pairedPort b p) = !localOut l r d u p) →
        Compatible b l r d u := by decide
  intro v
  apply hlocal
  intro p
  have hd : dartOut (orientArrows ω₀ s h₀ F) (strandReverse s (v, p)) =
      !dartOut (orientArrows ω₀ s h₀ F) (v, p) := by
    grind [dartOut_orientArrows, loopOfDart_strandReverse, dartOut_strandReverse]
  exact hd

/-- Encoding recovers every prescribed loop orientation. -/
theorem loopOrientation_orientArrows (F : DirectedLoop ω₀ s h₀ → Bool) :
    loopOrientation ω₀ s h₀ (orientArrows ω₀ s h₀ F)
      (orientArrows_compatible ω₀ s h₀ F) = F := by
  funext q
  refine Quotient.inductionOn q ?_
  intro d
  change dartOut (orientArrows ω₀ s h₀ F) d.val = F (directedLoopOf ω₀ s h₀ d)
  simp [dartOut_orientArrows, d.property, loopOfDart_of_out]

/-- Decoding the orientation of a compatible arrow field recovers all of its arrows. -/
theorem orientArrows_loopOrientation (ω : ArrowConfig N M) (h : CompatibleConfig ω s) :
    orientArrows ω₀ s h₀ (loopOrientation ω₀ s h₀ ω h) = ω := by
  apply ArrowConfig.ext
  · funext v
    exact (dartOut_eq_loopOrientation ω₀ s h₀ ω h (v, .east)).symm
  · funext v
    exact (dartOut_eq_loopOrientation ω₀ s h₀ ω h (v, .north)).symm

/-- Compatible arrow fields are precisely independent Boolean orientations of the loops. -/
def orientationEquiv : {ω : ArrowConfig N M // CompatibleConfig ω s} ≃
    (DirectedLoop ω₀ s h₀ → Bool) where
  toFun x := loopOrientation ω₀ s h₀ x.val x.property
  invFun F := ⟨orientArrows ω₀ s h₀ F, orientArrows_compatible ω₀ s h₀ F⟩
  left_inv x := Subtype.ext (orientArrows_loopOrientation ω₀ s h₀ x.val x.property)
  right_inv := loopOrientation_orientArrows ω₀ s h₀

end

section

variable {N M : ℕ}

/-!
# Turning weights of oriented loop configurations

By the turning theorem for lifted midpoint loops the only possible rotation
numbers are 0 (winding) and ±1 (contractible).
-/

/-- Product of the exponential full-turn weights of all oriented loops. -/
def orientedLoopWeight (lam : ℝ) (ω : ArrowConfig N M)
    (s : Smoothing N M) (h : CompatibleConfig ω s) : ℝ :=
  ∏ q : DirectedLoop ω s h, Real.exp (lam * loopRotationNumber ω s h q)

/-- Loop-factor product for an explicit Boolean choice of each canonical loop direction. -/
def chosenLoopWeight (lam : ℝ) (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (F : Loop hN hM (rcSmoothing A) → Bool) : ℝ :=
  ∏ q : Loop hN hM (rcSmoothing A),
    Real.exp (lam * (if F q then
      loopRotationNumber (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM (rcSmoothing A)) q else
      -loopRotationNumber (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM (rcSmoothing A)) q))

/-- The exponential loop weight agrees with the local turn product. -/
theorem orientedLoopWeight_eq_smoothingWeight (lam : ℝ) (ω : ArrowConfig N M)
    (s : Smoothing N M) (h : CompatibleConfig ω s) :
    orientedLoopWeight lam ω s h = smoothingWeight lam ω s := by
  unfold orientedLoopWeight
  rw [← Real.exp_sum]
  have hsum :
      ∑ q : DirectedLoop ω s h,
        lam * loopRotationNumber ω s h q =
      lam / 4 * (∑ q : DirectedLoop ω s h, (loopTurn ω s h q : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [loopTurn_eq_four_mul_rotationNumber]
    push_cast
    ring
  rw [hsum]
  have hturn :
      (∑ q : DirectedLoop ω s h, loopTurn ω s h q : ℝ) =
        totalQuarterTurn ω s := by
    exact_mod_cast sum_loopTurn ω s h
  rw [hturn]
  exact (smoothingWeight_eq_exp h lam).symm

/-- Reorientation identifies the cyclic-loop weight with the Boolean loop-factor product. -/
theorem orientedLoopWeight_eq_chosenLoopWeight (lam : ℝ) (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (ω : ArrowConfig N M)
    (h : CompatibleConfig ω (rcSmoothing A)) :
    orientedLoopWeight lam ω (rcSmoothing A) h =
      chosenLoopWeight lam hN hM A
        (loopOrientation (checkerArrows N M) (rcSmoothing A)
          (checkerArrows_compatible hN hM (rcSmoothing A)) ω h) := by
  let e := loopReorientEquiv (checkerArrows N M) ω (rcSmoothing A)
    (checkerArrows_compatible hN hM (rcSmoothing A)) h
  unfold orientedLoopWeight chosenLoopWeight
  rw [← e.prod_comp]
  apply Finset.prod_congr rfl
  intro q _
  rw [loopRotationNumber_reorient]

/-- Summing the oriented loop weights gives one factor `2` per winding loop and
one factor `sqrt q` per zero-winding loop. -/
theorem sum_chosenLoopWeight_eq_loopFactors (lam qval : ℝ)
    (hLam : Real.exp lam + Real.exp (-lam) = Real.sqrt qval)
    (hN : Even N) (hM : Even M) (i : Fin N) (j : Fin M) (A : RCConfig N M) :
    (∑ F : Loop hN hM (rcSmoothing A) → Bool,
      chosenLoopWeight lam hN hM A F) =
      2 ^ windingLoopCount hN hM i j A *
        Real.sqrt qval ^ (rcLoopCount hN hM A - windingLoopCount hN hM i j A) := by
  let W := windingLoopSet hN hM i j A
  let rot (q : Loop hN hM (rcSmoothing A)) :=
    loopRotationNumber (checkerArrows N M) (rcSmoothing A)
      (checkerArrows_compatible hN hM (rcSmoothing A)) q
  have hp :
      (∑ F : Loop hN hM (rcSmoothing A) → Bool,
        ∏ q : Loop hN hM (rcSmoothing A),
          Real.exp (lam * (if F q then rot q else -rot q))) =
      ∏ q : Loop hN hM (rcSmoothing A),
        ∑ b : Bool, Real.exp (lam * (if b then rot q else -rot q)) := Finset.sum_prod_piFinset (Finset.univ : Finset Bool) (fun q : Loop hN hM (rcSmoothing A) => fun b => Real.exp (lam * (if b then rot q else -rot q)))
  have hlocal (q : Loop hN hM (rcSmoothing A)) :
      (∑ b : Bool, Real.exp (lam * (if b then rot q else -rot q))) =
        if q ∈ W then 2 else Real.sqrt qval := by
    by_cases hW : q ∈ W
    · have hr := (TorusTopology.turning _ _ _ i j q).1 (by
          simpa [W, windingLoopSet] using hW)
      change rot q = 0 at hr
      simp [*]
    · have hnotwind :
          ¬ (loopVertical (checkerArrows N M) (rcSmoothing A)
                (checkerArrows_compatible hN hM (rcSmoothing A)) j q ≠ 0 ∨
              loopSum (checkerArrows N M) (rcSmoothing A)
                (checkerArrows_compatible hN hM (rcSmoothing A)) (horizontalCross i) q ≠ 0) := by
        simpa [W, windingLoopSet] using hW
      rcases (TorusTopology.turning _ _ _ i j q).2 (by
        omega) (by
        omega) with hr | hr
      · change rot q = 1 at hr
        simp [*]
      · change rot q = -1 at hr
        simp [ite_eq_right hW, hr, hLam, add_comm]
  unfold chosenLoopWeight
  rw [hp]
  simp_rw [hlocal]
  have hsplit :
      (Finset.univ.filter fun q : Loop hN hM (rcSmoothing A) => q ∈ W).card +
          (Finset.univ.filter fun q : Loop hN hM (rcSmoothing A) => q ∉ W).card =
        Fintype.card (Loop hN hM (rcSmoothing A)) := by
    solve_by_elim [Finset.card_filter_add_card_filter_not]
  have hfilter :
      Finset.univ.filter (fun q : Loop hN hM (rcSmoothing A) => q ∈ W) = W := by
    ext q
    simp [W]
  have hcardcomp :
      (Finset.univ.filter fun q : Loop hN hM (rcSmoothing A) => q ∉ W).card =
        Fintype.card (Loop hN hM (rcSmoothing A)) - W.card := by
    have hs := hsplit
    rw [hfilter] at hs
    omega
  rw [Finset.prod_ite, hfilter]
  simp [Finset.prod_const]
  rw [hcardcomp]
  rfl

/-- The compatible arrow fields are exactly the Boolean loop orientations, so their
oriented weight sum is the same product of loop factors. -/
theorem sum_compatibleOrientedLoopWeight_eq_loopFactors (lam qval : ℝ)
    (hLam : Real.exp lam + Real.exp (-lam) = Real.sqrt qval)
    (hN : Even N) (hM : Even M) (i : Fin N) (j : Fin M) (A : RCConfig N M) :
    ∑ x : {ω : ArrowConfig N M // CompatibleConfig ω (rcSmoothing A)},
      orientedLoopWeight lam x.val (rcSmoothing A) x.property =
      2 ^ windingLoopCount hN hM i j A *
        Real.sqrt qval ^ (rcLoopCount hN hM A - windingLoopCount hN hM i j A) := by
  calc
    _ = ∑ F : Loop hN hM (rcSmoothing A) → Bool, chosenLoopWeight lam hN hM A F := by
      refine Fintype.sum_equiv (orientationEquiv (checkerArrows N M) (rcSmoothing A)
        (checkerArrows_compatible hN hM (rcSmoothing A))) _ _ ?_
      intro x
      exact orientedLoopWeight_eq_chosenLoopWeight ..
    _ = _ := sum_chosenLoopWeight_eq_loopFactors lam qval hLam hN hM i j A

/-- A failed compatibility condition forces a zero local product because one vertex
has no allowed smoothing. -/
theorem smoothingWeight_eq_zero_of_not_compatible (lam : ℝ) (ω : ArrowConfig N M)
    (s : Smoothing N M) (h : ¬ CompatibleConfig ω s) : smoothingWeight lam ω s = 0 := by
  obtain ⟨v, hv⟩ := not_forall.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ v); simp [turnWeight, hv]

/-- A smoothing contributes the sum of its compatible oriented-loop weights to the
six-vertex smoothing expansion. Incompatible arrow/smoothing pairs have zero local weight. -/
theorem sum_compatibleOrientedLoopWeight_eq_sum_smoothingWeight (lam : ℝ)
    (s : Smoothing N M) :
    ∑ x : {ω : ArrowConfig N M // CompatibleConfig ω s},
      orientedLoopWeight lam x.val s x.property =
      ∑ ω : ArrowConfig N M, smoothingWeight lam ω s := by
  have hsub :
      ∑ x : {ω : ArrowConfig N M // CompatibleConfig ω s}, smoothingWeight lam x.val s =
        ∑ ω : ArrowConfig N M, smoothingWeight lam ω s := by
    rw [← Finset.sum_subtype
      (Finset.univ.filter fun ω : ArrowConfig N M => CompatibleConfig ω s)
      (by intro ω; simp) (fun ω => smoothingWeight lam ω s), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hc : CompatibleConfig ω s
    · simp_all
    · simp [hc, smoothingWeight_eq_zero_of_not_compatible]
  calc
    _ = ∑ x : {ω : ArrowConfig N M // CompatibleConfig ω s}, smoothingWeight lam x.val s := by
      grind [Fintype.sum_congr, orientedLoopWeight_eq_smoothingWeight]
    _ = _ := hsub

/-- Lemma 3.10 in the corrected-weight form: the corrected RC weight is the
normalization times the sum of all compatible oriented-loop weights. -/
theorem torusCorrectedRCWeight_eq_normalization_mul_orientedSum
    (hN : Even N) (hM : Even M) (i : Fin N) (j : Fin M)
    (q : Set.Ici 1) (hq : 4 < q.val) (A : RCConfig N M) :
    torusCorrectedRCWeight hN hM i j q A =
      torusNormalization q N M *
        (∑ x : {ω : ArrowConfig N M // CompatibleConfig ω (rcSmoothing A)},
          orientedLoopWeight (Real.arcosh (Real.sqrt q.val / 2)) x.val
            (rcSmoothing A) x.property) := by
  calc
    _ =
        torusNormalization q N M *
          2 ^ windingLoopCount hN hM i j A *
            Real.sqrt q.val ^ (rcLoopCount hN hM A - windingLoopCount hN hM i j A) :=
      torusCorrectedRCWeight_eq_loopFactors hN hM i j q A
    _ = _ := by
      rw [sum_compatibleOrientedLoopWeight_eq_loopFactors
        (Real.arcosh (Real.sqrt q.val / 2)) q.val (exp_add_exp_neg_arcosh q.val hq) hN hM i j A]
      ring

end

end PottsDiscontinuity.Torus
