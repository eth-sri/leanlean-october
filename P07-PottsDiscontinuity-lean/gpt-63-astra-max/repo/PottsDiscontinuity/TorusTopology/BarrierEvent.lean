module

public import PottsDiscontinuity.Torus.OrientedLoopWeight
public import PottsDiscontinuity.TorusRC.AnnularExclusion

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.TorusTopology

open SixVertex Torus TorusRC CorrLength Finset TorusLoops
open scoped Classical

variable {N M : ℕ}

/-! Lifting the finite annular strip while retaining its horizontal coordinates.
The vertical coordinate is unwrapped, so a finite-strip crossing gives the exact
lifted event used in the barrier event B (`TorusRC.torusRCBarrier`). -/

/-- The representative with both coordinates in the fundamental rectangle. -/
def faceLift (u : FaceVertex N M true) : RotatedVertex :=
  ⟨(u.val.1.val,u.val.2.val),by
    change Even ((u.val.1.val : ℤ)+u.val.2.val)
    exact_mod_cast Nat.even_iff.2 (by
      simpa [checker,decide_eq_true_eq] using u.property)⟩

lemma faceLift_projects (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (u : FaceVertex N M true) : liftedFaceVertex hN hM hNp hMp (faceLift u) = u := by
  apply Subtype.ext
  exact Prod.ext (periodicCoordinate_nat hNp u.val.1) (periodicCoordinate_nat hMp u.val.2)

/-- The finite vertical annular strip, with horizontal seam edges removed.
Vertical seam edges are retained. -/
def finiteStripGraph (hN : Even N) (hM : Even M) (A : RCConfig N M) (K : ℕ) :
    SimpleGraph (FaceVertex N M true) :=
  SimpleGraph.fromEdgeSet {p | ∃ e : Fin N × Fin M, A e = true ∧ e.1.val ≠ 0 ∧
    (faceEndpoint hN hM true e false).val.1.val ≤ K ∧
    (faceEndpoint hN hM true e true).val.1.val ≤ K ∧
    p = s(faceEndpoint hN hM true e false,faceEndpoint hN hM true e true)}

/-- Lift one indexed strip edge from any prescribed lift of its initial vertex. -/
theorem finiteStrip_adj_lifts (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (A : RCConfig N M) (K : ℕ) {u v : FaceVertex N M true}
    (huv : (finiteStripGraph hN hM A K).Adj u v)
    (u' : RotatedVertex) (hproj : liftedFaceVertex hN hM hNp hMp u' = u)
    (hux : u'.val.1 = u.val.1.val) :
    ∃ v' : RotatedVertex, (liftedStripGraph hNp hMp A 0 K).Adj u' v' ∧
      liftedFaceVertex hN hM hNp hMp v' = v ∧ v'.val.1 = v.val.1.val := by
  rw [finiteStripGraph,SimpleGraph.fromEdgeSet_adj] at huv
  obtain ⟨⟨e,he,hx,hf,ht,hep⟩,_⟩ := huv
  rcases Sym2.eq_iff.1 hep with h | h
  · rcases h with ⟨rfl,rfl⟩
    obtain ⟨k,hk⟩ := exists_deck_edgeLift_of_projection hN hM hNp hMp e hx false u' hproj hux
    refine ⟨verticalDeck hM k (edgeLift e true),?_,?_,?_⟩
    · rw [← hk]
      refine ⟨verticalDeck_adj hM k (edgeLift_adj e),?_,?_,?_⟩
      · rw [verticalDeck_index,edgeLift_index]
        exact he
      · simp_all
      · change 0 ≤ (edgeLift e true).val.1 ∧ (edgeLift e true).val.1 ≤ K
        simp [*, edgeLift_x]
    · rw [verticalDeck_projects,edgeLift_projects]
    · apply edgeLift_x <;> assumption
  · rcases h with ⟨rfl,rfl⟩
    obtain ⟨k,hk⟩ := exists_deck_edgeLift_of_projection hN hM hNp hMp e hx true u' hproj hux
    refine ⟨verticalDeck hM k (edgeLift e false),?_,?_,?_⟩
    · rw [← hk]
      refine ⟨verticalDeck_adj hM k (edgeLift_adj e).symm,?_,?_,?_⟩
      · rw [verticalDeck_index,liftedEdgeIndex_comm,edgeLift_index]
        exact he
      · simp_all
      · change 0 ≤ (edgeLift e false).val.1 ∧ (edgeLift e false).val.1 ≤ K
        simp [*, edgeLift_x]
    · rw [verticalDeck_projects,edgeLift_projects]
    · apply edgeLift_x <;> assumption

/-- A finite annular walk lifts from any specified initial lift. -/
theorem finiteStrip_walk_lifts (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (A : RCConfig N M) (K : ℕ) {u v : FaceVertex N M true}
    (p : (finiteStripGraph hN hM A K).Walk u v)
    (u' : RotatedVertex) (hproj : liftedFaceVertex hN hM hNp hMp u' = u)
    (hux : u'.val.1 = u.val.1.val) :
    ∃ v' : RotatedVertex, (liftedStripGraph hNp hMp A 0 K).Reachable u' v' ∧
      liftedFaceVertex hN hM hNp hMp v' = v ∧ v'.val.1 = v.val.1.val := by
  induction p generalizing u' with
  | nil => exact ⟨u',SimpleGraph.Reachable.refl _,hproj,hux⟩
  | @cons u v w huv p ih =>
    obtain ⟨v',hadj,hv,hvx⟩ := finiteStrip_adj_lifts hN hM hNp hMp A K huv u' hproj hux
    obtain ⟨w',hreach,hw,hwx⟩ := ih v' hv hvx
    exact ⟨w',hadj.reachable.trans hreach,hw,hwx⟩

/-- The finite-strip crossing is an actual crossing in the integer cover (the rotated
lattice) used in `TorusRC`. -/
theorem finiteStrip_crossing_implies_lifted (hN : Even N) (hM : Even M)
    (hNp : 0 < N) (hMp : 0 < M) (A : RCConfig N M) (n : ℕ)
    (u v : FaceVertex N M true) (hu : u.val.1.val = 0) (hv : v.val.1.val = 3*n)
    (hreach : (finiteStripGraph hN hM A (3*n)).Reachable u v) :
    torusRCLeftStripCrossing hNp hMp A n := by
  obtain ⟨p⟩ := hreach
  obtain ⟨v',hr,_,hvx⟩ := finiteStrip_walk_lifts hN hM hNp hMp A (3*n) p (faceLift u)
    (faceLift_projects hN hM hNp hMp u) rfl
  exact ⟨faceLift u,v',by change (u.val.1.val : ℤ) = 0; exact_mod_cast hu,
    by omega,hr⟩

/-! A missing annular strip crossing makes the horizontal winding cocycle an
actual vertex coboundary. This proves the horizontal obstruction without an
assumed torus Jordan-curve theorem. -/

/-- Connection to the strip's right boundary, within the vertical annulus. -/
def stripReachesRight (hN : Even N) (hM : Even M) (A : RCConfig N M) (K : ℕ)
    (u : FaceVertex N M true) : Prop :=
  ∃ v, v.val.1.val = K ∧ (finiteStripGraph hN hM A K).Reachable u v

/-- The side of the barrier facing the right boundary, extended constantly
through the complementary horizontal interval. -/
def stripRightSide (hN : Even N) (hM : Even M) (A : RCConfig N M) (K : ℕ)
    (u : FaceVertex N M true) : Prop :=
  K ≤ u.val.1.val ∨ stripReachesRight hN hM A K u

lemma stripRightSide_iff_of_le (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (K : ℕ) (u : FaceVertex N M true) (hu : u.val.1.val ≤ K) :
    stripRightSide hN hM A K u ↔ stripReachesRight hN hM A K u := by
  constructor
  · rintro (h | h)
    · exact ⟨u,by omega,SimpleGraph.Reachable.refl _⟩
    · exact h
  · exact Or.inr

lemma stripRightSide_congr_of_reachable (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (K : ℕ) {u v : FaceVertex N M true}
    (hu : u.val.1.val ≤ K) (hv : v.val.1.val ≤ K)
    (h : (finiteStripGraph hN hM A K).Reachable u v) :
    stripRightSide hN hM A K u ↔ stripRightSide hN hM A K v := by
  rw [stripRightSide_iff_of_le hN hM A K u hu,stripRightSide_iff_of_le hN hM A K v hv]
  constructor
  · rintro ⟨w,hw,huw⟩
    exact ⟨w,hw,h.symm.trans huw⟩
  · rintro ⟨w,hw,hvw⟩
    exact ⟨w,hw,h.trans hvw⟩

lemma strip_endpoints_reachable (hN : Even N) (hM : Even M)
    (A : RCConfig N M) (K : ℕ) (e : OpenDiamondEdge A) (hx : e.val.1.val ≠ 0)
    (hf : (faceEndpoint hN hM true e.val false).val.1.val ≤ K)
    (ht : (faceEndpoint hN hM true e.val true).val.1.val ≤ K) :
    (finiteStripGraph hN hM A K).Reachable (faceEndpoint hN hM true e.val false)
      (faceEndpoint hN hM true e.val true) := by
  by_cases he : faceEndpoint hN hM true e.val false = faceEndpoint hN hM true e.val true
  · simp_all
  · apply SimpleGraph.Adj.reachable
    exact ⟨⟨e.val,e.property,hx,hf,ht,rfl⟩,he⟩

/-- The endpoint x coordinates are the index x and its predecessor, in the
checkerboard-dependent order. -/
lemma endpoint_x_coordinates (hN : Even N) (hM : Even M) (e : Fin N × Fin M) :
    (faceEndpoint hN hM true e false).val.1 = (if checker e then e.1 else prv e.1) ∧
    (faceEndpoint hN hM true e true).val.1 = if checker e then prv e.1 else e.1 := by
  cases hc : checker e <;> simp [faceEndpoint,faceEndpointRaw,hc]

/-- No left-to-right annular crossing gives a vertex potential for horizontal
seam intersection on every actual open indexed edge. -/
theorem exists_horizontal_seam_potential_of_no_strip_crossing
    (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (A : RCConfig N M) (n : ℕ) (hn : 0 < n) (hwidth : 3*n < N)
    (hno : ¬ torusRCLeftStripCrossing hNp hMp A n) :
    ∃ g : FaceVertex N M true → ℚ,
      ∀ e : OpenDiamondEdge A, diamondCoboundary hN hM A g e = diamondSeamCrossX e.val := by
  let K := 3*n
  let g : FaceVertex N M true → ℚ := fun u => if stripRightSide hN hM A K u then -1 else 0
  have hleft (u : FaceVertex N M true) (hu : u.val.1.val = 0) : g u = 0 := by
    have hr : ¬ stripReachesRight hN hM A K u := by
      rintro ⟨v,hv,hr⟩
      exact hno (finiteStrip_crossing_implies_lifted hN hM hNp hMp A n u v hu hv hr)
    simp [g,stripRightSide,hu,K,show ¬ 3*n ≤ 0 by omega,hr]
  have hright (u : FaceVertex N M true) (hu : K ≤ u.val.1.val) : g u = -1 := by
    simp [g,stripRightSide,hu]
  refine ⟨g,fun e => ?_⟩
  obtain ⟨hxf,hxt⟩ := endpoint_x_coordinates hN hM e.val
  rw [diamondCoboundary_apply]
  by_cases hx : e.val.1.val = 0
  · have hxe : e.val.1 = ⟨0,hNp⟩ := Fin.ext hx
    have hprv : (prv e.val.1).val + 1 = N := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNp.ne'
      simp [*]
    cases hc : checker e.val
    · simp only [hc,Bool.false_eq_true,ite_false] at hxf hxt
      have hf : K ≤ (faceEndpoint hN hM true e.val false).val.1.val := by omega
      have ht : (faceEndpoint hN hM true e.val true).val.1.val = 0 := by omega
      simp [hright _ hf, hleft _ ht, diamondSeamCrossX, hx, hc]
    · simp only [hc,ite_true] at hxf hxt
      have hf : (faceEndpoint hN hM true e.val false).val.1.val = 0 := by omega
      have ht : K ≤ (faceEndpoint hN hM true e.val true).val.1.val := by omega
      simp [hright _ ht, hleft _ hf, diamondSeamCrossX, hx, hc]
  · have hp := prv_val_of_pos e.val.1 (Nat.pos_of_ne_zero hx)
    by_cases heK : e.val.1.val ≤ K
    · have hf : (faceEndpoint hN hM true e.val false).val.1.val ≤ K := by
        cases hc : checker e.val <;> simp only [hc,Bool.false_eq_true,ite_true,ite_false] at hxf <;> rw [hxf] <;> omega
      have ht : (faceEndpoint hN hM true e.val true).val.1.val ≤ K := by
        cases hc : checker e.val <;> simp only [hc,Bool.false_eq_true,ite_true,ite_false] at hxt <;> rw [hxt] <;> omega
      have hg : g (faceEndpoint hN hM true e.val false) = g (faceEndpoint hN hM true e.val true) := by
        simp [g, propext (stripRightSide_congr_of_reachable hN hM A K hf ht
          (strip_endpoints_reachable hN hM A K e hx hf ht))]
      simp [hg, diamondSeamCrossX, hx]
    · simp [hright _ (by
          cases hc : checker e.val <;> simp only [hc,Bool.false_eq_true,ite_true,ite_false] at hxf <;> rw [hxf] <;> omega), hright _ (by
        cases hc : checker e.val <;> simp only [hc,Bool.false_eq_true,ite_true,ite_false] at hxt <;> rw [hxt] <;> omega), sub_self, diamondSeamCrossX, hx]

/-- B's missing left-strip crossing kills every primal horizontal winding. -/
theorem horizontal_displacement_zero_of_no_strip_crossing
    (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (A : RCConfig N M) (n : ℕ) (hn : 0 < n) (hwidth : 3*n < N)
    (hno : ¬ torusRCLeftStripCrossing hNp hMp A n)
    (f : diamondCycleSpace hN hM A) : diamondHorizontalDisplacement A f.val = 0 := by
  obtain ⟨g,hg⟩ := exists_horizontal_seam_potential_of_no_strip_crossing
    hN hM hNp hMp A n hn hwidth hno
  have he := diamondBoundary_pairing hN hM A g f.val
  rw [f.property] at he
  simp [Pi.zero_apply,mul_zero,Finset.sum_const_zero] at he
  have hw : diamondWindingX A f.val = 0 := by
    unfold diamondWindingX
    simp_rw [← hg]
    exact he.symm
  rw [← diamondWindingX_mul_period,hw,mul_zero]

/-! The zigzag seam bound, via the homotopic primal and dual ribbon shadows.
The boundary chain's signed intersection with the seam equals the medial loop's
vertical winding. A single open seam edge has only two incident boundary ends. -/

/-- The primal ribbon shadow and its medial loop have the same vertical
intersection with the horizontal seam. This is the zigzag cocycle comparison. -/
theorem loopBoundaryCycle_windingY (hN : Even N) (hM : Even M) (hMp : 0 < M)
    (j : Fin M) (A : RCConfig N M) (q : Loop hN hM (rcSmoothing A)) :
    diamondWindingY A (loopBoundaryCycle hN hM A q).val =
      loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q := by
  apply mul_left_cancel₀ (show (M : ℚ) ≠ 0 by positivity)
  simp [diamondWindingY_mul_period, loopBoundaryCycle_displacement_y, loop_vertical_displacement _ _ _ j q]

lemma loopVertical_translatedDual (hN : Even N) (hM : Even M) (j : Fin M)
    (A : RCConfig N M) (q : Loop hN hM (rcSmoothing A)) :
    loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing (translatedDual A))) j
      (translatedDualLoopEquiv hN hM A q) =
      -loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q := by
  unfold loopVertical
  rw [loopSum_translatedDual]
  have he : (fun d : Dart N M => verticalCross j (dartColumnShift (edgeReverse d))) =
      fun d => -verticalCross j d := by
    funext d
    have hx : verticalCross j (dartColumnShift (edgeReverse d)) =
        verticalCross j (edgeReverse d) := by
      rcases edgeReverse d with ⟨v,p⟩
      cases p <;> rfl
    rw [hx, verticalCross_edgeReverse]
  rw [he]
  simp [loopSum, Finset.sum_neg_distrib]

/-- Complement and column translation preserve the absolute vertical mass. -/
theorem verticalMass_translatedDual (hN : Even N) (hM : Even M) (j : Fin M)
    (A : RCConfig N M) :
    verticalMass _ _ (checkerArrows_compatible hN hM (rcSmoothing (translatedDual A))) j =
      verticalMass _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j := by
  unfold verticalMass
  rw [← (translatedDualLoopEquiv hN hM A).sum_comp]
  simp_rw [loopVertical_translatedDual, Int.natAbs_neg]

/-- If exactly one primal seam edge is open, every loop's vertical winding is
the difference of the two incidence indicators at that edge. -/
theorem loop_winding_of_single_open_seam (hN : Even N) (hM : Even M)
    (hMp : 0 < M) (j : Fin M) (A : RCConfig N M) (i₀ : Fin N)
    (hi₀ : A (i₀,⟨0,hMp⟩) = true)
    (honly : ∀ i : Fin N, i ≠ i₀ → A (i,⟨0,hMp⟩) = false)
    (q : Loop hN hM (rcSmoothing A)) :
    loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q =
      - (loopBoundaryCycle hN hM A q).val ⟨(i₀,⟨0,hMp⟩),hi₀⟩ := by
  rw [← loopBoundaryCycle_windingY hN hM hMp]
  unfold diamondWindingY
  rw [Finset.sum_eq_single ⟨(i₀,⟨0,hMp⟩),hi₀⟩]
  · simp [diamondSeamCrossY]
  · grind [diamondSeamCrossY]
  · simp

/-- One open primal seam edge permits at most two units of absolute vertical
loop winding. Geometric fixed-row crossings are not being counted here. -/
theorem verticalMass_le_two_of_single_open_seam (hN : Even N) (hM : Even M)
    (hMp : 0 < M) (j : Fin M) (A : RCConfig N M) (i₀ : Fin N)
    (hi₀ : A (i₀,⟨0,hMp⟩) = true)
    (honly : ∀ i : Fin N, i ≠ i₀ → A (i,⟨0,hMp⟩) = false) :
    verticalMass _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j ≤ 2 := by
  let q₁ := directedLoopOf _ _ (checkerArrows_compatible hN hM (rcSmoothing A))
    (ribbonEndEquiv hN hM ((i₀,⟨0,hMp⟩),true))
  let q₀ := directedLoopOf _ _ (checkerArrows_compatible hN hM (rcSmoothing A))
    (ribbonEndEquiv hN hM ((i₀,⟨0,hMp⟩),false))
  have hb (q : Loop hN hM (rcSmoothing A)) :
      ((loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q).natAbs : ℚ) ≤
        (if q₁ = q then 1 else 0) + (if q₀ = q then 1 else 0) := by
    rw [Nat.cast_natAbs, Int.cast_abs,
      loop_winding_of_single_open_seam hN hM hMp j A i₀ hi₀ honly q]
    change abs (- ((if q₁ = q then (1 : ℚ) else 0) - (if q₀ = q then 1 else 0))) ≤ _
    split_ifs <;> norm_num
  have hs := Finset.sum_le_sum (fun q (_ : q ∈ univ) => hb q)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hs
  exact_mod_cast hs

/-- If all but exactly one primal seam edge are open, then U ≤ 1. This is the upper
bound in the implication B ∩ C′ ⇒ U = 1 (`barrier_and_CPrime_imply_U_eq_one`).
The proof counts intersections through the dual shadow of each loop. -/
theorem rcVerticalWinding_le_one_of_seamAllButOneOpen
    (hN : Even N) (hM : Even M) (hMp : 0 < M) (j : Fin M) (A : RCConfig N M)
    (hA : TorusRC.torusRCSeamAllButOneOpen hMp A) :
    rcVerticalWinding hN hM j A ≤ 1 := by
  obtain ⟨i₀,hi₀,hother⟩ := hA
  have hb := verticalMass_le_two_of_single_open_seam hN hM hMp j
    (translatedDual A) (nxt i₀) (by
      rw [translatedDual, prv, nxt, Equiv.symm_apply_apply, hi₀, Bool.not_false]) (by
      intro i hi
      change Bool.not (A (prv i,⟨0,hMp⟩)) = false
      grind)
  rw [verticalMass_translatedDual hN hM j A] at hb
  have he := two_mul_verticalWindingCount hN (checkerArrows N M) (rcSmoothing A)
    (checkerArrows_compatible hN hM (rcSmoothing A)) j
  change verticalWindingCount _ _ _ j ≤ 1
  omega

/-! Boundary-loop chains span the primal conserved chains whenever the
horizontal displacement vanishes on all primal cycles. This replaces the
planar-lift separation argument by the proved exact cellular radical theorem. -/

/-- Transport a boundary-component function to the actual medial-loop carrier. -/
def loopBoundaryLabel (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (F : RibbonBoundaryComponent hN hM A → ℚ) : Loop hN hM (rcSmoothing A) → ℚ :=
  Quotient.lift (fun d => F (ribbonBoundaryOf hN hM A d)) (fun _ _ h => by
    apply congrArg F
    apply Quotient.sound
    rwa [ribbonBoundary_eq_directedStep])

/-- Expand a genuine cellular face boundary into individual medial-loop shadows. -/
theorem ribbonFaceBoundary_eq_sum_loopBoundaryCycles
    (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (F : RibbonBoundaryComponent hN hM A → ℚ) :
    ribbonFaceBoundary hN hM A F =
      ∑ q : Loop hN hM (rcSmoothing A),
        loopBoundaryLabel hN hM A F q • (loopBoundaryCycle hN hM A q).val := by
  funext e
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,loopBoundaryCycle, ribbonFaceBoundary,LinearMap.coe_mk,AddHom.coe_mk,loopBoundaryFunction_corner, mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib, Finset.sum_ite_eq,Finset.mem_univ,ite_true]; rfl

/-- Vanishing vertical winding on all loops kills the vertical displacement
of every actual cellular boundary. -/
theorem boundary_vertical_displacement_zero_of_loops_zero
    (hN : Even N) (hM : Even M) (j : Fin M) (A : RCConfig N M)
    (hzero : ∀ q : Loop hN hM (rcSmoothing A),
      loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q = 0)
    (f : diamondCycleSpace hN hM A) (hf : f ∈ ribbonBoundarySpace hN hM A) :
    diamondVerticalDisplacement A f.val = 0 := by
  obtain ⟨F,hF⟩ := hf
  have hF' : ribbonFaceBoundary hN hM A F = f.val := congrArg Subtype.val hF
  rw [← hF',ribbonFaceBoundary_eq_sum_loopBoundaryCycles,diamondVerticalDisplacement]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply Finset.sum_eq_zero
  intro q _
  rw [← Finset.mul_sum]
  have hq : -(∑ e, (loopBoundaryCycle hN hM A q).val e) = 0 := by
    change diamondVerticalDisplacement A (loopBoundaryCycle hN hM A q).val = 0
    simp [loopBoundaryCycle_displacement_y, loop_vertical_displacement _ _ _ j q, hzero, mul_zero]
  grind

/-- When all primal cycles are vertically aligned, each is an actual ribbon
boundary, by the exact intersection-radical theorem. -/
theorem mem_boundary_of_horizontal_displacement_zero
    (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (A : RCConfig N M)
    (hX : ∀ f : diamondCycleSpace hN hM A, diamondHorizontalDisplacement A f.val = 0)
    (f : diamondCycleSpace hN hM A) : f ∈ ribbonBoundarySpace hN hM A := by
  apply mem_ribbonBoundarySpace_of_intersection_zero hN hM A f
  intro g
  apply (ribbonIntersection_eq_zero_iff_windingDeterminant_zero hN hM hNp hMp A f g).2
  simp [diamondWindingDeterminant, hX]

/-- A nonzero vertical primal cycle with no horizontal primal homology forces
an actual vertically winding medial loop. -/
theorem exists_vertical_loop_of_aligned_vertical_cycle
    (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (j : Fin M) (A : RCConfig N M)
    (hX : ∀ f : diamondCycleSpace hN hM A, diamondHorizontalDisplacement A f.val = 0)
    (hY : ∃ f : diamondCycleSpace hN hM A, diamondVerticalDisplacement A f.val ≠ 0) :
    ∃ q : Loop hN hM (rcSmoothing A),
      loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q ≠ 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨f,hf⟩ := hY
  exact hf (boundary_vertical_displacement_zero_of_loops_zero hN hM j A hn f
    (mem_boundary_of_horizontal_displacement_zero hN hM hNp hMp A hX f))

/-! B intersect C prime forces U=1 on the exact events `TorusRC.torusRCBarrier` and
`TorusRC.torusCPrime` used in the proof of (3.15). The lower bound
uses finite cellular topology and the actual prescribed integer lifts. -/

/-- A nonzero vertical loop forces U ≥ 1, using evenness of total mass. -/
theorem one_le_U_of_vertical_loop (hN : Even N) (hM : Even M) (j : Fin M)
    (A : RCConfig N M)
    (hloop : ∃ q : Loop hN hM (rcSmoothing A),
      loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q ≠ 0) :
    1 ≤ rcVerticalWinding hN hM j A := by
  obtain ⟨q,hq⟩ := hloop
  have hb : (loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q).natAbs ≤
      verticalMass _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j :=
    Finset.single_le_sum (fun r _ => Nat.zero_le
      ((loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j r).natAbs))
      (Finset.mem_univ q)
  have he := two_mul_verticalWindingCount hN (checkerArrows N M) (rcSmoothing A)
    (checkerArrows_compatible hN hM (rcSmoothing A)) j
  change 2 * rcVerticalWinding hN hM j A = _ at he
  omega

/-- The lower bound in the implication B ∩ C′ ⇒ U = 1, for the exact corrected source
events: B and C prime give
at least one pair of vertical loop windings. -/
theorem one_le_U_of_barrier_and_CPrime
    (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (hNdiv : 8 ∣ N) (n : ℕ) (hnN : 8*n ≤ N)
    (A : RCConfig N M) (hB : A ∈ torusRCBarrier hNp hMp n)
    (hC : A ∈ torusCPrime hNp hMp hNdiv hM n) :
    1 ≤ rcVerticalWinding hN hM ⟨0,hMp⟩ A := by
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst n
    let u : RotatedVertex := ⟨(0,0),⟨0,rfl⟩⟩
    exact hB.1 ⟨u,u,rfl,rfl,SimpleGraph.Reachable.refl _⟩
  have hX := horizontal_displacement_zero_of_no_strip_crossing hN hM hNp hMp A n hn (by omega) hB.1
  have hY := exists_vertical_cycle_of_lifted_period hN hM hNp hMp A
    (N/2) N (sourceRightColumn N) (sourceRightColumn_even hNdiv)
      (torusCPrime_vertical_connection hNp hMp hNdiv hM n A hC)
  apply one_le_U_of_vertical_loop hN hM ⟨0,hMp⟩ A
  apply exists_vertical_loop_of_aligned_vertical_cycle <;> assumption

/-- B ∩ C′ forces U = 1: the exact statement consumed by the proof of (3.15), with no
topological premise added. -/
theorem barrier_and_CPrime_imply_U_eq_one
    (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (hNdiv : 8 ∣ N) (n : ℕ) (hnN : 8*n ≤ N)
    (A : RCConfig N M) (hB : A ∈ torusRCBarrier hNp hMp n)
    (hC : A ∈ torusCPrime hNp hMp hNdiv hM n) :
    rcVerticalWinding hN hM ⟨0,hMp⟩ A = 1 := Nat.le_antisymm
    (rcVerticalWinding_le_one_of_seamAllButOneOpen hN hM hMp ⟨0,hMp⟩ A hB.2)
    (one_le_U_of_barrier_and_CPrime hN hM hNp hMp hNdiv n hnN A hB hC)

/-- The exact topology contract `TorusRC.hBCU` of the (3.15) argument is discharged. -/
theorem hBCU_proved (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (hNdiv : 8 ∣ N) (n : ℕ) : hBCU hN hM hNp hMp hNdiv n :=
  fun hnN _hNM A hB hC =>
    barrier_and_CPrime_imply_U_eq_one hN hM hNp hMp hNdiv n hnN A hB hC

/-! Integral saturation of the actual ribbon face boundary map. Its edge
coefficients are differences, so flooring a rational face potential preserves
an integer boundary chain exactly. -/

/-- An integer-valued rational ribbon boundary has an integer face potential.
This is an exact saturation statement, not a rational approximation. -/
theorem exists_int_face_potential_of_integral_boundary
    (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (f : diamondCycleSpace hN hM A) (hf : f ∈ ribbonBoundarySpace hN hM A)
    (hint : ∀ e : OpenDiamondEdge A, ∃ z : ℤ, f.val e = z) :
    ∃ F : RibbonBoundaryComponent hN hM A → ℤ,
      ribbonFaceBoundary hN hM A (fun q => F q) = f.val := by
  obtain ⟨F,hF⟩ := hf
  refine ⟨fun q => ⌊F q⌋,?_⟩
  funext e
  obtain ⟨z,hz⟩ := hint e
  have he := congrFun (congrArg Subtype.val hF) e
  change F (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (e.val,true))) -
    F (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (e.val,false))) = f.val e at he
  rw [hz] at he
  have he' : F (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (e.val,true))) =
      F (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (e.val,false))) + z := by linarith
  change (⌊F (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (e.val,true)))⌋) -
    (⌊F (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (e.val,false)))⌋) = f.val e
  simp [*]

/-- A nonzero vertical boundary loop makes the entire primal intersection
pairing vanish, even when its primitive slope has a horizontal component. -/
theorem all_cycles_mem_boundary_of_vertical_loop
    (hN : Even N) (hM : Even M) (hNp : 0 < N) (hMp : 0 < M)
    (j : Fin M) (A : RCConfig N M) (q : Loop hN hM (rcSmoothing A))
    (hq : loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q ≠ 0)
    (f : diamondCycleSpace hN hM A) : f ∈ ribbonBoundarySpace hN hM A := by
  let b := loopBoundaryCycle hN hM A q
  have hy : diamondVerticalDisplacement A b.val ≠ 0 := by
    rw [show b = loopBoundaryCycle hN hM A q from rfl,
      loopBoundaryCycle_displacement_y,loop_vertical_displacement]
    positivity
  have hd (g : diamondCycleSpace hN hM A) :=
    (ribbonIntersection_eq_zero_iff_windingDeterminant_zero hN hM hNp hMp A b g).1
      (ribbonIntersection_zero_of_mem_boundary hN hM A b g ⟨loopBoundaryFunction hN hM A q,rfl⟩)
  apply mem_ribbonBoundarySpace_of_intersection_zero hN hM A f
  intro g
  apply (ribbonIntersection_eq_zero_iff_windingDeterminant_zero hN hM hNp hMp A f g).2
  grind [diamondWindingDeterminant]

/-! Integer boundary decompositions within a specified original primal cluster.
This retains winding multiplicity; a vertically winding loop need not wind
only once around the torus. -/

/-- Integer boundary labels on the medial-loop quotient. -/
def loopBoundaryIntLabel (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (F : RibbonBoundaryComponent hN hM A → ℤ) : Loop hN hM (rcSmoothing A) → ℤ :=
  Quotient.lift (fun d => F (ribbonBoundaryOf hN hM A d)) (fun _ _ h => by
    apply congrArg F
    apply Quotient.sound
    rwa [ribbonBoundary_eq_directedStep])

/-- Integer decomposition into boundary loops of the same actual primal
cluster. The integer coefficients are obtained by flooring a face potential. -/
theorem exists_integral_loop_expansion_supported
    (hN : Even N) (hM : Even M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent)
    (f : diamondCycleSpace hN hM A) (hf : f ∈ ribbonBoundarySpace hN hM A)
    (hs : SupportedOnDiamondCluster hN hM A c f)
    (hint : ∀ e : OpenDiamondEdge A, ∃ z : ℤ, f.val e = z) :
    ∃ a : Loop hN hM (rcSmoothing A) → ℤ,
      f.val = ∑ q with loopPrimalCluster hN hM A q = c,
        (a q : ℚ) • (loopBoundaryCycle hN hM A q).val := by
  obtain ⟨F,hF⟩ := exists_int_face_potential_of_integral_boundary hN hM A f hf hint
  refine ⟨loopBoundaryIntLabel hN hM A F,?_⟩
  funext e
  have he := congrFun hF e
  change F (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (e.val,true))) -
    F (ribbonBoundaryOf hN hM A (ribbonEndEquiv hN hM (e.val,false))) = f.val e at he
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,loopBoundaryCycle,
    ribbonFaceBoundary,LinearMap.coe_mk,AddHom.coe_mk,loopBoundaryFunction_corner,
    mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_filter,Finset.mem_univ,true_and,loopPrimalCluster_end]
  by_cases hc : diamondEdgeCluster hN hM A e = c
  · simpa [hc, loopBoundaryIntLabel, directedLoopOf, Quotient.lift_mk] using he.symm
  · simp [hc,ite_false,sub_self]
    exact hs e hc

/-- The integer loop expansion also preserves the exact seam intersection. -/
theorem windingY_eq_sum_of_loop_expansion
    (hN : Even N) (hM : Even M) (hMp : 0 < M) (j : Fin M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent)
    (f : diamondCycleSpace hN hM A) (a : Loop hN hM (rcSmoothing A) → ℤ)
    (ha : f.val = ∑ q with loopPrimalCluster hN hM A q = c,
      (a q : ℚ) • (loopBoundaryCycle hN hM A q).val) :
    diamondWindingY A f.val =
      ∑ q with loopPrimalCluster hN hM A q = c,
        a q * loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q := by
  simp [Int.cast_sum,Int.cast_mul]
  simp_rw [← loopBoundaryCycle_windingY hN hM hMp j A]
  rw [ha]
  simp [diamondWindingY,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- If b divides the winding of every incident loop, it divides the winding
of every integral conserved chain in that cluster. Rational span alone would
not justify this divisibility; the integral expansion does. -/
theorem windingY_multiple_of_incident_loop_windings
    (hN : Even N) (hM : Even M) (hMp : 0 < M) (j : Fin M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) (b : ℤ)
    (hb : ∀ q : Loop hN hM (rcSmoothing A), loopPrimalCluster hN hM A q = c →
      b ∣ loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q)
    (f : diamondCycleSpace hN hM A) (hf : f ∈ ribbonBoundarySpace hN hM A)
    (hs : SupportedOnDiamondCluster hN hM A c f)
    (hint : ∀ e : OpenDiamondEdge A, ∃ z : ℤ, f.val e = z) :
    ∃ z : ℤ, diamondWindingY A f.val = (b*z : ℤ) := by
  obtain ⟨a,ha⟩ := exists_integral_loop_expansion_supported hN hM A c f hf hs hint
  have hd : b ∣ ∑ q with loopPrimalCluster hN hM A q = c,
      a q * loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q := by
    apply Finset.dvd_sum
    intro q hq
    exact dvd_mul_of_dvd_right (hb q (Finset.mem_filter.1 hq).2) _
  obtain ⟨z,hz⟩ := hd
  refine ⟨z,?_⟩
  rw [windingY_eq_sum_of_loop_expansion hN hM hMp j A c f a ha,hz]

/-! The two possible nonzero vertical boundary values of one primal cluster.
Conservation and the proved incidence-degree bound suffice; no assertion that
these values are ±1 is made. -/

/-- Signed vertical winding is conserved at each original primal cluster. -/
theorem sum_vertical_winding_at_cluster_zero
    (hN : Even N) (hM : Even M) (j : Fin M) (A : RCConfig N M)
    (c : (diamondOpenGraph hN hM true A).ConnectedComponent) :
    ∑ q with loopPrimalCluster hN hM A q = c,
      loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q = 0 := by
  have he := loopDisplacementY_primal_sum hN hM A c
  simp [loopDisplacementY,loop_vertical_displacement _ _ _ j,
    Int.cast_mul,Int.cast_natCast] at he
  rw [← Finset.mul_sum] at he
  exact_mod_cast (mul_eq_zero.1 he).resolve_left (by exact_mod_cast (Fin.pos j).ne')

lemma values_of_support_card_le_two {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℤ) (hs : (S.filter fun x => f x ≠ 0).card ≤ 2)
    (hsum : ∑ x ∈ S, f x = 0) (q : α) (hq : q ∈ S) (hfq : f q ≠ 0) :
    ∀ r ∈ S, f r = 0 ∨ f r = f q ∨ f r = -f q := by
  intro r hr
  by_cases hfr : f r = 0
  · exact Or.inl hfr
  by_cases heq : q = r
  · grind
  have hc : ({q,r} : Finset α).card = 2 := by simp_all
  have he : S.filter (fun x => f x ≠ 0) = {q,r} :=
    (Finset.eq_of_subset_of_card_le (by
      grind) (by omega)).symm
  have hsum' : ∑ x ∈ S.filter (fun x => f x ≠ 0), f x = 0 := by
    rw [Finset.sum_filter_ne_zero]
    exact hsum
  grind

/-- All nonzero vertical loop windings at a cluster are the same up to sign.
Their common absolute value may exceed one, as required for helical classes. -/
theorem vertical_winding_values_at_cluster
    (hN : Even N) (hM : Even M) (i : Fin N) (j : Fin M) (A : RCConfig N M)
    (q : Loop hN hM (rcSmoothing A))
    (hq : loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q ≠ 0) :
    ∀ r : Loop hN hM (rcSmoothing A), loopPrimalCluster hN hM A r = loopPrimalCluster hN hM A q →
      loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j r = 0 ∨
      loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j r =
        loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q ∨
      loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j r =
        -loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q := by
  let c := loopPrimalCluster hN hM A q
  intro r hr
  exact values_of_support_card_le_two (univ.filter fun r => loopPrimalCluster hN hM A r = c) (fun r : Loop hN hM (rcSmoothing A) =>
    loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j r) (by
    apply (Finset.card_le_card ?_).trans (windingLoops_per_primalCluster_le_two hN hM i j A c)
    grind [windingLoopSet, Finset.mem_filter])
    (sum_vertical_winding_at_cluster_zero hN hM j A c) q (by grind) hq r (by grind)

/-- The winding of a vertically winding boundary loop divides the winding of
every integral conserved chain supported in its primal cluster. -/
theorem incident_vertical_winding_divides_integral_cycle
    (hN : Even N) (hM : Even M) (i : Fin N) (j : Fin M) (A : RCConfig N M)
    (q : Loop hN hM (rcSmoothing A))
    (hq : loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q ≠ 0)
    (f : diamondCycleSpace hN hM A)
    (hs : SupportedOnDiamondCluster hN hM A (loopPrimalCluster hN hM A q) f)
    (hint : ∀ e : OpenDiamondEdge A, ∃ z : ℤ, f.val e = z) :
    ∃ z : ℤ, diamondWindingY A f.val =
      (loopVertical _ _ (checkerArrows_compatible hN hM (rcSmoothing A)) j q * z : ℤ) := by
  apply windingY_multiple_of_incident_loop_windings hN hM (Fin.pos j) j A
    (loopPrimalCluster hN hM A q) _ ?_ f
    (all_cycles_mem_boundary_of_vertical_loop hN hM (Fin.pos i) (Fin.pos j) j A q hq f) hs hint
  intro r hr
  rcases vertical_winding_values_at_cluster hN hM i j A q hq r hr with h | h | h
  · simp [h]
  · rw [h]
  · simp [h]

end PottsDiscontinuity.TorusTopology
