module

public import PottsDiscontinuity.TorusTopology.CylinderCount

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.Torus

open Finset SixVertex
open scoped Classical

variable {N M : ℕ}

/-!
# Sector comparisons in Corollary 3.13

In the `U = 1` case the vertical two-loop structure is independent of the
horizontal winding.
-/

abbrev LoopChoiceRest (α : Type*) (a b : α) :=
  {x : α // x ≠ a ∧ x ≠ b}

def loopChoiceSplitMap {α : Type*} (a b : α)
    (F : α → Bool) : Bool × (Bool × (LoopChoiceRest α a b → Bool)) :=
  (F a, F b, fun x => F x.val)

def loopChoiceMergeMap {α : Type*} [DecidableEq α] (a b : α)
    (p : Bool × (Bool × (LoopChoiceRest α a b → Bool))) : α → Bool :=
  fun x => if hx : x = a then p.1 else if hy : x = b then p.2.1
    else p.2.2 ⟨x, hx, hy⟩

def loopChoiceSplitEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) :
    (α → Bool) ≃ Bool × (Bool × (LoopChoiceRest α a b → Bool)) where
  toFun := loopChoiceSplitMap a b
  invFun := loopChoiceMergeMap a b
  left_inv F := by
    funext x
    by_cases hxa : x = a
    · subst x
      simp [loopChoiceSplitMap, loopChoiceMergeMap]
    · by_cases hxb : x = b
      · subst x
        simp [loopChoiceSplitMap, loopChoiceMergeMap, hxa]
      · simp [loopChoiceSplitMap, loopChoiceMergeMap, hxa, hxb]
  right_inv p := by
    apply Prod.ext_iff.mpr
    constructor
    · simp [loopChoiceSplitMap, loopChoiceMergeMap]
    · apply Prod.ext_iff.mpr
      constructor
      · simp [loopChoiceSplitMap, loopChoiceMergeMap, hab.symm]
      · funext x
        simp [loopChoiceSplitMap, loopChoiceMergeMap, x.property.1, x.property.2]

@[simp] private theorem loopChoiceSplitEquiv_symm_apply {α : Type*} [Fintype α]
    [DecidableEq α] (a b : α) (hab : a ≠ b)
    (p : Bool × (Bool × (LoopChoiceRest α a b → Bool))) :
    (loopChoiceSplitEquiv a b hab).symm p = loopChoiceMergeMap a b p := rfl

private theorem sum_boolFunctionWeight_eq_four_mul_fixed
    {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α) (hab : a ≠ b) (f : α → Bool → ℝ)
    (ha : ∀ z, f a z = 1) (hb : ∀ z, f b z = 1) (ba bb : Bool) :
    ∑ F : α → Bool, ∏ x : α, f x (F x) =
      4 * (∑ G : LoopChoiceRest α a b → Bool,
        ∏ x : α, f x ((loopChoiceSplitEquiv a b hab).symm (ba, bb, G) x)) := by
  let e := loopChoiceSplitEquiv a b hab
  have hweight (u v : Bool) (G : LoopChoiceRest α a b → Bool) :
      ∏ x : α, f x (e.symm (u, v, G) x) =
        ∏ x : α, f x (e.symm (ba, bb, G) x) := by
    apply Finset.prod_congr rfl
    intro x _
    by_cases hxa : x = a
    · grind
    · by_cases hxb : x = b
      · grind
      · simp [e, loopChoiceSplitEquiv, loopChoiceMergeMap, hxa, hxb]
  calc
    _ = ∑ p : Bool × (Bool × (LoopChoiceRest α a b → Bool)),
          ∏ x : α, f x (e.symm p x) := by
      refine Fintype.sum_equiv e _ _ ?_
      intro F
      simp [e]
    _ = ∑ u : Bool, ∑ v : Bool,
          ∑ G : LoopChoiceRest α a b → Bool,
            ∏ x : α, f x (e.symm (u, v, G) x) := by
      simp_rw [Fintype.sum_prod_type]
    _ = ∑ u : Bool, ∑ v : Bool,
          ∑ G : LoopChoiceRest α a b → Bool,
            ∏ x : α, f x (e.symm (ba, bb, G) x) := by
      simp [*]
    _ = _ := by
      rw [Fintype.sum_bool, Fintype.sum_bool]
      ring

def downwardChoice (z : ℤ) : Bool := if z = 1 then false else true

private theorem downwardChoice_turn {z : ℤ} (hz : z = 1 ∨ z = -1) :
    (if downwardChoice z then z else -z) = -1 := by
  aesop

/-- For a configuration with `U = 1`, fixing the two vertical loop directions to
downward leaves exactly one quarter of its equal-weight orientation assignments.
Every such assignment lies in the six-vertex sector `|ω| = N/2 - 1`. -/
private theorem uOne_orientedLoopSum_le_four_mul_sectorSum
    (hN : Even N) (hM : Even M) (i : Fin N) (j : Fin M) (A : RCConfig N M)
    (lam : ℝ)
    (hU : rcVerticalWinding hN hM j A = 1) :
    ∑ x : {ω : ArrowConfig N M // CompatibleConfig ω (rcSmoothing A)},
      orientedLoopWeight lam x.val (rcSmoothing A) x.property ≤
      4 * (∑ ω : ArrowConfig N M with ω.absUp + 1 = N / 2,
        smoothingWeight lam ω (rcSmoothing A)) := by
  let s := rcSmoothing A
  let ω₀ := checkerArrows N M
  let h₀ := checkerArrows_compatible hN hM s
  obtain ⟨q₁, q₂, hqne, hchar, hv₁eq, hv₂eq⟩ :=
    PottsDiscontinuity.TorusTopology.U_one_vertical_loop_structure hN hM j A hU
  let v₂ := loopVertical ω₀ s h₀ j q₂
  have hv₂ : v₂ = 1 ∨ v₂ = -1 := Or.inr hv₂eq
  have hrot₁ := (TorusTopology.turning ω₀ s h₀ i j q₁).1 (Or.inl (by
    positivity))
  have hrot₂ := (TorusTopology.turning ω₀ s h₀ i j q₂).1 (Or.inl (by
    omega))
  let b₁ := downwardChoice (loopVertical ω₀ s h₀ j q₁)
  let b₂ := downwardChoice v₂
  let split := loopChoiceSplitEquiv q₁ q₂ hqne
  let choices (G : LoopChoiceRest (Loop hN hM s) q₁ q₂ → Bool) :=
    split.symm (b₁, b₂, G)
  let arrow (G : LoopChoiceRest (Loop hN hM s) q₁ q₂ → Bool) :=
    orientArrows ω₀ s h₀ (choices G)
  have hchoice₁ (G : LoopChoiceRest (Loop hN hM s) q₁ q₂ → Bool) :
      choices G q₁ = b₁ := by
    simp [choices, split, b₁, loopChoiceSplitEquiv_symm_apply,
      loopChoiceMergeMap]
  have hchoice₂ (G : LoopChoiceRest (Loop hN hM s) q₁ q₂ → Bool) :
      choices G q₂ = b₂ := by
    simp [choices, split, b₂, loopChoiceSplitEquiv_symm_apply,
      loopChoiceMergeMap, hqne.symm]
  have hdown₁ (G : LoopChoiceRest (Loop hN hM s) q₁ q₂ → Bool) :
      loopVertical (arrow G) s (orientArrows_compatible ω₀ s h₀ (choices G)) j
        (loopReorientEquiv ω₀ (arrow G) s h₀
          (orientArrows_compatible ω₀ s h₀ (choices G)) q₁) = -1 := by
    rw [loopVertical_reorient, loopOrientation_orientArrows, hchoice₁]
    exact downwardChoice_turn (Or.inl hv₁eq)
  have hdown₂ (G : LoopChoiceRest (Loop hN hM s) q₁ q₂ → Bool) :
      loopVertical (arrow G) s (orientArrows_compatible ω₀ s h₀ (choices G)) j
        (loopReorientEquiv ω₀ (arrow G) s h₀
          (orientArrows_compatible ω₀ s h₀ (choices G)) q₂) = -1 := by
    rw [loopVertical_reorient, loopOrientation_orientArrows, hchoice₂]
    exact downwardChoice_turn hv₂
  have hsector (G : LoopChoiceRest (Loop hN hM s) q₁ q₂ → Bool) :
      (arrow G).absUp + 1 = N / 2 := by
    let hG := orientArrows_compatible ω₀ s h₀ (choices G)
    have hterm (q : Loop hN hM s) :
        loopVertical (arrow G) s hG j (loopReorientEquiv ω₀ (arrow G) s h₀ hG q) =
          if q = q₁ then -1 else if q = q₂ then -1 else 0 := by
      by_cases hq₁' : q = q₁
      · simp [*]
      · by_cases hq₂' : q = q₂
        · simp [*]
        · have hvzero : loopVertical ω₀ s h₀ j q = 0 := by
            by_contra hnz
            rcases (hchar q).mp hnz with heq | heq
            · exact hq₁' heq
            · exact hq₂' heq
          simp [loopVertical_reorient, hq₁', hq₂', hvzero]
    have hcanonical :
        ∑ q : Loop hN hM s,
          loopVertical (arrow G) s hG j
            (loopReorientEquiv ω₀ (arrow G) s h₀ hG q) = -2 := by
      calc
        _ = ∑ q : Loop hN hM s,
              if q = q₁ then (-1) else if q = q₂ then -1 else 0 := by
          apply Finset.sum_congr rfl
          intro q _
          exact hterm q
        _ = (∑ q : Loop hN hM s, if q = q₁ then (-1) else 0) +
              ∑ q : Loop hN hM s, if q = q₂ then (-1) else 0 := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro q _
          by_cases hq₁' : q = q₁
          · subst q
            simp [hqne]
          · simp [*]
        _ = -2 := by
          rw [Finset.sum_ite_eq']
          rw [Finset.sum_ite_eq']
          simp
    have htransport :
        ∑ q : Loop hN hM s,
          loopVertical (arrow G) s hG j
            (loopReorientEquiv ω₀ (arrow G) s h₀ hG q) =
          ∑ q : DirectedLoop (arrow G) s hG, loopVertical (arrow G) s hG j q := by
      rw [← (loopReorientEquiv ω₀ (arrow G) s h₀ hG).sum_comp]
    have hflux := sum_loopVertical (arrow G) s hG j
    omega
  let f (q : Loop hN hM s) (b : Bool) :=
    Real.exp (lam * (if b then loopRotationNumber ω₀ s h₀ q
      else -loopRotationNumber ω₀ s h₀ q))
  have hf₁ (b : Bool) : f q₁ b = 1 := by simp [f, hrot₁]
  have hf₂ (b : Bool) : f q₂ b = 1 := by simp [f, hrot₂]
  have hsplitSum :
      ∑ F : Loop hN hM s → Bool, chosenLoopWeight lam hN hM A F =
        4 * (∑ G : LoopChoiceRest (Loop hN hM s) q₁ q₂ → Bool,
          chosenLoopWeight lam hN hM A (choices G)) := sum_boolFunctionWeight_eq_four_mul_fixed q₁ q₂ hqne f hf₁ hf₂ b₁ b₂
  have horientation :
      ∑ x : {ω : ArrowConfig N M // CompatibleConfig ω s},
        orientedLoopWeight lam x.val s x.property =
        ∑ F : Loop hN hM s → Bool, chosenLoopWeight lam hN hM A F := by
    refine Fintype.sum_equiv (orientationEquiv ω₀ s h₀) _ _ ?_
    intro x
    exact orientedLoopWeight_eq_chosenLoopWeight ..
  have hmapinj : Function.Injective arrow := by
    intro G H hGH
    have hsub : (⟨arrow G, orientArrows_compatible ω₀ s h₀ (choices G)⟩ :
        {ω : ArrowConfig N M // CompatibleConfig ω s}) =
        ⟨arrow H, orientArrows_compatible ω₀ s h₀ (choices H)⟩ := Subtype.ext hGH
    have hF := congrArg (orientationEquiv ω₀ s h₀) hsub
    have hchoiceEq : choices G = choices H := by
      simpa [orientationEquiv, choices, arrow, loopOrientation_orientArrows] using hF
    have hsplitEq := (Equiv.injective split.symm) hchoiceEq
    exact congrArg (fun p : Bool × (Bool × _) => p.2.2) hsplitEq
  let arrowEmb : (LoopChoiceRest (Loop hN hM s) q₁ q₂ → Bool) ↪ ArrowConfig N M :=
    ⟨arrow, hmapinj⟩
  let selected := Finset.univ.map arrowEmb
  have hselected_sum :
      ∑ G : LoopChoiceRest (Loop hN hM s) q₁ q₂ → Bool,
        chosenLoopWeight lam hN hM A (choices G) =
      ∑ ω ∈ selected, smoothingWeight lam ω s := by
    calc
      _ = ∑ G : LoopChoiceRest (Loop hN hM s) q₁ q₂ → Bool,
            smoothingWeight lam (arrow G) s := by
        apply Finset.sum_congr rfl
        intro G _
        calc
          _ =
              orientedLoopWeight lam (arrow G) s
                (orientArrows_compatible ω₀ s h₀ (choices G)) := by
            rw [orientedLoopWeight_eq_chosenLoopWeight, loopOrientation_orientArrows]
          _ = _ :=
            orientedLoopWeight_eq_smoothingWeight lam (arrow G) s _
      _ = _ := by
        simp [selected, arrowEmb]
  have hselected_le :
      ∑ ω ∈ selected, smoothingWeight lam ω s ≤
        ∑ ω : ArrowConfig N M with ω.absUp + 1 = N / 2, smoothingWeight lam ω s := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (by
      intro ω hω
      rcases Finset.mem_map.mp hω with ⟨G, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsector G⟩)
    intro ω _ _
    exact smoothingWeight_nonneg ..
  linarith

private theorem smoothingWeight_nonneg_of_compatible (lam : ℝ) (ω : ArrowConfig N M)
    (s : Smoothing N M) : 0 ≤ smoothingWeight lam ω s :=
  smoothingWeight_nonneg lam ω s

/-- A six-vertex sector of deficit `r` lies inside the smoothing sum with `U ≥ r`.
This is the formal counting inclusion used for Corollary 3.13(iii). -/
theorem sixVertexSector_le_verticalUSmoothingSum (hN : Even N) (hM : Even M)
    (qval : ℝ) (hq : 4 < qval) (j : Fin M) (r : ℕ) :
    Z6Vr (Real.sqrt (2 + Real.sqrt qval)) N M r ≤
      ∑ s : {s : Smoothing N M //
          r ≤ rcVerticalWinding hN hM j (smoothingRC s)},
        ∑ ω : ArrowConfig N M, smoothingWeight
          (Real.arcosh (Real.sqrt qval / 2)) ω s.val := by
  let lam := Real.arcosh (Real.sqrt qval / 2)
  let U (s : Smoothing N M) := r ≤ rcVerticalWinding hN hM j (smoothingRC s)
  let g (ω : ArrowConfig N M) :=
    ∑ s : Smoothing N M, if U s then smoothingWeight lam ω s else 0
  have hsectorEq (ω : ArrowConfig N M) (hω : ω.absUp + r = N / 2) :
      ∑ s : Smoothing N M, smoothingWeight lam ω s = g ω := by
    unfold g
    apply Finset.sum_congr rfl
    intro s _
    by_cases hU : U s
    · simp_all
    · have hzero : smoothingWeight lam ω s = 0 := by
        by_contra hne
        have hcompat : CompatibleConfig ω s := by
          by_contra hn
          exact hne (smoothingWeight_eq_zero_of_not_compatible lam ω s hn)
        have hbound := sector_le_rcVerticalWinding hN hM j (smoothingRC s) ω
          (by simpa) hω
        contradiction
      simp_all
  have hge (ω : ArrowConfig N M) : 0 ≤ g ω := by
    unfold g
    apply Finset.sum_nonneg
    intro s _
    split_ifs
    · exact smoothingWeight_nonneg_of_compatible ..
    · exact le_rfl
  have htotal :
      ∑ s : {s : Smoothing N M // U s},
        ∑ ω : ArrowConfig N M, smoothingWeight lam ω s.val =
      ∑ ω : ArrowConfig N M, g ω := by
    rw [← Finset.sum_subtype
      (Finset.univ.filter fun s : Smoothing N M => U s)
      (by simp) (fun s => ∑ ω : ArrowConfig N M, smoothingWeight lam ω s), Finset.sum_filter]
    have hswap :
        (∑ s : Smoothing N M,
          if U s then ∑ ω : ArrowConfig N M, smoothingWeight lam ω s else 0) =
        ∑ ω : ArrowConfig N M, g ω := by
      calc
        _ = ∑ s : Smoothing N M, ∑ ω : ArrowConfig N M,
              if U s then smoothingWeight lam ω s else 0 := by
          apply Finset.sum_congr rfl
          simp
        _ = _ := Finset.sum_comm
    exact hswap
  have hZ := sum_smoothingWeight_eq_Z6Vr_sqrt (N := N) (M := M) qval hq r
  calc
    _ =
        ∑ ω : ArrowConfig N M with ω.absUp + r = N / 2,
          ∑ s : Smoothing N M, smoothingWeight lam ω s := hZ.symm
    _ = ∑ ω : ArrowConfig N M with ω.absUp + r = N / 2, g ω := by
      apply Finset.sum_congr rfl
      intro ω hω
      exact hsectorEq ω (Finset.mem_filter.mp hω).2
    _ ≤ ∑ ω : ArrowConfig N M, g ω := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro ω _
      by_cases hω : ω.absUp + r = N / 2
      · simp [hω]
      · simp [*]
    _ = _ := htotal.symm

/-- Corollary 3.13(ii). -/
theorem corollary_313_ii_final (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (hq : 4 < q.val) (i : Fin N) (j : Fin M) :
    ∑ A : {A : RCConfig N M // rcVerticalWinding hN hM j A = 1},
      torusCorrectedRCWeight hN hM i j q A.val ≤
      4 * torusNormalization q N M *
        Z6Vr (Real.sqrt (2 + Real.sqrt q.val)) N M 1 := by
  let lam := Real.arcosh (Real.sqrt q.val / 2)
  let P (A : RCConfig N M) := rcVerticalWinding hN hM j A = 1
  let sectorSum (s : Smoothing N M) :=
    ∑ ω : ArrowConfig N M with ω.absUp + 1 = N / 2, smoothingWeight lam ω s
  have hsum :
      ∑ A : {A : RCConfig N M // rcVerticalWinding hN hM j A = 1},
        torusCorrectedRCWeight hN hM i j q A.val =
      torusNormalization q N M *
        (∑ A : {A : RCConfig N M // rcVerticalWinding hN hM j A = 1},
          ∑ x : {ω : ArrowConfig N M // CompatibleConfig ω (rcSmoothing A.val)},
            orientedLoopWeight lam x.val (rcSmoothing A.val) x.property) := by
    calc
      _ = ∑ A : {A : RCConfig N M // rcVerticalWinding hN hM j A = 1},
            torusNormalization q N M *
              (∑ x : {ω : ArrowConfig N M // CompatibleConfig ω (rcSmoothing A.val)},
                orientedLoopWeight lam x.val (rcSmoothing A.val) x.property) := by
        apply Finset.sum_congr rfl
        intro A _
        exact torusCorrectedRCWeight_eq_normalization_mul_orientedSum hN hM i j q hq A.val
      _ = _ := by rw [Finset.mul_sum]
  have hloopBound :
      ∑ A : {A : RCConfig N M // P A},
        ∑ x : {ω : ArrowConfig N M // CompatibleConfig ω (rcSmoothing A.val)},
          orientedLoopWeight lam x.val (rcSmoothing A.val) x.property ≤
      4 * (∑ A : {A : RCConfig N M // P A}, sectorSum (rcSmoothing A.val)) := by
    calc
      _ ≤ ∑ A : {A : RCConfig N M // P A},
            4 * sectorSum (rcSmoothing A.val) := by
        apply Finset.sum_le_sum
        intro A _
        exact uOne_orientedLoopSum_le_four_mul_sectorSum hN hM i j A.val lam A.property
      _ = _ := by rw [Finset.mul_sum]
  have hsectorBound :
      ∑ A : {A : RCConfig N M // P A}, sectorSum (rcSmoothing A.val) ≤
        Z6Vr (Real.sqrt (2 + Real.sqrt q.val)) N M 1 := by
    have hfilter :
        ∑ A : {A : RCConfig N M // P A}, sectorSum (rcSmoothing A.val) =
          ∑ A : RCConfig N M,
            if P A then sectorSum (rcSmoothing A) else 0 := by
      rw [← Finset.sum_subtype
        (Finset.univ.filter fun A : RCConfig N M => P A)
        (by simp)
        (fun A => sectorSum (rcSmoothing A)), Finset.sum_filter]
    have hnonneg (A : RCConfig N M) : 0 ≤ sectorSum (rcSmoothing A) := by
      unfold sectorSum
      apply Finset.sum_nonneg
      simp [smoothingWeight_nonneg]
    calc
      _ = ∑ A : RCConfig N M, if P A then sectorSum (rcSmoothing A) else 0 := hfilter
      _ ≤ ∑ A : RCConfig N M, sectorSum (rcSmoothing A) := by
        apply Finset.sum_le_sum
        intro A _
        by_cases hP : P A
        · simp [hP]
        · simp [*]
      _ = ∑ s : Smoothing N M, sectorSum s := Fintype.sum_equiv (rcSmoothingEquiv N M) _ _ (by intro A; rfl)
      _ = ∑ ω : ArrowConfig N M with ω.absUp + 1 = N / 2,
            ∑ s : Smoothing N M, smoothingWeight lam ω s := Finset.sum_comm
      _ = _ := sum_smoothingWeight_eq_Z6Vr_sqrt q.val hq 1
  have hnorm := torusNormalization_pos q N M
  nlinarith

/-- Corollary 3.13(iii). -/
theorem corollary_313_iii_final (hN : Even N) (hM : Even M)
    (q : Set.Ici 1) (hq : 4 < q.val) (i : Fin N) (j : Fin M) (r : ℕ) :
    torusNormalization q N M * Z6Vr (Real.sqrt (2 + Real.sqrt q.val)) N M r ≤
      ∑ A : {A : RCConfig N M // r ≤ rcVerticalWinding hN hM j A},
        torusCorrectedRCWeight hN hM i j q A.val := by
  let lam := Real.arcosh (Real.sqrt q.val / 2)
  let e :
      {A : RCConfig N M // r ≤ rcVerticalWinding hN hM j A} ≃
        {s : Smoothing N M //
          r ≤ rcVerticalWinding hN hM j (smoothingRC s)} := {
    toFun := fun x => ⟨rcSmoothing x.val, by simpa using x.property⟩
    invFun := fun x => ⟨smoothingRC x.val, x.property⟩
    left_inv := by intro x; simp
    right_inv := by intro x; simp
  }
  have hsum :
      ∑ A : {A : RCConfig N M // r ≤ rcVerticalWinding hN hM j A},
        torusCorrectedRCWeight hN hM i j q A.val =
      torusNormalization q N M *
        (∑ s : {s : Smoothing N M //
            r ≤ rcVerticalWinding hN hM j (smoothingRC s)},
          ∑ ω : ArrowConfig N M, smoothingWeight lam ω s.val) := by
    calc
      _ = ∑ s : {s : Smoothing N M //
            r ≤ rcVerticalWinding hN hM j (smoothingRC s)},
            torusCorrectedRCWeight hN hM i j q (smoothingRC s.val) := by
        refine Fintype.sum_equiv e _ _ ?_
        simp [e]
      _ = ∑ s : {s : Smoothing N M //
            r ≤ rcVerticalWinding hN hM j (smoothingRC s)},
            torusNormalization q N M *
              (∑ x : {ω : ArrowConfig N M //
                  CompatibleConfig ω (rcSmoothing (smoothingRC s.val))},
                orientedLoopWeight lam x.val (rcSmoothing (smoothingRC s.val)) x.property) := by
        apply Finset.sum_congr rfl
        intro s _
        exact torusCorrectedRCWeight_eq_normalization_mul_orientedSum hN hM i j q hq _
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        apply congrArg
        simpa [rcSmoothing_smoothingRC] using
          (sum_compatibleOrientedLoopWeight_eq_sum_smoothingWeight lam
            (rcSmoothing (smoothingRC s.val)))
  have hsector := sixVertexSector_le_verticalUSmoothingSum hN hM q.val hq j r
  have hC := torusNormalization_pos q N M
  nlinarith

end PottsDiscontinuity.Torus
