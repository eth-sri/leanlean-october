module

public import RequestProject.TopologicalSingular.MathlibComparison

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
universe u
section
namespace FiniteChains.TopologicalSingular
open CategoryTheory AlgebraicTopology
open scoped Topology
variable {X : Type u} [TopologicalSpace X] {x : X}

theorem basedTriangle_eq_of_zero_coordinate (tau : Simplex X 2)
    (h : ∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x)
    (z : Domain 2) (i : Fin 3) (hi : z.val i = 0) : tau z = x := by
  obtain ⟨w, hw⟩ := domain_zero_coordinate_face z i hi
  have he := congrArg (fun f  => f w) (h i)
  change tau (stdSimplex.map (SimplexCategory.δ i) w) = x at he
  grind

/-- A triangle with all three faces at the basepoint is an actual based
square, by collapsing the upper triangle of the square onto an edge. -/
def basedTriangleSquare (tau : Simplex X 2)
    (h : ∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x) : GenLoop (Fin 2) X x :=
  ⟨tau.comp squareToTriangle, by
    intro z hz
    obtain ⟨i, hi⟩ := squareToTriangle_boundary z hz
    exact basedTriangle_eq_of_zero_coordinate tau h _ i hi⟩

def basedTriangleCycle (tau : Simplex X 2) (x : X) : Chain X 2 :=
  Finsupp.single tau 1 - Finsupp.single (ContinuousMap.const (Domain 2) x) 1

theorem basedTriangleCycle_boundary (tau : Simplex X 2)
    (h : ∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x) :
    boundary 1 (basedTriangleCycle tau x) = 0 := by
  rw [basedTriangleCycle, map_sub, boundary_two_single, boundary_constant_two, h 0, h 1, h 2]
  abel

/-- Exact chain identity; no subdivision or comparison hypothesis is used. -/
theorem squareCycle_basedTriangleSquare (tau : Simplex X 2)
    (h : ∀ i : Fin 3, face i tau = ContinuousMap.const (Domain 1) x) :
    squareCycle (basedTriangleSquare tau h) = basedTriangleCycle tau x := by
  have he1 : simplexMap (basedTriangleSquare tau h).val 2 cubeTriangle1 = tau := by
    ext z
    change tau _ = tau z
    rw [squareToTriangle_triangle1]
  have he0 : simplexMap (basedTriangleSquare tau h).val 2 cubeTriangle0 =
      ContinuousMap.const _ x := by
    ext z
    exact basedTriangle_eq_of_zero_coordinate tau h _ 1 (squareToTriangle_triangle0_zero z)
  simp_all [squareCycle, squareFundamentalChain, basedTriangleCycle]

end FiniteChains.TopologicalSingular

namespace FiniteChains.TopologicalSingular
open CategoryTheory AlgebraicTopology
open scoped Topology
variable {X : Type} [TopologicalSpace X] {x : X}

end FiniteChains.TopologicalSingular

end
namespace FiniteChains.TopologicalSingular
open scoped unitInterval Topology
variable {X : Type u} [TopologicalSpace X] {x : X}

end FiniteChains.TopologicalSingular
namespace FiniteChains.TopologicalSingular
open scoped unitInterval Topology
/-! The boundary relation of a tetrahedron with constant edges. The square is folded onto the
tetrahedron along either diagonal; the two folds agree on the boundary of the square, and each is
the product of the two faces that meet along the diagonal. -/

variable {X : Type} [TopologicalSpace X] {x : X}

/-- Two based squares through one simplex are homotopic when the simplex is constant wherever
the straight line between them moves on the boundary. -/
theorem homotopic_through {n : ℕ} (τ : Simplex X n) {p q : GenLoop (Fin 2) X x}
    (f g : C(Fin 2 → I, Domain n)) (hp : ∀ t, p t = τ (f t)) (hq : ∀ t, q t = τ (g t))
    (h : ∀ t ∈ Cube.boundary (Fin 2), ∀ z : Domain n,
      (∀ i, f t i = 0 → g t i = 0 → z i = 0) → τ z = x) : GenLoop.Homotopic p q := by
  refine ⟨{
    toFun w := τ (simplexLinearHomotopy f g w)
    continuous_toFun := by fun_prop
    map_zero_left t := by simp; exact (hp t).symm
    map_one_left t := by simp; exact (hq t).symm
    prop' s t ht := ?_ }⟩
  refine (h t ht _ fun i hi hj => ?_).trans (p.2 t ht).symm
  change _ * f t i + _ * g t i = 0
  simp [hi, hj]

/-- The class of a based square, written additively. -/
def squareClass (p : GenLoop (Fin 2) X x) : Additive (HomotopyGroup (Fin 2) X x) :=
  .ofMul (Quotient.mk _ p)

/-- A based square which is constant along the graph of `δ` is the product of its two halves. -/
theorem square_split (p lo up : GenLoop (Fin 2) X x) (δ : C(I, I))
    (hlo : ∀ t, lo t = p ![t 0, min (t 1) (δ (t 0))])
    (hup : ∀ t, up t = p ![t 0, max (t 1) (δ (t 0))]) :
    squareClass p = squareClass lo + squareClass up := by
  rw [add_comm]
  refine congrArg Additive.ofMul (Eq.trans ?_ (HomotopyGroup.mul_spec (i := 1)).symm)
  refine Quotient.sound (Setoid.symm ⟨{
    toFun w := p ![w.2 0, Set.Icc.convexComb (max (Set.projIcc 0 1 zero_le_one (2 * w.2 1 - 1 : ℝ))
      (min (Set.projIcc 0 1 zero_le_one (2 * w.2 1 : ℝ)) (δ (w.2 0)))) (w.2 1) w.1]
    continuous_toFun := by
      refine p.1.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · fun_prop
      · fun_prop
    map_zero_left t := ?_
    map_one_left t := ?_
    prop' s t ht := ?_ }⟩)
  · change _ = if (t 1 : ℝ) ≤ 1 / 2
      then lo (Function.update t 1 (Set.projIcc 0 1 zero_le_one (2 * t 1)))
      else up (Function.update t 1 (Set.projIcc 0 1 zero_le_one (2 * t 1 - 1)))
    rw [hlo, hup]
    split_ifs with h
    · simp [Set.projIcc_of_le_left zero_le_one (by linarith : 2 * (t 1 : ℝ) - 1 ≤ 0)]
    · simp [Set.projIcc_of_right_le zero_le_one (by linarith : 1 ≤ 2 * (t 1 : ℝ)),
        min_eq_right unitInterval.le_one']
  · refine congrArg p (funext fun i => ?_)
    fin_cases i <;> simp
  · refine (p.2 _ ?_).trans ((GenLoop.transAt 1 lo up).2 t ht).symm
    obtain ⟨i, hi⟩ := ht
    refine ⟨i, ?_⟩
    fin_cases i
    · exact hi
    · rcases hi with hi | hi
      · left
        simp at hi ⊢
        simp [hi, Set.projIcc_of_le_left zero_le_one (by norm_num : (-1 : ℝ) ≤ 0)]
      · right
        simp at hi ⊢
        simp [hi, Set.projIcc_of_right_le zero_le_one (by norm_num : (1 : ℝ) ≤ 2 - 1),
          max_eq_left unitInterval.le_one']

/-- The square folded onto the tetrahedron along one of its diagonals. -/
def fold : Bool → C(Fin 2 → I, Domain 3)
  | true => ⟨fun t => ⟨![1 - max (t 0 : ℝ) (t 1), max (t 0 - t 1 : ℝ) 0, min (t 0 : ℝ) (t 1),
      max (t 1 - t 0 : ℝ) 0], by
        have := (t 0).2
        have := (t 1).2
        constructor
        · intro i
          fin_cases i <;> simp <;> grind
        · simp [Fin.sum_univ_four]
          grind⟩, by fun_prop⟩
  | false => ⟨fun t => ⟨![max (1 - t 0 - t 1 : ℝ) 0, min (t 0 : ℝ) (1 - t 1),
      max (t 0 + t 1 - 1 : ℝ) 0, min (t 1 : ℝ) (1 - t 0)], by
        have := (t 0).2
        have := (t 1).2
        constructor
        · intro i
          fin_cases i <;> simp <;> grind
        · simp [Fin.sum_univ_four]
          grind⟩, by fun_prop⟩

/-- On the boundary the two folds agree and run around the cycle of edges `01, 12, 23, 30`. -/
theorem fold_boundary {t : Fin 2 → I} (ht : t ∈ Cube.boundary (Fin 2)) :
    ∃ k : Fin 4, ∀ b, ∀ i, i ≠ k → i ≠ k + 1 → fold b t i = 0 := by
  have := (t 0).2
  have := (t 1).2
  obtain ⟨i, hi⟩ := ht
  fin_cases i <;> rcases hi with hi | hi
  on_goal 1 => refine ⟨3, fun b i h h' => ?_⟩
  on_goal 2 => refine ⟨1, fun b i h h' => ?_⟩
  on_goal 3 => refine ⟨0, fun b i h h' => ?_⟩
  on_goal 4 => refine ⟨2, fun b i h h' => ?_⟩
  all_goals cases b <;> fin_cases i <;> first | exact absurd rfl h | exact absurd rfl h' | skip
  all_goals
    change (fold _ t).1 _ = 0
    simp at hi
    simp [fold, hi]
  all_goals try grind

theorem map_coordinate_zero {n m : ℕ} {l : Fin (n + 1) → Fin (m + 1)} {z : Domain n}
    {k : Fin (m + 1)} (h : ∀ i, l i = k → z i = 0) : stdSimplex.map l z k = 0 := by
  change FunOnFinite.linearMap ℝ ℝ l z.val k = 0
  rw [FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun i hi => h i (Finset.mem_filter.1 hi).2

section
variable (τ : Simplex X 3) (hτ : ∀ (i j : Fin 4) (z : Domain 3),
  (∀ k, k ≠ i → k ≠ j → z k = 0) → τ z = x)

/-- The square through the tetrahedron whose corners are sent to the vertices `l`. -/
def foldLoop (l : Fin 4 → Fin 4) (b : Bool) : GenLoop (Fin 2) X x :=
  ⟨τ.comp (.comp ⟨stdSimplex.map l, stdSimplex.continuous_map l⟩ (fold b)), fun t ht => by
    obtain ⟨k, hk⟩ := fold_boundary ht
    exact hτ (l k) (l (k + 1)) _ fun m h h' => map_coordinate_zero fun i hi =>
      hk b i (fun e => h (e ▸ hi).symm) fun e => h' (e ▸ hi).symm⟩

theorem foldLoop_congr {l l' : Fin 4 → Fin 4} {b b' : Bool} (h : ∀ k, ∃ i j, ∀ m, m ≠ i → m ≠ j →
    (l k ≠ m ∧ l (k + 1) ≠ m) ∧ l' k ≠ m ∧ l' (k + 1) ≠ m) :
    squareClass (foldLoop τ hτ l b) = squareClass (foldLoop τ hτ l' b') := by
  refine congrArg Additive.ofMul (Quotient.sound (homotopic_through τ _ _ (fun _ => rfl)
    (fun _ => rfl) fun t ht z hz => ?_))
  obtain ⟨k, hk⟩ := fold_boundary ht
  obtain ⟨i, j, hij⟩ := h k
  refine hτ i j z fun m hm hm' => ?_
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hij m hm hm'
  exact hz m (map_coordinate_zero fun n hn => hk b n (fun e => h1 (e ▸ hn)) fun e => h2 (e ▸ hn))
    (map_coordinate_zero fun n hn => hk b' n (fun e => h3 (e ▸ hn)) fun e => h4 (e ▸ hn))

theorem foldLoop_split (l : Fin 4 → Fin 4) (b : Bool) : squareClass (foldLoop τ hτ l b) =
    squareClass (foldLoop τ hτ (l ∘ cond b ![0, 1, 2, 0] ![0, 1, 1, 3]) b) +
      squareClass (foldLoop τ hτ (l ∘ cond b ![0, 2, 2, 3] ![3, 1, 2, 3]) b) := by
  have key {m : Fin 4 → Fin 4} {t u : Fin 2 → I}
      (h : ∀ i, ∑ j with m j = i, (fold b t).1 j = (fold b u).1 i) :
      foldLoop τ hτ (l ∘ m) b t = foldLoop τ hτ l b u := by
    have h' : stdSimplex.map m (fold b t) = fold b u := by
      apply Subtype.ext
      funext i
      change FunOnFinite.linearMap ℝ ℝ m (fold b t).1 i = _
      rw [FunOnFinite.linearMap_apply_apply, h]
    change τ (stdSimplex.map _ _) = τ (stdSimplex.map _ _)
    rw [← h', stdSimplex.map_comp_apply]
  refine square_split _ _ _ (cond b (.id I) ⟨unitInterval.symm, unitInterval.continuous_symm⟩)
    (fun t => key ?_) fun t => key ?_
  all_goals
    have := (t 0).2
    have := (t 1).2
    intro i
    cases b <;> fin_cases i <;> simp [fold, Finset.sum_filter, Fin.sum_univ_four]
  all_goals try grind

end

/-- The four faces of a tetrahedron with constant edges satisfy the alternating relation. -/
theorem tetrahedron_pi2_alternating_sum_eq_zero (τ : Simplex X 3)
    (hedge : ∀ (i : Fin 4) (j : Fin 3), face j (face i τ) = ContinuousMap.const (Domain 1) x) :
    ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • squareClass (basedTriangleSquare (face i τ) (hedge i)) = 0 := by
  have hτ (i j : Fin 4) (z : Domain 3) (h : ∀ k, k ≠ i → k ≠ j → z k = 0) : τ z = x := by
    obtain ⟨k, k', hk, h1, h2, h3, h4⟩ :
        ∃ k k' : Fin 4, k ≠ k' ∧ k ≠ i ∧ k ≠ j ∧ k' ≠ i ∧ k' ≠ j := by
      clear h
      decide +revert
    obtain ⟨w, hw⟩ := domain_zero_coordinate_face z k (h k h1 h2)
    obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hk.symm
    obtain ⟨q, hq⟩ := domain_zero_coordinate_face w m (by
      rw [← simplex_face_coordinate_succAbove k w m, hm, hw]
      exact h k' h3 h4)
    simpa [face_apply, hq, hw] using congrArg (fun f => f q) (hedge k m)
  have hf i : squareClass (basedTriangleSquare (face i τ) (hedge i)) =
      squareClass (foldLoop τ hτ (i.succAbove ∘ ![0, 1, 2, 0]) true) := by
    refine congrArg squareClass (Subtype.ext (ContinuousMap.ext fun t => ?_))
    have h : squareToTriangle t = stdSimplex.map ![0, 1, 2, 0] (fold true t) := by
      apply Subtype.ext
      funext i
      change _ = FunOnFinite.linearMap ℝ ℝ (![0, 1, 2, 0] : Fin 4 → Fin 3) (fold true t).1 i
      rw [FunOnFinite.linearMap_apply_apply]
      fin_cases i <;> simp [fold, squareToTriangle, Finset.sum_filter, Fin.sum_univ_four]
      grind
    change τ (stdSimplex.map i.succAbove (squareToTriangle t)) = τ (stdSimplex.map _ _)
    rw [h, stdSimplex.map_comp_apply]
  have e := (foldLoop_split τ hτ ![1, 2, 3, 0] true).symm.trans
    ((foldLoop_congr τ hτ (b' := false) (by decide)).trans (foldLoop_split τ hτ ![1, 2, 3, 0] false))
  rw [Fin.sum_univ_four, hf, hf, hf, hf,
    foldLoop_congr τ hτ (l := Fin.succAbove 2 ∘ _) (l' := ![1, 1, 3, 0]) (b' := true) (by decide),
    foldLoop_congr τ hτ (l := Fin.succAbove 3 ∘ _) (l' := ![1, 1, 2, 0]) (b' := true) (by decide)]
  rw [foldLoop_congr τ hτ (l := _ ∘ cond true ![0, 1, 2, 0] _) (l' := Fin.succAbove 0 ∘ ![0, 1, 2, 0]) (b' := true) (by decide),
    foldLoop_congr τ hτ (l := _ ∘ cond true ![0, 2, 2, 3] _) (l' := ![1, 1, 3, 0]) (b' := true) (by decide),
    foldLoop_congr τ hτ (l := _ ∘ cond false _ ![0, 1, 1, 3]) (l' := ![1, 1, 2, 0]) (b' := true) (by decide),
    foldLoop_congr τ hτ (l := _ ∘ cond false _ ![3, 1, 2, 3]) (l' := Fin.succAbove 1 ∘ ![0, 1, 2, 0]) (b' := true) (by decide)] at e
  simp at e ⊢
  grind

/-- A singular triangle whose three edges are the constant edge at `x`. -/
structure PointedSingularTriangle (X : Type) [TopologicalSpace X] (x : X) where
  map : Simplex X 2
  based : ∀ i : Fin 3, face i map = ContinuousMap.const (Domain 1) x

namespace PointedSingularTriangle

def pi2 (a : PointedSingularTriangle X x) :
    Additive (HomotopyGroup (Fin 2) X x) := squareClass (basedTriangleSquare a.map a.based)

def constant (x : X) : PointedSingularTriangle X x :=
  ⟨ContinuousMap.const (Domain 2) x, fun _ => rfl⟩

@[simp] theorem constant_pi2 (x : X) : (constant x).pi2 = 0 := rfl

theorem pi2_congr (a b : PointedSingularTriangle X x) (h : a.map = b.map) :
    a.pi2 = b.pi2 := by
  simp_all [pi2]

end PointedSingularTriangle

/-- Every based square is represented by a triangle: read it through a homeomorphism from the
triangle to the square. -/
theorem pointed_triangle_pi2_surjective :
    Function.Surjective (PointedSingularTriangle.pi2 (X := X) (x := x)) := by
  intro q
  obtain ⟨p, hp⟩ := Quotient.exists_rep q.toMul
  have key (a b c : ℝ) (h : 0 ≤ a) (h' : 0 ≤ b) (h'' : 0 ≤ c) (hs : 1 = a + b + c) :
      (0 ≤ b + max (c - a) 0 ∧ b + max (c - a) 0 ≤ 1) ∧ (0 ≤ c + min a c ∧ c + min a c ≤ 1) ∧
        (a = 0 ∨ b = 0 ∨ c = 0 → (b + max (c - a) 0 = 0 ∨ b + max (c - a) 0 = 1) ∨
          c + min a c = 0 ∨ c + min a c = 1) := by grind
  have hz (z : Domain 2) := key _ _ _ (z.2.1 0) (z.2.1 1) (z.2.1 2)
    (z.2.2.symm.trans (Fin.sum_univ_three _))
  have hc i : Continuous fun z : Domain 2 => z.1 i := (continuous_apply i).comp continuous_subtype_val
  let r : C(Domain 2, Fin 2 → I) := ⟨fun z => ![⟨_, (hz z).1⟩, ⟨_, (hz z).2.1⟩],
    continuous_pi fun i => by
      fin_cases i
      · exact .subtype_mk ((hc 1).add (((hc 2).sub (hc 0)).max continuous_const)) _
      · exact .subtype_mk ((hc 2).add ((hc 0).min (hc 2))) _⟩
  let s : C(Fin 2 → I, Domain 2) := ⟨fun t => ⟨![max (1 - t 0 - t 1 / 2 : ℝ) ((1 - t 0) / 2),
      min (t 0 : ℝ) (1 - t 1), max (t 1 / 2 : ℝ) (t 1 - (1 - t 0) / 2)], by
        have := (t 0).2
        have := (t 1).2
        constructor
        · intro i
          fin_cases i <;> simp <;> grind
        · simp [Fin.sum_univ_three]
          grind⟩, by fun_prop⟩
  have hr t : r (s t) = t := by
    have := (t 0).2
    have := (t 1).2
    funext i
    apply Subtype.ext
    fin_cases i <;> simp [r, s] <;> grind
  have hb i (w : Domain 2) (hw : w.1 i = 0) : r w ∈ Cube.boundary (Fin 2) := by
    have := (hz w).2.2 (by
      fin_cases i
      exacts [.inl hw, .inr (.inl hw), .inr (.inr hw)])
    exact this.elim (fun h => ⟨0, h.imp Subtype.ext Subtype.ext⟩)
      fun h => ⟨1, h.imp Subtype.ext Subtype.ext⟩
  have ha i : face i (p.1.comp r) = ContinuousMap.const (Domain 1) x := by
    ext z
    rw [face_apply]
    exact p.2 _ (hb i _ (simplex_face_coordinate_zero i z))
  let a : PointedSingularTriangle X x := ⟨p.1.comp r, ha⟩
  suffices h : GenLoop.Homotopic (basedTriangleSquare (p.1.comp r) ha) p from
    ⟨a, congrArg Additive.ofMul ((Quotient.sound h).trans hp)⟩
  refine homotopic_through (p.1.comp r) squareToTriangle s (fun _ => rfl) (fun t => congrArg p (hr t).symm)
    fun t ht z h0 => ?_
  obtain ⟨i, hi⟩ := ht
  have := (t 0).2
  have := (t 1).2
  have key i (h : (squareToTriangle t).1 i = 0) (h' : (s t).1 i = 0) : p.1.comp r z = x :=
    basedTriangle_eq_of_zero_coordinate _ ha z i (h0 i h h')
  fin_cases i <;> rcases hi with hi | hi
  on_goal 1 => apply key 1
  on_goal 3 => apply key 0
  on_goal 5 => apply key 2
  on_goal 7 => apply key 1
  all_goals
    simp at hi
    simp [squareToTriangle, s, hi]
  all_goals try grind

end FiniteChains.TopologicalSingular
section
end
