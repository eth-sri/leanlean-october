module

public import NearlyMinimax.HistoryReferenceMeasure
public import NearlyMinimax.HighWindowGeometry
public import NearlyMinimax.OscillationMGF

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators ENNReal
namespace NearlyMinimax
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section PatchStateAppend
variable {J : Type*} [Fintype J] [LinearOrder J]

private theorem historyFold_linear_extension_invariant {ι X : Type*} [PartialOrder ι]
    (dependent : ι → ι → Prop) (update : ι → X → X)
    (hcomp : ∀ x y, dependent x y → x ≤ y ∨ y ≤ x)
    (hcomm : ∀ x y, ¬ dependent x y → ∀ state, update y (update x state) = update x (update y state))
    {l l' : List ι} (hperm : l.Perm l') (hl : l.Pairwise (fun x y => ¬ y ≤ x))
    (hl' : l'.Pairwise (fun x y => ¬ y ≤ x)) (initial : X) :
    l.foldl (fun state x => update x state) initial = l'.foldl (fun state x => update x state) initial := by
  induction l' generalizing l initial with
  | nil => rw [List.perm_nil.mp hperm]
  | cons x xs ih =>
    obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp (hperm.mem_iff.mpr List.mem_cons_self)
    obtain ⟨hl1, hl2, hcross⟩ := List.pairwise_append.mp hl
    have hmove : ∀ y ∈ before, ∀ state, update x (update y state) = update y (update x state) := fun y hy state => by
      have hxy : ¬ x ≤ y := hcross y hy x List.mem_cons_self
      have hyne : y ≠ x := fun h => hxy (h ▸ le_rfl)
      have hyx : ¬ y ≤ x := (List.pairwise_cons.mp hl').1 y <| by
        simpa only [List.mem_cons, hyne, false_or] using hperm.mem_iff.mp (List.mem_append_left _ hy)
      exact (hcomm x y (fun hd => (hcomp x y hd).elim hxy hyx) state).symm
    have hfront : ∀ state, update x (before.foldl (fun s y => update y s) state) = before.foldl (fun s y => update y s) (update x state) := by
      clear hperm hl hl' hl1 hl2 ih after hcross
      induction before with
      | nil => intro _; rfl
      | cons y ys ihy =>
        intro state; simp only [List.foldl_cons]
        rw [ihy (fun z hz => hmove z (List.mem_cons_of_mem y hz)), hmove y List.mem_cons_self]
    have hstep : (before ++ x :: after).foldl (fun s y => update y s) initial =
        (before ++ after).foldl (fun s y => update y s) (update x initial) := by
      simp only [List.foldl_append, List.foldl_cons, hfront]
    rw [hstep]
    exact ih (List.perm_middle.symm.trans hperm).cons_inv
      (hl.sublist (List.Sublist.append (List.Sublist.refl before) (List.Sublist.cons x (List.Sublist.refl after))))
      hl'.of_cons (update x initial)

private theorem historyMarkedRawState_append (dependent : J → J → Prop)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) {E X : Type*} [MeasurableSpace E]
    (update : J → E → X → X)
    (hcomm : ∀ j k, ¬ dependent j k → ∀ e f state, update k f (update j e state) = update j e (update k f state))
    (initial : X) (j : J) (h : HistoryMarked dependent E) (fresh : E) :
    historyMarkedRawState dependent update initial (historyMarkedAppend dependent hsymm j (h, fresh)) =
      update j fresh (historyMarkedRawState dependent update initial h) := by
  classical
  obtain ⟨g, marks⟩ := h
  let wState (w : List J) (m : Fin w.length → E) : X :=
    (List.ofFn (fun i : Fin w.length => (⟨i⟩ : WordHeapPiece w dependent))).foldl (fun s x => update (wordHeapLabel x) (m x.position) s) initial
  have hraw (g' : HistoryShape (fun a b => ¬ dependent a b)) (m' : Fin (historyShapeLength dependent g') → E) :
      historyMarkedRawState dependent update initial ⟨g', m'⟩ = wState g'.out fun i => m' (Fin.cast (historyShapeLength_out dependent g').symm i) := by
    have ht : (List.ofFn (fun i : Fin (historyShapeLength dependent g') => i)).map
          (fun i => (historyShapeCanonicalLabels dependent g' i, m' i)) =
        (List.ofFn (fun i : Fin g'.out.length => (⟨i⟩ : WordHeapPiece g'.out dependent))).map
          (fun x => (wordHeapLabel x, m' (Fin.cast (historyShapeLength_out dependent g').symm x.position))) := by
      rw [List.map_ofFn, List.map_ofFn]
      refine List.ext_getElem (by simp only [List.length_ofFn]; exact historyShapeLength_out dependent g') fun i hi hi' => ?_
      simp only [List.getElem_ofFn, Function.comp_apply, historyShapeCanonicalLabels, wordHeapLabel]; congr 1
    have hh := congrArg (fun l : List (J × E) => l.foldl (fun s p => update p.1 p.2 s) initial) ht
    simpa only [List.foldl_map, historyMarkedRawState, wState] using hh
  let e := historyCanonicalAppendHeapIso dependent hsymm j g
  let hlen : historyShapeLength dependent g + 1 = (g.out ++ [j]).length := by rw [historyShapeLength_out]; simp
  let mApp : Fin (g.out ++ [j]).length → E := fun i => historyFiniteMarkAppendEquiv (historyShapeLength dependent g) (fresh, marks) (Fin.cast hlen.symm i)
  have hmEq : (fun i => historyCanonicalMarkAppendEquiv dependent hsymm j g (fresh, marks)
      (Fin.cast (historyShapeLength_out dependent (historyShapeAppend dependent j g)).symm i)) = historyHeapMarkEquiv e mApp := by
    ext i; let x : WordHeapPiece (g.out ++ [j]) dependent := e.symm ⟨i⟩
    have hx : (e x).position = i := by simp only [x, e.apply_symm_apply]
    have hc : historyCanonicalAppendCoordinates dependent hsymm j g (Fin.cast hlen.symm x.position) =
        Fin.cast (historyShapeLength_out dependent (historyShapeAppend dependent j g)).symm (e x).position := by
      unfold historyCanonicalAppendCoordinates
      change Fin.cast (historyShapeLength_out dependent (historyShapeAppend dependent j g)).symm
        (historyHeapCoordinateEquiv e (Fin.cast hlen (Fin.cast hlen.symm x.position))) = _
      rw [Fin.cast_cast, Fin.cast_refl]; rfl
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (historyCanonicalAppendCoordinates dependent hsymm j g)
      (β := fun _ => E) (historyFiniteMarkAppendEquiv _ (fresh, marks)) (Fin.cast hlen.symm x.position)
    rw [hc, hx] at hh
    have ht := historyHeapMarkEquiv_position e mApp x; rw [hx] at ht
    exact hh.trans ht.symm
  have hiso : wState (historyShapeAppend dependent j g).out (historyHeapMarkEquiv e mApp) = wState (g.out ++ [j]) mApp := by
    let l := List.ofFn (fun i : Fin (g.out ++ [j]).length => (⟨i⟩ : WordHeapPiece (g.out ++ [j]) dependent))
    let l' := List.ofFn (fun i : Fin (historyShapeAppend dependent j g).out.length => e.symm ⟨i⟩)
    have hperm : l.Perm l' := (List.perm_ext_iff_of_nodup
      (List.nodup_ofFn.mpr fun _ _ h => congrArg WordHeapPiece.position h)
      (List.nodup_ofFn.mpr fun _ _ h => congrArg WordHeapPiece.position (e.symm.injective h))).mpr fun x =>
      ⟨fun _ => List.mem_ofFn.mpr ⟨(e x).position, by cases hx : e x; simp [← hx]⟩, fun _ => List.mem_ofFn.mpr ⟨x.position, by cases x; rfl⟩⟩
    have hl : l.Pairwise (fun x y => ¬ y ≤ x) := List.pairwise_iff_getElem.mpr fun i j hi hj hij hle => by
      simp only [l, List.getElem_ofFn] at hle
      exact Nat.not_le_of_lt hij (wordHeap_reachable_position_le hle)
    have hl' : l'.Pairwise (fun x y => ¬ y ≤ x) := List.pairwise_iff_getElem.mpr fun i j hi hj hij hle => by
      simp only [l', List.getElem_ofFn] at hle
      have hh := wordHeap_reachable_position_le (e.monotone hle); simp only [OrderIso.apply_symm_apply] at hh; exact Nat.not_le_of_lt hij hh
    have hfold := historyFold_linear_extension_invariant
      (fun x y : WordHeapPiece (g.out ++ [j]) dependent => dependent (wordHeapLabel x) (wordHeapLabel y))
      (fun x s => update (wordHeapLabel x) (mApp x.position) s) (fun _ _ => wordHeap_dependent_comparable hsymm)
      (fun _ _ h s => hcomm _ _ h _ _ s) hperm hl hl' initial
    rw [show wState (g.out ++ [j]) mApp = l.foldl _ initial from rfl, hfold]
    have hmap : l' = (List.ofFn (fun i : Fin (historyShapeAppend dependent j g).out.length => (⟨i⟩ : WordHeapPiece _ dependent))).map e.symm := by
      rw [List.map_ofFn]; rfl
    rw [hmap, List.foldl_map]; symm; unfold wState; congr 1; funext s x
    have hlab : wordHeapLabel (e (e.symm x)) = wordHeapLabel (e.symm x) := historyCanonicalAppendHeapIso_label dependent hsymm j g (e.symm x)
    have hmk := historyHeapMarkEquiv_position e mApp (e.symm x)
    simp only [OrderIso.apply_symm_apply] at hlab hmk; rw [hlab, hmk]
  have happ : wState (g.out ++ [j]) mApp = update j fresh (wState g.out fun i => marks (Fin.cast (historyShapeLength_out dependent g).symm i)) := by
    have ht : (List.ofFn (fun i : Fin (g.out ++ [j]).length => (⟨i⟩ : WordHeapPiece (g.out ++ [j]) dependent))).map (fun x => (wordHeapLabel x, mApp x.position)) =
        (List.ofFn (fun i : Fin g.out.length => (⟨i⟩ : WordHeapPiece g.out dependent))).map
          (fun x => (wordHeapLabel x, marks (Fin.cast (historyShapeLength_out dependent g).symm x.position))) ++ [(j, fresh)] := by
      rw [List.map_ofFn, List.map_ofFn]
      refine List.ext_getElem (by simp only [List.length_ofFn, List.length_append, List.length_singleton]) fun i hi _ => ?_
      by_cases hiold : i < g.out.length
      · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using hiold)]
        simp only [List.getElem_ofFn, Function.comp_apply, wordHeapLabel, mApp]
        have hg : (g.out ++ [j]).get ⟨i, by simpa only [List.length_ofFn] using hi⟩ = g.out.get ⟨i, hiold⟩ := by
          simp only [List.get_eq_getElem, List.getElem_append_left hiold]
        have hf : Fin.cast hlen.symm ⟨i, by simpa only [List.length_ofFn] using hi⟩ = (Fin.cast (historyShapeLength_out dependent g).symm ⟨i, hiold⟩).castSucc := Fin.ext rfl
        rw [hg, hf, historyFiniteMarkAppendEquiv_old]
      · have hieq : i = g.out.length := by simp only [List.length_ofFn, List.length_append, List.length_singleton] at hi; omega
        subst i; rw [List.getElem_append_right (by simp only [List.length_ofFn]; exact le_rfl)]
        simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero, List.getElem_ofFn, Function.comp_apply, wordHeapLabel, mApp]
        have hg : (g.out ++ [j]).get ⟨g.out.length, by simpa only [List.length_ofFn] using hi⟩ = j := by
          simp only [List.get_eq_getElem, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        have hf : Fin.cast hlen.symm ⟨g.out.length, by simpa only [List.length_ofFn] using hi⟩ = Fin.last (historyShapeLength dependent g) :=
          Fin.ext (historyShapeLength_out dependent g).symm
        rw [hg, hf, historyFiniteMarkAppendEquiv_last]
    have hh := congrArg (fun l : List (J × E) => l.foldl (fun s p => update p.1 p.2 s) initial) ht
    simpa only [List.foldl_map, List.foldl_append, List.foldl_cons, List.foldl_nil, wState] using hh
  change historyMarkedRawState dependent update initial ⟨historyShapeAppend dependent j g, historyCanonicalMarkAppendEquiv dependent hsymm j g (fresh, marks)⟩ = _
  rw [hraw, hmEq, hiso, happ, ← hraw]

theorem highMarkedRawState_patch_append (d k : ℕ) [NeZero k] [LinearOrder (HighWindowLabels d k)]
    {E R : Type*} [MeasurableSpace E] (slope intercept : HighWindowLabels d k → E → Covariate d → ℝ)
    (response : HighWindowLabels d k → E → R → R)
    (initial : (Covariate d → ℝ) × (HighWindowLabels d k → R)) (j : HighWindowLabels d k)
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels d k i) E) (fresh : E) :
    historyMarkedRawState (fun i j => j ∈ highNeighborLabels d k i)
      (fun j e => rawPatchUpdate j (highTorusPatch d k j) (slope j e) (intercept j e) (response j e)) initial
      (historyMarkedAppend (fun i j => j ∈ highNeighborLabels d k i) (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j (h, fresh)) =
    rawPatchUpdate j (highTorusPatch d k j) (slope j fresh) (intercept j fresh) (response j fresh)
      (historyMarkedRawState (fun i j => j ∈ highNeighborLabels d k i)
        (fun j e => rawPatchUpdate j (highTorusPatch d k j) (slope j e) (intercept j e) (response j e)) initial h) :=
  historyMarkedRawState_append _ _ _ (fun i j h e f s =>
    rawPatchUpdate_commute (i := i) (j := j) (highTorusPatch d k i) (highTorusPatch d k j)
      (slope i e) (intercept i e) (slope j f) (intercept j f) (response i e) (response j f)
      (fun he => h (by rw [he]; exact highNeighborLabels_self_mem d k j))
      (highTorusPatch_disjoint_of_not_neighbor d k i j h) s) initial j h fresh

end PatchStateAppend

section DerivativeAndTransport
variable {J : Type*} [Fintype J] [LinearOrder J]

def historyMarkedDensityDerivative (dependent : J → J → Prop) (ρ t : ℝ) {E : Type*} (a : E → ℝ)
    (h : HistoryMarked dependent E) : ℝ :=
  ρ⁻¹ * ∑ x ∈ historyMaximalPieces Finset.univ,
    historyMarkedPieceWeight dependent a h x *
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a h) ρ (Finset.univ.erase x) t

theorem historyMarkedDensity_hasDerivAt (dependent : J → J → Prop) (ρ t : ℝ) {E : Type*} (a : E → ℝ)
    (h : HistoryMarked dependent E) :
    HasDerivAt (fun u => historyMarkedDensity dependent ρ u a h) (historyMarkedDensityDerivative dependent ρ t a h) t :=
  historyScaledUpperDensity_hasDerivAt _ ρ Finset.univ t

theorem historyMarkedDensityDerivative_bound (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (ρ t B : ℝ) (hρ : 0 < ρ) (ht : 0 ≤ t) (hB : 0 ≤ B)
    {E : Type*} [MeasurableSpace E] (a : E → ℝ) (ha : ∀ e, |a e| ≤ B)
    (hsmall : t * B / ρ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2)) (h : HistoryMarked dependent E) :
    |historyMarkedDensityDerivative dependent ρ t a h| ≤ ρ⁻¹ * (Fintype.card J : ℝ) * B * (3 / 2 : ℝ) ^ Fintype.card J := by
  classical
  let S := historyMaximalPieces (Finset.univ : Finset (WordHeapPiece h.1.out dependent))
  let C : ℝ := (3 / 2 : ℝ) ^ Fintype.card J
  have hw : ∀ x ∈ S, |historyMarkedPieceWeight dependent a h x *
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a h) ρ (Finset.univ.erase x) t| ≤ B * C := by
    intro x hx; rcases h with ⟨g, marks⟩; generalize hj : wordHeapLabel x = j
    obtain ⟨old, rfl⟩ := (historyShape_terminal_iff_maximal dependent hsymm j g).2 ⟨x, hx, hj⟩
    have hxe : x = historyCanonicalAppendedPiece dependent hsymm j old :=
      wordHeap_maximal_label_injective hrefl hsymm Finset.univ hx (historyCanonicalAppendedPiece_maximal dependent hsymm j old)
        (hj.trans (historyCanonicalAppendedPiece_label dependent hsymm j old).symm)
    let p := (historyCanonicalMarkAppendEquiv dependent hsymm j old (E := E)).symm marks
    have hm : historyCanonicalMarkAppendEquiv dependent hsymm j old (p.1, p.2) = marks :=
      (historyCanonicalMarkAppendEquiv dependent hsymm j old).apply_symm_apply marks
    have hb : (1 / 2 : ℝ) ^ Fintype.card J ≤ historyScaledUpperDensity (historyMarkedPieceWeight dependent a ⟨_, marks⟩) ρ (Finset.univ.erase x) t ∧
        historyScaledUpperDensity (historyMarkedPieceWeight dependent a ⟨_, marks⟩) ρ (Finset.univ.erase x) t ≤ C := by
      rw [hxe, ← hm, historyCanonicalAppend_density_delete]
      exact historyMarkedDensity_bounds dependent hrefl hsymm Δ hlabels ρ t B hρ ht hB a ha hsmall ⟨old, p.2⟩
    have hn : 0 ≤ historyScaledUpperDensity (historyMarkedPieceWeight dependent a ⟨_, marks⟩) ρ (Finset.univ.erase x) t :=
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1
    rw [abs_mul, abs_of_nonneg hn]; exact mul_le_mul (ha _) hb.2 hn hB
  have hc : (S.card : ℝ) ≤ Fintype.card J := by exact_mod_cast wordHeap_maximal_card_le_labels hrefl hsymm Finset.univ
  unfold historyMarkedDensityDerivative; rw [abs_mul, abs_of_pos (inv_pos.2 hρ)]
  have h1 := (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hw)) (inv_nonneg.2 hρ.le))
  simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h1
  exact h1.trans (by change _ ≤ ρ⁻¹ * (Fintype.card J : ℝ) * B * C; nlinarith [mul_nonneg hB (show 0 ≤ C by positivity),
    mul_le_mul_of_nonneg_right hc (mul_nonneg (inv_nonneg.2 hρ.le) (mul_nonneg hB (show 0 ≤ C by positivity)))])

theorem historyMarkedDensityDerivative_measurable (dependent : J → J → Prop) (ρ t : ℝ)
    {E : Type*} [MeasurableSpace E] (a : E → ℝ) (ha : Measurable a) :
    Measurable (historyMarkedDensityDerivative dependent ρ t a) := by
  classical
  refine (historySigma_measurable_iff _).2 fun g => ?_
  change Measurable (fun marks : Fin (historyShapeLength dependent g) → E =>
    ρ⁻¹ * ∑ x ∈ historyMaximalPieces (Finset.univ : Finset (WordHeapPiece g.out dependent)),
      a (marks (Fin.cast (historyShapeLength_out dependent g).symm x.position)) *
        historyScaledUpperDensity (historyMarkedPieceWeight dependent a ⟨g, marks⟩) ρ (Finset.univ.erase x) t)
  apply Measurable.const_mul; apply Finset.measurable_fun_sum _; intro x _
  exact (ha.comp (measurable_pi_apply _)).mul
    (historyMarkedSubdensity_fiber_measurable dependent ρ t a ha g (Finset.univ.erase x))

def historyMarkedExpectation (dependent : J → J → Prop) (ρ : ℝ) {E : Type*} [MeasurableSpace E]
    (μ : Measure (HistoryMarked dependent E)) (a : E → ℝ) (F : HistoryMarked dependent E → ℝ) (t : ℝ) : ℝ :=
  ∫ h, F h * historyMarkedDensity dependent ρ t a h ∂μ

def historyMarkedGeneratorExpectation (dependent : J → J → Prop) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (ρ t : ℝ) {E : Type*} [MeasurableSpace E] (μ : Measure (HistoryMarked dependent E)) (π : Measure E)
    (a : E → ℝ) (F : HistoryMarked dependent E → ℝ) : ℝ :=
  ∑ j, ∫ p : HistoryMarked dependent E × E, F (historyMarkedAppend dependent hsymm j p) * a p.2 *
    historyMarkedDensity dependent ρ t a p.1 ∂μ.prod π

theorem historyMarkedDensityDerivative_integral_eq_generator (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (t B : ℝ) (ht : 0 ≤ t) (hB : 0 ≤ B) {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (π : Measure E) [IsProbabilityMeasure π] (a : E → ℝ) (ha : Measurable a)
    (habound : ∀ e, |a e| ≤ B) (hsmall : t * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2))
    (F : HistoryMarked dependent E → ℝ) (hF : Measurable F) (M : ℝ) (hM : 0 ≤ M) (hFbound : ∀ h, |F h| ≤ M) :
    (∫ h, F h * historyMarkedDensityDerivative dependent (historyReferenceRho Δ) t a h ∂historyMarkedReference dependent Δ π) =
      historyMarkedGeneratorExpectation dependent hsymm (historyReferenceRho Δ) t (historyMarkedReference dependent Δ π) π a F := by
  classical
  let μ := historyMarkedReference dependent Δ π
  let _ := historyMarkedReference_probability dependent hrefl hsymm Δ hΔ hlabels π
  let term (j : J) (h : HistoryMarked dependent E) : ℝ := ∑ x ∈ historyMaximalPieces Finset.univ,
    if wordHeapLabel x = j then historyMarkedPieceWeight dependent a h x *
      historyScaledUpperDensity (historyMarkedPieceWeight dependent a h) (historyReferenceRho Δ) (Finset.univ.erase x) t else 0
  let Tset (j : J) : Set (HistoryMarked dependent E) := {h | h.1 ∈ Set.range (historyShapeAppend dependent j)}
  have hTmeas (j : J) : MeasurableSet (Tset j) := MeasurableSpace.measurableSet_iInf.2 fun g => by
    change MeasurableSet {marks : Fin (historyShapeLength dependent g) → E | g ∈ Set.range (historyShapeAppend dependent j)}
    by_cases hg : g ∈ Set.range (historyShapeAppend dependent j) <;> simp [hg]
  have hzero (j : J) (h : HistoryMarked dependent E) (hn : h ∉ Tset j) : term j h = 0 :=
    Finset.sum_eq_zero fun x hx => by
      have hl : wordHeapLabel x ≠ j := fun he => hn ((historyShape_terminal_iff_maximal dependent hsymm j h.1).2 ⟨x, hx, he⟩)
      simp [hl]
  have happ (j : J) (h : HistoryMarked dependent E) (fresh : E) :
      term j (historyMarkedAppend dependent hsymm j (h, fresh)) = a fresh * historyMarkedDensity dependent (historyReferenceRho Δ) t a h := by
    rcases h with ⟨g, marks⟩; let x := historyCanonicalAppendedPiece dependent hsymm j g
    change (∑ y ∈ historyMaximalPieces (Finset.univ : Finset (WordHeapPiece (historyShapeAppend dependent j g).out dependent)),
      if wordHeapLabel y = j then historyMarkedPieceWeight dependent a (historyMarkedAppend dependent hsymm j (⟨g, marks⟩, fresh)) y *
        historyScaledUpperDensity (historyMarkedPieceWeight dependent a (historyMarkedAppend dependent hsymm j (⟨g, marks⟩, fresh))) (historyReferenceRho Δ) (Finset.univ.erase y) t else 0) = _
    rw [Finset.sum_eq_single x]
    · rw [ite_eq_left (historyCanonicalAppendedPiece_label dependent hsymm j g)]
      exact congrArg₂ (· * ·) (congrArg a (historyCanonicalMarkAppendEquiv_fresh dependent hsymm j g fresh marks))
        (historyCanonicalAppend_density_delete dependent hsymm j g fresh marks a _ t)
    · intro y hy hne
      have hn : wordHeapLabel y ≠ j := fun hj => hne (wordHeap_maximal_label_injective hrefl hsymm Finset.univ hy
        (historyCanonicalAppendedPiece_maximal dependent hsymm j g) (hj.trans (historyCanonicalAppendedPiece_label dependent hsymm j g).symm))
      simp [hn]
    · intro hn; exact (hn (historyCanonicalAppendedPiece_maximal dependent hsymm j g)).elim
  have htm (j : J) : Measurable (term j) := (historySigma_measurable_iff _).2 fun g => by
    change Measurable (fun marks : Fin (historyShapeLength dependent g) → E =>
      ∑ x ∈ historyMaximalPieces (Finset.univ : Finset (WordHeapPiece g.out dependent)),
        if wordHeapLabel x = j then a (marks (Fin.cast (historyShapeLength_out dependent g).symm x.position)) *
          historyScaledUpperDensity (historyMarkedPieceWeight dependent a ⟨g, marks⟩) (historyReferenceRho Δ) (Finset.univ.erase x) t else 0)
    apply Finset.measurable_fun_sum _; intro x _
    split_ifs
    · exact (ha.comp (measurable_pi_apply _)).mul (historyMarkedSubdensity_fiber_measurable dependent _ t a ha g (Finset.univ.erase x))
    · exact measurable_const
  have hti (j : J) : Integrable (fun h => F h * term j h) μ :=
    Integrable.of_bound (hF.mul (htm j)).aestronglyMeasurable (M * (B * (3 / 2 : ℝ) ^ Fintype.card J)) (Eventually.of_forall fun h => by
      rw [Real.norm_eq_abs, abs_mul]; refine mul_le_mul (hFbound h) ?_ (abs_nonneg _) hM
      by_cases hn : h ∈ Tset j
      · rcases h with ⟨g, marks⟩; obtain ⟨old, rfl⟩ := hn
        let p := (historyCanonicalMarkAppendEquiv dependent hsymm j old (E := E)).symm marks
        have hm : historyCanonicalMarkAppendEquiv dependent hsymm j old (p.1, p.2) = marks :=
          (historyCanonicalMarkAppendEquiv dependent hsymm j old).apply_symm_apply marks
        rw [← hm]; change |term j (historyMarkedAppend dependent hsymm j (⟨old, p.2⟩, p.1))| ≤ _
        rw [happ, abs_mul]
        have hb := historyMarkedDensity_bounds dependent hrefl hsymm Δ hlabels _ t B (historyReferenceRho_pos Δ) ht hB a habound hsmall ⟨old, p.2⟩
        have hp : 0 ≤ historyMarkedDensity dependent (historyReferenceRho Δ) t a ⟨old, p.2⟩ :=
          (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1
        rw [abs_of_nonneg hp]; exact mul_le_mul (habound _) hb.2 hp hB
      · rw [hzero j h hn, abs_zero]; positivity)
  have hrestrict (j : J) : ENNReal.ofReal (historyReferenceRho Δ) • Measure.map (historyMarkedAppend dependent hsymm j (E := E)) (μ.prod π) =
      μ.restrict (Tset j) := by
    have hsmul_sum : ∀ (c : ℝ≥0∞) (ν : HistoryShape (fun a b => ¬ dependent a b) → Measure (HistoryMarked dependent E)), c • Measure.sum ν = Measure.sum (fun i => c • ν i) :=
      fun c ν => by ext s hs; simp only [Measure.smul_apply, Measure.sum_apply _ hs, smul_eq_mul]; exact ENNReal.tsum_mul_left.symm
    have hraw : ENNReal.ofReal (historyReferenceRho Δ) • Measure.map (historyMarkedAppend dependent hsymm j (E := E))
        ((historyMarkedReferenceRaw dependent Δ π).prod π) = (historyMarkedReferenceRaw dependent Δ π).restrict (Tset j) := by
      have hfib (g : HistoryShape (fun a b => ¬ dependent a b)) :
          Measure.map (historyMarkedAppend dependent hsymm j (E := E))
            ((Measure.map (Sigma.mk g) (Measure.pi fun _ : Fin (historyShapeLength dependent g) => π)).prod π) =
          Measure.map (Sigma.mk (historyShapeAppend dependent j g)) (Measure.pi fun _ => π) := by
        let ν := Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π)
        let mk : (Fin (historyShapeLength dependent g) → E) → HistoryMarked dependent E := fun marks => ⟨g, marks⟩
        have hmkM : Measurable mk := historyMarked_measurable_mk dependent g
        have hprod : (Measure.map mk ν).prod π = Measure.map (Prod.map mk id) (ν.prod π) := by
          simpa only [Measure.map_id] using Measure.map_prod_map ν π hmkM measurable_id
        change Measure.map (historyMarkedAppend dependent hsymm j (E := E)) ((Measure.map mk ν).prod π) = _
        rw [hprod, Measure.map_map (historyMarkedAppend_measurable dependent hsymm j) (hmkM.prodMap measurable_id)]
        have hp := (historyCanonicalMarkAppendEquiv_preserving dependent hsymm j g π).comp Measure.measurePreserving_swap
        change Measure.map ((fun marks => (⟨historyShapeAppend dependent j g, marks⟩ : HistoryMarked dependent E)) ∘
          (⇑(historyCanonicalMarkAppendEquiv dependent hsymm j g) ∘ Prod.swap)) (ν.prod π) = _
        rw [← Measure.map_map (historyMarked_measurable_mk dependent _) hp.measurable, hp.map_eq]
      let G := Set.range (historyShapeAppend dependent j)
      let νf (g : HistoryShape (fun a b => ¬ dependent a b)) : Measure (HistoryMarked dependent E) :=
        ENNReal.ofReal (historyShapeReferenceWeight dependent Δ g) •
          Measure.map (fun marks => (⟨g, marks⟩ : HistoryMarked dependent E))
            (Measure.pi fun _ : Fin (historyShapeLength dependent g) => π)
      have hlhs : ENNReal.ofReal (historyReferenceRho Δ) • Measure.map (historyMarkedAppend dependent hsymm j (E := E))
          ((historyMarkedReferenceRaw dependent Δ π).prod π) = Measure.sum fun g => νf (historyShapeAppend dependent j g) := by
        unfold historyMarkedReferenceRaw
        rw [Measure.prod_sum_left, Measure.map_sum (historyMarkedAppend_measurable dependent hsymm j).aemeasurable, hsmul_sum]
        congr 1; funext g
        rw [Measure.prod_smul_left, Measure.map_smul, smul_smul, hfib g]
        · dsimp only [νf]; rw [historyShapeReferenceWeight_append, ENNReal.ofReal_mul (historyReferenceRho_pos Δ).le]
        · exact (historyMarkedAppend_measurable dependent hsymm j).aemeasurable
      rw [hlhs]; change _ = (Measure.sum νf).restrict (Tset j)
      rw [Measure.restrict_sum _ (hTmeas j)]
      have hres (g : HistoryShape (fun a b => ¬ dependent a b)) : (νf g).restrict (Tset j) = if g ∈ G then νf g else 0 := by
        rw [Measure.restrict_smul, Measure.restrict_map (historyMarked_measurable_mk dependent g) (hTmeas j)]
        have hp : (Sigma.mk g) ⁻¹' Tset j = if g ∈ G then Set.univ else ∅ := by
          ext marks; simp only [Set.mem_preimage, Tset, Set.mem_setOf_eq]; by_cases hg : g ∈ G <;> simp [G, hg]
        rw [hp]; by_cases hg : g ∈ G <;> simp [hg, νf]
      simp_rw [hres]
      have hsub : Measure.sum (fun g => if g ∈ G then νf g else 0) = Measure.sum (fun g : G => νf g.val) := by
        ext s hs; simp only [Measure.sum_apply _ hs]
        exact (tsum_congr fun i => show (if i ∈ G then νf i else 0) s = if i ∈ G then νf i s else 0 by split_ifs <;> rfl).trans
          (by simpa [Set.indicator_apply] using (tsum_subtype G fun i => νf i s).symm)
      rw [hsub]; exact Measure.sum_comp_equiv (Equiv.ofInjective (historyShapeAppend dependent j) (historyShapeAppend_injective dependent hrefl hsymm j)) fun g : G => νf g.val
    unfold μ historyMarkedReference
    rw [Measure.prod_smul_left, Measure.map_smul,
      Measure.restrict_smul, smul_smul, mul_comm, ← smul_smul, hraw]
    exact (historyMarkedAppend_measurable dependent hsymm j).aemeasurable
  have hint_j (j : J) : (∫ h, F h * term j h ∂μ) = historyReferenceRho Δ *
      ∫ p : HistoryMarked dependent E × E, F (historyMarkedAppend dependent hsymm j p) * a p.2 *
        historyMarkedDensity dependent (historyReferenceRho Δ) t a p.1 ∂μ.prod π := by
    let G := fun h => F h * term j h
    have hG : Measurable G := hF.mul (htm j)
    have he := congrArg (fun ν : Measure (HistoryMarked dependent E) => ∫ h, G h ∂ν) (hrestrict j)
    have hindG : (Tset j).indicator G = G := funext fun h => by
      by_cases ht' : h ∈ Tset j
      · simp [ht']
      · simp [ht', G, hzero j h ht']
    rw [integral_smul_measure, integral_map (historyMarkedAppend_measurable dependent hsymm j).aemeasurable hG.aestronglyMeasurable,
      ← integral_indicator (hTmeas j), hindG, ENNReal.toReal_ofReal (historyReferenceRho_pos Δ).le] at he
    change historyReferenceRho Δ * (∫ p, G (historyMarkedAppend dependent hsymm j p) ∂μ.prod π) = ∫ h, G h ∂μ at he
    rw [← he]; congr 1; exact integral_congr_ae (Eventually.of_forall fun p => by dsimp only [G]; rw [happ]; ring)
  have hsum_eq (h : HistoryMarked dependent E) : F h * historyMarkedDensityDerivative dependent (historyReferenceRho Δ) t a h =
      (historyReferenceRho Δ)⁻¹ * ∑ j, F h * term j h := by
    unfold historyMarkedDensityDerivative; rw [← Finset.mul_sum]; dsimp only [term]; rw [Finset.sum_comm]
    have : (∑ x ∈ historyMaximalPieces Finset.univ, ∑ j : J, if wordHeapLabel x = j then
        historyMarkedPieceWeight dependent a h x * historyScaledUpperDensity (historyMarkedPieceWeight dependent a h) (historyReferenceRho Δ) (Finset.univ.erase x) t else 0) =
        ∑ x ∈ historyMaximalPieces Finset.univ, historyMarkedPieceWeight dependent a h x *
          historyScaledUpperDensity (historyMarkedPieceWeight dependent a h) (historyReferenceRho Δ) (Finset.univ.erase x) t :=
      Finset.sum_congr rfl fun _ _ => by simp
    rw [this]; ring
  simp_rw [hsum_eq]; rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ => hti j]
  simp_rw [hint_j]; unfold historyMarkedGeneratorExpectation
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (historyReferenceRho_pos Δ).ne', one_mul]

theorem historyMarkedPrior_integral_eq_expectation (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (t B : ℝ) (ht : 0 ≤ t) (hB : 0 ≤ B) {E : Type*} [MeasurableSpace E]
    (π : Measure E) (a : E → ℝ) (ha : Measurable a) (habound : ∀ e, |a e| ≤ B)
    (hsmall : t * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2)) (F : HistoryMarked dependent E → ℝ) :
    (∫ h, F h ∂historyMarkedPrior dependent Δ t π a) =
      historyMarkedExpectation dependent (historyReferenceRho Δ) (historyMarkedReference dependent Δ π) a F t := by
  rw [historyMarkedPrior_eq_withDensity dependent Δ t π a ha,
    integral_withDensity_eq_integral_toReal_smul (historyMarkedDensity_measurable dependent _ t a ha).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  have hp : 0 ≤ historyMarkedDensity dependent (historyReferenceRho Δ) t a h :=
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans
      (historyMarkedDensity_bounds dependent hrefl hsymm Δ hlabels _ t B (historyReferenceRho_pos Δ) ht hB a habound hsmall h).1
  simp only [ENNReal.toReal_ofReal hp, smul_eq_mul]; ring

def historyMarkedPriorGenerator (dependent : J → J → Prop) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (t : ℝ) {E : Type*} [MeasurableSpace E] (π : Measure E) (a : E → ℝ)
    (F : HistoryMarked dependent E → ℝ) : ℝ :=
  ∑ j, ∫ p : HistoryMarked dependent E × E, F (historyMarkedAppend dependent hsymm j p) * a p.2
    ∂(historyMarkedPrior dependent Δ t π a).prod π

theorem historyMarkedPriorGenerator_eq_reference (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (t B : ℝ) (ht : 0 ≤ t) (hB : 0 ≤ B) {E : Type*} [MeasurableSpace E]
    (π : Measure E) [IsProbabilityMeasure π] (a : E → ℝ) (ha : Measurable a) (habound : ∀ e, |a e| ≤ B)
    (hsmall : t * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2)) (F : HistoryMarked dependent E → ℝ) :
    historyMarkedPriorGenerator dependent hsymm Δ t π a F =
      historyMarkedGeneratorExpectation dependent hsymm (historyReferenceRho Δ) t (historyMarkedReference dependent Δ π) π a F := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmp : Measurable (fun z : HistoryMarked dependent E × E =>
      ENNReal.ofReal (historyMarkedDensity dependent (historyReferenceRho Δ) t a z.1)) :=
    (historyMarkedDensity_measurable dependent _ t a ha).ennreal_ofReal.comp measurable_fst
  rw [historyMarkedPrior_eq_withDensity dependent Δ t π a ha,
    prod_withDensity_left (historyMarkedDensity_measurable dependent _ t a ha).ennreal_ofReal,
    integral_withDensity_eq_integral_toReal_smul hmp (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have hp : 0 ≤ historyMarkedDensity dependent (historyReferenceRho Δ) t a p.1 :=
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans
      (historyMarkedDensity_bounds dependent hrefl hsymm Δ hlabels _ t B (historyReferenceRho_pos Δ) ht hB a habound hsmall p.1).1
  simp only [ENNReal.toReal_ofReal hp, smul_eq_mul]; ring

theorem historyMarkedDensity_lipschitzOn (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (ρ T B : ℝ) (hρ : 0 < ρ) (hB : 0 ≤ B) {E : Type*} [MeasurableSpace E]
    (a : E → ℝ) (habound : ∀ e, |a e| ≤ B) (hsmall : T * B / ρ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2))
    (h : HistoryMarked dependent E) :
    LipschitzOnWith ⟨ρ⁻¹ * (Fintype.card J : ℝ) * B * (3 / 2 : ℝ) ^ Fintype.card J, by positivity⟩
      (fun t => historyMarkedDensity dependent ρ t a h) (Icc 0 T) :=
  (convex_Icc (0 : ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun u _ => (historyMarkedDensity_hasDerivAt dependent ρ u a h).hasDerivWithinAt) fun u hu => by
      apply NNReal.coe_le_coe.1; change ‖historyMarkedDensityDerivative dependent ρ u a h‖ ≤ _; rw [Real.norm_eq_abs]
      exact historyMarkedDensityDerivative_bound dependent hrefl hsymm Δ hlabels ρ u B hρ hu.1 hB a habound
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hB) hρ.le).trans hsmall) h

theorem historyMarkedPrior_invariant_law (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (T B : ℝ) (hT : 0 ≤ T) (hB : 0 ≤ B)
    {E X : Type*} [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace X]
    (π : Measure E) [IsProbabilityMeasure π] (a : E → ℝ) (ha : Measurable a)
    (hcenter : ∫ e, a e ∂π = 0) (habound : ∀ e, |a e| ≤ B)
    (hsmall : T * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2))
    (f : HistoryMarked dependent E → X) (hf : Measurable f)
    (hkill : ∀ j h S, MeasurableSet S → ∫ e, (S.indicator (fun _ : X => (1 : ℝ))) (f (historyMarkedAppend dependent hsymm j (h, e))) * a e ∂π = 0)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Measure.map f (historyMarkedPrior dependent Δ t π a) = Measure.map f (historyMarkedReference dependent Δ π) := by
  let μ := historyMarkedReference dependent Δ π
  let _ := historyMarkedReference_probability dependent hrefl hsymm Δ hΔ hlabels π
  have hs (u : ℝ) (hu : u ∈ Icc 0 T) : u * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ) ^ 2) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hB) (historyReferenceRho_pos Δ).le).trans hsmall
  have hi_a : Integrable a π := Integrable.of_bound ha.aestronglyMeasurable B (Eventually.of_forall fun e => by simpa only [Real.norm_eq_abs] using habound e)
  let _ := historyMarkedPrior_probability dependent hrefl hsymm Δ hΔ hlabels t B ht.1 hB π a hi_a hcenter habound (hs t ht)
  ext S hS
  rw [Measure.map_apply hf hS, Measure.map_apply hf hS]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
  let F := (f ⁻¹' S).indicator (fun _ : HistoryMarked dependent E => (1 : ℝ))
  have hF : Measurable F := (measurable_const : Measurable (fun _ => (1 : ℝ))).indicator (hf hS)
  have hFb (h : HistoryMarked dependent E) : |F h| ≤ 1 := by by_cases hh : f h ∈ S <;> simp [F, hh]
  let g := historyMarkedExpectation dependent (historyReferenceRho Δ) μ a F
  have hInt (u : ℝ) (hu : u ∈ Icc 0 T) : Integrable (fun h => F h * historyMarkedDensity dependent (historyReferenceRho Δ) u a h) μ :=
    Integrable.of_bound (hF.mul (historyMarkedDensity_measurable dependent _ u a ha)).aestronglyMeasurable ((3 / 2 : ℝ) ^ Fintype.card J)
      (Eventually.of_forall fun h => by
        rw [Real.norm_eq_abs, abs_mul]
        have hb := historyMarkedDensity_bounds dependent hrefl hsymm Δ hlabels _ u B (historyReferenceRho_pos Δ) hu.1 hB a habound (hs u hu) h
        have hp : 0 ≤ historyMarkedDensity dependent (historyReferenceRho Δ) u a h := (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1
        rw [abs_of_nonneg hp]; simpa using mul_le_mul (hFb h) hb.2 hp zero_le_one)
  have hAC : AbsolutelyContinuousOnInterval g 0 T := by
    let D : ℝ := (historyReferenceRho Δ)⁻¹ * (Fintype.card J : ℝ) * B * (3 / 2 : ℝ) ^ Fintype.card J
    have hD : 0 ≤ D := by have := historyReferenceRho_pos Δ; positivity
    have hlip : LipschitzOnWith ⟨D, hD⟩ g (Icc 0 T) := LipschitzOnWith.of_dist_le_mul fun u hu v hv => by
      rw [Real.dist_eq, Real.dist_eq, show g u - g v = ∫ h, F h * historyMarkedDensity dependent (historyReferenceRho Δ) u a h -
        F h * historyMarkedDensity dependent (historyReferenceRho Δ) v a h ∂μ from (integral_sub (hInt u hu) (hInt v hv)).symm]
      change _ ≤ D * |u - v|
      simpa using norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun h => F h * historyMarkedDensity dependent (historyReferenceRho Δ) u a h -
          F h * historyMarkedDensity dependent (historyReferenceRho Δ) v a h)
        (C := D * |u - v|) (Eventually.of_forall fun h => by
          rw [← mul_sub, norm_mul, Real.norm_eq_abs]
          have hl := (historyMarkedDensity_lipschitzOn dependent hrefl hsymm Δ hlabels _ T B (historyReferenceRho_pos Δ) hB a habound hsmall h).dist_le_mul u hu v hv
          rw [Real.dist_eq, Real.dist_eq] at hl
          exact (mul_le_mul_of_nonneg_right (hFb h) (norm_nonneg _)).trans (by rw [one_mul, Real.norm_eq_abs]; exact hl))
    rw [← uIcc_of_le hT] at hlip; exact hlip.absolutelyContinuousOnInterval
  have hzero : ∀ᵐ u : ℝ, u ∈ uIcc 0 T → HasDerivAt g 0 u := by
    filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ u : ℝ, u ≠ 0), (by rw [ae_iff]; simp : ∀ᵐ u : ℝ, u ≠ T)] with u hu0 huT hu
    rw [uIcc_of_le hT] at hu
    have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0); have hu_lt : u < T := lt_of_le_of_ne hu.2 huT
    let D : ℝ := (historyReferenceRho Δ)⁻¹ * (Fintype.card J : ℝ) * B * (3 / 2 : ℝ) ^ Fintype.card J
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun v h => F h * historyMarkedDensity dependent (historyReferenceRho Δ) v a h)
      (F' := fun v h => F h * historyMarkedDensityDerivative dependent (historyReferenceRho Δ) v a h)
      (bound := fun _ => D) (s := Ioo 0 T) (Ioo_mem_nhds hu_pos hu_lt)
      (Eventually.of_forall fun v => (hF.mul (historyMarkedDensity_measurable dependent _ v a ha)).aestronglyMeasurable)
      (hInt u hu) (hF.mul (historyMarkedDensityDerivative_measurable dependent _ u a ha)).aestronglyMeasurable
      (Eventually.of_forall fun h v hv => by
        rw [Real.norm_eq_abs, abs_mul]
        simpa using mul_le_mul (hFb h) (historyMarkedDensityDerivative_bound dependent hrefl hsymm Δ hlabels _ v B (historyReferenceRho_pos Δ) hv.1.le hB a habound (hs v ⟨hv.1.le, hv.2.le⟩) h) (abs_nonneg _) zero_le_one)
      (integrable_const D)
      (Eventually.of_forall fun h v _ => (historyMarkedDensity_hasDerivAt dependent _ v a h).const_mul (F h))).2
    rw [historyMarkedDensityDerivative_integral_eq_generator dependent hrefl hsymm Δ hΔ hlabels u B hu.1 hB π a ha habound (hs u hu) F hF 1 zero_le_one hFb] at hd
    have hgen0 : historyMarkedGeneratorExpectation dependent hsymm (historyReferenceRho Δ) u μ π a F = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hGi : Integrable (fun p : HistoryMarked dependent E × E => F (historyMarkedAppend dependent hsymm j p) * a p.2 *
            historyMarkedDensity dependent (historyReferenceRho Δ) u a p.1) (μ.prod π) :=
          Integrable.of_bound (((hF.comp (historyMarkedAppend_measurable dependent hsymm j)).mul (ha.comp measurable_snd)).mul
            ((historyMarkedDensity_measurable dependent _ u a ha).comp measurable_fst)).aestronglyMeasurable (B * (3 / 2 : ℝ) ^ Fintype.card J)
            (Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              have hb := historyMarkedDensity_bounds dependent hrefl hsymm Δ hlabels _ u B (historyReferenceRho_pos Δ) hu.1 hB a habound (hs u hu) p.1
              have hp : 0 ≤ historyMarkedDensity dependent (historyReferenceRho Δ) u a p.1 := (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1
              rw [abs_of_nonneg hp]
              simpa using mul_le_mul (mul_le_mul (hFb _) (habound _) (abs_nonneg _) zero_le_one) hb.2 hp (by positivity))
        rw [integral_prod _ hGi]
        have hin (h : HistoryMarked dependent E) : (∫ e, F (historyMarkedAppend dependent hsymm j (h, e)) * a e *
            historyMarkedDensity dependent (historyReferenceRho Δ) u a h ∂π) = 0 := by
          rw [integral_mul_const, show (fun e => F (historyMarkedAppend dependent hsymm j (h, e)) * a e) =
            fun e => S.indicator (fun _ : X => (1 : ℝ)) (f (historyMarkedAppend dependent hsymm j (h, e))) * a e from
            funext fun e => by by_cases hh : f (historyMarkedAppend dependent hsymm j (h, e)) ∈ S <;> simp [F, hh], hkill j h S hS, zero_mul]
        simp_rw [hin]; exact integral_zero _ _
    rwa [hgen0] at hd
  obtain ⟨C, hC⟩ := hAC.const_of_ae_hasDerivAt_zero hzero
  have hft : g t = g 0 := (hC t (by simpa only [uIcc_of_le hT] using ht)).trans (hC 0 (by simp only [uIcc_of_le hT, mem_Icc]; exact ⟨le_rfl, hT⟩)).symm
  have he : (∫ h, F h ∂historyMarkedPrior dependent Δ t π a) = ∫ h, F h ∂μ :=
    (historyMarkedPrior_integral_eq_expectation dependent hrefl hsymm Δ hlabels t B ht.1 hB π a ha habound (hs t ht) F).trans
      (hft.trans (by simp only [g, μ, historyMarkedExpectation, historyMarkedDensity_zero, mul_one]))
  change (∫ h, (f ⁻¹' S).indicator (1 : HistoryMarked dependent E → ℝ) h ∂historyMarkedPrior dependent Δ t π a) =
    ∫ h, (f ⁻¹' S).indicator (1 : HistoryMarked dependent E → ℝ) h ∂μ at he
  rwa [integral_indicator_one (hf hS), integral_indicator_one (hf hS)] at he

end DerivativeAndTransport

section MassConcentration

private theorem product_centered_mgf_le {E : Type*} [MeasurableSpace E] [Nonempty E]
    (n : ℕ) (π : Fin n → Measure E) [∀ i, IsProbabilityMeasure (π i)]
    (F : (Fin n → E) → ℝ) (hF : Measurable F) (R c : ℝ) (hc : 0 ≤ c)
    (hbound : ∀ x, |F x| ≤ R) (hosc : ∀ i x y, |F (Function.update x i y) - F x| ≤ c) (u : ℝ) :
    (∫ x, Real.exp (u * (F x - ∫ y, F y ∂Measure.pi π)) ∂Measure.pi π) ≤ Real.exp ((n : ℝ) * u ^ 2 * c ^ 2 / 8) := by
  have hunc : ∀ (m : ℕ) (π : Fin m → Measure E) [∀ i, IsProbabilityMeasure (π i)] (F : (Fin m → E) → ℝ),
      Measurable F → (∀ x, |F x| ≤ R) → (∀ i x y, |F (Function.update x i y) - F x| ≤ c) →
      (∫ x, Real.exp (u * F x) ∂Measure.pi π) ≤ Real.exp (u * ∫ x, F x ∂Measure.pi π) * Real.exp ((m : ℝ) * u ^ 2 * c ^ 2 / 8) := by
    intro m; induction m with
    | zero =>
      intro π _ F _ _ _
      have hf : F = fun _ => F Fin.elim0 := funext fun x => congrArg F (Subsingleton.elim _ _)
      rw [hf]; simp
    | succ m ih =>
      intro π _ F hF hbound hosc
      let ν := π (Fin.last m); let μ := Measure.pi (fun i : Fin m => π i.castSucc)
      let e := historyFiniteMarkAppendEquiv m (E := E)
      have hsnoc (fresh : E) (marks : Fin m → E) : e (fresh, marks) = Fin.snoc marks fresh :=
        funext (Fin.lastCases (by rw [historyFiniteMarkAppendEquiv_last, Fin.snoc_last]) fun k => by rw [historyFiniteMarkAppendEquiv_old, Fin.snoc_castSucc])
      have hp : MeasurePreserving e (ν.prod μ) (Measure.pi π) := by
        simpa only [e, historyFiniteMarkAppendEquiv, Fin.succAbove_last_apply] using (measurePreserving_piFinSuccAbove π (Fin.last m)).symm _
      let H := fun p : E × (Fin m → E) => F (e p); have hH : Measurable H := hF.comp e.measurable
      have hHi : Integrable H (ν.prod μ) := Integrable.of_bound hH.aestronglyMeasurable R (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hbound (e p))
      let G := fun x : Fin m → E => ∫ y, H (y, x) ∂ν
      have hG : Measurable G := hH.stronglyMeasurable.integral_prod_left'.measurable
      have hXi (x : Fin m → E) : Integrable (fun y => H (y, x)) ν :=
        Integrable.of_bound (hH.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable R
          (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs, Function.comp_apply, id_eq, H] using hbound (e (y, x)))
      have hGb (x : Fin m → E) : |G x| ≤ R := by
        simpa [G, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => H (y, x)) (C := R)
          (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs, H] using hbound (e (y, x)))
      have hGo (i : Fin m) (x : Fin m → E) (y : E) : |G (Function.update x i y) - G x| ≤ c := by
        change |(∫ z, H (z, Function.update x i y) ∂ν) - ∫ z, H (z, x) ∂ν| ≤ c; rw [← integral_sub (hXi _) (hXi _)]
        simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := ν)
          (f := fun z => H (z, Function.update x i y) - H (z, x)) (C := c) (Eventually.of_forall fun z => by
            simpa only [H, hsnoc, Fin.snoc_update, Real.norm_eq_abs] using hosc i.castSucc (Fin.snoc x z) y)
      have hpt (x : Fin m → E) : (∫ y, Real.exp (u * H (y, x)) ∂ν) ≤ Real.exp (u * G x) * Real.exp (u ^ 2 * c ^ 2 / 8) := by
        have hc1 := centered_mgf_le_of_oscillation ν (fun y => H (y, x)) (hH.comp (measurable_id.prodMk measurable_const)) R c hc
          (fun y => hbound (e (y, x))) (fun y z => by simpa only [H, hsnoc, Fin.update_snoc_last] using hosc (Fin.last m) (Fin.snoc x z) y) u
        rw [show (fun y => Real.exp (u * H (y, x))) = fun y => Real.exp (u * G x) * Real.exp (u * (H (y, x) - G x)) from
          funext fun y => by rw [← Real.exp_add]; congr 1; ring, integral_const_mul]
        exact mul_le_mul_of_nonneg_left hc1 (Real.exp_pos _).le
      have hEi : Integrable (fun p => Real.exp (u * H p)) (ν.prod μ) :=
        Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul hH)).aestronglyMeasurable (Real.exp (|u| * R))
          (Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.2 ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbound (e p)) (abs_nonneg u))))
      have hEGi : Integrable (fun x => Real.exp (u * G x)) μ :=
        Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul hG)).aestronglyMeasurable (Real.exp (|u| * R))
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.2 ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hGb x) (abs_nonneg u))))
      rw [← hp.integral_comp' (fun x => Real.exp (u * F x)), integral_prod_symm _ hEi, ← hp.integral_comp' F, integral_prod_symm H hHi]
      calc _ ≤ ∫ x, Real.exp (u * G x) * Real.exp (u ^ 2 * c ^ 2 / 8) ∂μ := integral_mono hEi.integral_prod_right (hEGi.mul_const _) hpt
        _ = (∫ x, Real.exp (u * G x) ∂μ) * Real.exp (u ^ 2 * c ^ 2 / 8) := integral_mul_const _ _
        _ ≤ (Real.exp (u * ∫ x, G x ∂μ) * Real.exp ((m : ℝ) * u ^ 2 * c ^ 2 / 8)) * Real.exp (u ^ 2 * c ^ 2 / 8) :=
            mul_le_mul_of_nonneg_right (ih _ G hG hGb hGo) (Real.exp_pos _).le
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have hh := hunc n π F hF hbound hosc
  let m := ∫ y, F y ∂Measure.pi π
  change (∫ x, Real.exp (u * (F x - m)) ∂Measure.pi π) ≤ _
  rw [show (fun x => Real.exp (u * (F x - m))) = fun x => Real.exp (-u * m) * Real.exp (u * F x) from
    funext fun x => by rw [← Real.exp_add]; congr 1; ring, integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq (by rw [← mul_assoc, ← Real.exp_add]; simp [m, neg_mul])

variable {J : Type*} [Fintype J] [LinearOrder J]

theorem historyMarkedReference_mean_one (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    {E : Type*} [MeasurableSpace E] (π : Measure E) [IsProbabilityMeasure π]
    (m : HistoryMarked dependent E → ℝ) (hm : Measurable m) (R : ℝ) (hbound : ∀ h, |m h| ≤ R)
    (hmean : ∀ g, (∫ marks, m ⟨g, marks⟩ ∂Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π)) = 1) :
    (∫ h, m h ∂historyMarkedReference dependent Δ π) = 1 := by
  have hu := historyMarkedReference_integral_le_of_fiber_bound dependent hrefl hsymm Δ hΔ hlabels π m hm R 1 hbound fun g => (hmean g).le
  have hl := historyMarkedReference_integral_le_of_fiber_bound dependent hrefl hsymm Δ hΔ hlabels π (fun h => -m h) hm.neg R (-1)
    (fun h => by simpa only [abs_neg] using hbound h) fun g => by rw [integral_neg, hmean g]
  rw [integral_neg] at hl; linarith

theorem historyMarkedReference_mass_mgf (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    {E : Type*} [MeasurableSpace E] [Nonempty E] (π : Measure E) [IsProbabilityMeasure π]
    (m : HistoryMarked dependent E → ℝ) (hm : Measurable m) (R c : ℝ) (hc : 0 ≤ c) (hbound : ∀ h, |m h| ≤ R)
    (hmean : ∀ g, (∫ marks, m ⟨g, marks⟩ ∂Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π)) = 1)
    (hosc : ∀ g j (marks marks' : Fin (historyShapeLength dependent g) → E),
      (∀ i, historyShapeCanonicalLabels dependent g i ≠ j → marks i = marks' i) → |m ⟨g, marks⟩ - m ⟨g, marks'⟩| ≤ c) (u : ℝ) :
    (∫ h, Real.exp (u * (m h - 1)) ∂historyMarkedReference dependent Δ π) ≤ Real.exp ((Fintype.card J : ℝ) * u ^ 2 * c ^ 2 / 8) := by
  classical
  refine historyMarkedReference_integral_le_of_fiber_bound dependent hrefl hsymm Δ hΔ hlabels π
    (fun h => Real.exp (u * (m h - 1))) (Real.measurable_exp.comp (measurable_const.mul (hm.sub measurable_const)))
    (Real.exp (|u| * (R + 1))) _ (fun h => by
      rw [abs_of_pos (Real.exp_pos _)]
      have h1 : |m h - 1| ≤ R + 1 := by have hh := abs_sub (m h) 1; norm_num only [abs_one] at hh; linarith [hbound h]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg u)))) fun g => ?_
  let I := Fin (historyShapeLength dependent g); let labels := historyShapeCanonicalLabels dependent g
  let ν := Measure.pi (fun _ : I => π); let μ := Measure.pi (fun _ : J => ν)
  let recMap : (J → I → E) → (I → E) := fun blocks i => blocks (labels i) i
  have hrecM : Measurable recMap := measurable_pi_iff.2 fun i => (measurable_pi_apply i).comp (measurable_pi_apply (labels i))
  have hrecP : MeasurePreserving recMap μ ν := ⟨hrecM, (Measure.pi_eq (μ := fun _ : I => π) fun s hs => by
    rw [Measure.map_apply hrecM (MeasurableSet.univ_pi hs)]
    have hp : recMap ⁻¹' (Set.univ.pi s) = Set.univ.pi fun j : J => Set.univ.pi fun i : I => if labels i = j then s i else Set.univ := by
      ext blocks; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, recMap]
      refine ⟨fun h j i => ?_, fun h i => by simpa only [ite_true] using h (labels i) i⟩
      by_cases hij : labels i = j
      · simpa [hij] using h i
      · simp [hij]
    rw [hp, Measure.pi_pi]; simp_rw [ν, Measure.pi_pi]
    have he (j : J) (i : I) : π (if labels i = j then s i else Set.univ) = if labels i = j then π (s i) else 1 := by split_ifs <;> simp
    simp_rw [he]; rw [Finset.prod_comm]; exact Finset.prod_congr rfl fun _ _ => by simp).symm⟩
  let f := (Fintype.equivFin J).symm; let eJ := MeasurableEquiv.piCongrLeft (fun _ : J => I → E) f
  have hpeJ : MeasurePreserving eJ (Measure.pi fun _ : Fin (Fintype.card J) => ν) μ := measurePreserving_piCongrLeft (fun _ => ν) f
  have hupd (x : Fin (Fintype.card J) → I → E) (i : Fin (Fintype.card J)) (y : I → E) :
      eJ (Function.update x i y) = Function.update (eJ x) (f i) y := by
    funext j; obtain ⟨k, rfl⟩ := f.surjective j
    change MeasurableEquiv.piCongrLeft (fun _ : J => I → E) f (Function.update x i y) (f k) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    by_cases hk : k = i
    · subst k; simp
    · rw [Function.update_of_ne hk, Function.update_of_ne (fun h => hk (f.injective h))]
      exact (MeasurableEquiv.piCongrLeft_apply_apply f (β := fun _ : J => I → E) x k).symm
  let Fg (marks : I → E) : ℝ := m ⟨g, marks⟩
  have hFg : Measurable Fg := hm.comp (historyMarked_measurable_mk dependent g)
  have hcompP : MeasurePreserving (recMap ∘ eJ) (Measure.pi fun _ : Fin (Fintype.card J) => ν) ν := hrecP.comp hpeJ
  have hmgf := product_centered_mgf_le (Fintype.card J) (fun _ => ν) (Fg ∘ recMap ∘ eJ) (hFg.comp hcompP.measurable) R c hc
    (fun x => hbound ⟨g, recMap (eJ x)⟩) (fun i x y => by
      dsimp only [Function.comp_apply, Fg]; rw [hupd]
      exact hosc g (f i) _ _ fun l hl => by dsimp only [recMap]; rw [Function.update_of_ne (show labels l ≠ f i from hl)]) u
  have hmean' : (∫ x, (Fg ∘ recMap ∘ eJ) x ∂Measure.pi fun _ : Fin (Fintype.card J) => ν) = 1 :=
    ((integral_map hcompP.measurable.aemeasurable hFg.aestronglyMeasurable).symm.trans
      (congrArg (fun M : Measure (I → E) => ∫ marks, Fg marks ∂M) hcompP.map_eq)).trans (hmean g)
  rw [hmean'] at hmgf
  have hmeasExp : Measurable (fun marks : I → E => Real.exp (u * (Fg marks - 1))) :=
    Real.measurable_exp.comp (measurable_const.mul (hFg.sub measurable_const))
  have hintEq : (∫ x, Real.exp (u * (Fg (recMap (eJ x)) - 1)) ∂Measure.pi fun _ : Fin (Fintype.card J) => ν) =
      ∫ marks, Real.exp (u * (Fg marks - 1)) ∂ν :=
    (integral_map hcompP.measurable.aemeasurable hmeasExp.aestronglyMeasurable).symm.trans
      (congrArg (fun M : Measure (I → E) => ∫ marks, Real.exp (u * (Fg marks - 1)) ∂M) hcompP.map_eq)
  dsimp only [Function.comp_apply] at hmgf; rwa [hintEq] at hmgf

end MassConcentration
end NearlyMinimax
