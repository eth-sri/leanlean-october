module

public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseAsmPtQ
public import Chazelle.Core.FuseAsmFin
public import Chazelle.Core.FuseAsmList

/-!
# WP-F fusion assembly, part 15: the query lists of the two sweeps

The query list of side `0` is `endQL N₁.chords ++ P₀` and that of side `1` is
`endQL N₂.chords ++ P₁`, where the point queries are

* `P₀ = v₁ ++ v₀ ++ t₁ ++ t₀ ++ k₀`: the shared vertex and the top of `C₁` in both directions
  (codes `1`, `0`), and the cap query if its far arm is on `C₁`;
* `P₁ = t'₁ ++ t'₀ ++ k₁`: the top of `C₂` in both directions and the cap query if its far arm
  is on `C₂`.

`PtLists` collects the `PtAns` facts; `cover_of` proves `Cover` and the validity of all queries.
-/

namespace Chazelle.Core.FuseAsm

@[expose] public section

open Chazelle.Merge (lend rend)

variable {i : ℕ} {z : Point} {σ : ℝ} {l v₁ v₀ t₁ t₀ k₀ t'₁ t'₀ k₁ : List (ℕ × ℕ × ℕ)}
  {N N₁ N₂ : NF}

variable (J : Merge.Junction) (Q : Polygon)

theorem geoQ_append (i : ℕ) (A B : List (ℕ × ℕ × ℕ)) :
    geoQ J Q i (A ++ B) = geoQ J Q i A ∪ geoQ J Q i B := by
  ext x; simp only [geoQ, List.mem_append, Set.mem_union, Set.mem_ofPred_eq]
  grind

theorem endQ_union (S₁ S₂ : Set (Set Point)) : endQ (S₁ ∪ S₂) = endQ S₁ ∪ endQ S₂ := by
  ext x; simp only [endQ, Set.mem_union, Set.mem_ofPred_eq]
  grind

section
variable (h : PtAns J Q i z σ l)
include h

theorem geo_ptAns :
    geoQ J Q i l ⊆ {(z, σ)} ∧ (J.whole.FreeAt z σ → (z, σ) ∈ geoQ J Q i l) := by
  refine ⟨?_, fun hf => ?_⟩
  · rintro x ⟨q, hq, rfl⟩
    obtain ⟨-, -, hp⟩ := h.1 q hq
    grind
  · cases l with
    | nil => exact absurd hf (h.2 rfl)
    | cons q l =>
      obtain ⟨-, -, hp⟩ := h.1 q (by simp)
      exact ⟨q, by simp, by grind⟩

theorem ok_ptAns :
    ∀ q ∈ l, QueryOK J Q i q ∧ HeightOK J Q i q := fun q hq =>
  ⟨(h.1 q hq).1, (h.1 q hq).2.1⟩

end

/-- The chord-end queries have the heights of their codes. -/
theorem endQL_height (i : ℕ) (hN : (J.sideChain i).model.IsNF Q N) :
    ∀ q ∈ endQL N.chords, HeightOK J Q i q := by
  intro q hq
  simp only [endQL, List.mem_map, List.mem_range] at hq
  obtain ⟨j, hj, rfl⟩ := hq
  have hA := hN.2.2.1 (j / 2) (show j / 2 < N.chords.length by omega)
  unfold NF.chord at hA
  obtain ⟨⟨-, -, -, hml, -⟩, ⟨-, -, -, hmr, -⟩⟩ := hA
  unfold HeightOK
  split_ifs
  · exact hml.1
  · exact hmr.1

/-- The nearer arm of the cap is `u` (the far arm `[v, w]` is on `C₂`). -/
def NearU : Prop := |J.sharedU.2 - J.sharedV.2| < |J.sharedW.2 - J.sharedV.2|

/-- The cap queries of the two sides. -/
def CapAns (k₀ k₁ : List (ℕ × ℕ × ℕ)) : Prop :=
  (SharedExtremum J → (¬ NearU J → PtAns J Q 0 J.capOrigin J.capDir k₀ ∧ k₁ = []) ∧
    (NearU J → k₀ = [] ∧ PtAns J Q 1 J.capOrigin J.capDir k₁)) ∧
  (¬ SharedExtremum J → k₀ = [] ∧ k₁ = [])

/-- The point queries of the two sides. -/
structure PtLists (v₁ v₀ t₁ t₀ k₀ t'₁ t'₀ k₁ : List (ℕ × ℕ × ℕ)) : Prop where
  v₁ : PtAns J Q 0 (J.whole.vertex J.m₁) 1 v₁
  v₀ : PtAns J Q 0 (J.whole.vertex J.m₁) (-1) v₀
  t₁ : PtAns J Q 0 (J.whole.vertex J.left.topIdx) 1 t₁
  t₀ : PtAns J Q 0 (J.whole.vertex J.left.topIdx) (-1) t₀
  t'₁ : PtAns J Q 1 (J.whole.vertex (J.m₁ + J.right.topIdx)) 1 t'₁
  t'₀ : PtAns J Q 1 (J.whole.vertex (J.m₁ + J.right.topIdx)) (-1) t'₀
  cap : CapAns J Q k₀ k₁

theorem cover_of (hN₁ : J.left.model.IsNF Q N₁)
    (hN₂ : J.right.model.IsNF Q N₂)
    (hP : PtLists J Q v₁ v₀ t₁ t₀ k₀ t'₁ t'₀ k₁) :
    Cover J Q (N₁.F J.left.model Q) (N₂.F J.right.model Q)
        (endQL N₁.chords ++ (v₁ ++ v₀ ++ t₁ ++ t₀ ++ k₀))
        (endQL N₂.chords ++ (t'₁ ++ t'₀ ++ k₁)) ∧
      (∀ q ∈ endQL N₁.chords ++ (v₁ ++ v₀ ++ t₁ ++ t₀ ++ k₀),
        QueryOK J Q 0 q ∧ HeightOK J Q 0 q) ∧
      (∀ q ∈ endQL N₂.chords ++ (t'₁ ++ t'₀ ++ k₁), QueryOK J Q 1 q ∧ HeightOK J Q 1 q) := by
  obtain ⟨ok₁, ge₁⟩ := endQL_ok J Q 0 hN₁
  obtain ⟨ok₂, ge₂⟩ := endQL_ok J Q 1 hN₂
  have he₁ := endQL_height J Q 0 hN₁
  have he₂ := endQL_height J Q 1 hN₂
  obtain ⟨gv₁, fv₁⟩ := geo_ptAns J Q hP.v₁
  obtain ⟨gv₀, fv₀⟩ := geo_ptAns J Q hP.v₀
  obtain ⟨gt₁, ft₁⟩ := geo_ptAns J Q hP.t₁
  obtain ⟨gt₀, ft₀⟩ := geo_ptAns J Q hP.t₀
  obtain ⟨gs₁, fs₁⟩ := geo_ptAns J Q hP.t'₁
  obtain ⟨gs₀, fs₀⟩ := geo_ptAns J Q hP.t'₀
  have gk : geoQ J Q 0 k₀ ∪ geoQ J Q 1 k₁ ⊆ capQ J ∧
      (∀ x ∈ capQ J, J.whole.FreeAt x.1 x.2 → x ∈ geoQ J Q 0 k₀ ∪ geoQ J Q 1 k₁) := by
    obtain ⟨hc1, hc2⟩ := hP.cap
    by_cases hx : SharedExtremum J
    · obtain ⟨hn1, hn2⟩ := hc1 hx
      by_cases hu : NearU J
      · obtain ⟨e0, h1⟩ := hn2 hu
        obtain ⟨g⟩ := geo_ptAns J Q h1
        subst e0
        refine ⟨fun x hx' => ?_, fun x hx' hf => ?_⟩
        · rcases hx' with ⟨q, hq, -⟩ | hx'
          all_goals grind [capQ]
        grind [capQ]
      · obtain ⟨h0, e1⟩ := hn1 hu
        obtain ⟨g⟩ := geo_ptAns J Q h0
        subst e1
        refine ⟨fun x hx' => ?_, fun x hx' hf => ?_⟩
        · rcases hx' with hx' | ⟨q, hq, -⟩
          all_goals grind [capQ]
        grind [capQ]
    · obtain ⟨e0, e1⟩ := hc2 hx
      subst e0 e1
      refine ⟨fun x hx' => ?_, fun x hx' _ => absurd hx'.1 hx⟩
      rcases hx' with ⟨q, hq, -⟩ | ⟨q, hq, -⟩ <;> grind
  have okk : (∀ q ∈ k₀, QueryOK J Q 0 q ∧ HeightOK J Q 0 q) ∧
      ∀ q ∈ k₁, QueryOK J Q 1 q ∧ HeightOK J Q 1 q := by
    obtain ⟨hc1⟩ := hP.cap
    by_cases hx : SharedExtremum J
    all_goals grind [PtAns]
  set Z := fuseZ J (N₁.F J.left.model Q) (N₂.F J.right.model Q) with hZ
  have ze₁ : endQ (N₁.F J.left.model Q) ⊆ Z := fun x h =>
    Or.inl (Or.inl (Or.inl (by rw [endQ_union]; grind)))
  have ze₂ : endQ (N₂.F J.right.model Q) ⊆ Z := fun x h =>
    Or.inl (Or.inl (Or.inl (by rw [endQ_union]; grind)))
  have zk : capQ J ⊆ Z := fun x h => Or.inr h
  have sing : ∀ {i : ℕ} {l : List (ℕ × ℕ × ℕ)} {y : Point × ℝ}, geoQ J Q i l ⊆ {y} → y ∈ Z →
      geoQ J Q i l ⊆ Z := by grind
  have mono : ∀ {i : ℕ} {A B : List (ℕ × ℕ × ℕ)}, (∀ q ∈ A, q ∈ B) →
      geoQ J Q i A ⊆ geoQ J Q i B := fun h x ⟨q, hq, hx⟩ => ⟨q, h q hq, hx⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [geoQ_append, geoQ_append, geoQ_append, geoQ_append, geoQ_append, geoQ_append,
      geoQ_append, geoQ_append, ge₁, ge₂]
    refine Set.union_subset (Set.union_subset ze₁ (Set.union_subset (Set.union_subset
      (Set.union_subset (Set.union_subset (sing gv₁ (Or.inl (Or.inl (Or.inr (Or.inl rfl))))) (sing gv₀ (Or.inl (Or.inl (Or.inr (Or.inr rfl)))))) (sing gt₁ (Or.inl (Or.inr (Or.inl (Or.inl rfl))))))
      (sing gt₀ (Or.inl (Or.inr (Or.inl (Or.inr rfl)))))) fun x hx => by grind)) (Set.union_subset ze₂ (Set.union_subset (Set.union_subset
      (sing gs₁ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))) (sing gs₀ (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))) fun x hx => by grind))
  · intro x hx hf
    have m₀ : ∀ {l : List (ℕ × ℕ × ℕ)}, (∀ q ∈ l, q ∈ endQL N₁.chords ++
        (v₁ ++ v₀ ++ t₁ ++ t₀ ++ k₀)) → x ∈ geoQ J Q 0 l →
        x ∈ geoQ J Q 0 (endQL N₁.chords ++ (v₁ ++ v₀ ++ t₁ ++ t₀ ++ k₀)) ∪
          geoQ J Q 1 (endQL N₂.chords ++ (t'₁ ++ t'₀ ++ k₁)) := fun h hx => Or.inl (mono h hx)
    have m₁ : ∀ {l : List (ℕ × ℕ × ℕ)}, (∀ q ∈ l, q ∈ endQL N₂.chords ++
        (t'₁ ++ t'₀ ++ k₁)) → x ∈ geoQ J Q 1 l →
        x ∈ geoQ J Q 0 (endQL N₁.chords ++ (v₁ ++ v₀ ++ t₁ ++ t₀ ++ k₀)) ∪
          geoQ J Q 1 (endQL N₂.chords ++ (t'₁ ++ t'₀ ++ k₁)) := fun h hx => Or.inr (mono h hx)
    obtain ((he | hv) | ht) | hk := hx
    · rw [endQ_union] at he
      rcases he with h | h
      · rw [← show geoQ J Q 0 (endQL N₁.chords) = endQ (N₁.F J.left.model Q) from ge₁] at h; exact m₀ ((by grind)) h
      · rw [← show geoQ J Q 1 (endQL N₂.chords) = endQ (N₂.F J.right.model Q) from ge₂] at h; exact m₁ ((by grind)) h
    · rcases hv with h | h <;> (try rw [Set.mem_singleton_iff] at h) <;> subst h
      · exact m₀ (fun q hq => by simp [hq]) (fv₁ hf)
      · exact m₀ (fun q hq => by simp [hq]) (fv₀ hf)
    · rcases ht with (h | h) | (h | h) <;> (try rw [Set.mem_singleton_iff] at h) <;> subst h
      · exact m₀ (fun q hq => by simp [hq]) (ft₁ hf)
      · exact m₀ (fun q hq => by simp [hq]) (ft₀ hf)
      · exact m₁ (fun q hq => by grind) (fs₁ hf)
      · exact m₁ (fun q hq => by simp [hq]) (fs₀ hf)
    · rcases gk.2 x hk hf with h' | h'
      · exact m₀ (fun q hq => by grind) h'
      · exact m₁ (fun q hq => by grind) h'
  · intro_q
    · grind
    · exact ok_ptAns J Q hP.v₁ q h
    · exact ok_ptAns J Q hP.v₀ q h
    · exact ok_ptAns J Q hP.t₁ q h
    · exact ok_ptAns J Q hP.t₀ q h
    grind
  · intro q hq
    simp only [List.mem_append] at hq
    rcases hq with h | ((h | h) | h)
    · grind
    · exact ok_ptAns J Q hP.t'₁ q h
    · exact ok_ptAns J Q hP.t'₀ q h
    grind
