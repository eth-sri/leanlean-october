module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvTasks3
public import Chazelle.Core.SweepEvCand3
public import Chazelle.Core.GranSize
public import Chazelle.Core.FactsArcs

/-!
# The sweep (WP-D), stage 3: the number of keys (Task C, mathematics)

The offsets of the cut keys of `F₂⁺` and of the possible window ends are at most
`4 K₂ + 2 K₁ + 9`:

* `attach_keys`: an admissible chord is attached at at most two keys (its two ends,
  `WalkAx.attach_endpoint`, each attached once, `WalkAx.attach_unique`), so a finite admissible
  family has at most `2 |F|` cut keys (`cut_keys_ncard`);
* `F₂plus_ncard_le`: `|F₂⁺| ≤ 2 K₂ + 4` (`ncard_fusion_le`, two top chords);
* `win_uniq`: a cut key of `N₁` gives at most one window offset `Lst + ψ d + t` with `MValid d t`
  and `0 ≤ t ≤ 1` (the two readings `(d, 1)`, `(d + 1, 0)` of a vertex key give the same offset;
  the wrap `d + 1 ≡ 0` is excluded since the point at `b₁` is the shared vertex);
* **`countTask : CountTask`**.
-/

namespace Chazelle.Core.SweepEv

open Set WalkEmbed Sweep

@[expose] public section

/-! ## Counting through a relation with unique preimages -/

variable {M : Model} {F S₂ : Set (Set Point)} {b d n e d' : ℕ}

/-- If every element of `A` is related to some element of a finite set `B` and every element of
`B` is related to at most one element of `A`, then `A` is finite with `|A| ≤ |B|`. -/
theorem finite_ncard_le_of_rel {α β : Type*} {A : Set α} {B : Set β} (hB : B.Finite)
    (R : α → β → Prop) (hcov : ∀ a ∈ A, ∃ b ∈ B, R a b)
    (huniq : ∀ a a' b, R a b → R a' b → a = a') : A.Finite ∧ A.ncard ≤ B.ncard := by
  classical
  rcases A.eq_empty_or_nonempty with hA | ⟨a₀, ha₀⟩
  · rw [hA]; exact ⟨finite_empty, by simp⟩
  obtain ⟨b₀, -⟩ := hcov a₀ ha₀
  have : Nonempty β := ⟨b₀⟩
  choose! f hfB hfR using hcov
  have hinj : InjOn f A := fun a ha a' ha' h =>
    by grind
  refine ⟨Finite.of_finite_image (hB.subset ?_) hinj, ncard_le_ncard_of_injOn f hfB hinj hB⟩
  grind

/-! ## Cut keys -/

section
variable (hM : WalkAx M)
include hM

/-- **An admissible chord is attached at at most two keys.** -/
theorem attach_keys {c : Set Point} (hc : c ∈ M.Adm) :
    ∃ x y, ∀ p t, M.W.SideAttach c p t → p + t = x ∨ p + t = y := by
  obtain ⟨a, b, -, rfl, -, hopen, ⟨⟨pa, ta, hAa, hpa⟩, -⟩, ⟨⟨pb, tb, hAb, hpb⟩, -⟩⟩ :=
    hM.ends _ hc
  refine ⟨pa + ta, pb + tb, fun p t hA => ?_⟩
  rcases hM.attach_endpoint hopen hA with h | h
  · obtain ⟨rfl, rfl⟩ := hM.attach_unique hc hA hAa (h.trans hpa.symm)
    grind
  · obtain ⟨rfl, rfl⟩ := hM.attach_unique hc hA hAb (h.trans hpb.symm)
    grind

/-- **The cut keys of a finite admissible family** are finitely many, at most twice its size. -/
theorem cut_keys_ncard (hF : F ⊆ M.Adm)
    (hfin : F.Finite) :
    {x : ℝ | M.IsCut F x}.Finite ∧ {x : ℝ | M.IsCut F x}.ncard ≤ 2 * F.ncard := by
  classical
  choose! fx fy hxy using fun c (hc : c ∈ F) => attach_keys hM (hF hc)
  have hsub : {x : ℝ | M.IsCut F x} ⊆ fx '' F ∪ fy '' F := by
    grind [Model.IsCut]
  refine ⟨((hfin.image _).union (hfin.image _)).subset hsub, ?_⟩
  calc {x : ℝ | M.IsCut F x}.ncard ≤ (fx '' F ∪ fy '' F).ncard := ncard_le_ncard hsub ((hfin.image _).union (hfin.image _))
    _ ≤ (fx '' F).ncard + (fy '' F).ncard := ncard_union_le _ _
    _ ≤ F.ncard + F.ncard := Nat.add_le_add (ncard_image_le hfin) (ncard_image_le hfin)
    _ = 2 * F.ncard := by ring

end

/-! ## The size of `F₂⁺` -/

section
variable (J : Merge.Junction)

/-- There are at most two top chords at the top of `C₂`. -/
theorem topChords₂_ncard_le : (topChords₂ J).ncard ≤ 2 := by
  calc (topChords₂ J).ncard
      ≤ ((J.whole.chordSet (J.m₁ + J.right.topIdx)) '' ({1, -1} : Set ℝ)).ncard :=
        ncard_le_ncard (by grind [topChords₂]) ((toFinite _).image _)
    _ ≤ ({1, -1} : Set ℝ).ncard := ncard_image_le (toFinite _)
    _ = 2 := auto ncard_pair

/-- **`|F₂⁺| ≤ 2 |S₂| + 4`.** -/
theorem F₂plus_ncard_le (hS₂f : S₂.Finite) :
    (J.F₂plus S₂).ncard ≤ 2 * S₂.ncard + 4 := by
  have h1 := J.ncard_fusion_le finite_empty hS₂f
  rw [ncard_empty, zero_add] at h1
  have h2 := topChords₂_ncard_le J
  calc (J.F₂plus S₂).ncard ≤ (J.fusion ∅ S₂).ncard + (topChords₂ J).ncard := ncard_union_le _ _
    _ ≤ 2 * S₂.ncard + 4 := by omega

/-- **The offsets of the cut keys of `F₂⁺`**: finitely many, at most `4 |S₂| + 8`. -/
theorem cutOffs_ncard (hP : J.P.Simple)
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) :
    (cutOffs J S₂).Finite ∧ (cutOffs J S₂).ncard ≤ 4 * S₂.ncard + 8 := by
  obtain ⟨hfin, hle⟩ := cut_keys_ncard (FactsChain.walkAx J.whole hP) (F₂plus_subset J hS₂) (F₂plus_finite J hS₂f)
  have hsub : cutOffs J S₂ ⊆ J.oW '' {x : ℝ | J.whole.model.IsCut (J.F₂plus S₂) x} := by
    grind [cutOffs]
  refine ⟨(hfin.image _).subset hsub, ?_⟩
  have := F₂plus_ncard_le J hS₂f
  calc (cutOffs J S₂).ncard
      ≤ (J.oW '' {x : ℝ | J.whole.model.IsCut (J.F₂plus S₂) x}).ncard :=
        ncard_le_ncard hsub (hfin.image _)
    _ ≤ {x : ℝ | J.whole.model.IsCut (J.F₂plus S₂) x}.ncard := ncard_image_le hfin
    _ ≤ 4 * S₂.ncard + 8 := by omega

/-! ## The window offsets -/

/-- The point of the walk of `C₁` at `b₁` is the shared vertex. -/
theorem b₁_pt :
    J.left.model.W.sidePt ((b₁ J + 0) % J.left.model.W.n) 0 = J.shared := by
  rw [add_zero, Nat.mod_eq_of_lt (b₁_lt)]
  unfold b₁
  split_ifs with h
  · rw [(sidePt_top_copies J.left).2]
    exact left_top_eq J (caseB_facts J h).1
  · rw [Chazelle.Chain.sidePt_zero, vtx_tpos' J.left (k := J.m₁) (le_refl _)]
    rfl

end

/-- The predecessor of a nonzero residue. -/
theorem pred_mod' (hb : b < n) (hd : d < n) (h1 : 1 ≤ d)
    (he : (b + d) % n = e) (he0 : e ≠ 0) : (b + (d - 1)) % n + 1 = e := by
  by_cases h : b + d < n
  · rw [Nat.mod_eq_of_lt h] at he
    rw [auto Nat.mod_eq_of_lt]; omega
  · rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt] at he
    rw_auto_2

section
variable (J : Merge.Junction) (hP : J.P.Simple)
include hP

/-- The two readings `(d, 1)` and `(d + 1, 0)` of a vertex key give the same offset. -/
theorem win_uniq_step
    (hv : MValid J d 1) (hv' : MValid J d' 0)
    (hk : (b₁ J + d') % J.left.model.W.n = (b₁ J + d) % J.left.model.W.n + 1) :
    ψ J d + 1 = ψ J d' := by
  have hE := E₁_le hP
  have hd' : d' < J.left.model.W.n := lt_of_lt_of_le hv'.1 hE
  have hpm := auto pred_mod' (b₁_lt (J := J)) hd' (by
      rcases Nat.eq_zero_or_pos d' with h0 | h0
      all_goals grind [b₁_pt, MValid])
  have hdd : d = d' - 1 := auto add_mod_inj (g := b₁ J) (lt_of_lt_of_le hv.1 hE)
  grind [ψ, MValid]

/-- **A cut key of `N₁` gives at most one window offset.** -/
theorem win_uniq {t t' : ℝ}
    (hv : MValid J d t) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv' : MValid J d' t') (ht0' : 0 ≤ t')
    (ht1' : t' ≤ 1)
    (hx : (((b₁ J + d) % J.left.model.W.n : ℕ)) + t =
      (((b₁ J + d') % J.left.model.W.n : ℕ)) + t') :
    (ψ J d) + t = ψ J d' + t' := by
  set n₁ := J.left.model.W.n with hn₁
  have hE := E₁_le hP
  set k := (b₁ J + d) % n₁ with hkdef
  set k' := (b₁ J + d') % n₁ with hk'def
  have hlo' : k < k' + 2 := by exact_mod_cast (show (k : ℝ) < k' + 2 by linarith)
  have hhi' : k' < k + 2 := by exact_mod_cast (show (k' : ℝ) < k + 2 by linarith)
  rcases (show k = k' ∨ k' = k + 1 ∨ k = k' + 1 by omega) with h | h | h
  · have hdd := add_mod_inj (lt_of_lt_of_le hv.1 hE) (lt_of_lt_of_le hv'.1 hE) h
    grind
  · have e : (k' : ℝ) = k + 1 := by exact_mod_cast h
    have ht : t = 1 := by linarith
    have ht' : t' = 0 := by linarith
    subst ht ht'
    have e2 : ((ψ J d + 1 : ℕ) : ℝ) = ψ J d' := by rw [auto win_uniq_step J]
    grind
  · have e : (k : ℝ) = k' + 1 := by exact_mod_cast h
    have ht' : t' = 1 := by linarith
    have ht : t = 0 := by linarith
    subst ht ht'
    have e2 : ((ψ J d' + 1 : ℕ) : ℝ) = ψ J d := by rw [auto win_uniq_step J]
    grind

end

/-- **The window offsets**: finitely many, at most `2 K₁ + 1`. -/
theorem winOffs_ncard (P : Polygon) (J : Merge.Junction) (hP : J.P.Simple) (N₁ : NF)
    (hN₁ : J.left.model.IsNF P.sheared N₁) :
    (winOffs P J N₁).Finite ∧ (winOffs P J N₁).ncard ≤ 2 * N₁.nChords + 1 := by
  obtain ⟨hfin, hle⟩ := cut_keys_ncard (FactsChain.walkAx J.left hP) hN₁.1.2.1 hN₁.1.1
  rw [Gran.ncard_F hN₁] at hle
  obtain ⟨hf2, hl2⟩ := auto finite_ncard_le_of_rel hfin
    (A := {o | ∃ (d : ℕ) (t : ℝ), MValid J d t ∧ 0 ≤ t ∧ t ≤ 1 ∧
      J.left.model.IsCut (N₁.F J.left.model P.sheared)
        (((b₁ J + d) % J.left.model.W.n : ℕ) + t) ∧ o = (Lst J) + ψ J d + t})
    (fun o x => ∃ (d : ℕ) (t : ℝ), MValid J d t ∧ 0 ≤ t ∧ t ≤ 1 ∧
      x = (((b₁ J + d) % J.left.model.W.n : ℕ)) + t ∧ o = (Lst J) + ψ J d + t)
    _
    (by grind [win_uniq])
  refine ⟨(finite_singleton _).union hf2, ?_⟩
  calc (winOffs P J N₁).ncard ≤ ({(Lst J : ℝ) + lL1 J} : Set ℝ).ncard + _ := ncard_union_le _ _
    _ ≤ 2 * N₁.nChords + 1 := by rw [ncard_singleton]; omega

/-- **Task C (mathematics): the number of keys.** -/
theorem countTask : CountTask := by
  intro P J N₁ N₂ hP hN₁ hN₂
  obtain ⟨hc, hcl⟩ := cutOffs_ncard J hP hN₂.1.2.1 hN₂.1.1
  rw [Gran.ncard_F hN₂] at hcl
  obtain ⟨hw, hwl⟩ := winOffs_ncard P J hP N₁ hN₁
  refine ⟨hc.union hw, ?_⟩
  have := ncard_union_le (cutOffs J (N₂.F J.right.model P.sheared)) (winOffs P J N₁)
  omega
