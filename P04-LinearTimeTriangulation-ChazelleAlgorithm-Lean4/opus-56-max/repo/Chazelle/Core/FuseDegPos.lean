module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseDegGen

/-!
# The degree of the revised fusion, part 2: keys, offsets and faced regions (general models)

* `sideInArc_compl`, `off_same_side`, `off_sep`: cyclic intervals of keys read through offsets
  from a base key.
* `ncard_biUnion_le_mul`, `ncard_attKeys_le`: counting keys of attachments.
* `arc_start_of_faced`, `arc_end_of_faced`, `arc_end_of_faced_zero`, `faced_before_zero`: a region
  faced just after (before) a cut position has an arc starting (ending) there.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft TouchesIn)
open Chazelle.Geometry (lerp)
open WalkEmbed

namespace FuseDeg

variable {a b x n g A B y l t : ℝ} {k p d : ℕ} {c V U R : Set Point} {F : Set (Set Point)}

variable {M : Model}

/-! ## Cyclic intervals and offsets -/

/-- Away from its ends, a key is in exactly one of the two cyclic intervals between them. -/
theorem sideInArc_compl (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    sideInArc a b x ↔ ¬ sideInArc b a x := by
  grind [sideInArc]

section
variable (hg : 0 ≤ g) (hgn : g < n) (hA : 0 ≤ A) (hAn : A < n) (hB : 0 ≤ B) (hBn : B < n)
  (hx : 0 ≤ x) (hxn : x < n) (hy : 0 ≤ y) (hyn : y < n)
include hg hgn hA hAn hB hBn hx hxn hy hyn

/-- **Two keys with no end of `(A, B)` between them are on the same side.** -/
theorem off_same_side
    (hAB : A ≠ B) (hxy : off n g x ≤ off n g y)
    (hA' : off n g A < off n g x ∨ off n g y < off n g A)
    (hB' : off n g B < off n g x ∨ off n g y < off n g B) :
    sideInArc A B x ↔ sideInArc A B y := by
  grind [sideInArc, off]

/-- **Two keys with both ends of `(A, B)` between them are on the same side.** -/
theorem off_same_side_in
    (hAB : A ≠ B) (hA' : off n g x < off n g A ∧ off n g A < off n g y)
    (hB' : off n g x < off n g B ∧ off n g B < off n g y) :
    sideInArc A B x ↔ sideInArc A B y := by
  grind [sideInArc, off]

/-- **A chord with one end between two keys and the other outside separates them.** -/
theorem off_sep
    (hA' : off n g x < off n g A ∧ off n g A < off n g y)
    (hB' : off n g B < off n g x ∨ off n g y < off n g B) :
    sideInArc A B x ↔ ¬ sideInArc A B y := by
  grind [sideInArc, off]

end

/-! ## Counting keys -/

/-- A finite union of sets of at most `k` elements has at most `k` times as many elements as
there are sets. -/
theorem ncard_biUnion_le_mul {ι α : Type*} {T : Set ι} (hT : T.Finite) (s : ι → Set α)
    (hs : ∀ i ∈ T, (s i).ncard ≤ k) : (⋃ i ∈ T, s i).ncard ≤ k * T.ncard := by
  classical
  rw [show (⋃ i ∈ T, s i) = ⋃ i ∈ hT.toFinset, s i by
      ext x; simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, exists_prop], Set.ncard_eq_toFinset_card T hT]
  refine (Chazelle.Chain.ncard_biUnion_finset_le _ _).trans ?_
  calc ∑ i ∈ hT.toFinset, (s i).ncard ≤ ∑ _i ∈ hT.toFinset, k :=
        Finset.sum_le_sum fun i hi => hs i (hT.mem_toFinset.1 hi)
    _ = k * hT.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The keys at which a set is attached. -/
def attKeys (M : Model) (c : Set Point) : Set ℝ :=
  {x | ∃ p t, M.W.SideAttach c p t ∧ x = p + t}

section
variable (hM : WalkAx M)
include hM

/-- **An admissible chord is attached at at most two keys** (one at each endpoint). -/
theorem ncard_attKeys_le (hc : c ∈ M.Adm) :
    (attKeys M c).ncard ≤ 2 := by
  classical
  obtain ⟨a, b, -, hce, -, hop, -⟩ := hM.ends c hc
  let f : ℝ → Point := fun x => M.W.sidePt ⌊x⌋₊ (x - ⌊x⌋₊)
  have hkey : ∀ (p : ℕ) t, 0 ≤ t → t < 1 → f (p + t) = M.W.sidePt p t := by
    intro p t ht ht1
    have hfl : ⌊p + t⌋₊ = p := by
      rw [Nat.floor_eq_iff (by positivity)]; grind
    grind
  calc (attKeys M c).ncard ≤ ({a, b} : Set Point).ncard :=
        Set.ncard_le_ncard_of_injOn f (by
      rintro x ⟨p, t, hA, rfl⟩
      rw [hkey p t hA.2.1 hA.2.2.1]
      have hq := hA.2.2.2.1
      rw [hce] at hq
      obtain ⟨s⟩ := Geometry.mem_segment_iff_lerp.1 hq
      have hnD := hM.trace p hA.1 t hA.2.1 hA.2.2.1.le
      grind) (by
      rintro x ⟨p, t, hA, rfl⟩ y ⟨p', t', hA', rfl⟩ hxy
      rw [hkey p t hA.2.1 hA.2.2.1, hkey p' t' hA'.2.1 hA'.2.2.1] at hxy
      obtain ⟨rfl, rfl⟩ := hM.attach_unique hc hA hA' hxy
      rfl)
    _ ≤ 2 := (Set.ncard_insert_le a {b}).trans (by rw [Set.ncard_singleton])

/-- The keys at which the chords of a finite admissible set `T` are attached: at most `2 |T|`. -/
theorem ncard_attKeys_union_le {T : Set (Set Point)} (hT : T ⊆ M.Adm)
    (hfin : T.Finite) : (⋃ c ∈ T, attKeys M c).ncard ≤ 2 * T.ncard :=
  ncard_biUnion_le_mul hfin _ fun _c hc => ncard_attKeys_le hM (hT hc)

end

/-! ## Arcs at cut positions -/

/-- The positions just before a walk vertex face the region of an arc ending there. -/
theorem faced_before_zero
    (hp : p < M.W.n) (harcV : M.IsArc F V l (p + 0)) (hVne : l ≠ p + 0) :
    ∀ᶠ s in 𝓝[>] 0, M.Faces ((p + M.W.n - 1) % M.W.n) (1 - s) V := by
  rcases Nat.eq_zero_or_pos p with h0 | h0
  · have_hl0
    have hs1 : s < 1 := by grind
    rw_h0
  · filter_upwards_eventually_before_e
    grind

section
variable (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite)
include hM hF hfin

/-- **A region faced just after a cut position has an arc starting there.** -/
theorem arc_start_of_faced
    (hc : c ∈ F) (hA : M.W.SideAttach c p t)
 (hU : U ∈ M.regions F) (hf : ∀ᶠ s in 𝓝[>] 0, M.Faces p (t + s) U) :
    ∃ r, M.IsArc F U (p + t) r := by
  obtain ⟨U₀, -, -, r, hU₀, -, -, harc, -⟩ := auto hM.attach_face
  obtain ⟨s, h1, h2⟩ := ((faced_after hA.1 hA.2.1 hA.2.2.1 harc (WalkAx.arc_cuts ⟨c, hc⟩ harc).2.2).and hf).exists
  exact ⟨r, (WalkAx.faces_unique hU₀ hU h1 h2) ▸ harc⟩

/-- **A region faced just before a cut position inside a walk edge has an arc ending there.** -/
theorem arc_end_of_faced
    (hc : c ∈ F) (hA : M.W.SideAttach c p t)
    (ht : 0 < t) (hU : U ∈ M.regions F)
    (hf : ∀ᶠ s in 𝓝[>] 0, M.Faces p (t - s) U) : ∃ l, M.IsArc F U l (p + t) := by
  obtain ⟨-, V₀, l, -, -, hV₀, -, -, harc, -⟩ := auto hM.attach_face
  obtain ⟨s, h1, h2⟩ := ((faced_before hA.1 ht hA.2.2.1 harc (WalkAx.arc_cuts ⟨c, hc⟩ harc).2.2).and hf).exists
  exact ⟨l, (WalkAx.faces_unique hV₀ hU h1 h2) ▸ harc⟩

/-- **A region faced just before a cut walk vertex has an arc ending there.** -/
theorem arc_end_of_faced_zero
    (hc : c ∈ F) (hA : M.W.SideAttach c p 0)
 (hU : U ∈ M.regions F)
    (hf : ∀ᶠ s in 𝓝[>] 0, M.Faces ((p + M.W.n - 1) % M.W.n) (1 - s) U) :
    ∃ l, M.IsArc F U l (p + 0) := by
  obtain ⟨-, V₀, l, -, -, hV₀, -, -, harc, -⟩ := auto hM.attach_face
  obtain ⟨s, h1, h2⟩ := ((faced_before_zero hA.1 harc (WalkAx.arc_cuts ⟨c, hc⟩ harc).2.2).and hf).exists
  exact ⟨l, (WalkAx.faces_unique hV₀ hU h1 h2) ▸ harc⟩


/-! ## Non-cut keys near a key -/

/-- The keys just after a key are not cuts. -/
theorem eventually_not_cut_after
    (x : ℝ) : ∀ᶠ s in 𝓝[>] 0, ¬ M.IsCut F (x + s) := by
  filter_upwards_eventually_all_fini

/-- The keys just before a key are not cuts. -/
theorem eventually_not_cut_before
    (x : ℝ) : ∀ᶠ s in 𝓝[>] 0, ¬ M.IsCut F (x - s) := by
  filter_upwards_eventually_all_fini_2


/-- **Faced positions next to an adjacency**: if a region has an arc starting (ending) at the
position of offset `d + t` from the walk vertex `g`, then non-cut positions faced by it exist at
offsets just above (below) `d + t`. -/
theorem adj_near
    (hne : F.Nonempty) {g : ℕ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hdt : 0 < d + t) (hadj : Adj M F R ((g + d) % M.W.n) t) :
    (∀ b, d + t < b → ∃ d₁ t₁, d₁ ≤ d ∧ t₁ ∈ Ioo 0 1 ∧
      d + t < d₁ + t₁ ∧ d₁ + t₁ < b ∧
      ¬ M.IsCut F (((g + d₁) % M.W.n : ℕ) + t₁) ∧ M.Faces ((g + d₁) % M.W.n) t₁ R) ∨
    (∀ a, a < d + t → ∃ d₁ t₁, d₁ ≤ d ∧ t₁ ∈ Ioo 0 1 ∧
      a < d₁ + t₁ ∧ d₁ + t₁ < d + t ∧
      ¬ M.IsCut F (((g + d₁) % M.W.n : ℕ) + t₁) ∧ M.Faces ((g + d₁) % M.W.n) t₁ R) := by
  have hn : 0 < M.W.n := by
    rcases hadj with ⟨r, h⟩ | ⟨l, h⟩
    · have := h.2.1; exact_mod_cast (h.1.trans_lt this)
    · have := h.2.2.2.1; exact_mod_cast (h.2.2.1.trans_lt this)
  set p := (g + d) % M.W.n with hp
  rcases hadj with ⟨r, harc⟩ | ⟨l, harc⟩
  · left
    intro b hb
    have h1 := faced_after (Nat.mod_lt _ hn) ht0 ht1 harc (WalkAx.arc_cuts hne harc).2.2
    obtain ⟨s, ⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩ := (((h1.and (eventually_not_cut_after hM hF hfin
      ((p : ℝ) + t))).and self_mem_nhdsWithin).and (Ioo_mem_nhdsGT (show (0 : ℝ) <
        min (1 - t) (b - (d + t)) from lt_min (by linarith) (by linarith)))).exists
    have hs0 : (0 : ℝ) < s := hs3
    have hs5 : s < 1 - t := hs4.2.trans_le (min_le_left _ _)
    have hs6 : s < b - (d + t) := hs4.2.trans_le (min_le_right _ _)
    refine ⟨d, t + s, le_rfl, ⟨by linarith, by linarith⟩, by linarith, by linarith, ?_, hs1⟩
    rw [← add_assoc]; exact hs2
  · right
    intro a ha
    rcases ht0.lt_or_eq with ht0' | ht0'
    · have h1 := faced_before (Nat.mod_lt _ hn) ht0' ht1 harc (WalkAx.arc_cuts hne harc).2.2
      obtain ⟨s, ⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩ := (((h1.and (eventually_not_cut_before hM hF hfin
        ((p : ℝ) + t))).and self_mem_nhdsWithin).and (Ioo_mem_nhdsGT (show (0 : ℝ) <
          min t ((d + t) - a) from lt_min ht0' (by linarith)))).exists
      have hs0 : (0 : ℝ) < s := hs3
      have hs5 : s < t := hs4.2.trans_le (min_le_left _ _)
      have hs6 : s < (d + t) - a := hs4.2.trans_le (min_le_right _ _)
      refine ⟨d, t - s, le_rfl, ⟨by linarith, by linarith⟩, by linarith, by linarith, ?_, hs1⟩
      rw [show (p : ℝ) + (t - s) = p + t - s by ring]; exact hs2
    · subst_ht0
      have hpm : (p + M.W.n - 1) % M.W.n = (g + (d - 1)) % M.W.n := mod_pred_mod hn g hd1
      rw [hpm] at h1
      obtain ⟨s, ⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩ := (((h1.and (eventually_not_cut_before hM hF hfin
        ((((g + (d - 1)) % M.W.n : ℕ) : ℝ) + 1))).and self_mem_nhdsWithin).and
        (Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 ((d + 0) - a) from
          lt_min one_pos (by linarith)))).exists
      have hs0 : (0 : ℝ) < s := hs3
      have hs5 : s < 1 := hs4.2.trans_le (min_le_left _ _)
      have hs6 : s < (d + 0) - a := hs4.2.trans_le (min_le_right _ _)
      have hc : ((d - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub hd1]; simp
      refine ⟨d - 1, 1 - s, by omega, ⟨by linarith, by linarith⟩, by rw [hc]; linarith,
        by rw [hc]; linarith, ?_, hs1⟩
      rw [show (((g + (d - 1)) % M.W.n : ℕ) : ℝ) + (1 - s) =
        (((g + (d - 1)) % M.W.n : ℕ) : ℝ) + 1 - s by ring]
      exact hs2


/-- The exit chords of `R` attached at an offset in `(0, L)` from `g` next to which `R` is faced,
and whose other attachment is outside the stretch (the *crossing* chords of a piece). -/
def CrossX (M : Model) (F : Set (Set Point)) (R : Set Point) (g L : ℕ) : Set (Set Point) :=
  {f | f ∈ exits M F R ∧ ∃ d t, d < L ∧ 0 ≤ t ∧ t < 1 ∧ 0 < (d : ℝ) + t ∧
    M.W.SideAttach f ((g + d) % M.W.n) t ∧ Adj M F R ((g + d) % M.W.n) t ∧
    ∃ pb tb, M.W.SideAttach f pb tb ∧
      M.W.sidePt pb tb ≠ M.W.sidePt ((g + d) % M.W.n) t ∧
      (off M.W.n g (pb + tb) = 0 ∨ L ≤ off M.W.n g (pb + tb))}

/-- The chords attached at the position of offset `o` from `g` (with vertex offset `< L`): at most
two. -/
theorem ncard_at_off_le
    (g L : ℕ) (o : ℝ) :
    {f | f ∈ F ∧ ∃ d t, d < L ∧ 0 ≤ t ∧ t < 1 ∧ o = d + t ∧
      M.W.SideAttach f ((g + d) % M.W.n) t}.ncard ≤ 2 := by
  by_cases h : ∃ (d : ℕ) (t : ℝ), 0 ≤ t ∧ t < 1 ∧ o = d + t
  · obtain ⟨d₀, t₀, ht₀, ht₀1, ho⟩ := h
    refine le_trans (Set.ncard_le_ncard ?_ (auto hfin.subset))
      (ncard_at_le hM hF hfin ((g + d₀) % M.W.n) t₀)
    rintro f ⟨hf, d, t, -, ht, ht1, ho', hA⟩
    obtain ⟨rfl, rfl⟩ := Chazelle.Chain.sideKey_inj ht ht1 ht₀ ht₀1 (ho'.symm.trans ho)
    grind
  · rw [show {f | f ∈ F ∧ ∃ d t, d < L ∧ 0 ≤ t ∧ t < 1 ∧ o = d + t ∧
        M.W.SideAttach f ((g + d) % M.W.n) t} = ∅ by
        grind, Set.ncard_empty]; omega

/-- **At most four crossing chords per piece**: the positions of crossing chords next to which
`R` is faced are at most two (the first and the last of `R`'s positions in the stretch), by the
separation of the walk by a chord. -/
theorem crossX_ncard_le
    {g L : ℕ} (hg : g < M.W.n) (hLn : L < M.W.n) (hR : R ∈ M.regions F) :
    (CrossX M F R g L).ncard ≤ 4 := by
  set n := M.W.n with hn_def
  have hn : 0 < n := by omega
  set O := {o | ∃ f ∈ exits M F R, ∃ (d : ℕ) (t : ℝ), d < L ∧ 0 ≤ t ∧ t < 1 ∧
    0 < d + t ∧ M.W.SideAttach f ((g + d) % n) t ∧ Adj M F R ((g + d) % n) t ∧
    (∃ (pb : ℕ) (tb : ℝ), M.W.SideAttach f pb tb ∧
      M.W.sidePt pb tb ≠ M.W.sidePt ((g + d) % n) t ∧
      (off n g (pb + tb) = 0 ∨ L ≤ off n g (pb + tb))) ∧ o = d + t} with hO
  have hkey : ∀ {p : ℕ}, p < n → ∀ {t : ℝ}, 0 ≤ t → t < 1 →
      0 ≤ p + t ∧ p + t < n := by
    intro p hp t ht ht1
    have : (p : ℝ) + 1 ≤ n := by exact_mod_cast hp
    grind
  have_hLR
  -- no three positions
  have hO2 := ncard_le_two_of_no_three (show ∀ x ∈ O, ∀ y ∈ O, ∀ z ∈ O, x < y → y < z → False by
      rintro _ ⟨f₁, hf₁, d₁, t₁, hd₁, ht₁, ht₁1, hdt₁, hA₁, hadj₁, -, rfl⟩
        _ ⟨f₂, hf₂, d₂, t₂, hd₂, ht₂, ht₂1, hdt₂, hA₂, hadj₂, ⟨pb, tb, hB, hBne, hBo⟩, rfl⟩
        _ ⟨f₃, hf₃, d₃, t₃, hd₃, ht₃, ht₃1, hdt₃, hA₃, hadj₃, -, rfl⟩ h12 h23
      have hsep : ∀ {dx dy : ℕ} {tx ty : ℝ}, dx < n → dy < n → tx ∈ Ioo (0 : ℝ) 1 →
          ty ∈ Ioo (0 : ℝ) 1 → 0 < (dx : ℝ) + tx → (dx : ℝ) + tx < d₂ + t₂ →
          (d₂ : ℝ) + t₂ < dy + ty → (dy : ℝ) + ty < L →
          ¬ M.IsCut F (((g + dx) % n : ℕ) + tx) → M.Faces ((g + dx) % n) tx R →
          ¬ M.IsCut F (((g + dy) % n : ℕ) + ty) → M.Faces ((g + dy) % n) ty R → False := by
        intro dx dy tx ty hdx hdy htx hty h0 h1 h2 h3 hcx hfx hcy hfy
        have hox := off_key hg hdx htx.1.le htx.2
        have hoy := off_key hg hdy hty.1.le hty.2
        have hoA : off n g (((g + d₂) % n : ℕ) + t₂) = d₂ + t₂ :=
          auto off_key
        have hKx := hkey (Nat.mod_lt (g + dx) hn) htx.1.le htx.2
        have hKy := hkey (Nat.mod_lt (g + dy) hn) hty.1.le hty.2
        have hKA := hkey (Nat.mod_lt (g + d₂) hn) ht₂ ht₂1
        have hKB := hkey hB.1 hB.2.1 hB.2.2.1
        exact ((hM.eq_iff_not_separates hF hfin hR hR (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) htx hty
          hcx hcy hfx hfy).1 rfl) f₂ hf₂.1 (by
            refine ⟨(g + d₂) % n, pb, t₂, tb, hA₂, hB, Ne.symm hBne, ?_⟩
            refine off_sep (Nat.cast_nonneg g) (by exact_mod_cast hg) hKA.1 hKA.2 hKB.1 hKB.2 hKx.1 hKx.2 hKy.1 hKy.2
              (by grind) ?_
            grind)
      -- a faced position of `R` near the first position, below the second
      obtain ⟨dx, tx, hdx, htx, hx0, hx1, hcx, hfx⟩ : ∃ (dx : ℕ) (tx : ℝ), dx ≤ d₁ ∧
          tx ∈ Ioo 0 1 ∧ 0 < dx + tx ∧ dx + tx < d₂ + t₂ ∧
          ¬ M.IsCut F (((g + dx) % n : ℕ) + tx) ∧ M.Faces ((g + dx) % n) tx R := by
        rcases adj_near hM hF hfin ⟨f₁, hf₁.1⟩ ht₁ ht₁1 hdt₁ hadj₁ with h | h
        · obtain ⟨dx, tx, hdx, htx, h1, h2, h3, h4⟩ := h _ h12
          grind
        · obtain ⟨dx, tx, hdx, htx, h1, h2, h3, h4⟩ := h 0 hdt₁
          grind
      -- a faced position of `R` near the third position, above the second
      obtain ⟨dz, tz, hdz, htz, hz0, hz1, hcz, hfz⟩ : ∃ (dz : ℕ) (tz : ℝ), dz ≤ d₃ ∧
          tz ∈ Ioo 0 1 ∧ d₂ + t₂ < dz + tz ∧ dz + tz < L ∧
          ¬ M.IsCut F (((g + dz) % n : ℕ) + tz) ∧ M.Faces ((g + dz) % n) tz R := by
        rcases auto adj_near hM hF hfin ⟨f₁, hf₁.1⟩ with h | h
        · obtain ⟨dz, tz, hdz, htz, h1, h2, h3, h4⟩ := h _ (hLR hd₃ ht₃1)
          exact ⟨dz, tz, hdz, htz, by linarith, h2, h3, h4⟩
        · obtain ⟨dz, tz, hdz, htz, h1, h2, h3, h4⟩ := h _ h23
          exact ⟨dz, tz, hdz, htz, h1, by grind, h3, h4⟩
      grind)
  calc (CrossX M F R g L).ncard
      ≤ (⋃ o ∈ O, {f | f ∈ F ∧ ∃ d t, d < L ∧ 0 ≤ t ∧ t < 1 ∧ o = d + t ∧
          M.W.SideAttach f ((g + d) % M.W.n) t}).ncard :=
        Set.ncard_le_ncard (by
      rintro f ⟨hf, d, t, hd, ht, ht1, hdt, hA, hadj, hX⟩
      simp only [Set.mem_iUnion]
      exact ⟨d + t, ⟨f, hf, d, t, hd, ht, ht1, hdt, hA, hadj, hX, rfl⟩,
        hf.1, d, t, hd, ht, ht1, rfl, hA⟩) (hfin.subset (by
          intro f hf; simp only [Set.mem_iUnion] at hf; obtain ⟨o, -, hf, -⟩ := hf; omega))
    _ ≤ 2 * O.ncard := ncard_biUnion_le_mul (by
      refine ((hM.finite_cuts hF hfin).image (off n g)).subset ?_
      rintro _ ⟨f, hf, d, t, hd, ht, ht1, -, hA, -, -, rfl⟩
      exact ⟨_, ⟨f, hf.1, _, _, hA, rfl⟩, auto off_key⟩) _ fun o _ => ncard_at_off_le hM hF hfin g L o
    _ ≤ 4 := by omega
