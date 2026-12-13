module

public import GradedNear.Defs
public import GradedNear.Threshold

/-!
# The leaf linear programs

## Binning a near row (paper §§8.6, 10)

A near row of a leaf LP relaxes the threshold form (T) of the configuration's entries. Each
entry is assigned to a column (bin) of the leaf, to a fixed family term of the row, or to
nothing. The assignment must be conservative:

* the bin's feature is at most the entry's feature, or at most `0` (such a bin contributes
  nothing at `τ ≥ 0`);
* the bin's diagonal is at least the entry's diagonal;
* the row's radius is at least the configuration's radius;
* each family term has at least its count of entries.

Then (T) at a threshold `τ` implies row `k` of the leaf LP at `τ`, for column values shared by
all rows that do not exceed the bin counts on the columns with a positive feature in row `k`.
`near_row_of_bins` states this in the exact form of `GradedNear.Cert.Feasible`.
-/

public section
noncomputable section

namespace GradedNear.Cert

open Finset

lemma Sp : 0 < S := by norm_num [S]

variable (L : Leaf) (x : Fin L.cols.length → ℝ) (k : ℕ)

variable {ι : Type*} [Fintype ι] (v Dg : ι → ℝ)
local notation:max "famTerm " i:arg => List.get (RowHead.fam (rowAt L k)) i
local notation:max "Fits " j:arg w:arg B:arg => (w / Sᵣ ≤ v j ∨ w ≤ 0) ∧ Dg j ≤ B / Sᵣ

/-- **A near row of the leaf LP from the threshold form.** Let the entries `j : ι` of row `k` satisfy
(T): `τ ∈ [0, √d]` and `Σ_j (v_j - τ)_+² / D_j ≤ 1 - τ²/d`, with `D_j > 0`. Assign each entry by
`bin` to a column of the leaf, to a family term of row `k`, or to nothing, conservatively:
* a binned entry's feature is at least its bin's feature, or the bin's feature is `≤ 0`;
* a binned entry's diagonal is at most its bin's diagonal;
* each family term `(n, v, D)` has `D > 0` and at least `n` entries;
* the row's radius is at least `d`.

Let `x ≥ 0` be column values shared by all rows (the LP point). If every column with a positive
feature in row `k` has `x_c` at most the number of entries of row `k` binned to it, then row `k`
of `Feasible` holds at `x` and `τ`. (Columns whose feature in row `k` is `≤ 0` contribute nothing,
so their `x_c` is free; with `x_c` equal to the bin counts this is the row at the counts.) -/
theorem near_row_of_bins (d τ : ℝ)
    (hDg : ∀ j, 0 < Dg j) (hd : 0 < d) (hτ0 : 0 ≤ τ) (hτd : τ ≤ Real.sqrt d)
    (hT : ∑ j, Hinge (v j) (Dg j) τ ≤ 1 - τ ^ 2 / d)
    (bin : ι → Option (Fin L.cols.length ⊕ Fin (rowAt L k).fam.length))
    (hcol : ∀ j c, bin j = some (Sum.inl c) →
      Fits j (cellV L c k) (cellD L c k))
    (hfam : ∀ j i, bin j = some (Sum.inr i) →
      Fits j (famTerm i).2.1 (famTerm i).2.2)
    (hfamD : ∀ i, 0 < (famTerm i).2.2)
    (hn : ∀ i, ((famTerm i).1 : ℝ) ≤
      #{j | bin j = some (Sum.inr i)})
    (hdrow : d ≤ radiusAt L k)
    (x : Fin L.cols.length → ℝ) (hx0 : ∀ c, 0 ≤ x c)
    (hx : ∀ c, 0 < cellV L c k →
      x c ≤ #{j | bin j = some (Sum.inl c)}) :
    0 ≤ τ ∧ τ ^ 2 ≤ radiusAt L k ∧
      rowLHS L x k τ ≤ 1 - τ ^ 2 / radiusAt L k := by
  have := Sp
  let t j := Hinge (v j) (Dg j) τ
  have ht (s : Finset ι) : 0 ≤ ∑ j ∈ s, t j := sum_nonneg fun j _ => by positivity [hDg j]
  have aux {n : ℝ} {w B : ℤ} {s : Finset ι} (hp : 0 ≤ n ∨ 0 < B) (hc : 0 < w → n ≤ s.card)
      (h : ∀ j ∈ s, Fits j w B) :
      n * max 0 (w/Sᵣ - τ)^2 / (B/Sᵣ) ≤ ∑ j ∈ s, t j := by
    have neg (z : ℤ) (hz : z ≤ 0) : z/Sᵣ ≤ 0 :=
      by field_simp; exact_mod_cast hz
    rcases le_or_gt w 0 with hw|hw
    · simpa [max_eq_left (sub_nonpos.mpr ((neg w hw).trans hτ0))] using ht s
    rcases le_or_gt B 0 with hb|hb
    · exact (div_nonpos_of_nonneg_of_nonpos (by positivity [hp.resolve_right hb.not_gt])
        (neg B hb)).trans (ht s)
    rw [mul_div_assoc]
    grw [hc hw, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun j hj => ?_
    exact term_le ((h j hj).1.imp_right (neg w)) hτ0 (hDg j) (h j hj).2
  refine ⟨hτ0, ((Real.le_sqrt hτ0 hd.le).mp hτd).trans hdrow, le_trans ?_ (hT.trans (by gcongr))⟩
  rw [← sum_fiberwise univ bin t, Fintype.sum_option, Fintype.sum_sum_type, rowLHS,
    ← Fin.sum_univ_fun_getElem]
  refine le_add_of_nonneg_of_le (ht _) ?_
  gcongr 2 with c _ i
  · exact aux (.inl (hx0 c)) (hx c) (by grind)
  · exact aux (.inr (hfamD i)) (fun _ => hn i) (by grind)

/-!
## Soundness of the near-row relaxations

Keep both the first-order and the two tangent cases in real units until the
last step. The affine row has a single slope (including its family terms and
radius), so one endpoint works for the entire row.
-/

local notation "TSᵣ" => (TS:ℝ)

lemma Tp : 0 < TS := by norm_num [TS]

lemma floor_le (a : ℤ) {b : ℤ} (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

variable (a b : ℤ) (c : ℕ)

def mid := (a+b) / (2*TSᵣ)
def half := (b-a) / (2*TSᵣ)
def offset := if c = 0 then -half a b else half a b

def line (m s w : ℝ) := max (w - m) 0^2 + (-2 * max (w - m) 0) * s

def price (w : ℝ) := if c = 2 then max 0 (w - b / TSᵣ) ^ 2
  else line (mid a b) (offset a b c) w

def charge := if c = 2 then (a / TSᵣ)^2
  else mid a b ^ 2 + 2 * mid a b * offset a b c

def family (r : RowHead) (p : ℝ → ℝ) := ∑ i : Fin r.fam.length,
  r.fam[i.val].1 * p (r.fam[i.val].2.1 / Sᵣ) / (r.fam[i.val].2.2 / Sᵣ)

variable (n v : ℤ) {D : ℤ} (hD : 0 < D)

include hD in
/-- Covers columns (`n=1`) and family terms in the first-order case. -/
lemma first :
    ((n * max (v - b * (S / TS)) 0 ^ 2 / D : ℤ) : ℝ) ≤
      S * (n * max 0 (v/Sᵣ - b/TSᵣ)^2 / (D/Sᵣ)) := by
  refine (floor_le _ hD).trans_eq ?_
  norm_num [S,TS]; rw [max_comm]; grind

include hD in
lemma price_bound :
    (colCost v D a b c : ℝ) ≤ S * (price a b c (v/Sᵣ) / (D/Sᵣ)) := by
  have := Sp
  unfold colCost price
  split
  · simpa using first b 1 v hD
  grw [floor_le _ hD]
  rw [Int.cast_mul, div_div_eq_mul_div, ← mul_div_assoc, ← mul_assoc]
  gcongr
  simp only [tangentCost, line, offset, ← Int.cast_nonpos (R := ℝ)]
  split_ifs <;> try grw [floor_le _ Sp]
  all_goals
    norm_num [mid, half, S, TS, HS, max_def] at *
    split <;> grind

lemma cast_exact (w m h : ℚ) : tangentExact w m h c =
    line m (if c = 0 then -(h:ℝ) else h) w := by
  simp only [tangentExact,line, ← Rat.cast_pos (K := ℝ)]
  split_ifs <;> push_cast at * <;> grind

lemma budget_bound (r : RowHead) (hd : 0 < r.d) (hD : ∀ t ∈ r.fam, 0 < t.2.2) :
    S * (1 - charge a b c / (r.d / Sᵣ) - family r (price a b c)) ≤ (rowBudget r a b c : ℝ) := by
  have := Sp
  have := Tp
  unfold rowBudget charge family price
  split
  · simp only [← Fin.sum_univ_fun_getElem, Int.cast_sub, Int.cast_sum, mul_sub, mul_one, mul_sum]
    gcongr
    · refine (floor_le _ (by positivity)).trans_eq ?_
      push_cast; field_simp
    · exact first b _ _ (hD _ (List.get_mem _ _))
  · grw [← Rat.ceil_cast (α := ℝ), ← Int.le_ceil]
    simp [← Fin.sum_univ_fun_getElem, cast_exact, offset, mid, half]
    split <;> push_cast <;> ring_nf <;> rfl

abbrev RelaxHolds (p : ℤ × ℤ) (c : ℕ) :=
  ∑ j, colCost (cellV L j k) (cellD L j k) p.1 p.2 c * x j ≤
    rowBudget (rowAt L k) p.1 p.2 c

variable {L x k}

lemma line_le (m t w : ℝ) : line m (t - m) w ≤ max 0 (w - t) ^ 2 := by
  simp only [line,max_def]; split_ifs <;> nlinarith [sq_nonneg (m-t)]

abbrev Contains (t : ℝ) (p : ℤ × ℤ) := 0 ≤ p.1 ∧ p.1 ≤ t * TS ∧ t * TS ≤ p.2

abbrev Allowed (o c : ℕ) := if o = 1 then c = 0 ∨ c = 1 else c = 2

theorem relax {τ : ℕ → ℝ} (hw : wellFormed L) (hF : Feasible L x τ) (hk : k < L.rows.length)
    (ht : Contains (τ k) (a,b)) (o : ℕ) : ∃ c, Allowed o c ∧ RelaxHolds L x k (a,b) c := by
  let t := τ k
  obtain ⟨ha,hl,hu⟩ := ht
  have hx := hF.1
  have hr := (hF.2.2.2.2.2 k hk).2.2
  have := Sp
  have := Tp
  simp [wellFormed,-Prod.forall] at hw
  have hc j : 0 < cellD L j k := by
    have h := hw.1 _ (List.get_mem _ j)
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact h.2 _ (List.getElem_mem _)
  obtain ⟨hd,hf⟩ := hw.2 (rowAt L k) (by simp [hk])
  let total (p : ℝ → ℝ) (u : ℝ) :=
    (∑ j, x j * p (cellV L j k / Sᵣ) / (cellD L j k / Sᵣ)) +
      family (rowAt L k) p + u / radiusAt L k
  have hm (p : ℝ → ℝ) u (hp : ∀ w, p w ≤ max 0 (w-t)^2) (hu : u ≤ t^2) :
      total p u ≤ 1 := by
    rw [le_sub_iff_add_le, rowLHS, ← Fin.sum_univ_fun_getElem] at hr
    unfold total family
    gconvert hr with j _ i <;> first
    | exact hp _
    | positivity [hc j, hx j]
    | obtain ⟨h₁,h₂⟩ := hf _ (List.getElem_mem i.isLt); positivity
  suffices ∃ c, Allowed o c ∧ total (price a b c) (charge a b c) ≤ 1 by
    gconvert this using 2 with c
    simp only [total, ← le_sub_iff_add_le] at this
    simp only [RelaxHolds]
    grw [← budget_bound a b c _ hd (fun i h => (hf i h).2), ← this, mul_sum]
    gcongr 1 with j
    have := hx j
    grw [price_bound a b c _ (hc j)]
    ring_nf; rfl
  simp only [Allowed]
  split
  · let m := mid a b
    let slope := total (fun w => -2*max (w-m) 0) (2*m)
    have linear (s : ℝ) : total (line m s) (m^2 + 2*m*s) =
        total (line m 0) (m^2) + slope * s := by
      simp only [slope, total, line, family, mul_add, add_div, sum_add_distrib, mul_zero, add_zero,
        ← mul_assoc, mul_div_right_comm _ s, ← sum_mul]
      ring
    have h := hm (line m (t-m)) (m^2+2*m*(t-m)) (line_le m t) (by nlinarith [sq_nonneg (t-m)])
    rw [linear] at h
    have hbox : -half a b ≤ t-m ∧ t-m ≤ half a b := by
      unfold m mid half; constructor <;> field_simp <;> linarith
    simp only [or_and_right, exists_or, exists_eq_left]
    erw [linear (-half a b),linear (half a b)]
    rcases le_total 0 slope with hs|hs <;>
      [left; right] <;> nlinarith only [h,hs,hbox]
  · refine ⟨2,rfl,hm _ _ ?_ ?_⟩
    all_goals simp [price,charge]; intros; gcongr; field_simp; linarith

/-!
## Weak duality and soundness of the leaf certificate checker

Work directly with the lists produced by the checker. For the case vector chosen by
`relax`, each row inequality rules out exclusion and the weighted sum of the same
inequalities supplies the near part of the dual bound.
-/

/-- Dual contraction with zero extension (no length precondition on the second list). -/
lemma dot (z : List ℕ) (b : List ℤ) :
    (List.zipWith (fun a b => (a:ℤ) * b) z b).sum =
      ∑ k ∈ range z.length, z.getD k 0 * b.getD k 0 := by
  induction z generalizing b <;> cases b <;> simp_all [sum_range_succ', add_comm]

variable (L x) (τ : ℕ → ℝ) (box : List (ℤ × ℤ)) (cs : List ℕ)

abbrev Good :=
  ∀ k < L.rows.length, ∑ j, (colCosts (L.cols.get j) box cs).getD k 0 * x j ≤
    (budgets L box cs).getD k 0

abbrev Inside :=
  box.length = L.rows.length ∧ ∀ k < L.rows.length, Contains (τ k) (box.getD k (0,0))

variable {L x τ box cs} {v : ℤ}

attribute [local simp] ite_eq_iff Option.bind_eq_some_iff Option.map_eq_some_iff

lemma dual (hf : Feasible L x τ) (hg : Good L x box cs) {d : Duals}
    (h : caseValue L box cs d = some v) : objective L x ≤ v := by
  simp [caseValue,↓dot] at h
  obtain ⟨⟨hz,hcols⟩,rfl⟩ := h
  obtain ⟨hx,hw,hc',hn,he,-⟩ := hf
  have hp : 0 < DS := by norm_num [DS]
  unfold objective ceilDiv
  push_cast
  grw [floor_le _ hp]
  rw [Int.cast_neg, neg_div, neg_neg, add_assoc (_ / _), add_comm (_ / _), add_le_add_iff_left,
    le_div_iff₀ (by positivity), mul_comm]
  have hsum := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_right
    ((Int.cast_le (R := ℝ)).mpr (hcols _ (List.get_mem _ j))) (hx j)
  push_cast at hsum ⊢
  simp only [hz,add_mul, sum_add_distrib, sum_mul, mul_assoc, ← mul_sum, he] at hsum ⊢
  gconvert hsum
  rw [sum_comm]
  simp only [← mul_sum]
  gcongr with k hk
  exact hg k (mem_range.mp hk)

/-- Assemble independently chosen row cases. -/
lemma vector (os : List ℕ) {P : ℕ → ℕ → Prop}
    (h : ∀ k < os.length, ∃ c, Allowed (os.getD k 0) c ∧ P k c) :
    ∃ cs ∈ caseVectors os, cs.length = os.length ∧ ∀ k < os.length, P k (cs.getD k 0) := by
  induction os generalizing P with
  | nil => simp [caseVectors]
  | cons o os ih =>
    simp only [List.length_cons,Nat.forall_lt_succ_left,List.getD_cons_succ] at h ⊢
    obtain ⟨cs,hc,hl,hp⟩ := ih h.2
    obtain ⟨c,ho,h0⟩ := h.1
    refine ⟨c::cs, ?_⟩
    simp [caseVectors,Allowed,hl,h0] at ho ⊢
    grind

lemma box_bound (hw : wellFormed L) (hf : Feasible L x τ) (hb : Inside L τ box)
    {os : List ℕ} {certs : List CaseCert} (h : checkBox L box os certs = some v) :
    objective L x ≤ v := by
  simp [checkBox] at h
  obtain ⟨⟨ho,hlen,-⟩,h⟩ := h
  obtain ⟨cs,hcs,hl,hr⟩ := vector os
    (fun k hk => relax _ _ hw hf (hk.trans_eq ho) (hb.2 k (hk.trans_eq ho)) _)
  rw [ho] at hl hr
  have hg : Good L x box cs := by
    have zip {α β γ δ : Type} (f : α → β → γ → δ) s t u :=
      (List.zipWith_zipWith_left (Function.uncurry f) Prod.mk s t u).symm
    dsimp [Function.uncurry] at zip
    simp [wellFormed] at hw
    intro k hk
    have hc j := (hw.1 _ (List.get_mem _ j)).1
    simpa (disch := simp [hb.1,hl,hc,hk,-List.get_eq_getElem])
      [RelaxHolds,colCosts,budgets,zip,-List.get_eq_getElem] using hr k hk
  have hn : excludable L box cs ≠ true := by
    intro he
    simp [excludable] at he
    obtain ⟨k,hk,hb,hc⟩ := he
    exact hb.not_ge (by exact_mod_cast (sum_nonneg fun j _ => mul_nonneg
      (Int.cast_nonneg (hc _ (List.get_mem _ j))) (hf.1 j)).trans (hg k hk))
  -- The fold can only increase its bound, and it must process `cs`.
  rw [← List.map_fst_zip hlen.ge] at hcs
  generalize (caseVectors os).zip certs = l, (some (-1 : ℤ)) = init at hcs h
  replace hcs : ∀ n, init = some n → cs ∈ l.map Prod.fst ∨ objective L x ≤ n :=
    fun _ _ => .inl hcs
  induction l generalizing init with
  | nil => grind
  | cons cc l ih =>
    apply ih _ h
    intro m hm
    rcases cc with ⟨cv,_|d⟩ <;>
      simp at hm <;>
      grind [Int.cast_max, le_max_iff, → dual]

lemma tree {T : Tree} (hw : wellFormed L) (h : verifyTree L T box = some v) :
    v < S ∧ ∀ x τ, Feasible L x τ → Inside L τ box → objective L x ≤ v := by
  induction T generalizing box v <;> rw [verifyTree] at h <;>
    (try split at h) <;>
    simp at h <;>
    grind [Int.cast_max, le_max_iff, max_lt_iff, → box_bound]

lemma root_le {d : ℤ} {t : ℝ} (h : t^2 ≤ d / Sᵣ) : t * TS ≤ rootEnd d := by
  have he (n : ℕ) : n ≤ isqrtUp n ^ 2 := by
    have := Nat.lt_succ_sqrt n; rw [sq]; grind [isqrtUp]
  have := Sp
  refine le_of_sq_le_sq ?_ (by unfold rootEnd; positivity)
  grw [mul_pow,h]
  field_simp
  norm_cast
  rw [sq TS, ← mul_assoc, mul_comm S]
  grw [(Int.lt_ediv_add_one_mul_self (d*TS*TS) Sp).le, Int.self_le_toNat (d*TS*TS/S)]
  gcongr
  unfold rootEnd
  exact_mod_cast he _

variable {T : Tree} {val : ℤ} (h : checkLeaf L T = some val)
include h

theorem checkLeaf_lt : val < S := by
  simp [checkLeaf] at h
  exact (tree h.1 h.2).1

variable (y : Fin L.cols.length → ℝ) (σ : ℕ → ℝ) (hfeas : Feasible L y σ)
include hfeas

theorem checkLeaf_sound :
    objective L y ≤ val := by
  simp [checkLeaf] at h
  refine (tree h.1 h.2).2 _ _ hfeas ⟨by simp [rootBox],fun k hk => ?_⟩
  obtain ⟨ht,hd,-⟩ := hfeas.2.2.2.2.2 k hk
  simp [Contains,rootBox,hk] at hd ⊢
  exact ⟨by positivity [Tp],root_le hd⟩

theorem certified : objective L y < S :=
  (checkLeaf_sound h y σ hfeas).trans_lt (Int.cast_lt.mpr (checkLeaf_lt h))

end GradedNear.Cert
