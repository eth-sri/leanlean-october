module
public import ImprovedExponents.Power.Bounds

/-! Choose two finite identities once, with a common scale and common address
radix. Nothing here depends on the input instance. -/
@[expose] public section
namespace ImprovedExponents.Power
open Filter Finset ThreeSumApsp

theorem eventually_big {s : Code} (h : s.Sound) : ∀ᶠ c in atTop, Big s c := by
  have ht : ∀ᶠ c : ℕ in atTop, ∀ b, ∀ l ∈ range s.r,
      ∑ i ∈ range s.a, ∑ j ∈ range s.d, |s.coef b l i j| ≤ (c:ℤ) := by
    refine eventually_all.mpr fun b => (range s.r).eventually_all.mpr fun l _ => ?_
    filter_upwards [eventually_ge_atTop (∑ i ∈ range s.a, ∑ j ∈ range s.d, |s.coef b l i j|).toNat]
      with c hc using by omega
  filter_upwards [ht,eventually_ge_atTop (1000+s.a*s.a+s.a*s.d+s.r+s.m+s.t)] with c h1 h2
  exact ⟨h,h2,fun b l hl => h1 b l (mem_range.mpr hl)⟩

def shape (b : Bool) := if b then thick else thin

theorem shape_good (b : Bool) : (shape b).Good := by cases b;exact Figure.thin_ok;exact Figure.thick_ok

structure Setting where
  e : ℕ
  s : Bool → Code
  c : ℕ
  pos : 0 < e
  big : ∀ b, Big (s b) c
  width : ∀ b, (s b).d = D ((shape b).m*e)
  fit : ∀ b, Fit (s b) (N^e) (S^e) ((shape b).q^e)

set_option exponentiation.threshold 5000 in
theorem available : Nonempty Setting := by
  have hb := eventually_all.mpr fun b => (shape_good b).large
  obtain ⟨e,he,h⟩ := ((eventually_gt_atTop (0:ℕ)).and hb).exists
  have hn : 1 < N^e := by rw [N,← pow_mul];exact Nat.one_lt_two_pow (by omega)
  choose s hw hs using fun b => budget_fit (h b) hn (by unfold S;positivity)
    (Nat.pow_pos (shape_good b).qp)
  let fit := fun b => Classical.choice (hs b)
  obtain ⟨c,hc⟩ := (eventually_all.mpr fun b => eventually_big (fit b).toSound).exists
  exact ⟨e,s,c,he,hc,hw,fit⟩

noncomputable def fixed := Classical.choice available
end ImprovedExponents.Power
