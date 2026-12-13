module
public import ImprovedExponents.Power.Lookup

@[expose] public section
namespace ImprovedExponents.Power
open Light Finset ThreeSumApsp

variable {lim : Limits} {P : Program} {s : Code} {o c k U p q w d i j u v : ℕ}
  {z : ℤ} {X Y : Data} {μ : Memory}

theorem peak_ge (t : ℕ → ℕ) (hi : i < s.a) (hj : j < s.a) :
    ∑ l ∈ s.terms i j, t l ≤ peak s t :=
  (le_sup (f := fun b => ∑ l ∈ s.terms i b, t l) (mem_range.mpr hj)).trans
    (le_sup (f := fun a => (range s.a).sup fun b => ∑ l ∈ s.terms a b, t l) (mem_range.mpr hi))

def acc (s : Code) (k p q w : ℕ) (z : ℤ) (i j c : ℕ) (y f : ℤ) : List ℤ :=
  (query s (k+1) p q w z).cell i j ++ [(s.a:ℤ)^k,c^(k+1),y,f]

set_option maxHeartbeats 600000 in
theorem accumulate (ih : Correct lim P s o c k) (h : View lim s c (k+1) U p q w z X Y μ)
    (hr : Kids s c k w z.toNat X Y μ) (hd : d+2*k+1 ≤ lim.depth)
    (hi : i < s.a) (hj : j < s.a) (hu : u < s.a^k) (hv : v < s.a^k) :
    Ends lim P d (each (Lookup.step s o i j) s.r)
      ⟨frame (acc s k p q w z (i*s.a^k+u) (j*s.a^k+v) c 0 0),μ⟩
      (s.r*100 + peak s (fun l => getT s k (z.toNat-s.deg l))) fun σ =>
      Reads (dot (s.d^(k+1)) X Y (i*s.a^k+u) (j*s.a^k+v)) μ (σ.loc Lookup.Sum) σ.mem := by
  let f := fun l => if s.active i j l then
    dot (s.d^k) (s.child false k l X) (s.child true k l Y) u v else 0
  let t := fun l => getT s k (z.toNat-s.deg l)
  refine run_each (fun n σ => ∃ y, σ = ⟨frame (acc s k p q w z (i*s.a^k+u) (j*s.a^k+v)
    c y (∑ l ∈ range n, f l)),μ⟩) (fun l => 100+if s.active i j l then t l else 0) ?_ ?_ ?_ ?_
  · exact ⟨0,by simp⟩
  · rintro l hl - ⟨y,rfl⟩
    rw [Lookup.step]
    split <;> rename_i e
    · have := h.jumps hl
      have := offsets h.big h.size hi hu
      have := offsets h.big h.size hj hv
      have := h.big.base
      have := h.big.bounded _ hl
      have := h.big.fit (k+1)
      have := (h.big.region h.size).1
      have ht := h.subsum hu hv f (by intros;unfold f;split <;> simp) (l+1) hl
      rw [sum_range_succ,abs_le] at ht
      have hq := ih (d := d+1) (h.sub hl) (by rw [cut_down];exact hr _ hl) (by omega) hu hv
      rw [cut_down] at hq
      unfold t
      unfold acc Args.cell query
      light_call hq using Args.cell,query,ptr,V with _ _ ⟨rfl,rfl⟩
      simp [f,e] at ht
      light_set (∑ a ∈ range (l+1), f a) using sum_range_succ,f,e
      exact ⟨f l,by simp [sum_range_succ,f,e]⟩
    · light_skip
      exact ⟨y,by simp [sum_range_succ,f,e]⟩
  · rintro _ ⟨y,rfl⟩
    simp [Reads,acc,Args.cell,query,h.big.tensor X Y k hi hj,Code.terms,sum_filter,f]
  · rw [sum_add_distrib,← sum_filter]
    simpa [Code.terms,t] using Nat.add_le_add_left (peak_ge t hi hj) (s.r*100)
end ImprovedExponents.Power
