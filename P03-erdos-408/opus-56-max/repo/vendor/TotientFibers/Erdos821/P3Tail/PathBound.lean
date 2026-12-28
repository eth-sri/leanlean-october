module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Order.Lattice

/-! Chronological elimination for finite sets of alternating state paths. -/

@[expose] public noncomputable section

namespace Erdos821.P3Tail

variable {α : Type*}

/-- One elimination step: fibre bounds and a kernel row bound control a finite sum. -/
theorem fiber_step {β } [DecidableEq α] (w K : α → ℝ) (C M ws)
    (hK : ∀ t, 0 ≤ K t) (hw : ∀ t, 0 ≤ w t) (hM : 0 ≤ M)
    (hsum : Summable (fun t => K t * w t)) (hrow : ∑' t, K t * w t ≤ C * ws)
    (S) (h : β → α) (R : β → ℝ)
    (hfib : ∀ t, ∑ x ∈ S.filter (fun x => h x = t), R x ≤ M * w t) :
    ∑ x ∈ S, K (h x) * R x ≤ M * (C * ws) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := h) (t := S.image h)
    (fun x hx => Finset.mem_image_of_mem h hx)]
  calc _
      = _ := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        grind
    _ ≤ _ :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hfib t) (hK t)
    _ = M * ∑ t ∈ S.image h, K t * w t := by
        rw [Finset.mul_sum]
        grind
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum _ (fun t _ => mul_nonneg (hK t) (hw t))) hM
    _ ≤ _ := mul_le_mul_of_nonneg_left hrow hM

variable (w : α → ℝ)

section
variable (n : ℕ)

/-- Ghost kernels on `(before i, after i)`, edge kernels on `(after i, before (i+1))`,
and the weight at the final state. -/
def pathWeight (G : Fin (n + 1) → α → α → ℝ)
    (E : Fin n → α → α → ℝ) (z : Fin (n + 1) → α × α)  :=
  (∏ i, G i (z i).1 (z i).2) * (∏ i : Fin n, E i (z i.castSucc).2 (z i.succ).1) *
    w (z (Fin.last n)).2

theorem pathWeight_succ (G : Fin (n + 2) → α → α → ℝ)
    (E) (z : Fin (n + 2) → α × α) :
    pathWeight w (n + 1) G E z =
      G 0 (z 0).1 (z 0).2 * (E 0 (z 0).2 (z 1).1 *
        pathWeight w n (fun i => G i.succ) (fun i => E i.succ) (Fin.tail z)) := by
  unfold pathWeight
  rw [Fin.prod_univ_succ (f := fun i => G i _ _),
    Fin.prod_univ_succ (f := fun i => E i _ _)]
  simp only [Fin.tail, Fin.succ_last, Fin.castSucc_zero, Fin.succ_zero_eq_one, show ∀ i : Fin n, i.succ.castSucc = i.castSucc.succ by simp]
  ring

end

theorem path_bound (hw : ∀ t, 0 ≤ w t) (CG CE)
    (hCG : 0 ≤ CG) (hCE : 0 ≤ CE) :
    ∀ n G E,
      (∀ i s t, 0 ≤ G i s t) → (∀ i s t, 0 ≤ E i s t) →
      (∀ i s, Summable (fun t => G i s t * w t) ∧ ∑' t, G i s t * w t ≤ CG * w s) →
      (∀ i s, Summable (fun t => E i s t * w t) ∧ ∑' t, E i s t * w t ≤ CE * w s) →
      ∀ S s, (∀ z ∈ S, (z 0).1 = s) →
        ∑ z ∈ S, pathWeight w n G E z ≤ CG ^ (n + 1) * CE ^ n * w s := by
  classical
  intro n
  induction n with
  | zero =>
      intro G E hG _ hGr _ S s hS
      rw [show ∑ z ∈ S, pathWeight w 0 G E z = ∑ z ∈ S, G 0 s ((fun z => (z 0).2) z) * w (z 0).2 by
          apply Finset.sum_congr rfl
          intro z hz
          simp [pathWeight, hS z hz, Fin.last]]
      have := fiber_step w (G 0 s) CG 1 (w s) (hG 0 s) hw zero_le_one (hGr 0 s).1 (hGr 0 s).2
        S (fun z => (z 0).2) (fun z => w (z 0).2) (by
          intro t
          calc _
              = ∑ z ∈ S.filter (fun z => (z 0).2 = t), w t := by
                apply Finset.sum_congr rfl
                grind
            _ = (S.filter (fun z : Fin 1 → α × α => (z 0).2 = t)).card * w t := by
                simp
            _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show (S.filter (fun z : Fin 1 → α × α => (z 0).2 = t)).card ≤ 1 by
                apply Finset.card_le_one.2
                intro a ha b hb
                rw [Finset.mem_filter] at ha hb
                funext i
                have hi : i = 0 := Subsingleton.elim _ _
                grind)) (hw t))
      simpa using this
  | succ n ih =>
      intro G E hG hE hGr hEr S s hS
      let G' : Fin (n + 1) → α → α → ℝ := fun i => G i.succ
      let E' : Fin n → α → α → ℝ := fun i => E i.succ
      have IH := ih G' E' (fun i => hG i.succ) (fun i => hE i.succ)
        (fun i => hGr i.succ) (fun i => hEr i.succ)
      have hK : 0 ≤ CG ^ (n + 1) * CE ^ n := by positivity
      rw [show ∑ z ∈ S, pathWeight w (n + 1) G E z = ∑ z ∈ S, G 0 s _ * (E 0 _ (z 1).1 * pathWeight w n G' E' (Fin.tail z)) by
          apply Finset.sum_congr rfl
          intro z hz
          rw [pathWeight_succ, hS z hz]]
      have hstep := fiber_step w (G 0 s) CG (CG ^ (n + 1) * CE ^ n * CE) (w s) (hG 0 s) hw
        (mul_nonneg hK hCE) (hGr 0 s).1 (hGr 0 s).2 S
        (fun z => (z 0).2)
        (fun z => E 0 _ (z 1).1 * pathWeight w n G' E' (Fin.tail z)) (by
          intro t
          let St := S.filter (fun z => (z 0).2 = t)
          change ∑ z ∈ St, _ ≤ _
          rw [show ∑ z ∈ St, E 0 (z 0).2 (z 1).1 * pathWeight w n G' E' (Fin.tail z) = ∑ z ∈ St, E 0 t ((fun z : Fin (n + 2) → α × α => (z 1).1) z) * pathWeight w n G' E' (Fin.tail z) by
              apply Finset.sum_congr rfl
              grind]
          have h2 := fiber_step w (E 0 t) CE _ (w t) (hE 0 t) hw hK
            (hEr 0 t).1 (hEr 0 t).2 St _
            _ (by
              intro u
              let Su := St.filter (fun z => (z 1).1 = u)
              change ∑ z ∈ Su, _ ≤ _
              rw [← Finset.sum_image (f := pathWeight w n G' E') (show Set.InjOn (fun z : Fin (n + 2) → α × α => Fin.tail z) Su by
                  intro a ha b hb hab
                  rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at ha hb
                  have h0 : a 0 = b 0 :=
                    by grind
                  rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b]
                  grind)]
              apply IH
              intro y hy
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
              exact (Finset.mem_filter.1 hz).2)
          linarith)
      calc _ ≤ _ := hstep
        _ = _ := by ring
