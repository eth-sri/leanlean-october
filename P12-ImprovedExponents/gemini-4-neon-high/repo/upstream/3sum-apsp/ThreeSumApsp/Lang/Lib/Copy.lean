module

public import ThreeSumApsp.Lang.Calls
public import ThreeSumApsp.Lang.Lib.Pass

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

def copyBody : Stmt := pass 3 (v 2) (v 1) (M (v 0 +' v 3))
@[simp] def copyTime (n : ℕ) : ℕ := 16 * n + 6

theorem copy_meets {p : ℕ} (hp : P[p]? = some copyBody) {μ : ℕ → ℤ} {src dst n : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hsrc : src + n ≤ lim.space) (hdst : dst + n ≤ lim.space)
    (hsep : Apart src n dst n) :
    Meets lim P p d [(src : ℤ), dst, n] μ (copyTime n) fun _ μ' =>
      (∀ i < n, μ' (dst + i) = μ (src + i)) ∧ SameOutside μ μ' dst n :=
  .of_body hp (Ends.pass (fun i => μ (src + i))
    (fun i hi => by have hread : wrote μ dst (fun i => μ (src + i)) i (src + i) = μ (src + i) := wrote_rest (by omega); light_side [hread])
    ⟨fun _ hi => wrote_done (f := fun i => μ (src + i)) hi, by light_keep⟩ hw hdst rfl rfl
    (hT := by light_time [copyTime]))

def fillBody : Stmt := pass 3 (v 1) (v 0) (v 2)
@[simp] def fillTime (n : ℕ) : ℕ := 13 * n + 6

theorem fill_meets {p : ℕ} (hp : P[p]? = some fillBody) {μ : ℕ → ℤ} {dst n : ℕ} {x : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst + n ≤ lim.space) :
    Meets lim P p d [(dst : ℤ), n, x] μ (fillTime n) fun _ μ' =>
      Seg μ' dst (List.replicate n x) ∧ SameOutside μ μ' dst n :=
  .of_body hp (Ends.pass (fun _ => x) (fun _ _ => by light_side)
    ⟨seg_wrote List.length_replicate fun _ _ => List.getElem_replicate .., by light_keep⟩
    hw hdst rfl rfl (hT := by light_time [fillTime]))

end Light
