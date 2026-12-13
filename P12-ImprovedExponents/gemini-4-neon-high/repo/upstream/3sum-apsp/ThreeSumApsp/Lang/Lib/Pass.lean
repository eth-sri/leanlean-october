module

public import ThreeSumApsp.Lang.Lib.Seg
public import ThreeSumApsp.Lang.Rules

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

abbrev pass (c : ℕ) (len dst e : Expr) : Stmt := Stmt.for c len (.store (dst +' v c) e)

variable {μ : ℕ → ℤ} {dst : ℕ} {f : ℕ → ℤ}

theorem seg_wrote {n : ℕ} {l : List ℤ} (hl : l.length = n)
    (h : ∀ i (hi : i < l.length), l[i] = f i) : Seg (wrote μ dst f n) dst l := fun i hi => by
  rw [wrote_done (hl ▸ hi), h i hi]

theorem seg_wrote_map (g : ℤ → ℤ) (L : List ℤ) :
    Seg (wrote μ dst (fun i => g (L.getD i 0)) L.length) dst (L.map g) :=
  seg_wrote (List.length_map g) fun i hi => by
    rw [List.getElem_map, List.getD_eq_getElem _ _ (by simpa using hi)]

theorem Ends.pass {c x y n T : ℕ} {e : Expr} {loc : ℕ → ℤ} {Q : State → Prop} (f : ℕ → ℤ)
    (round : ∀ j < n, e.Safe lim ⟨Function.update loc c j, wrote μ dst f j⟩ ∧
      e.val ⟨Function.update loc c j, wrote μ dst f j⟩ = f j)
    (done : Q ⟨Function.update loc c n, wrote μ dst f n⟩)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst + n ≤ lim.space) (hlen : loc x = n)
    (haddr : loc y = dst) (hx : x ≠ c := by decide) (hy : y ≠ c := by decide)
    (hT : n * (e.cost + 12) + 6 ≤ T := by light_time) :
    Ends lim P d (pass c (v x) (v y) e) ⟨loc, μ⟩ T Q :=
  Ends.forMem (fun j μ' => μ' = wrote μ dst f j) n (e.cost + 4) wrote_zero.symm
    (fun j _ hj hμ' => hμ' ▸ Ends.block (by
      obtain ⟨hs, hv⟩ := round j hj
      have qc : Function.update loc c (j : ℤ) c = j := Function.update_self ..
      have qy : Function.update loc c (j : ℤ) y = dst := by rw [Function.update_of_ne hy, haddr]
      exact ⟨by simp only [Stmt.BlockSafe, Expr.Safe, Expr.val, Op.eval, Limits.Addr, qc, qy, true_and, abs_le]; exact ⟨⟨by omega, by omega⟩, hs, by omega, by omega⟩,
        rfl, by simp only [Stmt.after, Expr.val, Op.eval, qc, qy, hv, toNat_natCast_add_natCast, wrote_succ]⟩)
      (by simp only [Stmt.blockCost, Expr.cost]; omega))
    (fun _ h => h ▸ done)
    (fun _ _ _ _ => ⟨trivial, (Function.update_of_ne hx _ _).trans hlen⟩) (by omega)
    (le_trans (le_of_eq (by simp only [Expr.cost]; ring)) hT)

end Light
