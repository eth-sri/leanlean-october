module

public import ThreeSumApsp.Programs.Sec2.Theorem5.Contracts

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

def signExpr (x : ℤ) : Expr := if x = 1 then k 1 else if x = 0 then k 0 else k 0 -' k 1

def storeSigns : ℕ → List ℤ → Stmt
  | _, [] => .skip
  | i, x :: l => .store (v 0 +' k i) (signExpr x) ;; storeSigns (i + 1) l

def coefBody : Stmt := storeSigns 0 (Spec.phiFlat ++ Spec.psiFlat)

theorem coef_entry {lim : Limits} {P : Program} (std : Std lim) (hP : P[pCoef]? = some coefBody) {c : ℕ}
    (hc : 980 ≤ c) : CoefSpec lim P c := by
  intro phi μ hsp d _
  have hsigns : ∀ (l : List ℤ) (i : ℕ) (μ : ℕ → ℤ), (∀ x ∈ l, x = 1 ∨ x = 0 ∨ x = -1) →
      phi + i + l.length ≤ lim.space →
      Ends lim P d (storeSigns i l) ⟨frame [phi], μ⟩ (7 * l.length) fun σ' =>
        Seg σ'.mem (phi + i) l ∧ SameOutside μ σ'.mem (phi + i) l.length := by
    light_facts std
    intro l; induction l with
    | nil => exact fun _ _ _ _ => Ends.skip ⟨Seg.nil, .refl⟩
    | cons x l ih =>
      intro i μ hl hsp'; rw [List.length_cons] at hsp' ⊢
      have hcost : (signExpr x).cost ≤ 3 := by unfold signExpr; split_ifs <;> simp
      have hgives : (signExpr x).Gives lim ⟨frame [phi], μ⟩ x := by
        rcases hl x List.mem_cons_self with rfl | rfl | rfl <;> simp [signExpr] <;> omega
      exact Ends.storeToThen (phi + i) x
        ((ih (i + 1) _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (by omega)).mono (by simp; omega)
          fun _ ⟨hr, same⟩ => ⟨seg_cons.2 ⟨by rw [same (phi + i) (Or.inl (by omega)), Function.update_self], by rwa [Nat.add_assoc]⟩,
            fun b hb => by rw [same b (by omega), Function.update_of_ne (by omega)]⟩)
        (he := ⟨by light_side, hgives, by omega⟩) (hT := by simp; omega)
  have hlen : (Spec.phiFlat ++ Spec.psiFlat).length = 140 := by simp
  have hphi := Spec.length_phiFlat
  refine ⟨coefBody, hP, (hsigns _ 0 μ (by simp [Spec.phiFlat, Spec.psiFlat, Spec.phiTable, Spec.psiTable]) (by omega)).mono (by omega) ?_⟩
  rintro _ ⟨hcells, same⟩; rw [Nat.add_zero] at hcells same
  obtain ⟨h1, h2⟩ := seg_append.1 hcells; exact ⟨h1, hphi ▸ h2, hlen ▸ same⟩

end Light.Sec2
