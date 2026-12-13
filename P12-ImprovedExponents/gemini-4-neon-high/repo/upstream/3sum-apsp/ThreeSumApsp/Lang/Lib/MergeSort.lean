module

public import ThreeSumApsp.Lang.Lib.Copy
public import ThreeSumApsp.Lang.Lib.Logs
public import ThreeSumApsp.Lang.Lib.Merge

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program}

def sortJoin (pMerge pCopy : ℕ) : Stmt :=
  .call pMerge [v 1, v 3, v 1 +' v 3, v 0 -' v 3, v 2] 4 ;; .call pCopy [v 2, v 1, v 0] 4

def sortBody (pSort pHalf pMerge pCopy : ℕ) : Stmt :=
  .ite (k 1 <' v 0)
    (.call pHalf [v 0] 3 ;; .call pSort [v 3, v 1, v 2] 4 ;;
     .call pSort [v 0 -' v 3, v 1 +' v 3, v 2] 4 ;; sortJoin pMerge pCopy) .skip

def sortTime (n : ℕ) : ℕ := 61 * (n * Nat.clog 2 n) + 74 * (n - 1) + 4

namespace MergeSort

structure Procs (P : Program) (pSort pHalf pMerge pCopy : ℕ) : Prop where
  sort : P[pSort]? = some (sortBody pSort pHalf pMerge pCopy)
  half : P[pHalf]? = some halfBody
  merge : P[pMerge]? = some mergeBody
  copy : P[pCopy]? = some copyBody

def Sorted (μ : ℕ → ℤ) (a fr : ℕ) (L : List ℤ) (μ' : ℕ → ℤ) : Prop :=
  (∃ L' : List ℤ, Seg μ' a L' ∧ L'.Perm L ∧ L'.Pairwise (· ≤ ·)) ∧ KeptBut μ μ' fr a L.length

theorem _root_.Light.sort_meets {pSort pHalf pMerge pCopy : ℕ} (C : Procs P pSort pHalf pMerge pCopy)
    (hw : (lim.space : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word) {a fr : ℕ} {L : List ℤ} {μ : ℕ → ℤ}
    (hseg : Seg μ a L) (haf : a + L.length ≤ fr) (hfr : fr + L.length ≤ lim.space) :
    ∀ d, d + Nat.clog 2 L.length + 1 ≤ lim.depth →
      Meets lim P pSort d [L.length, a, fr] μ (sortTime L.length) fun _ => Sorted μ a fr L := by
  induction hn : L.length using Nat.strong_induction_on generalizing a L μ with
  | _ n ih =>
    subst hn; intro d hd
    refine Meets.of_body C.sort (Ends.iteLast (fun hc => ?_) (fun hc => Ends.skip ⟨⟨L, hseg, .refl _, ?_⟩, .refl⟩)
      (hT := by simp [sortTime]))
    · have hn : 1 < L.length := by simpa using hc
      have hclog : Nat.clog 2 L.length = Nat.clog 2 ((L.length + 1) / 2) + 1 := by
        simpa using Nat.clog_of_two_le (b := 2) (by norm_num) hn
      have htime : 61 * L.length + 70 + sortTime ((L.length + 1) / 2) + sortTime (L.length - (L.length + 1) / 2)
          ≤ sortTime L.length := by
        have h2 := Nat.clog_mono_right 2 (show L.length - (L.length + 1) / 2 ≤ (L.length + 1) / 2 by omega)
        have h1 : 1 ≤ (L.length + 1) / 2 := by omega
        have hlt : (L.length + 1) / 2 < L.length := by omega
        unfold sortTime; rw [hclog]
        generalize (L.length + 1) / 2 = h at *; generalize Nat.clog 2 h = c at *
        have a1 := Nat.mul_le_mul_left (L.length - h) h2
        have a2 : h * c + (L.length - h) * c = L.length * c := by rw [← Nat.add_mul]; congr 1; omega
        have a3 : L.length * (c + 1) = L.length * c + L.length := by ring
        omega
      have hhalf := half_meets (d := d + 1) C.half μ (h := L.length)
        (le_trans (by exact_mod_cast (by omega : L.length + 1 ≤ lim.space)) hw)
      have hlt : (L.length + 1) / 2 < L.length := by omega
      have hpos : 1 ≤ (L.length + 1) / 2 := by omega
      have htwice : 2 * ((L.length + 1) / 2) ≤ L.length + 1 := by omega
      have htwice' : L.length ≤ 2 * ((L.length + 1) / 2) := by omega
      have ih_call : ∀ (a' : ℕ) (L' : List ℤ) (μ' : ℕ → ℤ), L'.length ≤ (L.length + 1) / 2 →
          Seg μ' a' L' → a' + L'.length ≤ fr →
          Meets lim P pSort (d + 1) [L'.length, a', fr] μ' (sortTime L'.length) fun _ => Sorted μ' a' fr L' :=
        fun a' L' μ' hle hseg' haf' =>
          ih L'.length (by omega) hseg' haf' (by omega) rfl (d + 1)
            (by have := Nat.clog_mono_right 2 hle; omega)
      generalize (L.length + 1) / 2 = h at *
      have hl₁ : (L.take h).length = h := by simp; omega
      have hl₂ : (L.drop h).length = L.length - h := by simp
      light_call hhalf with _ μ₀ ⟨rfl, hμ₀⟩; obtain rfl : μ = μ₀ := hμ₀.symm
      have hs₁ := ih_call a (L.take h) μ (by omega) (hseg.take h) (by omega); rw [hl₁] at hs₁
      light_call hs₁ with _ μ₁ ⟨⟨S₁, hS₁, hP₁, hO₁⟩, hk₁⟩
      have hseg₂ : Seg μ₁ (a + h) (L.drop h) :=
        (hseg.drop h).congr fun i hi => hk₁ _ ⟨by omega, Or.inr (by omega)⟩
      have hs₂ := ih_call (a + h) (L.drop h) μ₁ (by omega) hseg₂ (by omega); rw [hl₂] at hs₂
      light_call hs₂ with _ μ₂ ⟨⟨S₂, hS₂, hP₂, hO₂⟩, hk₂⟩
      have hlS₁ := hP₁.length_eq; have hlS₂ := hP₂.length_eq
      have hS₁' : Seg μ₂ a S₁ := hS₁.congr fun i hi => hk₂ _ ⟨by omega, Or.inl (by omega)⟩
      unfold sortJoin
      have hm := merge_meets (d := d + 1) C.merge (a := a) (b := a + h) (dst := fr) (l := S₁) (r := S₂)
        ⟨hw, hS₁', hS₂, by omega, by omega, by omega, .inl (by omega), .inl (by omega)⟩
      rw [hlS₁, hl₁, hlS₂, hl₂, show h + (L.length - h) = L.length by omega] at hm
      light_call hm with _ μ₃ ⟨hseg₃, hk₃⟩
      light_call (copy_meets C.copy (src := fr) (dst := a) (n := L.length) hw (by omega) (by omega) (by omega))
        with _ μ₄ ⟨hcopy, hk₄⟩
      have hlm : (S₁.merge S₂).length = L.length := by rw [List.length_merge]; omega
      refine ⟨⟨S₁.merge S₂, fun i hi => (hcopy i (by omega)).trans (hseg₃ i hi),
        (List.merge_perm_append _).trans ((hP₁.append hP₂).trans (by rw [List.take_append_drop])),
        hO₁.merge hO₂⟩, fun c hc => ?_⟩
      have := hc.2; change μ₄ c = μ c
      rw [hk₄ c hc.2, hk₃ c (.inl hc.1), hk₂ c ⟨hc.1, by omega⟩, hk₁ c ⟨hc.1, by omega⟩]
    · have : L.length ≤ 1 := by simpa using hc
      match L, this with
      | [], _ => exact .nil
      | [_], _ => exact List.pairwise_singleton _ _

end MergeSort

end Light
