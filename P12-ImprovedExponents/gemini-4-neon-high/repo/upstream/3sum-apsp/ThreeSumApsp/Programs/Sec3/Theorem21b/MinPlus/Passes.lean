module

public import ThreeSumApsp.Lang.Calls
public import ThreeSumApsp.Lang.Lib.Pass

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

def addcBody : Stmt := pass 4 (v 0) (v 3) (M (v 2 +' v 4) +' v 1)

def bumpBody : Stmt := pass 4 (v 0) (v 3) (M (v 3 +' v 4) +' v 1 *' (k 1 -' M (v 2 +' v 4)))

theorem addc_meets {p : ℕ} (hp : P[p]? = some addcBody) {μ : ℕ → ℤ} {src len : ℕ} {L : List ℤ}
    (x : ℤ) (dst : ℕ) (hL : Seg μ src L) (hlen : L.length = len) (hsep : Apart src len dst len)
    (hlim : (lim.space : ℤ) ≤ lim.word ∧ src + len ≤ lim.space ∧ dst + len ≤ lim.space)
    (hfits : ∀ y ∈ L, |y + x| ≤ lim.word) :
    Meets lim P p d [(len : ℤ), x, src, dst] μ (19 * len + 6) fun _ μ' =>
      Seg μ' dst (L.map (· + x)) ∧ SameOutside μ μ' dst len := by
  subst hlen; obtain ⟨hw, hsrc, hdst⟩ := hlim
  set f : ℕ → ℤ := fun i => L.getD i 0 + x with hf
  have hfi : ∀ i (hi : i < L.length), f i = L[i] + x := fun i hi => by rw [hf]; simp only [List.getD_eq_getElem _ _ hi]
  refine .of_body hp (Ends.pass f (fun j hj => ?_) (by
      dsimp only
      exact ⟨fun i hi => by have hi' : i < L.length := (by simpa using hi); rw [wrote_done hi', List.getElem_map, hfi i hi'],
        sameOutside_wrote le_rfl⟩) hw hdst rfl rfl)
  have hread : wrote μ dst f j (src + j) = L[j] := (wrote_rest (by omega)).trans (hL j hj)
  have hfitsj := abs_le.1 (hfits _ (List.getElem_mem hj))
  rw [update_frame_setLocal]; simp [Limits.Addr, abs_le, hread, hfi j hj]; omega

theorem bump_meets {p : ℕ} (hp : P[p]? = some bumpBody) {μ : ℕ → ℤ} {fl lo len : ℕ} {F L : List ℤ}
    {V : ℤ} (x : ℤ) (hF : Seg μ fl F) (hL : Seg μ lo L) (hlen : F.length = len ∧ L.length = len)
    (hsep : Apart fl len lo len)
    (hlim : (lim.space : ℤ) ≤ lim.word ∧ fl + len ≤ lim.space ∧ lo + len ≤ lim.space)
    (hflag : ∀ f ∈ F, f = 0 ∨ f = 1) (hle : AbsLe L V) (hfits : |x| + V ≤ lim.word ∧ 1 ≤ lim.word) :
    Meets lim P p d [(len : ℤ), x, fl, lo] μ (30 * len + 6) fun _ μ' =>
      Seg μ' lo (List.zipWith (fun l f => l + x * (1 - f)) L F) ∧ SameOutside μ μ' lo len := by
  obtain ⟨lF, lL⟩ := hlen; obtain ⟨hw, hfl, hlo⟩ := hlim
  set f : ℕ → ℤ := fun i => L.getD i 0 + x * (1 - F.getD i 0) with hf
  have hfi : ∀ i (hF : i < F.length) (hL : i < L.length), f i = L[i] + x * (1 - F[i]) := fun i hF hL => by
    rw [hf]; simp only [List.getD_eq_getElem _ _ hF, List.getD_eq_getElem _ _ hL]
  refine .of_body hp (Ends.pass f (fun j hj => ?_) (by
      dsimp only
      exact ⟨seg_wrote (by simp [lF, lL]) fun i hi => by rw [List.getElem_zipWith, hfi],
        sameOutside_wrote le_rfl⟩) hw hlo rfl rfl)
  have hreadF : wrote μ lo f j (fl + j) = F[j] := (wrote_rest (by omega)).trans (hF j (by omega))
  have hreadL : wrote μ lo f j (lo + j) = L[j] := (wrote_rest (by omega)).trans (hL j (by omega))
  have hentry := abs_le.1 (hle.getElem (i := j) (by omega)); have hx := abs_le.1 (le_refl |x|)
  rw [update_frame_setLocal]
  rcases hflag _ (List.getElem_mem (show j < F.length by omega)) with h | h <;>
    (simp [Limits.Addr, abs_le, -abs_mul, hreadF, hreadL, hfi j (by omega) (by omega), h]; omega)

end Light.Sec3
