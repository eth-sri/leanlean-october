module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Parameters.Sizes
public import ImprovedExponents.Pipeline.ThinClaim

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp ThreeSumApsp.Spec Light Light.Sec3 Light.Sec4

namespace Proc
abbrev powRS : ℕ := 74
abbrev testRS : ℕ := 75
end Proc

def testRSBody (r s : ℕ) : Stmt :=
  .set 2 (k 0) ;; .set 3 (k 1) ;;
  .while (v 2 <' k s) (.set 3 (v 3 *' v 0) ;; .set 2 (v 2 +' k 1)) ;;
  .set 3 (v 3 +' k 1) ;; .call Proc.powRS [v 1, k r, v 3] 0

def programRS (G : RatParams) (r s : ℕ) : Program :=
  program31 G ++ [powLtBody, testRSBody r s, .skip]

def wordRS (r s N D : ℕ) : ℕ := N ^ s * D + N ^ s + D + r + s + 100

def tTestRS (r s : ℕ) : ℕ := 12 * s + 16 * r + 40

theorem length_program31 (G : RatParams) : (program31 G).length = 74 := rfl

theorem programRS_at (G : RatParams) (r s : ℕ) :
    (programRS G r s)[Proc.powRS]? = some powLtBody ∧
      (programRS G r s)[Proc.testRS]? = some (testRSBody r s) := by
  refine ⟨?_, ?_⟩ <;>
  · rw [programRS, List.getElem?_append_right (by norm_num [length_program31]), length_program31]; rfl

theorem testRS_meets {lim : Limits} {P : Program} {d : ℕ} (r s : ℕ)
    (hP : P[Proc.testRS]? = some (testRSBody r s)) (hpow : P[Proc.powRS]? = some powLtBody)
    (hd : d + 1 ≤ lim.depth) (N D : ℕ) (hN : 1 ≤ N) (hD : 1 ≤ D)
    (hword : ((wordRS r s N D : ℕ) : ℤ) ≤ lim.word) (μ : ℕ → ℤ) :
    Meets lim P Proc.testRS d [N, D] μ (tTestRS r s) fun r' μ' =>
      μ' = μ ∧ ((r' = 1 ∧ D ^ r ≤ N ^ s) ∨ (r' = 0 ∧ N ^ s < D ^ r)) := by
  refine .of_body hP ?_
  unfold wordRS at hword; push_cast at hword
  have hNsD : (0 : ℤ) ≤ (N : ℤ) ^ s * D := by positivity
  have hNs : (0 : ℤ) ≤ (N : ℤ) ^ s := by positivity
  unfold testRSBody tTestRS
  light_set (0 : ℕ)
  light_set (1 : ℕ)
  refine Ends.next _ (Ends.whileBlock
    (fun i σ => σ = ⟨frame [N, D, i, ((N ^ i : ℕ) : ℤ)], μ⟩) s (by simp) ?_ ?_ le_rfl)
    (by simp; omega)
  · rintro i _ hi rfl
    have hleZ : (N : ℤ) ^ i * N ≤ (N : ℤ) ^ s := by
      rw [← pow_succ]; exact_mod_cast Nat.pow_le_pow_right hN hi
    have hpos : (0 : ℤ) ≤ (N : ℤ) ^ i * N := by positivity
    exact ⟨by light_side, by light_side, ⟨by light_side, by light_side⟩,
      by simp [update_frame_setLocal, pow_succ]⟩
  · rintro _ rfl
    refine ⟨by light_side, by light_side, ?_⟩
    light_set (N ^ s + 1 : ℕ)
    refine Ends.callTo (powLt_meets (lim := lim) (P := P) (d := d + 1) (μ := μ)
      (g := D) (e := r) (t := N ^ s + 1) hpow hD (by push_cast; nlinarith))
      (fun r' μ' ⟨hr', hμ'⟩ => ⟨hμ', ?_⟩) (hT := by simp; omega)
    simp only [frame, setLocal, List.getD_cons_zero, hr']
    split_ifs <;> [exact Or.inl ⟨rfl, by omega⟩; exact Or.inr ⟨rfl, by omega⟩]

theorem wordRS_poly (r s N D : ℕ) :
    wordRS r s N D ≤ 2 ^ (8 + r + s) * ((N + 1) * (D + 1)) ^ (s + 1) := by
  set Q := (N + 1) * (D + 1) with hQ
  have hQ1 : 1 ≤ Q := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hNQ : N ≤ Q := by nlinarith
  have hDQ : D ≤ Q := by nlinarith
  have hQp : 1 ≤ Q ^ (s + 1) := Nat.one_le_pow _ _ hQ1
  have hNs : N ^ s ≤ Q ^ (s + 1) :=
    (Nat.pow_le_pow_left hNQ s).trans (Nat.pow_le_pow_right hQ1 (by omega))
  have h1 : N ^ s * D ≤ Q ^ (s + 1) :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left hNQ s) hDQ).trans_eq (pow_succ Q s).symm
  have h2 : D ≤ Q ^ (s + 1) := hDQ.trans (Nat.le_self_pow (by omega) Q)
  have hpow : 2 ^ (8 + r + s) = 256 * 2 ^ (r + s) := by rw [add_assoc, pow_add]; norm_num
  have := Nat.lt_two_pow_self (n := r + s)
  unfold wordRS; rw [hpow]; nlinarith [Nat.one_le_two_pow (n := r + s)]

def regimeRS (r s : ℕ) : RegimeTest where
  Reg N D := D ^ r ≤ N ^ s
  proc := Proc.testRS
  body := testRSBody r s
  aux P := P[Proc.powRS]? = some powLtBody
  aux_append _ Q h := getElem?_append_of_eq_some h Q
  time := tTestRS r s
  word := wordRS r s
  word_poly := ⟨8 + r + s, s + 1, wordRS_poly r s⟩
  meets haux hP hd N D hN hD hword μ :=
    (testRS_meets r s hP haux hd N D hN hD hword μ).mono le_rfl fun _ _ h =>
      ⟨h.1, h.2.imp id fun h' => ⟨h'.1, by omega⟩⟩

def FitsRS (G : RatParams) (r s : ℕ) : Prop :=
  ∀ N D₀ : ℕ, D₀ ^ r ≤ N ^ s → G.m₀ ≤ logFour D₀ → Hyp30 (parOf G N D₀) (switchOf31 G D₀)

theorem thinClaimRS_of_offlineWithinT {P : Program} {G : RatParams} {O : OfflineRoutine}
    {pAll r s : ℕ} {ε γ q : ℝ} (hr : 1 ≤ r) (hfit : ∀ N D : ℕ, D ^ r ≤ N ^ s → O.Ok N D)
    (hP : ∃ Q, P = programRS G r s ++ Q) (hall : P[pAll]? = some (allBody Proc.testRS O.proc))
    (hoff : P[O.proc]? = some O.body) (hauxO : O.aux P) (hε : ε ≤ (s : ℝ) / r)
    (h : OfflineWithinT O.time ε γ q) : ThinClaim lightModel ε γ q := by
  obtain ⟨Q, rfl⟩ := hP
  obtain ⟨hpow, htest⟩ := programRS_at G r s
  exact thinClaimR_of_offlineWithin (R := regimeRS r s) hfit hall
    (getElem?_append_of_eq_some htest Q) (getElem?_append_of_eq_some hpow Q) hoff hauxO
    (by rw [programRS, List.append_assoc]; exact at_base58 rfl _)
    (fun _ _ hN _ hDN => pow_le_pow_of_le_rpow hr hε hN hDN) h

end ImprovedExponents
