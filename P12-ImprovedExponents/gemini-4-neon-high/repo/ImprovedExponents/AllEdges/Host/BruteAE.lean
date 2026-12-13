module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Witnesses.BruteForce
public import ImprovedExponents.AllEdges.Task

@[expose] public section

namespace ImprovedExponents.AllEdges

open Light Light.Sec3 Light.Sec3.Brute ThreeSumApsp ThreeSumApsp.Spec

def bruteAEBody (pScan : ℕ) : Stmt :=
  Stmt.for VtxA (v Size)
    (Stmt.for VtxB (v Size)
      (.call pScan [v AdrAB, v AdrBC, v AdrAC, v Size, v VtxA, v VtxB, k 0, v Size] Res ;;
       .store (v Free +' v VtxA *' v Size +' v VtxB) (v Res))) ;;
  .set 0 (v Free)

def tBruteAE (n : ℕ) : ℕ := 110 * n ^ 3 + 100

theorem bruteAE_meets {lim : Limits} {P : Program} {d p pScan : ℕ}
    (hB : P[p]? = some (bruteAEBody pScan)) (hP : P[pScan]? = some scanBody)
    (x : TriInst) (μ : ℕ → ℤ) (fr : ℕ) (hpre : x.Pre μ fr)
    (hok : (bruteNeed x.n x.U).Ok lim fr d) (hlim : fr + x.n * x.n ≤ lim.space) :
    Meets lim P p d [x.n, x.U, x.ab, x.bc, x.ac, fr] μ (tBruteAE x.n) fun r μ' =>
      r = fr ∧ Seg μ' fr (aeFlags x.n x.AB x.BC x.AC) ∧ Kept μ μ' fr := by
  refine Meets.of_body hB ?_
  have C := hpre.weights hok; light_facts C C.arrAB C.arrBC C.arrAC
  have hd : d < lim.depth := hok.depth
  have hfr := hpre.belowAB; have hfr' := hpre.belowBC; have hfr'' := hpre.belowAC
  have hn : x.n ≤ lim.space :=
    (Nat.le_mul_of_pos_left _ hpre.n_pos).trans ((Nat.le_add_left _ _).trans C.arrAB.below)
  let mem : ℕ → ℕ → ℤ := fun q => wrote μ fr (fun q => (aeFlags x.n x.AB x.BC x.AC).getD q 0) q
  have htime : x.n * (1 + (x.n * (24 * x.n + 67) + 6) + 7) + 8 ≤ tBruteAE x.n := by
    have hsq : x.n ^ 2 ≤ x.n ^ 3 := Nat.pow_le_pow_right hpre.n_pos (by omega)
    have hlin : x.n ≤ x.n ^ 3 := Nat.le_self_pow (by omega) x.n
    rw [show x.n * (1 + (x.n * (24 * x.n + 67) + 6) + 7) = 24 * x.n ^ 3 + 67 * x.n ^ 2 + 14 * x.n by ring,
      tBruteAE]; omega
  unfold bruteAEBody
  refine Ends.next _ (Ends.for (fun a σ => ∃ b r, σ = ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, fr, a, b,
    0, r], mem (a * x.n)⟩) x.n (x.n * (24 * x.n + 67) + 6)
    ?start ?round ?done ?bound (hT := le_rfl)) (by simp; omega)
  case start =>
    refine ⟨0, 0, ?_⟩; simp only [mem, Nat.zero_mul, wrote_zero]
    simpa [update_frame_setLocal] using
      (frame_append_zeros [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, fr, 0] 3).symm
  case bound => rintro a _ - - ⟨b, r, rfl⟩; simp
  case round =>
    rintro a _ ha - ⟨b₀, r₀, rfl⟩
    refine Ends.for (fun b σ => ∃ r, σ = ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, fr, a, b, 0, r],
      mem (a * x.n + b)⟩) x.n (tScan x.n + 24)
      ⟨r₀, by simp [update_frame_setLocal]⟩ ?inRound
      (by rintro _ - ⟨r, rfl⟩; exact ⟨by simp, x.n, r, by rw [Nat.add_mul, Nat.one_mul]; simp [update_frame_setLocal]⟩)
      (by rintro b _ - - ⟨r, rfl⟩; simp) (hT := by simp [tScan]; ring_nf; omega)
    case inRound =>
      rintro b _ hb - ⟨r, rfl⟩
      have C' : Weights lim (mem (a * x.n + b)) x.ab x.bc x.ac x.n x.U x.AB x.BC x.AC :=
        { C with arrAB := C.arrAB.keep fun _ _ => wrote_rest (by omega)
                 arrBC := C.arrBC.keep fun _ _ => wrote_rest (by omega)
                 arrAC := C.arrAC.keep fun _ _ => wrote_rest (by omega) }
      have hidx : a * x.n + b < x.n * x.n := Nat.mul_add_lt_mul ha hb
      light_call (scan_meets hP C' ha hb (c0 := 0) (Nat.zero_add x.n).le) with _ _ ⟨rfl, rfl⟩
      rw [flag_eq_bit]
      refine Ends.storeTo (fr + (a * x.n + b) : ℕ) (bit (scanHit x.n x.AB x.BC x.AC a b 0 x.n))
        ⟨by simp, bit (scanHit x.n x.AB x.BC x.AC a b 0 x.n), ?_⟩
      simp only [update_frame_setLocal, State.mk.injEq, mem]
      exact ⟨by simp, by rw [← Nat.add_assoc (a * x.n), ← wrote_succ, aeFlags_getD_eq_bit_scanHit _ _ _ ha hb]⟩
  case done =>
    rintro _ - ⟨b, r, rfl⟩
    refine Ends.setTo fr ⟨by simp, fun q hq => ?_, fun y hy => (wrote_rest (Or.inl hy) : mem _ y = _)⟩
      (by simp) (by simp; omega)
    rw [length_aeFlags] at hq; change mem (x.n * x.n) (fr + q) = _
    dsimp only [mem]; rw [wrote_done hq, List.getD_eq_getElem]

end ImprovedExponents.AllEdges
