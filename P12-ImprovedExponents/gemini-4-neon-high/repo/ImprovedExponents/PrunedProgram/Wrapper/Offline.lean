module

public import ImprovedExponents.PrunedProgram.Wrapper.Preprocessing

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ImprovedExponents

open Offline32 in
def offline32PBody : Stmt :=
  .call Proc.pre31P [v Size, v Dim, v MatX, v MatY, v Free] Res ;;
  .for Pos (v Count) offlineAsk32

def OfflineSpec32P (lim : Limits) (P : Program) (c : ℕ) (G : RatParams) : Prop :=
  ∀ (N D₀ aX aY aI aJ out fr : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ)
    (U : ℤ) (u : ℤ) (μ : ℕ → ℤ) (WI WJ : List ℕ),
    Input31 lim G X Y aX aY fr U → OfflineInput32 X Y aX aY aI aJ out fr WI WJ μ →
    ∀ d, d + (G.L (logFour D₀) + 8) ≤ lim.depth → Meets lim P Proc.offline32P d
      [N, D₀, WI.length, u, aX, aY, aI, aJ, out, fr] μ (tOffline32P c G N D₀ WI.length)
      fun _ μ' => Seg μ' out ((WI.zip WJ).map fun q => entryN X Y q.1 q.2) ∧
        ∀ a < fr, (a < out ∨ out + WI.length ≤ a) → μ' a = μ a

theorem offline32P_meets {lim : Limits} {P : Program} {G : RatParams} {c : ℕ}
    (hP : P[Proc.offline32P]? = some offline32PBody)
    (hpre : PreSpec31P lim P c G) (hq : QuerySpec31P lim P G) : OfflineSpec32P lim P c G := by
  intro N D₀ aX aY aI aJ out fr X Y U u μ WI WJ hg hin d hd
  refine ⟨offline32PBody, hP, ?_⟩
  have hw := hg.lim.std.space_le; have hspace := hg.lim.space
  have hfr3 := add_three_le_structEnd G N D₀ fr; have hlen := hin.length_eq
  have hrows := hin.rows_le; have hcols := hin.cols_le; have hout := hin.out_le
  have hzip : (WI.zip WJ).length = WI.length := by simp [hlen]
  refine Ends.callToThen (hpre N D₀ aX aY fr X Y U μ hg hin.matX hin.matY _ (by omega)) ?_
    (hT := by simp [tOffline32P]; omega)
  rintro r μ₁ ⟨hready, hblock⟩
  refine Ends.for (fun i σ => ∃ (r : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame [N, D₀, WI.length, u, aX, aY, aI, aJ, out, fr, i, r], μ'⟩ ∧
      Answered (Ready31P G X Y aX aY fr) (· < fr) out
        ((WI.zip WJ).map fun q => entryN X Y q.1 q.2) μ i μ')
    WI.length (tQuery31 G D₀ + 20) ?start ?round ?done (by rintro i _ - - ⟨_, _, rfl, -⟩; simp)
    (hT := by simp [tOffline32P]; ring_nf; omega)
  case start =>
    exact ⟨r, μ₁, by rw [update_frame_setLocal]; rfl, hready, Seg.nil,
      SameOn.mono hblock fun a ha => Or.inl ha.2⟩
  case done =>
    rintro _ - ⟨_, _, rfl, hinv⟩
    rw [← hzip, ← List.length_map (as := WI.zip WJ) fun q => entryN X Y q.1 q.2] at hinv
    exact ⟨hinv.all, fun a ha hoff => hinv.same a ⟨by simpa [hlen] using hoff, ha⟩⟩
  case round =>
    rintro i _ hi - ⟨r, μ', rfl, hinv⟩
    have hiJ : i < WJ.length := by omega
    have hIN : WI[i] < N := hin.rows_lt _ (List.getElem_mem hi)
    have hJN : WJ[i] < N := hin.cols_lt _ (List.getElem_mem hiJ)
    have hrow : μ' (aI + i) = ((WI[i] : ℕ) : ℤ) :=
      (hinv.read hin.rows (j := i) (by simpa using hi)
        (by rcases hin.out_rows with h | h <;> omega) (by omega)).trans (List.getElem_map _)
    have hcol : μ' (aJ + i) = ((WJ[i] : ℕ) : ℤ) :=
      (hinv.read hin.cols (j := i) (by simpa using hiJ)
        (by rcases hin.out_cols with h | h <;> omega) (by omega)).trans (List.getElem_map _)
    refine Ends.callToThen (hq N D₀ aX aY fr X Y U μ' ⟨WI[i], hIN⟩ ⟨WJ[i], hJN⟩ hg hinv.ready _
      (by omega)) ?_ (ha := by light_side [hrow, hcol])
    rintro _ μ₂ ⟨rfl, hready', hquery⟩
    light_store (out + i) ((X * Y) ⟨WI[i], hIN⟩ ⟨WJ[i], hJN⟩)
    have hcongr : Ready31P G X Y aX aY fr (Function.update μ₂ (out + i) ((X * Y) ⟨WI[i], hIN⟩ ⟨WJ[i], hJN⟩)) :=
      ⟨fun r' c' => by
          have := Nat.mul_add_le_mul r'.isLt (le_refl D₀); have := c'.isLt
          rw [Function.update_of_ne (by rcases hin.out_matX with h | h <;> omega)]; exact hready'.matX r' c',
        fun r' c' => by
          have := Nat.mul_add_le_mul r'.isLt (le_refl N); have := c'.isLt
          rw [Function.update_of_ne (by rcases hin.out_matY with h | h <;> omega)]; exact hready'.matY r' c',
        fun hs => by rw [Function.update_of_ne (by omega)]; exact hready'.small hs,
        fun hl => by
          obtain ⟨h1, h2, h3⟩ := hready'.large hl
          exact ⟨by rw [Function.update_of_ne (by omega)]; exact h1,
            by rw [Function.update_of_ne (by omega)]; exact h2,
            dsReadyP_congr h3 fun a ha => Function.update_of_ne (by unfold blockAt at ha; omega) _ _⟩⟩
    have hval : ((WI.zip WJ).map fun q => entryN X Y q.1 q.2)[i]'(by simpa [hlen] using hi) =
        (X * Y) ⟨WI[i], hIN⟩ ⟨WJ[i], hJN⟩ := by
      rw [List.getElem_map, List.getElem_zip, entryN, dite_eq_left ⟨hIN, hJN⟩]
    have hstep := hinv.step (by simpa [hlen] using hi) hquery (fun _ _ => Or.inl (by omega))
      (fun _ _ => Or.inl (by omega)) (hval.symm ▸ hcongr)
    exact ⟨by simp, _, _, by rw [update_frame_setLocal]; rfl, hval ▸ hstep⟩

end Light.Sec4
