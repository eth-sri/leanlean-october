module

public import ThreeSumApsp.Programs.Sec4.ChoosingParameters.Preprocessing
public import ImprovedExponents.PrunedProgram.Wrapper.Parameters

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ImprovedExponents

theorem pre31P_meets {lim : Limits} {P : Program} {c : ℕ} (G : RatParams)
    (hP : P[Proc.pre31P]? = some (pre31PBody G))
    (hLog : Log4Spec lim P) (hLev : CeilMulSpec lim P Proc.levels31 G.a G.b)
    (hSwi : CeilMulSpec lim P Proc.switch31 G.p G.q) (hPad : PadXSpec lim P)
    (hCopy : CopySpec lim P) (hFill : FillSpec lim P) (hCore : PreCoreSpecP lim P c) :
    PreSpec31P lim P c G := by
  intro N D₀ aX aY fr X Y U μ hin mX mY d hd
  have h : PreInput31 lim G X Y aX aY fr U μ := ⟨hin, mX, mY⟩
  have hlim := hin.lim; have hw := hlim.std.space_le; have h100 := hlim.std.const_le
  have hfr3 := add_three_le_structEnd G N D₀ fr; have hsp := hlim.space; have hm₀word := hlim.m0word
  have hmword : (logFour D₀ : ℤ) ≤ lim.word := by
    have : logFour D₀ ≤ G.a * logFour D₀ := Nat.le_mul_of_pos_left _ (by have := G.hc; omega)
    exact le_trans (by exact_mod_cast (by omega :
      logFour D₀ ≤ G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q)) hlim.mword
  refine ⟨pre31PBody G, hP, ?_⟩
  unfold pre31PBody
  refine Ends.callToThen (hLog D₀ (fr + 2) μ (by omega) hlim.pow hmword _ (by omega)) ?_
    (hT := by simp [tPre31P, logFour]; omega)
  rintro _ _ ⟨rfl, rfl⟩
  refine Ends.iteLast (fun hsmall => ?_) (fun hlarge => ?_) (hT := by simp [tPre31P, logFour]; omega)
  · have hm : logFour D₀ < G.m₀ := by simpa [logFour] using hsmall
    have htop : structEnd G N D₀ fr - fr = 3 := by rw [structEnd_small hm]; omega
    have hkept : SameOn (· < fr) μ (Function.update (Function.update μ (fr + 2) ((D (logFour D₀) : ℕ) : ℤ)) fr 0) :=
      fun b (hb : b < fr) => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact Ends.storeTo fr 0 ⟨⟨mX.congr_below hkept hin.belowX, mY.congr_below hkept hin.belowY,
        fun _ => Function.update_self .., fun hm' => absurd hm' (by omega)⟩,
      by rw [htop]; exact (SameOn.refl.write (by omega) _).write (by omega) _⟩
      (hT := by simp [tPre31P, logFour]; omega)
  · have hm : G.m₀ ≤ logFour D₀ := by simpa [logFour] using hlarge
    have hpad : Ends lim P d prePad31
        ⟨frame [N, D₀, aX, aY, fr, logFour D₀], Function.update μ (fr + 2) ((D (logFour D₀) : ℕ) : ℤ)⟩
        (tPrePad31 G N D₀) (Padded31 G X Y aX aY fr μ) := by
      have A := h.areas hm
      unfold prePad31 tPrePad31 Padded31 paddedXAt paddedYAt; rw [A.base]
      generalize D (logFour D₀) = F at A ⊢; generalize (F - D₀) * N = R at A ⊢
      obtain ⟨μ₁, hμ₁⟩ : ∃ μ₁, μ₁ = Function.update μ (fr + 2) ((F : ℕ) : ℤ) := ⟨_, rfl⟩
      rw [← hμ₁]; obtain ⟨-, hR, hb0, hb0lt, hDF, hrows, hFN⟩ := A
      have hD := hin.one_le_D; have hbX := hin.belowX; have hbY := hin.belowY
      have hRZ : ((F : ℤ) - D₀) * N = R := by rw [hR]; push_cast [Nat.cast_sub hDF]; rfl
      have hread : μ₁ (fr + 2) = F := by rw [hμ₁]; exact Function.update_self ..
      have hout₁ : SameOutside μ μ₁ (fr + 2) 1 := hμ₁ ▸ SameOn.refl.write (by omega) _
      have hkept₁ : ∀ b < fr, μ₁ b = μ b := fun b hb => hout₁ b (.inl (by omega))
      have haddr : ((fr : ℤ) + 2).toNat = fr + 2 := by omega
      light_set F using haddr, hread
      light_call (hLev (logFour D₀) μ₁ hlim.wordL _ (by omega)) with _ μ₁ ⟨rfl, rfl⟩
      light_call (hSwi (logFour D₀) μ₁ hlim.wordT _ (by omega)) with _ μ₁ ⟨rfl, rfl⟩
      light_set (fr + 3 : ℕ); light_set (N * F : ℕ)
      light_set (fr + 3 + N * F : ℕ); light_set (fr + 3 + N * F + N * F : ℕ)
      light_call (hPad N D₀ F aX (fr + 3) X μ₁ hDF (by omega) (mX.congr_below hkept₁ hbX)
        (by omega) (by omega) _ (by omega)) with - μ₂ ⟨hpadX, hout₂⟩
      light_call (hCopy aY (fr + 3 + N * F) (D₀ * N) μ₂ (by omega) (by omega) (by omega)
        (.inl (by omega)) _ (by omega)) with - μ₃ ⟨hcopy, hout₃⟩
      light_call (hFill (fr + 3 + N * F + D₀ * N) R 0 μ₃ (by omega) (by omega) _
        (by omega)) using hRZ with r μ₄ ⟨hfill, hout₄⟩
      exact ⟨r, μ₄, rfl,
        hpadX.congr fun b _ hb => by rw [hout₄ b (.inl (by omega)), hout₃ b (.inl (by omega))],
        matAt_padInnerRows (mY.congr_below hkept₁ hbY)
          (fun i hi => by rw [hout₄ _ (.inl (by omega)), hcopy i hi, hout₂ _ (.inl (by omega))]) (hR ▸ hfill),
        fun b hb => by rw [hout₄ b (by omega), hout₃ b (by omega), hout₂ b (by omega), hout₁ b (by omega)]⟩
    refine Ends.next (tPrePad31 G N D₀) (hpad.mono le_rfl fun _ ⟨r, μ₄, hst, mX', mY', hout₄⟩ => ?_)
      (by simp only [tPre31P, tPrePad31, ite_eq_right (not_lt.mpr hm)]; simp [logFour]; omega)
    rw [hst]
    have hb0 := (h.areas hm).base; have hb0lt := (h.areas hm).base_lt
    have hb0top := G.blockAt_lt_blockEnd N D₀ fr
    refine (?_ : Ends lim P d _ _ (tPreCoreP c (parOf G N D₀) (switchOf31 G D₀) + 60) _).mono
      (by simp only [tPre31P, tPrePad31, ite_eq_right (not_lt.mpr hm)]; simp [logFour]; omega) fun _ h => h
    light_call (hCore (parOf G N D₀) (switchOf31 G D₀) (logFour_le_levels G N D₀) (paddedXAt fr)
      (paddedYAt N D₀ fr) (blockAt N D₀ fr) _ _ U μ₄ (G.t_le _) (hlim.large hm)
      (abs_padInnerCols_le hin.absX hin.zero_le_U) (abs_padInnerRows_le hin.absY hin.zero_le_U) mX' mY'
      (by change fr + 3 + N * D (logFour D₀) ≤ _; omega)
      (by change fr + 3 + N * D (logFour D₀) + D (logFour D₀) * N ≤ _; rw [Nat.mul_comm (D (logFour D₀)) N]; omega) _
      (by change d + 1 + (G.L (logFour D₀) + 6) ≤ _; omega)) using parOf, switchOf31, Sec2.Par.D
      with - μ₅ ⟨hDS, hout₅⟩
    have hout₅ : SameOutside μ₄ μ₅ (blockAt N D₀ fr) (G.blockEnd N D₀ fr - blockAt N D₀ fr) := hout₅
    light_store (fr + 1) (blockAt N D₀ fr); light_store fr 1
    have hsame : SameOutside μ μ₅ fr (structEnd G N D₀ fr - fr) := by
      rw [structEnd_large hm]; exact fun b hb => (hout₅ b (by omega)).trans (hout₄ b (by omega))
    dsimp only
    have hkept : SameOn (· < fr) μ (Function.update (Function.update μ₅ (fr + 1) (blockAt N D₀ fr)) fr 1) :=
      fun b (hb : b < fr) => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hsame b (.inl hb)]
    exact ⟨⟨mX.congr_below hkept hin.belowX, mY.congr_below hkept hin.belowY,
        fun hm' => absurd hm (by omega),
        fun _ => ⟨Function.update_self .., by rw [Function.update_of_ne (by omega), Function.update_self],
          dsReadyP_congr hDS fun a ha => by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩⟩,
      (hsame.write (by omega) _).write (by omega) _⟩

end Light.Sec4
