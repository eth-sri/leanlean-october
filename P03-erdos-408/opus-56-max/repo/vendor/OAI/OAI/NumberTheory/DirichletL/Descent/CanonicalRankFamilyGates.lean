module

public import OAI.NumberTheory.DirichletL.Descent.CanonicalRankPuncture
public import OAI.NumberTheory.DirichletL.Descent.CanonicalRankMonotone

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.InverseMoment

open ActualEisensteinCubic CanonicalCoefficientClass InverseTerminalWidths ConcretePrimeRowBridge

local notation "O"=>ActualEisensteinCubic.O

theorem actual_rank_family_gates (q)(base)
    (hbase:∀x,‖base x‖≤1)(hperiod:FactorsModulo (fixedBaseConductor q) base):
    ∀Ψ,IsBaseRayTwist base Ψ→
      (∀x,‖Ψ x‖≤1) ∧ FactorsModulo (fixedBaseConductor q) Ψ := by
  intro Ψ hΨ
  exact ⟨hΨ.norm_le hbase,by
      intro x y hxy
      rcases hΨ with rfl|⟨χ,rfl⟩
      · exact hperiod x y hxy
      · simp only [MonoidHom.mul_apply]
        rw [hperiod x y hxy]
        congr 1
        exact RayFourExpansion.rayCharacter_eq_of_mod_four χ x y
          (Ideal.mem_span_singleton.mp (Ideal.mul_le_right hxy))⟩

theorem actual_rank_state_gates (m:O)(hm:m≠0)(Z N V M Q z c L)
    (hZ:1<Z)(hN:0≤N)(hV:0≤V)(hM:0≤M)(hQ:0≤Q)(hz:0≤z)(hc:0≤c)
    (hcap:N+V≤L)(hmargin:CanonicalMargins (N+V) M Q z c)
    (hn:‖ConcreteTraceCRT.eisEmbedding m‖^2=Z^Q):
    N≤L ∧ V≤L ∧ M≤N+V ∧ Q≤L ∧ z≤L ∧
      normWidth Z (Ideal.span {m})=Q ∧
      CanonicalMargins (N+V) M (normWidth Z (Ideal.span {m})) z c ∧
      Ideal.absNorm (Ideal.span {m}) ≤Z^L ∧
      Ideal.absNorm (Ideal.span {m}:Ideal O).radical ≤Z^Q := by
  have hfirst:=hmargin.1
  have hQcap:Q≤L:=by linarith
  have he:=show normWidth Z (Ideal.span {m})=Q by
      rw [eisEmbedding_norm_sq_eq_absNorm_span] at hn
      rw [normWidth,hn,Real.logb_rpow (zero_lt_one.trans hZ) (ne_of_gt hZ)]
  refine ⟨by linarith,by linarith,by linarith,hQcap,by linarith,he,?_,?_,?_⟩
  · grind
  · rw [eisEmbedding_norm_sq_eq_absNorm_span] at hn
    rw [hn]
    exact Real.rpow_le_rpow_of_exponent_le hZ.le hQcap
  · simpa only [he] using show (Ideal.absNorm (Ideal.span {m}:Ideal O).radical:ℝ)≤Z^ normWidth Z (Ideal.span {m}) by
      have hi := Ideal.span_singleton_eq_bot.not.mpr hm
      unfold normWidth
      rw [Real.rpow_logb (by linarith) (ne_of_gt hZ) (actual_ideal_norm_pos _ hi)]
      exact_mod_cast Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hi))
            (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)

theorem canonical_rank_subslots {ι σ }[DecidableEq ι][DecidableEq σ]
    (p:ι→O)(hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal]
    (hcop:Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
    (hg:∀i,goodLambda∉Ideal.span {p i})
    (pool:Finset ι)(base:O→*ℂ)(slots subslots:Finset σ)(lists:σ→Finset ι)(a)
    (W)(Z M F z c eps A)(K degree)(hsub:subslots⊆slots)
    (h:CanonicalRankMoments p hp hcop hg pool base slots lists a W Z M F z c eps A K degree):
    CanonicalRankMoments p hp hcop hg pool base subslots lists a W Z M F z c eps A K degree := by
  intro Ψ hΨ m hm N V Mr Qwidth hN hV hM hQ hMc hFc hmargin hnorm ss hss labels hlabels s
  exact h Ψ hΨ m hm N V Mr Qwidth hN hV hM hQ hMc hFc hmargin hnorm ss
    (hss.trans hsub) labels hlabels s
