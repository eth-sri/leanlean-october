module

public import OAI.NumberTheory.DirichletL.Inversion.InitialCanonicalStateSource

public section

namespace OAI.SevenEighths.InverseInitialCanonicalState

open CompletedGauss ConcreteTraceCRT InverseMoment InverseInitialArithmetic InverseInitialQuotientGeometry InverseInitialProfile InverseInitialEnergyCallerState InverseInitialEnergyCallerWindows

local notation "O"=>ActualEisensteinCubic.O

variable {ι:Type*}[DecidableEq ι](p:ι→O)(hp:∀i,p i≠0)
  [∀i,(Ideal.span {p i}).IsMaximal]

include hp in

theorem actual_window_state
    (hpr:∀i,λ₀^2∣p i-1)(S:Finset (Source (ι:=ι) 0))
    (ψ)(lo hi:Fin 4→ℝ)
    (hψ:∀i,Function.support (ψ i)⊆Set.Icc (lo i) (hi i))
    (Z D B v θ H η)(hZ:1<Z)(hη:0≤η)
    (hhi:∀i,hi i≤Z^η)(hdlo:Z^(-η)≤lo 1)
    (hdiv:∀x∈S,x.divisor⊆x.common)(hf:∀x∈S,x.frequency≠0)
    {σ }[DecidableEq σ](all assigned)(hassigned:assigned⊆all)
    (q)(z a b:σ→ℝ)(W:σ→ℝ→ℂ)
    (hz:∀i∈all,0≤z i)(hq:∀i∈assigned,q i≠0)
    (hW:∀i∈assigned,Function.support (W i)⊆Set.Icc (a i) (b i))
    (hret:∀i∈assigned,W i ((Ideal.absNorm (Ideal.span {q i}):ℝ)/Z^ z i)≠0)
    (hthreshold: ∏i∈assigned,b i ≤Z^η)
    {t }(ht:t∈quotientSet p (windowSource p S ψ Z D B v θ H))
    (m r τ c₁ c₂)(hD:D=r+assignedCenter all z-2*assignedCenter assigned z)
    (h₁:r+2*assignedCenter all z≤m-c₁)
    (h₂:2*r+8*assignedCenter all z≤3*m-c₂)
    (hc:0≤min c₁ c₂)(hηsmall:η≤min c₁ c₂/100)(hτ:τ≤min c₁ c₂/100)
    (hcut:radialCenter m H θ D B≤4*η+τ)
    (hclip:max 0 (D-B-v)-(D-B-v)≤3*η):
    let N:=max 0 (D-B-v)
    let V:=θ+v+2*η
    let M:=θ+H+2*η
    let j:=assignedElement assigned q
    j*primaryGenerator t≠0 ∧ 0≤N ∧ 0≤V ∧ 0≤M ∧
    0≤fullPunctureWidth Z t j ∧
    ‖eisEmbedding (j*primaryGenerator t)‖^2=Z^ fullPunctureWidth Z t j ∧
    CanonicalMargins (N+V) M (fullPunctureWidth Z t j)
      (assignedCenter (all\assigned) z+η) (min c₁ c₂/2) ∧
    N+V≤r+assignedCenter all z+7*η ∧
    M≤r+assignedCenter all z+7*η ∧
    N+V-(N+(θ+v))=2*η := by
  dsimp only
  have hP: -2*η≤B-θ:=by
    linarith [(nonempty_radius p hp (retained p S (fun _=>1) (ψ 0) (ψ 1) Z B θ) Z (B-θ) η hZ ⟨t,window_quotient_subset_retained p S ψ Z D B v θ H ht⟩ (retained_quotient_bound p hp S (fun _=>1) (ψ 0) (ψ 1) (lo 0) (hi 0) (lo 1) (hi 1) Z B θ η (zero_lt_one.trans hZ) (hψ 0) (hψ 1) (hhi 0) hdlo hdiv)).2]
  have hreg:=show 0 ≤ assignedCenter assigned z ∧ 0 ≤ assignedCenter (all\assigned) z ∧ assignedCenter all z - assignedCenter assigned z = assignedCenter (all\assigned) z by
      refine ⟨Finset.sum_nonneg (fun i hi => hz i (hassigned hi)),
        Finset.sum_nonneg (fun i hi => hz i (Finset.mem_sdiff.mp hi).1),?_⟩
      unfold assignedCenter
      linarith [Finset.sum_sdiff hassigned (f := z)]
  obtain ⟨hm,hQ0,hnorm,hQ⟩:=show assignedElement assigned q *primaryGenerator t≠0 ∧ 0≤fullPunctureWidth Z t (assignedElement assigned q) ∧ ‖eisEmbedding (assignedElement assigned q *primaryGenerator t)‖^2=Z^ fullPunctureWidth Z t (assignedElement assigned q) ∧ fullPunctureWidth Z t (assignedElement assigned q)≤B-θ+ assignedCenter assigned z +3*η by
      have hspan:=show Ideal.span { assignedElement assigned q *primaryGenerator t} = t*Ideal.span { assignedElement assigned q } by
          obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
          rw [sourceIdeal_gen p hp hpr]
          simp only [sourceIdeal,Ideal.span_singleton_mul_span_singleton,mul_comm]
      have hm: assignedElement assigned q *primaryGenerator t≠0:=by
        apply Ideal.span_singleton_eq_bot.not.mp
        rw [hspan]
        exact mul_ne_zero (quotientSet_nonzero p hp (windowSource p S ψ Z D B v θ H) t ht) (Ideal.span_singleton_eq_bot.not.mpr (Finset.prod_ne_zero_iff.mpr hq))
      obtain ⟨hn,he⟩:=show 0≤fullPunctureWidth Z t (assignedElement assigned q) ∧ ‖eisEmbedding (assignedElement assigned q *primaryGenerator t)‖^2=Z^ fullPunctureWidth Z t (assignedElement assigned q) by
          have hn:(1:ℝ)≤Ideal.absNorm (Ideal.span { assignedElement assigned q *primaryGenerator t}) := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
              (Ideal.span_singleton_eq_bot.not.mpr hm))
          constructor
          · unfold fullPunctureWidth Real.logb
            exact div_nonneg (Real.log_nonneg hn) (Real.log_pos hZ).le
          · rw [OAI.ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]
            exact (Real.rpow_logb (zero_lt_one.trans hZ) (ne_of_gt hZ)
              (zero_lt_one.trans_le hn)).symm
      exact ⟨hm,hn,he,by
          have hz:=zero_lt_one.trans hZ
          have hpos:0<(Ideal.absNorm (Ideal.span { assignedElement assigned q *primaryGenerator t}):ℝ):=by
            exact_mod_cast Nat.pos_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
              (Ideal.span_singleton_eq_bot.not.mpr hm))
          have hb:(Ideal.absNorm (Ideal.span { assignedElement assigned q *primaryGenerator t}):ℝ)≤Z^(B-θ + assignedCenter assigned z +3*η):=by
            rw [hspan,map_mul,Nat.cast_mul]
            apply (mul_le_mul (retained_quotient_bound p hp S (fun _=>1) (ψ 0) (ψ 1) (lo 0) (hi 0) (lo 1) (hi 1) Z B θ η (zero_lt_one.trans hZ) (hψ 0) (hψ 1) (hhi 0) hdlo hdiv t (window_quotient_subset_retained p S ψ Z D B v θ H ht)) (show (Ideal.absNorm (Ideal.span {assignedElement assigned q}) : ℝ) ≤ Z^(assignedCenter assigned z+η) by
                have hZ := (zero_lt_one.trans hZ)
                apply (show (Ideal.absNorm (Ideal.span {assignedElement assigned q}) : ℝ) ≤ (∏ i ∈ assigned, b i)*Z^ assignedCenter assigned z by
                    simpa only [assignedElement,FiniteGaussPhase.span_finset_prod,map_prod,Nat.cast_prod,
                      Finset.prod_mul_distrib,←Real.rpow_sum_of_pos hZ,assignedCenter] using Finset.prod_le_prod₀ (fun i _ => (Nat.cast_nonneg (Ideal.absNorm (Ideal.span {q i})))) (show ∀ i ∈ assigned, Ideal.absNorm (Ideal.span {q i}) ≤ b i*Z^ z i by
                          intro i hi
                          exact (div_le_iff₀ (Real.rpow_pos_of_pos hZ _)).mp (hW i hi (hret i hi)).2)).trans
                calc
                  _ ≤ _ := mul_le_mul_of_nonneg_right hthreshold (by positivity)
                  _ = _ := by rw [←Real.rpow_add hZ]; ring) (by positivity) (Real.rpow_nonneg hz.le _)).trans_eq
            rw [←Real.rpow_add hz]
            congr 1
            ring
          unfold fullPunctureWidth Real.logb
          apply (div_le_iff₀ (Real.log_pos hZ)).mpr
          simpa only [Real.log_rpow hz] using Real.log_le_log hpos hb⟩
  obtain ⟨x,hx,hxt⟩:=Finset.mem_image.mp ht
  obtain ⟨hV,hM⟩:=live_widths_nonnegative p hp hpr S ψ lo hi hψ Z D B v θ H η hZ hhi
    hx (hf x (Finset.mem_filter.mp hx).1)
  have hmg:=show CanonicalMargins (max 0 (r+ assignedCenter all z -2* assignedCenter assigned z -B-v)+(θ+v+2*η)) (θ+H+2*η) (fullPunctureWidth Z t (assignedElement assigned q)) (assignedCenter all z - assignedCenter assigned z) (3*min c₁ c₂/4) by
      have hG := hreg.1
      have hcut : radialCenter m H θ (r+ assignedCenter all z -2* assignedCenter assigned z) B≤4*η+τ := (by grind)
      have hh:=initial_margins (delta:=max 0 (r+ assignedCenter all z -2* assignedCenter assigned z -B-v)-(r+ assignedCenter all z -2* assignedCenter assigned z -B-v))
        h₁ h₂ hG hP hQ hc (by simp) hηsmall hτ
      have hr:=show θ+H+2*η≤ initialM m r (assignedCenter all z) (assignedCenter assigned z) (B-θ) η τ by
          unfold radialCenter at hcut
          unfold initialM
          linarith
      unfold CanonicalMargins at hh ⊢
      unfold initialF at hh
      grind
  rw [←hD,hreg.2.2] at hmg
  have hactual:CanonicalMargins (max 0 (D-B-v)+(θ+v+2*η)) (θ+H+2*η)
      (fullPunctureWidth Z t (assignedElement assigned q))
      (assignedCenter (all\assigned) z+η) (min c₁ c₂/2):=by
    unfold CanonicalMargins at hmg ⊢
    constructor <;> linarith [hmg.1,hmg.2]
  have hF:max 0 (D-B-v)+(θ+v+2*η)≤r+assignedCenter all z+7*η:=by
    linarith
  exact ⟨hm,le_max_left _ _,hV,hM,hQ0,hnorm,hactual,hF,(show θ+H+2*η≤max 0 (D-B-v)+(θ+v+2*η) by
      have hh:=hactual.1
      grind).trans hF,by ring⟩
