module

public import OAI.NumberTheory.DirichletL.Moments.HeckeWindowEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentExceptionalKernel
open scoped Classical SchwartzMap
open MeasureTheory CenteredMomentSmooth CenteredMomentCauchy FourierBridge

theorem paired_row_triangle {κ : Type*} (rows : Finset κ)
    (w A B : κ → ℂ) (hw : ∀k∈rows,‖w k‖≤1) :
    ‖∑k∈rows,w k*A k*B k‖≤∑k∈rows,‖A k‖*‖B k‖ := by
  refine norm_sum_le _ _ |>.trans <| Finset.sum_le_sum ?_
  intro k hk
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) <| hw k hk) <| norm_nonneg _

theorem common_density_pair {κ α β : Type*}
    (b : 𝒮ℂ) (V : Fin 4 → ℝ → ℂ)
    (rows : Finset κ) (S : Finset α) (T : Finset β)
    (c : κ → α → ℂ) (d : κ → β → ℂ) (u : α → ℝ) (v : β → ℝ)
    (ρ x : κ → ℝ) (η : κ → ℂ)
    (hη : ∀ k ∈ rows, ‖η k‖ ≤ 1)
    (hV₀ : ∀ k ∈ rows, ‖V 0 <| ρ k‖ ≤ 1) (hV₁ : ∀ k ∈ rows, ‖V 1 <| x k‖ ≤ 1)
    (E : ℝ) (_hE : 0 ≤ E) (J : ℕ)
    (henergy : ∀ t : ℝ,
      (∑ k ∈ rows, ‖leftColumn S (c k) (V 2) u t‖ *
        ‖rightColumn T (d k) (V 3) v t‖) ≤ E * (1 + ‖t‖) ^ J) :
    ‖∑ k ∈ rows, η k * ∫ t : ℝ, rowPhase V (ρ k) (x k) t *
      leftColumn S (c k) (V 2) u t * rightColumn T (d k) (V 3) v t * b t‖ ≤
      E * ∫ t : ℝ, (1 + ‖t‖) ^ J * ‖b t‖ := by
  have hrow (k : κ) (hk : k ∈ rows) (t : ℝ) : ‖η k * rowPhase V (ρ k) (x k) t‖ ≤ 1 := by
    rw [norm_mul, rowPhase, norm_mul, norm_mul, norm_mul, logPhase_norm, logPhase_norm, mul_one, mul_one]
    exact mul_le_of_le_one_left (by positivity) (hη k hk) |>.trans
      <| mul_le_of_le_one_left (norm_nonneg _) (hV₀ k hk) |>.trans <| hV₁ k hk
  have hpoint (t : ℝ) :
      ‖∑ k ∈ rows, η k * (rowPhase V (ρ k) (x k) t *
        leftColumn S (c k) (V 2) u t * rightColumn T (d k) (V 3) v t * b t)‖ ≤
        E * ((1 + ‖t‖) ^ J * ‖b t‖) := by
    have hs := paired_row_triangle rows (fun k => η k * rowPhase V (ρ k) (x k) t)
      (fun k => leftColumn S (c k) (V 2) u t) (fun k => rightColumn T (d k) (V 3) v t)
      fun k hk => hrow k hk t
    have he : (∑ k ∈ rows, η k * (rowPhase V (ρ k) (x k) t *
        leftColumn S (c k) (V 2) u t * rightColumn T (d k) (V 3) v t * b t)) =
        (∑ k ∈ rows, η k * rowPhase V (ρ k) (x k) t *
          leftColumn S (c k) (V 2) u t * rightColumn T (d k) (V 3) v t) * b t := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_right (hs.trans <| henergy t) (norm_nonneg _) |>.trans_eq <| by ring
  calc
    _ ≤ ∫ t : ℝ, E * ((1 + ‖t‖) ^ J * ‖b t‖) :=
      le_of_eq_of_le (by
      congr 1
      rw [integral_finsetSum _ fun k _ =>
        paired_columns_integrable b V (ρ k) (x k) S T (c k) (d k) u v <| η k]
      apply Finset.sum_congr rfl
      intro k hk
      rw [integral_const_mul]) <| norm_integral_le_of_norm_le (JointLogSeparation.weighted_schwartz_integrable b J |>.const_mul E) <| Filter.Eventually.of_forall hpoint
    _ = _ := integral_const_mul _ _

theorem whole_kernel_paired_row_estimate (W : 𝒮ℂ) (V : Fin 4 → ℝ → ℂ)
    (M : Fin 4 → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hV : ∀ i y, V i y ≠ 0 → |y| ≤ M i) (A J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∀ {κ α β : Type*} (rows : Finset κ) (S : Finset α) (T : Finset β)
        (c : κ → α → ℂ) (d : κ → β → ℂ) (u : α → ℝ) (v : β → ℝ)
        (ρ x : κ → ℝ) (η : κ → ℂ),
      (∀ k ∈ rows, ‖η k‖ ≤ 1) →
      (∀ k ∈ rows, ‖V 0 <| ρ k‖ ≤ 1) → (∀ k ∈ rows, ‖V 1 <| x k‖ ≤ 1) →
      ∀ E : ℝ, 0 ≤ E →
      (∀ t : ℝ, (∑ k ∈ rows, ‖leftColumn S (c k) (V 2) u t‖ *
        ‖rightColumn T (d k) (V 3) v t‖) ≤ E * (1 + ‖t‖) ^ J) →
      (1 + R) ^ A * ‖∑ k ∈ rows, η k *
        (∑ i ∈ S, ∑ j ∈ T, c k i * star (d k j) *
          wholeKernel W V R (ρ k) (x k) (u i) (v j))‖ ≤ C * E := by
  obtain ⟨C, hC, hs⟩ := whole_product_pair_separation W V M hM hV A J
  refine ⟨C, hC, ?_⟩
  intro R hR κ α β rows S T c d u v ρ x η hη hV₀ hV₁ E hE he
  obtain ⟨b, hb, hi, hm, hp⟩ := hs R hR
  have hid (k : κ) := hb S T (c k) (d k) u v (ρ k) <| x k
  simp_rw [hid]
  have hcs := common_density_pair b V rows S T c d u v ρ x η hη hV₀ hV₁ E hE J he
  change (1 + R) ^ A * ‖∑ k ∈ rows, η k * ∫ t : ℝ,
    rowPhase V (ρ k) (x k) t * leftColumn S (c k) (V 2) u t *
      rightColumn T (d k) (V 3) v t * b t‖ ≤ _
  exact le_trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left hcs <| by positivity) <| by ring) <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hm hE) <| mul_comm _ _

end OAI.SevenEighths.CenteredMomentExceptionalKernel

namespace OAI.SevenEighths.CenteredMomentPlainWindowEnergy
open scoped Classical ContDiff
open MeasureTheory CanonicalQuadraticSieve CenteredMomentRowNorm CenteredMomentHeckeColumnWindow
open HeckeFamily FourierBridge CenteredMomentSmooth

variable {α : Type*} (S : Finset α) (a : α → Eis)

theorem plain_column_integral
    (ha : ∀ i,CanonicalQuadraticSieve.Supported ⟮a i⟯)
    (β : α → ℂ) (τ : Character) (t θ X : ℝ) (hX : 0<X)
    (V : ℝ → ℂ) (hVc : HasCompactSupport V) (hVs : ContDiff ℝ ∞ V) (z : Eis) :
    rowPolynomial S a (fun i => β i*heightCoeff τ t ⟮a i⟯*
      columnPhase V (Real.log <| 𝒩 ⟮a i⟯/X) θ) z=
      ∫ w : ℝ,columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)*
        rowPolynomial S a (fun i => β i*heightCoeff τ (t+2*Real.pi*(w-θ)) ⟮a i⟯) z := by
  have hi (i : α) : Integrable fun w : ℝ => β i*
      (columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)*
        heightCoeff τ (t+2*Real.pi*(w-θ)) ⟮a i⟯)*CanonicalRowCompletion.idealRowHom z ⟮a i⟯ :=
    height_column_integrable V hVc hVs τ _ (ha i).1 t θ X hX |>.const_mul _ |>.mul_const _
  unfold rowPolynomial
  calc
    _ = ∑ i∈S,∫ w : ℝ,β i*
      (columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)*
        heightCoeff τ (t+2*Real.pi*(w-θ)) ⟮a i⟯)*CanonicalRowCompletion.idealRowHom z ⟮a i⟯ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_mul_const,integral_const_mul,← height_column_integral V hVc hVs τ _ (ha i).1 t θ X hX]
      ring
    _ = _ := by
      rw [← integral_finsetSum _ fun i _ => hi i]
      apply integral_congr_ae
      filter_upwards [] with w
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

theorem plain_column_integrable (ha : ∀ i,Supported ⟮a i⟯)
    (β : α → ℂ) (τ : Character) (t θ X : ℝ) (hX : 0<X)
    (V : ℝ → ℂ) (hVc : HasCompactSupport V) (hVs : ContDiff ℝ ∞ V) (z : Eis) :
    Integrable fun w : ℝ => columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)*
      rowPolynomial S a (fun i => β i*heightCoeff τ (t+2*Real.pi*(w-θ)) ⟮a i⟯) z := by
  have hi (i : α) := height_column_integrable V hVc hVs τ _ (ha i).1 t θ X hX |>.const_mul (β i) |>.mul_const
    <| CanonicalRowCompletion.idealRowHom z ⟮a i⟯
  convert integrable_finsetSum S fun i _ => hi i using 1
  funext w
  simp only [rowPolynomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end OAI.SevenEighths.CenteredMomentPlainWindowEnergy

namespace OAI.SevenEighths.CenteredMomentExceptionalWindowPair
open scoped Classical ContDiff
open MeasureTheory

theorem paired_integrals {κ:Type*}(rows:Finset κ)(f g:κ→ℝ→ℂ)
    (hf:∀z∈rows,Integrable (f z))(hg:∀z∈rows,Integrable (g z))
    (a b:ℝ→ℝ)(ha:Integrable a)(hb:Integrable b)
    (_ha0:∀u,0≤a u)(_hb0:∀v,0≤b v)(E:ℝ)(_hE:0≤E)
    (hpair:∀u v,∑z∈rows,‖f z u‖*‖g z v‖≤E*a u*b v):
    (∑z∈rows,‖∫u,f z u‖*‖∫v,g z v‖)≤E*(∫u,a u)*(∫v,b v):=by
  have hinner (u:ℝ):
      (∑z∈rows,‖f z u‖*‖∫v,g z v‖)≤E*a u*(∫v,b v):=by
    calc
      _ ≤ ∫v,∑z∈rows,‖f z u‖*‖g z v‖ :=
        le_of_le_of_eq (Finset.sum_le_sum fun z hz=>mul_le_mul_of_nonneg_left
          (norm_integral_le_integral_norm _) <| norm_nonneg _) <| by
        rw [integral_finsetSum _ fun z hz=>hg z hz |>.norm.const_mul _]
        simp only [integral_const_mul]
      _≤_:=integral_mono
        (integrable_finsetSum rows fun z hz=>hg z hz |>.norm.const_mul _)
        (hb.const_mul _) <| hpair u
      _=_:=integral_const_mul _ _
  calc
    _ ≤ ∫u,∑z∈rows,‖f z u‖*‖∫v,g z v‖ :=
      le_of_le_of_eq (Finset.sum_le_sum fun z hz=>mul_le_mul_of_nonneg_right
        (norm_integral_le_integral_norm _) <| norm_nonneg _) <| by
      rw [integral_finsetSum _ fun z hz=>hf z hz |>.norm.mul_const _]
      simp only [integral_mul_const]
    _≤_:=integral_mono
      (integrable_finsetSum rows fun z hz=>hf z hz |>.norm.mul_const _)
      (ha.const_mul E |>.mul_const _) hinner
    _=_:=by rw [integral_mul_const,integral_const_mul]

end OAI.SevenEighths.CenteredMomentExceptionalWindowPair

namespace OAI.SevenEighths.CenteredMomentExceptionalIndexedWindow
open scoped Classical ContDiff
open MeasureTheory CenteredMomentExceptionalWindowPair CenteredMomentPlainWindowEnergy
open CenteredMomentRowNorm CenteredMomentSmooth CenteredMomentHeckeColumnWindow HeckeFamily
open FourierBridge

theorem indexed_plain_window_pair {κ α β:Type*}
    (rows:Finset κ)(row:κ→Eis)(S:Finset α)(T:Finset β)(a:α→Eis)(b:β→Eis)
    (ha:∀i,CanonicalQuadraticSieve.Supported ⟮a i⟯)
    (hb:∀j,CanonicalQuadraticSieve.Supported ⟮b j⟯)
    (c:κ→α→ℂ)(d:κ→β→ℂ)(τ₁ τ₂:Character)(t₁ t₂ θ₁ θ₂ X Y:ℝ)(hX:0<X)(hY:0<Y)
    (V₁ V₂:ℝ→ℂ)(hc₁:HasCompactSupport V₁)(hc₂:HasCompactSupport V₂)
    (hs₁:ContDiff ℝ ∞ V₁)(hs₂:ContDiff ℝ ∞ V₂)(J₁ J₂:ℕ)(E:ℝ)(hE:0≤E)
    (hpair:∀u v:ℝ,(∑z∈rows,
      ‖rowPolynomial S a (fun i=>c z i*heightCoeff τ₁ (t₁+2*Real.pi*(u-θ₁)) ⟮a i⟯) <| row z‖*
      ‖rowPolynomial T b (fun j=>d z j*heightCoeff τ₂ (t₂+2*Real.pi*(v-θ₂)) ⟮b j⟯) <| row z‖)≤
        E*(1+‖u‖)^J₁*(1+‖v‖)^J₂):
    (∑z∈rows,
      ‖rowPolynomial S a (fun i=>c z i*heightCoeff τ₁ t₁ ⟮a i⟯*
        columnPhase V₁ (Real.log <| 𝒩 ⟮a i⟯/X) θ₁) <| row z‖*
      ‖rowPolynomial T b (fun j=>d z j*heightCoeff τ₂ t₂ ⟮b j⟯*
        columnPhase V₂ (Real.log <| 𝒩 ⟮b j⟯/Y) θ₂) <| row z‖)≤
      E*(∫u:ℝ,(1+‖u‖)^J₁*‖columnDensity V₁ hc₁ hs₁ u‖)*
        (∫v:ℝ,(1+‖v‖)^J₂*‖columnDensity V₂ hc₂ hs₂ v‖):=by
  let f:=fun z:κ=>fun u:ℝ=>columnDensity V₁ hc₁ hs₁ u*logPhase (θ₁-u) (Real.log X)*
    rowPolynomial S a (fun i=>c z i*heightCoeff τ₁ (t₁+2*Real.pi*(u-θ₁)) ⟮a i⟯) (row z)
  let g:=fun z:κ=>fun v:ℝ=>columnDensity V₂ hc₂ hs₂ v*logPhase (θ₂-v) (Real.log Y)*
    rowPolynomial T b (fun j=>d z j*heightCoeff τ₂ (t₂+2*Real.pi*(v-θ₂)) ⟮b j⟯) (row z)
  have hf (z:κ):Integrable <| f z:=plain_column_integrable S a ha (c z) τ₁ t₁ θ₁ X hX V₁ hc₁ hs₁ <| row z
  have hg (z:κ):Integrable <| g z:=plain_column_integrable T b hb (d z) τ₂ t₂ θ₂ Y hY V₂ hc₂ hs₂ <| row z
  have hh:=paired_integrals rows f g (fun z _=>hf z) (fun z _=>hg z)
    (fun u=>(1+‖u‖)^J₁*‖columnDensity V₁ hc₁ hs₁ u‖)
    (fun v=>(1+‖v‖)^J₂*‖columnDensity V₂ hc₂ hs₂ v‖)
    (columnDensity_moments V₁ hc₁ hs₁ J₁) (columnDensity_moments V₂ hc₂ hs₂ J₂)
    (fun u=>by positivity) (fun v=>by positivity) E hE ?_
  · have hfEq (z:κ):
        (∫u:ℝ,f z u)=rowPolynomial S a (fun i=>c z i*heightCoeff τ₁ t₁ ⟮a i⟯*
          columnPhase V₁ (Real.log <| 𝒩 ⟮a i⟯/X) θ₁) (row z):=
        plain_column_integral S a ha (c z) τ₁ t₁ θ₁ X hX V₁ hc₁ hs₁ (row z) |>.symm
    have hgEq (z:κ):
        (∫v:ℝ,g z v)=rowPolynomial T b (fun j=>d z j*heightCoeff τ₂ t₂ ⟮b j⟯*
          columnPhase V₂ (Real.log <| 𝒩 ⟮b j⟯/Y) θ₂) (row z):=
        plain_column_integral T b hb (d z) τ₂ t₂ θ₂ Y hY V₂ hc₂ hs₂ (row z) |>.symm
    simpa only [hfEq,hgEq] using hh
  · intro u v
    simp only [f,g,norm_mul,logPhase_norm,mul_one]
    calc
      _=‖columnDensity V₁ hc₁ hs₁ u‖*‖columnDensity V₂ hc₂ hs₂ v‖*
        (∑z∈rows,
          ‖rowPolynomial S a (fun i=>c z i*heightCoeff τ₁ (t₁+2*Real.pi*(u-θ₁)) ⟮a i⟯) <| row z‖*
          ‖rowPolynomial T b (fun j=>d z j*heightCoeff τ₂ (t₂+2*Real.pi*(v-θ₂)) ⟮b j⟯) <| row z‖):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        ring
      _≤‖columnDensity V₁ hc₁ hs₁ u‖*‖columnDensity V₂ hc₂ hs₂ v‖*
          (E*(1+‖u‖)^J₁*(1+‖v‖)^J₂):=
        mul_le_mul_of_nonneg_left (hpair u v) <| mul_nonneg (norm_nonneg _) <| norm_nonneg _
      _=_:=by ring

end OAI.SevenEighths.CenteredMomentExceptionalIndexedWindow

namespace OAI.SevenEighths.CenteredMomentExceptionalWholeWindow
open scoped Classical ContDiff
open CenteredMomentExceptionalIndexedWindow CenteredMomentRowNorm CenteredMomentSmooth
open CenteredMomentHeckeColumnWindow HeckeFamily

theorem rowPolynomial_factor {α:Type*}(S:Finset α)(a:α→Eis)(c:α→ℂ)(v:ℂ)(z:Eis):
    rowPolynomial S a (v*c ·) z=v*rowPolynomial S a c z:=by
  simp only [rowPolynomial,Finset.mul_sum,mul_assoc]

theorem whole_plain_window_pair {γ α β:Type*}
    (Ds:Finset γ)(μ:γ→ℂ)(rows:Finset Eis)(S:Finset α)(T:Finset β)(a:α→Eis)(b:β→Eis)
    (ha:∀i,CanonicalQuadraticSieve.Supported ⟮a i⟯)
    (hb:∀j,CanonicalQuadraticSieve.Supported ⟮b j⟯)
    (c:γ→α→ℂ)(d:γ→β→ℂ)(τ₁ τ₂:Character)(t₁ t₂ θ₁ θ₂ X Y:ℝ)(hX:0<X)(hY:0<Y)
    (V₁ V₂:ℝ→ℂ)(hc₁:HasCompactSupport V₁)(hc₂:HasCompactSupport V₂)
    (hs₁:ContDiff ℝ ∞ V₁)(hs₂:ContDiff ℝ ∞ V₂)(J₁ J₂:ℕ)(E:ℝ)(hE:0≤E)
    (hpair:∀u v:ℝ,(∑L∈Ds,‖μ L‖*∑z∈rows,
      ‖rowPolynomial S a (fun i=>c L i*heightCoeff τ₁ (t₁+2*Real.pi*(u-θ₁)) ⟮a i⟯) z‖*
      ‖rowPolynomial T b (fun j=>d L j*heightCoeff τ₂ (t₂+2*Real.pi*(v-θ₂)) ⟮b j⟯) z‖)≤
        E*(1+‖u‖)^J₁*(1+‖v‖)^J₂):
    (∑L∈Ds,‖μ L‖*∑z∈rows,
      ‖rowPolynomial S a (fun i=>c L i*heightCoeff τ₁ t₁ ⟮a i⟯*
        columnPhase V₁ (Real.log <| 𝒩 ⟮a i⟯/X) θ₁) z‖*
      ‖rowPolynomial T b (fun j=>d L j*heightCoeff τ₂ t₂ ⟮b j⟯*
        columnPhase V₂ (Real.log <| 𝒩 ⟮b j⟯/Y) θ₂) z‖)≤
      E*(∫u:ℝ,(1+‖u‖)^J₁*‖columnDensity V₁ hc₁ hs₁ u‖)*
        (∫v:ℝ,(1+‖v‖)^J₂*‖columnDensity V₂ hc₂ hs₂ v‖):=by
  have hh:=indexed_plain_window_pair (Ds×ˢrows) (·.2) S T a b ha hb
    (fun x i=>μ x.1*c x.1 i) (fun x j=>d x.1 j) τ₁ τ₂ t₁ t₂ θ₁ θ₂ X Y hX hY
    V₁ V₂ hc₁ hc₂ hs₁ hs₂ J₁ J₂ E hE ?_
  · simpa only [mul_assoc,rowPolynomial_factor,norm_mul,
      Finset.sum_product,Finset.mul_sum,mul_assoc] using hh
  · intro u v
    simpa only [mul_assoc,rowPolynomial_factor,norm_mul,
      Finset.sum_product,Finset.mul_sum,mul_assoc] using hpair u v

end OAI.SevenEighths.CenteredMomentExceptionalWholeWindow
