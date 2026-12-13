module
public import TwoTermLargeValues
public import GeneralDetectorCover
public import TwoTermWindowParameters
public import HalfLossTypeIISlab

@[expose] public section

open Real Complex Set Filter Finset MathCollab.Density GuthMaynard.Improvement
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace Montgomery.RationalMoment

theorem rational_window_density {σ a p ε : ℝ}
    (hσlo : 9/13 ≤ σ) (halo : 69/100 ≤ a) (hahi : a ≤ 4/5) (hplo : 1/2 ≤ p)
    (htypeII : 2 - 2*σ + 1/50 ≤ p)
    (hLV_all : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/100 →
      ∃ C : ℝ, 0 < C ∧ ∀ (H N t₀ : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
        2 ≤ H → 2 ≤ N → H^a ≤ N → N ≤ H^(3*a/2+δ) →
        (∀ n ∈ sourceRatioIndices N, ‖b n‖ ≤ 1) →
        (∀ t ∈ W, t₀ ≤ t ∧ t ≤ t₀+H) →
        (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
        (∀ t ∈ W, N^σ*H^(-2*δ) ≤ ‖boundedPolynomial N b t‖) →
        (W.card:ℝ) ≤ C*H^(p+18*δ))
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zetaDensityCount σ T:ℝ) ≤ C*T^(p+ε) := by
  classical
  have hI : ∃ CI : ℝ, 0 < CI ∧ ∀ᶠ H : ℝ in atTop, ∀ R : Finset ℂ,
      R ⊆ zetaZeroFinset σ H (2*H) →
      (R.image Complex.im).card = R.card → oneSeparated (R.image Complex.im) →
      (∀ ρ ∈ R, (1/3:ℝ) ≤ ‖shortFiniteDetector ρ H‖) →
      (R.card:ℝ) ≤ CI*H^(p+ε/2) := by
    let η : ℝ := min (ε/2000) (1/100)
    have hη : 0 < η := lt_min (by positivity) (by norm_num)
    obtain ⟨C,hC,hLV⟩ := hLV_all hη (min_le_right _ _)
    have hloglim := (isLittleO_log_rpow_rpow_atTop (2:ℝ) hη).tendsto_div_nhds_zero
    norm_num at hloglim
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_ge_atTop (2:ℝ), general_powered_cover hη,
      shortPoweredDetectorFamily_coefficients hη,
      (tendsto_rpow_atTop hη).eventually_ge_atTop ((2:ℝ)^99),
      (tendsto_rpow_atTop (show (0:ℝ)<69/100 by norm_num)).eventually_ge_atTop 2,
      hloglim.eventually (gt_mem_nhds (show (0:ℝ)<1/600000 by norm_num))]
      with H hH hfamily hcoeff hconst hlength hlog
    intro R hR hcard hsep hdet
    have hHpos : 0 < H := by linarith
    have hHa : 1 ≤ H := by linarith
    let J := (shortPoweredDetectorIndices H).filter fun q =>
      H^a ≤ (shortPoweredDetectorScale q:ℝ) ∧ (shortPoweredDetectorScale q:ℝ) ≤ (2:ℝ)^99*H^(3*a/2) ∧
      2*(shortPoweredDetectorScale q:ℝ) ≤ H^2
    let W := R.image Complex.im
    let Wj := fun q => W.filter fun t =>
      (shortPoweredDetectorScale q:ℝ)^σ*H^(-2*η) ≤
        ‖detectingPolynomial (shortPoweredDetectorScale q) (shortPoweredDetectorFamilyCoeff η H q) t‖
    have hWj : ∀ q ∈ J, ((Wj q).card:ℝ) ≤ C*H^(p+18*η) := fun q hq => by
      obtain ⟨hp,hlow,hhigh,hsupport⟩ := Finset.mem_filter.mp hq
      have hN : 2 ≤ (shortPoweredDetectorScale q:ℝ) :=
        hlength.trans ((Real.rpow_le_rpow_of_exponent_le hHa halo).trans hlow)
      have hupper : (shortPoweredDetectorScale q:ℝ) ≤ H^(3*a/2+η) := by
        calc _ ≤ (2:ℝ)^99*H^(3*a/2) := hhigh
          _ ≤ H^η*H^(3*a/2) := mul_le_mul_of_nonneg_right hconst (by positivity)
          _ = _ := by rw [← Real.rpow_add hHpos]; congr 1; ring
      have hc : ∀ n ∈ sourceRatioIndices (shortPoweredDetectorScale q:ℝ),
          ‖shortPoweredDetectorFamilyCoeff η H q n‖ ≤ 1 := fun n hn => by
        apply hcoeff q hp hsupport n
        simpa only [sourceRatioIndices, show 2*(shortPoweredDetectorScale q:ℝ) =
          ((2*shortPoweredDetectorScale q:ℕ):ℝ) by push_cast; rfl, Nat.floor_natCast] using hn
      refine hLV H (shortPoweredDetectorScale q:ℝ) H (shortPoweredDetectorFamilyCoeff η H q) (Wj q)
        hH hN hlow hupper hc (fun t ht => ?_) (fun t ht s hs hne => hsep t (Finset.mem_filter.mp ht).1 s (Finset.mem_filter.mp hs).1 hne)
        (fun t ht => by simpa only [← detectingPolynomial_eq_boundedPolynomial] using (Finset.mem_filter.mp ht).2)
      obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
      obtain ⟨_,_,hγ,hγ'⟩ := mem_zetaZeroFinset.mp (hR hρ)
      exact ⟨hγ, by linarith⟩
    have hcover : W ⊆ J.biUnion Wj := fun t ht => by
      obtain ⟨ρ,hρ,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hz,hβ,_,_⟩ := mem_zetaZeroFinset.mp (hR hρ)
      obtain ⟨q,hp,hlo,hhi,hsupport,hlarge⟩ := hfamily.2 a σ ρ halo hahi (by linarith) hβ hz.2.2.le (hdet ρ hρ)
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hp,hlo,hhi,hsupport⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ρ,hρ,rfl⟩, hlarge⟩⟩
    have hJ : (J.card:ℝ) ≤ H^η :=
      (show (J.card:ℝ) ≤ (shortPoweredDetectorIndices H).card by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)).trans
        (hfamily.1.trans (by have := (div_lt_iff₀ (Real.rpow_pos_of_pos hHpos η)).mp hlog; linarith))
    have hsum : (W.card:ℝ) ≤ (J.card:ℝ)*(C*H^(p+18*η)) :=
      (show (W.card:ℝ) ≤ ∑ q ∈ J, ((Wj q).card:ℝ) by exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le).trans
        ((Finset.sum_le_sum hWj).trans (by simp))
    have hηeps : η ≤ ε/2000 := min_le_left _ _
    calc (R.card:ℝ) = (W.card:ℝ) := by rw [hcard]
      _ ≤ (J.card:ℝ)*(C*H^(p+18*η)) := hsum
      _ ≤ H^η*(C*H^(p+18*η)) := mul_le_mul_of_nonneg_right hJ (by positivity)
      _ = C*H^(p+19*η) := by rw [← mul_left_comm, ← Real.rpow_add hHpos]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hHa (by linarith)) hC.le
  obtain ⟨CI,hCI,hI⟩ := hI
  obtain ⟨CII,hCII,hII⟩ := half_loss_typeII_zero_slab_count (show 0 < ε/2 by positivity)
  obtain ⟨C₀,hC₀,hrestore⟩ := short_slab_count_of_separated_branch_bounds
  let D : ℝ := Real.log 2+1/(ε/2)
  have hD : 0 < D := add_pos_of_nonneg_of_pos (Real.log_nonneg (by norm_num)) (by positivity)
  have hslab : ∀ᶠ H : ℝ in atTop, (zetaSlabCount σ H (2*H):ℝ) ≤ (C₀*(CI+CII)*D)*H^(p+ε) := by
    filter_upwards [eventually_ge_atTop (2:ℝ), hI, hII, hrestore] with H hH hi hii hr
    have hH1 : 1 ≤ H := by linarith
    have hH0 : 0 < H := by linarith
    have hb := hr σ (CI*H^(p+ε/2)) (CII*H^(p+ε/2)) hσlo hi fun R hR hc hs hl =>
      (hii σ R hσlo hR hc hs hl).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)) hCII.le)
    have hlog := classical_log_budget hH1 (show 0 < ε/2 by positivity)
    calc _ ≤ C₀*Real.log (2*H)*(CI*H^(p+ε/2)+CII*H^(p+ε/2)) := hb
      _ ≤ C₀*(D*H^(ε/2))*(CI*H^(p+ε/2)+CII*H^(p+ε/2)) := by gcongr
      _ = (C₀*(CI+CII)*D)*(H^(ε/2)*H^(p+ε/2)) := by ring
      _ = _ := by rw [← Real.rpow_add hH0]; congr 2; ring
  exact zetaDensity_bound_of_eventual_slabs (by linarith) (by positivity) hslab

theorem two_term_density {σ a p α ε : ℝ} (hw : TwoTermWindow σ a p α) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zetaDensityCount σ T:ℝ) ≤ C*T^(p+ε) :=
  rational_window_density hw.sigma_low (by linarith [hw.a_low]) hw.a_high (by linarith [hw.p_low])
    (by linarith [hw.typeII]) (fun hδ hδ' => two_term_full_window_large_values hw hδ hδ') hε

theorem two_term_density_first {σ ε : ℝ} (hσ : 12/17 ≤ σ) (hσ' : σ ≤ 5/7) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zetaDensityCount σ T:ℝ) ≤ C*T^(6*(1-σ)/(8*σ-3)+ε) :=
  two_term_density (two_term_window_first σ hσ hσ') hε

end Montgomery.RationalMoment
