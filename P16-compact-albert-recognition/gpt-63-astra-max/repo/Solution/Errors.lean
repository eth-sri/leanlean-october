module
public import Solution.Observations
public import Glennie.Compact.InputDisplacementR01

@[expose] public section
noncomputable section
namespace Glennie.SubmissionR03
open Compact Compact.Affine20
set_option maxHeartbeats 600000

theorem compact_local_phi_margin :
    ∃ V : Set (Fin 20 → ℝ), IsOpen V ∧ encode20 (fullLedger flatBase) ∈ V ∧
      ∀ K : Set V, IsCompact K →
        ∃ m > 0, ∀ T : Triple, (∀ a : Fin 3, Frame (T a)) →
          ∀ hb : encode20 (fullLedger T) ∈ V,
            (⟨encode20 (fullLedger T), hb⟩ : V) ∈ K →
              m ≤ |phiOf T| := by
  exact ⟨region.V,region.isOpen,region.base,fun _ _ =>
    ⟨1/27,by norm_num,fun T ht h _ => (region.bound T ht h).le⟩⟩

theorem reading_error {T : Triple} {r : Readouts} {ε : ℝ}
    (h : ErrorsAtMost r (exactReadouts T) ε) :
    |weightedScore r - 2 * phiOf T| ≤ 12 * ε := by
  have e : weightedScore (exactReadouts T) = 2 * phiOf T := by
    rw [← score_eq_two_phi]
    simp only [weightedScore, exactReadouts, score, delta,
      contrast, inner_sub_right, rawPlus, rawMinus]
    ring
  rw [← e]
  simp only [weightedScore,ErrorsAtMost,abs_le] at h ⊢
  constructor <;> linarith

theorem signed_readout_margin (T : Triple) (noisy : Readouts) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ErrorsAtMost noisy (exactReadouts T) ε)
    (hm : 12 * ε < |weightedScore noisy|) :
    likeSigned(weightedScore noisy,phiOf T) := by
  have he := reading_error h
  rw [abs_le] at he
  rw [lt_abs] at hm
  grind

theorem nA_eq (x) : nA x = ‖x‖ := by rw [nA, ← native_norm_sq, Real.sqrt_sq (norm_nonneg x)]

/-- The same uniform neighbourhood of recovery on every compact set;
the two guarantees differ only in the way the branch is selected. -/
local macro "∃recovery " p:ident n:ident T:ident b:ident ζ:ident ", " claim:term : term =>
  `(∃sections V $p $n,
        (∀ $b:ident ∈ V, 0 < phiOf ($p $b)) ∧
        (∀ $b:ident ∈ V, phiOf ($n $b) < 0) ∧
        (∀ K : Set V, IsCompact K → ∀ $ζ:ident : ℝ, 0 < $ζ →
          ∃ η > 0, ∀ $T:ident : Triple, (∀ a : Fin 3, Frame ($T a)) →
            ∀ hb : encode20 (fullLedger $T) ∈ V,
              (⟨encode20 (fullLedger $T), hb⟩ : V) ∈ K →
              ∀ $b:ident : V, $b ∈ K →
                dist (⟨encode20 (fullLedger $T), hb⟩ : V) $b < η →
                  $claim))

theorem compact_feasible_element_recovery :
    ∃recovery secPos secNeg T b ζ,
                  ∃ g : CompactAutomorphism, ∀ a i : Fin 3,
                    nA (T a i - g.equiv
                      ((if 0 < phiOf T then secPos b.1 else secNeg b.1) a i)) < ζ := by
  let d := region
  apply d.sections
  refine ⟨d.pp,d.pn,?_⟩
  intro K hK ζ hζ
  have hc : Continuous (fun b : d.V => fun s => d.rep (b,s)) :=
    continuous_pi fun s => d.cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hc.continuousOn) ζ hζ
  refine ⟨η,hη,?_⟩
  intro T hT hb hk b hkb he
  obtain ⟨g,hg⟩ := (d.sign hT hb).2
  refine ⟨g,?_⟩
  have hh := h _ hk _ hkb he
  simp only [dist_pi_lt_iff hζ] at hh
  intro a i
  have ha := hh (decide (0 < phiOf T)) a i
  have heq := congrFun (congrFun hg a) i
  simp only [mapAtoms, Region.rep, decide_eq_true_eq] at heq
  rw [← heq, ← map_sub, nA, g.inner_map]
  simpa [Region.rep, dist_eq_norm, ← nA_eq, nA] using ha

theorem compact_noisy_feasible_element_recovery :
    ∃recovery secPos secNeg T b ζ,
                  ∀ noisy : Readouts, ∀ ε : ℝ, 0 ≤ ε →
                    ErrorsAtMost noisy (exactReadouts T) ε →
                    12 * ε < |weightedScore noisy| →
                    ∃ g : CompactAutomorphism, ∀ a i : Fin 3,
                      nA (T a i - g.equiv
                        ((if 0 < weightedScore noisy then secPos b.1
                          else secNeg b.1) a i)) < ζ := by
  have h := compact_feasible_element_recovery
  revert h
  gcongr
  intro h noisy ε he herr hm
  have := signed_readout_margin T noisy ε he herr hm
  simpa only [show 0 < weightedScore noisy ↔ 0 < phiOf T by grind] using h

theorem six_readout_displaced_generation
    (T : Triple) (noisy : Readouts) (x' y' z' : Albert)
    (ε ξ R δ : ℝ) (hξ : 0 ≤ ξ) (hR : 0 ≤ R)
    (hreadout : ErrorsAtMost noisy (exactReadouts T) ε)
    (hallowance : 6 * ε ≤ ξ)
    (hx : nA (encoder (T f0)) ≤ R) (hy : nA (encoder (T f1)) ≤ R)
    (hz : nA (encoder (T f2)) ≤ R)
    (hx' : nA x' ≤ R) (hy' : nA y' ≤ R) (hz' : nA z' ≤ R)
    (hdx : nA (encoder (T f0) - x') ≤ δ)
    (hdy : nA (encoder (T f1) - y') ≤ δ)
    (hdz : nA (encoder (T f2) - z') ≤ δ)
    (hmargin : 18 * R^8 * δ < |noisyPhi noisy| - ξ) :
    likeSigned(noisyPhi noisy,phi x' y' z') ∧ Generates(x',y',z') ∧ RigidTriple(x',y',z') := by
  simp only [nA_eq] at *
  have h : |phiOf T - phi x' y' z'| ≤ 18 * R^8 * δ :=
    NativeNormKernel.phi_displacement_18 _ _ _ _ _ _ _ _ hR hx hy hz hx' hy' hz' hdx hdy hdz
  have he := reading_error hreadout
  rw [abs_le] at h he
  unfold noisyPhi at *
  norm_num at hmargin ⊢
  have hs : likeSigned(weightedScore noisy / 2,phi x' y' z') := by
    rw [lt_sub_iff_add_lt, lt_abs] at hmargin
    grind
  have g := phi_nonzero_generation_stabilizer x' y' z' (by grind)
  exact ⟨by simpa using hs,g.1,g.2.1⟩

end Glennie.SubmissionR03
