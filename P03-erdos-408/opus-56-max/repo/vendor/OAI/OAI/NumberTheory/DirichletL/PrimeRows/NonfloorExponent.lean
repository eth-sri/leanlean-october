module

public import OAI.NumberTheory.DirichletL.PrimeRows.NonfloorSourceCount

public section

namespace OAI.SevenEighths.ProbeHighRowFamily

lemma adaptive_mixed_saving (N : ℕ) (a q Δ ε εm slotMesh ν ζ μ v d e eps loss mesh overhead saving : ℝ)
    (ha : 1/2<a) (ha' : a≤1) (hq : 0≤q) (hq' : q≤(2*a-1)/2)
    (hΔ : 0≤Δ) (hΔ' : Δ≤1/8) (hε : 0≤ε) (hεm : 0≤εm)
    (hslot : 0≤slotMesh) (hν : 0≤ν)
    (hcount : 159*ε+εm+slotMesh+7*ν≤1/32)
    (hζ : 0≤ζ) (hζ' : ζ≤3/16) (hv : v≤13/16+ζ)
    (hμ : 0≤μ) (hdv : d-v≤μ) (he : 0≤e) (heps : 0≤eps)
    (hbudget : 13/16 *(159*ε+εm+slotMesh+7*ν)+2*ζ+ 3/2 *μ+
      (26*e+(N+8)*eps+loss+mesh/6)+overhead+saving≤49/440640) :
    mixedSourceExponent a v d (adaptiveRowExponent (2*a-1) q Δ ε εm slotMesh ν) q+
      ProbeCentralExponent.realLoss N v e eps loss mesh+overhead≤3/16+Δ-saving := by
  have hδ : 0<2*a-1 := by linarith
  have hx : 0≤q/(2*a-1) := div_nonneg hq hδ.le
  have hx' : q/(2*a-1)≤1/2 := (div_le_iff₀ hδ).mpr (by linarith)
  have hl : 0≤159*ε+εm+slotMesh+7*ν := by positivity
  have haeq : (1+(2*a-1))/2=a := by ring
  have hqeq : (2*a-1)*(q/(2*a-1))=q := mul_div_cancel₀ q hδ.ne'
  have hr := ProbeCentralExponent.realLoss_bound N v e eps loss mesh (by linarith) he heps
  by_cases hd : 2*a-1≤5/6
  · have hb := show mixedSourceExponent ((1+(2*a-1))/2) v d (Endpoint.balancedRowCount (2*a-1) (1/2- q/(2*a-1))+Δ/4+(159*ε+εm+slotMesh+7*ν)) ((2*a-1)*(q/(2*a-1)))+(ProbeCentralExponent.realLoss N v e eps loss mesh+overhead)≤3/16+Δ-saving by linarith [balanced_mixed_margin (2*a-1) (q/(2*a-1)) Δ (159*ε+εm+slotMesh+7*ν) ζ μ v d hδ.le hd hx hx' hΔ hΔ' hl hcount hζ hv hμ hdv]
    rw [haeq,hqeq] at hb
    simpa only [adaptiveRowExponent,ite_eq_left hd,add_assoc] using hb
  · have hh := show mixedSourceExponent ((1+(2*a-1))/2) v d (1-(2*a-1)+(78*ε+εm)) q-(3/16+Δ)≤ -1/48-(2*a-1)/16-Δ+ 13/16 *(78*ε+εm)+2*ζ+μ by
      linarith [show OAI.SevenEighths.ProbeCentralExponent.sourceExponent ((1+(2*a-1))/2) v (1-(2*a-1)+(78*ε+εm)) q-(3/16+Δ)≤ -1/48-(2*a-1)/16-Δ+ 13/16 *(78*ε+εm)+2*ζ by
          have he := OAI.SevenEighths.ProbeCentralExponent.relative_extend (2*a-1) v (1-(2*a-1)+(78*ε+εm)) q ζ hζ hv (by linarith) (by linarith)
          rw [OAI.SevenEighths.ProbeCentralExponent.original_exponent_identity, show 2*((1+(2*a-1))/2)-1= 2*a-1 by ring]
          unfold OAI.SevenEighths.ProbeCentralExponent.relativeExponent at he ⊢
          nlinarith, mixed_source_slack ((1+(2*a-1))/2) v d (1-(2*a-1)+(78*ε+εm)) q μ 1 (by linarith) (by linarith) hμ hdv]
    rw [haeq] at hh
    simp only [adaptiveRowExponent,ite_eq_right hd]
    grind
