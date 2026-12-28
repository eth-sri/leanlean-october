module

public import OAI.NumberTheory.DirichletL.Energy.StageReserveSchedule
public import OAI.NumberTheory.DirichletL.Energy.FirstGaussianProfileWeights
public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedFourCoefficients

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyFirstStageLossBudget

open CenteredMomentEnergyWidthSchedule CenteredMomentEnergyStageReserveSchedule CenteredMomentSuccessorPaidParameters CenteredMomentEnergyFirstGaussianProfileWeights CenteredMomentFirstAmplifiedFourCoefficients

def sourcePaid (Bcap emask ell er delta reserveAmp thetaSource thetaClip κ mesh:ℝ) :=
  (Bcap+Bcap)*emask+ell+er+(delta+reserveAmp+thetaSource)/6+thetaClip/3+κ*mesh

theorem literal_four_budget (M Bcap Bcommon κ ε)
    (hM:0≤M)(hB:0≤Bcap)(hκ:0≤κ)(hε:0<ε)
    (k)(ell epsSrc epsMask deltaSrc thetaSrc deltaAmp reserveAmp thetaSource thetaClip
      er primeLoss physicalLoss highReflection zeroReflection saving)
    (hell:ell≤stageLoss M Bcap ε k)
    (he0:0≤epsSrc)(he:epsSrc≤reserve M Bcap ε)
    (hemask:(Bcap+Bcap)*epsMask≤reserve M Bcap ε)
    (hdsrc:deltaSrc≤reserve M Bcap ε)(htsrc:thetaSrc≤reserve M Bcap ε)
    (hda:0≤deltaAmp)(hra:0≤reserveAmp)(hts:0≤thetaSource)(htc:0≤thetaClip)
    (hsmall:deltaAmp+reserveAmp+thetaSource≤reserve M Bcap ε)
    (hclip:thetaClip≤reserve M Bcap ε)(her:er≤reserve M Bcap ε)
    (hcommon:epsSrc*Bcommon≤reserve M Bcap ε)
    (hprime:primeLoss≤reserve M Bcap ε)(hphysical:physicalLoss≤reserve M Bcap ε)
    (hhigh:highReflection≤reserve M Bcap ε)(hzero:zeroReflection≤reserve M Bcap ε)
    (hsaving:2*amplification ε+deltaAmp+reserveAmp≤saving):
    ∀j,
      losses epsSrc deltaSrc thetaSrc Bcap j+
        lossVector (amplification ε) deltaAmp reserveAmp
          (sourcePaid Bcap epsMask ell er deltaAmp reserveAmp thetaSource thetaClip κ (mesh M Bcap κ ε))
          epsSrc M saving j+
        epsSrc*Bcommon+primeLoss+physicalLoss+highReflection+zeroReflection≤
      stageLoss M Bcap ε (k+1) :=by
  have hb:=bounds M Bcap κ ε hM hB hκ hε
  have hextra:epsSrc*Bcommon+primeLoss+physicalLoss+highReflection+zeroReflection≤
      50*reserve M Bcap ε:=by linarith
  have hdf:deltaAmp+reserveAmp≤reserve M Bcap ε:=by linarith
  have hres:reserveAmp≤reserve M Bcap ε:=by linarith
  have hmain:=show stageLoss M Bcap ε k+edge 0 er deltaSrc epsSrc (deltaAmp+reserveAmp+thetaSource) ((Bcap+Bcap)*epsMask) thetaClip κ (mesh M Bcap κ ε)+ (epsSrc*Bcommon+primeLoss+physicalLoss)+highReflection+zeroReflection≤stageLoss M Bcap ε (k+1) by
      unfold stageLoss
      linarith [show loss M Bcap ε k+edge 0 er deltaSrc epsSrc (deltaAmp+reserveAmp+thetaSource) ((Bcap+Bcap)*epsMask) thetaClip κ (mesh M Bcap κ ε)+(epsSrc*Bcommon+primeLoss+physicalLoss +highReflection+zeroReflection)≤ loss M Bcap ε (k+1) by
          rw [loss_succ]
          unfold edge
          linarith [bounds M Bcap κ ε hM hB hκ hε]]
  have hone:=actual_one_time_with_new_cost M Bcap κ ε hM hB hκ hε k
    (deltaAmp+reserveAmp) epsSrc deltaSrc thetaSrc reserveAmp M
    (epsSrc*Bcommon+primeLoss+physicalLoss+highReflection+zeroReflection)
    hdf he hdsrc htsrc hres he0 le_rfl hextra
  have hdiag:=actual_one_time_with_new_cost M Bcap κ ε hM hB hκ hε k
    (deltaAmp+reserveAmp) epsSrc deltaAmp thetaSrc reserveAmp M
    (epsSrc*Bcommon+primeLoss+physicalLoss+highReflection+zeroReflection)
    hdf he (by linarith) htsrc hres he0 le_rfl hextra
  have htail:=one_time_with_new_cost M Bcap κ ε hM hB hκ hε k 0
    (epsSrc*Bcommon+primeLoss+physicalLoss+highReflection+zeroReflection) (by positivity) hextra
  intro j
  fin_cases j <;> simp only [losses,lossVector,Matrix.cons_val,Fin.reduceFinMk]
  · dsimp [sourcePaid,edge] at hmain ⊢
    linarith
  · dsimp [exceptional] at hone
    linarith
  · dsimp [diagonal] at hdiag
    grind
  · linarith
