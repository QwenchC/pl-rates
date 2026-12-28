import Papers.CloverModel
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Decimals
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

def upper (Y : Upper.Data) : Numbers :=
  ⟨1+Y.e*Y.d/Y.p,1+Y.e*Y.d/Y.p-Y.e*(Y.e*Y.e)*(Y.sep/Y.p),
    Y.e*((Y.e*Y.e)*(Y.e*Y.e))*Expansion.scaledCarry Y,
    (Y.e*Y.e)*(Y.e*Y.e)*Y.score⟩

variable {p : ℝ}

lemma high (hp : p∈partI (1/2) 1) : numbers p=upper (Upper.atE Upper.path (1-p)) := by
  have h := uBound hp
  let Y := Upper.atE Upper.path (1-p)
  have he : firstStep p=1+Y.e*Y.d/Y.p := by rw [firstStep,lastMatch hp];rfl
  have he' : firstStep p-nextStep p=Y.e*(Y.e*Y.e)*(Y.sep/Y.p) := by
    have hs := Expansion.split h
    rw [sub_sub_cancel] at hs
    rw [hs];change (1-p)^3*_=((1-p)*((1-p)*(1-p)))*_
    rw [show Y.p=p by change 1-(1-p)=p;ring,show (1-p)^3=(1-p)*((1-p)*(1-p)) by ring]
  have hh : nextStep p=1+Y.e*Y.d/Y.p-Y.e*(Y.e*Y.e)*(Y.sep/Y.p) := by
    rw [← he,← he',sub_sub_cancel]
  have hd : retained p=Y.e*((Y.e*Y.e)*(Y.e*Y.e))*Expansion.scaledCarry Y := by
    rw [Expansion.retained_eq hp.2,lastMatch hp,Upper.shape,Expansion.rescaled (Upper.good h)]
    change Y.e^5*_=_
    ring
  have hq : objective p=(Y.e*Y.e)*(Y.e*Y.e)*Y.score := by
    rw [objective,lastMatch hp,Upper.shape,Upper.Data.score_eq]
    change Y.e^4*Y.score=_
    ring
  rw [numbers,he,hh,hd,hq];rfl

lemma low (hp : p∈partI 0 p₃) : numbers p=delta (Delta.atE Delta.path (coordinate p)) := by
  rw [chosen_values hp.2,smallMatch hp,Delta.shape,delta_eq (Delta.solved (dBound hp))]

lemma beta (hp : p∈partI p₂ p₁) (h : p₂<p) :
    numbers p=middle (Beta.Runs.common Beta.path (coordinate p)) := by
  have hv := bBound hp
  have hs := Beta.domain hv
  have hg := (Beta.regular hs).good (by linarith [hs.1])
  have hx := coordinate_strict (show p₂∈Ioo (0:ℝ) 1 from by
    obtain ⟨_,_,_,_,_⟩ := pOrder;constructor <;> linarith) hp.2 h
  rw [p₂,coord_ratio (ordered.1.trans ordered.2.1).le] at hx
  have hd := ordered.2.1.trans hx
  have ht : p≤1/2 := by
    obtain ⟨_,_,_,_,_⟩ := pOrder;linarith [hp.1.2]
  rw [chosen_values hp.2,chosen,ite_eq_left ht,lowChart,firstHalf,ite_eq_right hd.not_ge,
    ite_eq_right hx.not_ge,midShape,ite_eq_left hv.2]
  exact middle_eq hg (Beta.solve hv).1

lemma alpha (hp : p∈partI p₁ (1/2)) :
    numbers p=middle (Alpha.atE Alpha.path (coordinate p)) := by
  have hv := aBound hp
  have hs := Alpha.domain hv
  have hg := (Alpha.regular hs).good (by linarith [hs.1]) (JoinOne.crosses.after hs hv.1)
  rw [chosen_values hp.2,fourthMatch hp]
  exact middle_eq hg (Alpha.solve hv).1

end PL01.Family.TwoQuery.Slate.Decimals
