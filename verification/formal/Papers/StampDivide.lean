import Papers.StampPoles
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Stamp
open Curve BoxProof
variable {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

lemma support {P : Curve} (F : P.Good)
    (h₁ : Box (univar (P.base (1-aHi))) 0 1 0 1)
    (h₂ : Box (univar (fun t => P.pre (t/16))) 0 1 0 1)
    (h₃ : Box (univar (fun t => P.post ((1+15*t)/16))) 0 1 0 1)
    (hw : w∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    0≤P.wall (1-a) w y := by
  have hb := F.bp
  have hx := hw.1
  have h := hy.1
  have e : 0≤P.base (1-aHi) w+P.pre w*y+((1+aLo)/2)*(P.b*w)*y^2 := by
    rcases le_total w (1/16) with hr|hr
    · have ha := certify h₁ hw
      have he := certify h₂ (x:=w*16) ⟨by positivity,by linarith⟩
      rw [mul_div_cancel_right₀ _ (by norm_num : (16:ℝ)≠0)] at he
      have hp : 0<aLo := by unfold aLo;norm_num
      positivity
    have hp : 0<aLo := by unfold aLo;norm_num
    have hv : 0<w := by linarith only [hr]
    apply nonneg_of_mul_nonneg_right _ (show 0<4*((1+aLo)/2)*(P.b*w) by positivity)
    have ht := certify h₃ (x:=(16*w-1)/15) ⟨by linarith,by linarith [hw.2]⟩
    rw [show (1+15*((16*w-1)/15))/16=w by ring,post] at ht
    linear_combination ht+sq_nonneg (P.pre w+2*((1+aLo)/2)*(P.b*w)*y)
  unfold Curve.base pre at e
  unfold wall β
  linear_combination e+(1+P.b*w)*a_enclose.2+(P.b*w)*y^2/2*a_enclose.1

end PL01.Family.Coin.Noise.Stamp
