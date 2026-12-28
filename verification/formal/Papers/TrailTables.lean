import Papers.TrailMargin
import Papers.TrailWaveBi
import Papers.TrailShortBi
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Trails

open Seeds
namespace Warp
def game (w : Warp) : Kit := ⟨w,w.ell₂,w.ell₂,w.N₂⟩
variable {w : Warp} {δ : ℝ} (s : w.game.Safe) (u : w.Short)
lemma heights : w.game.H=w.R-w.game.g := by
  change w.η*(w.d-w.η*w.ell₂)=w.d*w.η-w.ell₂*w.η^2
  ring
include s
lemma charge : w.R^2=4*w.m*w.game.g := by
  change (w.d*w.η)^2=4*w.m*(w.d^2/(4*w.m)*w.η^2)
  have hm : 0<w.m := s.mp
  field_simp
lemma budget : w.game.g<w.R := by
  rw [←sub_pos,←heights]
  exact mul_pos s.η s.h

include u
lemma pay : w.game.b*(w.m-(w.R-w.game.g))=(w.R-w.game.g)^2 := by
  have hg : 0 < w.game.g := mul_pos s.ell (sq_pos_of_pos s.η)
  have hp : 0 < w.m-(w.R-w.game.g) := by linarith only [u.long,hg]
  rw [←heights] at hp ⊢
  change 0 < w.m-w.η*w.H₂ at hp
  change w.η^2*(w.H₂^2/(w.m-w.η*w.H₂))*(w.m-w.η*w.H₂)=(w.η*w.H₂)^2
  rw [mul_assoc,div_mul_cancel₀ _ hp.ne',mul_pow]

lemma large (hd : δ^2=w.η^3) :
    Bridge δ w.x w.m w.R w.game.g w.game.b w.game.dur w.τ := by
  have hw := s.wave
  rw [heights] at hw
  refine ⟨⟨s.xp,s.mp,mul_pos s.ell (sq_pos_of_pos s.η),budget s,u.long,charge s,
    pay s u,mul_nonneg (sq_nonneg _) s.N.le⟩,?_,s.velocity.le⟩
  rw [hd]
  exact hw

lemma small (hd : δ^2=w.η^3) :
    Tilt (δ^2) w.x w.bb (1/4) w.cc w.last w.game.price := by
  have hη : 0<w.η := s.η
  have ha : 0<w.a := s.a
  rw [hd]
  refine ⟨by positivity,by norm_num,div_pos (mul_pos (by norm_num) s.Wp) ha,
    u.a,u.y,u.det,?_,u.energy,u.speed,u.price⟩
  unfold last
  positivity

end Warp

end PL01.Family.Coin.Trails
