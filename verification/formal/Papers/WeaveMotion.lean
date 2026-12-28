import Papers.WeaveCurve
import Papers.WeaveGuide
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

lemma rewrite_t (B : Seed p ℓ β L) (t : ℝ) : B.z^2*(t/B.z)^2=t^2 := by rw [← mul_pow,arg]
namespace Normal
variable (N : Normal B T t a d)
include N

lemma smooth : DifferentiableAt ℝ T t := N.der.differentiableAt
lemma nn : 0≤T t := by
  rw [N.eq,mul_add,mul_one,arg]
  exact div_nonneg (by linarith only [N.mem.1]) N.den.le
lemma above : T t-t=B.z*Tile.rise (t/B.z) a/a := by
  rw [N.eq,Tile.rise]
  have := N.den
  have := B.run.hz
  field_simp
lemma angle : 1-t*T t=Tile.slide (B.z^2) (t/B.z) a/a := by
  rw [N.eq,Tile.slide]
  have := N.den
  have := B.run.hz
  field_simp
lemma high : t<T t := by
  apply sub_pos.mp
  rw [N.above]
  exact div_pos (mul_pos B.run.hz N.up) N.den
lemma cap : t*T t<1 := by
  apply sub_pos.mp
  rw [N.angle]
  exact div_pos (N.up.trans_le N.small) N.den
lemma within (H : Scope B c) : B.Room T c t :=
  Seed.room N.mem H.hr H.hc N.nn N.high.le N.cap.le N.smooth

lemma back (H : Scope B c) (hs : Polys.Side (t/B.z) r)
    (hd : 0≤Tile.disc (B.z^2) ℓ (width ℓ (B.z^2)) (t/B.z) a (r/5)) :
    B.back T c t≤B.j T t :=
  guide H N.mem hs N.den N.up.le N.small hd N.eq

lemma drift :
    Ω p ℓ T t = rwgt ℓ t*(p-pmin ℓ)+
    Tile.omega (B.z^2) ℓ (pmin ℓ) (t/B.z) a d/(n ℓ t*a^2) := by
  rw [Ω,N.der.deriv,N.eq,changeRate,rwgt,Tile.omega,rewrite_t,
    show ℓ*B.z^2*(t/B.z)^2=ℓ*t^2 by rw [mul_assoc,rewrite_t],
    show 3*B.z^2*(t/B.z)=3*(t*B.z) by rw [mul_assoc,sq,mul_assoc B.z,arg,mul_comm B.z]]
  have hn := npos B.run.lt (B.run.inside_arc N.mem)
  have := N.den
  field_simp
  unfold w n
  ring

lemma flow (ho : 0≤Tile.omega (B.z^2) ℓ (pmin ℓ) (t/B.z) a d) : 0<Ω p ℓ T t := by
  have hi := B.run.inside_arc N.mem
  have hn := npos B.run.lt hi
  have ha := N.den
  rw [N.drift]
  exact add_pos_of_pos_of_nonneg (mul_pos (div_pos (wpos hi) hn)
    (sub_pos.mpr (floor_p B))) (div_nonneg ho (by positivity))
end Normal

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
