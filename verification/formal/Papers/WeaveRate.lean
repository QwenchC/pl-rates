import Papers.WeaveMix
import Papers.WeaveFloor
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

def link (B : Seed p ℓ β L) (T : ℝ → ℝ) (t : ℝ) :=
  T t-t+lever B*(1-t*T t)
namespace Normal
variable (N : Normal B T t a d)
include N

lemma link_pos : 0<link B T t := add_pos (sub_pos.mpr N.high)
  (mul_pos (lever_pos B) (sub_pos.mpr N.cap))

lemma link_eq : B.z+lever B-link B T t=(t+B.z)*reduced (t/B.z) a (ratio B) := by
  have := B.run.hz
  have := N.den
  unfold link reduced ratio
  rw [N.eq]
  field_simp
  ring

lemma strength (H : Scope B c) (D : Row (B.z^2) ℓ (t/B.z) a f) :
    1-ℓ ≤ link B T t*P ℓ B.S B.F t+B.S t*pack t a (f (ratio B)) := by
  have hw := wpos (B.run.inside_arc N.mem)
  have hr := Rp B.run.lt (B.run.inside_arc N.mem)
  have hg : 0≤pack t a (f (ratio B)) :=
    div_nonneg (D.nn (zp B) H.rq (ru B)) (mul_nonneg hw.le (sq_nonneg a))
  have h0 := mix_left H N.mem N.den D
  have h1 := mul_le_mul_of_nonneg_right (orbit_lower H N.mem) hg
  have h2 : (t+B.z)*origin B*reduced (t/B.z) a (ratio B)+n ℓ B.z*B.S (-B.z)≤
      B.S t*pack t a (f (ratio B)) := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [h0,h1]
  have hb : origin B≤P ℓ B.S B.F t := B.run.end_P N.mem
  linarith only [h2,mul_le_mul_of_nonneg_left hb N.link_pos.le,
    congrArg (fun x => x*origin B) N.link_eq,left_sum B]

lemma patch :
    rwgt ℓ t*pack t a (Tile.part (B.z^2) ℓ (t/B.z) a (ratio B)) =
      link B T t*(T t+ℓ*t*rwgt ℓ t) := by
  have hw := wpos (B.run.inside_arc N.mem)
  have hn := npos B.run.lt (B.run.inside_arc N.mem)
  have ha := N.den
  have hz := B.run.hz
  rw [rwgt,pack,Tile.part,Tile.rise,Tile.slide,ratio,link,N.eq,
    rewrite_t,show ℓ*B.z^2*(t/B.z)^2=ℓ*t^2 by rw [mul_assoc,rewrite_t]]
  field_simp
  unfold w n
  ring

lemma combine (H : Scope B c) (D : Row (B.z^2) ℓ (t/B.z) a f)
    (e : rwgt ℓ t*pack t a (f (ratio B)-
      Tile.part (B.z^2) ℓ (t/B.z) a (ratio B))≤ i) :
    (1-ℓ)*rwgt ℓ t ≤ B.U T t*link B T t+B.S t*i := by
  have h := room N.mem H.hr
  have he : 0<rwgt ℓ t := div_pos h.hw h.hn
  have hs := h.hs
  have ht' := N.strength H D
  rw [P] at ht'
  rw [pack,sub_div] at e
  have h₁ := N.patch
  rw [pack] at h₁ ht'
  rw [U,rv]
  linarith only [mul_le_mul_of_nonneg_right ht' he.le,
    mul_le_mul_of_nonneg_left e hs,congrArg (fun x => B.S t*x) h₁]
end Normal

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
