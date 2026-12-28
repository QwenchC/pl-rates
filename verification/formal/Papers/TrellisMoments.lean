import Papers.TrellisAngle
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
variable {x y z : ℝ} {i j k l n : ℕ}
open Turn
variable {δ f t u v w r h : ℝ} {a b d F T U V W R : Cell} {g : Turn.Angle}

namespace Turn.Angle
variable (g : Turn.Angle) (d F : Cell)
def ccB := (g.len d F+g.cosine*g.sine d F)/2
def csB := (g.sine d F).sq/2
def ssB := d*(g.len d F-g.cosine*g.sine d F)/(2*(d*F).sq)
def rotB (U V : Cell) := U*g.cosine+d*V*g.sine d F
def meanB (U V : Cell) := U*g.sine d F+d*V*((1-g.cosine)/(d*F).sq)
def momB (U V W T : Cell) := U*W*g.ccB d F+(V*W+d*U*T)*g.csB d F+V*T*g.ssB d F
variable {g : Turn.Angle} {d F : Cell}
namespace Fit
variable (s : g.Fit d F δ f)
include s

lemma cc : (g.ccB d F).Holds (Saddle.cc (δ*f) (g.arc δ f)) :=
  (s.duration.add (s.cos.mul s.sin)).div Cell.two rfl

lemma cs : (g.csB d F).Holds (Saddle.cs (δ*f) (g.arc δ f)) :=
  s.sin.sq.div Cell.two rfl

lemma ss : (g.ssB d F).Holds (Saddle.ss δ f (g.arc δ f)) := by
  rw [ss_eq s.hp s.fp]
  exact (s.dp.mul (s.duration.sub (s.cos.mul s.sin))).div
    (Cell.two.mul (s.dp.mul s.freq).sq) s.pos₂

lemma spin (h : U.Holds u) (k : V.Holds v) :
    (g.rotB d F U V).Holds (rot δ f u v (g.arc δ f)) :=
  (h.mul s.cos).add ((s.dp.mul k).mul s.sin)

lemma mean (h : U.Holds u) (k : V.Holds v) :
    (g.meanB d F U V).Holds (Saddle.mean δ f u v (g.arc δ f)) := by
  have he (x : ℝ) : 2*S (δ*f) (x/2)^2=(1-C (δ*f) x)/(δ*f)^2 := by
    rw [eq_div_iff (pow_ne_zero _ (mul_pos s.hp s.fp).ne'),C,
      show δ*f*x=2*(δ*f*(x/2)) by ring,Real.cos_two_mul_eq_one_sub,←wave_mul]
    ring
  rw [Saddle.mean,he]
  exact (h.mul s.sin).add ((s.dp.mul k).mul
    ((Cell.one.sub s.cos).div (s.dp.mul s.freq).sq s.pos))

lemma moment (hu : U.Holds u) (hv : V.Holds v) (hw : W.Holds w) (ht : T.Holds t) :
    (g.momB d F U V W T).Holds (Saddle.moment δ f u v w t (g.arc δ f)) :=
  (((hu.mul hw).mul s.cc).add
    (((hv.mul hw).add ((s.dp.mul hu).mul ht)).mul s.cs)).add ((hv.mul ht).mul s.ss)
end Fit
end Turn.Angle

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
