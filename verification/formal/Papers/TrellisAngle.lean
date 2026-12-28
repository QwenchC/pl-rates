import Papers.TrellisTurn
import Papers.SailLeg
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
def arc (g : Angle) (δ f : ℝ) := g.rad/(δ*f)
def len (g : Angle) (d F : Cell) := g.theta/(d*F)
def cosine (g : Angle) := (1+g.arg.sq).root.inv
def sine (g : Angle) (d F : Cell) := g.arg*g.cosine/(d*F)
def checkedFor (g : Angle) (d F : Cell) :=
  g.safe && (d*F).pos && (1+g.arg.sq).root.pos && ((d*F).sq).pos && (2*(d*F).sq).pos

lemma arc_angle (g : Angle) (hd : 0 < δ) (hf : 0 < f) :
    δ*f*g.arc δ f=g.rad := mul_div_cancel₀ _ (mul_pos hd hf).ne'

lemma range (hg : g.safe=true) (hd : 0 < δ) (hf : 0 < f) :
    0 < g.arc δ f ∧ δ*f*g.arc δ f < Real.pi/2 := by
  have h := Real.arctan_pos.mpr (g.bounds hg).1
  exact ⟨div_pos h (mul_pos hd hf),(g.arc_angle hd hf).trans_lt (Real.arctan_lt_pi_div_two _)⟩

structure Fit (g : Angle) (d F : Cell) (δ f : ℝ) : Prop where
  hp : 0 < δ
  fp : 0 < f
  dp : d.Holds δ
  freq : F.Holds f
  duration : (g.len d F).Holds (g.arc δ f)
  cos : g.cosine.Holds (C (δ*f) (g.arc δ f))
  sin : (g.sine d F).Holds (S (δ*f) (g.arc δ f))
  good : g.safe=true
  pos : (d*F).sq.pos=true
  pos₂ : (2*(d*F).sq).pos=true

lemma check (hg : g.checkedFor d F=true) (hd : 0 < δ) (hf : 0 < f)
    (hδ : d.Holds δ) (hF : F.Holds f) : g.Fit d F δ f := by
  simp only [checkedFor,Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hh⟩,hi⟩ := hg
  have hz := point g.t
  have he := (Cell.one.add hz.sq).root.inv hc
  refine ⟨hd,hf,hδ,hF,(g.bounds ha).2.div (hδ.mul hF) hb,?_,?_,ha,hh,hi⟩
  · rw [C,g.arc_angle hd hf,rad,Real.cos_arctan,one_div]
    exact he
  have hs : S (δ*f) (g.arc δ f) = Real.sin g.rad/(δ*f) := by
    rw [eq_div_iff (mul_pos hd hf).ne',mul_comm,wave_mul,g.arc_angle hd hf]
  rw [hs,rad,Real.sin_arctan,div_eq_mul_inv (val g.t)]
  exact (hz.mul he).div (hδ.mul hF) hb
end Turn.Angle

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
