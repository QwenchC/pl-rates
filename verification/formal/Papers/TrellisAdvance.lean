import Papers.TrellisLoop
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
variable {x y z : ℝ} {i j k l n : ℕ}
open Finset
variable {G : Grid (Fin n)} {M : Block n} {I J : Finset (Fin n)} {v w : Vec (Fin n)}
variable {δ : ℝ} {d : Cell} {A : Jet (Fin n)}
variable {U : Track n}

namespace Loop
variable {b : Loop n}
lemma valid (h : b.check M d U=true) (hm : Major G) (hM : enclose M G)
    (hd : 0 < δ) (hδ : d.Holds δ) (ht : 0 ≤ A.t) (v : Tied U A) : Ready b G δ d U A := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hc,hp⟩,hn⟩,hg⟩,hz⟩,ha⟩ := h
  have hw := Guess.mass hm hM hc
  have he := Cell.one.sub (hw.mul v.time.sq)
  have ax : Axis G b.mask A.t := ⟨hm.regular _,hw.pos hp,he.pos hn⟩
  have hf : (b.F U).Holds (freq G b.mask A.t) := (hw.div he hn).root
  have hD : fit (b.D U) (aimed G b.mask A) :=
    fun i => ((Guess.bounds hm hM hc i).sub ((hw.mul v.time).mul (v.v i))).div he hn
  have hB := hf.sq.neg.mul v.time
  have hA := Turn.Angle.check hg hd ax.fp hδ hf
  have hs : (b.stretch d U).Holds (dilation G δ b.mask A.t (b.h G δ A)) := hA.spin Cell.one hB
  refine ⟨hA,hD,hB,hs,hz,ax,Guess.positive hm hM hc,?_,
    fun _ hx => (hA.segment hx).1,fun _ hx => (hA.segment hx).2.1,
    fun _ hx => hA.speed ht (hs.pos hz) hx⟩
  intro i hi
  have hx := of_all ha i
  have hy : b.guess.active i=false :=
    Bool.eq_false_iff.mpr fun hj => hi (b.guess.mem.mpr hj)
  rw [hy,Bool.false_or] at hx
  exact (Cell.one.sub (apply_ok hM hD i)).pos hx

lemma Ready.step (s : Ready b G δ d U A) (v : Tied U A) :
    Tied (b.next d U) (b.toJet G δ A) :=
  ⟨s.angle.spin v.time Cell.one,fun i => s.angle.spin (v.v i) (s.D i),
    v.L.div s.stretch s.pos,
    fun i => (v.path i).add (s.angle.moment (v.v i) (s.angle.dp.mul (s.D i)) Cell.one s.B),
    fun i => (v.first i).add (v.L.mul (s.angle.mean (v.v i) (s.D i))),
    fun i j => (v.second i j).add (v.L.mul
      (s.angle.moment (v.v i) (s.angle.dp.mul (s.D i)) (v.v j) (s.D j)))⟩
end Loop

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
