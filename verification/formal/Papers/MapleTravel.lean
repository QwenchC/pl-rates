import Papers.MapleSteps
import Papers.MaplePort
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}

variable {F : ℝ → Node} {u v h : ℝ}
def line (X : Chart) (a b : ℝ) := Passage X.a X.R X.z X.terminalRadius (1+a) (1+b)
def head (X : Chart) :=
  ∃ d r b T U, Planar.Base X.a X.R r (1+d) 0 b X.z X.terminalRadius T U ∧ line X X.d d
def tail (X : Chart) (a : ℝ) :=
  ∃ d, line X a d ∧ Docked X.a X.R X.z X.terminalRadius (1+d)

lemma full (H : X.Root) (hh : head X) (ht : tail X X.d) : X.Full := by
  obtain ⟨d,r,b,T,U,hb,hp⟩ := hh
  obtain ⟨e,hl,hd⟩ := ht
  exact ((Passage.flip hp).trans hl).close hd H.last_range hb
lemma tail.connect (L : line X u v) (B : tail X v) : tail X u := by
  obtain ⟨d,hp,hd⟩ := B
  exact ⟨d,Passage.trans L hp,hd⟩

structure Through (X : Chart) (F : ℝ → Node) (d : ℝ → ℝ) (v : ℝ) : Prop where
  nn : 0≤v
  run : ∀ t∈Icc (0:ℝ) v, (F t).Good X.z ∧ (F t).showAt X (d t)
  cont : ContinuousOn d (Icc 0 v)

namespace Through
variable {d : ℝ → ℝ} (H : X.Root) (J : Through X F d v)
include H J
lemma line_of : line X (d 0) (d v) := by
  let f := fun t => 1+d t
  have hc : ContinuousOn f (Icc 0 v) := continuousOn_const.add J.cont
  refine ⟨_,isPreconnected_Icc.image f hc,mem_image_of_mem _ (left_mem_Icc.mpr J.nn),
    mem_image_of_mem _ (right_mem_Icc.mpr J.nn),?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact (J.run _ ht).1.cover H (J.run _ ht).2
lemma first (hi : d 0=X.d) (hx : (F v).x=0) : head X := by
  obtain ⟨hg,hq⟩ := J.run _ (right_mem_Icc.mpr J.nn)
  obtain ⟨T,U,hb⟩ := Available.base hq H.pos hg.y H.last_cost
  rw [hx] at hb
  exact ⟨_,_,_,T,U,hb,hi ▸ J.line_of H⟩
lemma finish (hd : Docked X.a X.R X.z X.terminalRadius (1+d v)) :
    tail X (d 0) := ⟨_,J.line_of H,hd⟩
end Through
lemma via (hv : 0≤v) (h : ∀ t∈Icc (0:ℝ) v, Flow F t ∧
    (F t).Good X.z ∧ (F t).showAt X ((F t).d X)) :
    Through X F (fun t => (F t).d X) v :=
  ⟨hv,fun t ht => (h t ht).2,
    fun t ht => ((h t ht).1.d (h t ht).2.1).continuousWithinAt⟩
lemma via_trim (hv : 0≤v) (h : ∀ t∈Icc (0:ℝ) v, Flow F t ∧
    (F t).Good X.z ∧ (F t).showAt X ((F t).paid X)) :
    Through X F (fun t => (F t).paid X) v :=
  ⟨hv,fun t ht => (h t ht).2,
    fun t ht => ((h t ht).1.paid (h t ht).2.1).continuousWithinAt⟩

end PL01.Family.TwoQuery.Slate.Motion
