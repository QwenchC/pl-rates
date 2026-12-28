import Papers.KelpGap
import Papers.JettyGauge
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}

structure Side (x y z k V b o w τ : ℝ) : Prop extends Hub x y z k V where
  base : 0<b
  bs : b^2=x^2+y^2
  orient : o=y/b
  angle : x/b^2+τ*o=1
  width : 0<w
  w_sq : 1/w^2=1/b^2+1/z^2
  head : 0≤τ

def lengthT (z t : ℝ) := √(t^2+1/z^2)
lemma lengthT_pos (hz : 0<z) (t : ℝ) : 0<lengthT z t :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (one_div_pos.mpr (sq_pos_of_pos hz)))
lemma lengthT_sq (z t : ℝ) : lengthT z t^2=t^2+1/z^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (one_div_nonneg.mpr (sq_nonneg _)))
lemma lengthT_mono (hs : 0≤ s) (ht : s≤ t) (z : ℝ) : lengthT z s≤lengthT z t :=
  Real.sqrt_le_sqrt (add_le_add_left (pow_le_pow_left₀ hs ht 2) _)
lemma lengthT_ge (hz : 0<z) (t : ℝ) : 1/z≤lengthT z t := by
  apply (sq_le_sq₀ (one_div_pos.mpr hz).le (lengthT_pos hz _).le).mp
  rw [div_pow,one_pow,lengthT_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

namespace Side
variable (H : Side x y z k V b o w τ)
include H
lemma front : 0<o := H.orient.symm ▸ div_pos H.pos H.base
lemma lower (ht : t∈Icc (0:ℝ) τ) (hb : β∈Icc (0:ℝ) (lengthT z t)) :
    East x y z k V b o w τ t (lengthT z t) β (reach b β) :=
  ⟨H.toHub,H.base,H.bs,H.orient,H.angle,H.width,H.w_sq,ht.1,ht.2,lengthT_pos H.height _,
   lengthT_sq _ _,hb.1,hb.2,rfl⟩
lemma cross : reach b (lengthT z τ)=V := by
  have E := H.lower (right_mem_Icc.mpr H.head) (left_mem_Icc.mpr (lengthT_pos H.height _).le)
  exact E.mid.trans E.left
end Side
lemma Second.relax (H : Second x y z r J₀ J₂ T) (ha : J₀≤a) (hb : J₂≤c) :
    Second x y z r a c T :=
  ⟨H.run,fun _ hu => (H.prev _ hu).trans ha,H.own,fun _ hu => (H.last _ hu).trans hb⟩

end PL01.Family.TwoQuery.Pattern
