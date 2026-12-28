import Papers.AsterCost
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

def stream (v c : ℝ) (D Z : Vec) (t : ℝ) : Vec :=
  fun i => c*(D i*(t/cap v t)+Z i)
def densityV (v c t : ℝ) := c/cap v t

structure Active (v h k : ℝ) : Prop extends Sector v h k where
  last : 0<k

lemma stream_tip (hv : 0<v) (hh : 0<h) (c : ℝ) (D Z : Vec) (i : Fin 3) :
    stream v c D Z (reach v h) i=c*(D i/h+Z i) := by
  rw [stream,cap_reach hv hh.le]
  have hr := reach_pos hv h
  field_simp
lemma density_tip (hv : 0<v) (hh : 0≤h) (c : ℝ) :
    densityV v c (reach v h)=c/(reach v h*h) := by rw [densityV,cap_reach hv hh]
namespace Active
variable (H : Active v h k)
include H

lemma first : 0<h := H.last.trans_le H.order
lemma cap (ht : t∈Icc (reach v h) (reach v k)) : 0<Pattern.cap v t :=
  cap_pos ⟨(H.range ht).1,ht.2.trans_lt (reach_lt H.pos H.last)⟩
lemma slope : StrictMonoOn (fun t => t/Pattern.cap v t) (Icc (reach v h) (reach v k)) := by
  intro u hu t ht he
  exact div_lt_div₀ he (cap_anti H.pos (H.range hu).1 he.le) (H.range ht).1 (H.cap ht)
lemma strict (hc : 0<c) (hd : 0<D i) (Z : Vec) :
    StrictMonoOn (fun t => stream v c D Z t i) (Icc (reach v h) (reach v k)) := by
  intro t ht x hx he
  exact mul_lt_mul_of_pos_left (add_lt_add_left (mul_lt_mul_of_pos_left (H.slope ht hx he) hd) _) hc

lemma sheet (hc : 0<c) (hd : ∀ i,0≤D i) (Z : Vec) :
    Sheet (reach v h) (reach v k) (stream v c D Z) (densityV v c) := by
  have hg : ContinuousOn (fun t => t/Pattern.cap v t) (Icc (reach v h) (reach v k)) :=
    (continuousOn_id' _).div (cap_cont v).continuousOn (fun _ ht => (H.cap ht).ne')
  refine ⟨H.sorted,fun i => continuousOn_const.mul
    ((continuousOn_const.mul hg).add continuousOn_const),
    continuousOn_const.div (cap_cont v).continuousOn (fun _ ht => (H.cap ht).ne'),?_,
    fun _ ht => div_pos hc (H.cap ht)⟩
  intro i u hu t ht he
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (H.slope.monotoneOn hu ht he) (hd i)) _) hc.le
end Active

end PL01.Family.TwoQuery.Pattern
