import Papers.ActionTrial
import Papers.DescentStart
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] 
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}


variable {V W : ℝ → E → ℝ} {f : ℝ → ℝ}

lemma retreat (t : ℝ) : Tendsto (fun h : ℝ => t-h) (𝓝[>] 0) (𝓝 t) := by
  simpa using right_id.const_sub t

lemma retreat_slope (h : HasDerivAt f r t) :
    Tendsto (fun w => (f t-f (t-w))/w) (𝓝[>] 0) (𝓝 r) := by
  have he : Tendsto (fun w : ℝ => t-w) (𝓝[>] 0) (𝓝[≠] t) :=
    tendsto_inf.mpr ⟨retreat t,tendsto_principal.mpr
      (right_pos.mono fun _ hw => (sub_lt_self _ hw).ne)⟩
  apply ((hasDerivAt_iff_tendsto_slope.mp h).comp he).congr'
  exact Eventually.of_forall fun w => by
    simp only [Function.comp_apply,slope_def_field,sub_right_comm t w t,sub_self,zero_sub]
    rw [← neg_sub (f t) (f (t-w)),neg_div_neg_eq]

def Along (V : ℝ → E → ℝ) (t : ℝ) (x d : E) (v : ℝ) : Prop :=
  ∀ Z : ℝ → E, Tendsto Z (𝓝[>] 0) (𝓝 x) →
    Tendsto (fun h => ‖x-Z h‖^2/h) (𝓝[>] 0) (𝓝 0) →
    Tendsto (fun h => (V t x-V (t-h) (Z h)-⟪d,x-Z h⟫)/h) (𝓝[>] 0) (𝓝 v)

namespace Along
lemma nearby (h : Along V t x d a) (Z : ℝ → E) (hz : Tendsto Z (𝓝[>] 0) (𝓝 x))
    (hs : Tendsto (fun w => ‖x-Z w‖^2/w) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun w => V (t-w) (Z w)) (𝓝[>] 0) (𝓝 (V t x)) := by
  have H := (tendsto_const_nhds (x:=V t x)).sub (((h Z hz hs).mul right_id).add
    ((tendsto_const_nhds (x:=d)).inner (hz.const_sub x)))
  simp only [mul_zero,sub_self,inner_zero_right,add_zero,sub_zero] at H
  apply H.congr'
  filter_upwards [right_pos] with w hw
  rw [div_mul_cancel₀ _ hw.ne']
  ring

lemma add (h : Along V t x d a) (h' : Along W t x g b) :
    Along (fun s z => V s z+W s z) t x (d+g) (a+b) := by
  intro Z hz hs
  apply ((h Z hz hs).add (h' Z hz hs)).congr'
  exact Eventually.of_forall fun w => by simp only [inner_add_left];ring

lemma sub (h : Along V t x d a) (h' : Along W t x g b) :
    Along (fun s z => V s z-W s z) t x (d-g) (a-b) := by
  intro Z hz hs
  apply ((h Z hz hs).sub (h' Z hz hs)).congr'
  exact Eventually.of_forall fun w => by simp only [inner_sub_left];ring

lemma leftMul (h : Along V t x d a) (hf : HasDerivAt f r t) :
    Along (fun s z => f s*V s z) t x (f t • d) (r*V t x+f t*a) := by
  intro Z hz hs
  apply (((retreat_slope hf).mul (h.nearby Z hz hs)).add
    ((h Z hz hs).const_mul (f t))).congr'
  exact Eventually.of_forall fun w => by simp only [real_inner_smul_left];ring

lemma time (hf : HasDerivAt f a t) (x : E) : Along (fun s _ => f s) t x 0 a := by
  intro Z _ _
  simpa only [inner_zero_left,sub_zero] using retreat_slope hf
end Along
end PL01.Family.PG.Action
