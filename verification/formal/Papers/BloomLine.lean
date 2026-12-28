import Papers.BloomLocal
import Papers.BloomMatrix
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Upper.Jacobian
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
@[simp] lemma point0 : point 0=c^2/2 := rfl
@[simp] lemma point1 : point 1=c := rfl
@[simp] lemma point2 : point 2=c^2 := rfl
@[simp] lemma point3 : point 3=c := rfl
@[simp] lemma point4 : point 4=1 := rfl
@[simp] lemma point5 : point 5=c^2/2 := rfl

def line (v : Vec) (s : ℝ) : Vec := fun i => point i+s*v i
lemma line_zero (v : Vec) : line v 0=point := by ext i;simp [line]

lemma along (v : Vec) (i : Fin 6) :
    HasDerivAt (fun s => line v s i) (v i) 0 := by
  simpa [line] using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (point i))
def action (v : Vec) : Vec :=
  ![-v 1, -c^3*v 1+c^2*v 5, -c*v 1+v 2+c*v 3+c^2*v 4,
    -2*c*v 1-c^2*v 4, c*v 1-v 2, v 0-3*c/2*v 1-c^2/2*v 4]

lemma tangent (v : Vec) : HasDerivAt (slice ∘ line v) (action v) 0 := by
  have h := along v
  have hp := pos
  have hk : line v 0 4≠0 := by rw [line_zero]; exact one_ne_zero
  have hb : line v 0 1≠0 := by rw [line_zero]; exact hp.ne'
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (h 1).const_sub c
  · convert! (((h 5).mul (h 1)).sub (((h 1).pow 3).div_const 2)).const_mul c using 1
    norm_num [line_zero,action];ring
  · convert! ((h 1).mul (h 3)).sub (((((h 1).const_mul (2*c)).sub (h 2))).div (h 4) hk) using 1
    norm_num [line_zero,action];ring
  · convert! (((h 1).const_mul c).add (((h 1).const_mul c).div (h 4) hk)).sub
      (((h 1).pow 2).const_mul 2) using 1
    norm_num [line_zero,action];ring
  · convert! (((h 1).const_mul c).sub (h 2)).div (h 4) hk using 1
    norm_num [line_zero,action];ring
  · convert! (((h 0).mul_const c).div ((h 4).mul (h 1)) (mul_ne_zero hk hb)).sub
      (((h 1).pow 2).div_const 2) using 1
    norm_num [line_zero,action]
    field_simp
    ring

end PL01.Family.TwoQuery.Slate.Upper.Jacobian
