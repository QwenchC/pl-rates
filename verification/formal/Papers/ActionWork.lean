import Papers.ActionProx
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}

def toll (l u r : ℝ) := (l+u*r)^2/l

lemma work_bound {D R F : ℝ} (hh : 0<h) (hl : 0<l) (hs : h*l≤1/2)
    (hw : h*l*F≥D^2-h*u*R*D-h*l/2*D^2) :
    D+D^2/(4*l)/h ≤ F+toll l u R*h := by
  have hr := sq_nonneg (D/2-h*(l+u*R))
  have hb := mul_le_mul_of_nonneg_right hs (sq_nonneg D)
  apply le_of_mul_le_mul_left _ (mul_pos hh hl)
  rw [mul_add,mul_add]
  have h1 : h*l*(D^2/(4*l)/h)=D^2/4 := by field_simp
  have h2 : h*l*(toll l u R*h)=h^2*(l+u*R)^2 := by unfold toll;field_simp
  rw [h1,h2]
  linarith only [hr,hw,hb,sq_nonneg D]

namespace Model.Back
variable {B : Model E p ℓ β} (T : B.Back l u h x z g)
include T

lemma work (hx : x∈B.D) (hl : 0<l) (hu : 0≤u) (hh : 0<h) (hs : h*l≤1/2)
    (hz : ‖z‖≤r) :
    ‖x-z‖+‖x-z‖^2/(4*l)/h ≤ B.F x-B.F z+toll l u r*h := by
  have h1 := mul_le_mul_of_nonneg_left (B.semiconvex T.graph hx) (mul_pos hh hl).le
  have h2 := mul_le_mul_of_nonneg_left ((real_inner_le_norm z (x-z)).trans
    (mul_le_mul_of_nonneg_right hz (norm_nonneg _))) (mul_nonneg hh.le hu)
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right B.low
    (sq_nonneg ‖x-z‖)) (mul_pos hh hl).le
  exact work_bound hh hl hs (by linarith only [T.displacement,h1,h2,h3])

lemma action (hx : x∈B.D) (hl : 0<l) (hu : 0≤u) (hh : 0<h) (G : E) :
    h*(l*(p*B.F z-‖G‖^2/2)+u*(B.F z-B.F 0+load B.sec ℓ z-⟪G,z⟫)) +
      ⟪G,x-z⟫+ℓ/2*‖x-z‖^2 ≤ B.F x-B.F z := by
  have hg := B.pl T.dom T.graph
  have hs := B.support T.graph
  have h1 := norm_sub_sq_real G g
  have h2 : p*B.F z-‖G‖^2/2+⟪G,g⟫≤⟪g,g⟫ := by
    rw [real_inner_self_eq_norm_sq]
    linarith only [hg,h1,sq_nonneg ‖G-g‖]
  have h3 := B.semiconvex T.graph hx
  have he (w : E) : ⟪w,x-z⟫=h*(l*⟪w,g⟫+u*⟪w,z⟫) := by
    rw [T.rel,real_inner_smul_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  rw [he g] at h3
  rw [he G]
  linarith only [h3,mul_le_mul_of_nonneg_left hs (mul_nonneg hh.le hu),
    mul_le_mul_of_nonneg_left h2 (mul_pos hh hl).le]
end Model.Back
end PL01.Family.PG.Action
