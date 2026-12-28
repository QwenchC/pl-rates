import PL01.Sign
/-! Derivatives and strict monotonicity for the entire critical branch. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01
variable {a z v : ℝ}

def Xcrit (z v : ℝ) := z*(2*v+z)-1
def Ycrit (a z : ℝ) := 2*b a+z^2-1
def denom (a z v : ℝ) := (b a+v^2)*(b a+z^2)*(1+z^2)*(1+(2*v+z)^2)
def weight (a z v : ℝ) := S a z v/denom a z v/Fv a z v
def sigma (a z : ℝ) := weight a z (root a z)
def rho' (a z : ℝ) := rho a z * Xcrit z (root a z) * sigma a z
def critical' (a z : ℝ) := (2+critical a z)*Ycrit a z*sigma a z

lemma Ycrit_pos (ha : 0 < a) (z : ℝ) : 0 < Ycrit a z := by
  unfold Ycrit
  linarith only [b_gt ha,sq_nonneg z]
lemma sigma_pos (ha : 0 < a) (hz : 0 ≤ z) : 0 < sigma a z := by
  have h1 := Fv_pos ha hz (root_spec ha hz).1
  have hb := bpos ha
  exact div_pos (div_pos (S_pos ha hz) (by unfold denom;positivity)) h1
lemma critical'_pos (ha : 0 < a) (hz : 0 ≤ z) : 0 < critical' a z :=
  mul_pos (mul_pos (add_pos (by norm_num) (critical_pos ha hz)) (Ycrit_pos ha _)) (sigma_pos ha hz)

set_option maxHeartbeats 800000 in
lemma radial_id (ha : 0 < a) (h : 0 < Fv a z v) :
    z/(b a+z^2)-v/(b a+v^2)*(-Fz a z v/Fv a z v) = Xcrit z v*weight a z v := by
  have hb := bpos ha
  suffices z/(b a+z^2)*Fv a z v + v/(b a+v^2)*Fz a z v =
      Xcrit z v*S a z v/denom a z v by
    rw [weight,← mul_div_assoc (Xcrit z v),← mul_div_assoc (Xcrit z v),← this]
    field_simp
    ring
  unfold Fv Fz S denom Xcrit
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma critical_id (ha : 0 < a) (h : 0 < Fv a z v) :
    Xcrit z v*weight a z v + (2*v+z)/(1+(2*v+z)^2)*(2*(-Fz a z v/Fv a z v)+1)-
      z/(1+z^2) = Ycrit a z*weight a z v := by
  have hb := bpos ha
  suffices Xcrit z v*(S a z v/denom a z v) +
      (2*v+z)/(1+(2*v+z)^2)*(-2*Fz a z v+Fv a z v)-z/(1+z^2)*Fv a z v =
      Ycrit a z*(S a z v/denom a z v) by
    apply mul_right_cancel₀ h.ne'
    rw [weight]
    calc
      _ = Xcrit z v*(S a z v/denom a z v) +
          (2*v+z)/(1+(2*v+z)^2)*(-2*Fz a z v+Fv a z v)-z/(1+z^2)*Fv a z v := by
        field_simp
      _ = _ := by rw [this,mul_assoc,div_mul_cancel₀ _ h.ne']
  unfold Fv Fz S denom Xcrit Ycrit
  field_simp
  ring

lemma rho_der (ha : 0 < a) (hz : 0 < z) : HasDerivAt (rho a) (rho' a z) z := by
  have hr := radius_pos ha (root a z)
  have hb := bpos ha
  have hd := (radius_der ha z).div ((radius_der ha _).comp z (root_der ha hz)) hr.ne'
  convert hd using 1 <;> try rfl
  rw [rho',mul_assoc,sigma,← radial_id ha (Fv_pos ha hz.le (root_spec ha hz.le).1),rho,ratio]
  have hv := Fv_pos ha hz.le (root_spec ha hz.le).1
  simp only [Function.comp_apply]
  field_simp

lemma critical_der (ha : 0 < a) (hz : 0 < z) :
    HasDerivAt (critical a) (critical' a z) z := by
  have hm := Mpos z
  have hd := (Mder _).comp z (((root_der ha hz).const_mul 2).add (hasDerivAt_id' z))
  have hv := Fv_pos ha hz.le (root_spec ha hz.le).1
  convert (((rho_der ha hz).mul hd).div (Mder z) hm.ne').sub_const 2 using 1 <;> try rfl
  simp only [critical',rho',sigma,Function.comp_apply,Pi.add_apply,Pi.mul_apply]
  rw [mul_assoc (2+critical a z),← critical_id ha hv,critical,add_sub_cancel]
  field_simp

theorem critical_mono (ha : 0 < a) : StrictMonoOn (critical a) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (critical_cont ha) ?_
  intro z hz
  rw [interior_Ici,mem_Ioi] at hz
  rw [(critical_der ha hz).deriv]
  exact critical'_pos ha hz.le

lemma critical_lt (ha : 0 < a) (hz : 0 ≤ z) : critical a z < boundary a := by
  have h : z < z+1 := by linarith
  refine (critical_mono ha hz (hz.trans h.le) h).trans_le ?_
  apply ge_of_tendsto (critical_limit ha)
  filter_upwards [eventually_ge_atTop (z+1)] with x hx
  exact (critical_mono ha).monotoneOn (hz.trans h.le) (hz.trans (h.le.trans hx)) hx

theorem solve_critical (ha : 0 < a) {d : ℝ} (hd : critical a 0 ≤ d)
    (hd' : d < boundary a) : ∃! z : ℝ, 0 ≤ z ∧ critical a z = d := by
  obtain ⟨y,hy,h⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((critical_limit ha).eventually_const_lt hd')).exists
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hy
    ((critical_cont ha).mono Icc_subset_Ici_self) ⟨hd,h.le⟩
  refine ⟨v,⟨hv.1,hv'⟩,?_⟩
  rintro z ⟨hz,he⟩
  exact (critical_mono ha).injOn hz hv.1 (he.trans hv'.symm)

#print axioms solve_critical
end PL01
