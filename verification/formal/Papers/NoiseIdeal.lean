import Papers.NoiseBound
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

def u₀ := m/length
def x₀ := n/length
def S := κ*r₀^4
def bill (c : ℝ) := c*a*X*Y*(1-u₀)
def ideal (c : ℝ) : Plan :=
  ⟨r₀,r₀^4,(1-a)*S,0,c*u₀,c*x₀,
    fun _ => ⟨0,bill c-β*S,√S,0⟩,
    fun q => ⟨S*((q:ℝ)-q^2/2),S*(1-q),(q:ℝ)*√S⟩⟩
lemma spos : 0<S := mul_pos kp (pow_pos rpos _)
lemma lensq : length^2=m^2+n^2 := sq_sqrt (by positivity)
lemma unit : u₀^2+x₀^2=1 := by
  rw [u₀,x₀,div_pow,div_pow,← add_div,← lensq,div_self (sq_pos_of_pos len).ne']

lemma support (z : ℝ) : u₀*Y+x₀*z*X ≤ √(Y^2+z^2*X^2) := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (by positivity)]
  linear_combination (Y^2+z^2*X^2)*unit+sq_nonneg (x₀*Y-u₀*z*X)

lemma ideal_goal (hc : 0≤c) (i : ℚ) :
    Target c (ideal c).Xc (ideal c).α i ((ideal c).row i) := by
  have ha := ap
  have hx := xp
  simp only [Target,ideal,bill,sq_sqrt spos.le]
  linear_combination c*a*X*support (i:ℝ)

lemma ideal_floor (c : ℝ) (v : ℚ) : 0≤((ideal c).bend v).l := by
  have hp := spos
  have hb := bp
  have he : 2*β*(1-a)=1/2 := by unfold β;linear_combination -aa
  simp only [Plan.bend,ideal,mul_pow,sq_sqrt hp.le]
  apply nonneg_of_mul_nonneg_right _ (show 0<4*β by positivity)
  have h : 0 ≤ S*(2*β*(v:ℝ)-1)^2 := by positivity
  unfold β at h he ⊢
  linear_combination h-2*S*he

lemma ideal_source (h : bill c ≤ (1-a)*S/2) (v : ℚ) (hj : 0<j) :
    Cross 0 j ((ideal c).bend v) ((ideal c).row j) := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have e := ideal_floor c v
  simp only [Cross,Plan.bend,ideal,sub_zero,mul_zero,add_zero,mul_pow,sq_sqrt spos.le,β] at e ⊢
  rw [mul_assoc (v:ℝ) (√S),mul_self_sqrt spos.le]
  linear_combination h+(j:ℝ)*e

lemma ideal_ok (hc : 0≤c) (h : bill c ≤ (1-a)*S/2) : Valid c (ideal c) := by
  have hp := spos
  refine ⟨mul_nonneg (sub_nonneg.mpr au.le) hp.le,le_rfl,rpos.le,le_rfl,?_,?_,
    fun i _ => ideal_goal hc i,?_,?_,?_,?_,?_,?_,
    fun v _ => ideal_floor c v,fun v _ _ hj => ideal_source h v hj⟩
  · simp only [ideal,mul_pow,← mul_add,unit,mul_one,le_refl]
  · exact fun _ _ => ⟨le_rfl,sqrt_nonneg _,le_rfl⟩
  · intro i _ j _
    simp [Cross,ideal,mul_self_sqrt hp.le,sq_sqrt hp.le]
  · intro j hj
    have e : (ideal c).far=(ideal c).bend 0 := by simp [Plan.far,Plan.bend,ideal]
    rw [e]
    exact ideal_source h 0 hj
  · intro v hv
    exact mul_nonneg (by exact_mod_cast hv.1.le) (sqrt_nonneg _)
  · exact fun _ _ => le_rfl
  · intro v _
    simp only [ideal,mul_pow,sq_sqrt hp.le]
    exact le_of_eq (by ring)
  intro v _ w _
  simp only [ideal,← sub_mul,mul_pow,sq_sqrt hp.le]
  exact le_of_eq (by ring)

end PL01.Family.Coin.Noise
