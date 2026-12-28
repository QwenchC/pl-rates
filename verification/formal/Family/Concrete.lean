import Family.Global
import PL01.AtanCheck
/-! Two exact numerical parameter choices. The small-angle certificates use
the same verified tangent-doubling arithmetic as PL01.AtanCheck. -/
open Set Real
open PL01.Numeric
noncomputable section
namespace PL01.Family.Check

def C : Param := ⟨1,0,by norm_num,by norm_num,by norm_num⟩
def P : Param := ⟨1,-19/100,by norm_num,by norm_num,by norm_num⟩

lemma C_eq (H : Interior (1/2) 0) : param H=C := by
  unfold param C
  congr 1 <;> norm_num
lemma P_eq (H : Interior (1/2) (19/119)) : param H=P := by
  unfold param P
  congr 1 <;> norm_num

lemma P_K : P.K=9/10 := by
  apply (sq_eq_sq₀ P.Kpos.le (by norm_num)).mp
  rw [P.Ksq];norm_num [P,Param.b,Param.A]

lemma P_b : P.b=81/100 := by norm_num [P,Param.b,Param.A]

variable {z v : ℝ}

lemma C_phi (hz : 0 ≤ z) (hv : z ≤ v) :
    F C z v = (arctan ((v-z)/(1+v*z))-v/(1+v^2)+z/(1+z^2))/2-(v+z)/(1+v^2) := by
  rw [F,ite_eq_left (show C.m=0 by rfl),J,J,← diff (hz.trans hv) hz,show C.a=1 by rfl]
  ring

lemma C_neg (hz : 0 ≤ z) (hv : z ≤ v) (t i : ℕ)
    (h : ok false t i 60 = true) (ht : (v-z)/(1+v*z) ≤ val t)
    (hc : ((2:ℝ)^60*val i-v/(1+v^2)+z/(1+z^2))/2-(v+z)/(1+v^2)<0) :
    F C z v < 0 := by
  rw [C_phi hz hv]
  linarith only [atan_upper h ht,hc]

lemma C_pos (hz : 0 ≤ z) (hv : z ≤ v) (t i : ℕ)
    (h : ok true t i 60 = true) (ht : val t ≤ (v-z)/(1+v*z))
    (hc : 0<((2:ℝ)^60*(val i-val i^3)-v/(1+v^2)+z/(1+z^2))/2-(v+z)/(1+v^2)) :
    0 < F C z v := by
  rw [C_phi hz hv]
  linarith only [atan_lower h ht,hc]

def X (z : ℝ) := (z⁻¹-z)/(1+z⁻¹*z)
def Y (z : ℝ) := (starV P z/(9/10)-z/(9/10))/(1+(starV P z/(9/10))*(z/(9/10)))

lemma P_target (hz : 0 < z) : target P z (starV P z) = z⁻¹ := by
  rw [target,starV,sub_add_cancel]
  have := P.npos
  field_simp

lemma P_phi (hz : 0 < z) (hv : z ≤ starV P z) :
    F P z (starV P z)=(arctan (X z)-(9/10)*arctan (Y z))/(19/100) := by
  have hp := hz.le.trans hv
  rw [F,ite_eq_right (by norm_num [P] : P.m ≠ 0),P_target hz,angle,P_K,
    show P.m= -19/100 by rfl,X,Y,← diff (inv_nonneg.mpr hz.le) hz.le,
    ← diff (div_nonneg hp (by norm_num)) (div_nonneg hz.le (by norm_num))]
  ring

lemma direction_bound (κ : Param) (hz : 0 < z) :
    (F κ z (starV κ z) < 0 → starZ κ < z) ∧
    (0 < F κ z (starV κ z) → 0 < starV κ z → z < starZ κ) := by
  obtain ⟨hp,he⟩ := star_spec κ
  have hj : direction κ z=z*(root κ z-starV κ z) := by
    rw [direction,Xcrit,starV];field_simp;ring
  constructor
  · intro hf
    have h := mul_pos hz (sub_pos.mpr (lt_root_of_F κ hz.le hf))
    exact ((direction_mono κ).lt_iff_lt hp.le hz.le).mp (by linarith only [he,h,hj])
  · intro hf hv
    have h := mul_neg_of_pos_of_neg hz (sub_neg.mpr (root_lt_of_F κ hz.le hv hf))
    exact ((direction_mono κ).lt_iff_lt hz.le hp.le).mp (by linarith only [he,h,hj])

lemma P_pos (hz : 0 < z) (hv : z ≤ starV P z) (t i u j : ℕ)
    (h : ok true t i 60 = true) (g : ok false u j 60 = true)
    (ht : val t ≤ X z) (hu : Y z ≤ val u)
    (hc : 9/10*val j < val i-val i^3) : z < starZ P := by
  apply (direction_bound P hz).2 _ (hz.trans_le hv)
  rw [P_phi hz hv]
  exact div_pos (sub_pos.mpr (by linarith only [atan_lower h ht,atan_upper g hu,hc])) (by norm_num)
lemma P_neg (hz : 0 < z) (hv : z ≤ starV P z) (t i u j : ℕ)
    (h : ok false t i 60 = true) (g : ok true u j 60 = true)
    (ht : X z ≤ val t) (hu : val u ≤ Y z)
    (hc : val i < 9/10*(val j-val j^3)) : starZ P < z := by
  apply (direction_bound P hz).1
  rw [P_phi hz hv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (by linarith only [atan_upper h ht,atan_lower g hu,hc]))
    (by norm_num)

lemma C_star_eq : arctan (starZ C)+starZ C=arctan 1 := by
  have h := convex_characterization (show C.m=0 by rfl)
  rwa [show C.a=1 by rfl,one_mul,← arctan_one] at h

lemma C_star_lt (z : ℝ) (h : arctan z+z<arctan 1) : z<starZ C := by
  by_contra! hn
  linarith only [hn,h,C_star_eq,arctan_strictMono.monotone hn]
lemma C_lt_star (z : ℝ) (h : arctan 1<arctan z+z) : starZ C<z := by
  by_contra! hn
  linarith only [hn,h,C_star_eq,arctan_strictMono.monotone hn]

end PL01.Family.Check
