import Family.PairTest
import Family.Digits
import PL01.Sample
/-! Conversion of the independently certified optimum intervals. -/
open Real Set Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {x y z o : E} {s d d' Q Q' j j' Γ P t T : ℝ}


lemma lower_all (F : Smooth E) : Strong F (-1) := by
  intro x y
  have hh := (abs_le.mp (F.quadratic x (y-x))).1
  rw [add_sub_cancel] at hh
  linarith only [hh]

lemma unrestricted {p h : ℝ} (hp : 0 < p) (hp' : p < 1) (hh : 0 < h) (hh' : h < 2) :
    rate p (-1) h = PL01.rate p h := by
  let A := PL01.exact_rate.{0} hp hp' hh hh'
  let B := exact_rate.{0} (p:=p) (ℓ:= -1) ⟨hp,hp'.le,le_rfl,by linarith only [hp]⟩ h
  apply le_antisymm
  · obtain ⟨F,x,pl,_,hn,_,hx,ht⟩ := B.sharp
    have hm := A.upper F pl hn x 1
    rw [ht,pow_one,pow_one] at hm
    exact le_of_mul_le_mul_right hm hx
  obtain ⟨F,x,pl,hn,_,hx,ht⟩ := A.sharp
  have hm := B.upper F pl (lower_all F) hn x 1
  rw [ht,pow_one,pow_one] at hm
  exact le_of_mul_le_mul_right hm hx

lemma unrestricted_best {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    bestStep p (-1) = PL01.bestStep p := by
  have hi : Interior p (-1) := ⟨hp,hp',le_rfl,by linarith only [hp]⟩
  have hh := PL01.bestStep_mem hp hp'
  have hh' : PL01.bestStep p < 2 := by linarith only [hh.2,PL01.boundary_lt (div_pos hp (sub_pos.mpr hp'))]
  have h := bestStep_mem hi.valid
  by_contra ne
  have h1 := optimal_step hi.valid (Ne.symm ne)
  rw [unrestricted hp hp' (zero_lt_one.trans_le h.1) h.2,
    unrestricted hp hp' (zero_lt_one.trans hh.1) hh'] at h1
  exact h1.not_ge (PL01.optimal_step hp hp' ne).le

lemma j_lower (κ : Param) (hm : 0 ≤ κ.m) :
    κ.n*κ.Q ≤ (k κ κ.d)^2*κ.j := by
  have hz := (star_spec κ).1
  have hn := κ.npos
  have hr := root_pos κ hz.le
  have ht : tau κ (starZ κ)=(starZ κ)⁻¹ := by
    rw [← one_div,eq_div_iff hz.ne',mul_comm]
    exact star_product κ
  have h1 := congrArg (fun x => x^2) (critical_mul κ (starZ κ))
  simp only [mul_pow,Msq,ht] at h1
  have h2 : (k κ κ.d)^2*starZ κ^2=κ.n^2*κ.Q := by
    rw [k,Param.d,Param.Q]
    field_simp at h1
    exact mul_right_cancel₀ (show 1+starZ κ^2≠0 by positivity) (by linarith only [h1])
  rw [Param.j,← mul_div_assoc,le_div_iff₀ hr]
  apply le_of_mul_le_mul_right _ hz
  rw [← star_root,starV]
  field_simp
  linarith only [h2,mul_nonneg (mul_nonneg (mul_nonneg hn.le κ.Qpos.le) hm)
    (sq_nonneg (starZ κ))]

namespace Check
def G : Param := ⟨1,1/2,by norm_num,by norm_num,by norm_num⟩
lemma goodG : Interior (1/2) (-1) := by constructor <;> norm_num
lemma G_eq : param goodG=G := by unfold param G;congr 1 <;> norm_num
lemma G_p : G.p=1/2 := by norm_num [G,Param.p]
lemma C_p : C.p=1/2 := by norm_num [C,Param.p]
lemma G_lower : G.lower= -1 := by norm_num [G,Param.lower]
lemma C_lower : C.lower=0 := by norm_num [C,Param.lower]
lemma G_n : G.n=1/2 := by norm_num [G,Param.n]
lemma C_n : C.n=1 := by norm_num [C,Param.n]
lemma G_m : G.m=1/2 := rfl
lemma C_m : C.m=0 := rfl

theorem G_digits :
    G.d ∈ Ioo 0.32358828207848280028 0.32358828207848280029 ∧
    G.Q ∈ Ioo 0.18249316420343968274 0.18249316420343968275 := by
  have hp : (0:ℝ)<1/2 := by norm_num
  have hp' : (1:ℝ)/2<1 := by norm_num
  have h := PL01.Numeric.example_best
  rw [← unrestricted_best hp hp'] at h
  have hh := bestStep_mem goodG.valid
  rw [← unrestricted hp hp' (zero_lt_one.trans_le hh.1) hh.2,← optimum,
    optimum_interior goodG,bestStep,dite_eq_left goodG,G_eq] at h
  change (1+G.d) ∈ _ ∧ G.Q ∈ _ at h
  exact ⟨⟨by linarith only [h.1.1],by linarith only [h.1.2]⟩,h.2⟩

theorem C_digits :
    C.d ∈ Ioo 0.36050414862614175944 0.36050414862614175945 ∧
    C.Q ∈ Ioo 0.16210944665005234397 0.16210944665005234398 := by
  have h := convex_best_digits
  rw [← optimum,optimum_interior goodC,bestStep,dite_eq_left goodC,C_eq] at h
  change (1+C.d) ∈ _ ∧ C.Q ∈ _ at h
  exact ⟨⟨by linarith only [h.1.1],by linarith only [h.1.2]⟩,h.2⟩

lemma Gj : 0.06 < G.j := by
  have h1 := j_lower G (by rw [G_m];norm_num)
  rw [G_n,PL01.Family.k,G_m] at h1
  have h2 : 1+1/2*G.d<1.2 := by linarith only [G_digits.1.2]
  have h3 : 0 < G.d := G.dpos
  linarith only [h1,G_digits.2.1,mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (by positivity) (by norm_num)).mpr h2.le) G.jpos.le]

lemma Cj : 0.16 < C.j := by
  have h := j_lower C C_m.ge
  rw [C_n,PL01.Family.k,C_m] at h
  linarith only [h,C_digits.2.1]

#print axioms G_digits
#print axioms C_digits
end Check
end PL01.Family
