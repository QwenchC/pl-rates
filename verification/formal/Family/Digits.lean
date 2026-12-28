import Family.Brackets
/-! Decimal intervals have rational endpoints, and are checked by the kernel. -/
open Set Real
noncomputable section
namespace PL01.Family.Check

lemma goodC : Interior (1/2) 0 := by constructor <;> norm_num
lemma goodP : Interior (1/2) (19/119) := by constructor <;> norm_num

lemma bestC : bestStep (1/2) 0=starStep C := by rw [bestStep,dite_eq_left goodC,C_eq]
lemma bestP : bestStep (1/2) (19/119)=starStep P := by rw [bestStep,dite_eq_left goodP,P_eq]

lemma opt_step_C : starStep C=1/2+1/(1+starZ C^2) := by
  rw [convex_optimal_step (show C.m=0 by rfl),show C.a=1 by rfl]
  field_simp
  ring

theorem convex_best_digits :
    bestStep (1/2) 0 ∈ Ioo 1.36050414862614175944 1.36050414862614175945 ∧
    rate (1/2) 0 (bestStep (1/2) 0) ∈ Ioo 0.16210944665005234397 0.16210944665005234398 := by
  have hs := (star_spec C).1
  have hl : 0 < zl := by norm_num [zl]
  have hh := zero_lt_one.trans_le (bestStep_mem goodC.valid).1
  rw [rate_interior goodC hh,C_eq,bestC,convex_optimal_factor (show C.m=0 by rfl),opt_step_C]
  have h1 := (sq_lt_sq₀ hl.le hs.le).mpr starC.1
  have h2 := (sq_lt_sq₀ hs.le (hs.trans starC.2).le).mpr starC.2
  refine ⟨⟨?_,?_⟩,⟨lt_trans (by norm_num [zl]) h1,lt_trans h2 (by norm_num [zu])⟩⟩
  · refine lt_of_lt_of_le (show 1.36050414862614175944 < 1/2+1/(1+zu^2) by norm_num [zu]) ?_
    gcongr
  · refine lt_of_le_of_lt ?_ (show 1/2+1/(1+zl^2)<1.36050414862614175945 by norm_num [zl])
    gcongr

def db (z l u : ℝ) := 1/(2*(1+z^2))-3/(2*(1+l^2))+z*l/(1+u^2)
lemma D_eq (z : ℝ) : critical C z=db z (root C z) (root C z) := by
  rw [critical,ite_eq_left (show C.m=0 by rfl),convexD,show C.a=1 by rfl,db]
  field_simp
  ring
lemma db_mono {z l v u w : ℝ} (hz : 0 ≤ z) (hl : 0 ≤ l) (h1 : l ≤ v)
    (hu : 0 ≤ u) (h2 : u ≤ w) : db z l w ≤ db z v u := by
  have hv := hl.trans h1
  unfold db
  gcongr
lemma D_bounds {z l u : ℝ} (hz : 0 ≤ z) (hl : 0 ≤ l) (hf : l ≤ root C z ∧ root C z ≤ u) :
    db z l u ≤ critical C z ∧ critical C z ≤ db z u l := by
  rw [D_eq]
  exact ⟨db_mono hz hl hf.1 (root_pos C hz).le hf.2,
    db_mono hz (root_pos C hz).le hf.2 hl hf.1⟩

theorem convex_breaks :
    1+critical C 0 ∈ Ioo 1.23777460064255855654 1.23777460064255855655 ∧
    1+boundary C ∈ Ioo 1.41421356237309504880 1.41421356237309504881 := by
  have h := D_bounds (z:=base) (by norm_num [base]) (by norm_num [baseL]) base_bounds
  have he : (1+boundary C)^2=2 := by
    have h1 := boundary_eq C
    rw [quadPoly,show B C=2 by norm_num [B,C,Param.n],show C.A=1 by norm_num [Param.A,C]] at h1
    linarith only [h1]
  have hb := boundary_pos C
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact lt_of_lt_of_le (by norm_num [db,base,baseL,baseU]) (add_le_add_right h.1 1)
  · exact lt_of_le_of_lt (add_le_add_right h.2 1) (by norm_num [db,base,baseL,baseU])
  · apply (sq_lt_sq₀ (by norm_num) (by positivity)).mp
    rw [he];norm_num
  · apply (sq_lt_sq₀ (by positivity) (by norm_num)).mp
    rw [he];norm_num

theorem convex_test :
    rate (1/2) 0 (4/3) ∈ Ioo 0.16299101129755122803 0.16299101129755122804 := by
  have hl : 0 ≤ tl := by norm_num [tl]
  have hu : 0 ≤ tu := by norm_num [tu]
  have hv : 0 ≤ tlL := by norm_num [tlL]
  have h1 := (D_bounds hl hv tl_bounds).2
  have h2 := (D_bounds hu (by norm_num [tuL]) tu_bounds).1
  have h3 : 1/3 ∈ Icc (critical C tl) (critical C tu) :=
    ⟨h1.trans (by norm_num [db,tl,tlL,tlU]),le_trans (by norm_num [db,tu,tuL,tuU]) h2⟩
  have hc : ContinuousOn (critical C) (Icc tl tu) :=
    (critical_cont C).mono (fun _ hx => hl.trans hx.1)
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (by norm_num [tl,tu] : tl ≤ tu) hc h3
  have hz' := hl.trans hz.1
  have hm := (root_increasing C).monotoneOn
  have ha := tl_bounds.1.trans (hm hl hz' hz.1)
  have hb := (hm hz' hu hz.2).trans tu_bounds.2
  rw [rate_interior goodC (by norm_num),C_eq,show (4:ℝ)/3=1+critical C z by linarith,
    factor_crit C hz',rho,ratio_sq,(Param.zero_m (show C.m=0 by rfl)).1]
  constructor
  · refine lt_of_lt_of_le (show _ < (1+tl^2)/(1+tuU^2) by norm_num [tl,tuU]) ?_
    have := root_pos C hz'
    gcongr
    exact hz.1
  · refine lt_of_le_of_lt ?_ (show (1+tu^2)/(1+tlL^2)<_ by norm_num [tu,tlL])
    gcongr
    exact hz.2

#print axioms convex_test
#print axioms convex_best_digits

def vmin := (119:ℝ)/100/pu+19/100*pl
def vmax := (119:ℝ)/100/pl+19/100*pu
def rmin := (81/100+pl^2)/(81/100+vmax^2)
def rmax := (81/100+pu^2)/(81/100+vmin^2)

lemma rhoP_range : rmin ≤ rho P (starZ P)^2 ∧ rho P (starZ P)^2 ≤ rmax := by
  have hl : 0 < pl := by norm_num [pl]
  have h1 := starP.1.le
  have h2 := starP.2.le
  have hs := (star_spec P).1
  have he : root P (starZ P)=119/100/starZ P+19/100*starZ P := by
    rw [← star_root,starV,show P.n=119/100 by norm_num [P,Param.n],show P.m= -19/100 by rfl]
    ring
  have h3 : vmin ≤ root P (starZ P) := by rw [vmin,he];gcongr
  have h4 : root P (starZ P) ≤ vmax := by rw [vmax,he];gcongr
  have h5 : 0 < vmin := by norm_num [vmin,pl,pu]
  have h6 := root_pos P hs.le
  rw [rho,ratio_sq,P_b]
  unfold rmin rmax
  constructor <;> gcongr

def k (h : ℝ) := 1-19/100*(h-1)

lemma k_star : k (starStep P)=critK P (starZ P) := by
  rw [k,starStep,add_sub_cancel_left,← critical_eq,show P.m= -19/100 by rfl]
  ring

lemma k_star_sq : k (starStep P)^2=(119/100)^2*rho P (starZ P)^2/(starZ P)^2 := by
  have hz := (star_spec P).1
  have ht : tau P (starZ P)=(starZ P)⁻¹ := by
    rw [← one_div,eq_div_iff hz.ne',mul_comm]
    exact star_product P
  rw [k_star,critK_sq,← target_sq,← tau,ht,show P.n=119/100 by norm_num [P,Param.n]]
  field_simp
  ring

theorem positive_best_digits :
    bestStep (1/2) (19/119) ∈ Ioo 1.36600845823887677284 1.36600845823887677285 ∧
    rate (1/2) (19/119) (bestStep (1/2) (19/119)) ∈
      Ioo 0.15297659990666674580 0.15297659990666674581 := by
  have hh := zero_lt_one.trans_le (bestStep_mem goodP.valid).1
  rw [rate_interior goodP hh,P_eq,bestP,starStep,factor_crit _ (star_spec P).1.le]
  have hl : 0 < pl := by norm_num [pl]
  have hz := (star_spec P).1
  have hr : 0 ≤ rmin := by norm_num [rmin,vmax,pl,pu]
  have hc : 0 < k (starStep P) := k_star.symm ▸ critK_pos P _
  have h1 := starP.1.le
  have h2 := starP.2.le
  have h3 := rhoP_range.1
  have h4 := rhoP_range.2
  have hm : 0 ≤ rmax := le_trans hr (h3.trans h4)
  have h5 : k (starStep P) < k 1.36600845823887677284 := by
    apply (sq_lt_sq₀ hc.le (by norm_num [k])).mp
    rw [k_star_sq]
    refine lt_of_le_of_lt ?_ (show (119/100)^2*rmax/pl^2 < _ by norm_num [k,rmax,vmin,pl,pu])
    gcongr
  have h6 : k 1.36600845823887677285 < k (starStep P) := by
    apply (sq_lt_sq₀ (by norm_num [k]) hc.le).mp
    rw [k_star_sq]
    refine lt_of_lt_of_le (show _ < (119/100)^2*rmin/pu^2 by norm_num [k,rmin,vmax,pl,pu]) ?_
    gcongr
  unfold k starStep at h5 h6
  exact ⟨⟨by linarith only [h5],by linarith only [h6]⟩,
    ⟨lt_of_lt_of_le (by norm_num [rmin,vmax,pl,pu]) h3,
      lt_of_le_of_lt h4 (by norm_num [rmax,vmin,pl,pu])⟩⟩

theorem nonmonotone :
    bestStep (1/2) 0 < bestStep (1/2) (19/119) ∧
    bestStep (1/2) (19/119) > bestStep (1/2) (1/2) := by
  have he : bestStep (1/2) (1/2) = 4/3 := by
    have h : ¬Interior (1/2) (1/2) := fun h => lt_irrefl _ h.hl'
    rw [bestStep,dite_eq_right h];norm_num
  rw [he]
  constructor <;> linarith only [convex_best_digits.1.2,positive_best_digits.1.1]

#print axioms nonmonotone
end PL01.Family.Check
