import Family.Optimal
/-! At zero lower curvature the best possible fixed step reduces to one
strictly increasing scalar equation. -/
open Set Filter Real
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family
variable {κ : Param} {z p : ℝ}

lemma star_reciprocal (hm : κ.m=0) : root κ (starZ κ)=(starZ κ)⁻¹ := by
  rw [← star_root,starV,Param.n,hm]
  simp

lemma F_inverse (hm : κ.m=0) (hz : 0 < z) :
    F κ z z⁻¹ = (π/4-arctan z-κ.a*z)/κ.a := by
  have ha := κ.ha
  rw [F,ite_eq_left hm,J,J,arctan_inv_of_pos hz]
  field_simp
  ring

theorem convex_characterization (hm : κ.m=0) :
    arctan (starZ κ)+κ.a*starZ κ=π/4 := by
  have hz := (star_spec κ).1
  have h := root_eq κ hz.le
  rw [star_reciprocal hm,F_inverse hm hz,div_eq_zero_iff] at h
  linarith only [h.resolve_right κ.ha.ne']

theorem convex_root_unique (hm : κ.m=0) :
    arctan z+κ.a*z=π/4 ↔ z=starZ κ := by
  have h : StrictMono (fun x => arctan x+κ.a*x) := by
    intro x y he
    exact add_lt_add (arctan_strictMono he) (mul_lt_mul_of_pos_left he κ.ha)
  rw [← convex_characterization hm]
  exact h.injective.eq_iff

lemma convex_optimal_factor (hm : κ.m=0) :
    factor κ (starStep κ) = starZ κ := by
  have hz := (star_spec κ).1
  rw [starStep,factor_crit κ hz.le]
  apply (sq_eq_sq₀ (rho_pos _ _).le hz.le).mp
  rw [rho,ratio_sq,star_reciprocal hm,(Param.zero_m hm).1]
  field_simp
  ring

theorem convex_optimal_step (hm : κ.m=0) :
    starStep κ = 1+(1-starZ κ^2)/(2*κ.a*(1+starZ κ^2)) := by
  have hz := (star_spec κ).1
  have ha := κ.ha
  rw [starStep,critical,ite_eq_left hm,convexD,star_reciprocal hm]
  field_simp
  ring

lemma convex_interior (hp : 0 < p) (hp' : p < 1) : Interior p 0 :=
  ⟨hp,hp',by norm_num,hp⟩

theorem convex_best (hp : 0 < p) (hp' : p < 1)
    (hz : arctan z+p/(1-p)*z=π/4) :
    bestStep p 0=1+(1-z^2)/(2*(p/(1-p))*(1+z^2)) ∧
    rate p 0 (bestStep p 0)=z^2 := by
  let H := convex_interior hp hp'
  have hm : (param H).m=0 := by simp [param]
  have he : z=starZ (param H) := (convex_root_unique hm).mp hz
  have h1 : bestStep p 0=starStep (param H) := by rw [bestStep,dite_eq_left H]
  have h2 := zero_lt_one.trans_le (bestStep_mem H.valid).1
  rw [he,rate_interior H h2,h1,convex_optimal_factor hm]
  exact ⟨convex_optimal_step hm,rfl⟩

theorem convex_optimum_exists (hp : 0 < p) (hp' : p < 1) :
    ∃! z : ℝ, arctan z+p/(1-p)*z=π/4 := by
  let H := convex_interior hp hp'
  have hm : (param H).m=0 := by simp [param]
  exact ⟨starZ (param H),convex_characterization hm,fun _ hz => (convex_root_unique hm).mp hz⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem convex_equiv (F : Smooth E) : Strong F 0 ↔ ConvexOn ℝ univ F.f := by
  constructor
  · intro h
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    let u := a • x + b • y
    have h1 := mul_le_mul_of_nonneg_left (h u x) ha
    have h2 := mul_le_mul_of_nonneg_left (h u y) hb
    have h3 : a * ⟪F.g u,x-u⟫ + b * ⟪F.g u,y-u⟫ = 0 := by
      rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right]
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
      simp [u]
    change F.f u ≤ a*F.f x+b*F.f y
    linarith only [h1,h2,h3,congrArg (fun t : ℝ => t*F.f u) hab]
  intro h x y
  simp only [zero_div,zero_mul,add_zero]
  rw [← sub_nonneg]
  apply along_line (C := ‖y-x‖^2/2)
  intro t ht ht'
  have hf : F.f ((1-t) • x+t • y) ≤ (1-t)*F.f x+t*F.f y :=
    h.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht') ht.le (sub_add_cancel _ _)
  have hg := (neg_le_abs _).trans (F.quadratic x (t • (y-x)))
  rw [show x+t • (y-x)=(1-t) • x+t • y by module,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos ht] at hg
  linarith only [hf,hg]

#print axioms convex_best
#print axioms convex_equiv
end PL01.Family
