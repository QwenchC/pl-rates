import Papers.FreeIntegral
/-! Convert the integral vector equation of Paper I, §4, into a comparison certificate. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace FreeArc
variable {d r : ℝ} (C : FreeArc κ d r) (D : Axes E)
variable [CompleteSpace E]

def Stop : Prop :=
  (∫ s in (0:ℝ)..C.time 1, C.T D 1 s) + d • C.g D 1 =
    C.P • D.T (angle κ C.z C.v) + (C.z*r) • D.N (angle κ C.z C.v)

lemma coord (h : C.Stop D) :
    (1+κ.m*d)*M C.z*cos (angle κ C.z C.v) = C.ρ-κ.m*C.P ∧
    (1+κ.m*d)*M C.z*sin (angle κ C.z C.v) = C.v*C.ρ+κ.m*(C.z*r) := by
  rw [Stop,C.integral] at h
  have hn := C.normal D one_pos (right_mem_Icc.mpr (C.time_pos one_pos).le)
  rw [C.final_w,C.B_end one_pos,mul_one,mul_one,T,N,C.ang_end one_pos,
    show C.Z D 1 (C.time 1)=_ from eq_sub_of_add_eq h,g,mul_one,
    D.frame (angle κ C.z C.v)] at hn
  have h1 := congrArg (fun v => ⟪v,D.T (angle κ C.z C.v)⟫) hn
  have h2 := congrArg (fun v => ⟪v,D.N (angle κ C.z C.v)⟫) hn
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left,D.NT,D.TN,
    real_inner_self_eq_norm_sq,D.Tnorm,D.Nnorm,sub_self,sin_zero] at h1 h2
  constructor <;> linarith only [h1,h2]

lemma cvx (h : C.Stop D) (hm : κ.m=0) :
    -(1-C.ρ^2)/(2*κ.a*M C.z)+d*M C.z = -C.P*cos (arctan C.v)+C.z*r*sin (arctan C.v) ∧
    M C.z*(J C.v-J C.z)/(2*κ.a) = C.P*sin (arctan C.v)+C.z*r*cos (arctan C.v) := by
  have ha := C.pos
  have hr := C.ratio
  have hM := Mpos C.z
  have hv : (-2*1*C.time 1+κ.a*C.time 1^2)/(2*M C.z*1) = -(1-C.ρ^2)/(2*κ.a*M C.z) := by
    unfold time
    field_simp
    ring
  rw [Stop,C.integral,Z,ite_eq_left hm,hv,C.B_end one_pos,C.final_w,mul_assoc C.v,
    mul_div_cancel_right₀ _ (mul_pos C.ratio one_pos).ne',mul_one,
    angle_convex hm,g,mul_one,Axes.T,Axes.N] at h
  rw [show M C.z/(2*κ.a)*(J C.v-J C.z)=M C.z*(J C.v-J C.z)/(2*κ.a) by ring] at h
  have h1 := congrArg (fun v => ⟪D.e,v⟫) h
  have h2 := congrArg (fun v => ⟪v,D.u⟫) h
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,D.eu,
    real_inner_self_eq_norm_sq,D.en,D.un] at h1 h2
  constructor <;> linarith only [h1,h2]

def certificate (h : C.Stop D) : Pattern κ d r :=
  ⟨C.pos,C.step,C.step',C.z,C.v,C.ρ,C.P,C.Δ,C.base,C.later,C.ratio,C.ratio',C.circle,
    C.angle',C.tangent,C.extra,C.end₁,C.end₂,C.flat,(C.coord D h).1,(C.coord D h).2,
    fun hm => (C.cvx D h hm).1,fun hm => (C.cvx D h hm).2⟩

theorem compare {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (h : C.Stop D) {F : Smooth V} (pl : PL F κ.p) (hl : Strong F κ.lower)
    {x : V} (hf : 0 ≤ F.f x) : F.f (PL01.step F (1+d) x) ≤ r^2*F.f x :=
  (C.certificate D h).step_bound pl hl hf
end FreeArc
end PL01.Family
