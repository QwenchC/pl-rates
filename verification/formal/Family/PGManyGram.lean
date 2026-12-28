import Family.PGManyParam
/-! The four-vector Hilbert-space square completion for the multiple-minimum upper bound. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]


namespace Many.Chart
variable (B : Chart)

lemma du : B.ν*B.J-B.ρ*B.m=B.c := by
  unfold c
  linarith only [B.counit]

lemma xx : B.J^2-B.T+B.τ*(-2*B.z*B.m-B.m^2)+B.c*(B.m-B.i)=0 := by
  unfold T c J m i
  ring

lemma yy : B.τ^2-B.T+2*B.τ*B.ω+B.c*(B.N-B.i)=0 := by
  have h := B.equation
  unfold T c i
  simp only [J,m,D,τ] at h ⊢
  linarith only [h]

lemma xy : B.J*B.τ+B.T+B.τ*(-B.z*B.ω+B.m)+B.c*B.i+B.c*B.ω-B.D*B.J*B.k=0 := by
  have h := congrArg (fun t => B.J*t) B.Dk
  unfold T c i τ
  simp only [J,D,m] at h ⊢
  linarith only [h]

lemma direction : B.k*B.τ+B.ν*B.ω=B.D*B.k := by
  apply mul_left_cancel₀ B.Dp.ne'
  unfold τ
  linarith only [B.nmain,congrArg (fun t => B.k*t) B.Dk,congrArg (fun t => B.D*t) B.Dk]

def from_path (b q : E) (dw : ℝ) :=
  B.c*((B.m-B.i)*‖b‖^2+2*B.i*⟪b,q⟫+(B.N-B.i)*‖q‖^2)+2*B.α*B.e*dw

def core (b q v r : E) (dp dw : ℝ) :=
  ‖B.J • b+B.τ • q+B.k • v-r‖^2 - B.T*‖q-b‖^2 +
  B.τ*(2*⟪q-B.z • b,B.m • b+B.ω • q+r⟫-‖B.m • b‖^2-2*dw) +
  B.from_path b q dw +
  2*B.ν*(⟪B.J • b+v,B.ω • q+r⟫+dw-dp) +
  2*B.ρ*(dw-⟪B.m • b,B.ω • q+r⟫) +
  2*B.D*(dp-dw-⟪B.J • b+v,B.k • q+(B.k-1) • v⟫)

set_option maxHeartbeats 900000 in
omit [CompleteSpace E] in
theorem square (b q v r : E) (dp dw : ℝ) :
    B.core b q v r dp dw =
      ‖r+(B.ν-B.k) • v‖^2 +
      (B.k^2-2*(B.k-1)*B.D-(B.ν-B.k)^2)*‖v‖^2+
      2*(B.D-B.ν)*dp+2*(B.α*B.e+B.ν+B.ρ-B.τ-B.D)*dw := by
  unfold core from_path
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_sub_left,inner_add_left,
    inner_add_right,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_self_eq_norm_sq,
    real_inner_comm b q,real_inner_comm q v,real_inner_comm v r]
  have hh : B.J+B.τ*B.z=B.c := by unfold c;ring
  linarith only [congrArg (fun t => t*‖b‖^2) B.xx,congrArg (fun t => t*‖q‖^2) B.yy,
    congrArg (fun t => t*⟪b,q⟫) B.xy,congrArg (fun t => t*B.ω*⟪b,q⟫) B.du,
    congrArg (fun t => t*⟪b,r⟫) (hh.trans B.du.symm),
    congrArg (fun t => t*B.J*⟪b,v⟫) B.Dk,congrArg (fun t => t*⟪q,v⟫) B.direction]

omit [CompleteSpace E] in
theorem nonneg (b q v r : E) {dp dw : ℝ} (hp : 0 ≤ dp) (hw : 0 ≤ dw) :
    0 ≤ B.core b q v r dp dw := by
  rw [B.square]
  have := B.psd
  have := B.cost
  have := sub_nonneg.mpr B.ns
  positivity

end Many.Chart

#print axioms Many.Chart.square
#print axioms Many.Chart.nonneg
end PL01.Family.PG
