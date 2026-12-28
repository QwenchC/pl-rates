import Family.Choice
/-! The sharp arc seen in reverse at its right endpoint. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]


namespace Choice
variable (κ : Param) (D : Axes E) {w s : ℝ}

def backTime (w s : ℝ) := (zig κ).time w-M (starZ κ)*s
def past (w s : ℝ) := (zig κ).Z D w (backTime κ w s)-(zig κ).Z D w ((zig κ).time w)
def vel (w s : ℝ) := (-M (starZ κ)) • (zig κ).T D w (backTime κ w s)
def unitLink := D.e+starZ κ • D.u

lemma lastAngles (hw : 0 < w) :
    let θ := (zig κ).ang w ((zig κ).time w)
    cos θ=starZ κ/M (starZ κ) ∧ sin θ=1/M (starZ κ) := by
  have hc := zig_cos κ
  have hs := (zig κ).sin_right hc
  have he : (zig κ).ang w ((zig κ).time w)=(zig κ).sumAng-arctan (starZ κ) := by
    rw [Pattern.ang_end _ hw,Pattern.sumAng,show (zig κ).z=starZ κ from rfl,add_sub_cancel_right]
  dsimp only
  rw [he,cos_sub,sin_sub,hc,hs,sin_arctan,cos_arctan]
  simp [M]

omit [CompleteSpace E] in
lemma back_eventually (hw : 0 < w) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), backTime κ w s ∈ Ioc (0:ℝ) ((zig κ).time w) := by
  have hp : Tendsto (backTime κ w) (𝓝[>] 0) (𝓝 ((zig κ).time w)) := by
    have h : Continuous (backTime κ w) := by unfold backTime;fun_prop
    simpa only [backTime,mul_zero,sub_zero] using h.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  filter_upwards [hp.eventually (lt_mem_nhds ((zig κ).time_pos hw)),self_mem_nhdsWithin] with s hs ht
  exact ⟨hs,sub_le_self _ (mul_nonneg (Mpos _).le (le_of_lt ht))⟩

omit [CompleteSpace E] in
lemma timeDer (w s : ℝ) : HasDerivAt (backTime κ w) (-M (starZ κ)) s := by
  convert (((hasDerivAt_id' s).const_mul (M (starZ κ))).const_sub ((zig κ).time w)) using 1 <;> first | rfl | ring

omit [CompleteSpace E] in
lemma pastDer (hw : 0 < w) (hs : backTime κ w s ∈ Ioc (0:ℝ) ((zig κ).time w)) :
    HasDerivAt (past κ D w) (vel κ D w s) s :=
  (((zig κ).Zder D hw hs).scomp s (timeDer κ w s)).sub_const _

omit [CompleteSpace E] in
lemma backZero (w : ℝ) : backTime κ w 0 = (zig κ).time w := by simp [backTime]

omit [CompleteSpace E] in
lemma pastZero (w : ℝ) : past κ D w 0 = 0 := by simp [past,backZero]

omit [CompleteSpace E] in
lemma vZero (hw : 0 < w) : vel κ D w 0 = starZ κ • D.e-D.u := by
  rw [vel,backZero,Pattern.T,Axes.T,(lastAngles κ hw).1,(lastAngles κ hw).2]
  have h := Mpos (starZ κ)
  match_scalars <;> field_simp

omit [CompleteSpace E] in
lemma initial (hw : 0 < w) :
    HasDerivAt (past κ D w) (starZ κ • D.e-D.u) 0 := by
  rw [← vZero κ D hw]
  exact pastDer κ D hw (by rw [backZero];exact ⟨(zig κ).time_pos hw,le_rfl⟩)

omit [CompleteSpace E] in
lemma first (hw : 0 < w) :
    Tendsto (fun s => s⁻¹ • past κ D w s) (𝓝[>] 0) (𝓝 (starZ κ • D.e-D.u)) := by
  simpa only [zero_add,pastZero,sub_zero] using (initial κ D hw).tendsto_slope_zero_right

omit [CompleteSpace E] in
lemma vDer (hw : 0 < w) :
    HasDerivAt (vel κ D w) ((κ.A*M (starZ κ)/((zig κ).v*rho κ (starZ κ)*w)) • unitLink κ D) 0 := by
  have hh : backTime κ w 0 ∈ Ioc (0:ℝ) ((zig κ).time w) := by
    rw [backZero];exact ⟨(zig κ).time_pos hw,le_rfl⟩
  have hd := (((zig κ).Tder D hw hh).scomp 0 (timeDer κ w 0)).const_smul (-M (starZ κ))
  convert hd using 1 <;> try rfl
  rw [backZero,Pattern.B_end _ hw,Pattern.N,Axes.N,(lastAngles κ hw).1,(lastAngles κ hw).2]
  have h := Mpos (starZ κ)
  unfold unitLink
  rw [show (zig κ).ρ = rho κ (starZ κ) by rfl]
  match_scalars <;> field_simp

omit [CompleteSpace E] in
lemma perpVel (hw : 0 < w) : ⟪unitLink κ D,vel κ D w 0⟫=0 := by
  rw [vZero κ D hw,unitLink,inner_add_left,inner_sub_right,inner_sub_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,D.en,D.un,D.eu,real_inner_comm,D.eu]
  ring

omit [CompleteSpace E] in
lemma acc (hw : 0 < w) :
    k κ κ.d*(M (starZ κ)*w)*
      ⟪unitLink κ D, (κ.A*M (starZ κ)/((zig κ).v*rho κ (starZ κ)*w)) • unitLink κ D⟫=κ.seqB := by
  have hu : ‖unitLink κ D‖^2=1+(starZ κ)^2 := by
    rw [unitLink,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_right,D.eu,D.en,D.un];ring
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
  have hz := (star_spec κ).1
  have hv : (zig κ).v=(κ.n-κ.m*(starZ κ)^2)/(starZ κ) := by
    change root κ (starZ κ)=_
    rw [← star_root κ,starV]
    field_simp
  have he : 0 < κ.n-κ.m*(starZ κ)^2 := by
    rw [show κ.n-κ.m*(starZ κ)^2=(zig κ).v*starZ κ by rw [hv,div_mul_cancel₀ _ hz.ne']]
    exact mul_pos ((zig κ).base.trans_lt (zig κ).later) hz
  have hr := rho_pos κ (starZ κ)
  rw [hv,Param.seqB]
  field_simp
  linear_combination κ.A*(M (starZ κ)^2) * tight_slope κ +
    κ.A*κ.n*rho κ (starZ κ) * Msq (starZ κ)

omit [CompleteSpace E] in
lemma project {f : ℝ → E} {v : E} (h : HasDerivAt f v s) :
    HasDerivAt (fun t => ⟪unitLink κ D,f t⟫) ⟪unitLink κ D,v⟫ s := by
  have hh := (hasDerivAt_const s (unitLink κ D)).inner ℝ h
  rw [inner_zero_left,add_zero] at hh
  exact hh

omit [CompleteSpace E] in
lemma second (hw : 0 < w) :
    Tendsto (fun s => 2*(k κ κ.d*(M (starZ κ)*w))*⟪unitLink κ D,past κ D w s⟫/s^2)
      (𝓝[>] 0) (𝓝 κ.seqB) := by
  let K := k κ κ.d*(M (starZ κ)*w)
  let f := fun s => 2*K*⟪unitLink κ D,past κ D w s⟫
  let f' := fun s => 2*K*⟪unitLink κ D,vel κ D w s⟫
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), HasDerivAt f (f' s) s := by
    filter_upwards [back_eventually κ hw] with s hs
    exact (project κ D (pastDer κ D hw hs)).const_mul _
  have h : HasDerivAt f 0 0 := by
    have hh := (project κ D (initial κ D hw)).const_mul (2*K)
    rw [← vZero κ D hw,perpVel κ D hw,mul_zero] at hh
    exact hh
  apply HasDerivAt.lhopital_zero_nhdsGT (g':=fun s => 2*s) he
  · exact Eventually.of_forall (fun s => by convert (hasDerivAt_id' s).pow 2 using 1 <;> first | rfl | simp)
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    positivity
  · simpa only [f,pastZero,inner_zero_right,mul_zero] using
      h.continuousAt.continuousWithinAt (s:=Ioi 0) |>.tendsto
  · simpa using (show ContinuousWithinAt (fun s : ℝ => s^2) (Ioi 0) 0 by fun_prop).tendsto
  · have hd := (project κ D (vDer κ D hw)).const_mul K
    rw [show K= k κ κ.d*(M (starZ κ)*w) from rfl,acc κ D hw] at hd
    apply hd.tendsto_slope_zero_right.congr'
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    dsimp only [f',K]
    rw [zero_add,perpVel κ D hw,smul_eq_mul]
    field_simp
    ring
end Choice

#print axioms Choice.second
end PL01.Family
