import Family.Peak
/-! The normalized gradient energy is forced and strictly increasing with the critical parameter. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}
variable [CompleteSpace E] {F : Smooth E} {x y : E}

variable {z : ℝ}

def energyAt (κ : Param) (z : ℝ) := κ.a*(1+z^2)/(1+κ.a*(1+z^2))

lemma energyAt_strict (κ : Param) : StrictMonoOn (energyAt κ) (Ici 0) := by
  intro s hs t _ h
  have ha := κ.ha
  have ht := (sq_lt_sq₀ hs (le_trans hs h.le)).mpr h
  unfold energyAt
  field_simp
  linarith only [ht]

lemma constraint_pos (κ : Param) (hz : 0 ≤ z) :
    0 < cpoly κ (critical κ z)-κ.n*rho κ z^2 := by
  let d := critical κ z
  have hr := rho_pos κ z
  have hr' := rho_lt κ hz
  have hM : M z < M (tau κ z) := by
    apply (sq_lt_sq₀ (Mpos _).le (Mpos _).le).mp
    rw [Msq,Msq]
    exact add_lt_add_right ((sq_lt_sq₀ hz (tau_pos κ hz).le).mpr (tau_gt κ hz)) _
  have hn : κ.n*rho κ z < k κ d := by
    apply lt_of_mul_lt_mul_right _ (Mpos z).le
    rw [k,critical_mul]
    exact mul_lt_mul_of_pos_left hM (mul_pos κ.npos hr)
  have hd : 0 < d := critical_pos κ hz
  have h1 := mul_lt_mul_of_pos_left hr' (mul_pos κ.npos hr)
  have h2 := mul_pos hd (lt_trans (mul_pos κ.npos hr) hn)
  have h3 := mul_pos hd κ.npos
  change 0 < cpoly κ d-κ.n*rho κ z^2
  unfold cpoly
  unfold k at hn h2
  unfold Param.n at h3
  linarith only [h1,hn,h2,h3]

lemma canonical_peak (κ : Param) (hz : 0 < z) :
    let C := canonical κ hz.le
    Peak κ z (C.model axes) (C.iteratePt axes 0) (C.iteratePt axes 1) := by
  intro C
  refine ⟨hz,(C.chain axes).trace.objective_pl,(C.chain axes).trace.objective_lower,
    (C.chain axes).trace.objective_nn,?_,?_,?_⟩
  · rw [C.value]
    have := κ.ha
    positivity
  · rw [step,(C.hit axes 0).1,C.step_relation]
  · rw [C.value,C.value,pow_zero,pow_one,one_mul]

namespace Peak
variable (H : Peak κ z F x y)
include H

lemma matching {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {P : Smooth V} {u v : V} (J : Peak κ z P u v) :
    ⟪F.g y,F.g x⟫*P.f u=⟪P.g v,P.g u⟫*F.f x ∧
    ‖F.g x‖^2*P.f u=‖P.g u‖^2*F.f x := by
  have he : ⟪F.g y,F.g x⟫*P.f u=⟪P.g v,P.g u⟫*F.f x := by
    apply mul_left_cancel₀ (critical'_pos κ H.interior.le).ne'
    linear_combination (P.f u)*H.stationary - (F.f x)*J.stationary
  refine ⟨he,?_⟩
  apply mul_left_cancel₀ (constraint_pos κ H.interior.le).ne'
  linear_combination (P.f u)*H.constraint - (F.f x)*J.constraint - 2*k κ (critical κ z)*he

theorem gradient_energy : ‖F.g x‖^2=2*energyAt κ z*F.f x := by
  let C := canonical κ H.interior.le
  have h := (H.matching (canonical_peak κ H.interior)).2
  change ‖F.g x‖^2*(C.model axes).f (C.iteratePt axes 0)=
    ‖(C.model axes).g (C.iteratePt axes 0)‖^2*F.f x at h
  rw [C.value,(C.hit axes 0).1,Pattern.gradAt,pow_zero,pow_zero,C.gnorm _ zero_lt_one,
    mul_one,Msq] at h
  change ‖F.g x‖^2*(1*(1/(2*κ.a)+(1+z^2)/2))=(1+z^2)*F.f x at h
  have ha := κ.ha
  unfold energyAt
  field_simp at h ⊢
  linarith only [h]

end Peak

namespace Peak
variable (H : Peak κ z F x y)
include H

theorem next_energy : ‖F.g y‖^2=2*energyAt κ z*F.f y := by
  rw [H.active.1,H.gradient_energy,H.hit]
  ring

lemma angle :
    ⟪F.g y,F.g x⟫ = rho κ z*cos (canonical κ H.interior.le).sumAng*‖F.g x‖^2 := by
  let C := canonical κ H.interior.le
  have h := H.matching (canonical_peak κ H.interior)
  have h0 : ⟪C.gradAt axes 1,C.gradAt axes 0⟫=rho κ z*cos C.sumAng*‖C.gradAt axes 0‖^2 := by
    rw [Pattern.gradAt,Pattern.gradAt,Pattern.basis,Pattern.basis,Pattern.basis,pow_zero,C.gnorm _ zero_lt_one]
    simp only [Pattern.g,Pattern.nextAxes,Axes.flip,Axes.T,pow_one,
      real_inner_smul_left,real_inner_smul_right,inner_neg_left,inner_add_left,
      real_inner_self_eq_norm_sq,axes.en,show ⟪axes.u,axes.e⟫=0 by rw [real_inner_comm,axes.eu]]
    ring
  let p₀ := C.iteratePt axes 0
  let p₁ := C.iteratePt axes 1
  let P := C.model axes
  have h2 : ⟪P.g p₁,P.g p₀⟫=rho κ z*cos C.sumAng*‖P.g p₀‖^2 := by
    unfold P p₁ p₀
    rw [(C.hit axes 1).1,(C.hit axes 0).1,h0]
  apply mul_right_cancel₀ (show 0 < P.f p₀ from (canonical_peak κ H.interior).pos).ne'
  rw [h.1,mul_assoc,mul_assoc,h.2,h2]
  ring

theorem same {w : ℝ} {u : E} (J : Peak κ w F y u) : z=w := by
  have h := mul_right_cancel₀ H.pos_y.ne' (H.next_energy.symm.trans J.gradient_energy)
  exact (energyAt_strict κ).injOn H.interior.le J.interior.le (mul_left_cancel₀ (by norm_num : (2:ℝ)≠0) h)

end Peak
#print axioms Peak.gradient_energy
#print axioms Peak.same
end PL01.Family
