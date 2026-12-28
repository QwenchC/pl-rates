import Papers.SwingSupport
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

namespace Orbit
variable (O : Orbit κ κ' b d r h e) (D : Axes E)

variable {i j : ℕ} {u : E × ℝ}

lemma read_grad (i : ℕ) : O.grad D i=O.mag i • O.ver D i := rfl

lemma facing (i : ℕ) : O.reading D i=(O.σ*O.mag i) • O.hor D (i+1) := by
  rw [reading,read_grad,read_grad,magSucc,smul_smul,
    show e/r*(r*O.mag i)=e*O.mag i by field_simp [O.C.rpos.ne']]
  rw [O.invV D i]
  module

lemma cost_identity (i : ℕ) (u : E × ℝ) (s : ℝ) :
    2*(PL01.cost κ.m (O.point D i+s • O.hor D i) u-
      ((r^i)^2/(2*κ.a)+‖O.grad D i‖^2/2)) =
      2*(O.G D i).f u+κ.n*‖u.1-O.joint D i‖^2-O.χ D i u.1^2+(s-O.χ D i u.1)^2 := by
  let p := O.joint D i
  let g := O.grad D i
  let R := u.1-p
  have hg : ⟪g,O.hor D i⟫=0 := by
    unfold g
    rw [read_grad,real_inner_smul_left,real_inner_comm,hv,mul_zero]
  have h1 : O.point D i+s • O.hor D i-u.1=g+(s • O.hor D i-R) := by
    unfold R p g point grad
    abel
  have h2 : ‖O.point D i+s • O.hor D i-u.1‖^2 =
      ‖g‖^2+s^2+‖R‖^2-2*s*O.χ D i u.1-2*⟪g,R⟫ := by
    rw [h1,norm_add_sq_real,norm_sub_sq_real,inner_sub_right,real_inner_smul_right,hg,
      norm_smul,horN,Real.norm_eq_abs,mul_one,sq_abs,real_inner_smul_left,real_inner_comm R (O.hor D i),
      show ⟪R,O.hor D i⟫=O.χ D i u.1 by rfl]
    ring
  have h3 : (O.G D i).f u =
      u.2-((r^i)^2/(2*κ.a)+κ.m/2*‖p‖^2)-⟪g,R⟫-κ.m*⟪p,R⟫ := by
    unfold G
    rw [← O.plane D]
    change u.2-((r^i)^2/(2*κ.a)+κ.m/2*‖p‖^2)-⟪g+κ.m • p,R⟫=_
    rw [inner_add_left,real_inner_smul_left]
    ring
  have h4 : ‖u.1‖^2=‖p‖^2+‖R‖^2+2*⟪p,R⟫ := by
    rw [add_right_comm,← norm_add_sq_real,show p+R=u.1 by unfold R;abel]
  rw [PL01.cost,energy,h2,h3,h4,Param.n]
  change 2*(u.2-κ.m/2*(‖p‖^2+‖R‖^2+2*⟪p,R⟫)+_/2-((r^i)^2/(2*κ.a)+‖g‖^2/2))=
    2*_+(1-κ.m)*‖R‖^2-O.χ D i u.1^2+_
  ring

variable [FiniteDimensional ℝ E]
lemma liftStrict (hm : 0 < κ.m) (hi : O.Xi ≤ 1) (i : ℕ) (hu : u ∈ hull (O.stream D).trace.S)
    {s : ℝ} (hs : s ≠ 0) :
    (r^i)^2/(2*κ.a)+‖O.grad D i‖^2/2 <
    PL01.cost κ.m (O.point D i+s • O.hor D i) u := by
  obtain ⟨h0,h1,h2⟩ := O.envelopeSupport D hm i hu
  have hv := mul_le_mul_of_nonneg_left (O.length_sq D i u.1) κ.npos.le
  have he := O.cost_identity D i u s
  have hc := sq_nonneg (s-O.χ D i u.1)
  by_cases hx : O.χ D i u.1=0
  · rw [hx,sub_zero] at he
    linarith only [h0,he,sq_pos_of_ne_zero hs,mul_nonneg κ.npos.le
      (sq_nonneg ‖u.1-O.joint D i‖)]
  have h := Choice.strict hm κ.npos O.cpos (O.chord.trans O.wide)
    O.cost_pos hi h0 hx h1 (Y:=O.ψ D i u.1) h2
  unfold Param.n at hv he h
  linarith only [hv,he,hc,h]

variable [CompleteSpace E]

theorem unique (hm : 0 < κ.m) (hi : O.Xi ≤ 1) (i : ℕ)
    {s : ℝ} (hs : s ≠ 0) :
    (O.full D).f (O.point D i) <
      (O.full D).f (O.point D i+s • O.hor D i) := by
  rw [(O.hit D i).2,← O.price D]
  exact O.liftStrict D hm hi i ((O.stream D).trace.lift.mem _) hs


end Orbit

end Relative.ScalePath
end PL01.Family
