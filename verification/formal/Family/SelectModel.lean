import Family.StrictHull
/-! Uniqueness on every search line of the stationary model under the scalar criterion. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Choice

variable (κ : Param) (D : Axes E) {i j : ℕ} {u : E × ℝ}

local notation "C" => (zig κ)
local notation "r" => (rho κ (starZ κ))
local notation "Sg" => (Pattern.chain (zig κ) D)

lemma cost_identity (i : ℕ) (u : E × ℝ) (s : ℝ) :
    2*(cost κ.m ((C).iteratePt D i+s • hor κ D i) u-
      ((r^i)^2/(2*κ.a)+‖(C).gradAt D i‖^2/2)) =
      2*(G κ D i).f u+κ.n*‖u.1-(C).basePt D i‖^2-X κ D i u.1^2+(s-X κ D i u.1)^2 := by
  let p := (C).basePt D i
  let g := (C).gradAt D i
  let R := u.1-p
  have hg : ⟪g,hor κ D i⟫=0 := by
    unfold g
    rw [grad,real_inner_smul_left,real_inner_comm,hv,mul_zero]
  have h1 : (C).iteratePt D i+s • hor κ D i-u.1=g+(s • hor κ D i-R) := by
    unfold R p g Pattern.iteratePt
    abel
  have h2 : ‖(C).iteratePt D i+s • hor κ D i-u.1‖^2 =
      ‖g‖^2+s^2+‖R‖^2-2*s*X κ D i u.1-2*⟪g,R⟫ := by
    rw [h1,norm_add_sq_real,norm_sub_sq_real,inner_sub_right,real_inner_smul_right,hg,
      norm_smul,horN,Real.norm_eq_abs,mul_one,sq_abs,real_inner_smul_left,real_inner_comm R (hor κ D i),
      show ⟪R,hor κ D i⟫=X κ D i u.1 by rfl]
    ring
  have h3 : (G κ D i).f u =
      u.2-((r^i)^2/(2*κ.a)+κ.m/2*‖p‖^2)-⟪g,R⟫-κ.m*⟪p,R⟫ := by
    change u.2-((r^i)^2/(2*κ.a)+κ.m/2*‖p‖^2)-⟪g+κ.m • p,R⟫=_
    rw [inner_add_left,real_inner_smul_left]
    ring
  have h4 : ‖u.1‖^2=‖p‖^2+‖R‖^2+2*⟪p,R⟫ := by
    rw [add_right_comm,← norm_add_sq_real,show p+R=u.1 by unfold R;abel]
  rw [cost,energy,h2,h3,h4,Param.n]
  change 2*(u.2-κ.m/2*(‖p‖^2+‖R‖^2+2*⟪p,R⟫)+_/2-((r^i)^2/(2*κ.a)+‖g‖^2/2))=
    2*_+(1-κ.m)*‖R‖^2-X κ D i u.1^2+_
  ring

variable [FiniteDimensional ℝ E]
lemma liftStrict (hm : 0 < κ.m) (hi : κ.Xi ≤ 1) (i : ℕ) (hu : u ∈ hull (Sg).trace.S)
    {s : ℝ} (hs : s ≠ 0) :
    (r^i)^2/(2*κ.a)+‖(C).gradAt D i‖^2/2 <
    cost κ.m ((C).iteratePt D i+s • hor κ D i) u := by
  obtain ⟨h0,h1,h2⟩ := envelopeSupport κ D hm i hu
  have hv := mul_le_mul_of_nonneg_left (hvNorm κ D i u.1) κ.npos.le
  have he := cost_identity κ D i u s
  have hc := sq_nonneg (s-X κ D i u.1)
  by_cases hx : X κ D i u.1=0
  · rw [hx,sub_zero] at he
    linarith only [h0,he,sq_pos_of_ne_zero hs,mul_nonneg κ.npos.le
      (sq_nonneg ‖u.1-(C).basePt D i‖)]
  have h := Choice.strict hm κ.npos (zero_lt_one.trans κ.cgt) ((star_interval κ).2.trans κ.cgt)
    κ.seqBpos hi h0 hx h1 (Y:=Y κ D i u.1) h2
  unfold Param.n at hv he h
  linarith only [hv,he,hc,h]

variable [CompleteSpace E]

theorem unique (hm : 0 < κ.m) (hi : κ.Xi ≤ 1) (i : ℕ)
    {s : ℝ} (hs : s ≠ 0) :
    ((C).model D).f ((C).iteratePt D i) <
      ((C).model D).f ((C).iteratePt D i+s • hor κ D i) := by
  rw [((C).hit D i).2]
  exact liftStrict κ D hm hi i ((Sg).trace.lift.mem _) hs

theorem lineUnique (hm : 0 < κ.m) (hi : κ.Xi ≤ 1) (i : ℕ)
    (t : ℝ) (ht : ((C).model D).f (step ((C).model D) t ((C).iteratePt D i)) ≤
      ((C).model D).f ((C).iteratePt D (i+1))) :
    step ((C).model D) t ((C).iteratePt D i)=(C).iteratePt D (i+1) := by
  let w := (1+κ.d-t)*mag κ i
  have he : step ((C).model D) t ((C).iteratePt D i) =
      (C).iteratePt D (i+1)+w • hor κ D (i+1) := by
    rw [step,((C).hit D i).1,← (C).step_relation,grad,horSucc]
    unfold w Param.d
    module
  rw [he] at ht ⊢
  by_cases hz : w=0
  · rw [hz,zero_smul,add_zero]
  exact False.elim ((unique κ D hm hi (i+1) hz).not_ge ht)

#print axioms unique
#print axioms lineUnique
end Choice
end PL01.Family
