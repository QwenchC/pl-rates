import Papers.ActionModes
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

namespace Modes
variable {P : Modes} {A : Ledger}
namespace At
variable (B : P.At p ℓ c C t) (S : P.Signs A ℓ c t)

lemma identity (hg : c*P.t t<P.s t) (A : Ledger) (ℓ : ℝ) :
    P.adj A ℓ c t*P.s t-c*P.first A ℓ c t=P.X t := by
  have he : P.adj A ℓ c t*(P.s t-c*P.t t)=P.X t-c*P.Y t+fee A ℓ t*c*(1-P.t t) :=
    div_mul_cancel₀ _ (sub_pos.mpr hg).ne'
  rw [first,second]
  linear_combination he

include B S
omit B in
lemma df : HasDerivAt (fee A ℓ) ((1-ℓ)*(A.J t-A.G t-A.D t-P.w t)) t :=
  S.cost.const_mul _
lemma da : HasDerivAt (P.adj A ℓ c) (deriv (P.adj A ℓ c) t) t := by
  apply DifferentiableAt.hasDerivAt
  exact (((B.dx.differentiableAt.sub (B.dy.differentiableAt.const_mul c)).add
    (((df S).differentiableAt.mul_const c).mul
      (differentiableAt_const (1:ℝ) |>.sub B.dt.differentiableAt))).div
    (B.ds.differentiableAt.sub (B.dt.differentiableAt.const_mul c)) (sub_pos.mpr B.gap).ne')
lemma dn : HasDerivAt (P.second A ℓ c) (deriv (P.second A ℓ c) t) t :=
  (((((B.da S).sub (df S)).mul B.dt).sub B.dy).differentiableAt).hasDerivAt
lemma dh : HasDerivAt (P.first A ℓ c) (deriv (P.first A ℓ c) t) t :=
  (((B.dn S).add (df S)).differentiableAt).hasDerivAt
lemma changes (T : P.Totals A t) : Moves (P.state A ℓ c) t (P.diff A ℓ c t) :=
  ⟨B.da S,df S,B.dh S,B.dn S,B.ds.div_const c,B.dt,B.di,T.dg,T.dj,T.dt⟩

lemma dsum : deriv (P.first A ℓ c) t=deriv (P.second A ℓ c) t+
    (1-ℓ)*(A.J t-A.G t-A.D t-P.w t) := (B.dh S).unique ((B.dn S).add (df S))

lemma xd :
    deriv (P.adj A ℓ c) t*P.s t+P.adj A ℓ c t*P.ds t-c*deriv (P.first A ℓ c) t=
    P.w t*P.s t-P.u t*P.X t := by
  have h := ((B.da S).mul B.ds).sub ((B.dh S).const_mul c)
  apply h.unique
  apply B.dx.congr_of_eventuallyEq
  filter_upwards [(B.ds.continuousAt.sub (B.dt.continuousAt.const_mul c)).tendsto.eventually
    (lt_mem_nhds (sub_pos.mpr B.gap))] with y hy
  exact identity (sub_pos.mp hy) A ℓ

lemma yd :
    (deriv (P.adj A ℓ c) t-(1-ℓ)*(A.J t-A.G t-A.D t-P.w t))*P.t t+
    (P.adj A ℓ c t-fee A ℓ t)*P.dt t-deriv (P.second A ℓ c) t=
    ℓ*P.w t*P.t t-P.u t*P.Y t := by
  have h := (B.dn S).unique ((((B.da S).sub (df S)).mul B.dt).sub B.dy)
  simp only [Pi.sub_apply] at h
  linear_combination -h
end At
end Modes
end PL01.Family.PG.Action
