import Papers.ModeConstant
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

namespace Modes
variable {P : Modes} {A : Ledger}

def lock (P : Modes) (A : Ledger) (c t : ℝ) :=
  c*(A.R t-A.T t)+A.M t*P.s t*(1-P.t t)-P.box t
def outflow (P : Modes) (A : Ledger) (t : ℝ) :=
  A.W t-A.T t-A.M t*P.t t
def inward (P : Modes) (A : Ledger) (c t : ℝ) :=
  A.W t-c*A.R t-A.M t*P.s t
def weigh (P : Modes) (A : Ledger) (p t : ℝ) :=
  P.K t-A.M t+A.W t-A.R t+p*P.I t

namespace At
variable (B : P.At p ℓ c C t) (S : P.Signs A ℓ c t)
variable (T : P.Totals A t)
include B S
lemma dsM : HasDerivAt (fun t => A.M t*P.s t)
    (P.s t*A.J t-c*A.G t) t := by
  convert S.cost.mul B.ds using 1
  all_goals try rfl
  linear_combination -S.rev
lemma dtM : HasDerivAt (fun t => A.M t*P.t t)
    (A.J t-P.t t*(A.G t+A.D t)) t := by
  convert S.cost.mul B.dt using 1
  all_goals try rfl
  linear_combination S.price

include T
lemma lock_d : HasDerivAt (P.lock A c) 0 t := by
  have e := (((T.dg.sub T.dt).const_mul c).add
    ((B.dsM S).mul (B.dt.const_sub 1))).sub B.db
  convert e using 1
  all_goals try rfl
  try simp only [Pi.sub_apply,Pi.mul_apply]
  linear_combination -P.s t*S.price
lemma outflow_d : HasDerivAt (P.outflow A) (P.t t*A.D t) t := by
  convert (T.dj.sub T.dt).sub (B.dtM S) using 1
  all_goals try rfl
  ring
lemma inward_d : HasDerivAt (P.inward A c) ((1-P.s t)*A.J t) t := by
  convert (T.dj.sub (T.dg.const_mul c)).sub (B.dsM S) using 1
  all_goals try rfl
  ring
lemma weigh_d : HasDerivAt (P.weigh A p) (A.D t) t := by
  have e := ((((B.dk.sub S.cost).add T.dj).sub T.dg).add (B.di.const_mul p))
  convert e using 1
  all_goals try rfl
  rw [w]
  ring
end At
end Modes
end PL01.Family.PG.Action
