import Papers.ActionLineLimit
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] 
variable {p ℓ β : ℝ} {x y z : E}
variable {K L α c w a b m k σ Jx δ J M d ρ r T e g ξ j df : ℝ} {X Y P Z : E} {U : State}

namespace Line

variable {F : ℝ → State} {R l u : ℝ → ℝ} {C : ℝ}
variable (B : Model E p ℓ β)

structure Initial (ℓ β a m k : ℝ) (F : ℝ → State) (R : ℝ → ℝ) : Prop where
  sign : ∀ᶠ y in 𝓝[>] a,0<R y ∧ 0<(F y).r ∧ 0≤(F y).d
  pos : Tendsto (fun y => (F y).r) (𝓝[>] a) (𝓝 0)
  edge : Tendsto (fun y => R y*(F y).r) (𝓝[>] a) (𝓝 k)
  tilt : Tendsto (fun y => (F y).t/(F y).r) (𝓝[>] a) (𝓝 (-m))
  first : Tendsto (fun y => (F y).H*(F y).r) (𝓝[>] a) (𝓝 (k*(1-β)))
  second : Tendsto (fun y => (F y).N*(F y).r) (𝓝[>] a) (𝓝 (-k*(β-ℓ)))
  main : Tendsto (fun y => (F y).A*(F y).r^2) (𝓝[>] a) (𝓝 0)
  di : Tendsto (fun y => (F y).I) (𝓝[>] a) (𝓝 0)
  dg : Tendsto (fun y => (F y).G) (𝓝[>] a) (𝓝 0)
  dj : Tendsto (fun y => (F y).J) (𝓝[>] a) (𝓝 0)
  dt : Tendsto (fun y => (F y).T) (𝓝[>] a) (𝓝 0)
namespace Initial
variable (A : Initial ℓ β a m k F R)
include A
lemma mul {f : ℝ → ℝ} {x : ℝ}
    (h : Tendsto (fun y => f y*(F y).r) (𝓝[>] a) (𝓝 x)) :
    Tendsto (fun y => f y*(F y).t) (𝓝[>] a) (𝓝 (x*(-m))) := by
  apply (h.mul A.tilt).congr'
  filter_upwards [A.sign] with y hy
  have t := hy.2.1.ne'
  field_simp

lemma extra : Tendsto (fun y => B.extra (F y) B.X (debt B.sec B.jump)
    (debit (1-β) (β-ℓ) m k B.X B.Y)) (𝓝[>] a) (𝓝 0) := by
  have u := A.mul (f:=fun y => (F y).H) A.first
  have v := A.mul (f:=fun y => (F y).N) A.second
  let c := debit (1-β) (β-ℓ) m k B.X B.Y
  have b := (tendsto_const_nhds (x:=c)).add
    ((A.di.const_mul p).mul_const (B.F 0)) |>.add
      ((((A.dt.mul_const ⟪B.X,B.Y⟫).sub (A.dj.mul_const B.credit)).sub
        (A.dg.mul_const (debt B.sec B.jump))).const_mul (1-ℓ))
  convert (((A.first.mul_const (‖B.X‖^2/2)).add (u.mul_const ⟪B.X,B.Y⟫)).add
    (v.mul_const (‖B.Y‖^2/2))).add b using 2
  · rfl
  unfold c debit
  ring
end Initial
end Line
end PL01.Family.PG.Action
