import Papers.ActionTouchLimit
import Papers.ActionAppend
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

variable (hc : ∀ s∈Ioc a b,Chart p ℓ s b F R l u C)
variable (h0 : Initial ℓ β a m k F R)
variable (h1 : Terminal ℓ β L w m k σ M Jx (F b))
include hc h0 h1
theorem upper (hab : a<b) (hr : 0<r) (hl : 0<ℓ+r) (hw : w=r+p) (hk : R b*r=w)
    (hi : R b+p*((F b).I+σ)=L^2) (hℓ : -1≤ℓ) (hL : 0<L) :
    Transfer.Upper p ℓ β (1/L) := by
  apply reduce_upper hℓ (h1.low.trans h1.hi) hL
  intro E i1 i2 i3 B
  apply h1.result B hr hl hw hk hi
  intro z hz
  exact Model.Sweep.singular hab hz (fun t ht => B.chart (hc t ht) B.direct _) (h0.touch B)
end Line
end PL01.Family.PG.Action
