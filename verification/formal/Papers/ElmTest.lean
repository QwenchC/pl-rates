import Papers.ElmMatrix
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}

structure Match (X : Fit) : Prop where
  yy : Lyy X.g X.k X.s X.L X.ρ X.α X.z+Ryy X.γ X.x X.y X.b X.w X.t X.τ X.l X.β=2*X.a*X.y^2
  zz : Lzz X.g X.s X.L X.ρ X.α X.z+Rzz X.γ X.z X.b X.w X.t X.τ X.l X.β=X.a*X.z^2/X.u
  yx : Lyx X.g X.s X.L X.ρ X.α X.z+
    X.x*Ryy X.γ X.x X.y X.b X.w X.t X.τ X.l X.β/X.y^2+
    X.x*Ry X.x X.y X.b X.w X.t X.τ X.l X.β/X.y=X.a*(X.d+X.x)
theorem Match.stationary {X : Fit} (H : Match X) : X.Stationary := by
  constructor
  · rw [Fit.matrix,west_yy,east_yy,← mul_add,H.yy,mul_div_cancel_left₀ _ X.gain.ne']
  · rw [Fit.matrix,west_yx,east_yx,← mul_add,← add_assoc,H.yx]
    have hu := X.gain
    field_simp
  rw [Fit.matrix,west_zz,east_zz,← mul_add,H.zz,mul_div_cancel_left₀ _ X.gain.ne']
lemma quad_simp (v h k a b : ℝ) : quad v h k a b=
    m₂ v h k*(a*a)+m₁ v h k*(2*a*b)+m₀ v h k*(b*b) := by rw [quad];ring
lemma ref_yy (γ x y b w t τ l β : ℝ) :
    Ryy γ x y b w t τ l β=γ*(t*quad w τ t (y/b^2) (-x/b)+
    l*quad b l β (y/b^2) (-x/b*t/l)) := rfl

end PL01.Family.TwoQuery.Slate
