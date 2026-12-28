import Papers.AsterMinimax
import Papers.CedarAnalytic
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}

def quad (v h k r s : ℝ) := r^2*m₂ v h k+2*r*s*m₁ v h k+s^2*m₀ v h k
def Lyy (g k s L W α z : ℝ) :=
  g*(s*k^2*m₂ W (1/z) s+k^2/L*m₀ 1 L α)
def Lzz (g s L W α z : ℝ) :=
  g*(s*m₀ W (1/z) s+s^2/L*m₀ 1 L α)
def Ryy (γ x y b w t τ l β : ℝ) :=
  γ*(t*quad w τ t (y/b^2) (-x/b)+l*quad b l β (y/b^2) (-x/b*t/l))
def Rzz (γ z b w t τ l β : ℝ) :=
  γ*(t*m₂ w τ t+m₀ b l β/l)/z^2
def Ry (x y b w t τ l β : ℝ) :=
  y/b^2*(m₁ w τ t+m₁ b l β)-x/b*(m₀ w τ t+t/l*m₀ b l β)
def Lyx (g s L W α z : ℝ) :=
  if g=0 then 0 else s*m₂ W (1/z) s+m₁ 1 L α

lemma left_yy {L : ℝ} (hL : 0<L) (u g k s W α z : ℝ) :
    form W (1/z) s (u*g*s) (d₀ k) e₂ 1 1+
    form 1 L α (u*g*L) g₀ (n₀ k s L) 1 1=u*Lyy g k s L W α z := by
  simp [form,Lyy,d₀,e₂,g₀,n₀,Planar.point]
  field_simp
lemma left_zz {L : ℝ} (hL : 0<L) (u g k s W α z : ℝ) :
    form W (1/z) s (u*g*s) (d₀ k) e₂ 2 2+
    form 1 L α (u*g*L) g₀ (n₀ k s L) 2 2=u*Lzz g s L W α z := by
  simp [form,Lzz,d₀,e₂,g₀,n₀,Planar.point]
  field_simp
lemma left_yx {L : ℝ} (hL : 0<L) (u g k s W α z : ℝ) :
    form W (1/z) s (u*g*s) (d₀ k) e₂ 0 1+
    form 1 L α (u*g*L) g₀ (n₀ k s L) 0 1=u*g*k*(s*m₂ W (1/z) s+m₁ 1 L α) := by
  simp [form,d₀,e₂,g₀,n₀,Planar.point]
  field_simp
lemma right_yy (u γ x y b o z w t τ l β : ℝ) :
    form w τ t (u*γ*t) (d₁ x y b z) (n₁ x o b) 1 1+
    form b l β (u*γ*l) (e₁ x y b) (z₁ x o b z t l) 1 1=u*Ryy γ x y b w t τ l β := by
  simp [form,Ryy,quad,d₁,n₁,e₁,z₁,Planar.point]
  ring
lemma right_zz (hl : 0<l) (hz : 0<z) (u γ x y b o w t τ β : ℝ) :
    form w τ t (u*γ*t) (d₁ x y b z) (n₁ x o b) 2 2+
    form b l β (u*γ*l) (e₁ x y b) (z₁ x o b z t l) 2 2=u*Rzz γ z b w t τ l β := by
  simp [form,Rzz,d₁,n₁,e₁,z₁,Planar.point]
  field_simp

end PL01.Family.TwoQuery.Slate
