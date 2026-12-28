import Papers.OasisMoments
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {x : ℝ} {v : ℝ → Point Upper.cfg} {Y : Upper.Data}

namespace Chart
variable (Q : Chart)
def D0 := (Q.R2-Q.V^2)/2
def D1 := (Q.r2-Q.V^2)/2
def n := m₀ Q.w Q.τ Q.t+Q.t/Q.l*m₀ Q.b Q.l Q.β
def P00 := Q.D0
def P01 := Q.k*m₁ Q.W (1/Q.z) Q.s+Q.k/Q.L*m₀ 1 Q.L Q.α
def P02 := m₀ Q.W (1/Q.z) Q.s+Q.s/Q.L*m₀ 1 Q.L Q.α
def P10 := Q.x/Q.B*Q.D1+Q.o*Q.n
def P11 := Q.y/Q.B*Q.D1-Q.x/Q.b*Q.n
def P12 := m₁ Q.w Q.τ Q.t/Q.z+m₀ Q.b Q.l Q.β/(Q.l*Q.z)
namespace Frame
variable {Q : Chart} (H : Q.Frame)
include H
lemma outer_zero (K : Q.Leave) :
    m₁ Q.W (1/Q.z) Q.s+m₁ 1 Q.L Q.α=Q.D0 := by
  have e : (Pattern.reach 1 Q.α)^2=Q.R2 := H.Rsq
  rw [m₁,m₁,(H.west K).left,(H.west K).mid,e,D0]
  ring
lemma outer_one :
    m₁ Q.w Q.τ Q.t+m₁ Q.b Q.l Q.β=Q.D1 := by
  have e : (Pattern.reach Q.b Q.β)^2=Q.r2 := H.rsq
  rw [m₁,m₁,H.east.left,H.east.mid,e,D1]
  ring
omit H in
lemma gap_formula {v h k : ℝ} (hh : 0<h) : Pattern.gap v h k=m₁ v h k-m₀ v h k/h := by
  rw [Pattern.gap,sag_eq];field_simp
lemma J₂_eq : Q.J₂=Q.D1-Q.z*Q.P12 := by
  have hz := H.height
  have hl := H.last
  rw [J₂,j₂,gap_formula H.last,← H.outer_one,P12]
  field_simp
  ring
lemma J₀_eq : Q.J₀=Q.D1-Q.P10 := by
  have he := H.angle
  rw [J₀,j₀,sag_eq,gap_formula H.last,P10,n,← H.outer_one]
  linear_combination (norm:=ring) (m₁ Q.w Q.τ Q.t+m₁ Q.b Q.l Q.β)*he
lemma F₂_eq (K : Q.Leave) : Q.F₂=Q.D0-Q.z*Q.P02 := by
  have hz := H.height
  have hl := H.alpha.trans_le K.long
  rw [F₂,f₂,sag_eq,gap_formula hl,P02,← H.outer_zero K]
  field_simp
  ring
lemma F₀_eq (K : Q.Leave) : Q.F₀=(1-Q.x)*Q.D0-Q.y*Q.P01 := by
  have hl := H.alpha.trans_le K.long
  rw [F₀,f₀,P01,gap_formula hl,← H.outer_zero K]
  linear_combination (norm:=ring) (m₁ Q.W (1/Q.z) Q.s+m₀ 1 Q.L Q.α/Q.L)*H.cent
lemma align : Q.x*Q.P10+Q.y*Q.P11=Q.D1 := by
  rw [P10,P11,H.orient]
  have hb := H.Bpos
  have h := H.base
  field_simp
  linear_combination (norm:=ring) -(Q.D1*Q.b)*H.ellipse
end Frame
end Chart

end PL01.Family.TwoQuery.Slate
