import Papers.BasilOrigin
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval.Uniform
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Trails
variable {q : Plan} {j : Jet} {a K η p : ℝ}
open Relative
open Table
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {g : E → E} {L μ z l : ℝ} {x₀ : E}

def result (q : Plan) (f : E → ℝ) (g : E → E) (L z : ℝ) (x₀ : E) (d c b : ℝ) :=
  if f x₀=z then x₀ else
  let G₀ := L⁻¹ • g x₀
  if cutoff q*√(L*(f x₀-z)) ≤ ‖g x₀‖ then x₀-G₀ else
  let x₁ := x₀-(1+d) • G₀
  x₀-c • G₀-b • (L⁻¹ • g x₁)

def gap (q : Plan) (f : E → ℝ) (g : E → E) (L z : ℝ) (x₀ : E) (d c b : ℝ) :=
  f (result q f g L z x₀ d c b)-z
def uniformLoss (q : Plan) (f : E → ℝ) (g : E → E) (L z : ℝ) (x₀ : E) :=
  let t := gap q f g L z x₀
  q.mean (t q.h q.c₀ q.b₀) (t q.d q.c₁ q.bf)
    (∫ s in (0:ℝ)..1, t (inc q s) q.c₁ q.bf)
def gridLoss (q : Plan) (f : E → ℝ) (g : E → E) (L z : ℝ) (x₀ : E) (n : ℕ) :=
  let t := gap q f g L z x₀
  q.mean (t q.h q.c₀ q.b₀) (t q.d q.c₁ q.bf)
    (avg n (fun i => t (inc q (center n i)) q.c₁ q.bf))

namespace Given
variable (B : Given f g L μ z)
lemma scale_g (hl : 0 < l) (u : E) :
    l • negGrad (B.model x₀ hl) u= -(L⁻¹ • g (x₀+l • u)) := by
  rw [B.grad,smul_neg,smul_inv_smul₀ hl.ne']

lemma branch (hl : 0 < l) (he : l^2=(f x₀-z)/L) (hx : z < f x₀) (q : Plan) (d c b : ℝ) :
    gap q f g L z x₀ d c b=(f x₀-z)*score q (B.model x₀ hl) d c b := by
  have hL := B.pos
  have h₀ : l • negGrad (B.model x₀ hl) 0= -(L⁻¹ • g x₀) := by
    rw [B.scale_g,smul_zero,add_zero]
  have h₁ : x₀+l • ((1+d) • negGrad (B.model x₀ hl) 0)=x₀-(1+d) • (L⁻¹ • g x₀) := by
    rw [smul_comm l,h₀,smul_neg,sub_eq_add_neg]
  have hw (u : E) : (f x₀-z)*(B.model x₀ hl).f u=f (x₀+l • u)-z := by
    rw [B.val,he]
    have hn := sub_pos.mpr hx
    field_simp
  rw [score_eq,hw,gap,result,ite_eq_right hx.ne']
  simp only [B.test hl he]
  split
  · simp only [h₀,sub_eq_add_neg]
  rw [smul_add,smul_comm l c,smul_comm l b,h₀,B.scale_g,h₁,smul_neg,smul_neg]
  simp only [sub_eq_add_neg,add_assoc]
end Given

end PL01.Family.Coin.Seeds.Interval.Uniform
