import Papers.OrchidReport
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval.Table
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Trails
open Trails.Arc.Shield
variable {p x y : ℝ} {n : ℕ}

lemma increment (p s : ℝ) :
    inc (sample p) s=a₀*(1-(sample p).t*(W a₀/2-W a₀*s)) := by
  simp only [inc,diam,sample,Recipe.plan,Recipe.d,tri]
  ring

theorem parameters (p : ℝ) : let z := sample p
    z.π'=1-a₀+a₀*z.t/2 ∧ z.π'-z.β=1-a₀-a₀*z.t/2+a₀^2*z.t ∧
    z.β=a₀*(1-a₀)*z.t ∧ z.s=z.t*W a₀/(2*a₀) ∧
    z.d=a₀*(1-z.t*(W a₀/2)) ∧ z.dm=a₀*(1-z.t*a₀*(W a₀/2)) ∧
    z.b₀=z.b+z.s*(0-z.π') ∧ z.bf=z.b+z.s*(1-z.π') ∧
    z.c₀=1+z.h+z.r-z.s*(0-z.π') ∧ z.c₁=1+z.h+z.r-z.s*(1-z.π') := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,rfl,?_,rfl⟩
  · simp only [sample,Recipe.plan,Recipe.p',tri]; ring
  · simp only [sample,Plan.β,Recipe.plan,Recipe.p',tri]; ring
  · simp only [sample,Plan.β,Recipe.plan,tri]; ring
  · rw [eq_div_iff (mul_ne_zero (by norm_num) a_pos.ne')]
    change (sample p).t*(W a₀*a₀)*(2*a₀)=(sample p).t*W a₀
    linear_combination 2*(sample p).t*W a₀*a_sq
  · simp only [sample,Recipe.plan,Recipe.d,tri]; ring
  · simp only [sample,Recipe.plan,Recipe.dm,tri]; ring
  · rw [Plan.b₀]; ring
  · rw [Plan.c₀]; ring

end PL01.Family.Coin.Seeds.Interval.Table
