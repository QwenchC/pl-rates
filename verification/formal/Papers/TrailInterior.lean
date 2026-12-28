import Papers.TrailGaps
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Trails

open Seeds
open scoped Topology

namespace Parameter
variable (z : Recipe)
def atη (t : ℝ) := {z with η:=t}
lemma initial (h : 0<z.a) :
    (atη z 0).t=0 ∧ (atη z 0).U=z.a ∧ (atη z 0).V=1 := by
  have ht : (atη z 0).t=0 := mul_zero _
  refine ⟨ht,?_,by simp [Recipe.V,Recipe.rawV,ht]⟩
  simp only [Recipe.U,Recipe.rawU,ht,zero_pow (by decide : (2:ℕ)≠0),zero_mul,
    zero_add,mul_zero,sub_zero,show (atη z 0).a=z.a from rfl]
  rw [show (4:ℝ)*z.a^2=(2*z.a)^2 by ring,sqrt_sq (by positivity)]
  ring

set_option maxHeartbeats 900000 in
lemma smooth (h : 0<z.a) :
    DifferentiableAt ℝ (fun t => (atη z t).top) 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := initial z h
  have ht : DifferentiableAt ℝ (fun t => (atη z t).t) 0 := by
    change DifferentiableAt ℝ (fun t => z.K*t) 0
    fun_prop
  have hd : DifferentiableAt ℝ (fun t => (atη z t).dm) 0 := by
    change DifferentiableAt ℝ (fun t => z.a*(1-(atη z t).t*z.μ)) 0
    fun_prop
  have hu : DifferentiableAt ℝ (fun t => (atη z t).U) 0 := by
    simp only [Recipe.U,Recipe.rawU,show ∀ t, (atη z t).G=z.G from fun _ => rfl,
      show ∀ t, (atη z t).a=z.a from fun _ => rfl]
    fun_prop (disch:=simp [h₀];positivity)
  have hv : DifferentiableAt ℝ (fun t => (atη z t).V) 0 := by
    simp only [Recipe.V,Recipe.rawV,show ∀ t, (atη z t).G=z.G from fun _ => rfl]
    fun_prop (disch:=simp [h₀])
  have ha : DifferentiableAt ℝ (fun t => (atη z t).U₂) 0 := by
    simp only [Recipe.U₂,Recipe.den₀,
      show ∀ t, (atη z t).μ=z.μ from fun _ => rfl,
      show ∀ t, (atη z t).G=z.G from fun _ => rfl,
      show ∀ t, (atη z t).a=z.a from fun _ => rfl]
    fun_prop (disch:=simp [h₀,h₁];positivity)
  have hb : DifferentiableAt ℝ (fun t => (atη z t).V₂) 0 := by
    simp only [Recipe.V₂,Recipe.den₁,show ∀ t, (atη z t).a=z.a from fun _ => rfl,
      show ∀ t, (atη z t).G=z.G from fun _ => rfl]
    fun_prop (disch:=norm_num [h₀,h₂])
  simp only [Recipe.top,Recipe.k₂,show ∀ t, (atη z t).a=z.a from fun _ => rfl,
    show ∀ t, (atη z t).K=z.K from fun _ => rfl,
    show ∀ t, (atη z t).R=z.R from fun _ => rfl,
    show ∀ t, (atη z t).η=t from fun _ => rfl]
  fun_prop (disch:=simp [h₀])

lemma at_zero (h : 0<z.a) :
    (atη z 0).top=
      -4*W z.a*((z.a^2*(z.μ+1/4)-z.G)/(z.a+z.a)+
      (-z.a/2-z.G-z.a^2/4)/(1+1))*z.K^2+4*W z.a^2*(z.a+1+z.a)/z.K := by
  obtain ⟨h₀,h₁,h₂⟩ := initial z h
  simp only [Recipe.top,Recipe.k₂,Recipe.U₂,Recipe.V₂,Recipe.den₀,Recipe.den₁,h₀,h₁,h₂,
    show (atη z 0).η=0 from rfl,zero_mul,mul_zero,zero_pow (by decide : (3:ℕ)≠0),
    sub_zero,add_zero,zero_div,div_one]
  rfl
end Parameter

end PL01.Family.Coin.Trails
