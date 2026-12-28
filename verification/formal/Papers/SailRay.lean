import Papers.SailInverse
import Papers.SailDirection
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x₀ : E} {F P : E → G} {D D₁ : E →L[ℝ] G}

lemma deriv_ray (h : HasFDerivAt F D x₀) (v : E) :
    HasDerivAt (fun t : ℝ => F (x₀+t • v)) (D v) 0 := by
  have e : HasDerivAt (fun t : ℝ => x₀+t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x₀
  have hx : HasFDerivAt F D ((fun t : ℝ => x₀+t • v) 0) := by simpa using h
  exact hx.comp_hasDerivAt _ e

lemma along (h : HasFDerivAt F D x₀) (g : HasFDerivAt P D₁ x₀) (v : E)
    (he : ∀ᶠ t in 𝓝[≥] (0:ℝ), F (x₀+t • v)=P (x₀+t • v)) : D v=D₁ v := by
  have hd := (deriv_ray h v).hasDerivWithinAt (s:=Ici 0)
  have hp := (deriv_ray g v).hasDerivWithinAt (s:=Ici 0)
  have hh : (fun t : ℝ => F (x₀+t • v)) =ᶠ[𝓝[≥] (0:ℝ)] (fun t => P (x₀+t • v)) := he
  have hx := hp.congr_of_eventuallyEq hh (he.self_of_nhdsWithin self_mem_Ici)
  exact (hd.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans (hx.derivWithin (uniqueDiffWithinAt_Ici _))

lemma ray_limit (x v : E) : Tendsto (fun t : ℝ => x+t • v) (𝓝[≥] (0:ℝ)) (𝓝 x) := by
  have h : Continuous (fun t : ℝ => x+t • v) := by fun_prop
  simpa only [zero_smul,add_zero] using h.continuousWithinAt (x:=0) (s:=Ici 0) |>.tendsto

lemma along_first {U : G} {B : E × G → E × G}
    {A : E × G →L[ℝ] E × G} (hb : HasFDerivAt B A (x₀,U))
    (he : ∀ᶠ x in 𝓝 x₀, (B (x,U)).1=x) (v : E) : (A (v,0)).1=v := by
  let R := ContinuousLinearMap.fst ℝ E G
  have e : HasFDerivAt R R (x₀,U) := R.hasFDerivAt
  have h := along (R.hasFDerivAt.comp (x₀,U) hb) e (v,0) (by
    filter_upwards [(ray_limit x₀ v).eventually he] with t ht
    simpa [Function.comp,R] using ht)
  exact h

end PL01.Family.Coin.Fixed.Core.Saddle
