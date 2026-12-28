import Papers.WillowJump
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}

/-- A change of the second coordinate has no linear effect when the
corresponding partial derivative vanishes. -/
lemma swap {f : ℝ × ℝ → ℝ} {p q : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (s,t)) (hu : HasDerivAt (fun z => f (s,z)) 0 t)
    (hp : DifferentiableAt ℝ p s) (hq : DifferentiableAt ℝ q s)
    (he : p s=t) (he' : q s=t) :
    HasDerivAt (fun x => f (x,p x)-f (x,q x)) 0 s := by
  let M := fderiv ℝ f (s,t)
  have ha : HasFDerivAt f M (s,p s) := by rw [he];exact hf.hasFDerivAt
  have hb : HasFDerivAt f M (s,q s) := by rw [he'];exact hf.hasFDerivAt
  have h₁ := ha.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk hp.hasDerivAt)
  have h₂ := hb.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk hq.hasDerivAt)
  have h₃ : M (0,1)=0 :=
    (hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))).unique hu
  apply (h₁.sub h₂).congr_deriv
  rw [← map_sub,show ((1,deriv p s):ℝ×ℝ)-(1,deriv q s)=
      (deriv p s-deriv q s) • ((0,1):ℝ×ℝ) by ext <;> simp,map_smul,h₃,smul_zero]

end PL01.Family.TwoQuery.Slate.Boundary
