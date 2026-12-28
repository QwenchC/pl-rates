import Papers.YarrowActual
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}
variable {X : Chart}
namespace Root
variable (H : X.Root)
include H

lemma length : lengthT X.z X.t=X.l := by
  rw [lengthT,H.z2,← H.single,Real.sqrt_sq H.last.le]
lemma step : (project X).step X.t=X.d := by
  rw [Key.step_eq _ H.height]
  simp only [project,length H]
  exact H.step.symm
lemma offer : (project X).offer X.t=X.q := by
  rw [Key.price_eq]
  simp only [project,length H]
  exact H.offer.symm
lemma mass (hg : X.g=0) : (project X).mass X.t=X.inv := by
  rw [Key.mass_eq]
  simp only [project,length H,← H.second,H.z2]
  rw [H.norm,H.level,hg]
  ring
lemma yy : (project X).yy X.t=X.yy₁ := by
  rw [Key.yy_eq _ H.tap H.height]
  simp only [project,length H,← H.second,Chart.yy₁]
lemma zz : (project X).zz X.t=X.zz₁ := by
  rw [Key.zz_eq _ H.tap H.height]
  simp only [project,length H,← H.second,Chart.zz₁]
lemma ry : (project X).ry X.t=Ry X.x X.y X.b X.w X.t X.τ X.l X.β := by
  rw [Key.ry_eq]
  simp only [project,length H]

lemma matching (hg : X.g=0) : (project X).system X.t=0 := by
  have ha : X.F₀=0 := Motion.Seed.vacant H hg
  have hu : X.qU=1-X.x := by rw [H.tilt,ite_eq_left hg]
  have hb : X.yy₀=0 := by simp [Chart.yy₀,Lyy,hg]
  have hc : X.zz₀=0 := by simp [Chart.zz₀,Lzz,hg]
  funext i
  change Fin 6 at i
  fin_cases i
  · change (project X).eq₀ X.t=0
    rw [Key.eq₀,step H]
    have h := H.match₀
    rw [ha,zero_div,sub_zero,← H.b2] at h
    exact h
  · rfl
  · change (project X).eq₂ X.t=0
    rw [Key.eq₂,offer H,mass H hg,sub_eq_zero]
    simpa only [project,H.z2,← hu] using H.value
  · change (project X).eq₃ X.t=0
    rw [Key.eq₃,yy H,sub_eq_zero]
    simpa only [hb,zero_add,project] using! H.yy
  · change (project X).eq₄ X.t=0
    rw [Key.eq₄,zz H,mass H hg,sub_eq_zero]
    simpa only [project,H.z2,hc,zero_add] using! H.zz
  change (project X).eq₅ X.t=0
  rw [Key.eq₅,yy H,ry H,step H,sub_eq_zero]
  simpa only [Chart.xy,Lyx,hg,ite_true,zero_add,project] using! H.xy
end Root

end PL01.Family.TwoQuery.Slate.Boundary
