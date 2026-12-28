import Papers.TrailSharp
import Papers.TrailDecimals
import Papers.TrailArcData
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc
open Seeds

lemma radical₃ : (forThree a₀ K₃ 0).c₀=a₀*K₃^2/2 := by
  have h := W_pos
  have ha := a_pos
  have hk := k₃pos
  unfold Warp.c₀ forThree
  dsimp only
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  have he := (eq_div_iff ha.ne').mp k₃cube
  field_simp
  linear_combination -he

lemma L₃limit : (longKit a₀ K₃ 0).coeff=C₃ := by
  change 4*W a₀^2*(forThree a₀ K₃ 0).c*(forThree a₀ K₃ 0).ρ-ell (forThree a₀ K₃ 0)=C₃
  unfold Warp.ρ Warp.c
  rw [radical₃]
  simp only [forThree,ell,ref,skeleton,Data.κ,mul_zero,sub_zero,
    zero_pow (by decide : (2:ℕ)≠0),add_zero,div_one,mul_one,C₃]
  have hw:=W_pos
  have ha:=a_pos
  have he : 1+a₀=a₀*W a₀ := by unfold W; linarith only [a_sq]
  rw [he]
  field_simp
  linear_combination 2*K₃^2*a_sq

lemma lower₃ : Accurate (curve fun η => (longKit a₀ K₃ η).coeff) C₃ := by
  rw [←L₃limit]
  apply series_bound (f:=fun η => (longKit a₀ K₃ η).coeff)
  simp only [Kit.coeff,longKit,setKit,forThree,Warp.ρ,Warp.c,Warp.c₀,ell,ref,skeleton,Data.κ]
  fun_prop (disch:=simp)

end Arc

end Coin.Trails
end PL01.Family
