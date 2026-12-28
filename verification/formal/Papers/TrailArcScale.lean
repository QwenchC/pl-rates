import Papers.TrailWaveTri
import Papers.TrailBoundTri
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

variable {w : Warp} (h : (setKit w).Safe)
include h

lemma rho_eq : (setup w).ρ=w.ρ := by
  change (2*W w.a*w.ρ)*(1/(2*W w.a))=w.ρ
  have hw : 0<W w.a := h.Wp
  field_simp

lemma error_eq : 1-w.ρ=2*w.c*w.η^2*w.ρ := by
  have hn : 0 < 1+2*w.c*w.η^2 := h.den
  unfold Warp.ρ
  field_simp
  ring

lemma pay_eq : (setup w).H=(setup w).bound := by
  rw [Data.bound,rho_eq h]
  change w.η*(w.d-w.η*pay w)=w.ρ*w.R-ell w*w.η^2-(1-(ref w).fc)*w.R-
    2*w.m*w.R^2*((ref w).nw+w.R*(ref w).ww)
  rw [show (ref w).fc=1-(ref w).cap*w.R^2*(1+(ref w).α*w.R)/w.m-W w.a*(ref w).κ*w.R from rfl]
  dsimp only [pay]
  simp only [Warp.R]
  linear_combination w.η*w.d*error_eq h

lemma good (u : (ref w).Bounds) : (setup w).Good := by
  have he : 0<w.η := h.η
  have hr : 0<w.c := h.c
  have ha : 0<w.a := h.a
  have hd : 0<w.d := h.dir
  have hh : 0<(setKit w).h := h.h
  refine ⟨⟨u.delta,u.top,u.bottom,u.positive,u.ratio,u.cover,u.low₁,u.low₂⟩,h.a,h.sq,h.mp,h.xp,?_,mul_pos h.ell (sq_pos_of_pos he),
    mul_pos hd he,mul_pos he hh,mul_pos (sq_pos_of_pos he) h.N,?_,?_,pay_eq h,?_⟩
  · change w.a*(w.m/w.a)=w.m
    field_simp
  · rw [rho_eq h]
    have hp : 0<w.ρ := h.rho
    exact sub_nonneg.mp ((error_eq h).symm ▸ (show 0 ≤ 2*w.c*w.η^2*w.ρ by positivity) :
      0 ≤ 1-w.ρ)
  · change ell w*w.η^2=(ref w).κ*(w.d*w.η)^2/(2*(1+w.a))
    unfold ell;ring
  · have hf : 0 < (ref w).frac w.R := u.delta
    change w.η^2*fin w*(ref w).frac w.R =
      w.η*(w.d-w.η*pay w)*(w.R/w.m+(1/4)*w.R^2/w.x)
    rw [fin,mul_assoc,div_mul_cancel₀ _ hf.ne']
    simp only [Warp.R]
    ring

end Arc

end Coin.Trails
end PL01.Family
