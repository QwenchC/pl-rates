import Papers.FlaxNormalized
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {s : ℝ} {V : ℝ → Point Delta.cfg} {Y : Delta.Data}
namespace Delta.Data.Base
variable (H : Y.Base)
include H

lemma start_radius (he : Y.e=0) : Y.z=1 ∧ 1/Y.R2=1/Y.B+2 ∧
    Y.k^2=1/Y.B ∧ 1/Y.W2=1+1/Y.B ∧ Y.K=1 ∧ Y.Kr=1 := by
  obtain ⟨hx,hy,ho,hτ,ht,hS,hR,hv⟩ := H.origin he
  obtain ⟨hd,hi,hc,hmon,hsep⟩ := H.main_zero he
  have hb := H.B
  have h₁ : Y.z=1 := by rw [Data.z,hc,sqrt_one]
  have h₂ : 1/Y.R2=1/Y.B+2 := by
    rw [hR,Y.r_eq,hc,ht,one_div_one_div]
    ring
  have hk : Y.k^2=1/Y.B := by
    rw [Data.k,hx,hy,div_pow,H.b2];simp
  have hw : 1/Y.W2=1+1/Y.B := by
    rw [Data.W2,hS]
    field_simp
    ring
  have ht' : 1/Y.R2-1/Y.W2=1 := by rw [h₂,hw];ring
  have he' : 1/Y.R2-1/Y.W^2=1 := by rw [Y.W_inv,hk,h₂];ring
  refine ⟨h₁,h₂,hk,hw,by rw [Data.K,ht',sqrt_one],?_⟩
  have h₀ : Y.Kr=√(1/Y.R2-1/Y.W^2) := by rw [Y.Wsq,sq];rfl
  rw [h₀,he',sqrt_one]

lemma start_gaps (he : Y.e=0) : Y.gapU=Y.D ∧ Y.gapK=Y.D := by
  obtain ⟨hx,hy,ho,hτ,ht,hS,hR,hv⟩ := H.origin he
  obtain ⟨hz,_,_,_,hk,hr⟩ := H.start_radius he
  have hm := (H.main_zero he).2.2.2.1
  simp only [Data.gapU,Data.gapK,hx,ht,hτ,hm,he,hz,hk,hr]
  constructor <;> ring
lemma start_area (he : Y.e=0) (v : ℝ) (hv : 1/v^2=1+1/Y.B) :
    turnI 0 v Y.D (v*Y.D/(1+v^2)) 1 Y.R2=Y.B := by
  have h := H.start_radius he
  have h₀ := H.origin he
  have hi := (H.main_zero he).2.1
  have he' : v^2/(1+v^2)=Y.r2 := by
    have hg : 1/Y.r2=1/v^2+1 := by
      rw [← h₀.2.2.2.2.2.2.1,h.2.1,hv];ring
    have hvr : 0<1/v^2 := by rw [hv];have hb := H.B;positivity
    have hv' := one_div_pos.mp hvr
    have hr := H.r_pos
    have hvn : v≠0 := by rintro rfl;norm_num at hv'
    field_simp at hg ⊢
    linarith
  have hh := (H.m_origin he).2.2.2
  rw [(H.m_origin he).1,hi] at hh
  rw [turnI,h₀.2.2.2.2.2.2.1]
  linear_combination (norm:=ring) Y.D^2*Y.r2/2*he'-hh

lemma vanish (he : Y.e=0) : Y.free=0 ∧ Y.allow=0 := by
  obtain ⟨hx,hy,ho,hτ,ht,hS,hR,hv⟩ := H.origin he
  obtain ⟨hz,_,hK,hW,h₁,h₂⟩ := H.start_radius he
  obtain ⟨hu,hk⟩ := H.start_gaps he
  have hr : 1/Y.W^2=1+1/Y.B := by rw [Y.W_inv,hK]
  have hs : (√Y.W2)^2=Y.W2 := sq_sqrt (by rw [Data.W2];have := H.S;positivity)
  have ha : (√Y.W2)*Y.D/(1+Y.W2)=√Y.W2*Y.D/(1+(√Y.W2)^2) := by rw [hs]
  rw [Data.free,Data.allow,Y.totalRf,Y.totalF,Data.zK,Data.zU,he,hu,hk,hS,hz,h₁,h₂]
  simp only [mul_one,div_one,one_mul,ha,H.start_area he _ hr,
    H.start_area he (√Y.W2) (by rw [hs];exact hW),sub_self,and_self]
end Delta.Data.Base

end PL01.Family.TwoQuery.Slate
