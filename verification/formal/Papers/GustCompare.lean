import Papers.GustSupports
open Real Set Filter Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Growth
open Fixed
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {V : Submodule ℝ E}
variable {t u v x y w z r s d h e l k b c m₀ q p g θ τ δ η ε χ ρ J N : ℝ}
variable {A B C P Q U Y Z R G f o i j : E}
variable {D : Ref E} {T : Observation E}

def scale (r p : ℝ) := r^2+r*p

namespace Control
variable (H : Control D N)
include H
lemma np : 0<N := by linarith only [H.big]
lemma rn : 0≤D.r := H.radius.1
lemma ru : D.r≤1 := H.radius.2
lemma rs : D.r^2≤D.r := by nlinarith only [H.rn,H.ru]
lemma sn (hp : 0≤p) : 0≤ scale D.r p :=
  add_nonneg (sq_nonneg _) (mul_nonneg H.rn hp)
lemma bound (hp : 0≤p) (ht : Tested D.F D.y Z W b)
    (hb : b≤D.debt D.C+3*N*p) :
    ‖D.z‖^2-‖Z‖^2≤(18+37*N)*scale D.r p := by
  have hn := H.np
  have hr := H.rn
  have hd := H.δp
  have hτ := H.τp
  have hw := wp
  have hk := Kp
  have hu := H.δτ.trans (H.rs.trans H.ru)
  have h₁ := weighted H.model hd hτ hu hw.le ht
  change K*(D.δ^2*credit D.F D.y)*(1-D.δ*D.τ)-2*W*D.δ*b/D.τ ≤ _ at h₁
  have hzk : 0≤K*N*D.r^2*D.δ*D.τ := by positivity
  have hzm : 0≤12*N*D.τ*D.r^2 := by positivity
  have h₂ : K-K*(1+N)*D.r^2≤K*(D.δ^2*credit D.F D.y)*(1-D.δ*D.τ) := by
    have hy := sub_nonneg.mpr hu
    linear_combination K*(1-D.δ*D.τ)*H.credit0 + K*H.δτ +
      hzk
  have h₃ : 2*W*D.δ*b/D.τ≤18*N*scale D.r p := by
    rw [div_le_iff₀ hτ,scale]
    linear_combination 2*W*D.δ*hb+2*W*H.slacks+2*W*(3*N*p)*H.ratio+
      2*(N*D.r+3*N*p)*D.τ*D.r*Wu+hzm
  have h₅ : D.r^2≤ scale D.r p := le_add_of_nonneg_right (mul_nonneg hr hp)
  linear_combination H.upper+h₁+h₂+h₃+(1+N)*D.r^2*Ku+
    (18+19*N)*h₅
end Control

lemma var_bound (H : Control D N) (F : Seen D T N) :
    ⟪T.P,tip D.F D.y-tip D.F (D.start T)⟫≤3*N*‖T.P‖ := by
  have h : ‖D.mid+T.shift‖≤2*N := by
    apply (norm_add_le _ _).trans
    linarith only [H.normD,F.shift,mul_le_of_le_one_right H.np.le H.ru]
  have h₀ := real_inner_le_norm T.P (tip D.F D.y-tip D.F 0)
  have h₁ := real_inner_le_norm T.P (-(D.mid+T.shift))
  rw [inner_neg_right,norm_neg] at h₁
  have he : tip D.F D.y-tip D.F (D.start T) =
      (tip D.F D.y-tip D.F 0)-(tip D.F (D.start T)-tip D.F 0) := by abel
  rw [he,F.tip_step,inner_sub_right,real_inner_smul_right,inner_add_right,
    real_inner_self_eq_norm_sq]
  have hx := mul_nonneg F.rate.le (sq_nonneg ‖T.P‖)
  have hn := H.np
  have ht := F.rate
  linear_combination h₀+‖T.P‖*H.center+T.t*h₁+T.t*‖T.P‖*h+
      2*N*‖T.P‖*F.cap+hx

lemma test_direction (H : Control D N) (F : Seen D T N) (hθ : 0≤θ)
    (hu : θ≤1) (ht : θ≤a*T.t) :
    ‖D.z‖^2-‖D.z+θ • T.P‖^2≤(18+37*N)*scale D.r ‖T.P‖ := by
  apply H.bound (norm_nonneg _) (tested_P H F hθ hu ht)
  have hn := H.np
  linear_combination θ*var_bound H F+3*N*‖T.P‖*hu

end PL01.Family.Coin.Noise.Growth
