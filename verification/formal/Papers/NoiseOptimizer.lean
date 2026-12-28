import Papers.NoiseAttain
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {J K' : Finset ℚ}


structure Best (c : ℝ) (A : Plan) : Prop extends Valid c A where
  top : score c A=C+c*B

lemma optimal_plan (hc : 0≤c) (he : H c=C+c*B) : ∃ A,Best c A := by
  obtain ⟨A,F,h⟩ := attained hc
  exact ⟨A,F,h.trans he⟩

lemma single (x : ℝ) (h : C ≤ L*x-g₀*x^4) : x=r₀ := by
  by_contra e
  have hg := gp
  have hr := rpos
  have hx := sq_pos_of_ne_zero (sub_ne_zero.mpr e)
  have hu : 0 < x^2+2*r₀*x+3*r₀^2 := by nlinarith only [sq_nonneg (x+r₀),sq_pos_of_pos hr]
  have he : L*x-g₀*x^4<C := by
    unfold C
    linear_combination g₀*(x-r₀)^2*hu+(3*r₀/4-x)*cube
  exact he.not_ge h

namespace Best
variable (G : Best c A)
include G
lemma parameters (hc : 0≤c) :
    A.root=r₀ ∧ A.T=r₀^4 ∧ A.fee=(1-a)*S ∧ A.α=0 ∧ gain c A=c*B := by
  have he := G.top
  unfold score at he
  have h := gain_le G.toValid hc
  have hq := mul_nonneg ap.le G.extra
  have ht := mul_le_mul_of_nonneg_left G.bound gp.le
  have hh := G.geocost
  have ha := tangent A.root
  have e := single A.root (by linarith only [he,h,hq,ht,hh])
  have e' : g₀*A.root^4=g₀*A.T := by linarith only [he,h,hq,ht,hh,ha]
  have ed : A.T=r₀^4 := (mul_left_cancel₀ gp.ne' e'.symm).trans (by rw [e])
  have ef : (1-a)*S=g₀*A.T := by rw [ed,g₀,S];ring
  have ez : a*A.α=0 := by linarith only [he,h,hq,ht,hh,ha]
  exact ⟨e,ed,by linarith only [he,h,hq,ht,hh,ha,ef],
    (mul_eq_zero.mp ez).resolve_left ap.ne',by linarith only [he,h,hq,ht,hh,ha]⟩

lemma disk_exact (hc : 0≤c) : A.U=c*u₀ ∧ A.Xc=c*x₀ := by
  have e := (G.parameters hc).2.2.2.2
  rw [gain,B] at e
  have h : (length*A.U-c*m)^2+(length*A.Xc-c*n)^2 ≤ 0 := by
    linear_combination length^2*G.disk-2*c*length*e-c^2*lensq
  have hu : length*A.U-c*m=0 := by
    apply sq_eq_zero_iff.mp
    linarith only [h,sq_nonneg (length*A.U-c*m),sq_nonneg (length*A.Xc-c*n)]
  have hx : length*A.Xc-c*n=0 := by
    apply sq_eq_zero_iff.mp
    linarith only [h,sq_nonneg (length*A.U-c*m),sq_nonneg (length*A.Xc-c*n)]
  rw [u₀,x₀,← mul_div_assoc,← mul_div_assoc,eq_div_iff len.ne',eq_div_iff len.ne']
  constructor <;> linarith only [hu,hx]
end Best

end PL01.Family.Coin.Noise
