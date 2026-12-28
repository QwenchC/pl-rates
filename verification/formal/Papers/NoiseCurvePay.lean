import Papers.NoiseCurve
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {P : Curve}

namespace Curve
lemma Good.source {v : ℝ} (F : P.Good) (hd : 0<d) (hj : 0<j) (hn : 0≤floor h v)
    (he : ∀ w∈Icc (0:ℝ) 1,0≤P.wall h w v) :
    Cross 0 j (start d h v) (P.point d j) := by
  have hq : 0<(j:ℝ) := by exact_mod_cast hj
  have hs := F.stops hq.le
  have h₁ := sub_nonneg.mpr hs.1
  have ht := he _ (F.coord hq.le)
  have hv : (1+(j:ℝ))*(j:ℝ)*(d*P.e (P.atIndex j)/(1+(j:ℝ)))=
      (j:ℝ)*(d*P.e (P.atIndex j)) := by field_simp
  simp only [Cross,start,point,sub_zero,hv,mul_pow,sq_sqrt hd.le]
  unfold wall at ht
  unfold floor at hn ⊢
  linear_combination d*ht+d*((j:ℝ)-P.b*P.atIndex j)*hn+d*hs.2.2-
    v*P.r (P.atIndex j)*sq_sqrt hd.le

lemma Good.far (F : P.Good) (hd : 0<d) (hj : 0<j) (hn : 0≤h)
    (he : ∀ w∈Icc (0:ℝ) 1,0≤P.wall h w 0) :
    Cross 0 j ⟨d*h,0,0,0⟩ (P.point d j) := by
  simpa [start,floor] using F.source hd hj (h:=h) (v:=0) (by simpa [floor] using hn) he

lemma Pays.target (F : P.Pays d c u x) (hi : 0< i) :
    Target c (c*x) 0 i (P.point d i) := by
  have hp : 0<(i:ℝ) := by exact_mod_cast hi
  have hd := F.dp
  have hg : c*a*X*(Y+(i:ℝ)*x*X-√(Y^2+(i:ℝ)^2*X^2)) ≤
    d*(P.f (P.atIndex i)-(1+(i:ℝ))*P.l (P.atIndex i)+a*P.r (P.atIndex i)^2/2) := by
    rcases le_total (i:ℝ) P.b with e|e
    · have h := F.pays _ (F.good.coord hp.le)
      have h₀ : P.b*P.atIndex i=i := by
        rw [atIndex,min_eq_left ((div_le_one F.good.bp).mpr e),mul_div_cancel₀ _ F.good.bp.ne']
      rwa [G,h₀] at h
    rw [atIndex,min_eq_right ((one_le_div F.good.bp).mpr e),F.good.last.1]
    have h := F.tail
    rw [G,F.good.last.1] at h
    have h₁ := F.cp
    have ha := ap
    have hx := xp
    linear_combination h+c*a*X*scalar_cs F.disk (i:ℝ)
  simp only [Target,point,mul_pow,sq_sqrt hd.le,β]
  linear_combination hg

lemma ray (F : P.Pays 1 1 u x) (hh : 0≤h) (he : ∀ w∈Icc (0:ℝ) 1,0≤P.wall h w 0) :
    m*(u+1)+n*x-h ≤ slope := by
  let R : Ray := ⟨h,u,x,P.point 1⟩
  apply Short_le (R:=R)
  refine ⟨hh,F.disk,fun i hi => F.good.point_pos F.dp hi.1,?_,
    fun i hi j hj => F.good.ordinary F.dp hi.1 hj.1,?_⟩
  · intro i hi
    simpa only [one_mul] using F.target hi.1
  intro j hj
  simpa only [one_mul,R,Ray.far] using F.good.far F.dp hj.1 hh he
end Curve

end PL01.Family.Coin.Noise
