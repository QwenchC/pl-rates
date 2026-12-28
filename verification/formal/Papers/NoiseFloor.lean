import Papers.NoiseTail
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {R : Ray}

lemma Ysq : Y^2=2+4*a := by rw [Y,sq_sqrt mp.le,M,W];ring
lemma Xsq : X^2=4+4*a := by
  rw [X,sq_sqrt (div_nonneg mp.le ap.le),div_eq_iff ap.ne',M,W]
  linear_combination -4*aa

lemma ranges : a∈Icc (7071/10000:ℝ) (7072/10000) ∧
    X∈Icc (2613/1000:ℝ) (2614/1000) ∧ Y∈Icc (2197/1000:ℝ) (2198/1000) := by
  have ha : a∈Icc (7071/10000:ℝ) (7072/10000) :=
    ⟨by nlinarith only [aa,ap],by nlinarith only [aa,ap]⟩
  refine ⟨ha,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith only [ha.1,ha.2,xp,yp,Xsq,Ysq]

def sample : Ray :=
  let cost := a*X*Y*(1-9367/10000)
  ⟨cost,9367/10000,35/100,fun _ => ⟨0,cost,0,0⟩⟩

lemma scalar_cs (hd : x^2+y^2≤1) (z : ℝ) :
    x*Y+y*z*X≤√(Y^2+z^2*X^2) := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (by positivity)]
  linear_combination (Y^2+z^2*X^2)*hd+sq_nonneg (y*Y-x*z*X)

lemma sample_ok : Long sample := by
  have ha := ap
  have hx := xp
  have hy := yp
  have hh : 0≤a*X*Y*(1-9367/10000) := by
    exact mul_nonneg (by positivity) (by norm_num)
  have hd : (9367/10000:ℝ)^2+(35/100:ℝ)^2≤1 := by norm_num
  refine ⟨hh,hd,fun _ _ => ⟨le_rfl,le_rfl,le_rfl⟩,?_,?_,?_⟩
  · intro i _
    simp only [Target,sample]
    linear_combination a*X*scalar_cs hd (i:ℝ)
  · intro i _ j _
    simp [Cross,sample]
  intro j hj
  have e : 0<(j:ℝ) := by exact_mod_cast (mem_Ioi.mp hj)
  simp only [Cross,Ray.far,sample]
  linear_combination (j:ℝ)*hh

lemma sample_score : 2898/100 < sample.val := by
  obtain ⟨ha,hx,hy⟩ := ranges
  have h : a*X*Y≤7072/10000*(2614/1000)*(2198/1000) :=
    mul_le_mul (mul_le_mul ha.2 hx.2 xp.le (by norm_num)) hy.2 yp.le (by norm_num)
  simp only [sample,Ray.val,n]
  linarith only [h,constants.2.2.1.1,Xsq,ha.1]

lemma short_sample : Short sample := by
  have F := sample_ok
  exact ⟨F.cost,F.disk,fun i hi => F.pos i hi.1,fun i hi => F.goal i hi.1,
    fun i hi j hj => F.cross i hi.1 j hj.1,fun j hj => F.far j hj.1⟩

lemma slope_lo : 2898/100 < slope := sample_score.trans_le (Short_le short_sample)

end PL01.Family.Coin.Noise
