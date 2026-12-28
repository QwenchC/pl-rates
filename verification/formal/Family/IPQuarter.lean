import Family.IPClosed
/-! The exact pi over eight obstruction for two orthogonal gradients. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

namespace PairTest
open intervalIntegral


variable {g w : E}

def base (g : E) : Site E := ⟨g,1,g⟩
def second (g w : E) (z : ℝ) : Site E :=
  ⟨(-(1/2:ℝ)) • g-z • w+w,1/2,w⟩

lemma corner :
    (√2/2)^2*(1*1/2)+1*evalArc 0 1 0 1 (√2/2) = π/8 := by
  have hp := Real.pi_pos
  have h0 : 0 < √2/2 := by positivity
  have h1 : (√2/2)^2=1/2 := by rw [div_pow,sq_sqrt (by norm_num)];norm_num
  have h2 : ordinate (√2/2) = √2/2 := by
    unfold ordinate
    rw [h1,show (1:ℝ)-1/2=(√2/2)^2 by rw [h1];norm_num,sqrt_sq h0.le]
  have h3 : arcsin (√2/2) = π/4 := by
    rw [←sin_pi_div_four,arcsin_sin (by linarith) (by linarith)]
  have hs : split (√2/2) 0 1=√2/2 := by
    unfold split
    rw [zero_div,min_eq_right zero_le_one,max_eq_left h0.le]
  simp only [evalArc,hs,primitive,one_mul,sub_self,zero_mul,inv_one,arcsin_one,h2,h3,
    show ordinate 1=0 by simp [ordinate]]
  linarith only [h1]

omit [CompleteSpace E] in
lemma half_way (hg : ‖g‖=1) (hw : ‖w‖=1) (ho : ⟪g,w⟫=0) :
    ‖chord g w (bar g w)‖=√2/2 := by
  have hb : bar g w=1/2 := by
    rw [bar,inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,
      real_inner_comm g w,hg,hw,ho]
    norm_num
  rw [hb,chord]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm g w,ho,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    hg,hw,div_pow,sq_sqrt (by norm_num)]
  norm_num

omit [CompleteSpace E] in
lemma forward_score (hg : ‖g‖=1) (hw : ‖w‖=1) (ho : ⟪g,w⟫=0) (z : ℝ) :
    score (base g) (second g w z) 1=π/8 := by
  have h2 : √2/2 ≤ 1 := by
    have h := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith
  have hr : (base g).radius 1=1 := by
    norm_num [Site.radius,Site.rest,base,hg]
  simp only [score,hr,show (base g).g=g from rfl,show (second g w z).g=w from rfl,
    half_way hg hw ho,ho,hg,hw,one_mul,div_one,zero_pow (by decide : 2≠0),one_pow,
    sub_zero,sqrt_one,min_eq_right h2]
  simpa only [one_mul] using corner

theorem threshold (hg : ‖g‖=1) (hw : ‖w‖=1) (ho : ⟪g,w⟫=0) (z : ℝ) :
    (∃ F : Smooth E, Realizes F (1/2) 0 {base g,second g w z}) ↔ z ≤ π/8 := by
  rw [closed_test (by norm_num) (by norm_num),show (1/2:ℝ)/(1-1/2) = 1 by norm_num]
  have hy : (second g w z).y = (-(1/2:ℝ)) • g-z • w := by simp [Site.y,second]
  have hx : (base g).y = 0 := by simp [Site.y,base]
  have hr : (base g).radius 1=1 := by norm_num [Site.radius,Site.rest,base,hg]
  have hs : (second g w z).radius 1=0 := by norm_num [Site.radius,Site.rest,second,hw]
  have hb : (second g w z).test 0 (base g).y=z := by
    rw [Site.test,hx,hy,show (second g w z).g=w from rfl,zero_sub,inner_neg_right,
      inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_comm g w,ho,hw]
    simp only [Site.rest,second,hw];ring
  have hc : (base g).test 0 (second g w z).y=0 := by
    rw [Site.test,hx,hy,show (base g).g=g from rfl,sub_zero,inner_sub_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hg,ho]
    simp only [Site.rest,base,hg];ring
  have hd : score (second g w z) (base g) 1=0 := by simp [score,hs]
  rw [checkPair,checkPair,hb,hc,hd,hr,hs,forward_score hg hw ho]
  norm_num [Site.rest,base,second,hg,hw]

theorem separates (hg : ‖g‖=1) (hw : ‖w‖=1) (ho : ⟪g,w⟫=0) :
    (∃ F : Smooth E, Realizes F (1/2) 0 {base g,second g w (3/8)}) ∧
    ¬∃ F : Smooth E, Realizes F (1/2) 0 {base g,second g w (2/5)} := by
  rw [threshold hg hw ho,threshold hg hw ho]
  constructor <;> linarith [pi_gt_three,pi_lt_d2]
