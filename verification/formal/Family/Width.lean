import Family.Incline
/-! Coefficients and scalar inequalities for distant and adjacent arc pieces. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Choice

variable (κ : Param) {w X Y L : ℝ}

lemma cz : starZ κ*rho κ (starZ κ)<κ.d := by
  let D := axes
  have ht := (zig κ).time_pos zero_lt_one
  have h := bBend κ D zero_lt_one (left_mem_Icc.mpr ht.le)
  rw [(origin κ D zero_lt_one).1,(origin κ D zero_lt_one).2,sub_zero,sub_zero,mul_one] at h
  have h0 := Mpos (starZ κ)
  have h1 := rho_pos κ (starZ κ)
  have h2 := mul_pos (curv_pos κ zero_lt_one) (sq_pos_of_pos (mul_pos h1 h0))
  apply lt_of_mul_lt_mul_right _ h0.le
  linarith only [h,h2]

lemma cz' : κ.seqC*starZ κ < 1 := by
  rw [Param.seqC,div_mul_eq_mul_div,div_lt_one κ.dpos,mul_comm]
  exact cz κ

lemma B_alt (hw : 0 < w) :
    k κ κ.d*(M (starZ κ)*w)*curv κ w=κ.seqB := by
  have hr := rho_pos κ (starZ κ)
  have hm := Mpos (starZ κ)
  have hv : 0 < (zig κ).v := (zig κ).base.trans_lt (zig κ).later
  have h := acc κ axes hw
  have hu : ‖unitLink κ axes‖^2=M (starZ κ)^2 := by
    rw [unitLink,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_right,axes.eu,axes.en,axes.un,Msq];ring
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hu] at h
  rw [← h,curv,Pattern.B_end _ hw,show (zig κ).ρ=rho κ (starZ κ) by rfl]
  ring

lemma B_lt :
    κ.seqB<κ.A*(1+starZ κ^2)*(1+κ.d) := by
  let z := starZ κ
  let r := rho κ z
  have hz : 0 < z := (star_spec κ).1
  have hr : 0 < r := rho_pos _ _
  have ha := κ.Apos
  have hn := κ.npos
  have hv : 0 < κ.n-κ.m*z^2 := by
    have ht : 0 < (zig κ).v := (zig κ).base.trans_lt (zig κ).later
    change 0 < root κ z at ht
    rw [← star_root κ,starV] at ht
    change 0 < κ.n/z-κ.m*z at ht
    rw [sub_pos,lt_div_iff₀ hz] at ht
    linarith only [ht]
  have h1 : z^2 < κ.d*(κ.n-κ.m*z^2) := by
    have he : (1+κ.m*κ.d)*z=κ.n*r := tight_slope κ
    linarith only [congrArg (· * z) he, mul_lt_mul_of_pos_left (cz κ) hn]
  change κ.A*κ.n*(1+z^2)^2/(κ.n-κ.m*z^2)<κ.A*(1+z^2)*(1+κ.d)
  rw [div_lt_iff₀ hv]
  field_simp
  unfold Param.n at *
  linarith only [h1]

def deficit (X Y : ℝ) := κ.seqC*Y-X
def buffer (X Y : ℝ) := (κ.seqC-starZ κ)*Y-(1+κ.d/2)*deficit κ X Y
def allowance (g : ℝ) := κ.d/2*(κ.seqC-starZ κ)*g

lemma widthPos : 0 < κ.seqC-starZ κ :=
  sub_pos.mpr ((star_interval κ).2.trans κ.cgt)

lemma nearBalance (hx : starZ κ*Y ≤ X) {g : ℝ}
    (hu : deficit κ X Y ≤ (κ.seqC-starZ κ)*g) :
    -allowance κ g ≤ buffer κ X Y := by
  unfold buffer allowance deficit at *
  linarith only [hx,mul_le_mul_of_nonneg_left hu κ.dpos.le]

lemma pairBalance {g h : ℝ} (hg : 0 ≤ g) (hu : g ≤ h) :
    allowance κ h ≤ buffer κ (κ.d/rho κ (starZ κ)*g+κ.seqC*(κ.d*h)) (g+κ.d*h) := by
  have hr := rho_pos κ (starZ κ)
  have h1 : starZ κ < κ.d/rho κ (starZ κ) := (lt_div_iff₀ hr).mpr (cz κ)
  have hh : starZ κ*g ≤ κ.d/rho κ (starZ κ)*g := mul_le_mul_of_nonneg_right h1.le hg
  have hc := mul_le_mul_of_nonneg_left hu (mul_pos κ.dpos (widthPos κ)).le
  unfold allowance buffer deficit
  linarith only [hc,mul_le_mul_of_nonneg_left hh (by have := κ.dpos;positivity :
    0 ≤ 1+κ.d/2)]

lemma past_far (hb : 0 ≤ buffer κ X Y)
    (hl : κ.A*(1+starZ κ^2)*Y^2 ≤ L) (hd : 0 < deficit κ X Y) :
    κ.seqB*(deficit κ X Y)^2 < (κ.seqC-starZ κ)^2*L := by
  have hu := widthPos κ
  have ha := κ.Apos
  have he := κ.dpos
  have h : κ.seqB < κ.A*(1+starZ κ^2)*(1+κ.d/2)^2 := by
    apply (B_lt κ).trans_le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [sq_nonneg κ.d]
  have h0 : (1+κ.d/2)*deficit κ X Y ≤ (κ.seqC-starZ κ)*Y := sub_nonneg.mp hb
  have h1 := pow_le_pow_left₀ (by positivity) h0 2
  rw [mul_pow,mul_pow] at h1
  linarith only [mul_lt_mul_of_pos_right h (sq_pos_of_pos hd),
    mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ κ.A*(1+starZ κ^2)),
    mul_le_mul_of_nonneg_left hl (sq_nonneg (κ.seqC-starZ κ))]

lemma past_near (hy : 0 ≤ Y) (hx : starZ κ*Y ≤ X)
    (hb : κ.seqB*Y^2 ≤ L) (he : 0 < Y → starZ κ*Y < X)
    (hd : 0 < deficit κ X Y) :
    κ.seqB*(deficit κ X Y)^2 < (κ.seqC-starZ κ)^2*L := by
  have hh : 0 < Y := lt_of_le_of_ne hy (by intro h;unfold deficit at hd;rw [← h,mul_zero] at hx hd;linarith)
  have h1 : deficit κ X Y < (κ.seqC-starZ κ)*Y := by unfold deficit;linarith only [he hh]
  have h2 := (sq_lt_sq₀ hd.le (hd.trans h1).le).mpr h1
  rw [mul_pow] at h2
  linarith only [mul_lt_mul_of_pos_left h2 κ.seqBpos,
    mul_le_mul_of_nonneg_left hb (sq_nonneg (κ.seqC-starZ κ))]

lemma future_bound (hl : κ.seqB*X^2 ≤ L)
    (hy : starZ κ*X ≤ Y) :
    X-κ.seqC*Y ≤ 0 ∨ κ.seqB*(X-κ.seqC*Y)^2 ≤ (1-κ.seqC*starZ κ)^2*L := by
  rcases le_or_gt (X-κ.seqC*Y) 0 with h0|h0
  · exact Or.inl h0
  right
  have h1 : X-κ.seqC*Y ≤ (1-κ.seqC*starZ κ)*X := by
    linarith only [mul_le_mul_of_nonneg_left hy (zero_le_one.trans κ.cgt.le)]
  have h2 := pow_le_pow_left₀ h0.le h1 2
  rw [mul_pow] at h2
  linarith only [mul_le_mul_of_nonneg_left h2 κ.seqBpos.le,
    mul_le_mul_of_nonneg_left hl (sq_nonneg (1-κ.seqC*starZ κ))]

#print axioms B_alt
#print axioms B_lt
end Choice
end PL01.Family
