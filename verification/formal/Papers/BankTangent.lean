import Papers.BankService
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Mirror.Weave

/-- A supporting affine function for the positive square root of w/n. -/
lemma roof (hl : 0≤ℓ) (hu : ℓ<1) (ha : |a|<1) :
    ∃ d : ℝ, ∀ x : ℝ, |x|<1 → gamma ℓ x ≤ gamma ℓ a+d*(x-a) := by
  have hp := gp hu ha
  have hn := npos hu ha
  have hd := sub_pos.mpr hu
  refine ⟨-a*(1-ℓ)/(gamma ℓ a*n ℓ a^2),fun x hx => ?_⟩
  have he : (gamma ℓ x^2-gamma ℓ a^2)*(n ℓ a*n ℓ x)= -(1-ℓ)*(x^2-a^2) := by
    rw [sub_mul,mul_comm (n ℓ a),← mul_assoc,Mirror.gn hu hx,
      mul_comm (n ℓ x),← mul_assoc,Mirror.gn hu ha]
    unfold w n;ring
  have hb : (gamma ℓ x^2-gamma ℓ a^2)*n ℓ a^2 ≤ -(1-ℓ)*(x^2-a^2) := by
    apply le_of_mul_le_mul_right _ (npos hu hx)
    have h : 0 ≤ (1-ℓ)*ℓ*(x^2-a^2)^2 := by positivity
    unfold n at he ⊢
    linear_combination (1-ℓ*a^2)*he+h
  have hm : 2*gamma ℓ a*n ℓ a^2*(gamma ℓ x-gamma ℓ a) ≤
      2*(-a*(1-ℓ))*(x-a) := by
    linear_combination hb+(1-ℓ)*sq_nonneg (x-a)+(n ℓ a)^2*sq_nonneg (gamma ℓ x-gamma ℓ a)
  rw [← sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hm]

lemma roof_chord (hl : 0≤ℓ) (hu : ℓ<1) (ha : |a|<1) (hb : |b|<1)
    (hab : a<b) (hx : x∈Icc a b) :
    gamma ℓ a+((gamma ℓ b-gamma ℓ a)/(b-a))*(x-a)≤gamma ℓ x := by
  have ht : |x|<1 := abs_lt.mpr ⟨(abs_lt.mp ha).1.trans_le hx.1,hx.2.trans_lt (abs_lt.mp hb).2⟩
  obtain ⟨d,he⟩ := roof hl hu ht
  have h1 := sub_nonneg.mpr hx.1
  have h2 := sub_nonneg.mpr hx.2
  rw [← le_sub_iff_add_le',div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hab)]
  linear_combination (b-x)*he a ha+(x-a)*he b hb

def primitive (a b c d x : ℝ) := c*(b*x+d*(x-a)^2/2)
lemma primitive_d (a b c d x : ℝ) :
    HasDerivAt (primitive a b c d) ((b+d*(x-a))*c) x := by
  convert! (((hasDerivAt_id' x).const_mul b).add
    ((((hasDerivAt_id' x).sub_const a).pow 2).const_mul d |>.div_const 2)).const_mul c using 1
  norm_num
  ring

end PL01.Family.PG.Transfer.Seed.Bank
