import Papers.TwinMotion
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}

lemma slope_min {g : ℝ → ℝ} (h : HasDerivAt g a 0)
    (hl : ∀ᶠ t in 𝓝[>] (0:ℝ), g t-g 0+t*b≤ t*c) : a+b≤c := by
  have ht := (slope_right h).add (tendsto_const_nhds (x:=b))
  apply le_of_tendsto ht
  filter_upwards [hl,self_mem_nhdsWithin] with t hg hp
  rw [smul_eq_mul]
  apply le_of_mul_le_mul_left _ (Set.mem_Ioi.mp hp)
  rw [mul_add,mul_inv_cancel_left₀ (Set.mem_Ioi.mp hp).ne']
  exact hg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ × E → ℝ} {D : ℝ × E →L[ℝ] ℝ} {P : E → ℝ} {X Y Z : E}

lemma support_one (hd : 0<δ) (hx : (δ,X)∈ball (0,Z) r)
    (ha : ∀ x∈ball (0,Z) r,∀ y∈ball (0,Z) r,
      ‖f y-f x-D (y-x)‖≤ε*‖y-x‖)
    (hb : HasDerivAt (fun t : ℝ => P (X+t • Y)) a 0)
    (hs : ∀ᶠ t : ℝ in 𝓝 0,
      P (X+t • Y)-P X+δ*(f (δ,X+t • Y)-f (δ,X))≤ t*b) :
    a+δ*(D (0,Y)-ε*‖Y‖)≤b := by
  apply slope_min hb
  have hc : ContinuousAt (fun t : ℝ => (δ,X+t • Y)) 0 := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 0,(δ,X+t • Y)∈ball (0,Z) r :=
    hc.eventually (isOpen_ball.mem_nhds (by simp only [zero_smul,add_zero];exact hx))
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds,he.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hy hp
  have h := ha _ hx _ hy
  rw [show (δ,X+t • Y)-(δ,X)=t • ((0:ℝ),Y) by simp,
    map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs t,abs_of_pos (Set.mem_Ioi.mp hp),
    Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),Real.norm_eq_abs] at h
  simp only [zero_smul,add_zero]
  linarith only [ht,mul_le_mul_of_nonneg_left (abs_le.mp h).1 hd.le]

lemma support_two (hd : 0<δ) (hx : (δ,X)∈ball (0,Z) r)
    (ha : ∀ x∈ball (0,Z) r,∀ y∈ball (0,Z) r,
      ‖f y-f x-D (y-x)‖≤ε*‖y-x‖)
    (hb : HasDerivAt (fun t : ℝ => P (X+t • Y)) a 0)
    (hs : ∀ᶠ t : ℝ in 𝓝 0,
      P (X+t • Y)-P X+δ*(f (δ,X+t • Y)-f (δ,X))≤ t*b) :
    |(b-a)/δ-D (0,Y)|≤ε*‖Y‖ := by
  have h₁ := support_one hd hx ha hb hs
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
  have hb' : HasDerivAt (fun t : ℝ => P (X+t • -Y)) (-a) 0 := by
    have g : HasDerivAt (fun t : ℝ => P (X+t • Y)) a (-0) := by simpa
    simpa [Function.comp_def,neg_smul,smul_neg] using
      g.comp (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg
  have hr := support_one (b:= -b) hd hx ha hb' (by
    filter_upwards [hn.eventually hs] with t h
    simpa only [neg_smul,smul_neg,neg_mul,mul_neg] using h)
  rw [norm_neg,show ((0:ℝ),-Y) = -((0:ℝ),Y) by simp,map_neg] at hr
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [h₁,hr]

end PL01.Family.Coin.Fixed.Core.Star
