import Papers.LichenDet
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {δ h x y u v s t a b c K J : ℝ}

theorem Pair.extract (r : Pair δ h) (hd : 0 < δ) (hh : 0 < h)
    (hj : 0 ≤ J)
    (hx : x ∈ Icc (0:ℝ) (h/4)) (hy : y ∈ Icc (h/2) (3*h/4))
    (h₁ : -J ≤ r.right x*a+r.left x*b)
    (h₂ : r.right y*a+r.left y*b ≤ J) : a ≤ 54/(δ*h^2)*J := by
  obtain ⟨hp,he⟩ := r.ratio hd hh hx hy
  have hz := (r.size_left (x:=x) ⟨hx.1,by linarith only [hx.2,hh]⟩).1
  have hw := (r.size_left (x:=y) ⟨by linarith only [hy.1,hh],by linarith only [hy.2,hh]⟩).1
  have hm : r.det x y*a ≤ (r.left x+r.left y)*J := by
    unfold Pair.det
    linarith only [mul_le_mul_of_nonneg_left h₁ hw,mul_le_mul_of_nonneg_left h₂ hz]
  apply le_of_mul_le_mul_left _ hp
  apply hm.trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hj
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [he]

lemma ratio_slope {f g : ℝ → ℝ} (hd : 0 < δ) (hu : u ∈ Icc (0:ℝ) h)
    (hv : v ∈ Icc (0:ℝ) h) (he : u ≤ v)
    (hg : ∀ x ∈ Icc (0:ℝ) h, g x ∈ Icc 0.95 1)
    (hf : ∀ x ∈ Icc (0:ℝ) h, 0 ≤ f x)
    (h₁ : ∀ x ∈ Icc (0:ℝ) h, HasDerivAt f (δ*g x) x)
    (h₂ : ∀ x ∈ Icc (0:ℝ) h, ∃ r, HasDerivAt g r x ∧ r ≤ 0) :
    0.8*δ*(v-u) ≤ (g u)^2*(f v*g v)-(f u*g u)*(g v)^2 := by
  have gp (x) (hx : x ∈ Icc (0:ℝ) h) : 0 < g x :=
    lt_of_lt_of_le (by norm_num) (hg _ hx).1
  have ha := delta_ge (f:=fun x => f x/g x) (a:=0) (b:=δ) he (by
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) h := ⟨hu.1.trans ht.1,ht.2.trans hv.2⟩
    obtain ⟨r,hg',hr⟩ := h₂ t ht'
    refine ⟨_,(h₁ t ht').div hg' (gp _ ht').ne',?_⟩
    rw [le_div_iff₀ (sq_pos_of_pos (gp _ ht'))]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (hf _ ht') hr])
  have hz : 0.8 ≤ g u^2*g v^2 := by
    have hw := mul_le_mul (pow_le_pow_left₀ (by norm_num) (hg u hu).1 2)
      (pow_le_pow_left₀ (by norm_num) (hg v hv).1 2) (by norm_num) (sq_nonneg _)
    exact (by norm_num : (0.8:ℝ) ≤ 0.95^2*0.95^2).trans hw
  have ht : δ*(v-u) ≤ f v/g v-f u/g u := by linarith only [ha]
  have hl := mul_le_mul hz ht (mul_nonneg hd.le (sub_nonneg.mpr he))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [mul_assoc (0.8:ℝ) δ]
  apply hl.trans_eq
  have hu' := gp _ hu
  have hv' := gp _ hv
  field_simp

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
