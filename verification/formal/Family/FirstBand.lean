import Family.Sector
/-! The exact low-curvature band beyond the conventional step-size threshold. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Sector
variable {β ℓ s : ℝ}
omit [CompleteSpace E] in
lemma tilted (B : Sector E) (x w : E) (hs : 0 ≤ s) (ht : s ≤ 1) :
    2*s*⟪B.g x,w-x⟫+s*(2-s)*‖B.g x‖^2 ≤ 2*B.f w := by
  have l := B.interp w 0
  have m := B.interp x 0
  simp only [B.val,B.grad,inner_zero_left,sub_zero] at l m
  have u := B.interp w x
  rw [norm_sub_sq_real] at u
  have v := sq_nonneg ‖B.g w-s • B.g x‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs] at v
  linarith only [v,mul_le_mul_of_nonneg_left u hs,mul_le_mul_of_nonneg_left m hs,
    mul_le_mul_of_nonneg_left l (sub_nonneg.mpr ht)]

omit [CompleteSpace E] in
lemma projection (B : Sector E) (x : E) : ‖B.g x‖^2 ≤ ⟪x,B.g x⟫ := by
  have a := B.interp 0 x
  have b := B.interp x 0
  simp only [B.val,B.grad,inner_zero_left,zero_sub,sub_zero,norm_neg,
    inner_neg_right,real_inner_comm x (B.g x)] at a b
  linarith only [a,b]

omit [CompleteSpace E] in
lemma first (B : Sector E) (hβ : 0 < β) (hℓ : ℓ ≤ 1) (hb : 0 < β-ℓ)
    (hh : 1-β ≤ (β-ℓ)*(2*β-1)) (x w : E) :
    ‖B.slope ℓ β x‖^2 ≤ 2*(β-ℓ)*(B.part ℓ β x w+(β-ℓ)*Split.sqdist x w) := by
  let b := β-ℓ
  let s := (1-ℓ)/(1+b)
  have hd : 0 ≤ 1-ℓ := sub_nonneg.mpr hℓ
  have h : 0 < b := hb
  have hs : 0 ≤ s := by unfold s;positivity
  have hu : s ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 1+b)).2
    unfold b
    linarith
  have ls := mul_le_mul_of_nonneg_left (B.tilted x w hs hu) (mul_nonneg h.le hd)
  have pr := mul_le_mul_of_nonneg_left (B.projection x) (show 0 ≤ 2*b*β*s by positivity)
  have q := mul_nonneg (show 0 ≤ b*β by positivity) (sq_nonneg ‖w-s • B.g x‖)
  have g := mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hh)) (sq_nonneg ‖B.g x‖)
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs] at q
  rw [inner_sub_right,real_inner_comm w (B.g x),real_inner_comm x (B.g x)] at ls
  unfold part slope Split.sqdist
  simp only [norm_sub_sq_real,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hd,abs_of_pos hb,real_inner_comm w (B.g x),
    real_inner_comm x w]
  have id1 : (1-ℓ)*(1-s) = β*s := by
    unfold s b
    field_simp
    ring
  have id2 : b*(1-ℓ)*s*(2-s)+2*b*β*s-b*β*s^2-(1-ℓ)^2 =
      s*(b*(2*β-1)-(1-β)) := by
    unfold s b
    field_simp
    ring
  have h1 := congrArg (fun t : ℝ => 2*b*t*⟪w,B.g x⟫) id1
  have h2 := congrArg (fun t : ℝ => 2*b*t*⟪x,B.g x⟫) id1
  have h3 := congrArg (fun t : ℝ => t*‖B.g x‖^2) id2
  dsimp [b] at *
  linarith only [q,ls,pr,g,h1,h2,h3]

end Sector

namespace Split
variable {A : Split E} {p ℓ β r : ℝ} {x y z : E}

theorem Update.first_band (h : A.Update β x y) (H : A.Data p ℓ)
    (hβ : 0 < β) (hℓ : ℓ ≤ 1) (hb : 0 < β-ℓ) (hh : 1-β ≤ (β-ℓ)*(2*β-1)) :
    A.F y ≤ ((β-ℓ)/(β-ℓ+p))^2*A.F x := by
  obtain ⟨w,hw,hu⟩ := H.envelope hb (by linarith) h.1
  obtain ⟨B,hy,hc⟩ := H.coordinates hℓ h
  have hs := hy.trans (B.first hβ hℓ hb hh _ (w-y))
  have he : sqdist (x-y) (w-y)=sqdist x w := by simp [sqdist]
  rw [he] at hs
  have hu' : (β-ℓ+p)*A.F y ≤ (β-ℓ)*(A.F w + (β-ℓ)*sqdist x w) := by
    rw [hc w]
    linarith only [hs,mul_nonneg hb.le (h.reg_nonneg H hw)]
  have hp := H.hp
  have hk : 0 < β-ℓ+p := by positivity
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hu' hk.le,mul_le_mul_of_nonneg_left hu hb.le]

end Split
#print axioms Split.Update.first_band
end PL01.Family.PG
