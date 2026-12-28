import Papers.MirrorRatio
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

lemma pull_origin (D : B.Radial ∨ B.Straight) :
    B.z*(1-ℓ) - (1+B.z^2)*origin B ≤ B.z*n ℓ B.z*B.S (-B.z) := by
  have h := B.first
  rw [Q] at h
  have he : n ℓ B.z*B.S (-B.z)+B.z*origin B=1-β := by
    unfold n origin P
    linear_combination h
  have hb : 0≤β-ℓ := by linarith only [half D,B.high]
  have hp : B.z*(β-ℓ)≤origin B := by
    rw [origin,B.second,mul_comm (β-ℓ)]
    exact mul_le_mul_of_nonneg_right B.hv hb
  linear_combination hp-B.z*he

lemma bound_neg (D : B.Radial ∨ B.Straight) (ht : 0< t) (hh : t≤B.z) :
    R ℓ B.z*B.S (-B.z)+(B.z-t)*gamma ℓ B.z*origin B≤R ℓ t*B.S (-t) := by
  have sub : Icc (-B.z) (-t) ⊆ B.arcSet :=
    Icc_subset_Icc_right (show -t≤B.z by linarith only [ht,hh])
  have h : -t*(gamma ℓ B.z*origin B) - -B.z*(gamma ℓ B.z*origin B) ≤
      R ℓ (-t)*B.S (-t)-R ℓ (-B.z)*B.S (-B.z) := by
    refine compare_derivs (f:=fun x => x*(gamma ℓ B.z*origin B)) (g:=fun x => R ℓ x*B.S x)
      (f':=fun _ => gamma ℓ B.z*origin B) (g':=fun x => gamma ℓ x*P ℓ B.S B.F x)
      (neg_le_neg hh) (fun x _ => ?_) (fun _ e => B.run.rsd (B.run.inside_arc (sub e))) ?_
    · simpa using (hasDerivAt_id' x).mul_const (gamma ℓ B.z*origin B)
    intro x hx
    exact mul_le_mul (Orbit.gamma_min B.run.lt B.run.ht (sub hx)) (B.run.end_P (sub hx))
      (origin_pos D).le (gp B.run.lt (B.run.inside_arc (sub hx))).le
  rw [R_even,R_even] at h
  linarith only [h]

lemma shift (D : B.Radial ∨ B.Straight) (ht : 0< t) (hh : t≤B.z) :
    B.z*(gamma ℓ t-gamma ℓ B.z)*(t*(1-ℓ)-(1+t^2)*origin B)≤
      gamma ℓ B.z*(B.z-t)*origin B := by
  have hl := sub_pos.mpr B.run.lt
  have ha := sub_nonneg.mpr hh
  have hz := B.run.hz
  have htz : t*B.z≤1 := (mul_le_of_le_one_right ht.le B.run.ht.le).trans
    (hh.trans B.run.ht.le)
  have hm := sub_nonneg.mpr htz
  have h : t*(1-ℓ)-(1+t^2)*origin B≤ t*w B.z*((1-ℓ)/2) := by
    unfold w
    linear_combination (1+t^2)*origin_ge D+((1-ℓ)/2)*(1-t*B.z)*hh
  have hg := gp B.run.lt B.run.right
  have hx := sub_nonneg.mpr (Orbit.gamma_min B.run.lt B.run.ht
    (show t∈B.arcSet from ⟨by linarith only [ht,hz],hh⟩))
  linear_combination B.z*(gamma ℓ t-gamma ℓ B.z)*h+
    B.z*((1-ℓ)/2)*slide B.run.hl B.run.lt ht hh B.run.ht+
    gamma ℓ B.z*(B.z-t)*origin_ge D

lemma start (D : B.Radial ∨ B.Straight) (ht : 0< t) (hh : t≤B.z) :
    gamma ℓ t*(t*(1-ℓ)-(1+t^2)*origin B)≤ t*R ℓ t*B.S (-t) := by
  have h := mul_le_mul_of_nonneg_left (pull_origin D) (gp B.run.lt B.run.right).le
  have he : gamma ℓ B.z*(B.z*(1-ℓ)-(1+B.z^2)*origin B) ≤
      B.z*R ℓ B.z*B.S (-B.z) := by rw [← Cutoff.gs B.run.lt B.run.right];linarith only [h]
  have hz := B.run.hz
  apply le_of_mul_le_mul_left _ hz
  linear_combination t*he+B.z*t*bound_neg D ht hh+shift D ht hh

end PL01.Family.PG.Transfer.Seed.Mirror
