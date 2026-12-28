import Papers.WeaveMean
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

lemma boost_line (ht : t∈B.arcSet) (ha : 0<a) :
    (w B.z+B.z*(t+B.z))*boosted (B.z^2) (t/B.z) a=
    w B.z+B.z*(t+B.z)*reduced (t/B.z) a 1 := by
  have hu := head (sq_nonneg _) (zp B) (yp ht)
  have hz := B.run.hz
  have he : w B.z+B.z*(t+B.z)=1+B.z^2*(t/B.z) := by
    rw [w,sq,mul_assoc B.z B.z,arg]
    ring
  have divs (x y z : ℝ) (hx : 0<x) (hy : 0<y) : x*(z/(y*x))=z/y := by field_simp
  rw [he,boosted,reduced,mul_sub,mul_one,
    show (1+B.z^2*(t/B.z))*(B.z^2*(1-(t/B.z)^2)/(a*(1+B.z^2*(t/B.z)))) =
      B.z^2*(1-(t/B.z)^2)/a from divs _ _ _ hu ha]
  rw [← he]
  field_simp
  ring

lemma mix_aux (hz : 0<z) (hw : 0≤x) (hd : 0≤d) (ho : 0≤o) (hb : 0≤b)
    (he : r*e≤g) (hu : z*d≤x*o)
    (hs : (x+z*b)*h=x+z*b*e) (hr : r*h≤g) :
    r*(b*o*e+d)≤g*(b*o+d) := by
  rcases le_total r g with hg|hg
  · linear_combination b*o*he+d*hg
  have h1 := sub_nonneg.mpr hg
  apply le_of_mul_le_mul_left _ hz
  linear_combination (r-g)*hu + o*(x+z*b)*hr - o*r*hs

lemma mix_left (H : Scope B c) (ht : t∈B.arcSet) (ha : 0<a)
    (D : Row (B.z^2) ℓ (t/B.z) a f) :
    R ℓ t*((t+B.z)*origin B*reduced (t/B.z) a (ratio B)+n ℓ B.z*B.S (-B.z))≤
    gamma ℓ B.z*pack t a (f (ratio B))*((t+B.z)*origin B+n ℓ B.z*B.S (-B.z)) := by
  have h := base_lb H ht ha D
  have hd := (origin_pos H.kind).le
  have hb : 0≤ t+B.z := by linarith only [ht.1]
  rcases H.kind with hr|hs
  · exact mix_aux (h:=boosted (B.z^2) (t/B.z) a) B.run.hz (wpos B.run.right).le
      (mul_nonneg (npos B.run.lt B.run.right).le hr.pos.le) hd hb h
      (by rw [← mul_assoc];exact zq hr)
      (by rw [rz hr];exact boost_line ht ha) (special_lb ht ha D hr)
  rw [hs.zero,mul_zero,add_zero,add_zero]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hb hd)]

lemma orbit_lower (H : Scope B c) (ht : t∈B.arcSet) :
    gamma ℓ B.z*((t+B.z)*origin B+n ℓ B.z*B.S (-B.z))≤R ℓ t*B.S t := by
  have sub : Icc (-B.z) t ⊆ B.arcSet := Icc_subset_Icc_right ht.2
  have h : t*(gamma ℓ B.z*origin B) - -B.z*(gamma ℓ B.z*origin B) ≤
      R ℓ t*B.S t-R ℓ (-B.z)*B.S (-B.z) := by
    refine compare_derivs (f:=fun x => x*(gamma ℓ B.z*origin B)) (g:=fun x => R ℓ x*B.S x)
      (f':=fun _ => gamma ℓ B.z*origin B) (g':=fun x => gamma ℓ x*P ℓ B.S B.F x)
      ht.1 (fun x _ => ?_) (fun _ e => B.run.rsd (B.run.inside_arc (sub e))) ?_
    · simpa using (hasDerivAt_id' x).mul_const (gamma ℓ B.z*origin B)
    intro x hx
    exact mul_le_mul (Orbit.gamma_min B.run.lt B.run.ht (sub hx)) (B.run.end_P (sub hx))
      (origin_pos H.kind).le (gp B.run.lt (B.run.inside_arc (sub hx))).le
  rw [R_even,← Cutoff.gs B.run.lt B.run.right] at h
  linarith only [h]
end PL01.Family.PG.Transfer.Seed.Mirror.Weave
