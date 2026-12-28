import Papers.WeaveSetup
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

def day (B : Seed p ℓ β L) (t : ℝ) := (B.z+t)/front (B.z^2) (t/B.z)
def night (B : Seed p ℓ β L) (t : ℝ) :=
  (B.z+t)/rear (B.z^2) (t/B.z) (Tile.hp (B.z^2))

def changeRate (a y d : ℝ) := (a-(1+y)*d)/a^2
structure Normal (B : Seed p ℓ β L) (T : ℝ → ℝ) (t a d : ℝ) : Prop where
  mem : t∈B.arcSet
  den : 0<a
  up : 0<Tile.rise (t/B.z) a
  small : Tile.rise (t/B.z) a≤Tile.slide (B.z^2) (t/B.z) a
  eq : T t=B.z*(1+t/B.z)/a
  der : HasDerivAt T (changeRate a (t/B.z) d) t

lemma diff (B : Seed p ℓ β L) (h : HasDerivAt f d (t/B.z)) (he : f (t/B.z)=a) (ha : 0<a) :
    HasDerivAt (fun s => (B.z+s)/f (s/B.z)) (changeRate a (t/B.z) d) t := by
  have hh := hasDerivAt_id' t
  have h1 := (hh.const_add B.z).div (h.comp t (hh.div_const B.z)) (show f (t/B.z)≠0 by rw [he];exact ha.ne')
  convert! h1 using 1
  have := B.run.hz
  simp only [Function.comp_apply,he,changeRate]
  field_simp

lemma bracket (hy : y∈Icc (-1:ℝ) 1) (he : 1+q*y≤a) :
    Tile.rise y a≤Tile.slide q y a := by
  have := show 0≤1+y by linarith only [hy.1]
  unfold Tile.rise Tile.slide
  linear_combination (1+y)*he

lemma daytime (ht : t∈B.arcSet) (h : 0≤ t) :
    Normal B (day B) t (front (B.z^2) (t/B.z)) (1/2*B.z^2) := by
  have hy := yp ht
  have hy0 := div_nonneg h B.run.hz.le
  have h1 : 0<front (B.z^2) (t/B.z) := by unfold front;positivity
  have h2 : 1+B.z^2*(t/B.z)≤front (B.z^2) (t/B.z) := by
    unfold front
    linear_combination B.z^2/2*hy.2
  refine ⟨ht,h1,?_,bracket hy h2,?_,?_⟩
  · have e : t/B.z*(1+t/B.z)≤2 := by nlinarith only [hy0,hy.2]
    unfold Tile.rise front
    linarith only [zp B,mul_le_mul_of_nonneg_left e (sq_nonneg B.z)]
  · rw [day,mul_add,mul_one,arg]
  refine diff (f:=front (B.z^2)) B ?_ rfl h1
  simpa only [mul_one] using! (((hasDerivAt_id' (t/B.z)).const_add 1).const_mul
    (1/2*B.z^2)).const_add 1

lemma nightfall (ht : t∈B.arcSet) :
    Normal B (night B) t (rear (B.z^2) (t/B.z) (Tile.hp (B.z^2)))
      (Tile.speed (B.z^2) (t/B.z) (Tile.hp (B.z^2))) := by
  let y := t/B.z
  let q := B.z^2
  let h := Tile.hp q
  have hy : y∈Icc (-1:ℝ) 1 := yp ht
  have hh : 0<h := Tile.hp_pos q
  have h0 : 0≤q := sq_nonneg _
  have hq : q<1 := zp B
  have hw : 0<1-q*y^2 := by
    apply sub_pos.mpr
    exact (mul_le_of_le_one_right h0 (by nlinarith only [hy.1,hy.2])).trans_lt hq
  have he : 1+q*y≤rear q y h := by unfold rear;linarith only [mul_pos hh hw]
  have ha : 0<rear q y h := lt_of_lt_of_le
    (by linarith only [hq,mul_le_mul_of_nonneg_left hy.1 h0]) he
  refine ⟨ht,ha,?_,bracket hy he,?_,?_⟩
  · have he' : 0<1-h*y := sub_pos.mpr
      ((mul_le_of_le_one_right hh.le hy.2).trans_lt (Tile.hp_lt q))
    change 0<Tile.rise y (rear q y h)
    unfold Tile.rise rear
    linarith only [mul_pos hw he']
  · rw [night,mul_add,mul_one,arg]
  let f := fun x => rear q x h
  refine diff (f:=f) B ?_ rfl ha
  have h3 := hasDerivAt_id' y
  change HasDerivAt f (Tile.speed q y h) y
  convert! ((h3.const_mul q).const_add 1).add ((((h3.pow 2).const_mul q).const_sub 1).const_mul h) using 1
  all_goals first | rfl | unfold Tile.speed
  ring

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
