import Papers.MirrorFlux
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

section
variable (B : Seed p ℓ β L) (c u : ℝ)
def finalDen :=
  mass B c B.z*(c-B.S B.z)*(B.v-B.z*B.S B.z)/(B.rv B.z+B.S B.z*u)
def constant :=
  (finalDen B c u-B.S (-B.z))/B.S B.z+n ℓ B.z*mass B c B.z/(1-ℓ)
def ray := angle B c (constant B c u)
end

lemma base_end (B : Seed p ℓ β L) (c u : ℝ) : base B c (constant B c u) B.z=finalDen B c u := by
  rw [base,adjust,constant,add_sub_cancel_right,div_mul_cancel₀ _ B.s_pos.ne']
  ring

lemma final_eq (hr : B.S B.z<1) (hc : B.S B.z<c) (hu : 0<u)
    (hn : 0<base B c (constant B c u) B.z) :
    ray B c u B.z=u := by
  have hz := (room B.last_mem hr).rv_pos
  have hq := add_pos hz (mul_pos B.s_pos hu)
  have he := combine B (B.s_pos.trans hc) (constant B c u) B.z
  have hy := (div_mul_cancel₀ (mass B c B.z*(c-B.S B.z)*(B.v-B.z*B.S B.z)) hq.ne')
  rw [← finalDen,← base_end] at hy
  rw [ray,angle,div_eq_iff hn.ne']
  apply mul_left_cancel₀ B.s_pos.ne'
  linear_combination he - hy

end PL01.Family.PG.Transfer.Seed.Mirror
