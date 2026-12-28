import Papers.ReedExcess
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}
variable {B : Seed p ℓ β L}
open Weave

def plane (z : ℝ) (f X : ℝ → ℝ) (t : ℝ) := z*X (-(t/z))/f (-(t/z))

lemma curtain (H : Scope B c) (ht : t∈Icc (-B.z) 0) :
    Scene B c t (-(t/B.z)) := ⟨H,ht,by rw [mul_neg,neg_neg,Weave.arg]⟩

lemma base_plane (ha : 0<f 0) (hi : 0≤ start (B.z^2) (f 0) (X 0)) :
    plane B.z f X 0≤day B 0 := by
  rw [plane,day,zero_div,neg_zero,add_zero,Tile.front]
  unfold start at hi
  rw [div_le_div_iff₀ ha (by positivity)]
  have hz := B.run.hz
  linear_combination B.z/2*hi

lemma plane_d (hz : 0<z) (ha : 0<f (-(t/z)))
    (hf : HasDerivAt f ax (-(t/z))) (hg : HasDerivAt X bx (-(t/z))) :
    HasDerivAt (plane z f X) ((X (-(t/z))*ax-bx*f (-(t/z)))/f (-(t/z))^2) t := by
  have he := ((hasDerivAt_id' t).div_const z).neg
  convert! ((hg.comp t he).const_mul z).div (hf.comp t he) ha.ne' using 1
  simp only [Function.comp_apply,Pi.neg_apply]
  generalize -(t/z)=x at *
  field_simp
  ring

lemma plane_view (H : Scene B c t (-(t/B.z))) (ha : 0<f (-(t/B.z)))
    (hb : 0≤X (-(t/B.z))) (hd : HasDerivAt (plane B.z f X) r t) :
    View B c (plane B.z f X) t (-(t/B.z)) (f (-(t/B.z))) (X (-(t/B.z))) := by
  have hp : 0≤plane B.z f X t := div_nonneg (mul_nonneg B.run.hz.le hb) ha.le
  have ht := H.neg.2
  exact ⟨H,Seed.room H.mem H.scope.hr H.scope.hc hp (ht.trans hp)
    ((mul_nonpos_of_nonpos_of_nonneg ht hp).trans zero_le_one) hd.differentiableAt,ha,hb,rfl⟩

structure Subsolution (B : Seed p ℓ β L) (c : ℝ) (T : ℝ → ℝ) (t : ℝ) : Prop where
  cell : B.Room T c t
  ps : (1-ℓ)*rwgt ℓ t≤B.U T t*(B.back T c t+B.j T t)
  excess : t<0 → B.U T t*(B.back T c t-B.j T t)<Ω p ℓ T t

def Ready (B : Seed p ℓ β L) (c : ℝ) (T : ℝ → ℝ) :=
  T 0≤day B 0 ∧ ∀ t∈Icc (-B.z) 0,Subsolution B c T t

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
