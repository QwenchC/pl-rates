import Papers.MirrorPoint
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

lemma ps (ht : t∈B.arcSet) (hr : B.S B.z<1) (hc : B.S B.z<c)
    (h : Signs B c b t) :
    (1-ℓ)*rwgt ℓ t≤B.U (angle B c b) t*
      (B.back (angle B c b) c t+B.j (angle B c b) t) := by
  rw [← one_mul (B.j _ _),back_j ht hr hc h.den]
  have hu : 0<base B c b t := h.den
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hu)).mp
  apply le_trans h.quad
  apply le_of_eq
  rw [angle,w]
  field_simp
  ring

theorem ric (hr : B.S B.z<1) (hc : B.S B.z<c)
    (h : ∀ t∈B.arcSet,Signs B c b t) : B.Ric (angle B c b) c := by
  refine ⟨fun _ ht => (angular_deriv ht hr (h _ ht).den).1,
    fun _ ht => div_nonneg (h _ ht).low (h _ ht).den.le,
    fun _ ht => (le_div_iff₀ (h _ ht).den).mpr (h _ ht).raised,?_,
    fun _ ht => ode ht hr hc (h _ ht).den,fun _ ht => ps ht hr hc (h _ ht)⟩
  intro t ht
  rw [angle,← mul_div_assoc,div_le_one (h t ht).den]
  exact (h t ht).cap

end PL01.Family.PG.Transfer.Seed.Mirror
