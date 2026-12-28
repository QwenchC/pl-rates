import Papers.StraightPoint
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
namespace Frame
variable {L : Frame p ℓ}
namespace Spot
variable (D : L.Spot z)
include D

lemma line_der (hz : 0<z) :
    HasDerivAt L.line (-((1-ℓ)*w z*L.usign z)/scale ℓ z) z := by
  have hs := L.sc hz D.hu
  convert! ((((L.jq hz D.hu).const_sub 1).const_mul (1-ℓ)).mul (L.jg hz D.hu)) using 1
  field_simp
  unfold usign Radial.U vg vz w
  ring

lemma o_der (hz : 0<z) : HasDerivAt L.o (L.oRate z/scale ℓ z) z := by
  have h1 := straight L z
  have h2 := o_pos L z
  have hs := L.sc hz D.hu
  have he : 0<1+L.o z^2 := by positivity
  obtain ⟨v,hv,h⟩ := (straight_root L z).derivative
    (hasDerivAt_const z 1) (D.line_der hz) (hasDerivAt_const z 1)
  change (2*1*L.o z+L.line z)*v+0*L.o z^2+
    (-((1-ℓ)*w z*L.usign z)/scale ℓ z)*L.o z=0 at h
  convert! hv using 1
  rw [oRate]
  field_simp at h ⊢
  linarith only [congrArg (fun x => x*L.o z) h,
    congrArg (fun x => x*v*scale ℓ z) h1]

lemma bs_der (hz : 0<z) :
    HasDerivAt L.sβ (-((1-ℓ)*L.oRate z)/((1+L.o z)^2*scale ℓ z)) z := by
  have hs := L.sc hz D.hu
  have ho := op L z
  convert! (((hasDerivAt_const z (1-ℓ)).div ((D.o_der hz).const_add 1) ho.ne').const_add ℓ) using 1
  field_simp
  ring

lemma ls_der (hz : 0<z) :
    HasDerivAt L.sL ((L.sRate z+p*L.oRate z/(1-ℓ))/scale ℓ z) z := by
  have hs := L.sc hz D.hu
  have he := sub_pos.mpr L.lt
  convert! ((L.ja hz D.hu).add
    (((((D.o_der hz).const_add 1).div_const (1-ℓ)).sub ((L.jq hz D.hu).mul
      (L.jg hz D.hu))).const_mul p)) using 1
  rw [sRate]
  field_simp
  ring

lemma line_energy : (z^2*(p-ℓ)+(1-p))*L.sRate z+
    p*z^2*(p-ℓ)*w z*L.usign z=0 := by
  have h := L.balance D.mem
  unfold sRate usign Radial.U va vz vg w
  unfold residual at h
  linear_combination z^2*(1-z^2)*h
end Spot
end Frame
end PL01.Family.PG.Transfer
