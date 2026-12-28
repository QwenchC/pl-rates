import Papers.ListMember
/-! Differentiating wall contact and normal velocity. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory
namespace Trace
variable (H : Trace P δ)
variable {A B : E × ℝ}

def gap (A : E × ℝ) (s : ℝ) :=
  P.l/2*‖H.Y s‖^2+⟪A.1,H.Y s⟫+A.2-P.a*(H.τ s)^2/2-δ
def Q (s : ℝ) :=
  (P.a-P.l)*H.ρ s*H.R s+(P.a*H.τ s)^2*H.σ s

lemma norm_n (A : E × ℝ) (s : ℝ) :
    ‖H.n A.1 s‖^2 = ‖A.1‖^2-2*P.l*(A.2-δ)+P.l*P.a*(H.τ s)^2+2*P.l*H.gap A s := by
  rw [n,norm_add_sq_real,real_inner_smul_left,real_inner_comm,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,gap];ring

attribute [local fun_prop] ContDiffAt.inner

lemma LZ (c : E) : Regular (H.Z c) 0 H.S := by
  let f := fun p : (E × E) × ℝ × ℝ => ⟪P.l • p.1.1+c,p.1.2⟫-P.a*p.2.1*p.2.2
  exact ((H.LY.pair H.LU).pair (H.Lτ.pair H.LR)).compose f (by intro t _;unfold f;fun_prop)

lemma LG (A : E × ℝ) : Regular (H.gap A) 0 H.S := by
  let f := fun p : E × ℝ => P.l/2*⟪p.1,p.1⟫+⟪A.1,p.1⟫+A.2-P.a*p.2^2/2-δ
  unfold gap
  simpa only [f,real_inner_self_eq_norm_sq] using (H.LY.pair H.Lτ).compose f (by intro t _;unfold f;fun_prop)

lemma Z_contact (h : H.Balanced) (hs : s ∈ H.J) (hw : 0 < H.W s)
    (i : ι) (hi : H.G i s=0) : H.Z (P.c i) s=0 := by
  change ⟪H.N i s,H.U s⟫-_=0
  rw [H.vel hw,real_inner_smul_right,H.contact h hs hw i hi];ring

namespace Jet
variable {H : Trace P δ} (J : H.Jet s)
include J
lemma dn (hw : 0 < H.W s) (c : E) :
    HasDerivAt (H.n c) ((P.l*H.ρ s) • H.V s) s := by
  rw [mul_smul];exact ((J.follows hw).const_smul P.l).add_const c

lemma dZ (h : H.Balanced) (hw : 0 < H.W s) (c : E) :
    HasDerivAt (H.Z c) (⟪H.n c s,deriv H.U s⟫-H.Q s) s := by
  have he := ((J.dn hw c).inner ℝ J.price).sub ((J.tau.const_mul P.a).mul (J.dR h hw))
  convert he using 1 <;> try rfl
  rw [real_inner_smul_left,real_inner_comm (H.U s),H.radius hw,Q];ring

lemma dgap (hw : 0 < H.W s) (A : E × ℝ) :
    HasDerivAt (H.gap A) (H.ρ s/H.R s*H.Z A.1 s) s := by
  have h₁ := ((J.follows hw).inner ℝ (J.follows hw)).const_mul (P.l/2)
  have h₂ := (hasDerivAt_const s A.1).inner ℝ (J.follows hw)
  have h₃ := ((J.tau.pow 2).const_mul P.a).div_const 2
  have he := (((h₁.add h₂).add_const A.2).sub h₃).sub_const δ
  convert he using 1 <;> try rfl
  · funext t;simp [gap]
  rw [Z,n,H.vel hw,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,
    real_inner_comm (H.Y s) (H.V s),real_inner_smul_right,inner_zero_left]
  have hr := H.rpos hw
  norm_num
  field_simp;ring

lemma forced (h : H.Balanced) (hw : 0 < H.W s) {i : ι} (hi : 0 < H.wt s i) :
    ⟪H.N i s,deriv H.U s⟫=H.Q s :=
  sub_eq_zero.mp (J.level i (H.Z_contact h J.h hw i (J.support hi)) _ (J.dZ h hw (P.c i)))

end Jet

end Trace

end PL01.Family.Interp.Billiard
