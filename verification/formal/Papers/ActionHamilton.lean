import Papers.ActionProbe
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}

namespace Model
variable (B : Model E p ℓ β)

variable {W : ℝ → ℝ} {V : ℝ → E → ℝ}

def Ham (W : ℝ → ℝ) (V : ℝ → E → ℝ) (t l u : ℝ) : Prop :=
  ∀ x, ∃ d v, Along V t x d v ∧ ∀ g : E,
    v+⟪d,l • g+u • x⟫≤W t*(l*(p*B.F 0+‖g‖^2/2)+u*load B.sec ℓ x)

def rate (l u : ℝ) (G z : E) :=
  l*(p*B.F z-‖G‖^2/2)+u*(B.F z-B.F 0+load B.sec ℓ z-⟪G,z⟫)

lemma usable (hw : 0<W t) (hv : B.Ham W V t l u) (x : E) :
    ∃ G v, Along V t x (W t • G) v ∧
      0≤W t*B.rate l u G x+(-(p*l+u)*W t)*(B.F x-B.F 0)-v := by
  obtain ⟨d,v,hv,hd⟩ := hv x
  let G := (W t)⁻¹ • d
  have e : d=W t • G := (smul_inv_smul₀ hw.ne' d).symm
  clear_value G
  refine ⟨G,v,e ▸ hv,?_⟩
  have h := hd G
  rw [e,real_inner_smul_left,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h
  rw [rate]
  linarith only [h]

variable {B} {Z H : ℝ → E}
namespace Trial
variable (T : B.Trial x l u Z H r)
include T
lemma rate_limit (G : E) :
    Tendsto (fun h => B.rate l u G (Z h)) (𝓝[>] 0) (𝓝 (B.rate l u G x)) :=
  ((T.value_limit.const_mul p).sub_const (‖G‖^2/2)).const_mul l |>.add
    ((((T.value_limit.sub_const (B.F 0)).add
      ((load_cont B.sec ℓ).continuousAt.tendsto.comp T.pos_limit)).sub
      ((tendsto_const_nhds (x:=G)).inner T.pos_limit)).const_mul u)

lemma compare (hw : 0<W t) (hd : HasDerivAt W (-(p*l+u)*W t) t)
    (hv : B.Ham W V t l u) (he : 0<ε) : ∀ᶠ h in 𝓝[>] 0,
    barrier W (B.F 0) V (t-h) (Z h) (B.F (Z h))≤barrier W (B.F 0) V t x (B.F x)+ε*h := by
  obtain ⟨G,v,hg,ha⟩ := B.usable hw hv x
  have hl := (((T.rate_limit G).const_mul (W t)).add
    ((retreat_slope hd).mul (T.value_limit.sub_const (B.F 0)))).sub
      (hg Z T.pos_limit T.square_limit)
  have hx := hl.add (T.square_limit.const_mul (W t*(ℓ/2)))
  rw [mul_zero,add_zero] at hx
  filter_upwards [hx.eventually (lt_mem_nhds ((neg_lt_zero.mpr he).trans_le ha)),T.back,right_pos]
    with h hh hb hp
  have h1 := hb.1.action T.base T.hl T.hu hp G
  change h*B.rate l u G (Z h)+⟪G,x-Z h⟫+ℓ/2*‖x-Z h‖^2 ≤ B.F x-B.F (Z h) at h1
  rw [real_inner_smul_left] at hh
  have hm := hh
  field_simp at hm
  unfold barrier
  linarith only [hm,mul_le_mul_of_nonneg_left h1 hw.le]
end Trial
end Model
end PL01.Family.PG.Action
