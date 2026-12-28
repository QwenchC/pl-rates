import Papers.StepValues
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

def Dual (P : Submodule ℝ E) (H : Set (E × ℝ)) (Z : E) : Prop :=
  Z ∈ P ∧ ∀ w ∈ H, ⟪w.1,Z⟫=1

namespace Sheet
variable (C : Sheet E δ)

lemma down (hd : 0<δ) (hz : Dual C.P C.H Z) (x : E) :
    ((C.opt x).1+((C.opt x).2/δ) • Z,0) ∈ C.points := by
  have h := C.mem x
  refine ⟨C.P.add_mem h.1 (C.P.smul_mem _ hz.1),⟨le_rfl,zero_le_one⟩,?_⟩
  intro w hw
  change 1+δ^2*w.2-δ*⟪w.1,(C.opt x).1+((C.opt x).2/δ) • Z⟫ ≤ 0
  rw [inner_add_right,real_inner_smul_right,hz.2 w hw,mul_one,mul_add,mul_div_cancel₀ _ hd.ne']
  exact sub_nonpos.mpr (by linarith only [show
    1+δ^2*w.2-δ*⟪w.1,(C.opt x).1⟫ ≤ (C.opt x).2 from h.2.2 _ hw])

lemma sub_bound (hd : 0<δ) (hz : Dual C.P C.H Z) (hn : ‖Z‖^2≤1/2) (x : E) :
    2*δ^2*(C.opt x).2 ≤ ‖C.fn.g x‖^2 := by
  have h := touch_iff.mp (C.support x) _ (C.down hd hz x)
  simp only [add_sub_cancel_left,real_inner_smul_right] at h
  rcases (C.mem x).2.1.1.eq_or_lt with h0|h0
  · rw [←h0,mul_zero];positivity
  have hv : δ ≤ ‖C.fn.g x‖*‖Z‖ := by
    have h1 := real_inner_le_norm (-C.fn.g x) Z
    rw [inner_neg_left,norm_neg] at h1
    apply le_trans _ h1
    apply le_of_mul_le_mul_left _ (div_pos h0 hd)
    rw [div_mul_cancel₀ _ hd.ne',mul_neg]
    linarith only [h]
  have he := pow_le_pow_left₀ hd.le hv 2
  rw [mul_pow] at he
  linarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg ‖C.fn.g x‖),he,
    mul_le_of_le_one_right (sq_nonneg δ) (C.mem x).2.1.2]

theorem global (hd : 0<δ) (hz : Dual C.P C.H Z) (hn : ‖Z‖^2≤1/2) :
    Model (δ^2) C.fn := by
  have hpl : PL C.fn (δ^2/(1+δ^2)) := by
    intro x
    rw [C.val,←C.grad]
    field_simp
    linarith only [C.sub_bound hd hz hn x]
  refine ⟨?_,hpl,Interp.to_target (by positivity) hpl ?_⟩
  · have h := Interp.lower C.model
    change Strong C.fn (-(0:ℝ)/(1-0)) at h
    simpa using h
  intro x
  rw [C.val]
  exact add_nonneg (C.mem x).2.1.1 (by positivity)

end Sheet

end PL01.Family.Coin.Fixed.Core.Steps
