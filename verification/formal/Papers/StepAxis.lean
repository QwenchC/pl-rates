import Papers.StepExtend
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

omit [FiniteDimensional ℝ E]
lemma norm_axis (ha : 0<a) (hn : ‖e‖=1) : ‖√a • e‖^2=a := by
  rw [norm_smul,Real.norm_eq_abs,hn,mul_one,sq_abs,sq_sqrt ha.le]

lemma more_axis (he : e ∈ Pᗮ) (hn : ‖e‖=1) (ha : 0<a) (hz : Z∈P) :
    Z+(√a)⁻¹ • e ∈ extended P e ∧ ‖Z+(√a)⁻¹ • e‖^2=‖Z‖^2+1/a ∧
    ⟪√a • e,Z+(√a)⁻¹ • e⟫=1 := by
  have hp : 0 < √a := sqrt_pos.mpr ha
  refine ⟨(extended P e).add_mem (mem_sup_left hz) (mem_sup_right
    (Submodule.smul_mem _ _ (mem_span_singleton_self _))),?_,?_⟩
  · rw [Oracle.Ill.Roof.pyth hz (Pᗮ.smul_mem _ he),norm_smul,Real.norm_eq_abs,hn,mul_one,
      sq_abs,inv_pow,sq_sqrt ha.le,one_div]
  rw [real_inner_smul_left,inner_add_right,
    (P.mem_orthogonal' _).mp he _ hz,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
  simp only [zero_add,one_pow,mul_one,mul_inv_cancel₀ hp.ne']

lemma dual_insert {C D : Sheet E δ} (he : Adds C D e (√a • e) r)
    (ha : 0<a) (hz : Dual C.P C.H Z) : Dual D.P D.H (Z+(√a)⁻¹ • e) := by
  have h := more_axis he.axis he.dir ha hz.1
  refine ⟨by rw [he.big];exact h.1,?_⟩
  rw [he.walls]
  rintro w (rfl|hw)
  · exact h.2.2
  rw [inner_add_right,hz.2 w hw,real_inner_smul_right,
    Oracle.Ill.Roof.polar (C.axes _ hw) he.axis,mul_zero,add_zero]

lemma known_off {C : Sheet E δ} (he : e∈C.Pᗮ) (hx : x∈C.P) (r δ' : ℝ) :
    Wall δ (δ' • e,r) x=1+δ^2*r := by
  simp only [Wall,real_inner_smul_left,(C.P.mem_orthogonal' _).mp he _ hx,mul_zero,sub_zero]

end PL01.Family.Coin.Fixed.Core.Steps
