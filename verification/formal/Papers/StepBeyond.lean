import Papers.StepRay
import Papers.StepOnward
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

variable {R : Constants N}

omit [FiniteDimensional ℝ E] in
lemma beyond {C D : Sheet E δ} (I : Input R C.P Z q e)
    (d : Scale R δ A) (h : aligned C A Z (T n) (a • q) x)
    (ha : 1≤a) (ht : T n∈C.P)
    (hw : Adds C D e (answer R A Z q e) r)
    (hx : ⟪x,e⟫=0) (hr : r= -bill A (n+1)+⟪answer R A Z q e,nextY R A Z q e (T n)⟫) :
    ⟪answer R A Z q e,x⟫ ≤ δ*(r+bill A (n+1)-‖answer R A Z q e‖^2) := by
  let U := answer R A Z q e
  have hu : U∈D.P := by rw [hw.big];exact (I.value A).1
  have hp := Oracle.Ill.Roof.polar hu (h.larger ht I.z (C.P.smul_mem _ I.dev) hw hx)
  rw [inner_sub_right,real_inner_smul_right] at hp
  rw [sub_eq_zero.mp hp,hr,nextY]
  apply mul_le_mul_of_nonneg_left _ d.pos.le
  simp only [inner_add_right,real_inner_self_eq_norm_sq]
  linarith only [I.ray ha A]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma over_limit (d : Scale R δ A) (ht : τ≤R.η) (hq : ‖q‖=R.η)
    (h : ‖v‖^2≤past (n+1)/A-R.κ*raised τ q^2) :
    ‖v‖^2+(weight N-past (n+1))/A≤1/2 := by
  rw [raised,hq,max_eq_right ht] at h
  rw [sub_div]
  linarith only [h,d.far]

end PL01.Family.Coin.Fixed.Core.Steps
