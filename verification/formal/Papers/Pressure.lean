import Papers.Contact
/-! Paper III. The initial contact forces a favorable separation of terminal gradients. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace TwoQuery.Dual
open Interp MeasureTheory
variable {a b t : ℝ}

variable {P T : Law a} {g : Data E} {Q d β δ Δ η : ℝ}

namespace Coin
variable {Z Z' : Fin 3 → ℝ → E} {i j : Fin 3} {u : ℝ}


variable {f : Data E} {ζ : ℝ}

variable {p A : ℝ}

def Profile.pressure (R : Profile P T d) (p : ℝ) := 4*p*(1-R.V^2)
lemma Profile.pressure_pos (R : Profile P T d) (hp : 0<p) : 0<R.pressure p :=
  mul_pos (by positivity) (sub_pos.mpr (pow_lt_one₀ R.mem.1 R.mem.2 (by decide)))

def Profile.coeff (R : Profile P T d) (A : ℝ) :=
  (atom T 0 R.V)⁻¹ + (R.V^2*A+2*(1+T.ψ R.V 1)) + 4*R.K + 0

namespace Coupled
omit [CompleteSpace E]
variable (H : Coupled a d ζ g f Z Z')
include H

lemma atom_error (R : Profile P T d) (ha : 0<a) (hg : ‖(g 0).g‖ ≤ 2) :
    ⟪(g 0).g,T.err g (Z 1) R.V - T.err f (Z' 1) R.V⟫ ≤
      4*R.K*√(pairCost P T g f Z Z') := by
  have hv := left_mem_Icc.mpr R.mem.2.le
  have he := (norm_sub_le _ _).trans
    (add_le_add (R.bound ha H.minus (H.left_cost P T ha) hv)
      (R.bound ha H.plus (H.right_cost P T ha) hv))
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (le_trans (mul_le_mul hg he (norm_nonneg _) (by norm_num)) (le_of_eq (by ring))))

lemma pressure_bound (R : Profile P T d) (ha : 0<a) (hs : 0<1+d-ζ) (hz : 0<ζ)
    (hg : ‖(g 0).g‖ ≤ 2) (hpl : 2*p ≤ square g) (hA : 0≤A) (hf : ‖(f 1).g‖ ≤ A) :
    R.pressure p * ζ - R.coeff A *
      (pairCost P T g f Z Z'+len g f+√(pairCost P T g f Z Z')+ζ^2) ≤ T.ψ R.V 2 * second g f := by
  have hx : 0 ≤ pairCost P T g f Z Z' := (cost_pos P T H.minus ha).trans (H.left_cost _ _ ha)
  have hn : 0 ≤ len g f := norm_nonneg _
  have hv : 0 ≤ 1-R.V^2 := sub_nonneg.mpr (pow_le_one₀ R.mem.1 R.mem.2.le)
  have hp := mul_le_mul_of_nonneg_left hpl (mul_nonneg hv hz.le)
  have hu := mul_le_mul_of_nonneg_left (H.drop hs hz hf) (sq_nonneg R.V)
  have hw := (R.ψ_bound ha (left_mem_Icc.mpr R.mem.2.le) 1).1
  have hm : corr g f ≤ 2*len g f :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg hn))
  have ht := mul_le_mul_of_nonneg_left hm (add_nonneg zero_le_one hw)
  have hc := R.first
  have hk : 0≤R.K := sqrt_nonneg _
  have h := common_coeff hx hn (sqrt_nonneg (pairCost P T g f Z Z')) (sq_nonneg ζ)
    (by positivity : 0 ≤ (atom T 0 R.V)⁻¹)
    (by positivity : 0 ≤ R.V^2*A+2*(1+T.ψ R.V 1))
    (by positivity : 0≤4*R.K) (le_refl (0:ℝ))
  unfold Profile.pressure Profile.coeff
  linarith only [h,hp,hu,ht,H.atom_error R ha hg,H.atom_charge R ha,H.atom_eq T R.V]

end Coupled
end Coin
end TwoQuery.Dual
end PL01.Family
