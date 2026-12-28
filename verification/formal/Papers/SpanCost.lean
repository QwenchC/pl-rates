import Papers.Frame
/-! Paper III. The cross-support comparison controls the change in second responses. -/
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

variable {v : ℝ}

namespace Coupled
variable (H : Coupled a d ζ g f Z Z')
omit [CompleteSpace E]
include H

lemma compare (R : Profile P T d) (ha : 0<a) (hu : u ∈ Icc R.V 1)
    (hh : ∀ i, ‖(g i).g-(f i).g‖ ≤ v*ζ) :
    |sm T u (coefficients g f)| ≤ debt g Z 1 1 u + debt f Z' 1 1 u +
      (2*ζ*corr g f+len g f*(R.K*√(pairCost P T g f Z Z')+3*R.B*(v*ζ))) := by
  have hu' : u ∈ Icc (0:ℝ) 1 := ⟨R.mem.1.trans hu.1,hu.2⟩
  have hp := R.bound ha H.minus (H.left_cost P T ha) hu
  have hn := R.bound ha H.plus (H.right_cost P T ha) hu
  have h1 := (abs_real_inner_le_norm (diff g f) _).trans
    (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  have h2 := (abs_real_inner_le_norm (diff g f) _).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  have h3 := (abs_real_inner_le_norm (diff g f) _).trans
    (mul_le_mul_of_nonneg_left (variation R ha hu hh) (norm_nonneg _))
  change |⟪diff g f,Z 1 1-Z 1 u-model T g u⟫| ≤ _ at h1
  change |⟪diff g f,Z' 1 1-Z' 1 u-model T f u⟫| ≤ _ at h2
  rw [H.minus.tip,inner_sub_right] at h1
  rw [H.plus.tip,inner_sub_right] at h2
  rw [inner_sub_right] at h3
  rw [eval,len]
  apply abs_le.mpr
  constructor
  · linarith only [H.on_paths hu', (abs_le.mp h2).2,nonneg H.minus 1 1 hu',
      (abs_nonneg _).trans h3]
  · linarith only [H.on_paths hu', (abs_le.mp h1).1,(abs_le.mp h3).1,nonneg H.plus 1 1 hu']

lemma cost_estimate (R : Profile P T d) (ha : 0<a) (hz : 0<ζ)
    (hh : ∀ i, ‖(g i).g-(f i).g‖ ≤ v*ζ) :
    corr g f ≤ R.C*(2*pairCost P T g f Z Z' + (2*T.U 1+3*atom P 1 1)*ζ*corr g f +
      T.U 1*R.K*len g f*√(pairCost P T g f Z Z') + 3*T.U 1*R.B*v*len g f*ζ) := by
  let extra := 2*ζ*corr g f+len g f*(R.K*√(pairCost P T g f Z Z')+3*R.B*(v*ζ))
  have hm := debt_integrable T H.minus 1 1
  have hp := debt_integrable T H.plus 1 1
  have hi : Integrable (fun u => debt g Z 1 1 u+debt f Z' 1 1 u+extra) (T.law 1).μ :=
    (hm.add hp).add (integrable_const _)
  have he : (∫ u, |sm T u (coefficients g f)| ∂(T.law 1).μ) ≤
      fee T g Z 1 1 + fee T f Z' 1 1 + T.U 1*extra := by
    have h := integral_mono_of_nonneg (f:=fun u => |sm T u (coefficients g f)|)
      (Eventually.of_forall fun _ => abs_nonneg _) hi (R.supp.mono (fun _ h => H.compare R ha h hh))
    have hub : Integrable (fun t => debt g Z 1 1 t+debt f Z' 1 1 t) (T.law 1).μ := hm.add hp
    rw [integral_add hub (integrable_const extra),integral_add hm hp,integral_const,smul_eq_mul] at h
    exact h
  have h0 : coefficients g f 0 = corr g f := by
    rw [coefficients,← H.same,corr,real_inner_comm]
  have h := R.frame (coefficients g f)
  rw [h0,abs_of_nonneg (H.m_pos hz)] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ R.cp.le
  rw [normTest,h0,show coefficients g f 1 = ⟪diff g f,(f 1).g⟫ from rfl]
  have hh' := add_le_add (fee1 P T H.minus ha 1) (fee1 P T H.plus ha 1)
  change _ ≤ pairCost P T g f Z Z' at hh'
  unfold extra at he
  linarith only [he,hh',H.at_zero P T ha hz]

end Coupled

def Profile.growth (R : Profile P T d) (v : ℝ) := R.C*(2+(2*T.U 1+3*atom P 1 1)+
  T.U 1*R.K+3*T.U 1*R.B*v)

theorem Profile.growth_pos (R : Profile P T d) (ha : 0<a) (hv : 0≤v) : 0 < R.growth v := by
  have h1 : 0≤T.U 1 := (T.law 1).total_pos
  have h2 : 0≤atom P 1 1 := measureReal_nonneg
  have h3 := R.B_pos ha
  have h4 : 0≤R.K := sqrt_nonneg _
  have h5 := R.cp
  unfold growth
  positivity

lemma common_coeff {x y z w c₁ c₂ c₃ c₄ : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w) (h1 : 0≤c₁) (h2 : 0≤c₂)
    (h3 : 0≤c₃) (h4 : 0≤c₄) :
    c₁*x+c₂*y+c₃*z+c₄*w ≤ (c₁+c₂+c₃+c₄)*(x+y+z+w) := by
  rw [mul_add,mul_add,mul_add]
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (by linarith) hx) (mul_le_mul_of_nonneg_right (by linarith) hy))
    (mul_le_mul_of_nonneg_right (by linarith) hz)) (mul_le_mul_of_nonneg_right (by linarith) hw)

omit [CompleteSpace E] in
theorem Coupled.cost_bound (H : Coupled a d ζ g f Z Z') (R : Profile P T d)
    (ha : 0<a) (hz : 0<ζ) (hv : 0≤v) (hh : ∀ i, ‖(g i).g-(f i).g‖ ≤ v*ζ) :
    corr g f ≤ R.growth v*(pairCost P T g f Z Z'+ζ*corr g f+
      len g f*(√(pairCost P T g f Z Z')+ζ)) := by
  have hL : 0 ≤ pairCost P T g f Z Z' := (cost_pos P T H.minus ha).trans (H.left_cost _ _ ha)
  have hn : 0 ≤ len g f := norm_nonneg _
  apply (H.cost_estimate R ha hz hh).trans
  rw [Profile.growth,mul_assoc R.C]
  apply mul_le_mul_of_nonneg_left _ R.cp.le
  have h1 : 0≤T.U 1 := (T.law 1).total_pos
  have h2 : 0≤atom P 1 1 := measureReal_nonneg
  have h3 := R.B_pos ha
  have h4 : 0≤R.K := sqrt_nonneg _
  have h := common_coeff hL (mul_nonneg hz.le (H.m_pos hz))
    (mul_nonneg hn (sqrt_nonneg (pairCost P T g f Z Z'))) (mul_nonneg hn hz.le)
    (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0≤2*T.U 1+3*atom P 1 1)
    (by positivity : 0≤T.U 1*R.K) (by positivity : 0≤3*T.U 1*R.B*v)
  linarith only [h]

end Coin
end TwoQuery.Dual
end PL01.Family
