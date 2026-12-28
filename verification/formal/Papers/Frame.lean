import Papers.Coupled
/-! Paper III. Quantitative, three-dimensional spanning condition for the second arc.
No condition on an objective or an algorithm is built into the profile. -/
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


def sm (T : Law a) (u : ℝ) (c : Fin 3 → ℝ) := ∑ j,T.ψ u j*c j

def normTest (P T : Law a) (d : ℝ) (c : Fin 3 → ℝ) :=
  (∫ u, |sm T u c| ∂(T.law 1).μ) + atom P 1 1 * |d*c 0 + c 1|

structure Profile (P T : Law a) (d : ℝ) where
  V : ℝ
  mem : V ∈ Ico (0:ℝ) 1
  b : ℝ
  pos : 0<b
  density : ∀ t ∈ Ioc V 1,b ≤ T.ω t
  supp : ∀ᵐ t ∂(T.law 1).μ,t ∈ Icc V 1
  first : 0 < atom T 0 V
  last : 0 < T.ψ V 2
  C : ℝ
  cp : 0 < C
  frame : ∀ c, |c 0| ≤ C * normTest P T d c

namespace Profile
variable (R : Profile P T d)

def K (R : Profile P T d) := √(2/(a*R.b))

omit [CompleteSpace E] in
lemma bound (ha : 0<a) (H : Walks a 0 g Z) (hL : cost P T g Z ≤ b)
    (hu : u ∈ Icc R.V 1) : ‖T.err g (Z 1) u‖ ≤ R.K * √b := by
  have hb := R.pos
  have h := (paid P T H ha ⟨R.mem.1.trans hu.1,hu.2⟩ hb
    (fun t ht => R.density t ⟨hu.1.trans_lt ht.1,ht.2⟩)).trans hL
  rw [K,← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  field_simp
  linarith only [h]

def B (R : Profile P T d) := (T.U 0+T.U 1+T.U 2)/(a*R.b)

lemma B_pos (ha : 0<a) : 0 ≤ R.B :=
  div_nonneg (add_nonneg (add_nonneg (T.law 0).total_pos (T.law 1).total_pos) (T.law 2).total_pos)
    (mul_pos ha R.pos).le

lemma ψ_bound (ha : 0<a) (hu : u ∈ Icc R.V 1) (i : Fin 3) :
    T.ψ u i ∈ Icc 0 R.B := by
  have hp := R.pos
  have hm : 0≤u := R.mem.1.trans hu.1
  have hd : ∀ t ∈ Ioc u 1,R.b ≤ T.ω t :=
    fun t ht => R.density t ⟨hu.1.trans_lt ht.1,ht.2⟩
  have hi := T.coef_int ha hm hp hd i
  have he : ∀ᵐ t ∂volume.restrict (Ioc u 1), T.coefficient i t ∈ Icc 0 R.B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h := hd _ ht
    have ho := hp.trans_le h
    have hU : 0 ≤ T.U 0+T.U 1+T.U 2 :=
      add_nonneg (add_nonneg (T.law 0).total_pos (T.law 1).total_pos) (T.law 2).total_pos
    have hw : T.W i t ≤ T.U 0+T.U 1+T.U 2 := by
      apply le_trans (b := T.U i) ((T.law i).density_le t)
      rw [← Fin.sum_univ_three T.U]
      exact Finset.single_le_sum (f:=T.U) (fun j _ => (T.law j).total_pos) (Finset.mem_univ i)
    exact ⟨div_nonneg ((T.law i).density_pos _) (by positivity),
      div_le_div₀ hU hw (by positivity) (mul_le_mul_of_nonneg_left h ha.le)⟩
  have he' := integral_mono_ae hi (integrable_const R.B) (he.mono (fun _ hx => hx.2))
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hu.2),smul_eq_mul] at he'
  exact ⟨integral_nonneg_of_ae (he.mono (fun _ hx => hx.1)),
    he'.trans (mul_le_of_le_one_left (R.B_pos ha) (by linarith only [hm]))⟩

end Profile

def coefficients (g f : Data E) (j : Fin 3) := ⟪diff g f,(f j).g⟫
def model (T : Law a) (g : Data E) (u : ℝ) := ∑ j,T.ψ u j • (g j).g

omit [CompleteSpace E] in
lemma eval (T : Law a) (g f : Data E) (u : ℝ) :
    sm T u (coefficients g f) = ⟪diff g f,model T f u⟫ := by
  simp only [model,inner_sum,real_inner_smul_right,sm,coefficients]

omit [CompleteSpace E] in
lemma variation (R : Profile P T d) (ha : 0<a) (hu : u ∈ Icc R.V 1)
    {v : ℝ} (hh : ∀ i, ‖(g i).g-(f i).g‖ ≤ v) :
    ‖model T g u - model T f u‖ ≤ 3*R.B*v := by
  rw [model,model,← Finset.sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  have h (i : Fin 3) : ‖T.ψ u i • (g i).g-T.ψ u i • (f i).g‖ ≤ R.B*v := by
    obtain ⟨hi,hi'⟩ := R.ψ_bound ha hu i
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hi]
    exact mul_le_mul hi' (hh i) (norm_nonneg _) (R.B_pos ha)
  rw [Fin.sum_univ_three]
  linarith only [h 0,h 1,h 2]

end Coin
end TwoQuery.Dual
end PL01.Family
