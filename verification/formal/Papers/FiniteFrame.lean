import Papers.Frame
/-! Paper III. Recover the quantitative bound from an almost-everywhere spanning test.
The image in L¹ × ℝ has dimension at most three. -/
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


abbrev Triple := Fin 3 → ℝ

lemma functional {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Triple →ₗ[ℝ] V) (h : ∀ c, L c=0 → c 0=0) :
    ∃ C : ℝ, 0<C ∧ ∀ c, |c 0| ≤ C*‖L c‖ := by
  obtain ⟨R,hR⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  let _ := L.finiteDimensional_range
  let T : L.range →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((LinearMap.proj 0).comp R)
  refine ⟨‖T‖+1,by positivity,?_⟩
  intro c
  have he : L (R (L.rangeRestrict c)) = L c := by
    have hz := DFunLike.congr_fun hR (L.rangeRestrict c)
    exact congrArg Subtype.val hz
  have hh := h (R (L.rangeRestrict c)-c) (by rw [map_sub,he,sub_self])
  have hs : T (L.rangeRestrict c) = c 0 := sub_eq_zero.mp hh
  rw [← hs,← Real.norm_eq_abs]
  exact (T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

def observed (T : Law a) (c : Triple) (u : ℝ) := sm T u c

lemma observed_add (T : Law a) (c r : Triple) :
    observed T (c+r) = observed T c + observed T r := by
  ext u
  simp [observed,sm,mul_add,Finset.sum_add_distrib]

lemma observed_mul (T : Law a) (c : Triple) (s : ℝ) :
    observed T (s • c) = (fun x => s • observed T c x) := by
  ext u
  simp only [observed,sm,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

variable (P T : Law a) (d : ℝ)
def detector (hi : ∀ c, Integrable (observed T c) (T.law 1).μ) :
    Triple →ₗ[ℝ] Lp ℝ 1 (T.law 1).μ × ℝ where
  toFun c := ⟨(hi c).toL1 _,atom P 1 1*(d*c 0+c 1)⟩
  map_add' c r := by
    refine Prod.ext ?_ ?_
    · change Integrable.toL1 (observed T (c+r)) (hi (c+r)) = _
      simp only [observed_add]
      rfl
    simp only [Prod.snd_add,Pi.add_apply]
    ring
  map_smul' s c := by
    refine Prod.ext ?_ ?_
    · change Integrable.toL1 (observed T (s • c)) (hi (s • c)) = _
      simp only [observed_mul]
      rfl
    simp only [RingHom.id_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
    ring

def Separates := ∀ c : Triple, (∀ᵐ u ∂(T.law 1).μ,sm T u c = 0) →
  atom P 1 1 * (d*c 0 + c 1) = 0 → c 0 = 0

theorem finite_frame (hi : ∀ c, Integrable (observed T c) (T.law 1).μ)
    (h : Separates P T d) : ∃ C : ℝ, 0<C ∧ ∀ c, |c 0| ≤ C*normTest P T d c := by
  have hx (c) (hc : detector P T d hi c=0) : c 0=0 := by
    have hz : (hi c).toL1 _=0 := congrArg Prod.fst hc
    apply h c _ (congrArg Prod.snd hc)
    have he := (hi c).coeFn_toL1
    rw [hz] at he
    exact (he.symm.trans (Lp.coeFn_zero _ _ _))
  obtain ⟨C,hC,hb⟩ := functional _ hx
  refine ⟨C,hC,fun c => (hb c).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  change ‖((hi c).toL1 _,atom P 1 1*(d*c 0+c 1))‖ ≤ _
  rw [Prod.norm_def,L1.norm_eq_integral_norm]
  have he := integral_congr_ae (show (fun x => ‖(Integrable.toL1 _ (hi c)) x‖) =ᵐ[(T.law 1).μ]
      (fun x => ‖observed T c x‖) from (hi c).coeFn_toL1.mono fun _ h => congrArg norm h)
  dsimp only
  rw [he,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ atom P 1 1 from measureReal_nonneg)]
  have hn : 0 ≤ atom P 1 1 * |d*c 0+c 1| := mul_nonneg measureReal_nonneg (abs_nonneg _)
  simp only [normTest,observed,Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right hn)
    (le_add_of_nonneg_left (integral_nonneg (fun _ => abs_nonneg _)))

end Coin
end TwoQuery.Dual
end PL01.Family
